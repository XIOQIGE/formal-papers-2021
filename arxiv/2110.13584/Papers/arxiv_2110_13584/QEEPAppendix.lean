module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Clinton, Johannes Bausch, Joel
   Klassen, Toby Cubitt, "Phase Estimation of Local Hamiltonians on NISQ Hardware",
   arXiv:2110.13584, https://arxiv.org/abs/2110.13584. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13584.QEEPIndicators
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix B: `cos²` Indicator Fourier Cutoff and Somma's Lambert `W_{-1}` Bound

This module formalizes Appendix B (`app:TBound`, Subsections `subsec:altInd` and `ap:sommaT`) of
Laura Clinton, Johannes Bausch, Joel Klassen, and Toby Cubitt,
*Phase Estimation of Local Hamiltonians on NISQ Hardware* (`arXiv:2110.13584`).

## Main definitions

* `Papers.arxiv_2110_13584.cosSqIndicator`: the alternative `cos²(π w / (2 η))` indicator
  function (`eq:f_j2`, `main.tex:943-947`).
* `Papers.arxiv_2110_13584.lambertWm1`: the `-1` branch `plog_{-1}` of the product logarithm
  on `[-1/e, 0)` (`ap:sommaT`, `main.tex:1001-1003`).

## Main results

* `Papers.arxiv_2110_13584.cosSqIndicator_isQEEPIndicator`, `cosSqIndicator_fourier_zero`,
  `cosSqIndicator_fourier_ne`, `cosSqIndicator_fourier_bound`, `cosSq_tail_integral_eq`:
  exact Fourier transform and tail decay of the `cos²` indicator (`subsec:altInd`).
* `Papers.arxiv_2110_13584.counterexample_cosSq_twoSided_sum_gt_paper_integral`: disproof of
  the literal one-sided integral inequality in `main.tex:961` (which omits a factor of `2` from
  the two-sided sum `∑_{|t|>T}`), paired with the repaired two-sided cutoff theorem
  `cosSq_qeep_truncation_error_le` and `cosSq_paper_oneSided_T_bound_iff` (`eq:T-bound-2`).
* `Papers.arxiv_2110_13584.somma_tail_integral_eq`, `somma_T_bound_iff`, and
  `somma_qeep_truncation_error_le`: exact derivation of Somma's Fourier cutoff bound via
  `lambertWm1` (`eq:T-bound-1`, `main.tex:995-1002`).
-/

public section

namespace Papers.arxiv_2110_13584

open Matrix Cslib.Quantum MeasureTheory Filter
open scoped Topology ComplexOrder InnerProductSpace

/-! ### Helper: antitone tail sum bounded by improper integral -/

/-- For a nonnegative antitone function `g` on `(T, ∞)` that is integrable on `(T, ∞)`,
the tail series `∑' n : ℕ, g (T + 1 + n)` is bounded by `∫ x in Ioi T, g x`. -/
private theorem tsum_nat_add_one_le_integral_Ioi {T : ℕ} {g : ℝ → ℝ}
    (hg_nn : ∀ x, (T : ℝ) < x → 0 ≤ g x)
    (hg_anti : AntitoneOn g (Set.Ioi (T : ℝ)))
    (hg_int : IntegrableOn g (Set.Ioi (T : ℝ)) volume) :
    Summable (fun n : ℕ ↦ g ((T + 1 + n : ℕ) : ℝ)) ∧
      (∑' n : ℕ, g ((T + 1 + n : ℕ) : ℝ)) ≤ ∫ x in Set.Ioi (T : ℝ), g x := by
  have hpart : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, g ((T + 1 + n : ℕ) : ℝ) ≤ ∫ x in Set.Ioi (T : ℝ), g x := by
    intro N
    have hstep : ∀ n : ℕ,
        g ((T + 1 + n : ℕ) : ℝ) ≤
          ∫ x in Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ), g x := by
      intro n
      have hsub : Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ) ⊆ Set.Ioi (T : ℝ) := by
        intro x hx
        have h1 : (T : ℝ) ≤ ((T + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T n
        exact lt_of_le_of_lt h1 hx.1
      have hint_sub : IntegrableOn g (Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ)) volume :=
        hg_int.mono_set hsub
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ g ((T + 1 + n : ℕ) : ℝ))
          (Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ)) volume :=
        integrableOn_const (by simp [Real.volume_Ioc])
      have hle : ∀ x ∈ Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ),
          g ((T + 1 + n : ℕ) : ℝ) ≤ g x := by
        intro x hx
        have hx_gt : (T : ℝ) < x := hsub hx
        have htop_gt : (T : ℝ) < ((T + 1 + n : ℕ) : ℝ) := by
          exact_mod_cast (show T < T + 1 + n by omega)
        have hx_le : x ≤ ((T + 1 + n : ℕ) : ℝ) := by
          have heq : ((T + n + 1 : ℕ) : ℝ) = ((T + 1 + n : ℕ) : ℝ) := by
            exact_mod_cast (show T + n + 1 = T + 1 + n by omega)
          linarith [hx.2]
        exact hg_anti hx_gt htop_gt hx_le
      have hmono := setIntegral_mono_on hconst_int hint_sub measurableSet_Ioc hle
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc] at hmono
      have hlen : (((T + n + 1 : ℕ) : ℝ) - ((T + n : ℕ) : ℝ)) = 1 := by
        push_cast; ring
      rw [hlen, ENNReal.toReal_ofReal zero_le_one, one_smul] at hmono
      exact hmono
    have hsum_int :
        ∑ n ∈ Finset.range N,
            ∫ x in Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ), g x =
          ∫ x in Set.Ioc (T : ℝ) ((T + N : ℕ) : ℝ), g x := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (T : ℝ) ≤ ((T + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right T N
        have h2 : ((T + N : ℕ) : ℝ) ≤ ((T + N + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_succ (T + N)
        have hsub1 : Set.Ioc (T : ℝ) ((T + N : ℕ) : ℝ) ⊆ Set.Ioi (T : ℝ) :=
          fun x hx ↦ hx.1
        have hsub2 : Set.Ioc ((T + N : ℕ) : ℝ) ((T + N + 1 : ℕ) : ℝ) ⊆ Set.Ioi (T : ℝ) :=
          fun x hx ↦ lt_of_le_of_lt h1 hx.1
        rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
          (hg_int.mono_set hsub1) (hg_int.mono_set hsub2), Set.Ioc_union_Ioc_eq_Ioc h1 h2,
          show T + N + 1 = T + (N + 1) by omega]
    calc
      ∑ n ∈ Finset.range N, g ((T + 1 + n : ℕ) : ℝ)
        ≤ ∑ n ∈ Finset.range N,
            ∫ x in Set.Ioc ((T + n : ℕ) : ℝ) ((T + n + 1 : ℕ) : ℝ), g x :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = ∫ x in Set.Ioc (T : ℝ) ((T + N : ℕ) : ℝ), g x := hsum_int
      _ ≤ ∫ x in Set.Ioi (T : ℝ), g x := by
        refine setIntegral_mono_set hg_int ?_ (Eventually.of_forall fun x hx ↦ hx.1)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact hg_nn x hx
  have hsum : Summable (fun n : ℕ ↦ g ((T + 1 + n : ℕ) : ℝ)) :=
    summable_of_sum_range_le
      (fun n ↦ hg_nn _ (by exact_mod_cast (show T < T + 1 + n by omega))) hpart
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hpart⟩

/-- Reindex a symmetric two-sided tail over `{t : ℤ // (T : ℤ) < |t|}` to
`2 * ∑' n : ℕ, h (T + 1 + n)`. -/
private theorem tsum_abs_gt_eq_two_mul {T : ℕ} {h : ℤ → ℝ}
    (heven : ∀ t : ℤ, h (-t) = h t) (hsum : Summable (fun n : ℕ ↦ h ((T + 1 + n : ℕ) : ℤ))) :
    Summable (fun t : {t : ℤ // (T : ℤ) < |t|} ↦ h t.1) ∧
      (∑' t : {t : ℤ // (T : ℤ) < |t|}, h t.1) = 2 * ∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ) := by
  let sPos : Set ℤ := {t : ℤ | (T : ℤ) < t}
  let sNeg : Set ℤ := {t : ℤ | t < -(T : ℤ)}
  let ePos : ℕ ≃ sPos :=
    { toFun := fun n ↦ ⟨((T + 1 + n : ℕ) : ℤ), by change (T : ℤ) < _; omega⟩
      invFun := fun t ↦ (t.1 - (T + 1 : ℤ)).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨t, ht⟩ ↦ by
        have ht' : (T : ℤ) < t := ht
        ext; simp; omega }
  let eNeg : ℕ ≃ sNeg :=
    { toFun := fun n ↦ ⟨-(((T + 1 + n : ℕ) : ℤ)), by change _ < -(T : ℤ); omega⟩
      invFun := fun t ↦ (-t.1 - (T + 1 : ℤ)).toNat
      left_inv := fun n ↦ by simp
      right_inv := fun ⟨t, ht⟩ ↦ by
        have ht' : t < -(T : ℤ) := ht
        ext; simp; omega }
  have hhasPos : HasSum (fun t : sPos ↦ h t.1) (∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) :=
    (ePos.hasSum_iff (f := fun t : sPos ↦ h t.1)).mp hsum.hasSum
  have hhasNeg : HasSum (fun t : sNeg ↦ h t.1) (∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) := by
    refine (eNeg.hasSum_iff (f := fun t : sNeg ↦ h t.1)).mp ?_
    refine hsum.hasSum.congr_fun fun n ↦ ?_
    exact heven ((T + 1 + n : ℕ) : ℤ)
  have hdisj : Disjoint sPos sNeg := Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
    have h1 : (T : ℤ) < t := ht1
    have h2 : t < -(T : ℤ) := ht2
    omega
  have hunion : sPos ∪ sNeg = {t : ℤ | (T : ℤ) < |t|} := by
    ext t
    simp only [Set.mem_union, Set.mem_ofPred_eq, sPos, sNeg, lt_abs]
    constructor <;> rintro (h1 | h2)
    · exact Or.inl h1
    · exact Or.inr (by omega)
    · exact Or.inl h1
    · exact Or.inr (by omega)
  have hhasInd : HasSum ((sPos ∪ sNeg).indicator h)
      ((∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) + ∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) := by
    have h1 : HasSum (sPos.indicator h) (∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) :=
      hasSum_subtype_iff_indicator.mp hhasPos
    have h2 : HasSum (sNeg.indicator h) (∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) :=
      hasSum_subtype_iff_indicator.mp hhasNeg
    simpa only [Set.indicator_union_of_disjoint hdisj] using h1.add h2
  have hhasUnion : HasSum (fun t : {t : ℤ // (T : ℤ) < |t|} ↦ h t.1)
      (2 * ∑' n : ℕ, h ((T + 1 + n : ℕ) : ℤ)) := by
    rw [two_mul]
    rw [hunion] at hhasInd
    exact hasSum_subtype_iff_indicator.mpr hhasInd
  exact ⟨hhasUnion.summable, hhasUnion.tsum_eq⟩

/-! ### Appendix B.1: Alternative `cos²` indicator function (`subsec:altInd`, `main.tex:940-969`) -/

/-- Alternative `cos²` QEEP indicator function (`eq:f_j2`, `main.tex:944-946`):
`f(w) = cos²(π w / (2 η))` for `-η < w < η` and `0` otherwise. -/
noncomputable def cosSqIndicator (η w : ℝ) : ℝ :=
  if -η < w ∧ w < η then (Real.cos (Real.pi * w / (2 * η))) ^ 2 else 0

/-- Unfolding identity for `cosSqIndicator`. -/
theorem cosSqIndicator_eq (η w : ℝ) :
    cosSqIndicator η w =
      if -η < w ∧ w < η then (Real.cos (Real.pi * w / (2 * η))) ^ 2 else 0 := by
  rfl

/-- `cosSqIndicator η` is a valid `QEEPIndicator η` for every `η > 0` (`main.tex:948`). -/
theorem cosSqIndicator_isQEEPIndicator {η : ℝ} (hη : 0 < η) :
    QEEPIndicator η (cosSqIndicator η) := by
  refine ⟨hη, ?_, ?_, ?_⟩
  · intro w
    dsimp [cosSqIndicator]
    split_ifs
    · have hlo := Real.neg_one_le_cos (Real.pi * w / (2 * η))
      have hhi := Real.cos_le_one (Real.pi * w / (2 * η))
      exact ⟨sq_nonneg _, by nlinarith⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro w hw
    simp only [cosSqIndicator]
    split_ifs with h
    · exact (hw h).elim
    · rfl
  · intro w ⟨hw0, hwη⟩
    by_cases hw_eq0 : w = 0
    · rw [hw_eq0]
      have h0 : -η < (0 : ℝ) ∧ (0 : ℝ) < η := ⟨by linarith, hη⟩
      simp [cosSqIndicator, h0]
    · by_cases hw_eqη : w = η
      · rw [hw_eqη]
        have h0 : -η < (0 : ℝ) ∧ (0 : ℝ) < η := ⟨by linarith, hη⟩
        simp [cosSqIndicator, h0]
      · have hpos : 0 < w := lt_of_le_of_ne hw0 (Ne.symm hw_eq0)
        have hlt : w < η := lt_of_le_of_ne hwη hw_eqη
        have h1 : -η < w ∧ w < η := ⟨by linarith, hlt⟩
        have h2 : -η < w - η ∧ w - η < η := ⟨by linarith, by linarith⟩
        simp only [cosSqIndicator, h1, h2, and_self, ite_true]
        have hshift :
            Real.pi * (w - η) / (2 * η) = Real.pi * w / (2 * η) - Real.pi / 2 := by
          field_simp [hη.ne']
        rw [hshift, Real.cos_sub_pi_div_two]
        exact Real.cos_sq_add_sin_sq _

/-- `cosSqIndicator η` is even. -/
theorem cosSqIndicator_even (η w : ℝ) : cosSqIndicator η (-w) = cosSqIndicator η w := by
  dsimp [cosSqIndicator]
  have hiff : (-η < -w ∧ -w < η) ↔ (-η < w ∧ w < η) := by
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  by_cases h : -η < w ∧ w < η
  · have h' : -η < -w ∧ -w < η := hiff.mpr h
    simp only [h, h']
    rw [show Real.pi * -w / (2 * η) = -(Real.pi * w / (2 * η)) by ring, Real.cos_neg]
  · have h' : ¬(-η < -w ∧ -w < η) := mt hiff.mp h
    simp only [h, h', ite_false]

/-- `cosSqIndicator η` is continuous everywhere on `ℝ`. -/
theorem cosSqIndicator_continuous {η : ℝ} (hη : 0 < η) : Continuous (cosSqIndicator η) := by
  have heq : cosSqIndicator η = fun w ↦
      if |w| ≤ η then (Real.cos (Real.pi * w / (2 * η))) ^ 2 else 0 := by
    ext w
    dsimp [cosSqIndicator]
    by_cases hlt : -η < w ∧ w < η
    · have hle : |w| ≤ η := abs_le.mpr ⟨hlt.1.le, hlt.2.le⟩
      simp [hlt, hle]
    · by_cases hle : |w| ≤ η
      · have hbd : w = η ∨ w = -η := by
          have ⟨h1, h2⟩ := abs_le.mp hle
          by_contra hne
          push Not at hne
          exact hlt ⟨lt_of_le_of_ne h1 (Ne.symm hne.2), lt_of_le_of_ne h2 hne.1⟩
        simp only [hlt, ite_false, hle, ite_true]
        rcases hbd with hw_eq | hw_eq
        · rw [hw_eq, show Real.pi * η / (2 * η) = Real.pi / 2 by field_simp [hη.ne'],
            Real.cos_pi_div_two]; norm_num
        · rw [hw_eq, show Real.pi * (-η) / (2 * η) = -(Real.pi / 2) by field_simp [hη.ne'],
            Real.cos_neg, Real.cos_pi_div_two]; norm_num
      · simp [hlt, hle]
  rw [heq]
  have hcont_in : Continuous (fun w : ℝ ↦ (Real.cos (Real.pi * w / (2 * η))) ^ 2) := by
    fun_prop
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hlt : |w| < η
  · have hmem : {x : ℝ | |x| ≤ η} ∈ 𝓝 w := by
      have hopen : IsOpen {x : ℝ | |x| < η} := isOpen_lt continuous_abs continuous_const
      exact Filter.mem_of_superset (hopen.mem_nhds hlt) fun x (hx : |x| < η) ↦ le_of_lt hx
    refine (hcont_in.continuousAt).congr ?_
    filter_upwards [hmem] with x hx
    simp [hx]
  · by_cases hgt : η < |w|
    · have hmem : {x : ℝ | η < |x|} ∈ 𝓝 w :=
        (isOpen_lt continuous_const continuous_abs).mem_nhds hgt
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hmem] with x hx
      simp [not_le.mpr hx]
    · have hbd : |w| = η := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
      have hval : (Real.cos (Real.pi * w / (2 * η))) ^ 2 = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hbd with hw_eq | hw_eq
        · rw [hw_eq, show Real.pi * η / (2 * η) = Real.pi / 2 by field_simp [hη.ne'],
            Real.cos_pi_div_two]; norm_num
        · rw [hw_eq, show Real.pi * (-η) / (2 * η) = -(Real.pi / 2) by field_simp [hη.ne'],
            Real.cos_neg, Real.cos_pi_div_two]; norm_num
      rw [ContinuousAt, ite_eq_left_iff.mpr fun h ↦ (h hbd.le).elim, hval]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hcont_at :
          Tendsto (fun x : ℝ ↦ (Real.cos (Real.pi * x / (2 * η))) ^ 2) (𝓝 w) (𝓝 0) := by
        simpa [hval] using (hcont_in.continuousAt (x := w)).tendsto
      filter_upwards [Metric.tendsto_nhds.mp hcont_at ε hε] with x hx
      split_ifs
      · exact hx
      · simpa using hε

/-- Exact zero-frequency Fourier coefficient of `cosSqIndicator η` (`main.tex:952`):
`F(0) = η / (2 π)`. -/
theorem cosSqIndicator_fourier_zero {η : ℝ} (hη : 0 < η) :
    paperFourier (fun w ↦ (cosSqIndicator η w : ℂ)) 0 = ((η / (2 * Real.pi) : ℝ) : ℂ) := by
  simp only [paperFourier_eq, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
  have hreal : ∫ w : ℝ, (cosSqIndicator η w : ℂ) = ((∫ w : ℝ, cosSqIndicator η w : ℝ) : ℂ) :=
    integral_ofReal
  rw [hreal]
  have hint_real : ∫ w : ℝ, cosSqIndicator η w = η := by
    have hsplit :
        ∫ w : ℝ, cosSqIndicator η w =
          ∫ w in Set.Ioc (-η) η, (Real.cos (Real.pi * w / (2 * η))) ^ 2 := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      ext w
      by_cases hw : w ∈ Set.Ioc (-η) η
      · simp only [Set.indicator_of_mem hw, cosSqIndicator]
        by_cases hlt : w < η
        · simp [hw.1, hlt]
        · have heq : w = η := le_antisymm hw.2 (not_lt.mp hlt)
          rw [heq]
          simp only [lt_self_iff_false, and_false, ite_false]
          rw [show Real.pi * η / (2 * η) = Real.pi / 2 by field_simp [hη.ne'],
            Real.cos_pi_div_two]; norm_num
      · simp only [Set.indicator_of_notMem hw, cosSqIndicator]
        have hnot : ¬(-η < w ∧ w < η) := fun h ↦ hw ⟨h.1, h.2.le⟩
        simp [hnot]
    rw [hsplit, ← intervalIntegral.integral_of_le (by linarith)]
    let G : ℝ → ℝ := fun w ↦ w / 2 + (η / (2 * Real.pi)) * Real.sin (Real.pi * w / η)
    have hderiv : ∀ w ∈ Set.uIcc (-η) η,
        HasDerivAt G ((Real.cos (Real.pi * w / (2 * η))) ^ 2) w := by
      intro w _
      have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) w := (hasDerivAt_id w).div_const 2
      have hlin : HasDerivAt (fun x : ℝ ↦ Real.pi * x / η) (Real.pi / η) w := by
        simpa using ((hasDerivAt_id w).const_mul Real.pi).div_const η
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin (Real.pi * x / η))
          (Real.cos (Real.pi * w / η) * (Real.pi / η)) w :=
        (Real.hasDerivAt_sin _).comp w hlin
      have h2 := hsin.const_mul (η / (2 * Real.pi))
      convert h1.add h2 using 1
      have hhalf : Real.pi * w / η = 2 * (Real.pi * w / (2 * η)) := by ring
      rw [hhalf, Real.cos_two_mul]
      field_simp [hη.ne', Real.pi_ne_zero]
      ring
    have hint : IntervalIntegrable (fun w ↦ (Real.cos (Real.pi * w / (2 * η))) ^ 2) volume (-η) η :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hs1 : Real.pi * η / η = Real.pi := by field_simp [hη.ne']
    simp only [G, mul_neg, neg_div, hs1, Real.sin_neg, Real.sin_pi]
    ring
  rw [hint_real]
  push_cast
  ring

/-- Exact nonzero-frequency Fourier transform of `cosSqIndicator η` (`main.tex:951-953`):
for `t ≠ 0, ±π/η`, `F(t) = π sin(t η) / (2 t π² - 2 t³ η²)`. -/
theorem cosSqIndicator_fourier_ne {η t : ℝ} (hη : 0 < η)
    (ht0 : t ≠ 0) (htp : t ≠ Real.pi / η) (htm : t ≠ -(Real.pi / η)) :
    paperFourier (fun w ↦ (cosSqIndicator η w : ℂ)) t =
      ((Real.pi * Real.sin (t * η) / (2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2) : ℝ) : ℂ) := by
  have htp_ne : t + Real.pi / η ≠ 0 := fun h ↦ htm (by linarith)
  have htm_ne : t - Real.pi / η ≠ 0 := sub_ne_zero.mpr htp
  -- Reduce the integral over `ℝ` to `[-η, η]` and take real/imaginary parts.
  have hint_eq :
      ∫ w : ℝ, (cosSqIndicator η w : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) =
        ((∫ w in (-η)..η, (Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.cos (t * w) : ℝ) : ℂ) := by
    have hsplit :
        ∫ w : ℝ, (cosSqIndicator η w : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) =
          ∫ w in Set.Ioc (-η) η,
            ((Real.cos (Real.pi * w / (2 * η))) ^ 2 : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) := by
      rw [← integral_indicator measurableSet_Ioc]
      congr 1
      ext w
      by_cases hw : w ∈ Set.Ioc (-η) η
      · simp only [Set.indicator_of_mem hw, cosSqIndicator]
        by_cases hlt : w < η
        · simp [hw.1, hlt]
        · have heq : w = η := le_antisymm hw.2 (not_lt.mp hlt)
          rw [heq]
          simp only [lt_self_iff_false, and_false, ite_false, Complex.ofReal_zero, zero_mul]
          rw [show Real.pi * η / (2 * η) = Real.pi / 2 by field_simp [hη.ne'],
            Real.cos_pi_div_two]
          simp
      · simp only [Set.indicator_of_notMem hw, cosSqIndicator]
        have hnot : ¬(-η < w ∧ w < η) := fun h ↦ hw ⟨h.1, h.2.le⟩
        simp [hnot]
    rw [hsplit, ← intervalIntegral.integral_of_le (by linarith)]
    have heuler : ∀ w : ℝ,
        ((Real.cos (Real.pi * w / (2 * η))) ^ 2 : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (w : ℂ)) =
          (((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.cos (t * w) : ℝ) : ℂ) +
            (-(((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w) : ℝ) : ℂ)) *
              Complex.I := by
      intro w
      rw [show -Complex.I * (t : ℂ) * (w : ℂ) = ((-(t * w) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
      push_cast
      ring
    simp_rw [heuler]
    have hc1 : IntervalIntegrable
        (fun w : ℝ ↦ (((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.cos (t * w) : ℝ) : ℂ))
        volume (-η) η :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have hc2 : IntervalIntegrable
        (fun w : ℝ ↦ (-(((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w) : ℝ) : ℂ)) *
          Complex.I) volume (-η) η :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_ofReal]
    have hodd :
        ∫ w in (-η)..η,
          (-(((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w) : ℝ) : ℂ)) *
            Complex.I = 0 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
        intervalIntegral.integral_ofReal]
      have hodd_real :
          ∫ w in (-η)..η, (Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w) = 0 := by
        have hcomp := intervalIntegral.integral_comp_neg
          (fun w : ℝ ↦ (Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w)) (a := -η) (b := η)
        simp only [neg_neg] at hcomp
        have hneg_fn :
            (fun w : ℝ ↦ (Real.cos (Real.pi * -w / (2 * η))) ^ 2 * Real.sin (t * -w)) =
              fun w : ℝ ↦ -((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.sin (t * w)) := by
          ext w
          rw [show Real.pi * -w / (2 * η) = -(Real.pi * w / (2 * η)) by ring, Real.cos_neg,
            mul_neg, Real.sin_neg]
          ring
        rw [hneg_fn, intervalIntegral.integral_neg] at hcomp
        linarith
      simp [hodd_real]
    rw [hodd, add_zero]
  -- Evaluate the real cosine integral via FTC.
  let G : ℝ → ℝ := fun w ↦
    (1 / (2 * t)) * Real.sin (t * w) +
      (1 / (4 * (t + Real.pi / η))) * Real.sin ((t + Real.pi / η) * w) +
      (1 / (4 * (t - Real.pi / η))) * Real.sin ((t - Real.pi / η) * w)
  have hderiv : ∀ w ∈ Set.uIcc (-η) η,
      HasDerivAt G ((Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.cos (t * w)) w := by
    intro w _
    have hd1 : HasDerivAt (fun x ↦ (1 / (2 * t)) * Real.sin (t * x))
        ((1 / (2 * t)) * (Real.cos (t * w) * t)) w :=
      ((Real.hasDerivAt_sin _).comp w (by simpa using (hasDerivAt_id w).const_mul t)).const_mul _
    have hd2 : HasDerivAt
        (fun x ↦ (1 / (4 * (t + Real.pi / η))) * Real.sin ((t + Real.pi / η) * x))
        ((1 / (4 * (t + Real.pi / η))) *
          (Real.cos ((t + Real.pi / η) * w) * (t + Real.pi / η))) w :=
      ((Real.hasDerivAt_sin _).comp w
        (by simpa using (hasDerivAt_id w).const_mul (t + Real.pi / η))).const_mul _
    have hd3 : HasDerivAt
        (fun x ↦ (1 / (4 * (t - Real.pi / η))) * Real.sin ((t - Real.pi / η) * x))
        ((1 / (4 * (t - Real.pi / η))) *
          (Real.cos ((t - Real.pi / η) * w) * (t - Real.pi / η))) w :=
      ((Real.hasDerivAt_sin _).comp w
        (by simpa using (hasDerivAt_id w).const_mul (t - Real.pi / η))).const_mul _
    convert (hd1.add hd2).add hd3 using 1
    have hcos_sq : (Real.cos (Real.pi * w / (2 * η))) ^ 2 =
        (1 + Real.cos (Real.pi * w / η)) / 2 := by
      have h2 := Real.cos_two_mul (Real.pi * w / (2 * η))
      rw [show 2 * (Real.pi * w / (2 * η)) = Real.pi * w / η by ring] at h2
      linarith
    have hprod : Real.cos (Real.pi * w / η) * Real.cos (t * w) =
        (Real.cos ((t + Real.pi / η) * w) + Real.cos ((t - Real.pi / η) * w)) / 2 := by
      have ha : (t + Real.pi / η) * w = t * w + Real.pi * w / η := by ring
      have hb : (t - Real.pi / η) * w = t * w - Real.pi * w / η := by ring
      rw [ha, hb, Real.cos_add, Real.cos_sub]
      ring
    have hcancel : ∀ a b : ℝ, a ≠ 0 → 1 / (4 * a) * (b * a) = b / 4 := fun a b ha ↦ by
      field_simp [ha]
    have hc1 : (1 / (2 * t)) * (Real.cos (t * w) * t) = Real.cos (t * w) / 2 := by
      field_simp [ht0]
    have hc2 : (1 / (4 * (t + Real.pi / η))) *
        (Real.cos ((t + Real.pi / η) * w) * (t + Real.pi / η)) =
        Real.cos ((t + Real.pi / η) * w) / 4 := hcancel _ _ htp_ne
    have hc3 : (1 / (4 * (t - Real.pi / η))) *
        (Real.cos ((t - Real.pi / η) * w) * (t - Real.pi / η)) =
        Real.cos ((t - Real.pi / η) * w) / 4 := hcancel _ _ htm_ne
    rw [hcos_sq, hc1, hc2, hc3]
    linarith [hprod]
  have hint_real :
      ∫ w in (-η)..η, (Real.cos (Real.pi * w / (2 * η))) ^ 2 * Real.cos (t * w) =
        2 * Real.pi * (Real.pi * Real.sin (t * η) / (2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have harg1 : (t + Real.pi / η) * η = t * η + Real.pi := by field_simp [hη.ne']
    have harg2 : (t - Real.pi / η) * η = t * η - Real.pi := by field_simp [hη.ne']
    have htp_eta : t * η + Real.pi ≠ 0 := by
      intro h0
      apply htp_ne
      have : t + Real.pi / η = (t * η + Real.pi) / η := by field_simp [hη.ne']
      rw [this, h0, zero_div]
    have htm_eta : t * η - Real.pi ≠ 0 := by
      intro h0
      apply htm_ne
      have : t - Real.pi / η = (t * η - Real.pi) / η := by field_simp [hη.ne']
      rw [this, h0, zero_div]
    have hdenom_ne : 2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2 ≠ 0 := by
      have hfac : 2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2 =
          -2 * t * η ^ 2 * (t + Real.pi / η) * (t - Real.pi / η) := by
        field_simp [hη.ne']; ring
      rw [hfac]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0)
        (pow_ne_zero 2 hη.ne')) htp_ne) htm_ne
    have hsq_ne : Real.pi ^ 2 - t ^ 2 * η ^ 2 ≠ 0 := by
      intro h0
      apply hdenom_ne
      have : 2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2 = 2 * t * (Real.pi ^ 2 - t ^ 2 * η ^ 2) := by
        ring
      rw [this, h0, mul_zero]
    simp only [G, mul_neg, harg1, harg2, Real.sin_neg, Real.sin_add_pi, Real.sin_sub_pi]
    have hsum_frac :
        1 / (t + Real.pi / η) + 1 / (t - Real.pi / η) =
          2 * t * η ^ 2 / (t ^ 2 * η ^ 2 - Real.pi ^ 2) := by
      have h1 : t + Real.pi / η = (t * η + Real.pi) / η := by field_simp [hη.ne']
      have h2 : t - Real.pi / η = (t * η - Real.pi) / η := by field_simp [hη.ne']
      have hsq_ne' : t ^ 2 * η ^ 2 - Real.pi ^ 2 ≠ 0 := by
        intro h0; exact hsq_ne (by linarith)
      rw [h1, h2]
      field_simp [hη.ne', htp_eta, htm_eta, hsq_ne']
      ring
    have hcomb :
        1 / (2 * t) * Real.sin (t * η) + -(1 / (4 * (t + Real.pi / η)) * Real.sin (t * η)) +
            -(1 / (4 * (t - Real.pi / η)) * Real.sin (t * η)) -
          (-(1 / (2 * t) * Real.sin (t * η)) + - -(1 / (4 * (t + Real.pi / η)) * Real.sin (t * η)) +
            - -(1 / (4 * (t - Real.pi / η)) * Real.sin (t * η))) =
          Real.sin (t * η) *
            (1 / t - (1 / 2) * (1 / (t + Real.pi / η) + 1 / (t - Real.pi / η))) := by
      have h4 : ∀ x : ℝ, 1 / (4 * x) = (1 / 4) * (1 / x) := fun x ↦ by ring
      have h2 : 1 / (2 * t) = (1 / 2) * (1 / t) := by ring
      rw [h4, h4, h2]
      ring
    rw [hcomb, hsum_frac]
    have hsq_ne' : t ^ 2 * η ^ 2 - Real.pi ^ 2 ≠ 0 := by intro h0; exact hsq_ne (by linarith)
    field_simp [ht0, hsq_ne', hdenom_ne]
    ring
  rw [paperFourier_eq, hint_eq, hint_real]
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  push_cast
  field_simp [hpi]

/-- Explicit upper bound on the Fourier coefficients of `cosSqIndicator η` for `t > π / η`
(`main.tex:957`): `‖F(t)‖ ≤ (1 / (2 π)) * (1 / (t³ η² / π² - t)) = π / (2 (t³ η² - t π²))`. -/
theorem cosSqIndicator_fourier_bound {η t : ℝ} (hη : 0 < η) (ht : Real.pi / η < t) :
    ‖paperFourier (fun w ↦ (cosSqIndicator η w : ℂ)) t‖ ≤
      (1 / (2 * Real.pi)) * (1 / (t ^ 3 * η ^ 2 / Real.pi ^ 2 - t)) := by
  have ht_pos : 0 < t := lt_trans (div_pos Real.pi_pos hη) ht
  have ht0 : t ≠ 0 := ht_pos.ne'
  have htp : t ≠ Real.pi / η := ne_of_gt ht
  have htm : t ≠ -(Real.pi / η) := by linarith [div_pos Real.pi_pos hη]
  rw [cosSqIndicator_fourier_ne hη ht0 htp htm, Complex.norm_real, Real.norm_eq_abs]
  have hpos_d : 0 < 2 * t ^ 3 * η ^ 2 - 2 * t * Real.pi ^ 2 := by
    have h1 : Real.pi < t * η := (div_lt_iff₀ hη).mp ht
    have h2 : Real.pi ^ 2 < (t * η) ^ 2 := by nlinarith [Real.pi_pos]
    have : 2 * t ^ 3 * η ^ 2 - 2 * t * Real.pi ^ 2 = 2 * t * ((t * η) ^ 2 - Real.pi ^ 2) := by
      ring
    rw [this]
    exact mul_pos (by positivity) (sub_pos.mpr h2)
  have hrhs_eq :
      (1 / (2 * Real.pi)) * (1 / (t ^ 3 * η ^ 2 / Real.pi ^ 2 - t)) =
        Real.pi / (2 * t ^ 3 * η ^ 2 - 2 * t * Real.pi ^ 2) := by
    have hne : t ^ 3 * η ^ 2 / Real.pi ^ 2 - t ≠ 0 := by
      intro h0
      have hmul : 2 * t ^ 3 * η ^ 2 - 2 * t * Real.pi ^ 2 =
          2 * Real.pi ^ 2 * (t ^ 3 * η ^ 2 / Real.pi ^ 2 - t) := by
        field_simp [Real.pi_ne_zero]
      rw [h0, mul_zero] at hmul
      linarith
    field_simp [Real.pi_ne_zero, hne, hpos_d.ne']
  rw [hrhs_eq, abs_div, abs_mul, abs_of_pos Real.pi_pos,
    show |2 * t * Real.pi ^ 2 - 2 * t ^ 3 * η ^ 2| = 2 * t ^ 3 * η ^ 2 - 2 * t * Real.pi ^ 2 by
      rw [← neg_sub, abs_neg, abs_of_pos hpos_d]]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _)) hpos_d.le

/-- Exact improper integral evaluation (`main.tex:961-962`): for `T > π / η`,
`(1 / (2 π)) ∫_T^∞ (π² / (t³ η² - t π²)) dt = (1 / (4 π)) log (η² T² / (η² T² - π²))`. -/
theorem cosSq_tail_integral_eq {η T : ℝ} (hη : 0 < η) (hT : Real.pi / η < T) :
    (1 / (2 * Real.pi)) * ∫ t in Set.Ioi T, Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2) =
      (1 / (4 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) := by
  have hT_pos : 0 < T := lt_trans (div_pos Real.pi_pos hη) hT
  have hpos_val : ∀ t, T ≤ t → 0 < t ^ 2 * η ^ 2 - Real.pi ^ 2 := by
    intro t ht
    have h1 : Real.pi < t * η := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hT ht)
    nlinarith [Real.pi_pos]
  let F : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)
  have hderiv : ∀ t ∈ Set.Ioi T,
      HasDerivAt F (Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := lt_trans hT_pos ht
    have hnum_pos : 0 < t ^ 2 * η ^ 2 - Real.pi ^ 2 := hpos_val t (le_of_lt ht)
    have hq_pos : 0 < (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2 :=
      div_pos hnum_pos (sq_pos_of_pos ht_pos)
    have hinner : HasDerivAt (fun x : ℝ ↦ η ^ 2 - Real.pi ^ 2 * x ^ (-2 : ℤ))
        (2 * Real.pi ^ 2 / t ^ 3) t := by
      have hz := hasDerivAt_zpow (-2 : ℤ) t (Or.inl ht_pos.ne')
      have h1 := (hz.const_mul (Real.pi ^ 2)).const_sub (η ^ 2)
      convert h1 using 1
      have : t ^ (-2 - 1 : ℤ) = (t ^ 3)⁻¹ := by
        rw [show (-2 - 1 : ℤ) = -(3 : ℕ) by norm_num, _root_.zpow_neg, zpow_natCast]
      rw [this]
      field_simp [ht_pos.ne']
      ring
    have heq_on : (fun x : ℝ ↦ (x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2) =ᶠ[𝓝 t]
        (fun x : ℝ ↦ η ^ 2 - Real.pi ^ 2 * x ^ (-2 : ℤ)) := by
      filter_upwards [(isOpen_Ioi.mem_nhds ht_pos)] with x hx
      have hx0 : x ≠ 0 := ne_of_gt hx
      rw [show x ^ (-2 : ℤ) = (x ^ 2)⁻¹ by rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num,
        _root_.zpow_neg, zpow_natCast]]
      field_simp [hx0]
    have hq_deriv : HasDerivAt (fun x : ℝ ↦ (x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2)
        (2 * Real.pi ^ 2 / t ^ 3) t :=
      hinner.congr_of_eventuallyEq heq_on
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2))
        ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)) t :=
      hq_deriv.log hq_pos.ne'
    have hF_deriv : HasDerivAt F
        ((1 / 2) * ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2))) t :=
      hlog.const_mul (1 / 2)
    have hval_eq :
        (1 / 2) * ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)) =
          Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2) := by
      have hdenom_ne : t ^ 3 * η ^ 2 - t * Real.pi ^ 2 ≠ 0 := by
        have : t ^ 3 * η ^ 2 - t * Real.pi ^ 2 = t * (t ^ 2 * η ^ 2 - Real.pi ^ 2) := by ring
        rw [this]
        exact (mul_pos ht_pos hnum_pos).ne'
      field_simp [ht_pos.ne', hnum_pos.ne', hdenom_ne]
    rwa [hval_eq] at hF_deriv
  have hcont_at : ContinuousWithinAt F (Set.Ici T) T := by
    have hnum_pos : 0 < T ^ 2 * η ^ 2 - Real.pi ^ 2 := hpos_val T le_rfl
    have hq_pos : 0 < (T ^ 2 * η ^ 2 - Real.pi ^ 2) / T ^ 2 :=
      div_pos hnum_pos (sq_pos_of_pos hT_pos)
    have hdiv_cont : ContinuousAt (fun x : ℝ ↦ (x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2) T :=
      ContinuousAt.div
        ((continuousAt_id.pow 2).mul continuousAt_const |>.sub continuousAt_const)
        (continuousAt_id.pow 2) (sq_pos_of_pos hT_pos).ne'
    have hlog_cont :
        ContinuousAt (fun x : ℝ ↦ Real.log ((x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2)) T :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hq_pos.ne') hdiv_cont
    have h1 : ContinuousAt F T := continuousAt_const.mul hlog_cont
    exact h1.continuousWithinAt
  have htend : Tendsto F atTop (𝓝 ((1 / 2) * Real.log (η ^ 2))) := by
    have hlim_q : Tendsto (fun t : ℝ ↦ (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2) atTop
        (𝓝 (η ^ 2)) := by
      have hev : (fun t : ℝ ↦ (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2) =ᶠ[atTop]
          (fun t : ℝ ↦ η ^ 2 - Real.pi ^ 2 / t ^ 2) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        field_simp [ht.ne']
      refine Tendsto.congr' hev.symm ?_
      have h0 : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / t ^ 2) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_const_nhds.mul
      ((Real.continuousAt_log (sq_pos_of_pos hη).ne').tendsto.comp hlim_q)
  have hint_on : IntegrableOn (fun t : ℝ ↦ Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2))
      (Set.Ioi T) volume := by
    have hnonneg : ∀ t ∈ Set.Ioi T, 0 ≤ Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2) := by
      intro t ht
      have hpos : 0 < t ^ 3 * η ^ 2 - t * Real.pi ^ 2 := by
        have := mul_pos (lt_trans hT_pos ht) (hpos_val t (le_of_lt ht))
        linarith
      exact div_nonneg (sq_nonneg _) hpos.le
    exact integrableOn_Ioi_deriv_of_nonneg hcont_at hderiv hnonneg htend
  have hint_val := integral_Ioi_of_hasDerivAt_of_tendsto hcont_at hderiv hint_on htend
  rw [hint_val]
  have hsub_log :
      (1 / 2) * Real.log (η ^ 2) - F T =
        (1 / 2) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) := by
    dsimp [F]
    rw [← mul_sub, ← Real.log_div (sq_pos_of_pos hη).ne'
      (div_pos (hpos_val T le_rfl) (sq_pos_of_pos hT_pos)).ne']
    congr 2
    field_simp [hT_pos.ne', (hpos_val T le_rfl).ne']
  rw [hsub_log]
  ring

/-- Counterexample to the literal inequality in `main.tex:961` (which drops the factor of `2`
from the two-sided sum `∑_{|t|>T}`): at `η = 1` and `T = 4` (where `4 > π`), even the partial
two-sided sum over `|t| ∈ {5, 6, 7, 8, 9}` strictly exceeds the claimed integral upper bound
`(1 / (4 π)) log (16 / (16 - π²))`. -/
theorem counterexample_cosSq_twoSided_sum_gt_paper_integral :
    let η : ℝ := 1
    let T : ℝ := 4
    Real.pi / η < T ∧
      (1 / (4 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) <
        (1 / (2 * Real.pi)) *
          ∑ k ∈ Finset.Icc (5 : ℕ) 9,
            2 * (Real.pi ^ 2 / ((k : ℝ) ^ 3 * η ^ 2 - (k : ℝ) * Real.pi ^ 2)) := by
  intro η T
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  constructor
  · dsimp [η, T]; linarith
  · -- Show `(1/2) log(16/(16 - π²)) < 2 ∑_{k=5}^9 π² / (k³ - k π²)`.
    suffices h : Real.log (16 / (16 - Real.pi ^ 2)) <
        4 * ∑ k ∈ Finset.Icc (5 : ℕ) 9, Real.pi ^ 2 / ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2) by
      have hpos : 0 < (1 / (4 * Real.pi)) := by positivity
      have hmul := mul_lt_mul_of_pos_left h hpos
      have hlhs : (1 / (4 * Real.pi)) * Real.log (16 / (16 - Real.pi ^ 2)) =
          (1 / (4 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) := by
        dsimp [η, T]; norm_num
      have hrhs :
          (1 / (4 * Real.pi)) *
              (4 * ∑ k ∈ Finset.Icc (5 : ℕ) 9,
                Real.pi ^ 2 / ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2)) =
            (1 / (2 * Real.pi)) *
              ∑ k ∈ Finset.Icc (5 : ℕ) 9,
                2 * (Real.pi ^ 2 / ((k : ℝ) ^ 3 * η ^ 2 - (k : ℝ) * Real.pi ^ 2)) := by
        dsimp [η]
        simp only [one_pow, mul_one]
        rw [← Finset.mul_sum]
        ring
      linarith
    have hlog_lt_one : Real.log (16 / (16 - Real.pi ^ 2)) < 1 := by
      have harg_pos : 0 < 16 / (16 - Real.pi ^ 2) := by
        have : Real.pi ^ 2 < 10 := by nlinarith
        exact div_pos (by norm_num) (by linarith)
      have harg_lt : 16 / (16 - Real.pi ^ 2) < Real.exp 1 := by
        have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hden : (6 : ℝ) < 16 - Real.pi ^ 2 := by nlinarith
        have hfrac : 16 / (16 - Real.pi ^ 2) < 16 / 6 :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
        linarith
      calc
        Real.log (16 / (16 - Real.pi ^ 2)) < Real.log (Real.exp 1) :=
          Real.log_lt_log harg_pos harg_lt
        _ = 1 := Real.log_exp 1
    -- Lower bound each term: for `k ∈ {5..9}`, `π² > 9.85` and `k³ - k π² < k³ - 9.85 k`.
    have hsum_gt : (1 : ℝ) <
        4 * ∑ k ∈ Finset.Icc (5 : ℕ) 9, Real.pi ^ 2 / ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2) := by
      have hpi2_lo : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
      have hpi2_hi : Real.pi ^ 2 < (9.93 : ℝ) := by nlinarith
      have hterm : ∀ k : ℕ, 5 ≤ k →
          (9.85 : ℝ) / ((k : ℝ) ^ 3 - (k : ℝ) * 9.85) <
            Real.pi ^ 2 / ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2) := by
        intro k hk
        have hk' : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hfac1 : (k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2 =
            (k : ℝ) * ((k : ℝ) ^ 2 - Real.pi ^ 2) := by ring
        have hd1 : 0 < (k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2 := by
          rw [hfac1]; exact mul_pos (by linarith) (by nlinarith)
        have hfac2 : (k : ℝ) ^ 3 - (k : ℝ) * 9.85 = (k : ℝ) * ((k : ℝ) ^ 2 - 9.85) := by ring
        have hd2 : 0 < (k : ℝ) ^ 3 - (k : ℝ) * 9.85 := by
          rw [hfac2]; exact mul_pos (by linarith) (by nlinarith)
        rw [div_lt_div_iff₀ hd2 hd1]
        have hprod : 9.85 * ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2) <
            Real.pi ^ 2 * ((k : ℝ) ^ 3 - (k : ℝ) * 9.85) := by
          have hk3 : 0 < (k : ℝ) ^ 3 := pow_pos (by linarith) 3
          nlinarith
        exact hprod
      have h5 := hterm 5 (by omega)
      have h6 := hterm 6 (by omega)
      have h7 := hterm 7 (by omega)
      have h8 := hterm 8 (by omega)
      have h9 := hterm 9 (by omega)
      have hexpand :
          ∑ k ∈ Finset.Icc (5 : ℕ) 9, Real.pi ^ 2 / ((k : ℝ) ^ 3 - (k : ℝ) * Real.pi ^ 2) =
            Real.pi ^ 2 / ((5 : ℝ) ^ 3 - 5 * Real.pi ^ 2) +
            Real.pi ^ 2 / ((6 : ℝ) ^ 3 - 6 * Real.pi ^ 2) +
            Real.pi ^ 2 / ((7 : ℝ) ^ 3 - 7 * Real.pi ^ 2) +
            Real.pi ^ 2 / ((8 : ℝ) ^ 3 - 8 * Real.pi ^ 2) +
            Real.pi ^ 2 / ((9 : ℝ) ^ 3 - 9 * Real.pi ^ 2) := by
        have hset : Finset.Icc (5 : ℕ) 9 = {5, 6, 7, 8, 9} := by decide
        rw [hset]
        norm_num
        ring
      rw [hexpand]
      norm_num at h5 h6 h7 h8 h9
      linarith
    linarith

/-- Repaired two-sided Fourier tail bound for `cosSqIndicator η`: for `T : ℕ` with `π / η < T`,
`∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t‖ ≤ (1 / (2 π)) log (η² T² / (η² T² - π²))`. -/
theorem cosSq_twoSided_tail_le_integral {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : Real.pi / η < (T : ℝ)) :
    let F : ℤ → ℂ := fun t ↦ paperFourier (fun w ↦ (cosSqIndicator η w : ℂ)) (t : ℝ)
    Summable (fun t : ℤ ↦ ‖F t‖) ∧
      (∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖) ≤
        (1 / (2 * Real.pi)) *
          Real.log (η ^ 2 * (T : ℝ) ^ 2 / (η ^ 2 * (T : ℝ) ^ 2 - Real.pi ^ 2)) := by
  intro F
  have hT_pos : (0 : ℝ) < (T : ℝ) := lt_trans (div_pos Real.pi_pos hη) hT
  have hF_even : ∀ t : ℤ, ‖F (-t)‖ = ‖F t‖ := by
    intro t
    have heq : F (-t) = F t := by
      simp only [F, paperFourier_eq]
      congr 1
      have hneg := Measure.integral_comp_mul_left (fun w : ℝ ↦
        (cosSqIndicator η w : ℂ) *
          Complex.exp (-Complex.I * (((-t : ℤ) : ℝ) : ℂ) * (w : ℂ))) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      rw [← hneg]
      congr 1
      ext w
      rw [cosSqIndicator_even]
      congr 2
      push_cast
      ring
    rw [heq]
  let g : ℝ → ℝ := fun x ↦ (1 / (2 * Real.pi)) * (Real.pi ^ 2 / (x ^ 3 * η ^ 2 - x * Real.pi ^ 2))
  have hg_nn : ∀ x, (T : ℝ) < x → 0 ≤ g x := by
    intro x hx
    have hx_gt : Real.pi / η < x := lt_trans hT hx
    have h1 : Real.pi < x * η := (div_lt_iff₀ hη).mp hx_gt
    have hd : 0 < x ^ 3 * η ^ 2 - x * Real.pi ^ 2 := by
      have : x ^ 3 * η ^ 2 - x * Real.pi ^ 2 = x * ((x * η) ^ 2 - Real.pi ^ 2) := by ring
      rw [this]
      exact mul_pos (lt_trans hT_pos hx) (by nlinarith [Real.pi_pos])
    dsimp [g]
    exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hd.le)
  have hg_anti : AntitoneOn g (Set.Ioi (T : ℝ)) := by
    intro x hx y hy hxy
    dsimp [g]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hx_gt : Real.pi / η < x := lt_trans hT hx
    have hx_pos : 0 < x := lt_trans hT_pos hx
    have h1 : Real.pi < x * η := (div_lt_iff₀ hη).mp hx_gt
    have hdx : 0 < x ^ 3 * η ^ 2 - x * Real.pi ^ 2 := by
      have : x ^ 3 * η ^ 2 - x * Real.pi ^ 2 = x * ((x * η) ^ 2 - Real.pi ^ 2) := by ring
      rw [this]
      exact mul_pos hx_pos (by nlinarith [Real.pi_pos])
    refine div_le_div_of_nonneg_left (sq_nonneg _) hdx ?_
    have hdiff :
        (y ^ 3 * η ^ 2 - y * Real.pi ^ 2) - (x ^ 3 * η ^ 2 - x * Real.pi ^ 2) =
          (y - x) * ((y ^ 2 + x * y + x ^ 2) * η ^ 2 - Real.pi ^ 2) := by ring
    have hge : 0 ≤ (y - x) * ((y ^ 2 + x * y + x ^ 2) * η ^ 2 - Real.pi ^ 2) := by
      refine mul_nonneg (sub_nonneg.mpr hxy) ?_
      have hx2 : Real.pi ^ 2 < x ^ 2 * η ^ 2 := by nlinarith [Real.pi_pos]
      have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
      have hxy_nn : 0 ≤ (y ^ 2 + x * y) * η ^ 2 := by positivity
      linarith
    linarith
  have hg_int : IntegrableOn g (Set.Ioi (T : ℝ)) volume := by
    have hbase : IntegrableOn (fun t : ℝ ↦ Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2))
        (Set.Ioi (T : ℝ)) volume := by
      have hpos_val : ∀ t, (T : ℝ) ≤ t → 0 < t ^ 2 * η ^ 2 - Real.pi ^ 2 := by
        intro t ht
        have h1 : Real.pi < t * η := (div_lt_iff₀ hη).mp (lt_of_lt_of_le hT ht)
        nlinarith [Real.pi_pos]
      let Φ : ℝ → ℝ := fun t ↦ (1 / 2) * Real.log ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)
      have hderiv : ∀ t ∈ Set.Ioi (T : ℝ),
          HasDerivAt Φ (Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2)) t := by
        intro t ht
        have ht_pos : 0 < t := lt_trans hT_pos ht
        have hnum_pos : 0 < t ^ 2 * η ^ 2 - Real.pi ^ 2 := hpos_val t (le_of_lt ht)
        have hq_pos : 0 < (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2 :=
          div_pos hnum_pos (sq_pos_of_pos ht_pos)
        have hinner : HasDerivAt (fun x : ℝ ↦ η ^ 2 - Real.pi ^ 2 * x ^ (-2 : ℤ))
            (2 * Real.pi ^ 2 / t ^ 3) t := by
          have hz := hasDerivAt_zpow (-2 : ℤ) t (Or.inl ht_pos.ne')
          convert (hz.const_mul (Real.pi ^ 2)).const_sub (η ^ 2) using 1
          have : t ^ (-2 - 1 : ℤ) = (t ^ 3)⁻¹ := by
            rw [show (-2 - 1 : ℤ) = -(3 : ℕ) by norm_num, _root_.zpow_neg, zpow_natCast]
          rw [this]; field_simp [ht_pos.ne']; ring
        have heq_on : (fun x : ℝ ↦ (x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2) =ᶠ[𝓝 t]
            (fun x : ℝ ↦ η ^ 2 - Real.pi ^ 2 * x ^ (-2 : ℤ)) := by
          filter_upwards [(isOpen_Ioi.mem_nhds ht_pos)] with x hx
          have hx0 : x ≠ 0 := ne_of_gt hx
          rw [show x ^ (-2 : ℤ) = (x ^ 2)⁻¹ by rw [show (-2 : ℤ) = -(2 : ℕ) by norm_num,
            _root_.zpow_neg, zpow_natCast]]
          field_simp [hx0]
        have hlog : HasDerivAt (fun x : ℝ ↦ Real.log ((x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2))
            ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)) t :=
          (hinner.congr_of_eventuallyEq heq_on).log hq_pos.ne'
        have hF_d : HasDerivAt Φ
            ((1 / 2) *
              ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2))) t :=
          hlog.const_mul (1 / 2)
        have hval : (1 / 2) *
              ((2 * Real.pi ^ 2 / t ^ 3) / ((t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2)) =
            Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2) := by
          have hdenom_ne : t ^ 3 * η ^ 2 - t * Real.pi ^ 2 ≠ 0 := by
            have : t ^ 3 * η ^ 2 - t * Real.pi ^ 2 = t * (t ^ 2 * η ^ 2 - Real.pi ^ 2) := by ring
            rw [this]; exact (mul_pos ht_pos hnum_pos).ne'
          field_simp [ht_pos.ne', hnum_pos.ne', hdenom_ne]
        rwa [hval] at hF_d
      have hcont_at : ContinuousWithinAt Φ (Set.Ici (T : ℝ)) (T : ℝ) := by
        have hnum_pos : 0 < (T : ℝ) ^ 2 * η ^ 2 - Real.pi ^ 2 := hpos_val (T : ℝ) le_rfl
        have hq_pos : 0 < ((T : ℝ) ^ 2 * η ^ 2 - Real.pi ^ 2) / (T : ℝ) ^ 2 :=
          div_pos hnum_pos (sq_pos_of_pos hT_pos)
        have hdiv_c : ContinuousAt (fun x : ℝ ↦ (x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2) (T : ℝ) :=
          ContinuousAt.div
            ((continuousAt_id.pow 2).mul continuousAt_const |>.sub continuousAt_const)
            (continuousAt_id.pow 2) (sq_pos_of_pos hT_pos).ne'
        have hlog_c :
            ContinuousAt (fun x : ℝ ↦ Real.log ((x ^ 2 * η ^ 2 - Real.pi ^ 2) / x ^ 2)) (T : ℝ) :=
          ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hq_pos.ne') hdiv_c
        exact (continuousAt_const.mul hlog_c).continuousWithinAt
      have htend : Tendsto Φ atTop (𝓝 ((1 / 2) * Real.log (η ^ 2))) := by
        have hlim_q : Tendsto (fun t : ℝ ↦ (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2) atTop
            (𝓝 (η ^ 2)) := by
          have hev : (fun t : ℝ ↦ (t ^ 2 * η ^ 2 - Real.pi ^ 2) / t ^ 2) =ᶠ[atTop]
              (fun t : ℝ ↦ η ^ 2 - Real.pi ^ 2 / t ^ 2) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
            field_simp [ht.ne']
          refine Tendsto.congr' hev.symm ?_
          have h0 : Tendsto (fun t : ℝ ↦ Real.pi ^ 2 / t ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
          simpa using tendsto_const_nhds.sub h0
        exact tendsto_const_nhds.mul
          ((Real.continuousAt_log (sq_pos_of_pos hη).ne').tendsto.comp hlim_q)
      have hnn : ∀ t ∈ Set.Ioi (T : ℝ),
          0 ≤ Real.pi ^ 2 / (t ^ 3 * η ^ 2 - t * Real.pi ^ 2) := by
        intro t ht
        have hpos : 0 < t ^ 3 * η ^ 2 - t * Real.pi ^ 2 := by
          have := mul_pos (lt_trans hT_pos ht) (hpos_val t (le_of_lt ht))
          linarith
        exact div_nonneg (sq_nonneg _) hpos.le
      exact integrableOn_Ioi_deriv_of_nonneg hcont_at hderiv hnn htend
    exact hbase.const_mul (1 / (2 * Real.pi))
  obtain ⟨hg_sum, hg_le⟩ := tsum_nat_add_one_le_integral_Ioi hg_nn hg_anti hg_int
  have hF_le_g : ∀ n : ℕ, ‖F ((T + 1 + n : ℕ) : ℤ)‖ ≤ g ((T + 1 + n : ℕ) : ℝ) := by
    intro n
    have hgt : Real.pi / η < ((T + 1 + n : ℕ) : ℝ) :=
      lt_of_lt_of_le hT (by exact_mod_cast (show T ≤ T + 1 + n by omega))
    have hb := cosSqIndicator_fourier_bound hη hgt
    have heq : (1 / (2 * Real.pi)) *
        (1 / (((T + 1 + n : ℕ) : ℝ) ^ 3 * η ^ 2 / Real.pi ^ 2 - ((T + 1 + n : ℕ) : ℝ))) =
        g ((T + 1 + n : ℕ) : ℝ) := by
      dsimp [g]
      have hne :
          ((T + 1 + n : ℕ) : ℝ) ^ 3 * η ^ 2 - ((T + 1 + n : ℕ) : ℝ) * Real.pi ^ 2 ≠ 0 := by
        have h1 : Real.pi < ((T + 1 + n : ℕ) : ℝ) * η := (div_lt_iff₀ hη).mp hgt
        have hpos : (0 : ℝ) < ((T + 1 + n : ℕ) : ℝ) :=
          lt_trans hT_pos (by exact_mod_cast (show T < T + 1 + n by omega))
        have : ((T + 1 + n : ℕ) : ℝ) ^ 3 * η ^ 2 - ((T + 1 + n : ℕ) : ℝ) * Real.pi ^ 2 =
            ((T + 1 + n : ℕ) : ℝ) * ((((T + 1 + n : ℕ) : ℝ) * η) ^ 2 - Real.pi ^ 2) := by ring
        rw [this]
        exact (mul_pos hpos (by nlinarith [Real.pi_pos])).ne'
      field_simp [Real.pi_ne_zero, hne]
    rw [← heq]
    simpa [F] using hb
  have hF_tail_nat : Summable (fun n : ℕ ↦ ‖F ((T + 1 + n : ℕ) : ℤ)‖) :=
    hg_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_le_g
  obtain ⟨hF_sub_sum, hF_two⟩ := tsum_abs_gt_eq_two_mul (h := fun t : ℤ ↦ ‖F t‖) hF_even hF_tail_nat
  -- Extend summability from the tail `{t // T < |t|}` to all `t : ℤ`.
  have hF_all : Summable (fun t : ℤ ↦ ‖F t‖) := by
    let S : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
    have hcomp : ∀ t : ℤ, t ∉ S ↔ (T : ℤ) < |t| := by
      intro t; simp only [S, Finset.mem_Icc, not_and_or, not_le, lt_abs]; omega
    rw [← Finset.summable_compl_iff S]
    exact (Equiv.subtypeEquivRight hcomp).summable_iff.mpr hF_sub_sum
  refine ⟨hF_all, ?_⟩
  rw [hF_two]
  have hint_g : ∫ x in Set.Ioi (T : ℝ), g x =
      (1 / (4 * Real.pi)) *
        Real.log (η ^ 2 * (T : ℝ) ^ 2 / (η ^ 2 * (T : ℝ) ^ 2 - Real.pi ^ 2)) := by
    dsimp [g]
    rw [integral_const_mul]
    exact cosSq_tail_integral_eq hη hT
  calc
    2 * ∑' n : ℕ, ‖F ((T + 1 + n : ℕ) : ℤ)‖
      ≤ 2 * ∑' n : ℕ, g ((T + 1 + n : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (hF_tail_nat.tsum_le_tsum hF_le_g hg_sum) (by norm_num)
    _ ≤ 2 * ∫ x in Set.Ioi (T : ℝ), g x :=
        mul_le_mul_of_nonneg_left hg_le (by norm_num)
    _ = (1 / (2 * Real.pi)) *
          Real.log (η ^ 2 * (T : ℝ) ^ 2 / (η ^ 2 * (T : ℝ) ^ 2 - Real.pi ^ 2)) := by
        rw [hint_g]; ring

/-- Algebraic equivalence for the repaired two-sided `cos²` cutoff: for `0 < η`, `0 < ε`,
and `T > π / η`,
`(1 / (2 π)) log (η² T² / (η² T² - π²)) ≤ ε η / 4 ↔
 (π / η) * exp (π η ε / 4) / √(exp (π η ε / 2) - 1) ≤ T`. -/
theorem cosSq_repaired_T_bound_iff {η ε T : ℝ} (hη : 0 < η) (hε : 0 < ε) (hT : Real.pi / η < T) :
    (1 / (2 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤ ε * η / 4 ↔
      (Real.pi / η) *
        (Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1)) ≤ T := by
  have hT_pos : 0 < T := lt_trans (div_pos Real.pi_pos hη) hT
  have hden_pos : 0 < η ^ 2 * T ^ 2 - Real.pi ^ 2 := by
    have h1 : Real.pi < T * η := (div_lt_iff₀ hη).mp hT
    nlinarith [Real.pi_pos]
  have harg_pos : 0 < η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2) :=
    div_pos (by positivity) hden_pos
  have hexp_gt1 : 1 < Real.exp (Real.pi * η * ε / 2) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  have hexp_sub_pos : 0 < Real.exp (Real.pi * η * ε / 2) - 1 := sub_pos.mpr hexp_gt1
  have hrhs_nn : 0 ≤ (Real.pi / η) *
      (Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1)) := by
    positivity
  have hstep1 :
      (1 / (2 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤ ε * η / 4 ↔
        η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2) ≤ Real.exp (Real.pi * η * ε / 2) := by
    constructor
    · intro h
      have hlog : Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤
          Real.pi * η * ε / 2 := by
        have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 * Real.pi)
        have hlhs : (2 * Real.pi) *
            ((1 / (2 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2))) =
            Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) := by
          field_simp [Real.pi_ne_zero]
        linarith
      simpa [Real.exp_log harg_pos] using Real.exp_le_exp.mpr hlog
    · intro h
      have hlog := Real.log_le_log harg_pos h
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hr : (1 / (2 * Real.pi)) * (Real.pi * η * ε / 2) = ε * η / 4 := by
        field_simp [Real.pi_ne_zero]; ring
      linarith
  rw [hstep1, div_le_iff₀ hden_pos]
  have hsq_iff :
      (Real.pi / η) *
          (Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1)) ≤ T ↔
        ((Real.pi / η) *
          (Real.exp (Real.pi * η * ε / 4) /
            Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1))) ^ 2 ≤ T ^ 2 := by
    constructor
    · intro h; exact pow_le_pow_left₀ hrhs_nn h 2
    · intro h
      nlinarith [sq_nonneg (T - (Real.pi / η) *
        (Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1)))]
  rw [hsq_iff]
  have hsq_eq :
      ((Real.pi / η) *
          (Real.exp (Real.pi * η * ε / 4) /
            Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1))) ^ 2 =
        Real.pi ^ 2 * Real.exp (Real.pi * η * ε / 2) /
          (η ^ 2 * (Real.exp (Real.pi * η * ε / 2) - 1)) := by
    rw [mul_pow, div_pow, div_pow, Real.sq_sqrt hexp_sub_pos.le,
      ← Real.exp_nat_mul, show (2 : ℕ) * (Real.pi * η * ε / 4) = Real.pi * η * ε / 2 by
        push_cast; ring]
    field_simp [hη.ne', hexp_sub_pos.ne']
  rw [hsq_eq, div_le_iff₀ (mul_pos (sq_pos_of_pos hη) hexp_sub_pos)]
  constructor <;> intro h <;> nlinarith

/-- Exact algebraic equivalence for the paper's one-sided formula (`eq:T-bound-2`, `main.tex:967`):
for `0 < η`, `0 < ε`, and `T > π / η`,
`(1 / (4 π)) log (η² T² / (η² T² - π²)) ≤ ε η / 4 ↔
 (π / η) * exp (π η ε / 2) / √(exp (π η ε) - 1) ≤ T`. -/
theorem cosSq_paper_oneSided_T_bound_iff {η ε T : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hT : Real.pi / η < T) :
    (1 / (4 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤ ε * η / 4 ↔
      (Real.pi / η) *
        (Real.exp (Real.pi * η * ε / 2) / Real.sqrt (Real.exp (Real.pi * η * ε) - 1)) ≤ T := by
  have h := cosSq_repaired_T_bound_iff hη (by positivity : 0 < 2 * ε) hT
  have hlhs :
      (1 / (4 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤ ε * η / 4 ↔
        (1 / (2 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) ≤
          2 * ε * η / 4 := by
    have hhalf :
        (1 / (2 * Real.pi)) * Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2)) =
          2 * ((1 / (4 * Real.pi)) *
            Real.log (η ^ 2 * T ^ 2 / (η ^ 2 * T ^ 2 - Real.pi ^ 2))) := by
      ring
    rw [hhalf]
    constructor <;> intro h1 <;> linarith
  have hrhs1 : Real.pi * η * (2 * ε) / 4 = Real.pi * η * ε / 2 := by ring
  have hrhs2 : Real.pi * η * (2 * ε) / 2 = Real.pi * η * ε := by ring
  rw [hrhs1, hrhs2] at h
  exact hlhs.trans h

/-- Complete end-to-end Fourier truncation error guarantee for the alternative `cos²` indicator
(`subsec:altInd`, repaired two-sided cutoff): for `0 < η ≤ 1`, `ε > 0`, `M = ⌊1/η⌋`, and any
`T : ℕ` exceeding the repaired cutoff `(π / η) exp(π η ε / 4) / √(exp(π η ε / 2) - 1)`,
the truncated vector satisfies `∑_{j=0}^M ‖(p_j : ℂ) - p'_j‖ ≤ ε / 2`. -/
theorem cosSq_qeep_truncation_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ)
    (hspec : ∀ i, |hH.eigenvalues i| ≤ 1 / 2)
    {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε)
    {T : ℕ} (hT_cut : (Real.pi / η) *
      (Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1)) ≤ (T : ℝ)) :
    let F : ℤ → ℂ := fun t ↦ paperFourier (fun w ↦ (cosSqIndicator η w : ℂ)) (t : ℝ)
    let M : ℕ := Nat.floor (1 / η)
    ∑ j ∈ Finset.range (M + 1),
        ‖(qeepIdealProb H ρ hH (cosSqIndicator η) η j : ℂ) -
          qeepTruncatedProb H ρ F η T j‖ ≤ ε / 2 := by
  intro F M
  -- First show `π / η < T`.
  have hT_gt : Real.pi / η < (T : ℝ) := by
    have hexp_pos : 0 < Real.exp (Real.pi * η * ε / 2) - 1 :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
    have hfrac_gt1 :
        1 < Real.exp (Real.pi * η * ε / 4) / Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1) := by
      rw [one_lt_div (Real.sqrt_pos.mpr hexp_pos)]
      have hsq : Real.sqrt (Real.exp (Real.pi * η * ε / 2) - 1) ^ 2 <
          Real.exp (Real.pi * η * ε / 4) ^ 2 := by
        rw [Real.sq_sqrt hexp_pos.le, ← Real.exp_nat_mul,
          show (2 : ℕ) * (Real.pi * η * ε / 4) = Real.pi * η * ε / 2 by push_cast; ring]
        linarith
      nlinarith [Real.sqrt_nonneg (Real.exp (Real.pi * η * ε / 2) - 1),
        Real.exp_pos (Real.pi * η * ε / 4)]
    have hmul := mul_lt_mul_of_pos_left hfrac_gt1 (div_pos Real.pi_pos hη0)
    linarith
  obtain ⟨hF_norm, htail_le⟩ := cosSq_twoSided_tail_le_integral hη0 hT_gt
  have hF_sum : Summable F := hF_norm.of_norm
  have hlog_le :
      (1 / (2 * Real.pi)) *
          Real.log (η ^ 2 * (T : ℝ) ^ 2 / (η ^ 2 * (T : ℝ) ^ 2 - Real.pi ^ 2)) ≤ ε * η / 4 :=
    (cosSq_repaired_T_bound_iff hη0 hε hT_gt).mpr hT_cut
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 / η := by
    have hM_le : (M : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / η := (le_div_iff₀ hη0).mpr (by linarith)
    have h2 : (2 : ℝ) / η = 1 / η + 1 / η := by ring
    push_cast
    linarith
  have hper_bin : ∀ j ∈ Finset.range (M + 1),
      ‖(qeepIdealProb H ρ hH (cosSqIndicator η) η j : ℂ) -
        qeepTruncatedProb H ρ F η T j‖ ≤ ε * η / 4 := by
    intro j hj
    have hj_le : (j : ℝ) ≤ (M : ℝ) := by
      have : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact_mod_cast this
    have hw_bd : |qeepBinCenter η j| ≤ 1 / 2 := by
      rw [abs_le, qeepBinCenter_eq]
      have hM_le : (M : ℝ) * η ≤ 1 := (le_div_iff₀ hη0).mp (Nat.floor_le (by positivity))
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) j]
      · nlinarith
    have hsupp_pi : ∀ w, w ∉ Set.Ioo (-Real.pi) Real.pi → cosSqIndicator η w = 0 := by
      intro w hw
      apply (cosSqIndicator_isQEEPIndicator hη0).support_open
      intro hmem
      exact hw ⟨by linarith [hmem.1, Real.pi_gt_three], by linarith [hmem.2, Real.pi_gt_three]⟩
    have hhas := qeepIdealProb_hasSum_fourier hH hρ hspec (cosSqIndicator_continuous hη0)
      (cosSqIndicator_even η) hsupp_pi hF_sum hw_bd
    exact le_trans (qeep_truncation_error_le_tail hH hρ hF_norm hhas) (le_trans htail_le hlog_le)
  calc
    ∑ j ∈ Finset.range (M + 1),
        ‖(qeepIdealProb H ρ hH (cosSqIndicator η) η j : ℂ) -
          qeepTruncatedProb H ρ F η T j‖
      ≤ ∑ _j ∈ Finset.range (M + 1), (ε * η / 4) := Finset.sum_le_sum hper_bin
    _ = ((M + 1 : ℕ) : ℝ) * (ε * η / 4) := by simp
    _ ≤ (2 / η) * (ε * η / 4) := mul_le_mul_of_nonneg_right hM1_le (by positivity)
    _ = ε / 2 := by field_simp [hη0.ne']; ring

/-! ### Appendix B.2: Lambert `W_{-1}` branch and Somma's cutoff (`ap:sommaT`, `main.tex:984`) -/

/-- `w ↦ w * exp w` is strictly decreasing on `(-∞, -1]`. -/
theorem strictAntiOn_mul_exp_Iic_neg_one :
    StrictAntiOn (fun w : ℝ ↦ w * Real.exp w) (Set.Iic (-1)) := by
  have hderiv : ∀ w ∈ Set.Iio (-1 : ℝ),
      HasDerivAt (fun x : ℝ ↦ x * Real.exp x) ((1 + w) * Real.exp w) w := by
    intro w _
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.exp x) (1 * Real.exp w + w * Real.exp w) w :=
      (hasDerivAt_id w).mul (Real.hasDerivAt_exp w)
    rwa [show 1 * Real.exp w + w * Real.exp w = (1 + w) * Real.exp w by ring] at h1
  have hneg : ∀ w ∈ Set.Iio (-1 : ℝ), (1 + w) * Real.exp w < 0 := by
    intro w hw
    exact mul_neg_of_neg_of_pos (by linarith [Set.mem_Iio.mp hw]) (Real.exp_pos w)
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Set.Iic (-1)) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  exact strictAntiOn_of_deriv_neg (convex_Iic (-1)) hcont (fun w hw ↦ by
    rw [interior_Iic] at hw
    rw [(hderiv w hw).deriv]
    exact hneg w hw)

/-- `w * exp w → 0` as `w → -∞`. -/
private theorem tendsto_mul_exp_atBot :
    Tendsto (fun w : ℝ ↦ w * Real.exp w) atBot (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    simpa using h1
  have hcomp := (hlim.comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def] using hcomp

/-- Existence of a unique solution `w ≤ -1` to `w * exp w = y` for every `y ∈ [-e⁻¹, 0)`. -/
theorem exists_mul_exp_eq_of_mem_Ico {y : ℝ} (hy1 : -Real.exp (-1) ≤ y) (hy2 : y < 0) :
    ∃ w ≤ (-1 : ℝ), w * Real.exp w = y := by
  have hev : ∀ᶠ w in atBot, y < w * Real.exp w :=
    tendsto_mul_exp_atBot.eventually (Ioi_mem_nhds hy2)
  rcases (Filter.eventually_atBot.mp hev) with ⟨a, ha⟩
  let b : ℝ := min a (-1)
  have hb_le : b ≤ -1 := min_le_right a (-1)
  have hb_gt : y < b * Real.exp b := ha b (min_le_left a (-1))
  have hcont : ContinuousOn (fun w : ℝ ↦ w * Real.exp w) (Set.Icc b (-1)) :=
    (continuous_id.mul Real.continuous_exp).continuousOn
  have hmem : y ∈ Set.Icc ((-1 : ℝ) * Real.exp (-1)) (b * Real.exp b) :=
    ⟨by simpa using hy1, hb_gt.le⟩
  rcases intermediate_value_Icc' hb_le hcont hmem with ⟨w, ⟨_, hw1⟩, hw_eq⟩
  exact ⟨w, hw1, hw_eq⟩

/-- The `-1` branch `plog_{-1}(y)` of the Lambert `W` function on `[-1/e, 0)`
(`main.tex:1001-1003`), returning the unique `w ≤ -1` with `w * exp w = y` (and `0` outside
`[-1/e, 0)`). -/
noncomputable def lambertWm1 (y : ℝ) : ℝ :=
  if h : -Real.exp (-1) ≤ y ∧ y < 0 then
    Classical.choose (exists_mul_exp_eq_of_mem_Ico h.1 h.2)
  else 0

/-- For `y ∈ [-1/e, 0)`, `lambertWm1 y ≤ -1`. -/
theorem lambertWm1_le_neg_one {y : ℝ} (hy1 : -Real.exp (-1) ≤ y) (hy2 : y < 0) :
    lambertWm1 y ≤ -1 := by
  unfold lambertWm1
  split_ifs with h
  · exact (Classical.choose_spec (exists_mul_exp_eq_of_mem_Ico h.1 h.2)).1
  · exact (h ⟨hy1, hy2⟩).elim

/-- Defining equation of the `-1` branch (`main.tex:1003`):
`lambertWm1 y * exp (lambertWm1 y) = y` for `y ∈ [-1/e, 0)`. -/
theorem lambertWm1_mul_exp {y : ℝ} (hy1 : -Real.exp (-1) ≤ y) (hy2 : y < 0) :
    lambertWm1 y * Real.exp (lambertWm1 y) = y := by
  unfold lambertWm1
  split_ifs with h
  · exact (Classical.choose_spec (exists_mul_exp_eq_of_mem_Ico h.1 h.2)).2
  · exact (h ⟨hy1, hy2⟩).elim

/-- Monotonicity equivalence on the `-1` branch: for `w ≤ -1` and `y ∈ [-1/e, 0)`,
`y ≤ w * exp w ↔ w ≤ lambertWm1 y`. -/
theorem le_mul_exp_iff_le_lambertWm1 {w y : ℝ} (hw : w ≤ -1)
    (hy1 : -Real.exp (-1) ≤ y) (hy2 : y < 0) :
    y ≤ w * Real.exp w ↔ w ≤ lambertWm1 y := by
  have hw1 : lambertWm1 y ≤ -1 := lambertWm1_le_neg_one hy1 hy2
  have heq : lambertWm1 y * Real.exp (lambertWm1 y) = y := lambertWm1_mul_exp hy1 hy2
  have hiff := strictAntiOn_mul_exp_Iic_neg_one.le_iff_ge hw1 hw
  rwa [heq] at hiff

/-- Exact improper integral evaluation for Somma's indicator function (`main.tex:995`):
for `η > 0` and `T ≥ 0`,
`2 η ∫_T^∞ exp (-√(t η / 2)) dt = 8 exp (-√(T η / 2)) (1 + √(T η / 2))`. -/
theorem somma_tail_integral_eq {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T) :
    2 * η * ∫ t in Set.Ioi T, Real.exp (-Real.sqrt (t * η / 2)) =
      8 * Real.exp (-Real.sqrt (T * η / 2)) * (1 + Real.sqrt (T * η / 2)) := by
  let F : ℝ → ℝ := fun t ↦
    -(4 / η) * Real.exp (-Real.sqrt (t * η / 2)) * (1 + Real.sqrt (t * η / 2))
  have hderiv : ∀ t ∈ Set.Ioi T,
      HasDerivAt F (Real.exp (-Real.sqrt (t * η / 2))) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_le_of_lt hT ht
    have hu_pos : 0 < t * η / 2 := by positivity
    have hsq_pos : 0 < Real.sqrt (t * η / 2) := Real.sqrt_pos.mpr hu_pos
    have hlin : HasDerivAt (fun x : ℝ ↦ x * η / 2) (η / 2) t := by
      simpa using ((hasDerivAt_id t).mul_const η).div_const 2
    have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * η / 2))
        ((1 / (2 * Real.sqrt (t * η / 2))) * (η / 2)) t :=
      (Real.hasDerivAt_sqrt hu_pos.ne').comp t hlin
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-Real.sqrt (x * η / 2)))
        (Real.exp (-Real.sqrt (t * η / 2)) *
          (-((1 / (2 * Real.sqrt (t * η / 2))) * (η / 2)))) t :=
      (Real.hasDerivAt_exp _).comp t hsqrt.neg
    have h1plus : HasDerivAt (fun x : ℝ ↦ 1 + Real.sqrt (x * η / 2))
        ((1 / (2 * Real.sqrt (t * η / 2))) * (η / 2)) t :=
      hsqrt.const_add 1
    have hprod := (hexp.const_mul (-(4 / η))).mul h1plus
    convert hprod using 1
    field_simp [hη.ne', hsq_pos.ne']
    ring
  have hcont_at : ContinuousWithinAt F (Set.Ici T) T := by
    have hcont : Continuous F := by fun_prop
    exact hcont.continuousWithinAt
  have htend : Tendsto F atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun t : ℝ ↦ Real.sqrt (t * η / 2)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_id.atTop_mul_const hη).atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-u) * (1 + u)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hadd := h1.add h2
      simp only [add_zero] at hadd
      refine hadd.congr fun u ↦ ?_; ring
    have hcomp := (h0.comp hsqrt_top).const_mul (-(4 / η))
    simpa [F, Function.comp_def, mul_assoc] using hcomp
  have hint_on : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.sqrt (t * η / 2)))
      (Set.Ioi T) volume :=
    integrableOn_Ioi_deriv_of_nonneg hcont_at hderiv
      (fun t _ ↦ (Real.exp_pos _).le) htend
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto hcont_at hderiv hint_on htend
  rw [hval]
  dsimp [F]
  field_simp [hη.ne']
  ring

/-- Exact Lambert `W_{-1}` inversion for Somma's cutoff (`eq:T-bound-1`, `main.tex:998-1002`):
for `η > 0`, `ε > 0`, `ε η ≤ 32`, and `T ≥ 0`,
`8 exp (-√(T η / 2)) (1 + √(T η / 2)) ≤ ε η / 4 ↔
 (2 / η) (1 + plog_{-1}(-ε η / (32 e)))² ≤ T`. -/
theorem somma_T_bound_iff {η ε T : ℝ} (hη : 0 < η) (hε : 0 < ε) (hηε : ε * η ≤ 32) (hT : 0 ≤ T) :
    8 * Real.exp (-Real.sqrt (T * η / 2)) * (1 + Real.sqrt (T * η / 2)) ≤ ε * η / 4 ↔
      (2 / η) * (1 + lambertWm1 (-(ε * η) / (32 * Real.exp 1))) ^ 2 ≤ T := by
  set y : ℝ := -(ε * η) / (32 * Real.exp 1)
  have hy2 : y < 0 := by
    dsimp [y]
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hy1 : -Real.exp (-1) ≤ y := by
    dsimp [y]
    rw [Real.exp_neg, neg_div]
    refine neg_le_neg ?_
    rw [div_le_iff₀ (by positivity)]
    have hmul : (Real.exp 1)⁻¹ * (32 * Real.exp 1) = 32 := by
      field_simp [(Real.exp_pos 1).ne']
    linarith
  set x : ℝ := Real.sqrt (T * η / 2)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hw_le : -(1 + x) ≤ -1 := by linarith
  have hstep1 :
      8 * Real.exp (-x) * (1 + x) ≤ ε * η / 4 ↔
        y ≤ (-(1 + x)) * Real.exp (-(1 + x)) := by
    have hexp_eq : Real.exp (-(1 + x)) = Real.exp (-x) / Real.exp 1 := by
      rw [show -(1 + x) = -x - 1 by ring, Real.exp_sub]
    rw [hexp_eq]
    dsimp [y]
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    constructor
    · intro h
      rw [div_le_iff₀ (by positivity)]
      have h1 : 32 * (Real.exp (-x) * (1 + x)) ≤ ε * η := by linarith
      have h2 : (-(1 + x) * (Real.exp (-x) / Real.exp 1)) * (32 * Real.exp 1) =
          -(32 * (Real.exp (-x) * (1 + x))) := by
        field_simp [hepos.ne']
      linarith
    · intro h
      have hmul := (div_le_iff₀ (by positivity)).mp h
      have h2 : (-(1 + x) * (Real.exp (-x) / Real.exp 1)) * (32 * Real.exp 1) =
          -(32 * (Real.exp (-x) * (1 + x))) := by
        field_simp [hepos.ne']
      linarith
  rw [hstep1, le_mul_exp_iff_le_lambertWm1 hw_le hy1 hy2]
  have hW_le : lambertWm1 y ≤ -1 := lambertWm1_le_neg_one hy1 hy2
  have hneg_nn : 0 ≤ -(1 + lambertWm1 y) := by linarith
  have hlin_iff : -(1 + x) ≤ lambertWm1 y ↔ -(1 + lambertWm1 y) ≤ x := by
    constructor <;> intro h <;> linarith
  rw [hlin_iff]
  constructor
  · intro h
    have hsq : (-(1 + lambertWm1 y)) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hneg_nn h 2
    rw [neg_sq, Real.sq_sqrt (by positivity)] at hsq
    rw [div_mul_eq_mul_div, div_le_iff₀ hη]
    linarith
  · intro h
    have hsq : (1 + lambertWm1 y) ^ 2 ≤ x ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      rw [div_mul_eq_mul_div] at h
      have hmul := (div_le_iff₀ hη).mp h
      linarith
    rw [← neg_sq] at hsq
    nlinarith [sq_nonneg (x - (-(1 + lambertWm1 y)))]

/-- Complete Somma indicator truncation error guarantee (`ap:sommaT`, `main.tex:986-1002`):
given Fourier coefficients decaying as `‖F_t‖ ≤ η exp (-√(|t| η / 2))` for `|t| > T`,
with `0 < η ≤ 1`, `0 < ε`, `ε η ≤ 32`, and `T ≥ (2 / η) (1 + plog_{-1}(-ε η / (32 e)))²`,
the total `ℓ₁` truncation error across bins `j = 0, …, ⌊1/η⌋` is at most `ε / 2`. -/
theorem somma_qeep_truncation_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H ρ : Matrix ι ι ℂ} (hH : H.IsHermitian) (hρ : IsDensityMatrix ρ)
    {f : ℝ → ℝ} {F : ℤ → ℂ} {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hηε : ε * η ≤ 32) {T : ℕ}
    (hT_cut : (2 / η) * (1 + lambertWm1 (-(ε * η) / (32 * Real.exp 1))) ^ 2 ≤ (T : ℝ))
    (hdecay : ∀ t : ℤ, (T : ℤ) < |t| → ‖F t‖ ≤ η * Real.exp (-Real.sqrt ((|t| : ℝ) * η / 2)))
    (hhas : ∀ j ∈ Finset.range (Nat.floor (1 / η) + 1),
      HasSum
        (fun t : ℤ ↦
          (Complex.exp (Complex.I * (t : ℂ) * (qeepBinCenter η j : ℂ)) * F t) *
            timeSeries H ρ (-(t : ℝ)))
        (qeepIdealProb H ρ hH f η j : ℂ)) :
    ∑ j ∈ Finset.range (Nat.floor (1 / η) + 1),
        ‖(qeepIdealProb H ρ hH f η j : ℂ) - qeepTruncatedProb H ρ F η T j‖ ≤ ε / 2 := by
  let M : ℕ := Nat.floor (1 / η)
  let g : ℝ → ℝ := fun x ↦ η * Real.exp (-Real.sqrt (x * η / 2))
  have hg_nn : ∀ x, (T : ℝ) < x → 0 ≤ g x := fun x _ ↦ by positivity
  have hg_anti : AntitoneOn g (Set.Ioi (T : ℝ)) := by
    intro x hx y hy hxy
    dsimp [g]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hη0.le
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hg_int : IntegrableOn g (Set.Ioi (T : ℝ)) volume := by
    have hT0 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
    -- Re-derive integrability using the exact antiderivative from `somma_tail_integral_eq`.
    let G : ℝ → ℝ := fun t ↦
      -(4 / η) * Real.exp (-Real.sqrt (t * η / 2)) * (1 + Real.sqrt (t * η / 2))
    have hderiv : ∀ t ∈ Set.Ioi (T : ℝ), HasDerivAt G (Real.exp (-Real.sqrt (t * η / 2))) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt hT0 ht
      have hu_pos : 0 < t * η / 2 := by positivity
      have hsq_pos : 0 < Real.sqrt (t * η / 2) := Real.sqrt_pos.mpr hu_pos
      have hlin : HasDerivAt (fun x : ℝ ↦ x * η / 2) (η / 2) t := by
        simpa using ((hasDerivAt_id t).mul_const η).div_const 2
      have hsqrt := hlin.sqrt hu_pos.ne'
      have hexp := hsqrt.neg.exp
      have hprod : HasDerivAt G
          (-(4 / η) * (Real.exp (-Real.sqrt (t * η / 2)) *
              -(η / 2 / (2 * Real.sqrt (t * η / 2)))) * (1 + Real.sqrt (t * η / 2)) +
            -(4 / η) * Real.exp (-Real.sqrt (t * η / 2)) *
              (η / 2 / (2 * Real.sqrt (t * η / 2)))) t :=
        (hexp.const_mul (-(4 / η))).mul (hsqrt.const_add 1)
      have hval : -(4 / η) * (Real.exp (-Real.sqrt (t * η / 2)) *
              -(η / 2 / (2 * Real.sqrt (t * η / 2)))) * (1 + Real.sqrt (t * η / 2)) +
            -(4 / η) * Real.exp (-Real.sqrt (t * η / 2)) *
              (η / 2 / (2 * Real.sqrt (t * η / 2))) =
          Real.exp (-Real.sqrt (t * η / 2)) := by
        field_simp [hη0.ne', hsq_pos.ne']; ring
      rwa [hval] at hprod
    have hcont : ContinuousWithinAt G (Set.Ici (T : ℝ)) (T : ℝ) :=
      (by fun_prop : Continuous G).continuousWithinAt
    have htend : Tendsto G atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun t : ℝ ↦ Real.sqrt (t * η / 2)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp
          ((tendsto_id.atTop_mul_const hη0).atTop_div_const (by norm_num : (0 : ℝ) < 2))
      have h0 : Tendsto (fun u : ℝ ↦ Real.exp (-u) * (1 + u)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun u : ℝ ↦ Real.exp (-u)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
        have h2 : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
          simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hadd := h1.add h2
        simp only [add_zero] at hadd
        refine hadd.congr fun u ↦ ?_
        ring
      simpa [G, Function.comp_def, mul_assoc] using (h0.comp hsqrt_top).const_mul (-(4 / η))
    exact (integrableOn_Ioi_deriv_of_nonneg hcont hderiv
      (fun t _ ↦ (Real.exp_pos _).le) htend).const_mul η
  obtain ⟨hg_sum, hg_le⟩ := tsum_nat_add_one_le_integral_Ioi hg_nn hg_anti hg_int
  have hge_nat : (fun n : ℕ ↦ g ((|((T + 1 + n : ℕ) : ℤ)| : ℤ) : ℝ)) =
      fun n : ℕ ↦ g ((T + 1 + n : ℕ) : ℝ) := by
    ext n
    congr 1
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    norm_cast
  have hg_sum' : Summable (fun n : ℕ ↦ g ((|((T + 1 + n : ℕ) : ℤ)| : ℤ) : ℝ)) := by
    rw [hge_nat]; exact hg_sum
  obtain ⟨hg_sub_sum, hg_two⟩ := tsum_abs_gt_eq_two_mul
    (h := fun t : ℤ ↦ g ((|t| : ℤ) : ℝ)) (fun t ↦ by simp) hg_sum'
  have hF_sub_le : ∀ t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖ ≤ g ((|t.1| : ℤ) : ℝ) := fun t ↦ by
    simpa only [Int.cast_abs] using hdecay t.1 t.2
  have hF_sub_sum : Summable (fun t : {t : ℤ // (T : ℤ) < |t|} ↦ ‖F t.1‖) :=
    hg_sub_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hF_sub_le
  have hF_norm : Summable (fun t : ℤ ↦ ‖F t‖) := by
    let S : Finset ℤ := Finset.Icc (-(T : ℤ)) (T : ℤ)
    have hcomp : ∀ t : ℤ, t ∉ S ↔ (T : ℤ) < |t| := by
      intro t; simp only [S, Finset.mem_Icc, not_and_or, not_le, lt_abs]; omega
    rw [← Finset.summable_compl_iff S]
    exact (Equiv.subtypeEquivRight hcomp).summable_iff.mpr hF_sub_sum
  have htail_le :
      (∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖) ≤ ε * η / 4 := by
    calc
      ∑' t : {t : ℤ // (T : ℤ) < |t|}, ‖F t.1‖
        ≤ ∑' t : {t : ℤ // (T : ℤ) < |t|}, g ((|t.1| : ℤ) : ℝ) :=
          hF_sub_sum.tsum_le_tsum hF_sub_le hg_sub_sum
      _ = 2 * ∑' n : ℕ, g ((T + 1 + n : ℕ) : ℝ) := by rw [hg_two, hge_nat]
      _ ≤ 2 * ∫ x in Set.Ioi (T : ℝ), g x := mul_le_mul_of_nonneg_left hg_le (by norm_num)
      _ = 2 * η * ∫ x in Set.Ioi (T : ℝ), Real.exp (-Real.sqrt (x * η / 2)) := by
          dsimp [g]; rw [integral_const_mul]; ring
      _ = 8 * Real.exp (-Real.sqrt ((T : ℝ) * η / 2)) * (1 + Real.sqrt ((T : ℝ) * η / 2)) :=
          somma_tail_integral_eq hη0 (Nat.cast_nonneg T)
      _ ≤ ε * η / 4 := (somma_T_bound_iff hη0 hε hηε (Nat.cast_nonneg T)).mpr hT_cut
  have hM1_le : ((M + 1 : ℕ) : ℝ) ≤ 2 / η := by
    have hM_le : (M : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have h1_le : (1 : ℝ) ≤ 1 / η := (le_div_iff₀ hη0).mpr (by linarith)
    have h2 : (2 : ℝ) / η = 1 / η + 1 / η := by ring
    push_cast
    linarith
  calc
    ∑ j ∈ Finset.range (M + 1),
        ‖(qeepIdealProb H ρ hH f η j : ℂ) - qeepTruncatedProb H ρ F η T j‖
      ≤ ∑ _j ∈ Finset.range (M + 1), (ε * η / 4) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        exact le_trans (qeep_truncation_error_le_tail hH hρ hF_norm (hhas j hj)) htail_le
    _ = ((M + 1 : ℕ) : ℝ) * (ε * η / 4) := by simp
    _ ≤ (2 / η) * (ε * η / 4) := mul_le_mul_of_nonneg_right hM1_le (by positivity)
    _ = ε / 2 := by field_simp [hη0.ne']; ring

/-- Non-degenerate intended-domain witness for `QEEPAppendix`: `cosSqIndicator (1 / 2)` is a
valid QEEP indicator with exact zero-frequency coefficient `1 / (4 π)`, and
`lambertWm1 (-1 / (32 e)) ≤ -1`. -/
theorem exists_qeepIndicator_witness :
    QEEPIndicator (1 / 2) (cosSqIndicator (1 / 2)) ∧
      paperFourier (fun w ↦ (cosSqIndicator (1 / 2) w : ℂ)) 0 =
        (((1 / 2) / (2 * Real.pi) : ℝ) : ℂ) ∧
      lambertWm1 (-(1 : ℝ) / (32 * Real.exp 1)) ≤ -1 := by
  refine ⟨cosSqIndicator_isQEEPIndicator (by norm_num),
    cosSqIndicator_fourier_zero (by norm_num),
    lambertWm1_le_neg_one ?_ ?_⟩
  · rw [Real.exp_neg, neg_div]
    refine neg_le_neg ?_
    rw [div_le_iff₀ (by positivity)]
    have hmul : (Real.exp 1)⁻¹ * (32 * Real.exp 1) = 32 := by
      field_simp [(Real.exp_pos 1).ne']
    linarith
  · exact div_neg_of_neg_of_pos (by norm_num) (by positivity)

end Papers.arxiv_2110_13584
