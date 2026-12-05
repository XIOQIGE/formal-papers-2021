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

public import Papers.arxiv_2110_15578.Defs

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Papers.arxiv_2110_15578.Equivalence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Modal Decay Estimates and Green's Function Characterizations for `arXiv:2110.15578`

This module formalizes the Samarskii–Ionkin modal decay estimates (Lemmas 1 and 2) specialized to
`CondC2` and `CondC3`, the modal forcing and integral right-hand sides `(17)–(19)` and `(21)–(22)`
(together with the verbatim printed formulas `evenModalRHSPaper` and `coeffRecoveryRHSPaper`), and
the temporal Green's function boundary value characterizations (`zeroModalSol_iff`,
`harmonicModalSol_iff`, and `abs_greenMode_le`), verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set

/-! ### 1. Samarskii–Ionkin Sobolev Decay Estimates (Lemmas 1 and 2) -/

private lemma memLp_dualWeighted_deriv {β : ℝ} {v : ℝ → ℝ} {m : ℕ} (c : ℝ)
    (hC : ContDiffOn ℝ ((m : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hL2 : MemLp (iteratedDerivWithin (m + 1) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1))) :
    MemLp (fun x ↦ iteratedDerivWithin (m + 1) v (Set.Icc 0 1) x *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
      c * Fourier.samarskiiIonkinP β * iteratedDerivWithin m v (Set.Icc 0 1) x) 2
      (volume.restrict (Set.Icc 0 1)) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let w : ℝ → ℝ := fun x ↦ 1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x
  have hw_cont : Continuous w := by fun_prop
  obtain ⟨C, hC_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hw_cont.continuousOn : ContinuousOn w (Set.Icc 0 1))
  have h1' : MemLp (fun x ↦ iteratedDerivWithin (m + 1) v (Set.Icc 0 1) x * w x) 2
      (volume.restrict (Set.Icc 0 1)) := by
    refine hL2.of_le_mul (c := C) (hL2.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC_bd x hx) (norm_nonneg _)
  have hm_cont : ContinuousOn (fun x ↦ c * Fourier.samarskiiIonkinP β *
      iteratedDerivWithin m v (Set.Icc 0 1) x) (Set.Icc 0 1) :=
    continuousOn_const.mul (hC.continuousOn_iteratedDerivWithin le_rfl hs)
  have h2 : MemLp (fun x ↦ c * Fourier.samarskiiIonkinP β *
      iteratedDerivWithin m v (Set.Icc 0 1) x) 2 (volume.restrict (Set.Icc 0 1)) :=
    hm_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  exact h1'.sub h2

private lemma sqrt_le_two_sqrt_two_mul_l2NormUnit {S : ℝ} {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc 0 1)))
    (hle : S ≤ 8 * ∫ x in (0 : ℝ)..1, (g x) ^ 2) :
    Real.sqrt S ≤ 2 * Real.sqrt 2 * l2NormUnit g := by
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (g x) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  rw [l2NormUnit_eq_sqrt_integral_sq hg, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * Real.sqrt 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) ^ 2 =
      8 * ∫ x in (0 : ℝ)..1, (g x) ^ 2 := by
    calc (2 * Real.sqrt 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) ^ 2
        = 4 * (Real.sqrt 2) ^ 2 * (Real.sqrt (∫ x in (0 : ℝ)..1, (g x) ^ 2)) ^ 2 := by ring
      _ = 8 * ∫ x in (0 : ℝ)..1, (g x) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hint_nn]; ring
  linarith

/-- Even-order weighted $\ell^2$ decay estimates for Samarskii–Ionkin expansion coefficients on
$[0, 1]$. -/
theorem lemma1_even_order_estimates {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        Fourier.samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        Fourier.samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (fun x ↦
        iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
        2 * (i : ℝ) * Fourier.samarskiiIonkinP β *
          iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1) x) := by
  refine ⟨sqrt_le_two_sqrt_two_mul_l2NormUnit hL2
    (Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_sobolev
      β hi hC hac hL2 hodd), ?_⟩
  have hm : 2 * i - 1 + 1 = 2 * i := by omega
  have hmem : MemLp (fun x ↦ iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x *
      (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
      (2 * (i : ℝ)) * Fourier.samarskiiIonkinP β *
        iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1) x) 2 (volume.restrict (Set.Icc 0 1)) := by
    simpa only [hm] using memLp_dualWeighted_deriv (2 * (i : ℝ)) hC (hm.symm ▸ hL2)
  have hmem' : MemLp (fun x ↦ iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x *
      (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
      2 * (i : ℝ) * Fourier.samarskiiIonkinP β *
        iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1) x) 2 (volume.restrict (Set.Icc 0 1)) :=
    hmem
  exact sqrt_le_two_sqrt_two_mul_l2NormUnit hmem'
    (Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_sobolev hβ hi hC hac hL2
      heven fun s hs ↦ hodd s (by omega))

/-- Summability companion to `lemma1_even_order_estimates`. -/
theorem lemma1_even_order_summable {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ} {i : ℕ} (hi : 1 ≤ i)
    (hC : ContDiffOn ℝ ((2 * i - 1 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i - 1) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 2 (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s < i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        Fourier.samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ∧
      Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i) *
        Fourier.samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  ⟨Fourier.summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_sobolev
      β hi hC hac hL2 hodd,
    Fourier.summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_sobolev
      hβ hi hC hac hL2 heven fun s hs ↦ hodd s (by omega)⟩

/-- Odd-order weighted $\ell^2$ decay estimates for Samarskii–Ionkin expansion coefficients on
$[0, 1]$ (valid for all $i \ge 0$). -/
theorem lemma2_odd_order_estimates {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        Fourier.samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        Fourier.samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (fun x ↦
        iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1) x *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
        (2 * (i : ℝ) + 1) * Fourier.samarskiiIonkinP β *
          iteratedDerivWithin (2 * i) v (Set.Icc 0 1) x) := by
  refine ⟨sqrt_le_two_sqrt_two_mul_l2NormUnit hL2
    (Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_sobolev
      β i hC hac hL2 hodd), ?_⟩
  have hmem := memLp_dualWeighted_deriv (β := β) (2 * (i : ℝ) + 1) hC hL2
  exact sqrt_le_two_sqrt_two_mul_l2NormUnit hmem
    (Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_sobolev
      hβ i hC hac hL2 heven hodd)

/-- Summability companion to `lemma2_odd_order_estimates`. -/
theorem lemma2_odd_order_summable {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ} (i : ℕ)
    (hC : ContDiffOn ℝ ((2 * i : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1))
    (hac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * i) v (Set.Icc 0 1)) 0 1)
    (hL2 : MemLp (iteratedDerivWithin (2 * i + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)))
    (heven : ∀ s ≤ i, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1)
    (hodd : ∀ s < i, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1) :
    Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        Fourier.samarskiiIonkinCoeff β v (2 * k + 1)) ^ 2) ∧
      Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ (2 * i + 1) *
        Fourier.samarskiiIonkinCoeff β v (2 * (k + 1))) ^ 2) :=
  ⟨Fourier.summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_sobolev
      β i hC hac hL2 hodd,
    Fourier.summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_sobolev
      hβ i hC hac hL2 heven hodd⟩

/-- Direct specialization of Lemma 2 ($i = 1$) to $\varphi$ satisfying `CondC2 β φ`. -/
theorem condC2_modal_estimates {β : ℝ} (hβ : β ≠ -1) {φ : ℝ → ℝ} (hφ : CondC2 β φ) :
    (Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)) ^ 2) ∧
      Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        Fourier.samarskiiIonkinCoeff β φ (2 * (k + 1))) ^ 2)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        Fourier.samarskiiIonkinCoeff β φ (2 * (k + 1))) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (fun x ↦
        iteratedDerivWithin 3 φ (Set.Icc 0 1) x *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
        3 * Fourier.samarskiiIonkinP β * iteratedDerivWithin 2 φ (Set.Icc 0 1) x) := by
  obtain ⟨hC, hac, hL2, hb0, hb1, hb2⟩ := condC2_iff.mp hφ
  have heven : ∀ s ≤ 1, iteratedDerivWithin (2 * s) φ (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) φ (Set.Icc 0 1) 1 := by
    intro s hs
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
    · simpa using hb0
    · exact hb2
  have hodd : ∀ s < 1, iteratedDerivWithin (2 * s + 1) φ (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) φ (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]; simpa [iteratedDerivWithin_one] using hb1
  have hest := lemma2_odd_order_estimates hβ 1 hC hac hL2 heven hodd
  have hsum := lemma2_odd_order_summable hβ 1 hC hac hL2 heven hodd
  refine ⟨hsum, hest.1, hest.2.trans_eq ?_⟩
  congr 2; ext x; ring

/-- Direct specialization of Lemma 1 ($i = 1$) to $\psi$ satisfying `CondC3 β ψ`. -/
theorem condC3_modal_estimates {β : ℝ} (hβ : β ≠ -1) {ψ : ℝ → ℝ} (hψ : CondC3 β ψ) :
    (Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)) ^ 2) ∧
      Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β ψ (2 * (k + 1))) ^ 2)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) ∧
    Real.sqrt (∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β ψ (2 * (k + 1))) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormUnit (fun x ↦
        iteratedDerivWithin 2 ψ (Set.Icc 0 1) x *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
        2 * Fourier.samarskiiIonkinP β * derivWithin ψ (Set.Icc 0 1) x) := by
  obtain ⟨hC, hac, hL2, hb0, hb1⟩ := condC3_iff.mp hψ
  have hac' : AbsolutelyContinuousOnInterval (iteratedDerivWithin 1 ψ (Set.Icc 0 1)) 0 1 := by
    simpa only [iteratedDerivWithin_one] using hac
  have heven : ∀ s < 1, iteratedDerivWithin (2 * s) ψ (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) ψ (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]; simpa using hb0
  have hodd : ∀ s < 1, iteratedDerivWithin (2 * s + 1) ψ (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) ψ (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]; simpa [iteratedDerivWithin_one] using hb1
  have hest := lemma1_even_order_estimates hβ le_rfl hC hac' hL2 heven hodd
  have hsum := lemma1_even_order_summable hβ le_rfl hC hac' hL2 heven hodd
  refine ⟨hsum, hest.1, ?_⟩
  simpa [iteratedDerivWithin_one] using hest.2

/-! ### 2. Modal Forcing and Integral Right-Hand Sides (17)–(19) and (21)–(22) -/

/-- Extension of `ET3Space.a z` by `0` outside $[0, T]$. -/
noncomputable def ET3Space.evalA {T : ℝ} (z : ET3Space T) (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Icc (0 : ℝ) T then ET3Space.a z ⟨t, ht⟩ else 0

theorem ET3Space.evalA_def {T : ℝ} (z : ET3Space T) (t : ℝ) :
    ET3Space.evalA z t = if ht : t ∈ Set.Icc (0 : ℝ) T then ET3Space.a z ⟨t, ht⟩ else 0 := by rfl

@[simp] theorem ET3Space.evalA_of_mem_Icc {T : ℝ} (z : ET3Space T) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) : ET3Space.evalA z t = ET3Space.a z ⟨t, ht⟩ := by
  rw [ET3Space.evalA_def]; split_ifs; rfl

theorem ET3Space.continuousOn_evalA {T : ℝ} (z : ET3Space T) :
    ContinuousOn (ET3Space.evalA z) (Set.Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr
    ((ET3Space.a z).continuous.congr fun s ↦ (ET3Space.evalA_of_mem_Icc z s.2).symm)

theorem ET3Space.supNormIcc_evalA {T : ℝ} (z : ET3Space T) :
    supNormIcc T (ET3Space.evalA z) = ‖ET3Space.a z‖ :=
  supNormIcc_dite_timeCont (ET3Space.a z)

/-- Modal forcing $F_n(t; u, a) = a(t) u_n(t) + f_n(t)$ in the projected ODEs. -/
noncomputable def modalForcing (β : ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  a t * Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) n +
    Fourier.samarskiiIonkinCoeff β (fun x ↦ f x t) n

theorem modalForcing_def (β : ℝ) (f u : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    modalForcing β f u a n t = a t * Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) n +
      Fourier.samarskiiIonkinCoeff β (fun x ↦ f x t) n := by rfl

/-- Zero-mode Green solution formula
$c_1 / (1 + \delta_1) + \dots + \int_0^T G_0(t, \tau) g(\tau)$. -/
noncomputable def zeroModalSol (T δ₁ δ₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  c₁ / (1 + δ₁) + (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
    ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ

theorem zeroModalSol_def (T δ₁ δ₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    zeroModalSol T δ₁ δ₂ c₁ c₂ g t = c₁ / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ := by rfl

/-- Homogeneous harmonic nonlocal BVP solution for mode $k + 1$ with data $(c_1, c_2)$. -/
noncomputable def harmonicModalHom (T δ₁ δ₂ c₁ c₂ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  (1 / rhoMode δ₁ δ₂ T k) *
    (c₁ * (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (c₂ / lam) * (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))))

theorem harmonicModalHom_def (T δ₁ δ₂ c₁ c₂ : ℝ) (k : ℕ) (t : ℝ) :
    harmonicModalHom T δ₁ δ₂ c₁ c₂ k t = (let lam := Fourier.samarskiiIonkinFreq (k + 1)
      (1 / rhoMode δ₁ δ₂ T k) *
        (c₁ * (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
          (c₂ / lam) * (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))))) := by rfl

/-- Full harmonic nonlocal BVP Green solution for mode $k + 1$ with forcing $g$. -/
noncomputable def harmonicModalSol (T δ₁ δ₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  harmonicModalHom T δ₁ δ₂ c₁ c₂ k t + ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ

theorem harmonicModalSol_def (T δ₁ δ₂ c₁ c₂ : ℝ) (g : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    harmonicModalSol T δ₁ δ₂ c₁ c₂ g k t =
      harmonicModalHom T δ₁ δ₂ c₁ c₂ k t +
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ := by rfl

/-- Zero-mode integral representation right-hand side for $u_0(t)$. -/
noncomputable def zeroModalRHS (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
    (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
    ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * modalForcing β f u a 0 τ

theorem zeroModalRHS_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) :
    zeroModalRHS T δ₁ δ₂ β φ ψ f u a t = Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * modalForcing β f u a 0 τ := by rfl

/-- Odd-mode integral representation right-hand side for $u_{2k+1}(t)$. -/
noncomputable def oddModalRHS (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  (1 / rhoMode δ₁ δ₂ T k) *
    (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))) +
    ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 1) τ

theorem oddModalRHS_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    oddModalRHS T δ₁ δ₂ β φ ψ f u a k t = (let lam := Fourier.samarskiiIonkinFreq (k + 1)
      (1 / rhoMode δ₁ δ₂ T k) *
        (Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) *
            (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
          (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) *
            (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))) +
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 1) τ) := by rfl

/-- Rigorous coupled even-mode integral representation right-hand side for $u_{2(k+1)}(t)$,
retaining the $-2 p(\beta) \lambda_{k+1}$ coupling factor from $u_{2(k+1)}'' + \lambda_{k+1}^2
u_{2(k+1)} = F_{2(k+1)} - 2 p(\beta) \lambda_{k+1} u_{2k+1}$. -/
noncomputable def evenModalRHS (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  (1 / rhoMode δ₁ δ₂ T k) *
    (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) / lam) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))) +
    (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ) -
    2 * Fourier.samarskiiIonkinP β * lam *
      ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ

theorem evenModalRHS_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    evenModalRHS T δ₁ δ₂ β φ ψ f u a k t = (let lam := Fourier.samarskiiIonkinFreq (k + 1)
      (1 / rhoMode δ₁ δ₂ T k) *
        (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2) *
            (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
          (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2) / lam) *
            (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))) +
        (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ) -
        2 * Fourier.samarskiiIonkinP β * lam *
          ∫ τ in (0 : ℝ)..T,
            greenMode δ₁ δ₂ T k t τ * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ) := by rfl

/-- Printed even-mode expression omitting the $2 p(\beta)$ coupling factor. -/
noncomputable def evenModalRHSPaper (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  let b1 := -(1 / (rk ^ 2 * lam)) *
      (δ₁ * Real.cos (lam * t) * (T / 2 * Real.sin (lam * T) +
          δ₂ * (1 / 4) * (1 - Real.cos (2 * lam * T))) +
        δ₂ * Real.sin (lam * t) * (1 / (2 * lam) * Real.sin (lam * T) +
          T / 2 * Real.cos (lam * T) + δ₂ * (T / 2 + 1 / (4 * lam) * Real.sin (2 * lam * T))) +
        δ₁ * δ₂ * (1 / (4 * lam) * (Real.cos (lam * (2 * T - t)) - Real.cos (lam * t)) +
          T / 2 * Real.sin (lam * t) +
          δ₂ * (-T / 2 * Real.sin (lam * (T - t)) +
            1 / (4 * lam) * (Real.cos (lam * (T - t)) - Real.cos (lam * (T + t)))))) +
    t / 2 * Real.sin (lam * t) +
    δ₂ * (-t / 2 * Real.sin (lam * (T - t)) +
      1 / (4 * lam) * (Real.cos (lam * (T - t)) - Real.cos (lam * (T + t))))
  let b2 := -(1 / (rk ^ 2 * lam)) *
      (δ₁ * Real.cos (lam * t) *
          (1 / (2 * lam) * Real.sin (lam * T) - T / 2 * Real.cos (lam * T)) -
        δ₁ * (T / 2 - 1 / (4 * lam) * Real.sin (2 * lam * T)) +
        δ₂ * Real.sin (lam * t) *
          (T / 2 * Real.sin (lam * T) - δ₁ / (4 * lam) * (1 - Real.cos (2 * lam * T))) +
        δ₁ * δ₂ * (1 / (4 * lam) * (Real.sin (lam * (2 * T - t)) + Real.sin (lam * t)) -
          T / 2 * Real.cos (lam * t) -
          δ₁ * (T / 2 * Real.cos (lam * (T - t)) -
            1 / (4 * lam) * (Real.sin (lam * (T - t)) + Real.sin (lam * (T + t)))))) +
    (1 / (2 * lam) * Real.sin (lam * t) - t / 2 * Real.cos (lam * t) -
      δ₁ * (t / 2 * Real.cos (lam * (T - t)) +
        1 / (4 * lam) * (Real.sin (lam * (T - t)) - Real.sin (lam * (T + t)))))
  harmonicModalHom T δ₁ δ₂ (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2))
      (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)) k t +
    (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ) -
    Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) * b1 +
    (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) * b2 +
    ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      (∫ ξ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k τ ξ * modalForcing β f u a (2 * k + 1) ξ)

theorem evenModalRHSPaper_def (T δ₁ δ₂ β : ℝ) (φ ψ : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (k : ℕ) (t : ℝ) :
    evenModalRHSPaper T δ₁ δ₂ β φ ψ f u a k t =
      (let lam := Fourier.samarskiiIonkinFreq (k + 1)
      let rk := rhoMode δ₁ δ₂ T k
      let b1 := -(1 / (rk ^ 2 * lam)) *
          (δ₁ * Real.cos (lam * t) * (T / 2 * Real.sin (lam * T) +
              δ₂ * (1 / 4) * (1 - Real.cos (2 * lam * T))) +
            δ₂ * Real.sin (lam * t) * (1 / (2 * lam) * Real.sin (lam * T) +
              T / 2 * Real.cos (lam * T) +
              δ₂ * (T / 2 + 1 / (4 * lam) * Real.sin (2 * lam * T))) +
            δ₁ * δ₂ * (1 / (4 * lam) * (Real.cos (lam * (2 * T - t)) - Real.cos (lam * t)) +
              T / 2 * Real.sin (lam * t) +
              δ₂ * (-T / 2 * Real.sin (lam * (T - t)) +
                1 / (4 * lam) * (Real.cos (lam * (T - t)) - Real.cos (lam * (T + t)))))) +
        t / 2 * Real.sin (lam * t) +
        δ₂ * (-t / 2 * Real.sin (lam * (T - t)) +
          1 / (4 * lam) * (Real.cos (lam * (T - t)) - Real.cos (lam * (T + t))))
      let b2 := -(1 / (rk ^ 2 * lam)) *
          (δ₁ * Real.cos (lam * t) *
              (1 / (2 * lam) * Real.sin (lam * T) - T / 2 * Real.cos (lam * T)) -
            δ₁ * (T / 2 - 1 / (4 * lam) * Real.sin (2 * lam * T)) +
            δ₂ * Real.sin (lam * t) *
              (T / 2 * Real.sin (lam * T) - δ₁ / (4 * lam) * (1 - Real.cos (2 * lam * T))) +
            δ₁ * δ₂ * (1 / (4 * lam) * (Real.sin (lam * (2 * T - t)) + Real.sin (lam * t)) -
              T / 2 * Real.cos (lam * t) -
              δ₁ * (T / 2 * Real.cos (lam * (T - t)) -
                1 / (4 * lam) * (Real.sin (lam * (T - t)) + Real.sin (lam * (T + t)))))) +
        (1 / (2 * lam) * Real.sin (lam * t) - t / 2 * Real.cos (lam * t) -
          δ₁ * (t / 2 * Real.cos (lam * (T - t)) +
            1 / (4 * lam) * (Real.sin (lam * (T - t)) - Real.sin (lam * (T + t)))))
      harmonicModalHom T δ₁ δ₂ (Fourier.samarskiiIonkinCoeff β φ (2 * k + 2))
          (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)) k t +
        (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ) -
        Fourier.samarskiiIonkinCoeff β φ (2 * k + 1) * b1 +
        (Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1) / lam) * b2 +
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
          (∫ ξ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k τ ξ *
            modalForcing β f u a (2 * k + 1) ξ)) := by rfl

/-- Rigorous coefficient recovery right-hand side for $a(t)$ from $h''(t) - u_{xx}(1/2, t) =
a(t) h(t) + f(1/2, t)$, where $-u_{xx}(1/2, t) = +(1/2) \sum_{k=0}^\infty (-1)^{k+1}
\lambda_{k+1}^2 u_{2k+1}(t)$. -/
noncomputable def coeffRecoveryRHS (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (h t)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t +
    (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
      oddModalRHS T δ₁ δ₂ β φ ψ f u a k t)

theorem coeffRecoveryRHS_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) :
    coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f u a t =
      (h t)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t +
        (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f u a k t) := by rfl

/-- Printed coefficient recovery expression with $-(1/2)$ sign in front of the modal sum. -/
noncomputable def coeffRecoveryRHSPaper (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) : ℝ :=
  (h t)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t -
    (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
      oddModalRHS T δ₁ δ₂ β φ ψ f u a k t)

theorem coeffRecoveryRHSPaper_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f u : ℝ → ℝ → ℝ)
    (a : ℝ → ℝ) (t : ℝ) :
    coeffRecoveryRHSPaper T δ₁ δ₂ β φ ψ h f u a t =
      (h t)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t -
        (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f u a k t) := by rfl

/-! ### 3. Zero-Mode and Nonlocal Harmonic Oscillator Green's Function Characterizations -/

private def clampIcc (a b x : ℝ) : ℝ := max a (min b x)

private lemma continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clampIcc_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma clampIcc_eq_of_mem {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  dsimp [clampIcc]; rw [min_eq_right hx.2, max_eq_right hx.1]

private lemma contDiffOn_two_of_hasDerivWithinAt {T : ℝ} (hT : 0 < T) {y y' y'' : ℝ → ℝ}
    (hy' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y' t) (Set.Icc 0 T) t)
    (hy'' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y' (y'' t) (Set.Icc 0 T) t)
    (hcont'' : ContinuousOn y'' (Set.Icc 0 T)) :
    ContDiffOn ℝ 2 y (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, derivWithin y (Set.Icc 0 T) t = y' t) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = y'' t) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hd1 : ∀ t ∈ Set.Icc 0 T, derivWithin y (Set.Icc 0 T) t = y' t :=
    fun t ht ↦ (hy' t ht).derivWithin (hs t ht)
  have hd2_aux : ∀ t ∈ Set.Icc 0 T, derivWithin y' (Set.Icc 0 T) t = y'' t :=
    fun t ht ↦ (hy'' t ht).derivWithin (hs t ht)
  have hd2 : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = y'' t := by
    intro t ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 t ht)]
    exact hd2_aux t ht
  have hcont_y : ContinuousOn y (Set.Icc 0 T) :=
    fun t ht ↦ (hy' t ht).continuousWithinAt
  have hcont_y' : ContinuousOn y' (Set.Icc 0 T) :=
    fun t ht ↦ (hy'' t ht).continuousWithinAt
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
    contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
  refine ⟨⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, hd1, hd2⟩
  · interval_cases m
    · simpa using hcont_y
    · exact hcont_y'.congr fun t ht ↦ by simp [iteratedDerivWithin_one, hd1 t ht]
    · exact hcont''.congr fun t ht ↦ hd2 t ht
  · interval_cases m
    · intro t ht; simpa using (hy' t ht).differentiableWithinAt
    · intro t ht
      rw [iteratedDerivWithin_one]
      exact (hy'' t ht).differentiableWithinAt.congr hd1 (hd1 t ht)

private lemma eq_const_of_derivWithin_eq_zero {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) t) :
    ∀ t ∈ Set.Icc a b, f t = f a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · intro t ht; rw [Set.Icc_self, Set.mem_singleton_iff] at ht; rw [ht]
  · have hs : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hlt
    have hdiff : DifferentiableOn ℝ f (Set.Icc a b) :=
      fun t ht ↦ (hd t ht).differentiableWithinAt
    have hfderiv : ∀ t ∈ Set.Icc a b, fderivWithin ℝ f (Set.Icc a b) t = 0 := by
      intro t ht
      ext
      have h1 := (hd t ht).hasFDerivWithinAt.fderivWithin (hs t ht)
      rw [h1]
      simp
    intro t ht
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b) hdiff hfderiv ht ⟨le_rfl, hab⟩

private lemma hasDerivWithinAt_of_contDiffOn_two {T : ℝ} (hT : 0 < T) {y : ℝ → ℝ}
    (hy : ContDiffOn ℝ 2 y (Set.Icc 0 T)) :
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt y (derivWithin y (Set.Icc 0 T) t) (Set.Icc 0 T) t) ∧
    (∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (derivWithin y (Set.Icc 0 T))
        (iteratedDerivWithin 2 y (Set.Icc 0 T) t) (Set.Icc 0 T) t) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact ((hy.of_le (by norm_num)).differentiableOn one_ne_zero t ht).hasDerivWithinAt
  · have hd := (hy.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs t ht
      ).hasDerivWithinAt
    rw [iteratedDerivWithin_one] at hd
    exact hd.congr_deriv (by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one])

private lemma hasDerivAt_cos_freq (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (lam * s)) (-lam * Real.sin (lam * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).cos

private lemma hasDerivAt_sin_freq (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s)) (lam * Real.cos (lam * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul lam).sin

private lemma hasDerivAt_cos_freq_sub (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (lam * (T - s))) (lam * Real.sin (lam * (T - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (T - s)) (-lam) t :=
    (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  exact hlin.cos.congr_deriv (by ring)

private lemma hasDerivAt_sin_freq_sub (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (lam * (T - s))) (-lam * Real.cos (lam * (T - t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ lam * (T - s)) (-lam) t :=
    (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by ring)
  exact hlin.sin.congr_deriv (by ring)

/-- Forward and converse Green's function characterization for the nonlocal zero-mode BVP
$y''(t) = g(t)$ with $y(0) + \delta_1 y(T) = c_1$ and $y'(0) + \delta_2 y'(T) = c_2$. -/
theorem zeroModalSol_iff {T δ₁ δ₂ c₁ c₂ : ℝ} (hT : 0 < T) (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    {g y : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    (ContDiffOn ℝ 2 y (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t = g t) ∧
      y 0 + δ₁ * y T = c₁ ∧
      derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = c₂) ↔
    (ContDiffOn ℝ 2 (zeroModalSol T δ₁ δ₂ c₁ c₂ g) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, y t = zeroModalSol T δ₁ δ₂ c₁ c₂ g t) := by
  have hfwd := greenZero_bvp_forward hT hδ₁ hδ₂ c₁ c₂ hg
  have hsol_eq : zeroModalSol T δ₁ δ₂ c₁ c₂ g = fun t ↦ c₁ / (1 + δ₁) +
      (t - δ₁ * (T - t)) / ((1 + δ₁) * (1 + δ₂)) * c₂ +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T t τ * g τ := by
    ext t; exact zeroModalSol_def T δ₁ δ₂ c₁ c₂ g t
  rw [← hsol_eq] at hfwd
  constructor
  · rintro ⟨hy_c2, hy_ode, hy_bc1, hy_bc2⟩
    refine ⟨hfwd.1, fun t ht ↦ ?_⟩
    rw [zeroModalSol_def]
    exact eq_greenZero_bvp_sol_of_nonlocal_ode hT hδ₁ hδ₂ hy_c2 hg hy_ode hy_bc1 hy_bc2 ht
  · rintro ⟨_, hy_eq⟩
    have hcongr : Set.EqOn y (zeroModalSol T δ₁ δ₂ c₁ c₂ g) (Set.Icc 0 T) := hy_eq
    refine ⟨hfwd.1.congr hcongr, fun t ht ↦ ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr hcongr ht]; exact hfwd.2.1 t ht
    · rw [hy_eq 0 ⟨le_rfl, hT.le⟩, hy_eq T ⟨hT.le, le_rfl⟩]; exact hfwd.2.2.1
    · rw [derivWithin_congr hcongr (hy_eq 0 ⟨le_rfl, hT.le⟩),
        derivWithin_congr hcongr (hy_eq T ⟨hT.le, le_rfl⟩)]
      exact hfwd.2.2.2

/-- Forward and converse Green's function characterization for the nonlocal harmonic BVP
$y''(t) + \lambda_{k+1}^2 y(t) = g(t)$ with $y(0) + \delta_1 y(T) = c_1$ and
$y'(0) + \delta_2 y'(T) = c_2$. -/
theorem harmonicModalSol_iff {T δ₁ δ₂ c₁ c₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (k : ℕ)
    {g y : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) :
    (ContDiffOn ℝ 2 y (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) t +
        (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 * y t = g t) ∧
      y 0 + δ₁ * y T = c₁ ∧
      derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = c₂) ↔
    (ContDiffOn ℝ 2 (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, y t = harmonicModalSol T δ₁ δ₂ c₁ c₂ g k t) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hlam_pos : 0 < lam := Fourier.samarskiiIonkinFreq_succ_pos k
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  let rk := rhoMode δ₁ δ₂ T k
  have hrk_pos : 0 < rk := rhoMode_pos hc1 T k
  have hrk_ne : rk ≠ 0 := hrk_pos.ne'
  let ge : ℝ → ℝ := fun τ ↦ g (clampIcc 0 T τ)
  have hge_cont : Continuous ge := hg.comp_continuous (continuous_clampIcc 0 T)
    (clampIcc_mem hT.le)
  let gc : ℝ → ℝ := fun τ ↦ Real.cos (lam * τ) * ge τ
  let gs : ℝ → ℝ := fun τ ↦ Real.sin (lam * τ) * ge τ
  have hgc_cont : Continuous gc := (by fun_prop : Continuous fun τ ↦ Real.cos (lam * τ)).mul
    hge_cont
  have hgs_cont : Continuous gs := (by fun_prop : Continuous fun τ ↦ Real.sin (lam * τ)).mul
    hge_cont
  let Ic : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, gc τ
  let Is : ℝ → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, gs τ
  have hIc_deriv : ∀ t : ℝ, HasDerivAt Ic (gc t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgc_cont.intervalIntegrable 0 t)
      hgc_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgc_cont.continuousAt
  have hIs_deriv : ∀ t : ℝ, HasDerivAt Is (gs t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hgs_cont.intervalIntegrable 0 t)
      hgs_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hgs_cont.continuousAt
  let kc : ℝ → ℝ := fun τ ↦ -(1 / (rk * lam)) *
    (δ₁ * Real.sin (lam * (T - τ)) - δ₁ * δ₂ * Real.sin (lam * τ))
  let ks : ℝ → ℝ := fun τ ↦ -(1 / (rk * lam)) *
    (δ₂ * Real.cos (lam * (T - τ)) + δ₁ * δ₂ * Real.cos (lam * τ))
  let Kc : ℝ := ∫ τ in (0 : ℝ)..T, kc τ * ge τ
  let Ks : ℝ := ∫ τ in (0 : ℝ)..T, ks τ * ge τ
  let vp : ℝ → ℝ := fun t ↦
    (Real.sin (lam * t) / lam) * Ic t - (Real.cos (lam * t) / lam) * Is t
  let w_smooth : ℝ → ℝ := fun t ↦
    harmonicModalHom T δ₁ δ₂ c₁ c₂ k t + Kc * Real.cos (lam * t) + Ks * Real.sin (lam * t) + vp t
  have hw_eq : ∀ t ∈ Set.Icc 0 T, harmonicModalSol T δ₁ δ₂ c₁ c₂ g k t = w_smooth t := by
    intro t ht
    rw [harmonicModalSol_def]
    let gbase : ℝ → ℝ → ℝ := fun s τ ↦ kc τ * Real.cos (lam * s) + ks τ * Real.sin (lam * s)
    have hgbase_eq : ∀ s τ : ℝ, -(1 / (rk * lam)) *
        (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * s) +
          δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * s) +
          δ₁ * δ₂ * Real.sin (lam * (s - τ))) = gbase s τ := by
      intro s τ; dsimp [gbase, kc, ks]
      rw [show lam * (s - τ) = lam * s - lam * τ by ring, Real.sin_sub]; ring
    have hcongrT : ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ =
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * ge τ :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hT.le] at hτ; dsimp [ge]; rw [clampIcc_eq_of_mem hτ]
    have h1_int : IntervalIntegrable (fun τ ↦
        (gbase t τ + (1 / lam) * Real.sin (lam * (t - τ))) * ge τ) volume 0 t :=
      (by fun_prop : Continuous _).intervalIntegrable 0 t
    have h2_int : IntervalIntegrable (fun τ ↦ gbase t τ * ge τ) volume t T :=
      (by fun_prop : Continuous _).intervalIntegrable t T
    have hc1_eq : EqOn (fun τ ↦ (gbase t τ + (1 / lam) * Real.sin (lam * (t - τ))) * ge τ)
        (fun τ ↦ greenMode δ₁ δ₂ T k t τ * ge τ) (uIcc 0 t) := by
      intro τ hτ; dsimp only []
      rw [uIcc_of_le ht.1] at hτ
      rcases lt_or_eq_of_le hτ.2 with hlt | rfl
      · rw [greenMode_of_lt δ₁ δ₂ T k hlt, hgbase_eq]
      · rw [greenMode_of_le δ₁ δ₂ T k le_rfl, hgbase_eq]; simp
    have hc2_eq : EqOn (fun τ ↦ gbase t τ * ge τ)
        (fun τ ↦ greenMode δ₁ δ₂ T k t τ * ge τ) (uIcc t T) := by
      intro τ hτ; dsimp only []
      rw [uIcc_of_le ht.2] at hτ
      rw [greenMode_of_le δ₁ δ₂ T k hτ.1, hgbase_eq]
    have hc1_int : ∫ τ in (0 : ℝ)..t, greenMode δ₁ δ₂ T k t τ * ge τ =
        ∫ τ in (0 : ℝ)..t, (gbase t τ + (1 / lam) * Real.sin (lam * (t - τ))) * ge τ :=
      intervalIntegral.integral_congr hc1_eq.symm
    have hc2_int : ∫ τ in t..T, greenMode δ₁ δ₂ T k t τ * ge τ =
        ∫ τ in t..T, gbase t τ * ge τ :=
      intervalIntegral.integral_congr hc2_eq.symm
    have hvp_eq : ∫ τ in (0 : ℝ)..t, (gbase t τ + (1 / lam) * Real.sin (lam * (t - τ))) * ge τ =
        (∫ τ in (0 : ℝ)..t, gbase t τ * ge τ) + vp t := by
      have hb : IntervalIntegrable (fun τ ↦ gbase t τ * ge τ) volume 0 t :=
        (by fun_prop : Continuous _).intervalIntegrable 0 t
      have hj1 : IntervalIntegrable (fun τ ↦ (Real.sin (lam * t) / lam) * gc τ) volume 0 t :=
        (continuous_const.mul hgc_cont).intervalIntegrable 0 t
      have hj2 : IntervalIntegrable (fun τ ↦ (Real.cos (lam * t) / lam) * gs τ) volume 0 t :=
        (continuous_const.mul hgs_cont).intervalIntegrable 0 t
      calc ∫ τ in (0 : ℝ)..t, (gbase t τ + (1 / lam) * Real.sin (lam * (t - τ))) * ge τ
          = ∫ τ in (0 : ℝ)..t, (gbase t τ * ge τ +
              ((Real.sin (lam * t) / lam) * gc τ - (Real.cos (lam * t) / lam) * gs τ)) :=
            intervalIntegral.integral_congr fun τ _ ↦ by
              dsimp [gc, gs]
              rw [show lam * (t - τ) = lam * t - lam * τ by ring, Real.sin_sub]
              field_simp [hlam_ne]
        _ = (∫ τ in (0 : ℝ)..t, gbase t τ * ge τ) + vp t := by
            rw [intervalIntegral.integral_add hb (hj1.sub hj2),
              intervalIntegral.integral_sub hj1 hj2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hbase_T : (∫ τ in (0 : ℝ)..t, gbase t τ * ge τ) +
        (∫ τ in t..T, gbase t τ * ge τ) = Kc * Real.cos (lam * t) + Ks * Real.sin (lam * t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous _).intervalIntegrable 0 t) h2_int]
      have hkc_i : IntervalIntegrable (fun τ ↦ Real.cos (lam * t) * (kc τ * ge τ)) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hks_i : IntervalIntegrable (fun τ ↦ Real.sin (lam * t) * (ks τ * ge τ)) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      calc ∫ τ in (0 : ℝ)..T, gbase t τ * ge τ
          = ∫ τ in (0 : ℝ)..T, (Real.cos (lam * t) * (kc τ * ge τ) +
              Real.sin (lam * t) * (ks τ * ge τ)) :=
            intervalIntegral.integral_congr fun τ _ ↦ by dsimp [gbase]; ring
        _ = Kc * Real.cos (lam * t) + Ks * Real.sin (lam * t) := by
            rw [intervalIntegral.integral_add hkc_i hks_i, intervalIntegral.integral_const_mul,
              intervalIntegral.integral_const_mul]
            dsimp [Kc, Ks]; ring
    rw [hcongrT, ← intervalIntegral.integral_add_adjacent_intervals
      (h1_int.congr_uIoo (hc1_eq.mono uIoo_subset_uIcc_self))
      (h2_int.congr_uIoo (hc2_eq.mono uIoo_subset_uIcc_self)), hc1_int, hc2_int, hvp_eq]
    dsimp [w_smooth]; linarith [hbase_T]
  let hom_deriv : ℝ → ℝ := fun t ↦ (1 / rk) *
    (c₁ * (-lam * Real.sin (lam * t) + δ₂ * lam * Real.sin (lam * (T - t))) +
      c₂ * (Real.cos (lam * t) + δ₁ * Real.cos (lam * (T - t))))
  let w_deriv : ℝ → ℝ := fun t ↦
    hom_deriv t - lam * Kc * Real.sin (lam * t) + lam * Ks * Real.cos (lam * t) +
      (Real.cos (lam * t) * Ic t + Real.sin (lam * t) * Is t)
  have hhom_d1 : ∀ t : ℝ, HasDerivAt (harmonicModalHom T δ₁ δ₂ c₁ c₂ k) (hom_deriv t) t := by
    intro t
    have h1 := ((hasDerivAt_cos_freq lam t).add
      ((hasDerivAt_cos_freq_sub lam T t).const_mul δ₂)).const_mul c₁
    have h2 := ((hasDerivAt_sin_freq lam t).sub
      ((hasDerivAt_sin_freq_sub lam T t).const_mul δ₁)).const_mul (c₂ / lam)
    refine (((h1.add h2).const_mul (1 / rk)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · change harmonicModalHom T δ₁ δ₂ c₁ c₂ k s =
        (1 / rk) * (c₁ * (Real.cos (lam * s) + δ₂ * Real.cos (lam * (T - s))) +
          (c₂ / lam) * (Real.sin (lam * s) - δ₁ * Real.sin (lam * (T - s))))
      rfl
    · dsimp only [hom_deriv]; field_simp [hlam_ne, hrk_ne]; ring
  have hvp_d1 : ∀ t : ℝ, HasDerivAt vp
      (Real.cos (lam * t) * Ic t + Real.sin (lam * t) * Is t) t := by
    intro t
    have h1 := ((hasDerivAt_sin_freq lam t).div_const lam).mul (hIc_deriv t)
    have h2 := ((hasDerivAt_cos_freq lam t).div_const lam).mul (hIs_deriv t)
    refine (h1.sub h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)
      |>.congr_deriv ?_
    dsimp only [gc, gs]; field_simp [hlam_ne]; ring
  have hw_d1 : ∀ t : ℝ, HasDerivAt w_smooth (w_deriv t) t := by
    intro t
    have hb1 := (hasDerivAt_cos_freq lam t).const_mul Kc
    have hb2 := (hasDerivAt_sin_freq lam t).const_mul Ks
    refine ((((hhom_d1 t).add hb1).add hb2).add (hvp_d1 t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ rfl) |>.congr_deriv ?_
    dsimp only [w_deriv]; ring
  have hw_d2 : ∀ t : ℝ, HasDerivAt w_deriv (-lam ^ 2 * w_smooth t + ge t) t := by
    intro t
    have hhom_d2 : HasDerivAt hom_deriv
        (-lam ^ 2 * harmonicModalHom T δ₁ δ₂ c₁ c₂ k t) t := by
      have h1 := (((hasDerivAt_sin_freq lam t).const_mul (-lam)).add
        ((hasDerivAt_sin_freq_sub lam T t).const_mul (δ₂ * lam))).const_mul c₁
      have h2 := ((hasDerivAt_cos_freq lam t).add
        ((hasDerivAt_cos_freq_sub lam T t).const_mul δ₁)).const_mul c₂
      refine (((h1.add h2).const_mul (1 / rk)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ rfl)).congr_deriv ?_
      change _ = -lam ^ 2 * ((1 / rk) *
        (c₁ * (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t))) +
          (c₂ / lam) * (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))))
      field_simp [hlam_ne, hrk_ne]; ring
    have hb1 := (hasDerivAt_sin_freq lam t).const_mul (-lam * Kc)
    have hb2 := (hasDerivAt_cos_freq lam t).const_mul (lam * Ks)
    have hvp_d2 : HasDerivAt (fun s ↦ Real.cos (lam * s) * Ic s + Real.sin (lam * s) * Is s)
        (-lam ^ 2 * vp t + ge t) t := by
      have hp1 := (hasDerivAt_cos_freq lam t).mul (hIc_deriv t)
      have hp2 := (hasDerivAt_sin_freq lam t).mul (hIs_deriv t)
      refine (hp1.add hp2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ rfl)
        |>.congr_deriv ?_
      dsimp only [vp, gc, gs]
      have hsc : Real.cos (lam * t) ^ 2 + Real.sin (lam * t) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (lam * t)
      field_simp [hlam_ne]
      rw [show Real.sin (lam * t) ^ 2 = 1 - Real.cos (lam * t) ^ 2 by linarith [hsc]]
      ring
    refine (((hhom_d2.add hb1).add hb2).add hvp_d2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only [w_deriv, Pi.add_apply]; ring)
      |>.congr_deriv ?_
    dsimp only [w_smooth]; ring
  have hw_cont : Continuous w_smooth :=
    continuous_iff_continuousAt.mpr fun t ↦ (hw_d1 t).continuousAt
  have hw_c2_smooth := contDiffOn_two_of_hasDerivWithinAt hT
    (fun t _ ↦ (hw_d1 t).hasDerivWithinAt) (fun t _ ↦ (hw_d2 t).hasDerivWithinAt)
    ((continuous_const.mul hw_cont).add hge_cont).continuousOn
  have hw_contDiff : ContDiffOn ℝ 2 (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) :=
    hw_c2_smooth.1.congr hw_eq
  have hw_d1_Icc : ∀ t ∈ Set.Icc 0 T,
      derivWithin (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) t = w_deriv t := by
    intro t ht
    rw [derivWithin_congr hw_eq (hw_eq t ht), hw_c2_smooth.2.1 t ht]
  have hw_ode_Icc : ∀ t ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) t +
        lam ^ 2 * harmonicModalSol T δ₁ δ₂ c₁ c₂ g k t = g t := by
    intro t ht
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hw_d1_Icc (hw_d1_Icc t ht),
      (hw_d2 t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t ht), hw_eq t ht]
    dsimp [ge]; rw [clampIcc_eq_of_mem ht]; ring
  have hw_bc1 : harmonicModalSol T δ₁ δ₂ c₁ c₂ g k 0 +
      δ₁ * harmonicModalSol T δ₁ δ₂ c₁ c₂ g k T = c₁ := by
    rw [hw_eq 0 ⟨le_rfl, hT.le⟩, hw_eq T ⟨hT.le, le_rfl⟩]
    have hIc0 : Ic 0 = 0 := intervalIntegral.integral_same
    have hIs0 : Is 0 = 0 := intervalIntegral.integral_same
    have hhom_bc1 : harmonicModalHom T δ₁ δ₂ c₁ c₂ k 0 +
        δ₁ * harmonicModalHom T δ₁ δ₂ c₁ c₂ k T = c₁ := by
      have h0 : harmonicModalHom T δ₁ δ₂ c₁ c₂ k 0 =
          (1 / rk) * (c₁ * (Real.cos (lam * 0) + δ₂ * Real.cos (lam * (T - 0))) +
            (c₂ / lam) * (Real.sin (lam * 0) - δ₁ * Real.sin (lam * (T - 0)))) := rfl
      have hT' : harmonicModalHom T δ₁ δ₂ c₁ c₂ k T =
          (1 / rk) * (c₁ * (Real.cos (lam * T) + δ₂ * Real.cos (lam * (T - T))) +
            (c₂ / lam) * (Real.sin (lam * T) - δ₁ * Real.sin (lam * (T - T)))) := rfl
      rw [h0, hT']
      simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
      have hrk_def : rk = 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ := rhoMode_def δ₁ δ₂ T k
      field_simp [hlam_ne, hrk_ne]
      rw [hrk_def]; ring
    have hinhom_bc1 : (Kc * Real.cos (lam * 0) + Ks * Real.sin (lam * 0) + vp 0) +
        δ₁ * (Kc * Real.cos (lam * T) + Ks * Real.sin (lam * T) + vp T) = 0 := by
      dsimp [vp]
      rw [hIc0, hIs0, mul_zero, Real.cos_zero, Real.sin_zero]
      have hint_kc : IntervalIntegrable (fun τ ↦ kc τ * ge τ) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hint_ks : IntervalIntegrable (fun τ ↦ ks τ * ge τ) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hint_gc : IntervalIntegrable gc volume 0 T := hgc_cont.intervalIntegrable 0 T
      have hint_gs : IntervalIntegrable gs volume 0 T := hgs_cont.intervalIntegrable 0 T
      calc (Kc * 1 + Ks * 0 + (0 / lam * 0 - 1 / lam * 0)) +
          δ₁ * (Kc * Real.cos (lam * T) + Ks * Real.sin (lam * T) +
            (Real.sin (lam * T) / lam * Ic T - Real.cos (lam * T) / lam * Is T))
          = (1 + δ₁ * Real.cos (lam * T)) * Kc + (δ₁ * Real.sin (lam * T)) * Ks +
              (δ₁ * Real.sin (lam * T) / lam) * Ic T -
              (δ₁ * Real.cos (lam * T) / lam) * Is T := by ring
        _ = ∫ τ in (0 : ℝ)..T, ((1 + δ₁ * Real.cos (lam * T)) * kc τ +
              (δ₁ * Real.sin (lam * T)) * ks τ +
              (δ₁ * Real.sin (lam * T) / lam) * Real.cos (lam * τ) -
              (δ₁ * Real.cos (lam * T) / lam) * Real.sin (lam * τ)) * ge τ := by
            dsimp [Kc, Ks, Ic, Is, gc, gs]
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add (hint_kc.const_mul _) (hint_ks.const_mul _),
              ← intervalIntegral.integral_add
                ((hint_kc.const_mul _).add (hint_ks.const_mul _)) (hint_gc.const_mul _),
              ← intervalIntegral.integral_sub
                (((hint_kc.const_mul _).add (hint_ks.const_mul _)).add (hint_gc.const_mul _))
                (hint_gs.const_mul _)]
            exact intervalIntegral.integral_congr fun τ _ ↦ by ring
        _ = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            dsimp only [kc, ks]
            rw [show lam * (T - τ) = lam * T - lam * τ by ring, Real.sin_sub, Real.cos_sub]
            have hrk_def : rk = 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ :=
              rhoMode_def δ₁ δ₂ T k
            have hcs : Real.cos (lam * T) ^ 2 + Real.sin (lam * T) ^ 2 = 1 :=
              Real.cos_sq_add_sin_sq (lam * T)
            field_simp [hlam_ne, hrk_ne]
            rw [hrk_def]
            linear_combination -δ₁ * δ₂ * Real.sin (lam * τ) * ge τ * hcs
        _ = 0 := intervalIntegral.integral_zero
    dsimp [w_smooth]; linarith
  have hw_bc2 : derivWithin (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) 0 +
      δ₂ * derivWithin (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) T = c₂ := by
    rw [hw_d1_Icc 0 ⟨le_rfl, hT.le⟩, hw_d1_Icc T ⟨hT.le, le_rfl⟩]
    have hIc0 : Ic 0 = 0 := intervalIntegral.integral_same
    have hIs0 : Is 0 = 0 := intervalIntegral.integral_same
    have hhom_bc2 : hom_deriv 0 + δ₂ * hom_deriv T = c₂ := by
      dsimp only [hom_deriv]
      simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
      have hrk_def : rk = 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ := rhoMode_def δ₁ δ₂ T k
      field_simp [hrk_ne]
      rw [hrk_def]; ring
    have hinhom_bc2 : (-lam * Kc * Real.sin (lam * 0) + lam * Ks * Real.cos (lam * 0) +
        (Real.cos (lam * 0) * Ic 0 + Real.sin (lam * 0) * Is 0)) +
      δ₂ * (-lam * Kc * Real.sin (lam * T) + lam * Ks * Real.cos (lam * T) +
        (Real.cos (lam * T) * Ic T + Real.sin (lam * T) * Is T)) = 0 := by
      rw [hIc0, hIs0, mul_zero, Real.cos_zero, Real.sin_zero]
      have hint_kc : IntervalIntegrable (fun τ ↦ kc τ * ge τ) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hint_ks : IntervalIntegrable (fun τ ↦ ks τ * ge τ) volume 0 T :=
        (by fun_prop : Continuous _).intervalIntegrable 0 T
      have hint_gc : IntervalIntegrable gc volume 0 T := hgc_cont.intervalIntegrable 0 T
      have hint_gs : IntervalIntegrable gs volume 0 T := hgs_cont.intervalIntegrable 0 T
      calc (-lam * Kc * 0 + lam * Ks * 1 + (1 * 0 + 0 * 0)) +
          δ₂ * (-lam * Kc * Real.sin (lam * T) + lam * Ks * Real.cos (lam * T) +
            (Real.cos (lam * T) * Ic T + Real.sin (lam * T) * Is T))
          = (-δ₂ * lam * Real.sin (lam * T)) * Kc +
              (lam * (1 + δ₂ * Real.cos (lam * T))) * Ks +
              (δ₂ * Real.cos (lam * T)) * Ic T +
              (δ₂ * Real.sin (lam * T)) * Is T := by ring
        _ = ∫ τ in (0 : ℝ)..T, ((-δ₂ * lam * Real.sin (lam * T)) * kc τ +
              (lam * (1 + δ₂ * Real.cos (lam * T))) * ks τ +
              (δ₂ * Real.cos (lam * T)) * Real.cos (lam * τ) +
              (δ₂ * Real.sin (lam * T)) * Real.sin (lam * τ)) * ge τ := by
            dsimp [Kc, Ks, Ic, Is, gc, gs]
            rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add (hint_kc.const_mul _) (hint_ks.const_mul _),
              ← intervalIntegral.integral_add
                ((hint_kc.const_mul _).add (hint_ks.const_mul _)) (hint_gc.const_mul _),
              ← intervalIntegral.integral_add
                (((hint_kc.const_mul _).add (hint_ks.const_mul _)).add (hint_gc.const_mul _))
                (hint_gs.const_mul _)]
            exact intervalIntegral.integral_congr fun τ _ ↦ by ring
        _ = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            dsimp only [kc, ks]
            rw [show lam * (T - τ) = lam * T - lam * τ by ring, Real.sin_sub, Real.cos_sub]
            have hrk_def : rk = 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ :=
              rhoMode_def δ₁ δ₂ T k
            have hcs : Real.cos (lam * T) ^ 2 + Real.sin (lam * T) ^ 2 = 1 :=
              Real.cos_sq_add_sin_sq (lam * T)
            field_simp [hlam_ne, hrk_ne]
            rw [hrk_def]
            linear_combination δ₁ * δ₂ * Real.cos (lam * τ) * ge τ * hcs
        _ = 0 := intervalIntegral.integral_zero
    dsimp [w_deriv]; linarith
  constructor
  · rintro ⟨hy_c2, hy_ode, hy_bc1, hy_bc2⟩
    refine ⟨hw_contDiff, fun t ht ↦ ?_⟩
    let d : ℝ → ℝ := fun s ↦ y s - harmonicModalSol T δ₁ δ₂ c₁ c₂ g k s
    have hd_c2 : ContDiffOn ℝ 2 d (Set.Icc 0 T) := hy_c2.sub hw_contDiff
    obtain ⟨hd1, hd2⟩ := hasDerivWithinAt_of_contDiffOn_two hT hd_c2
    have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
    have hd_d1_eq : ∀ s ∈ Set.Icc 0 T, derivWithin d (Set.Icc 0 T) s =
        derivWithin y (Set.Icc 0 T) s -
          derivWithin (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) s := by
      intro s hs_mem
      have hy1 := (hasDerivWithinAt_of_contDiffOn_two hT hy_c2).1 s hs_mem
      have hw1 := (hasDerivWithinAt_of_contDiffOn_two hT hw_contDiff).1 s hs_mem
      exact (hy1.sub hw1).derivWithin (hs s hs_mem)
    have hd_ode : ∀ s ∈ Set.Icc 0 T,
        iteratedDerivWithin 2 d (Set.Icc 0 T) s + lam ^ 2 * d s = 0 := by
      intro s hs_mem
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hd_d1_eq (hd_d1_eq s hs_mem)]
      have hy2 := (hasDerivWithinAt_of_contDiffOn_two hT hy_c2).2 s hs_mem
      have hw2 := (hasDerivWithinAt_of_contDiffOn_two hT hw_contDiff).2 s hs_mem
      have hsub : derivWithin (fun x ↦ derivWithin y (Set.Icc 0 T) x -
          derivWithin (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) x) (Set.Icc 0 T) s =
          iteratedDerivWithin 2 y (Set.Icc 0 T) s -
            iteratedDerivWithin 2 (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) s :=
        (hy2.sub hw2).derivWithin (hs s hs_mem)
      rw [hsub]
      dsimp [d]; linarith [hy_ode s hs_mem, hw_ode_Icc s hs_mem]
    let A : ℝ := d 0
    let B : ℝ := derivWithin d (Set.Icc 0 T) 0 / lam
    let e : ℝ → ℝ := fun s ↦ d s - A * Real.cos (lam * s) - B * Real.sin (lam * s)
    let e' : ℝ → ℝ := fun s ↦
      derivWithin d (Set.Icc 0 T) s + A * lam * Real.sin (lam * s) - B * lam * Real.cos (lam * s)
    have he1 : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt e (e' s) (Set.Icc 0 T) s := by
      intro s hs_mem
      have hc := ((hasDerivAt_cos_freq lam s).const_mul A).hasDerivWithinAt (s := Set.Icc 0 T)
      have hsn := ((hasDerivAt_sin_freq lam s).const_mul B).hasDerivWithinAt (s := Set.Icc 0 T)
      refine ((((hd1 s hs_mem).sub hc).sub hsn).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      dsimp only [e']; ring
    have he2 : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt e' (-lam ^ 2 * e s) (Set.Icc 0 T) s := by
      intro s hs_mem
      have hc := ((hasDerivAt_sin_freq lam s).const_mul (A * lam)).hasDerivWithinAt
        (s := Set.Icc 0 T)
      have hsn := ((hasDerivAt_cos_freq lam s).const_mul (B * lam)).hasDerivWithinAt
        (s := Set.Icc 0 T)
      refine ((((hd2 s hs_mem).add hc).sub hsn).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      dsimp only [e]; linarith [hd_ode s hs_mem]
    let E : ℝ → ℝ := fun s ↦ e' s * e' s + lam ^ 2 * (e s * e s)
    have hE_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt E 0 (Set.Icc 0 T) s := by
      intro s hs_mem
      have h1 := (he2 s hs_mem).mul (he2 s hs_mem)
      have h2 := ((he1 s hs_mem).mul (he1 s hs_mem)).const_mul (lam ^ 2)
      exact ((h1.add h2).congr (fun _ _ ↦ rfl) rfl).congr_deriv (by ring)
    have hE_const := eq_const_of_derivWithin_eq_zero hT.le hE_deriv
    have hE0 : E 0 = 0 := by
      dsimp only [E, e, e', A, B]
      rw [mul_zero, Real.cos_zero, Real.sin_zero]
      field_simp [hlam_ne]; ring
    have he_zero : ∀ s ∈ Set.Icc 0 T, d s = A * Real.cos (lam * s) + B * Real.sin (lam * s) := by
      intro s hs_mem
      have hEs : (e' s) ^ 2 + lam ^ 2 * (e s) ^ 2 = 0 := by
        have h := (hE_const s hs_mem).trans hE0
        dsimp only [E] at h; linarith [sq (e' s), sq (e s)]
      have hes2 : (e s) ^ 2 = 0 := by
        have hpos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
        nlinarith [sq_nonneg (e' s), sq_nonneg (e s)]
      have hes : e s = 0 := sq_eq_zero_iff.mp hes2
      dsimp [e] at hes; linarith
    have hd'_trig : ∀ s ∈ Set.Icc 0 T, derivWithin d (Set.Icc 0 T) s =
        -A * lam * Real.sin (lam * s) + B * lam * Real.cos (lam * s) := by
      intro s hs_mem
      have hEs : (e' s) ^ 2 + lam ^ 2 * (e s) ^ 2 = 0 := by
        have h := (hE_const s hs_mem).trans hE0
        dsimp only [E] at h; linarith [sq (e' s), sq (e s)]
      have hes'2 : (e' s) ^ 2 = 0 := by
        have hpos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
        nlinarith [sq_nonneg (e' s), sq_nonneg (e s)]
      have hes' : e' s = 0 := sq_eq_zero_iff.mp hes'2
      dsimp [e'] at hes'; linarith
    have hsys1 : (1 + δ₁ * Real.cos (lam * T)) * A + (δ₁ * Real.sin (lam * T)) * B = 0 := by
      have hbc : d 0 + δ₁ * d T = 0 := by dsimp [d]; linarith
      rw [he_zero 0 ⟨le_rfl, hT.le⟩, he_zero T ⟨hT.le, le_rfl⟩, mul_zero, Real.cos_zero,
        Real.sin_zero] at hbc
      linarith
    have hsys2 : (-δ₂ * Real.sin (lam * T)) * A + (1 + δ₂ * Real.cos (lam * T)) * B = 0 := by
      have hbc : derivWithin d (Set.Icc 0 T) 0 + δ₂ * derivWithin d (Set.Icc 0 T) T = 0 := by
        rw [hd_d1_eq 0 ⟨le_rfl, hT.le⟩, hd_d1_eq T ⟨hT.le, le_rfl⟩]; linarith
      rw [hd'_trig 0 ⟨le_rfl, hT.le⟩, hd'_trig T ⟨hT.le, le_rfl⟩, mul_zero, Real.cos_zero,
        Real.sin_zero] at hbc
      have hlam_eq : lam * ((-δ₂ * Real.sin (lam * T)) * A +
          (1 + δ₂ * Real.cos (lam * T)) * B) = 0 := by linarith
      exact (mul_eq_zero.mp hlam_eq).resolve_left hlam_ne
    have hdet : (1 + δ₁ * Real.cos (lam * T)) * (1 + δ₂ * Real.cos (lam * T)) +
        δ₁ * δ₂ * Real.sin (lam * T) ^ 2 = rk := by
      rw [show rk = 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ from rhoMode_def δ₁ δ₂ T k]
      linear_combination δ₁ * δ₂ * (Real.cos_sq_add_sin_sq (lam * T))
    have hA0 : A = 0 := by
      have hrkA : rk * A = 0 := by
        linear_combination (1 + δ₂ * Real.cos (lam * T)) * hsys1 -
          (δ₁ * Real.sin (lam * T)) * hsys2 - A * hdet
      exact (mul_eq_zero.mp hrkA).resolve_left hrk_ne
    have hB0 : B = 0 := by
      have hrkB : rk * B = 0 := by
        linear_combination (δ₂ * Real.sin (lam * T)) * hsys1 +
          (1 + δ₁ * Real.cos (lam * T)) * hsys2 - B * hdet
      exact (mul_eq_zero.mp hrkB).resolve_left hrk_ne
    have hdt := he_zero t ht
    rw [hA0, hB0] at hdt; dsimp [d] at hdt; linarith
  · rintro ⟨_, hy_eq⟩
    have hcongr : Set.EqOn y (harmonicModalSol T δ₁ δ₂ c₁ c₂ g k) (Set.Icc 0 T) := hy_eq
    refine ⟨hw_contDiff.congr hcongr, fun t ht ↦ ?_, ?_, ?_⟩
    · rw [iteratedDerivWithin_congr hcongr ht, hy_eq t ht]; exact hw_ode_Icc t ht
    · rw [hy_eq 0 ⟨le_rfl, hT.le⟩, hy_eq T ⟨hT.le, le_rfl⟩]; exact hw_bc1
    · rw [derivWithin_congr hcongr (hy_eq 0 ⟨le_rfl, hT.le⟩),
        derivWithin_congr hcongr (hy_eq T ⟨hT.le, le_rfl⟩)]
      exact hw_bc2

/-- Pointwise bound on the $(k + 1)$-th modal temporal Green's function $G_{k+1}(t, \tau)$ under
`CondC1 δ₁ δ₂`. -/
theorem abs_greenMode_le {δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) (T : ℝ) (k : ℕ) (t τ : ℝ) :
    |greenMode δ₁ δ₂ T k t τ| ≤
      (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) /
        Fourier.samarskiiIonkinFreq (k + 1) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hlam_pos : 0 < lam := Fourier.samarskiiIonkinFreq_succ_pos k
  have hrk_pos : 0 < rhoMode δ₁ δ₂ T k := rhoMode_pos hc1 T k
  have hrk_le : 1 / rhoMode δ₁ δ₂ T k ≤ rhoBound δ₁ δ₂ := inv_rhoMode_le_rhoBound hc1 T k
  have hr_pos : 0 < rhoBound δ₁ δ₂ := rhoBound_pos hc1
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  let trig := δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
    δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) + δ₁ * δ₂ * Real.sin (lam * (t - τ))
  have htrig : |trig| ≤ δ₁ + δ₂ + δ₁ * δ₂ := by
    have hsc1 : |Real.sin (lam * (T - τ)) * Real.cos (lam * t)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_sin_le_one (lam * (T - τ)), Real.abs_cos_le_one (lam * t),
        abs_nonneg (Real.sin (lam * (T - τ)))]
    have hsc2 : |Real.cos (lam * (T - τ)) * Real.sin (lam * t)| ≤ 1 := by
      rw [abs_mul]
      nlinarith [Real.abs_cos_le_one (lam * (T - τ)), Real.abs_sin_le_one (lam * t),
        abs_nonneg (Real.cos (lam * (T - τ)))]
    have h1 : |δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t)| ≤ δ₁ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hδ₁]; exact mul_le_of_le_one_right hδ₁ hsc1
    have h2 : |δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t)| ≤ δ₂ := by
      rw [mul_assoc, abs_mul, abs_of_nonneg hδ₂]; exact mul_le_of_le_one_right hδ₂ hsc2
    have h3 : |δ₁ * δ₂ * Real.sin (lam * (t - τ))| ≤ δ₁ * δ₂ := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hδ₁ hδ₂)]
      exact mul_le_of_le_one_right (mul_nonneg hδ₁ hδ₂) (Real.abs_sin_le_one _)
    exact ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)).trans (by linarith)
  have hbase : |-(1 / (rhoMode δ₁ δ₂ T k * lam)) * trig| ≤
      2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂) / lam := by
    rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr (mul_pos hrk_pos hlam_pos)),
      show 1 / (rhoMode δ₁ δ₂ T k * lam) * |trig| =
        ((1 / rhoMode δ₁ δ₂ T k) * |trig|) / lam by ring]
    refine div_le_div_of_nonneg_right ?_ hlam_pos.le
    calc (1 / rhoMode δ₁ δ₂ T k) * |trig|
        ≤ rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂) :=
          mul_le_mul hrk_le htrig (abs_nonneg _) hr_pos.le
      _ ≤ 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂) := by
          nlinarith [add_nonneg (add_nonneg hδ₁ hδ₂) (mul_nonneg hδ₁ hδ₂)]
  by_cases hle : t ≤ τ
  · rw [greenMode_of_le δ₁ δ₂ T k hle]
    exact hbase.trans (div_le_div_of_nonneg_right (by linarith) hlam_pos.le)
  · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle)]
    refine (abs_add_le _ _).trans ?_
    have hsin : |(1 / lam) * Real.sin (lam * (t - τ))| ≤ 1 / lam := by
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hlam_pos)]
      exact mul_le_of_le_one_right (one_div_pos.mpr hlam_pos).le (Real.abs_sin_le_one _)
    calc |-(1 / (rhoMode δ₁ δ₂ T k * lam)) * trig| + |(1 / lam) * Real.sin (lam * (t - τ))|
        ≤ 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂) / lam + 1 / lam := add_le_add hbase hsin
      _ = (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) / lam := by ring

end Papers.arxiv_2110_15578
