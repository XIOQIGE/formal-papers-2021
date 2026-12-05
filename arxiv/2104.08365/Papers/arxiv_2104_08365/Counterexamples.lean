/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Armstrong-Goodall, R. S. MacKay,
   "Dobrushin and Steif metrics are equal", arXiv:2104.08365, https://arxiv.org/abs/2104.08365.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.SetTheory.Descriptive.VitaliSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Polish
public import Papers.arxiv_2104_08365.Defs
public import Papers.arxiv_2104_08365.SemiMetric

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.ProjIcc

/-!
# Counterexamples for Unguarded Dobrushin Smoothness and Kantorovich Semi-Metric Reduction

Counterexamples (under standard Lean axioms) on Polish Borel metric spaces establishing the
necessity of the regularity
and boundedness hypotheses in `Papers/arxiv-2104.08365/Defs.lean` and
`Papers/arxiv-2104.08365/SemiMetric.lean`:

1. **Necessity of product-topology continuity in $\mathcal{F}$**: on $\prod_{n \in \mathbb{N}}
   [0, 1]$, the Borel tail indicator `tailIndicator` satisfies $\|f\| = 0 \le 1$ yet lies outside
   $\bigcup_{e \in E} F_e$, while `tailPerturbed` has semi-norm $1$ and Dobrushin quotients $1 + M$
   exceeding `steifDist diracAllZeroIcc diracAllOneIcc = 1`.
2. **Necessity of `BddAbove (Set.range c)` in Kantorovich reduction**: on $\mathbb{N}$, continuous
   `natShiftCost` and `heavyTailNat` yield `dualSingleValues = ∅` while `dualMeasurablePairValues`
   is unbounded above ($\top \ne \bot$ in $\overline{\mathbb{R}}$).
3. **Necessity of upper semicontinuity / measurability in Kantorovich reduction**: on $[-1, 1]$,
   bounded `vitaliSemiMetric` achieves measurable pair value $1$ while `dualSingleValues = ∅`.

## Main declarations

* `tailEvent`, `tailIndicator`, `dobrushinSeminorm_tailIndicator`,
  `tailIndicator_notMem_biUnion_weightedLipschitzSet`: tail indicator outside $\bigcup_{e \in E}
  F_e$.
* `tailPerturbed`, `dobrushinSeminorm_tailPerturbed`, `steifDist_diracAllZeroIcc_diracAllOneIcc`,
  `not_bddAbove_unguardedDobrushinQuotients`, `sSup_unguardedDobrushinQuotients_ne_steifDist`,
  `iSup_ereal_unguardedDobrushinQuotients_ne_steifDist`: unit semi-norm perturbations.
* `natShiftCost`, `heavyTailNat`, `diracZeroNat`, `dualSingleValues_natShiftCost_eq_empty`,
  `exists_mem_dualMeasurablePairValues_natShiftCost_ge`,
  `iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues`: unbounded continuous semi-metric.
* `vitaliPotential`, `vitaliSemiMetric`, `diracNegOneIcc`, `uniformNonnegIcc`,
  `one_mem_dualMeasurablePairValues_vitaliSemiMetric`, `dualSingleValues_vitaliSemiMetric_eq_empty`,
  `sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues`,
  `sSup_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues`: bounded Vitali
  semi-metric counterexample on $[-1, 1]$.

## Source correspondence

* `main.tex`, lines 57, 62, 76, 86–88 (Erratum 1): `tailEvent`,
  `tailIndicator`, `tailPerturbed`, `tailIndicator_notMem_biUnion_weightedLipschitzSet`,
  `not_bddAbove_unguardedDobrushinQuotients`, `sSup_unguardedDobrushinQuotients_ne_steifDist`,
  `iSup_ereal_unguardedDobrushinQuotients_ne_steifDist`,
  `exists_counterexample_unguarded_dobrushinDist_eq_steifDist`.
* `main.tex`, line 162 (Erratum 2): `natShiftCost`, `heavyTailNat`,
  `dualSingleValues_natShiftCost_eq_empty`,
  `iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues`,
  `exists_counterexample_dualReduction_without_bddAbove`, `vitaliPotential`, `vitaliSemiMetric`,
  `dualSingleValues_vitaliSemiMetric_eq_empty`,
  `sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues`,
  `sSup_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues`,
  `exists_counterexample_dualReduction_without_upperSemicontinuous`.

## Formalization notes

* Formalizes standard Lean axioms Polish-space disproofs for both oversights documented in
  `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2104_08365

private lemma iSup_ereal_eq_top_of_forall_exists_ge {S : Set ℝ}
    (h : ∀ M : ℝ, ∃ r ∈ S, M ≤ r) : (⨆ r ∈ S, (r : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro M
  obtain ⟨r, hr, hMr⟩ := h (M + 1)
  exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le
    (le_iSup₂ (f := fun s (_ : s ∈ S) ↦ (s : EReal)) r hr)

private lemma iSup_ereal_ne_of_mem_of_eq_empty {A B : Set ℝ} {r : ℝ} (hr : r ∈ A) (hB : B = ∅) :
    (⨆ x ∈ A, (x : EReal)) ≠ (⨆ x ∈ B, (x : EReal)) := by
  rw [hB]; simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, ne_eq]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot r)
    (le_iSup₂ (f := fun x (_ : x ∈ A) ↦ (x : EReal)) r hr)

/-! ### Erratum 1: Borel tail counterexamples on $\prod_{n \in \mathbb{N}} [0, 1]$ -/

section TailCounterexamples

private lemma iSup_ediam_univ_unitIcc_le_one :
    (⨆ _ : ℕ, Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) ≤ 1 :=
  iSup_le fun _ ↦ Metric.ediam_le fun x _ y _ ↦ by
    rw [edist_dist, ← ENNReal.ofReal_one, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal
      (abs_le.mpr ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩)

private lemma iSup_ediam_univ_unitIcc_lt_top :
    (⨆ _ : ℕ, Metric.ediam (Set.univ : Set (Set.Icc (0 : ℝ) 1))) < ⊤ :=
  iSup_ediam_univ_unitIcc_le_one.trans_lt ENNReal.one_lt_top

/-- Constant configuration equal to `0` at every coordinate in `ℕ → Set.Icc (0 : ℝ) 1`. -/
def allZeroIcc : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, by norm_num⟩

lemma allZeroIcc_def : allZeroIcc = fun _ : ℕ ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =] theorem coe_allZeroIcc_apply (n : ℕ) : (allZeroIcc n : ℝ) = 0 := by rfl

/-- Constant configuration equal to `1` at every coordinate in `ℕ → Set.Icc (0 : ℝ) 1`. -/
def allOneIcc : ℕ → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨1, by norm_num⟩

lemma allOneIcc_def : allOneIcc = fun _ : ℕ ↦ (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =] theorem coe_allOneIcc_apply (n : ℕ) : (allOneIcc n : ℝ) = 1 := by rfl

/-- Borel tail event on `ℕ → Set.Icc (0 : ℝ) 1` consisting of configurations taking value `1` at
infinitely many coordinates. -/
def tailEvent : Set (ℕ → Set.Icc (0 : ℝ) 1) :=
  ⋂ N : ℕ, ⋃ n ≥ N, {x : ℕ → Set.Icc (0 : ℝ) 1 | (x n : ℝ) = 1}

lemma tailEvent_def :
    tailEvent = ⋂ N : ℕ, ⋃ n ≥ N, {x : ℕ → Set.Icc (0 : ℝ) 1 | (x n : ℝ) = 1} := by rfl

@[simp, grind =] theorem mem_tailEvent_iff {x : ℕ → Set.Icc (0 : ℝ) 1} :
    x ∈ tailEvent ↔ ∀ N : ℕ, ∃ n ≥ N, (x n : ℝ) = 1 := by simp [tailEvent_def]

/-- `tailEvent` is Borel measurable on the countable product space `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem measurableSet_tailEvent : MeasurableSet tailEvent := by
  rw [tailEvent_def]
  exact MeasurableSet.iInter fun _ ↦ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
    (measurable_subtype_coe.comp (measurable_pi_apply n)) (measurableSet_singleton (1 : ℝ))

/-- Membership in `tailEvent` is invariant under modifying a single coordinate `s : ℕ`. -/
theorem mem_tailEvent_iff_of_forall_ne_eq {s : ℕ} {x y : ℕ → Set.Icc (0 : ℝ) 1}
    (hxy : ∀ t ≠ s, x t = y t) : x ∈ tailEvent ↔ y ∈ tailEvent := by
  suffices ∀ {u v : ℕ → Set.Icc (0 : ℝ) 1}, (∀ t ≠ s, u t = v t) → u ∈ tailEvent → v ∈ tailEvent
    from ⟨this hxy, this fun t ht ↦ (hxy t ht).symm⟩
  intro u v huv hu; rw [mem_tailEvent_iff] at hu ⊢; intro N
  obtain ⟨n, hn, hun⟩ := hu (max N (s + 1))
  have hN : N ≤ n := (le_max_left N (s + 1)).trans hn
  have hne : n ≠ s := by have := (le_max_right N (s + 1)).trans hn; omega
  exact ⟨n, hN, by rw [← huv n hne, hun]⟩

/-- `allZeroIcc` does not belong to `tailEvent`. -/
theorem allZeroIcc_notMem_tailEvent : allZeroIcc ∉ tailEvent := by
  rw [mem_tailEvent_iff]; rintro h; obtain ⟨n, -, hn⟩ := h 0; norm_num at hn

/-- `allOneIcc` belongs to `tailEvent`. -/
theorem allOneIcc_mem_tailEvent : allOneIcc ∈ tailEvent :=
  mem_tailEvent_iff.mpr fun N ↦ ⟨N, le_rfl, rfl⟩

/-- Indicator function `1_{tailEvent} : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ` of `tailEvent`. -/
noncomputable def tailIndicator : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ := tailEvent.indicator 1

lemma tailIndicator_def : tailIndicator = tailEvent.indicator 1 := by rfl

@[simp, grind =] theorem tailIndicator_eq_one {x : ℕ → Set.Icc (0 : ℝ) 1} (hx : x ∈ tailEvent) :
    tailIndicator x = 1 := by rw [tailIndicator_def]; exact Set.indicator_of_mem hx 1

@[simp, grind =] theorem tailIndicator_eq_zero {x : ℕ → Set.Icc (0 : ℝ) 1} (hx : x ∉ tailEvent) :
    tailIndicator x = 0 := by rw [tailIndicator_def]; exact Set.indicator_of_notMem hx 1

/-- `tailIndicator` evaluates to `0` at the all-zero configuration `allZeroIcc`. -/
theorem tailIndicator_allZeroIcc : tailIndicator allZeroIcc = 0 :=
  tailIndicator_eq_zero allZeroIcc_notMem_tailEvent

@[simp] theorem tailIndicator_allOneIcc : tailIndicator allOneIcc = 1 :=
  tailIndicator_eq_one allOneIcc_mem_tailEvent

/-- `tailIndicator` is Borel measurable on `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem measurable_tailIndicator : Measurable tailIndicator := by
  rw [tailIndicator_def]; exact measurable_const.indicator measurableSet_tailEvent

/-- Every value of `tailIndicator` lies in `[0, 1]`. -/
theorem tailIndicator_mem_Icc (x : ℕ → Set.Icc (0 : ℝ) 1) :
    tailIndicator x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ tailEvent
  · rw [tailIndicator_eq_one hx]; norm_num
  · rw [tailIndicator_eq_zero hx]; norm_num

/-- `tailIndicator` is Bochner integrable against every finite Borel measure. -/
theorem integrable_tailIndicator (μ : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    Integrable tailIndicator μ :=
  Integrable.of_mem_Icc 0 1 measurable_tailIndicator.aemeasurable
    (Eventually.of_forall tailIndicator_mem_Icc)

/-- `tailIndicator` is invariant under single-coordinate modifications. -/
theorem tailIndicator_eq_of_forall_ne_eq {s : ℕ} {x y : ℕ → Set.Icc (0 : ℝ) 1}
    (hxy : ∀ t ≠ s, x t = y t) : tailIndicator x = tailIndicator y := by
  by_cases hx : x ∈ tailEvent
  · rw [tailIndicator_eq_one hx,
      tailIndicator_eq_one ((mem_tailEvent_iff_of_forall_ne_eq hxy).mp hx)]
  · rw [tailIndicator_eq_zero hx,
      tailIndicator_eq_zero (hx ∘ (mem_tailEvent_iff_of_forall_ne_eq hxy).mpr)]

/-- Every single-site partial Lipschitz constant of `tailIndicator` vanishes. -/
@[simp] theorem partialLipschitz_tailIndicator (s : ℕ) : partialLipschitz s tailIndicator = 0 :=
  nonpos_iff_eq_zero.mp <| partialLipschitz_le_iff.mpr fun x y _ hts ↦ by
    rw [tailIndicator_eq_of_forall_ne_eq hts, sub_self, zero_div, ENNReal.ofReal_zero]

/-- The Dobrushin semi-norm of `tailIndicator` is `0`. -/
@[simp] theorem dobrushinSeminorm_tailIndicator : dobrushinSeminorm tailIndicator = 0 := by
  rw [dobrushinSeminorm_def]; simp

/-- `tailIndicator` is not a constant function on `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem tailIndicator_notMem_constFunctions :
    tailIndicator ∉ constFunctions (ℕ → Set.Icc (0 : ℝ) 1) := by
  intro hc
  have h := mem_constFunctions_iff_forall_eq.mp hc allZeroIcc allOneIcc
  rw [tailIndicator_allZeroIcc, tailIndicator_allOneIcc] at h; norm_num at h

/-- `tailIndicator` is not continuous in the product topology on `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem not_continuous_tailIndicator : ¬ Continuous tailIndicator := by
  intro hcont
  let xSeq : ℕ → ℕ → Set.Icc (0 : ℝ) 1 :=
    fun M n ↦ if n < M then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
  have hx_mem : ∀ M : ℕ, xSeq M ∈ tailEvent := fun M ↦ mem_tailEvent_iff.mpr fun N ↦
    ⟨max N M, le_max_left N M, by simp [xSeq, not_lt.mpr (le_max_right N M)]⟩
  have hx_val : (fun M : ℕ ↦ tailIndicator (xSeq M)) = fun _ ↦ (1 : ℝ) :=
    funext fun M ↦ tailIndicator_eq_one (hx_mem M)
  have htend : Tendsto xSeq atTop (𝓝 allZeroIcc) := tendsto_pi_nhds.mpr fun n ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop n] with M hM; simp [xSeq, hM, allZeroIcc_def]
  have hlim := (hcont.tendsto allZeroIcc).comp htend
  change Tendsto (fun M : ℕ ↦ tailIndicator (xSeq M)) atTop (𝓝 (tailIndicator allZeroIcc)) at hlim
  rw [hx_val, tailIndicator_allZeroIcc, tendsto_const_nhds_iff] at hlim; norm_num at hlim

/-- Counterexample to the unguarded unit-ball decomposition: `tailIndicator` is Borel measurable and
satisfies `dobrushinSeminorm tailIndicator ≤ 1`, yet does not belong to
`⋃ e ∈ dobrushinSimplex ℕ, weightedLipschitzSet e`. -/
theorem tailIndicator_notMem_biUnion_weightedLipschitzSet :
    tailIndicator ∉
      ⋃ e ∈ dobrushinSimplex ℕ, weightedLipschitzSet (X := fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) e := by
  intro hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨e, he, hf⟩
  exact not_continuous_tailIndicator
    (continuous_of_mem_weightedLipschitzSet iSup_ediam_univ_unitIcc_lt_top he hf)

/-- The set of Borel-measurable functions on `ℕ → Set.Icc (0 : ℝ) 1` with Dobrushin semi-norm at
most `1` is not contained in `⋃ e ∈ dobrushinSimplex ℕ, weightedLipschitzSet e`. -/
theorem not_measurable_unitBall_subset_biUnion_weightedLipschitzSet :
    ¬ ({f : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ | Measurable f ∧ dobrushinSeminorm f ≤ 1} ⊆
        ⋃ e ∈ dobrushinSimplex ℕ, weightedLipschitzSet (X := fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) e) :=
  fun hsub ↦ tailIndicator_notMem_biUnion_weightedLipschitzSet
    (hsub ⟨measurable_tailIndicator, by simp⟩)

/-- Perturbed tail function `(1 - x_0) + M (1 - 1_{tailEvent}(x))` on `ℕ → Set.Icc (0 : ℝ) 1`,
combining a `1`-Lipschitz coordinate term with an amplitude-`M` tail shift. -/
noncomputable def tailPerturbed (M : ℝ) (x : ℕ → Set.Icc (0 : ℝ) 1) : ℝ :=
  (1 - (x 0 : ℝ)) + M * (1 - tailIndicator x)

lemma tailPerturbed_def (M : ℝ) (x : ℕ → Set.Icc (0 : ℝ) 1) :
    tailPerturbed M x = (1 - (x 0 : ℝ)) + M * (1 - tailIndicator x) := by rfl

@[simp, grind =] theorem tailPerturbed_apply (M : ℝ) (x : ℕ → Set.Icc (0 : ℝ) 1) :
    tailPerturbed M x = (1 - (x 0 : ℝ)) + M * (1 - tailIndicator x) := by rfl

/-- `tailPerturbed M` evaluates to `1 + M` at `allZeroIcc`. -/
theorem tailPerturbed_allZeroIcc (M : ℝ) : tailPerturbed M allZeroIcc = 1 + M := by
  rw [tailPerturbed_apply, coe_allZeroIcc_apply, tailIndicator_allZeroIcc]; ring

/-- `tailPerturbed M` evaluates to `0` at `allOneIcc`. -/
theorem tailPerturbed_allOneIcc (M : ℝ) : tailPerturbed M allOneIcc = 0 := by
  rw [tailPerturbed_apply, coe_allOneIcc_apply, tailIndicator_allOneIcc]; ring

/-- `tailPerturbed M` is Borel measurable on `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem measurable_tailPerturbed (M : ℝ) : Measurable (tailPerturbed M) := by
  rw [show tailPerturbed M = fun x ↦ (1 - (x 0 : ℝ)) + M * (1 - tailIndicator x) from
    funext (tailPerturbed_apply M)]
  exact (measurable_const.sub (measurable_subtype_coe.comp (measurable_pi_apply 0))).add
    (measurable_const.mul (measurable_const.sub measurable_tailIndicator))

/-- `tailPerturbed M` is Bochner integrable against every finite Borel measure on
`ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem integrable_tailPerturbed (M : ℝ) (μ : Measure (ℕ → Set.Icc (0 : ℝ) 1))
    [IsFiniteMeasure μ] : Integrable (tailPerturbed M) μ := by
  refine Integrable.of_bound (measurable_tailPerturbed M).aestronglyMeasurable (1 + |M|)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, tailPerturbed_apply]
  have hx0 : |1 - (x 0 : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [(x 0).2.2], by linarith [(x 0).2.1]⟩
  obtain ⟨h0, h1⟩ := tailIndicator_mem_Icc x
  have hti : |1 - tailIndicator x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    |(1 - (x 0 : ℝ)) + M * (1 - tailIndicator x)| ≤
        |1 - (x 0 : ℝ)| + |M| * |1 - tailIndicator x| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 + |M| * 1 := add_le_add hx0 (mul_le_mul_of_nonneg_left hti (abs_nonneg M))
    _ = 1 + |M| := by ring

private def coordZeroOneIcc : ℕ → Set.Icc (0 : ℝ) 1 :=
  fun n ↦ if n = 0 then ⟨1, by norm_num⟩ else ⟨0, by norm_num⟩

private lemma allZeroIcc_eq_coordZeroOneIcc_of_ne {t : ℕ} (ht : t ≠ 0) :
    allZeroIcc t = coordZeroOneIcc t := by simp [coordZeroOneIcc, ht, allZeroIcc_def]

private lemma tailPerturbed_coordZeroOneIcc (M : ℝ) : tailPerturbed M coordZeroOneIcc = M := by
  have hy₀_ti : tailIndicator coordZeroOneIcc = 0 := by
    rw [← tailIndicator_eq_of_forall_ne_eq fun _ ht ↦ allZeroIcc_eq_coordZeroOneIcc_of_ne ht,
      tailIndicator_allZeroIcc]
  rw [tailPerturbed_apply, hy₀_ti]; simp [coordZeroOneIcc]

/-- At coordinate `0`, the partial Lipschitz constant of `tailPerturbed M` equals `1`. -/
@[simp] theorem partialLipschitz_zero_tailPerturbed (M : ℝ) :
    partialLipschitz 0 (tailPerturbed M) = 1 := by
  have hle : partialLipschitz 0 (tailPerturbed M) ≤ 1 := by
    rw [← ENNReal.ofReal_one, partialLipschitz_le_ofReal_iff zero_le_one]
    intro x y hts
    rw [tailPerturbed_apply, tailPerturbed_apply, tailIndicator_eq_of_forall_ne_eq hts]
    have hsub :
        (1 - (x 0 : ℝ) + M * (1 - tailIndicator y)) -
          (1 - (y 0 : ℝ) + M * (1 - tailIndicator y)) = (y 0 : ℝ) - (x 0 : ℝ) := by ring
    rw [hsub, one_mul, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
    exact le_abs_self ((y 0 : ℝ) - (x 0 : ℝ))
  refine le_antisymm hle ?_
  have hfin : partialLipschitz 0 (tailPerturbed M) ≠ ⊤ := (hle.trans_lt ENNReal.one_lt_top).ne
  have hstep := sub_le_toReal_partialLipschitz_mul_dist hfin
    fun _ ht ↦ allZeroIcc_eq_coordZeroOneIcc_of_ne ht
  have hd : dist (allZeroIcc 0) (coordZeroOneIcc 0) = 1 := by
    simp [coordZeroOneIcc, Subtype.dist_eq, allZeroIcc_def]
  rw [tailPerturbed_allZeroIcc, tailPerturbed_coordZeroOneIcc, hd, mul_one] at hstep
  calc
    (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
    _ ≤ ENNReal.ofReal (partialLipschitz 0 (tailPerturbed M)).toReal :=
      ENNReal.ofReal_le_ofReal (by linarith)
    _ = partialLipschitz 0 (tailPerturbed M) := ENNReal.ofReal_toReal hfin

/-- At every nonzero coordinate `s ≠ 0`, `partialLipschitz s (tailPerturbed M)` vanishes. -/
theorem partialLipschitz_tailPerturbed_of_ne_zero (M : ℝ) {s : ℕ} (hs : s ≠ 0) :
    partialLipschitz s (tailPerturbed M) = 0 :=
  nonpos_iff_eq_zero.mp <| partialLipschitz_le_iff.mpr fun x y _ hts ↦ by
    rw [tailPerturbed_apply, tailPerturbed_apply, hts 0 hs.symm,
      tailIndicator_eq_of_forall_ne_eq hts, sub_self, zero_div, ENNReal.ofReal_zero]

/-- For every `M : ℝ`, `dobrushinSeminorm (tailPerturbed M) = 1`. -/
@[simp] theorem dobrushinSeminorm_tailPerturbed (M : ℝ) :
    dobrushinSeminorm (tailPerturbed M) = 1 := by
  rw [dobrushinSeminorm_def, tsum_eq_single 0]
  · exact partialLipschitz_zero_tailPerturbed M
  · exact fun _ hs ↦ partialLipschitz_tailPerturbed_of_ne_zero M hs

/-- `tailPerturbed M` has finite Dobrushin semi-norm (`< ⊤`). -/
theorem dobrushinSeminorm_tailPerturbed_lt_top (M : ℝ) :
    dobrushinSeminorm (tailPerturbed M) < ⊤ := by
  rw [dobrushinSeminorm_tailPerturbed]; exact ENNReal.one_lt_top

/-- `tailPerturbed M` is never a constant function on `ℕ → Set.Icc (0 : ℝ) 1`. -/
theorem tailPerturbed_notMem_constFunctions (M : ℝ) :
    tailPerturbed M ∉ constFunctions (ℕ → Set.Icc (0 : ℝ) 1) := by
  intro hc
  have h := mem_constFunctions_iff_forall_eq.mp hc allZeroIcc coordZeroOneIcc
  rw [tailPerturbed_allZeroIcc, tailPerturbed_coordZeroOneIcc] at h; linarith

/-- Dirac probability measure concentrated at `allZeroIcc` on `ℕ → Set.Icc (0 : ℝ) 1`. -/
noncomputable def diracAllZeroIcc : ProbabilityMeasure (ℕ → Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac allZeroIcc, inferInstance⟩
lemma diracAllZeroIcc_def : diracAllZeroIcc = ⟨Measure.dirac allZeroIcc, inferInstance⟩ := by rfl
@[simp, grind =] theorem toMeasure_diracAllZeroIcc :
    diracAllZeroIcc.toMeasure = Measure.dirac allZeroIcc := by rfl

/-- Dirac probability measure concentrated at `allOneIcc` on `ℕ → Set.Icc (0 : ℝ) 1`. -/
noncomputable def diracAllOneIcc : ProbabilityMeasure (ℕ → Set.Icc (0 : ℝ) 1) :=
  ⟨Measure.dirac allOneIcc, inferInstance⟩
lemma diracAllOneIcc_def : diracAllOneIcc = ⟨Measure.dirac allOneIcc, inferInstance⟩ := by rfl
@[simp, grind =] theorem toMeasure_diracAllOneIcc :
    diracAllOneIcc.toMeasure = Measure.dirac allOneIcc := by rfl

/-- Dobrushin difference quotient of `tailPerturbed M` equals `1 + M`. -/
theorem integral_sub_div_dobrushinSeminorm_tailPerturbed (M : ℝ) :
    (∫ x, tailPerturbed M x ∂diracAllZeroIcc.toMeasure -
        ∫ x, tailPerturbed M x ∂diracAllOneIcc.toMeasure) /
      (dobrushinSeminorm (tailPerturbed M)).toReal = 1 + M := by
  rw [toMeasure_diracAllZeroIcc, toMeasure_diracAllOneIcc,
    integral_dirac' (tailPerturbed M) allZeroIcc (measurable_tailPerturbed M).stronglyMeasurable,
    integral_dirac' (tailPerturbed M) allOneIcc (measurable_tailPerturbed M).stronglyMeasurable,
    tailPerturbed_allZeroIcc, tailPerturbed_allOneIcc, dobrushinSeminorm_tailPerturbed,
    ENNReal.toReal_one, sub_zero, div_one]

/-- The Steif distance between `diracAllZeroIcc` and `diracAllOneIcc` equals `1`. -/
theorem steifDist_diracAllZeroIcc_diracAllOneIcc :
    steifDist diracAllZeroIcc diracAllOneIcc = 1 := by
  have hle : steifDist diracAllZeroIcc diracAllOneIcc ≤ 1 :=
    (steifDist_le_toReal_iSup_ediam iSup_ediam_univ_unitIcc_lt_top _ _).trans
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top iSup_ediam_univ_unitIcc_le_one)
  refine le_antisymm hle ((isGLB_steifDist diracAllZeroIcc diracAllOneIcc).2 ?_)
  rintro _ ⟨m, hm, rfl⟩
  have : IsProbabilityMeasure m := hm.isProbabilityMeasure
  let π₀ : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ := fun x ↦ (x 0 : ℝ)
  have hπ₀_meas : Measurable π₀ := measurable_subtype_coe.comp (measurable_pi_apply 0)
  have hπ₀_bdd : ∀ (μ : Measure (ℕ → Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ], Integrable π₀ μ :=
    fun μ _ ↦ Integrable.of_mem_Icc 0 1 hπ₀_meas.aemeasurable
      (Eventually.of_forall fun x ↦ (x 0).2)
  have hμ₀ := hπ₀_bdd diracAllZeroIcc.toMeasure
  have hμ₁ := hπ₀_bdd diracAllOneIcc.toMeasure
  have hint_sub : 1 ≤ ∫ z, coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) 0 z ∂m := by
    calc
      (1 : ℝ) = ∫ x, π₀ x ∂diracAllOneIcc.toMeasure - ∫ x, π₀ x ∂diracAllZeroIcc.toMeasure := by
        rw [toMeasure_diracAllOneIcc, toMeasure_diracAllZeroIcc,
          integral_dirac' π₀ allOneIcc hπ₀_meas.stronglyMeasurable,
          integral_dirac' π₀ allZeroIcc hπ₀_meas.stronglyMeasurable]; simp [π₀]
      _ = ∫ z, (π₀ z.2 - π₀ z.1) ∂m := by
        rw [← hm.integral_comp_snd hμ₁.aestronglyMeasurable,
          ← hm.integral_comp_fst hμ₀.aestronglyMeasurable,
          ← integral_sub (hm.integrable_comp_snd hμ₁) (hm.integrable_comp_fst hμ₀)]
      _ ≤ ∫ z, coordDist (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1) 0 z ∂m := by
        refine integral_mono ((hm.integrable_comp_snd hμ₁).sub (hm.integrable_comp_fst hμ₀))
          (integrable_coordDist iSup_ediam_univ_unitIcc_lt_top 0 m) fun z ↦ ?_
        rw [coordDist_apply, Subtype.dist_eq, Real.dist_eq, abs_sub_comm]
        exact le_abs_self ((z.2 0 : ℝ) - (z.1 0 : ℝ))
  exact hint_sub.trans (le_csSup
    (bddAbove_range_integral_coordDist iSup_ediam_univ_unitIcc_lt_top m) ⟨0, rfl⟩)

/-- For every `M > 0`, the Dobrushin quotient of `tailPerturbed M` strictly exceeds
`steifDist diracAllZeroIcc diracAllOneIcc`. -/
theorem steifDist_lt_tailPerturbed_quotient {M : ℝ} (hM : 0 < M) :
    steifDist diracAllZeroIcc diracAllOneIcc <
      (∫ x, tailPerturbed M x ∂diracAllZeroIcc.toMeasure -
          ∫ x, tailPerturbed M x ∂diracAllOneIcc.toMeasure) /
        (dobrushinSeminorm (tailPerturbed M)).toReal := by
  rw [steifDist_diracAllZeroIcc_diracAllOneIcc, integral_sub_div_dobrushinSeminorm_tailPerturbed]
  linarith

/-- Set of Dobrushin difference quotients between `diracAllZeroIcc` and `diracAllOneIcc` over all
non-constant Borel-measurable integrable functions of finite Dobrushin semi-norm (omitting the
product-topology continuity requirement in `dobrushinSmooth`). -/
noncomputable def unguardedDobrushinQuotients : Set ℝ :=
  (fun f : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ ↦
      (∫ x, f x ∂diracAllZeroIcc.toMeasure - ∫ x, f x ∂diracAllOneIcc.toMeasure) /
        (dobrushinSeminorm f).toReal) ''
    ({f | Measurable f ∧ Integrable f diracAllZeroIcc.toMeasure ∧
        Integrable f diracAllOneIcc.toMeasure ∧ dobrushinSeminorm f < ⊤} \
      constFunctions (ℕ → Set.Icc (0 : ℝ) 1))

lemma unguardedDobrushinQuotients_def :
    unguardedDobrushinQuotients =
      (fun f : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ ↦
          (∫ x, f x ∂diracAllZeroIcc.toMeasure - ∫ x, f x ∂diracAllOneIcc.toMeasure) /
            (dobrushinSeminorm f).toReal) ''
        ({f | Measurable f ∧ Integrable f diracAllZeroIcc.toMeasure ∧
            Integrable f diracAllOneIcc.toMeasure ∧ dobrushinSeminorm f < ⊤} \
          constFunctions (ℕ → Set.Icc (0 : ℝ) 1)) := by rfl

@[simp, grind =] theorem mem_unguardedDobrushinQuotients_iff {r : ℝ} :
    r ∈ unguardedDobrushinQuotients ↔
      ∃ f : (ℕ → Set.Icc (0 : ℝ) 1) → ℝ,
        ((Measurable f ∧ Integrable f diracAllZeroIcc.toMeasure ∧
            Integrable f diracAllOneIcc.toMeasure ∧ dobrushinSeminorm f < ⊤) ∧
          f ∉ constFunctions (ℕ → Set.Icc (0 : ℝ) 1)) ∧
        (∫ x, f x ∂diracAllZeroIcc.toMeasure - ∫ x, f x ∂diracAllOneIcc.toMeasure) /
          (dobrushinSeminorm f).toReal = r := by
  rw [unguardedDobrushinQuotients_def]; rfl

/-- For every `M : ℝ`, `1 + M` belongs to `unguardedDobrushinQuotients`. -/
theorem one_add_mem_unguardedDobrushinQuotients (M : ℝ) :
    1 + M ∈ unguardedDobrushinQuotients :=
  mem_unguardedDobrushinQuotients_iff.mpr ⟨tailPerturbed M,
    ⟨⟨measurable_tailPerturbed M, integrable_tailPerturbed M _, integrable_tailPerturbed M _,
        dobrushinSeminorm_tailPerturbed_lt_top M⟩, tailPerturbed_notMem_constFunctions M⟩,
    integral_sub_div_dobrushinSeminorm_tailPerturbed M⟩

/-- `unguardedDobrushinQuotients` is not bounded above in `ℝ`. -/
theorem not_bddAbove_unguardedDobrushinQuotients : ¬ BddAbove unguardedDobrushinQuotients := by
  rintro ⟨B, hB⟩; linarith [hB (one_add_mem_unguardedDobrushinQuotients B)]

/-- In `ℝ`, `sSup unguardedDobrushinQuotients ≠ steifDist diracAllZeroIcc diracAllOneIcc`. -/
theorem sSup_unguardedDobrushinQuotients_ne_steifDist :
    sSup unguardedDobrushinQuotients ≠ steifDist diracAllZeroIcc diracAllOneIcc := by
  rw [Real.sSup_of_not_bddAbove not_bddAbove_unguardedDobrushinQuotients,
    steifDist_diracAllZeroIcc_diracAllOneIcc]
  exact zero_ne_one

/-- In `EReal`, the supremum of `unguardedDobrushinQuotients` equals `⊤`. -/
theorem iSup_ereal_unguardedDobrushinQuotients_eq_top :
    (⨆ r ∈ unguardedDobrushinQuotients, (r : EReal)) = ⊤ :=
  iSup_ereal_eq_top_of_forall_exists_ge fun M ↦
    ⟨1 + M, one_add_mem_unguardedDobrushinQuotients M, by linarith⟩

/-- In `EReal`, the supremum of `unguardedDobrushinQuotients` differs from `steifDist` (`⊤ ≠ 1`). -/
theorem iSup_ereal_unguardedDobrushinQuotients_ne_steifDist :
    (⨆ r ∈ unguardedDobrushinQuotients, (r : EReal)) ≠
      (steifDist diracAllZeroIcc diracAllOneIcc : EReal) := by
  rw [iSup_ereal_unguardedDobrushinQuotients_eq_top]; exact (EReal.coe_ne_top _).symm

/-- Packaged Polish-space counterexample showing that omitting product-topology continuity from
$\mathcal{F}$ breaks boundedness above of Dobrushin quotients and equality with `steifDist`. -/
theorem exists_counterexample_unguarded_dobrushinDist_eq_steifDist :
    ∃ (S : Type) (_ : Countable S) (X : S → Type) (_ : ∀ s, MetricSpace (X s))
      (_ : ∀ s, CompactSpace (X s)) (_ : ∀ s, PolishSpace (X s))
      (_ : ∀ s, MeasurableSpace (X s)) (_ : ∀ s, BorelSpace (X s)),
      (⨆ s : S, Metric.ediam (Set.univ : Set (X s))) < ⊤ ∧
      ∃ μ ν : ProbabilityMeasure (∀ s, X s),
        let Q : Set ℝ :=
          (fun f : (∀ s, X s) → ℝ ↦
              (∫ x, f x ∂μ.toMeasure - ∫ x, f x ∂ν.toMeasure) / (dobrushinSeminorm f).toReal) ''
            ({f | Measurable f ∧ Integrable f μ.toMeasure ∧ Integrable f ν.toMeasure ∧
                dobrushinSeminorm f < ⊤} \ constFunctions (∀ s, X s))
        ¬ BddAbove Q ∧ sSup Q ≠ steifDist μ ν ∧
          (⨆ r ∈ Q, (r : EReal)) ≠ (steifDist μ ν : EReal) := by
  refine ⟨ℕ, inferInstance, fun _ ↦ Set.Icc (0 : ℝ) 1, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    iSup_ediam_univ_unitIcc_lt_top, diracAllZeroIcc, diracAllOneIcc, ?_⟩
  rw [← unguardedDobrushinQuotients_def]
  exact ⟨not_bddAbove_unguardedDobrushinQuotients, sSup_unguardedDobrushinQuotients_ne_steifDist,
    iSup_ereal_unguardedDobrushinQuotients_ne_steifDist⟩

end TailCounterexamples

/-! ### Erratum 2(a): Unbounded continuous semi-metric on Polish space $\mathbb{N}$ -/

section HeavyTailCounterexample

/-- Continuous unbounded directed semi-metric $c(x, y) = y - x$ on discrete Polish `ℕ`. -/
def natShiftCost (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) - (p.1 : ℝ)

lemma natShiftCost_def (p : ℕ × ℕ) : natShiftCost p = (p.2 : ℝ) - (p.1 : ℝ) := by rfl

@[simp, grind =] theorem natShiftCost_apply (p : ℕ × ℕ) :
    natShiftCost p = (p.2 : ℝ) - (p.1 : ℝ) := by rfl

/-- `natShiftCost` satisfies the directed semi-metric axioms (`IsSemiMetricCost`). -/
theorem isSemiMetricCost_natShiftCost : IsSemiMetricCost natShiftCost :=
  isSemiMetricCost_sub fun n : ℕ ↦ (n : ℝ)

/-- `natShiftCost` is continuous on `ℕ × ℕ`. -/
theorem continuous_natShiftCost : Continuous natShiftCost := continuous_of_discreteTopology

/-- The range of `natShiftCost` is not bounded above. -/
theorem not_bddAbove_range_natShiftCost : ¬ BddAbove (Set.range natShiftCost) := by
  rintro ⟨B, hB⟩
  have hle : natShiftCost (0, ⌈max 0 B⌉₊ + 1) ≤ B := hB ⟨(0, ⌈max 0 B⌉₊ + 1), rfl⟩
  rw [natShiftCost_apply, Nat.cast_zero, sub_zero] at hle
  have h1 : B ≤ (⌈max 0 B⌉₊ : ℝ) := (le_max_right 0 B).trans (Nat.le_ceil _)
  push_cast at hle; linarith

private noncomputable def heavyTailWeight (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))

private lemma heavyTailWeight_nonneg (n : ℕ) : 0 ≤ heavyTailWeight n := by
  dsimp only [heavyTailWeight]; positivity

private lemma heavyTailWeight_eq_sub (n : ℕ) :
    heavyTailWeight n = 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
  dsimp only [heavyTailWeight]
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 2) ≠ 0 := by positivity
  field_simp; ring

private lemma hasSum_heavyTailWeight : HasSum heavyTailWeight 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg heavyTailWeight_nonneg]
  have hsum : ∀ N : ℕ, (∑ n ∈ Finset.range N, heavyTailWeight n) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, heavyTailWeight_eq_sub]; push_cast; ring
  simp_rw [hsum]
  have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub hinv

/-- The sum $\sum_{n \in \mathbb{N}} \frac{1}{(n+1)(n+2)} \delta_n$ is a probability measure. -/
theorem isProbabilityMeasure_heavyTailSum :
    IsProbabilityMeasure (Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • Measure.dirac n) := by
  refine ⟨?_⟩; rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  change (∑' n : ℕ, ENNReal.ofReal (heavyTailWeight n)) = 1
  rw [← ENNReal.ofReal_tsum_of_nonneg heavyTailWeight_nonneg hasSum_heavyTailWeight.summable,
    hasSum_heavyTailWeight.tsum_eq, ENNReal.ofReal_one]

/-- Heavy-tailed probability measure on `ℕ` assigning mass `1 / ((n + 1) * (n + 2))` to `n`. -/
noncomputable def heavyTailNat : ProbabilityMeasure ℕ :=
  ⟨Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • Measure.dirac n,
    isProbabilityMeasure_heavyTailSum⟩
lemma heavyTailNat_def :
    heavyTailNat = ⟨Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • Measure.dirac n,
      isProbabilityMeasure_heavyTailSum⟩ := by rfl
@[simp, grind =] theorem toMeasure_heavyTailNat :
    heavyTailNat.toMeasure = Measure.sum fun n : ℕ ↦
      ENNReal.ofReal (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) • Measure.dirac n := by rfl

/-- Dirac probability measure concentrated at `0` on `ℕ`. -/
noncomputable def diracZeroNat : ProbabilityMeasure ℕ := ⟨Measure.dirac 0, inferInstance⟩

lemma diracZeroNat_def : diracZeroNat = ⟨Measure.dirac 0, inferInstance⟩ := by rfl

@[simp, grind =] theorem toMeasure_diracZeroNat : diracZeroNat.toMeasure = Measure.dirac 0 := by rfl

private lemma one_div_le_six_mul_heavyTailWeight_succ (k : ℕ) :
    1 / ((k : ℝ) + 1) ≤ 6 * (heavyTailWeight (k + 1) * ((k + 1 : ℕ) : ℝ)) := by
  dsimp only [heavyTailWeight]; push_cast
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hden : (0 : ℝ) < ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2) := by positivity
  rw [div_le_iff₀ hk1]
  have hrew :
      6 * (1 / (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2)) * ((k : ℝ) + 1)) * ((k : ℝ) + 1) =
        (6 * ((k : ℝ) + 1) ^ 2) / (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1 + 2)) := by ring
  rw [hrew, one_le_div hden]; nlinarith

/-- `n ↦ (n : ℝ)` has infinite expectation under `heavyTailNat` and is not Bochner integrable. -/
theorem not_integrable_natCast_heavyTailNat :
    ¬ Integrable (fun n : ℕ ↦ (n : ℝ)) heavyTailNat.toMeasure := by
  rw [toMeasure_heavyTailNat]
  change ¬ Integrable (fun n : ℕ ↦ (n : ℝ))
    (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (heavyTailWeight n) • Measure.dirac n)
  rw [integrable_sum_dirac_iff (x := fun n ↦ n) (fun _ ↦ ENNReal.ofReal_ne_top)]; intro hsum
  have h6 : Summable fun k : ℕ ↦ 6 * (heavyTailWeight (k + 1) * ((k + 1 : ℕ) : ℝ)) :=
    (((_root_.summable_nat_add_iff 1).mpr hsum).mul_left 6).congr fun k ↦ by
      rw [ENNReal.toReal_ofReal (heavyTailWeight_nonneg (k + 1)),
        Real.norm_of_nonneg (Nat.cast_nonneg (k + 1))]
  have hharm_succ : Summable fun k : ℕ ↦ 1 / ((k : ℝ) + 1) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) one_div_le_six_mul_heavyTailWeight_succ h6
  exact Real.not_summable_one_div_natCast <|
    (_root_.summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hharm_succ)

/-- No single potential is `natShiftCost`-feasible and integrable under `heavyTailNat`. -/
theorem dualSingleValues_natShiftCost_eq_empty :
    dualSingleValues natShiftCost diracZeroNat heavyTailNat = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro r hr
  rcases mem_dualSingleValues_iff.mp hr with ⟨f, -, hfν, hfc, -⟩
  have hfeq : (fun n : ℕ ↦ f 0 - f n) = fun n : ℕ ↦ (n : ℝ) := funext fun n ↦ by
    have h1 : f 0 - f n ≤ (n : ℝ) - 0 := by simpa [natShiftCost_apply] using hfc 0 n
    have h2 : f n - f 0 ≤ 0 - (n : ℝ) := by simpa [natShiftCost_apply] using hfc n 0
    linarith
  exact not_integrable_natCast_heavyTailNat (hfeq ▸ (integrable_const (f 0)).sub hfν)

/-- `dualMeasurableSingleValues natShiftCost diracZeroNat heavyTailNat` is empty. -/
theorem dualMeasurableSingleValues_natShiftCost_eq_empty :
    dualMeasurableSingleValues natShiftCost diracZeroNat heavyTailNat = ∅ :=
  Set.eq_empty_of_subset (dualMeasurableSingleValues_subset_dualSingleValues _ _ _)
    dualSingleValues_natShiftCost_eq_empty

/-- `dualMeasurablePairValues natShiftCost` contains arbitrarily large real numbers. -/
theorem exists_mem_dualMeasurablePairValues_natShiftCost_ge (M : ℝ) :
    ∃ r ∈ dualMeasurablePairValues natShiftCost diracZeroNat heavyTailNat, M ≤ r := by
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop (6 * M)).exists
  let f : ℕ → ℝ := fun x ↦ -(x : ℝ)
  let g : ℕ → ℝ := fun y ↦ min (y : ℝ) (N : ℝ)
  have hf_μ : Integrable f diracZeroNat.toMeasure := by
    rw [toMeasure_diracZeroNat]; exact integrable_dirac (by simp [f])
  have hg_ν : Integrable g heavyTailNat.toMeasure :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (N : ℝ)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (le_min (Nat.cast_nonneg y) (Nat.cast_nonneg N))]
        exact min_le_right (y : ℝ) (N : ℝ))
  have hfg : ∀ x y : ℕ, f x + g y ≤ natShiftCost (x, y) := fun x y ↦ by
    simp only [f, g, natShiftCost_apply]; linarith [min_le_left (y : ℝ) (N : ℝ)]
  refine ⟨∫ x, f x ∂diracZeroNat.toMeasure + ∫ y, g y ∂heavyTailNat.toMeasure,
    mem_dualMeasurablePairValues_iff.mpr
      ⟨f, g, Measurable.of_discrete, Measurable.of_discrete, hf_μ, hg_ν, hfg, rfl⟩, ?_⟩
  have hint_f : ∫ x, f x ∂diracZeroNat.toMeasure = 0 := by
    rw [toMeasure_diracZeroNat, integral_dirac]; simp [f]
  have hg_ν' : Integrable g
      (Measure.sum fun n : ℕ ↦ ENNReal.ofReal (heavyTailWeight n) • Measure.dirac n) := by
    simpa [toMeasure_heavyTailNat, heavyTailWeight] using hg_ν
  have hsum_g : Summable fun y : ℕ ↦ heavyTailWeight y * g y :=
    hg_ν'.summable_of_dirac.congr fun y ↦ by
      rw [ENNReal.toReal_ofReal (heavyTailWeight_nonneg y),
        Real.norm_of_nonneg (le_min (Nat.cast_nonneg y) (Nat.cast_nonneg N))]
  have hint_g : ∫ y, g y ∂heavyTailNat.toMeasure = ∑' y : ℕ, heavyTailWeight y * g y := by
    rw [toMeasure_heavyTailNat]
    change ∫ y, g y ∂Measure.sum (fun n : ℕ ↦
      ENNReal.ofReal (heavyTailWeight n) • Measure.dirac n) = _
    rw [integral_sum_dirac (x := fun n ↦ n) (fun _ ↦ ENNReal.ofReal_ne_top)]
    exact tsum_congr fun y ↦ by rw [smul_eq_mul, ENNReal.toReal_ofReal (heavyTailWeight_nonneg y)]
  rw [hint_f, zero_add, hint_g]
  have hle_tsum := hsum_g.sum_le_tsum (Finset.range (N + 1)) fun y _ ↦
    mul_nonneg (heavyTailWeight_nonneg y) (le_min (Nat.cast_nonneg y) (Nat.cast_nonneg N))
  have hrange_eq : (∑ y ∈ Finset.range (N + 1), heavyTailWeight y * g y) =
      ∑ k ∈ Finset.range N, heavyTailWeight (k + 1) * ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ', show g 0 = 0 by simp [g], mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    rw [show g (k + 1) = ((k + 1 : ℕ) : ℝ) from min_eq_left hkN]
  have hhar_le : (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) ≤
      6 * ∑ k ∈ Finset.range N, heavyTailWeight (k + 1) * ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ one_div_le_six_mul_heavyTailWeight_succ k
  linarith

/-- Extended-real supremum of `dualMeasurablePairValues natShiftCost` equals `⊤`. -/
theorem iSup_ereal_dualMeasurablePairValues_natShiftCost_eq_top :
    (⨆ r ∈ dualMeasurablePairValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) = ⊤ :=
  iSup_ereal_eq_top_of_forall_exists_ge exists_mem_dualMeasurablePairValues_natShiftCost_ge

/-- Extended-real supremum of `dualPairValues natShiftCost` equals `⊤`. -/
theorem iSup_ereal_dualPairValues_natShiftCost_eq_top :
    (⨆ r ∈ dualPairValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) = ⊤ :=
  eq_top_iff.mpr <| iSup_ereal_dualMeasurablePairValues_natShiftCost_eq_top ▸
    iSup_le fun r ↦ iSup_le fun hr ↦ le_iSup₂_of_le r
      (dualMeasurablePairValues_subset_dualPairValues natShiftCost diracZeroNat heavyTailNat hr)
      le_rfl

/-- Without `BddAbove (Set.range c)`, extended-real two-potential and single-potential Kantorovich
suprema disagree (`⊤ ≠ ⊥`) even for a continuous semi-metric on Polish `ℕ`. -/
theorem iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues :
    (⨆ r ∈ dualPairValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) ≠
      (⨆ r ∈ dualSingleValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) := by
  rw [iSup_ereal_dualPairValues_natShiftCost_eq_top, dualSingleValues_natShiftCost_eq_empty]; simp

/-- Measurable-potential variant of `iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues`. -/
theorem iSup_ereal_dualMeasurablePairValues_natShiftCost_ne_dualMeasurableSingleValues :
    (⨆ r ∈ dualMeasurablePairValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) ≠
      (⨆ r ∈ dualMeasurableSingleValues natShiftCost diracZeroNat heavyTailNat, (r : EReal)) := by
  rw [iSup_ereal_dualMeasurablePairValues_natShiftCost_eq_top,
    dualMeasurableSingleValues_natShiftCost_eq_empty]; simp

/-- Packaged Polish-space counterexample showing necessity of `BddAbove (Set.range c)`. -/
theorem exists_counterexample_dualReduction_without_bddAbove :
    ∃ (X : Type) (_ : MetricSpace X) (_ : PolishSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (c : X × X → ℝ) (μ ν : ProbabilityMeasure X),
      IsSemiMetricCost c ∧ Continuous c ∧
        (⨆ r ∈ dualPairValues c μ ν, (r : EReal)) ≠
          (⨆ r ∈ dualSingleValues c μ ν, (r : EReal)) ∧
        (⨆ r ∈ dualMeasurablePairValues c μ ν, (r : EReal)) ≠
          (⨆ r ∈ dualMeasurableSingleValues c μ ν, (r : EReal)) :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, inferInstance, natShiftCost, diracZeroNat,
    heavyTailNat, isSemiMetricCost_natShiftCost, continuous_natShiftCost,
    iSup_ereal_dualPairValues_natShiftCost_ne_dualSingleValues,
    iSup_ereal_dualMeasurablePairValues_natShiftCost_ne_dualMeasurableSingleValues⟩

end HeavyTailCounterexample

/-! ### Erratum 2(b): Bounded Vitali semi-metric on compact Polish space $[-1, 1]$ -/

section VitaliCounterexample

/-- Bounded potential on `Set.Icc (-1 : ℝ) 1`: `0` at `-1`, `1` on `vitaliSetIco`, `2` elsewhere. -/
noncomputable def vitaliPotential (x : Set.Icc (-1 : ℝ) 1) : ℝ :=
  let _ := Classical.propDecidable ((x : ℝ) = -1)
  let _ := Classical.propDecidable ((x : ℝ) ∈ Descriptive.vitaliSetIco)
  if (x : ℝ) = -1 then 0 else if (x : ℝ) ∈ Descriptive.vitaliSetIco then 1 else 2

lemma vitaliPotential_def (x : Set.Icc (-1 : ℝ) 1) :
    vitaliPotential x =
      (let _ := Classical.propDecidable ((x : ℝ) = -1)
       let _ := Classical.propDecidable ((x : ℝ) ∈ Descriptive.vitaliSetIco)
       if (x : ℝ) = -1 then 0
       else if (x : ℝ) ∈ Descriptive.vitaliSetIco then 1 else 2) := by rfl

@[simp, grind =] theorem vitaliPotential_negOne : vitaliPotential ⟨-1, by norm_num⟩ = 0 := by
  classical simp [vitaliPotential_def]

/-- On `Descriptive.vitaliSetIco ⊆ [0, 1)`, `vitaliPotential` evaluates to `1`. -/
theorem vitaliPotential_eq_one_of_mem {x : Set.Icc (-1 : ℝ) 1}
    (hx : (x : ℝ) ∈ Descriptive.vitaliSetIco) : vitaliPotential x = 1 := by
  classical
  have hne : (x : ℝ) ≠ -1 := by linarith [(Descriptive.vitaliSetIco_subset_Ico hx).1]
  simp [vitaliPotential_def, hne, hx]

/-- Away from `-1`, `vitaliPotential` takes values in `[1, 2]`. -/
theorem vitaliPotential_mem_Icc_of_ne {x : Set.Icc (-1 : ℝ) 1} (hne : (x : ℝ) ≠ -1) :
    vitaliPotential x ∈ Set.Icc (1 : ℝ) 2 := by
  classical rw [vitaliPotential_def]; dsimp only
  simp only [hne, ↓reduceIte]; split_ifs <;> norm_num

/-- Every value of `vitaliPotential` lies in `[0, 2]`. -/
theorem vitaliPotential_mem_Icc (x : Set.Icc (-1 : ℝ) 1) :
    vitaliPotential x ∈ Set.Icc (0 : ℝ) 2 := by
  classical rw [vitaliPotential_def]; dsimp only; split_ifs <;> norm_num

/-- Bounded directed semi-metric `c(x, y) = vitaliPotential y - vitaliPotential x` on the compact
Polish interval `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def vitaliSemiMetric (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) : ℝ :=
  vitaliPotential p.2 - vitaliPotential p.1

lemma vitaliSemiMetric_def (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    vitaliSemiMetric p = vitaliPotential p.2 - vitaliPotential p.1 := by rfl

@[simp, grind =] theorem vitaliSemiMetric_apply (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    vitaliSemiMetric p = vitaliPotential p.2 - vitaliPotential p.1 := by rfl

/-- `vitaliSemiMetric` satisfies the directed semi-metric axioms (`IsSemiMetricCost`). -/
theorem isSemiMetricCost_vitaliSemiMetric : IsSemiMetricCost vitaliSemiMetric :=
  isSemiMetricCost_sub vitaliPotential

/-- Every value of `vitaliSemiMetric` lies in `[-2, 2]`. -/
theorem vitaliSemiMetric_mem_Icc (p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) :
    vitaliSemiMetric p ∈ Set.Icc (-2 : ℝ) 2 := by
  obtain ⟨h10, h12⟩ := vitaliPotential_mem_Icc p.1
  obtain ⟨h20, h22⟩ := vitaliPotential_mem_Icc p.2
  rw [vitaliSemiMetric_apply]; exact ⟨by linarith, by linarith⟩

/-- The range of `vitaliSemiMetric` is bounded above. -/
theorem bddAbove_range_vitaliSemiMetric : BddAbove (Set.range vitaliSemiMetric) :=
  ⟨2, by rintro _ ⟨p, rfl⟩; exact (vitaliSemiMetric_mem_Icc p).2⟩

/-- Dirac Borel probability measure concentrated at `-1` in `Set.Icc (-1 : ℝ) 1`. -/
noncomputable def diracNegOneIcc : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1) :=
  ⟨Measure.dirac ⟨-1, by norm_num⟩, inferInstance⟩

lemma diracNegOneIcc_def :
    diracNegOneIcc = ⟨Measure.dirac ⟨-1, by norm_num⟩, inferInstance⟩ := by rfl

@[simp, grind =] theorem toMeasure_diracNegOneIcc :
    diracNegOneIcc.toMeasure = Measure.dirac ⟨-1, by norm_num⟩ := by rfl

/-- Pushing forward Lebesgue measure restricted to `[0, 1]` along `Set.projIcc (-1 : ℝ) 1` yields a
Borel probability measure on `Set.Icc (-1 : ℝ) 1`. -/
theorem isProbabilityMeasure_map_projIcc_restrict :
    IsProbabilityMeasure
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (-1 : ℝ) 1 (by norm_num))) :=
  (Measure.isProbabilityMeasure_map_iff continuous_projIcc.measurable.aemeasurable).mpr
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

/-- Borel probability measure on `Set.Icc (-1 : ℝ) 1` obtained by pushing forward Lebesgue measure
restricted to `[0, 1]` along `Set.projIcc (-1 : ℝ) 1`. -/
noncomputable def uniformNonnegIcc : ProbabilityMeasure (Set.Icc (-1 : ℝ) 1) :=
  ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (-1 : ℝ) 1 (by norm_num)),
    isProbabilityMeasure_map_projIcc_restrict⟩

lemma uniformNonnegIcc_def :
    uniformNonnegIcc =
      ⟨(volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (-1 : ℝ) 1 (by norm_num)),
        isProbabilityMeasure_map_projIcc_restrict⟩ := by rfl

@[simp, grind =] theorem toMeasure_uniformNonnegIcc :
    uniformNonnegIcc.toMeasure =
      (volume.restrict (Set.Icc (0 : ℝ) 1)).map (Set.projIcc (-1 : ℝ) 1 (by norm_num)) := by rfl

/-- Objective value `1` is achieved by bounded Borel-measurable dual potentials `(f, g)` for
`vitaliSemiMetric` between `diracNegOneIcc` and `uniformNonnegIcc`. -/
theorem one_mem_dualMeasurablePairValues_vitaliSemiMetric :
    (1 : ℝ) ∈ dualMeasurablePairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc := by
  classical
  rw [mem_dualMeasurablePairValues_iff]
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let f : Set.Icc (-1 : ℝ) 1 → ℝ := fun x ↦ if x = x₀ then 1 else -1
  let g : Set.Icc (-1 : ℝ) 1 → ℝ := fun y ↦ if y = x₀ then -1 else 0
  have hf_meas : Measurable f :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_singleton x₀) measurable_const measurable_const
  have hf_μ : Integrable f diracNegOneIcc.toMeasure := by
    rw [toMeasure_diracNegOneIcc]; exact integrable_dirac (by simp [f, x₀])
  have hg_ν : Integrable g uniformNonnegIcc.toMeasure :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by dsimp only [g]; split_ifs <;> norm_num)
  have hfg : ∀ x y : Set.Icc (-1 : ℝ) 1, f x + g y ≤ vitaliSemiMetric (x, y) := fun x y ↦ by
    rw [vitaliSemiMetric_apply]
    by_cases hx : x = x₀ <;> by_cases hy : y = x₀
    · subst hx hy; simp [f, g, x₀]
    · subst hx
      have hy_lo := (vitaliPotential_mem_Icc_of_ne (Subtype.ext_iff.not.mp hy)).1
      simp only [f, g, ↓reduceIte, hy, x₀, vitaliPotential_negOne]; linarith
    · subst hy
      have hx_hi := (vitaliPotential_mem_Icc x).2
      simp only [f, g, hx, ↓reduceIte, x₀, vitaliPotential_negOne]; linarith
    · have hx_hi := (vitaliPotential_mem_Icc_of_ne (Subtype.ext_iff.not.mp hx)).2
      have hy_lo := (vitaliPotential_mem_Icc_of_ne (Subtype.ext_iff.not.mp hy)).1
      simp only [f, g, hx, hy, ↓reduceIte]; linarith
  refine ⟨f, g, hf_meas, hg_meas, hf_μ, hg_ν, hfg, ?_⟩
  have hint_f : ∫ x, f x ∂diracNegOneIcc.toMeasure = 1 := by
    rw [toMeasure_diracNegOneIcc, integral_dirac]; simp [f, x₀]
  have hint_g : ∫ y, g y ∂uniformNonnegIcc.toMeasure = 0 := by
    rw [toMeasure_uniformNonnegIcc,
      integral_map continuous_projIcc.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hne : (⟨t, ht_mem⟩ : Set.Icc (-1 : ℝ) 1) ≠ x₀ := fun heq ↦ by
      have : t = -1 := congrArg Subtype.val heq; linarith [ht.1]
    simp [g, Set.projIcc_of_mem _ ht_mem, hne]
  rw [hint_f, hint_g, add_zero]

/-- Objective value `1` belongs to `dualPairValues vitaliSemiMetric`. -/
theorem one_mem_dualPairValues_vitaliSemiMetric :
    (1 : ℝ) ∈ dualPairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc :=
  dualMeasurablePairValues_subset_dualPairValues _ _ _
    one_mem_dualMeasurablePairValues_vitaliSemiMetric

/-- `1 ≤ sSup (dualMeasurablePairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc)`. -/
theorem one_le_sSup_dualMeasurablePairValues_vitaliSemiMetric :
    1 ≤ sSup (dualMeasurablePairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) :=
  le_csSup (bddAbove_dualMeasurablePairValues bddAbove_range_vitaliSemiMetric _ _)
    one_mem_dualMeasurablePairValues_vitaliSemiMetric

/-- `1 ≤ sSup (dualPairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc)`. -/
theorem one_le_sSup_dualPairValues_vitaliSemiMetric :
    1 ≤ sSup (dualPairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) :=
  le_csSup (bddAbove_dualPairValues bddAbove_range_vitaliSemiMetric _ _)
    one_mem_dualPairValues_vitaliSemiMetric

/-- `dualSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc` is empty because any
`vitaliSemiMetric`-Lipschitz single potential `h` would force `Descriptive.vitaliSetIco` to be
Lebesgue null-measurable. -/
theorem dualSingleValues_vitaliSemiMetric_eq_empty :
    dualSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc = ∅ := by
  classical
  rw [Set.eq_empty_iff_forall_notMem]; intro r hr
  rcases mem_dualSingleValues_iff.mp hr with ⟨h, -, hhν, hhc, -⟩
  let x₀ : Set.Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  have hvp_eq : vitaliPotential = fun y ↦ h x₀ - h y := funext fun y ↦ by
    have h1 : h x₀ - h y ≤ vitaliPotential y - 0 := by
      simpa [vitaliSemiMetric_apply, x₀] using hhc x₀ y
    have h2 : h y - h x₀ ≤ 0 - vitaliPotential y := by
      simpa [vitaliSemiMetric_apply, x₀] using hhc y x₀
    linarith
  have hvp_int : Integrable vitaliPotential uniformNonnegIcc.toMeasure :=
    hvp_eq ▸ (integrable_const (h x₀)).sub hhν
  rw [toMeasure_uniformNonnegIcc] at hvp_int
  let φ : ℝ → ℝ := vitaliPotential ∘ Set.projIcc (-1 : ℝ) 1 (by norm_num)
  have hφ_int : Integrable φ (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hvp_int.comp_aemeasurable continuous_projIcc.measurable.aemeasurable
  have hinter_null : NullMeasurableSet (φ ⁻¹' {(1 : ℝ)} ∩ Set.Icc (0 : ℝ) 1) volume :=
    (nullMeasurableSet_restrict measurableSet_Icc.nullMeasurableSet).mp
      (hφ_int.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ)))
  have hinter_eq : φ ⁻¹' {(1 : ℝ)} ∩ Set.Icc (0 : ℝ) 1 = Descriptive.vitaliSetIco := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, φ, Function.comp_apply]
    constructor
    · rintro ⟨hval, ht01⟩
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht01.1], ht01.2⟩
      rw [Set.projIcc_of_mem _ ht_mem, vitaliPotential_def] at hval; dsimp only at hval
      have hne : t ≠ -1 := by linarith [ht01.1]
      simp only [hne, ↓reduceIte] at hval
      by_contra hnot; simp only [hnot, ↓reduceIte] at hval; norm_num at hval
    · intro htV
      obtain ⟨h0, h1⟩ := Descriptive.vitaliSetIco_subset_Ico htV
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, h1.le⟩
      refine ⟨?_, h0, h1.le⟩
      rw [Set.projIcc_of_mem _ ht_mem]; exact vitaliPotential_eq_one_of_mem htV
  exact Descriptive.isVitaliSet_vitaliSetIco.not_nullMeasurableSet (hinter_eq ▸ hinter_null)

/-- `dualMeasurableSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc` is empty. -/
theorem dualMeasurableSingleValues_vitaliSemiMetric_eq_empty :
    dualMeasurableSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc = ∅ :=
  Set.eq_empty_of_subset (dualMeasurableSingleValues_subset_dualSingleValues _ _ _)
    dualSingleValues_vitaliSemiMetric_eq_empty

/-- Even for a bounded semi-metric on compact Polish `[-1, 1]`, omitting upper semicontinuity /
measurability breaks `sSup (dualPairValues c μ ν) = sSup (dualSingleValues c μ ν)`. -/
theorem sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues :
    sSup (dualPairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) ≠
      sSup (dualSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) := by
  rw [dualSingleValues_vitaliSemiMetric_eq_empty, Real.sSup_empty]
  linarith [one_le_sSup_dualPairValues_vitaliSemiMetric]

/-- Measurable-potential variant: `sSup (dualMeasurablePairValues c μ ν)` disagrees with
`sSup (dualMeasurableSingleValues c μ ν)` for `vitaliSemiMetric`. -/
theorem sSup_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues :
    sSup (dualMeasurablePairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) ≠
      sSup (dualMeasurableSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc) := by
  rw [dualMeasurableSingleValues_vitaliSemiMetric_eq_empty, Real.sSup_empty]
  linarith [one_le_sSup_dualMeasurablePairValues_vitaliSemiMetric]

/-- Extended-real inequality between `dualPairValues` and `dualSingleValues` for
`vitaliSemiMetric`. -/
theorem iSup_ereal_dualPairValues_vitaliSemiMetric_ne_dualSingleValues :
    (⨆ r ∈ dualPairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc, (r : EReal)) ≠
      (⨆ r ∈ dualSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc, (r : EReal)) :=
  iSup_ereal_ne_of_mem_of_eq_empty one_mem_dualPairValues_vitaliSemiMetric
    dualSingleValues_vitaliSemiMetric_eq_empty

/-- Extended-real inequality between `dualMeasurablePairValues` and `dualMeasurableSingleValues`
for `vitaliSemiMetric`. -/
theorem iSup_ereal_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues :
    (⨆ r ∈ dualMeasurablePairValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc,
        (r : EReal)) ≠
      (⨆ r ∈ dualMeasurableSingleValues vitaliSemiMetric diracNegOneIcc uniformNonnegIcc,
        (r : EReal)) :=
  iSup_ereal_ne_of_mem_of_eq_empty one_mem_dualMeasurablePairValues_vitaliSemiMetric
    dualMeasurableSingleValues_vitaliSemiMetric_eq_empty

/-- Not every target section `y ↦ vitaliSemiMetric (x, y)` is upper semicontinuous. -/
theorem not_forall_upperSemicontinuous_vitaliSemiMetric :
    ¬ ∀ x : Set.Icc (-1 : ℝ) 1, UpperSemicontinuous fun y ↦ vitaliSemiMetric (x, y) :=
  fun husc ↦ sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues
    (sSup_dualPairValues_eq_sSup_dualSingleValues isSemiMetricCost_vitaliSemiMetric
      bddAbove_range_vitaliSemiMetric husc diracNegOneIcc uniformNonnegIcc)

/-- Packaged compact Polish-space counterexample showing necessity of target-section upper
semicontinuity / measurability in Kantorovich reduction even when `c` is bounded. -/
theorem exists_counterexample_dualReduction_without_upperSemicontinuous :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : PolishSpace X)
      (_ : MeasurableSpace X) (_ : BorelSpace X) (c : X × X → ℝ) (μ ν : ProbabilityMeasure X),
      IsSemiMetricCost c ∧ BddAbove (Set.range c) ∧
        sSup (dualPairValues c μ ν) ≠ sSup (dualSingleValues c μ ν) ∧
        sSup (dualMeasurablePairValues c μ ν) ≠ sSup (dualMeasurableSingleValues c μ ν) ∧
        (⨆ r ∈ dualPairValues c μ ν, (r : EReal)) ≠
          (⨆ r ∈ dualSingleValues c μ ν, (r : EReal)) :=
  ⟨Set.Icc (-1 : ℝ) 1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    vitaliSemiMetric, diracNegOneIcc, uniformNonnegIcc, isSemiMetricCost_vitaliSemiMetric,
    bddAbove_range_vitaliSemiMetric,
    sSup_dualPairValues_vitaliSemiMetric_ne_dualSingleValues,
    sSup_dualMeasurablePairValues_vitaliSemiMetric_ne_dualMeasurableSingleValues,
    iSup_ereal_dualPairValues_vitaliSemiMetric_ne_dualSingleValues⟩

end VitaliCounterexample

end Papers.arxiv_2104_08365
