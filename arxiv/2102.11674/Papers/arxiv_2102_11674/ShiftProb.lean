module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kozik, "Improving Gebauer's
   construction of 3-chromatic hypergraphs with few edges", arXiv:2102.11674 (v1),
   https://arxiv.org/abs/2102.11674. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.RectangleHittingSet
public import Papers.arxiv_2102_11674.Defs
public import Papers.arxiv_2102_11674.ShiftVolume
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterfactual Hitting-Set Heuristic and Probabilistic Existence

This module formalizes the counterfactual combinatorial-rectangle heuristic of Section 3.3
(together with its concrete `2 × 4` refutation and `1`-row contrast witness) and the probabilistic
existence proof of `2 ^ O(t log t)` hitting sets for `ε`-good shift families in Appendix B of
Jakub Kozik, *"Improving Gebauer's construction of 3-chromatic hypergraphs with few edges"*
(`arXiv:2102.11674v1`, `constructivePropB.arXiv.tex`, Section 3.3 and Appendix B).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

* Section 3.3 (`constructivePropB.arXiv.tex`, lines 490–501):
  `falseAssumption_hittingSet` constructs the Gabber–Galil hitting set of size
  `s * 2 ^ (C * (t + log₂(1 / ν)))` for `ν = (ε / (2 * (1 + ε))) ^ t` under the counterfactual
  assumption that every `G ∈ epsGoodShiftFamily t s ε` is a combinatorial rectangle;
  `falseAssumption_size_le_two_rpow` bounds its size by `2 ^ ((2 + 2C) * t * log₂ t)` when
  `ε = 1 / t`, `s ≤ 2 ^ (2 * t)`, and `2 ≤ t`;
  `not_forall_isCombinatorialRectangle_epsGoodShiftFamily` and
  `not_forall_isCombinatorialRectangle_goodShiftFamily` refute the rectangle assumption on an
  explicit `2 × 4` red-dominated matrix, while
  `forall_isCombinatorialRectangle_epsGoodShiftFamily_one` shows the assumption does hold for a
  single row (`t = 1`).
* Appendix B (`constructivePropB.arXiv.tex`, lines 766–785):
  `two_pow_mul_one_sub_pow_lt_exp` proves
  `2 ^ (s * t) * (1 - p) ^ m < exp (s * t * ln 2 - m * p)`;
  `exists_hittingSet_epsGoodShiftFamily_of_prob_lt_one` and
  `exists_hittingSet_epsGoodShiftFamily_of_exp_nonpos` establish hitting-set existence via finite
  `m`-tuple counting over all red-dominated colorings;
  `exists_hittingSet_epsGoodShiftFamily_O_t_log_t` specializes `ε = 1 / t`, `s ≤ 2 ^ (2 * t)`,
  and `m = max 1 ⌈s * t * ln 2 / p⌉₊` to obtain a `2 ^ (5 * t * log₂ t)` hitting set.

## Formalization notes

None. See `Papers/arxiv-2102.11674/README.md` (Formalization Notes) for paper-wide notes.
-/

public section

namespace Papers.arxiv_2102_11674

open scoped Finset

private lemma one_le_logb_two_of_two_le {t : ℕ} (ht : 2 ≤ t) : 1 ≤ Real.logb 2 (t : ℝ) := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast ht)

private lemma cast_le_two_rpow_two_mul {s t : ℕ} (hs : s ≤ 2 ^ (2 * t)) :
    (s : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := by
  have hs' : (s : ℝ) ≤ ((2 ^ (2 * t) : ℕ) : ℝ) := by exact_mod_cast hs
  rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at hs'

section FalseAssumption

/-- Under the counterfactual assumption that every member of `epsGoodShiftFamily t s ε` is a
combinatorial rectangle, `SimpleGraph.rectangleHittingFinset` at volume threshold
`(ε / (2 * (1 + ε))) ^ t` is a hitting set for `epsGoodShiftFamily t s ε` with the explicit
expander-walk cardinality bound. -/
theorem falseAssumption_hittingSet {t s : ℕ} [NeZero s] (ht : 1 ≤ t) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hRect : ∀ G ∈ epsGoodShiftFamily t s ε, Set.IsCombinatorialRectangle G) :
    (#(SimpleGraph.rectangleHittingFinset (ZMod s) t ((ε / (2 * (1 + ε))) ^ t)) : ℝ) ≤
        (s : ℝ) *
          (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst *
            ((t : ℝ) + Real.logb 2 (1 / (ε / (2 * (1 + ε))) ^ t))) ∧
      Set.IsHittingSet (epsGoodShiftFamily t s ε)
        (SimpleGraph.rectangleHittingFinset (ZMod s) t ((ε / (2 * (1 + ε))) ^ t) :
          Set (Fin t → ZMod s)) := by
  set ν : ℝ := (ε / (2 * (1 + ε))) ^ t
  have hε_pos : 0 < ε / (2 * (1 + ε)) := by positivity
  have hcor := cor_hittingSet_explicit (m := s) ht (pow_pos hε_pos t)
  refine ⟨hcor.1, ?_⟩
  rw [Set.isHittingSet_iff]
  intro G hG
  have hG_rect : Set.IsCombinatorialRectangle G := hRect G hG
  rcases mem_epsGoodShiftFamily_iff.mp hG with ⟨C, hC, rfl⟩
  have hfac : ε / (2 * (1 + ε)) ≤ ε / (1 + ε) :=
    div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
  have hvol : ν ≤ Set.rectVolume (epsGoodShifts C ε : Set (Fin t → ZMod s)) :=
    (pow_le_pow_left₀ hε_pos.le hfac t).trans (rectVolume_epsGoodShifts_ge ht hC hε0 hε1)
  exact (Set.isHittingSet_iff.mp hcor.2) _ ⟨hG_rect, hvol⟩

/-- Asymptotic size bound for the counterfactual hitting set: when `ε = 1 / t`, `s ≤ 2 ^ (2 * t)`,
and `2 ≤ t`, the Gabber–Galil rectangle hitting set has cardinality at most
`2 ^ ((2 + 2 * SimpleGraph.rectangleHittingConst) * t * log₂ t)`. -/
theorem falseAssumption_size_le_two_rpow {t s : ℕ} [NeZero s] (ht : 2 ≤ t)
    (hs : s ≤ 2 ^ (2 * t)) {ε : ℝ} (hε : ε = 1 / (t : ℝ)) :
    (#(SimpleGraph.rectangleHittingFinset (ZMod s) t ((ε / (2 * (1 + ε))) ^ t)) : ℝ) ≤
      (2 : ℝ) ^ ((2 + 2 * SimpleGraph.rectangleHittingConst) *
        (t : ℝ) * Real.logb 2 (t : ℝ)) := by
  subst hε
  set ν : ℝ := ((1 / (t : ℝ)) / (2 * (1 + 1 / (t : ℝ)))) ^ t
  have ht_pos : (0 : ℝ) < t := by positivity
  have h1_le_log : 1 ≤ Real.logb 2 (t : ℝ) := one_le_logb_two_of_two_le ht
  have hs_real : (s : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := cast_le_two_rpow_two_mul hs
  by_cases ht5 : 5 ≤ t
  · have hν_pos : 0 < ν := pow_pos (by positivity) t
    have hcard := (cor_hittingSet_explicit (m := s) (by omega : 1 ≤ t) hν_pos).1
    have hinv_ν : 1 / ν = (2 * ((t : ℝ) + 1)) ^ t := by
      dsimp [ν]; rw [one_div, ← inv_pow, inv_div]; congr 1; field_simp
    have hlog_inv_ν : Real.logb 2 (1 / ν) = (t : ℝ) * Real.logb 2 (2 * ((t : ℝ) + 1)) := by
      rw [hinv_ν, Real.logb, Real.logb, Real.log_pow]; ring
    have h4t1 : 4 * ((t : ℝ) + 1) ≤ (t : ℝ) ^ 2 := by
      have : (5 : ℝ) ≤ t := by exact_mod_cast ht5
      nlinarith
    have hlog_cmp : 1 + Real.logb 2 (2 * ((t : ℝ) + 1)) ≤ 2 * Real.logb 2 (t : ℝ) := by
      have h2t1_pos : 0 < 2 * ((t : ℝ) + 1) := by positivity
      have hmul : Real.logb 2 (4 * ((t : ℝ) + 1)) = 1 + Real.logb 2 (2 * ((t : ℝ) + 1)) := by
        rw [show (4 : ℝ) * ((t : ℝ) + 1) = 2 * (2 * ((t : ℝ) + 1)) by ring,
          Real.logb_mul (by norm_num) h2t1_pos.ne', Real.logb_self_eq_one (by norm_num)]
      have hpow2 : Real.logb 2 ((t : ℝ) ^ 2) = 2 * Real.logb 2 (t : ℝ) := by
        rw [Real.logb, Real.logb, Real.log_pow]; push_cast; ring
      rw [← hmul, ← hpow2]
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) h4t1
    have hexp_nu : (t : ℝ) + Real.logb 2 (1 / ν) ≤ 2 * (t : ℝ) * Real.logb 2 (t : ℝ) := by
      rw [hlog_inv_ν]; nlinarith [mul_le_mul_of_nonneg_left hlog_cmp ht_pos.le]
    have hC_pos := SimpleGraph.rectangleHittingConst_pos
    have hpow1 : (s : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ) * Real.logb 2 (t : ℝ)) :=
      hs_real.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith))
    have hpow2 :
        (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * ((t : ℝ) + Real.logb 2 (1 / ν))) ≤
          (2 : ℝ) ^ (2 * SimpleGraph.rectangleHittingConst * (t : ℝ) * Real.logb 2 (t : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by nlinarith [mul_le_mul_of_nonneg_left hexp_nu hC_pos.le])
    calc (#(SimpleGraph.rectangleHittingFinset (ZMod s) t ν) : ℝ)
        ≤ (s : ℝ) *
            (2 : ℝ) ^ (SimpleGraph.rectangleHittingConst * ((t : ℝ) + Real.logb 2 (1 / ν))) :=
          hcard
      _ ≤ (2 : ℝ) ^ (2 * (t : ℝ) * Real.logb 2 (t : ℝ)) *
            (2 : ℝ) ^ (2 * SimpleGraph.rectangleHittingConst * (t : ℝ) * Real.logb 2 (t : ℝ)) :=
          mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((2 + 2 * SimpleGraph.rectangleHittingConst) *
            (t : ℝ) * Real.logb 2 (t : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf
  · have hcard_univ : #(SimpleGraph.rectangleHittingFinset (ZMod s) t ν) ≤ s ^ t := by
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card s] using
        Finset.card_le_univ (SimpleGraph.rectangleHittingFinset (ZMod s) t ν)
    have hcard_rpow :
        (#(SimpleGraph.rectangleHittingFinset (ZMod s) t ν) : ℝ) ≤
          (2 : ℝ) ^ (2 * (t : ℝ) * (t : ℝ)) := by
      calc (#(SimpleGraph.rectangleHittingFinset (ZMod s) t ν) : ℝ)
          ≤ (s : ℝ) ^ t := by exact_mod_cast hcard_univ
        _ ≤ ((2 : ℝ) ^ (2 * (t : ℝ))) ^ t := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_real t
        _ = (2 : ℝ) ^ (2 * (t : ℝ) * (t : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * (t : ℝ))) t, ← Real.rpow_mul (by norm_num)]
    have hC6 : (6 : ℝ) ≤ SimpleGraph.rectangleHittingConst := by
      rw [SimpleGraph.rectangleHittingConst_def]
      have hα := SimpleGraph.gabberGalilAlpha_pos
      linarith [show 0 ≤ 40 / SimpleGraph.gabberGalilAlpha by positivity]
    have ht4 : (t : ℝ) ≤ 4 := by exact_mod_cast (show t ≤ 4 by omega)
    have hquad : 2 * (t : ℝ) * (t : ℝ) ≤ 8 * (t : ℝ) := by nlinarith
    have h14 : 14 * (t : ℝ) ≤ (2 + 2 * SimpleGraph.rectangleHittingConst) * (t : ℝ) := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left h1_le_log
      (show 0 ≤ (2 + 2 * SimpleGraph.rectangleHittingConst) * (t : ℝ) by nlinarith)
    exact hcard_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))

private def twoByFourHalfRed : SubmatrixVertex 2 4 → Bool := fun p ↦ decide (p.2.val < 2)
private def shiftZeroZero : Fin 2 → ZMod 4 := fun _ ↦ 0
private def shiftTwoTwo : Fin 2 → ZMod 4 := fun _ ↦ 2
private def shiftZeroTwo : Fin 2 → ZMod 4 := fun i ↦ if i = 0 then 0 else 2

private lemma isRedDominated_twoByFourHalfRed : IsRedDominated twoByFourHalfRed := by
  rw [isRedDominated_iff, isConsistentlyDominatedBy_iff]
  intro i
  rw [isRowDominating_iff]
  have hcols : rowColorCols twoByFourHalfRed true i =
      Finset.univ.filter (fun y : ZMod 4 ↦ y.val < 2) := by
    ext y; simp [mem_rowColorCols_iff, twoByFourHalfRed]
  have hcard : #(Finset.univ.filter fun y : ZMod 4 ↦ y.val < 2) = 2 := by decide
  rw [hcols, hcard]

private lemma card_monoCols_twoByFour_zeroZero :
    #(monoCols twoByFourHalfRed true shiftZeroZero) = 2 := by
  have hmono : monoCols twoByFourHalfRed true shiftZeroZero =
      Finset.univ.filter (fun y : ZMod 4 ↦ y.val < 2) := by
    ext y
    simp only [mem_monoCols_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      twoByFourHalfRed, shiftZeroZero, sub_zero]
    exact ⟨fun h ↦ by simpa using h 0, fun h _ ↦ by simpa using h⟩
  rw [hmono]; decide

private lemma card_monoCols_twoByFour_twoTwo :
    #(monoCols twoByFourHalfRed true shiftTwoTwo) = 2 := by
  have hmono : monoCols twoByFourHalfRed true shiftTwoTwo =
      Finset.univ.filter (fun y : ZMod 4 ↦ (y - 2).val < 2) := by
    ext y
    simp only [mem_monoCols_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      twoByFourHalfRed, shiftTwoTwo]
    exact ⟨fun h ↦ by simpa using h 0, fun h _ ↦ by simpa using h⟩
  rw [hmono]; decide

private lemma card_monoCols_twoByFour_zeroTwo :
    #(monoCols twoByFourHalfRed true shiftZeroTwo) = 0 := by
  have hmono : monoCols twoByFourHalfRed true shiftZeroTwo =
      Finset.univ.filter (fun y : ZMod 4 ↦ y.val < 2 ∧ (y - 2).val < 2) := by
    ext y
    simp only [mem_monoCols_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      twoByFourHalfRed, shiftZeroTwo]
    simp [Fin.forall_fin_two]
  rw [hmono]; decide

private lemma not_isCombinatorialRectangle_of_twoByFour (G : Set (Fin 2 → ZMod 4))
    (h00 : shiftZeroZero ∈ G) (h22 : shiftTwoTwo ∈ G) (h02 : shiftZeroTwo ∉ G) :
    ¬ Set.IsCombinatorialRectangle G := by
  intro hrect
  rcases Set.isCombinatorialRectangle_iff.mp hrect with ⟨S, hS⟩
  have hS0 : (0 : ZMod 4) ∈ S 0 := (hS ▸ h00) 0 (Set.mem_univ 0)
  have hS1 : (2 : ZMod 4) ∈ S 1 := (hS ▸ h22) 1 (Set.mem_univ 1)
  have hmem : shiftZeroTwo ∈ Set.univ.pi S := fun i _ ↦ by
    fin_cases i
    · simpa [shiftZeroTwo] using hS0
    · simpa [shiftZeroTwo] using hS1
  exact h02 (hS ▸ hmem)

/-- Concrete `2 × 4` refutation of the Section 3.3 rectangle assumption for every `0 < ε < 1`:
the red-dominated coloring with `{0, 1}` red in both rows has `(0, 0)` and `(2, 2)` in
`epsGoodShifts C ε`, yet `(0, 2)` is absent, so `epsGoodShifts C ε` is not a combinatorial
rectangle. -/
theorem not_forall_isCombinatorialRectangle_epsGoodShiftFamily_of_lt_one {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ¬ ∀ G ∈ epsGoodShiftFamily 2 4 ε, Set.IsCombinatorialRectangle G := by
  intro hAll
  have hmem : (epsGoodShifts twoByFourHalfRed ε : Set (Fin 2 → ZMod 4)) ∈
      epsGoodShiftFamily 2 4 ε :=
    mem_epsGoodShiftFamily_iff.mpr ⟨twoByFourHalfRed, isRedDominated_twoByFourHalfRed, rfl⟩
  have hthresh : epsGoodThreshold 4 ε 2 = 1 - ε := by rw [epsGoodThreshold_def]; norm_num
  have h00 : shiftZeroZero ∈ (epsGoodShifts twoByFourHalfRed ε : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_epsGoodShifts_iff, isEpsGoodShift_iff, hthresh,
      card_monoCols_twoByFour_zeroZero]
    norm_num; linarith
  have h22 : shiftTwoTwo ∈ (epsGoodShifts twoByFourHalfRed ε : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_epsGoodShifts_iff, isEpsGoodShift_iff, hthresh,
      card_monoCols_twoByFour_twoTwo]
    norm_num; linarith
  have h02 : shiftZeroTwo ∉ (epsGoodShifts twoByFourHalfRed ε : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_epsGoodShifts_iff, isEpsGoodShift_iff, hthresh,
      card_monoCols_twoByFour_zeroTwo]
    norm_num; linarith
  exact not_isCombinatorialRectangle_of_twoByFour _ h00 h22 h02 (hAll _ hmem)

/-- Concrete `2 × 4` refutation of the counterfactual rectangle assumption at `ε = 1 / 2`. -/
theorem not_forall_isCombinatorialRectangle_epsGoodShiftFamily :
    ¬ ∀ G ∈ epsGoodShiftFamily 2 4 (1 / 2 : ℝ), Set.IsCombinatorialRectangle G :=
  not_forall_isCombinatorialRectangle_epsGoodShiftFamily_of_lt_one (by norm_num) (by norm_num)

/-- Concrete `2 × 4` refutation showing `goodShiftFamily` need not consist solely of combinatorial
rectangles either. -/
theorem not_forall_isCombinatorialRectangle_goodShiftFamily :
    ¬ ∀ G ∈ goodShiftFamily 2 4, Set.IsCombinatorialRectangle G := by
  intro hAll
  have hmem : (goodShifts twoByFourHalfRed : Set (Fin 2 → ZMod 4)) ∈ goodShiftFamily 2 4 :=
    mem_goodShiftFamily_iff.mpr ⟨twoByFourHalfRed, isRedDominated_twoByFourHalfRed, rfl⟩
  have h00 : shiftZeroZero ∈ (goodShifts twoByFourHalfRed : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_goodShifts_iff, isGoodShift_iff, card_monoCols_twoByFour_zeroZero]
    norm_num
  have h22 : shiftTwoTwo ∈ (goodShifts twoByFourHalfRed : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_goodShifts_iff, isGoodShift_iff, card_monoCols_twoByFour_twoTwo]
    norm_num
  have h02 : shiftZeroTwo ∉ (goodShifts twoByFourHalfRed : Set (Fin 2 → ZMod 4)) := by
    rw [Finset.mem_coe, mem_goodShifts_iff, isGoodShift_iff, card_monoCols_twoByFour_zeroTwo]
    norm_num
  exact not_isCombinatorialRectangle_of_twoByFour _ h00 h22 h02 (hAll _ hmem)

/-- Single-row contrast witness: for `t = 1`, every member of `epsGoodShiftFamily 1 s ε` equals
`Set.univ` and is therefore a combinatorial rectangle, so `falseAssumption_hittingSet` is
non-vacuously satisfied when `t = 1`. -/
theorem forall_isCombinatorialRectangle_epsGoodShiftFamily_one (s : ℕ) [NeZero s] (ε : ℝ) :
    ∀ G ∈ epsGoodShiftFamily 1 s ε, Set.IsCombinatorialRectangle G := by
  intro G hG
  rcases mem_epsGoodShiftFamily_iff.mp hG with ⟨C, hC, rfl⟩
  have hdom0 : (s : ℝ) / 2 ≤ (#(rowColorCols C true 0) : ℝ) :=
    isRowDominating_iff_real.mp
      ((isConsistentlyDominatedBy_iff.mp (isRedDominated_iff.mp hC)) 0)
  have huniv : (epsGoodShifts C ε : Set (Fin 1 → ZMod s)) = Set.univ.pi (fun _ ↦ Set.univ) := by
    ext σ
    simp only [Finset.mem_coe, mem_epsGoodShifts_iff, isEpsGoodShift_iff, epsGoodThreshold_one,
      Set.mem_univ_pi, Set.mem_univ, forall_const, iff_true]
    have hmono : monoCols C true σ = cyclicShift (rowColorCols C true 0) (σ 0) := by
      ext y; simp [Fin.forall_fin_one]
    rw [hmono, card_cyclicShift]
    exact hdom0
  rw [huniv]
  exact Set.isCombinatorialRectangle_univ_pi _

end FalseAssumption

section ProbabilisticHittingSet

/-- Exponential upper bound `2 ^ (s * t) * (1 - p) ^ m < exp (s * t * ln 2 - m * p)` for
`1 ≤ m` and `0 < p ≤ 1`. -/
theorem two_pow_mul_one_sub_pow_lt_exp {s t m : ℕ} (hm : 1 ≤ m) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (2 : ℝ) ^ (s * t) * (1 - p) ^ m <
      Real.exp ((s : ℝ) * (t : ℝ) * Real.log 2 - (m : ℝ) * p) := by
  have h1mp_lt : 1 - p < Real.exp (-p) := by
    simpa [sub_eq_neg_add] using Real.add_one_lt_exp (neg_ne_zero.mpr hp0.ne')
  have hpow_lt : (1 - p) ^ m < (Real.exp (-p)) ^ m :=
    pow_lt_pow_left₀ h1mp_lt (by linarith) (by omega)
  have hpow_exp : (Real.exp (-p)) ^ m = Real.exp (-((m : ℝ) * p)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h2pow_eq : (2 : ℝ) ^ (s * t) = Real.exp ((s : ℝ) * (t : ℝ) * Real.log 2) := by
    calc (2 : ℝ) ^ (s * t)
        = (Real.exp (Real.log 2)) ^ (s * t) := by rw [Real.exp_log (by norm_num)]
      _ = Real.exp (((s * t : ℕ) : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((s : ℝ) * (t : ℝ) * Real.log 2) := by push_cast; ring
  rw [h2pow_eq]
  conv_rhs => rw [sub_eq_add_neg, Real.exp_add]
  exact mul_lt_mul_of_pos_left (hpow_lt.trans_eq hpow_exp) (Real.exp_pos _)

/-- Finite counting / pigeonhole existence of a hitting set of size at most `m`: whenever
`2 ^ (s * t) * (1 - (ε / (1 + ε)) ^ t) ^ m < 1`, some `m`-tuple in `Fin m → (Fin t → ZMod s)`
intersects `epsGoodShifts C ε` for every red-dominated coloring `C`. -/
theorem exists_hittingSet_epsGoodShiftFamily_of_prob_lt_one {t s m : ℕ} [NeZero s]
    (ht : 1 ≤ t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hprob : (2 : ℝ) ^ (s * t) * (1 - (ε / (1 + ε)) ^ t) ^ m < 1) :
    ∃ S : Finset (Fin t → ZMod s),
      #S ≤ m ∧ Set.IsHittingSet (epsGoodShiftFamily t s ε) (S : Set (Fin t → ZMod s)) := by
  classical
  let p : ℝ := (ε / (1 + ε)) ^ t
  let RedDom : Finset (SubmatrixVertex t s → Bool) :=
    Finset.univ.filter (fun C ↦ IsRedDominated C)
  let bad : (SubmatrixVertex t s → Bool) → Finset (Fin m → (Fin t → ZMod s)) :=
    fun C ↦ Fintype.piFinset (fun _ : Fin m ↦ (epsGoodShifts C ε)ᶜ)
  let BadUnion : Finset (Fin m → (Fin t → ZMod s)) := RedDom.biUnion bad
  have hRedDom_card : (#RedDom : ℝ) ≤ (2 : ℝ) ^ (s * t) := by
    have hnat : #RedDom ≤ 2 ^ (s * t) := by
      calc #RedDom
          ≤ Fintype.card (SubmatrixVertex t s → Bool) := Finset.card_filter_le _ _
        _ = 2 ^ (t * s) := by simp [Fintype.card_bool]
        _ = 2 ^ (s * t) := by rw [mul_comm]
    exact_mod_cast hnat
  have hbad_card : ∀ C ∈ RedDom, (#(bad C) : ℝ) ≤ (1 - p) ^ m * ((s : ℝ) ^ t) ^ m := by
    intro C hC
    have hC_dom : IsRedDominated C := (Finset.mem_filter.mp hC).2
    have hcompl : (#((epsGoodShifts C ε)ᶜ) : ℝ) ≤ (1 - p) * (s : ℝ) ^ t := by
      have hcard_compl : #((epsGoodShifts C ε)ᶜ) = s ^ t - #(epsGoodShifts C ε) := by
        rw [Finset.card_compl, Fintype.card_fun, Fintype.card_fin, ZMod.card s]
      have hcard_le : #(epsGoodShifts C ε) ≤ s ^ t := by
        simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card s] using
          Finset.card_le_univ (epsGoodShifts C ε)
      rw [hcard_compl, Nat.cast_sub hcard_le, Nat.cast_pow]
      have hge := card_epsGoodShifts_ge ht hC_dom hε0 hε1
      rw [mul_pow] at hge
      linarith
    have hpi : #(bad C) = (#((epsGoodShifts C ε)ᶜ)) ^ m := by simp [bad, Fintype.card_piFinset]
    rw [hpi, Nat.cast_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hcompl m
  have hBadUnion_lt : (#BadUnion : ℝ) < ((s : ℝ) ^ t) ^ m := by
    have h1 : (#BadUnion : ℝ) ≤ ∑ C ∈ RedDom, (#(bad C) : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : ∑ C ∈ RedDom, (#(bad C) : ℝ) ≤
        (#RedDom : ℝ) * ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) := by
      calc ∑ C ∈ RedDom, (#(bad C) : ℝ)
          ≤ ∑ _C ∈ RedDom, ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) := Finset.sum_le_sum hbad_card
        _ = (#RedDom : ℝ) * ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) := by simp
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne s))
    have hst_pos : (0 : ℝ) < ((s : ℝ) ^ t) ^ m := by positivity
    have hp_le : p ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
    have h3 : (#RedDom : ℝ) * ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) ≤
        (2 : ℝ) ^ (s * t) * ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) :=
      mul_le_mul_of_nonneg_right hRedDom_card (mul_nonneg (pow_nonneg (by linarith) m) hst_pos.le)
    have h4 : (2 : ℝ) ^ (s * t) * ((1 - p) ^ m * ((s : ℝ) ^ t) ^ m) < ((s : ℝ) ^ t) ^ m := by
      have hmul := mul_lt_mul_of_pos_right hprob hst_pos
      linarith
    exact ((h1.trans h2).trans h3).trans_lt h4
  have hBadUnion_lt_nat :
      #BadUnion < #(Finset.univ : Finset (Fin m → (Fin t → ZMod s))) := by
    have hcard_univ :
        (#(Finset.univ : Finset (Fin m → (Fin t → ZMod s))) : ℝ) = ((s : ℝ) ^ t) ^ m := by
      simp [Finset.card_univ, Fintype.card_fin, ZMod.card s]
    exact_mod_cast (hcard_univ ▸ hBadUnion_lt)
  have hgood : (Finset.univ \ BadUnion).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin m → (Fin t → ZMod s))) ⊆ BadUnion :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact (Finset.card_le_card hsub).not_gt hBadUnion_lt_nat
  rcases hgood with ⟨f, hf⟩
  have hf_not : f ∉ BadUnion := (Finset.mem_sdiff.mp hf).2
  refine ⟨Finset.univ.image f, Finset.card_image_le.trans (by simp), ?_⟩
  rw [Set.isHittingSet_iff]
  intro G hG
  rcases mem_epsGoodShiftFamily_iff.mp hG with ⟨C, hC, rfl⟩
  have hf_not_bad : f ∉ bad C :=
    fun hbad ↦ hf_not (Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩,
      hbad⟩)
  have hex : ∃ i : Fin m, f i ∈ epsGoodShifts C ε := by
    by_contra hno
    push Not at hno
    apply hf_not_bad
    rw [Fintype.mem_piFinset]
    exact fun i ↦ Finset.mem_compl.mpr (hno i)
  rcases hex with ⟨i, hi⟩
  exact ⟨f i, hi, Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩

/-- Exponential-threshold criterion for hitting-set existence: whenever `1 ≤ m` and
`s * t * ln 2 - m * (ε / (1 + ε)) ^ t ≤ 0`, `epsGoodShiftFamily t s ε` admits a hitting set of
size at most `m`. -/
theorem exists_hittingSet_epsGoodShiftFamily_of_exp_nonpos {t s m : ℕ} [NeZero s]
    (ht : 1 ≤ t) (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hexp : (s : ℝ) * (t : ℝ) * Real.log 2 - (m : ℝ) * (ε / (1 + ε)) ^ t ≤ 0) :
    ∃ S : Finset (Fin t → ZMod s),
      #S ≤ m ∧ Set.IsHittingSet (epsGoodShiftFamily t s ε) (S : Set (Fin t → ZMod s)) := by
  have hp0 : 0 < (ε / (1 + ε)) ^ t := by positivity
  have hp1 : (ε / (1 + ε)) ^ t ≤ 1 :=
    pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith) (by positivity))
  have hlt : (2 : ℝ) ^ (s * t) * (1 - (ε / (1 + ε)) ^ t) ^ m < 1 :=
    (two_pow_mul_one_sub_pow_lt_exp hm hp0 hp1).trans_le (Real.exp_le_one_iff.mpr hexp)
  exact exists_hittingSet_epsGoodShiftFamily_of_prob_lt_one ht hε0 hε1 hlt

/-- Explicit `2 ^ O(t log t)` probabilistic hitting set: for `2 ≤ t`, `s ≤ 2 ^ (2 * t)`, and
`ε = 1 / t`, setting `m = max 1 ⌈s * t * ln 2 / p⌉₊` yields a hitting set of size at most
`m ≤ 2 ^ (5 * t * log₂ t)` for `epsGoodShiftFamily t s (1 / t)`. -/
theorem exists_hittingSet_epsGoodShiftFamily_O_t_log_t {t s : ℕ} [NeZero s] (ht : 2 ≤ t)
    (hs : s ≤ 2 ^ (2 * t)) :
    let ε : ℝ := 1 / (t : ℝ)
    let p : ℝ := (ε / (1 + ε)) ^ t
    let m : ℕ := max 1 ⌈(s : ℝ) * (t : ℝ) * Real.log 2 / p⌉₊
    ∃ S : Finset (Fin t → ZMod s),
      #S ≤ m ∧
        (m : ℝ) ≤ (2 : ℝ) ^ (5 * (t : ℝ) * Real.logb 2 (t : ℝ)) ∧
        Set.IsHittingSet (epsGoodShiftFamily t s ε) (S : Set (Fin t → ZMod s)) := by
  dsimp only
  set ε : ℝ := 1 / (t : ℝ)
  set p : ℝ := (ε / (1 + ε)) ^ t
  set m : ℕ := max 1 ⌈(s : ℝ) * (t : ℝ) * Real.log 2 / p⌉₊
  have ht_pos : (0 : ℝ) < t := by positivity
  have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by dsimp [ε]; rw [div_lt_one ht_pos]; linarith
  have hp0 : 0 < p := by positivity
  have hm_ge : (s : ℝ) * (t : ℝ) * Real.log 2 / p ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hexp : (s : ℝ) * (t : ℝ) * Real.log 2 - (m : ℝ) * p ≤ 0 := by
    have hmul := (div_le_iff₀ hp0).mp hm_ge; linarith
  rcases exists_hittingSet_epsGoodShiftFamily_of_exp_nonpos (by omega : 1 ≤ t) (le_max_left _ _)
    hε0 hε1 hexp with ⟨S, hSm, hShit⟩
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have hinv_p : 1 / p = ((t : ℝ) + 1) ^ t := by
    dsimp [p, ε]; rw [one_div, ← inv_pow, inv_div]; congr 1; field_simp
  have hp_inv_ge : (9 : ℝ) ≤ 1 / p := by
    rw [hinv_p]
    have h3 : (3 : ℝ) ^ 2 ≤ ((t : ℝ) + 1) ^ 2 := by nlinarith
    have hpow : ((t : ℝ) + 1) ^ 2 ≤ ((t : ℝ) + 1) ^ t := pow_le_pow_right₀ (by linarith) ht
    linarith [show (3 : ℝ) ^ 2 = 9 by norm_num]
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hx_eq : (s : ℝ) * (t : ℝ) * Real.log 2 / p =
      (s : ℝ) * (t : ℝ) * Real.log 2 * (1 / p) := by ring
  have hx_ge1 : 1 ≤ (s : ℝ) * (t : ℝ) * Real.log 2 / p := by
    rw [hx_eq]
    have hst : (2 : ℝ) ≤ (s : ℝ) * (t : ℝ) := by nlinarith
    have hst_ge : (1 : ℝ) ≤ (s : ℝ) * (t : ℝ) * Real.log 2 := by nlinarith
    nlinarith
  have hm_lt : (m : ℝ) < 2 * ((s : ℝ) * (t : ℝ) * Real.log 2 / p) := by
    have hceil_ge1 : 1 ≤ ⌈(s : ℝ) * (t : ℝ) * Real.log 2 / p⌉₊ :=
      Nat.one_le_ceil_iff.mpr (by linarith)
    rw [show m = ⌈(s : ℝ) * (t : ℝ) * Real.log 2 / p⌉₊ from max_eq_right hceil_ge1]
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ (s : ℝ) * (t : ℝ) * Real.log 2 / p by linarith)
    linarith
  have hs_real : (s : ℝ) ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := cast_le_two_rpow_two_mul hs
  have ht_rpow : (t : ℝ) = (2 : ℝ) ^ Real.logb 2 (t : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) ht_pos).symm
  have ht1_le : ((t : ℝ) + 1) ^ t ≤
      (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (t : ℝ)) := by
    calc ((t : ℝ) + 1) ^ t
        ≤ (2 * (t : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) (by linarith) t
      _ = (2 : ℝ) ^ t * (t : ℝ) ^ t := mul_pow _ _ _
      _ = (2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (t : ℝ)) := by
          congr 1
          · exact (Real.rpow_natCast 2 t).symm
          · conv_lhs => rw [ht_rpow]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ Real.logb 2 (t : ℝ)) t,
              ← Real.rpow_mul (by norm_num), mul_comm]
  have hm_rpow : (m : ℝ) ≤
      (2 : ℝ) ^ (1 + 3 * (t : ℝ) + ((t : ℝ) + 1) * Real.logb 2 (t : ℝ)) := by
    have h1 := mul_le_mul (show 2 * Real.log 2 ≤ (2 : ℝ) ^ (1 : ℝ) by linarith)
      hs_real (Nat.cast_nonneg s) (by positivity)
    have h2 : (2 * Real.log 2) * (s : ℝ) * (t : ℝ) ≤
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (t : ℝ)) * (2 : ℝ) ^ Real.logb 2 (t : ℝ) := by
      rw [← ht_rpow]; exact mul_le_mul_of_nonneg_right h1 ht_pos.le
    calc (m : ℝ)
        ≤ 2 * ((s : ℝ) * (t : ℝ) * Real.log 2 / p) := hm_lt.le
      _ = (2 * Real.log 2) * (s : ℝ) * (t : ℝ) * ((t : ℝ) + 1) ^ t := by
          rw [hx_eq, hinv_p]; ring
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (2 * (t : ℝ)) * (2 : ℝ) ^ Real.logb 2 (t : ℝ) *
            ((2 : ℝ) ^ (t : ℝ) * (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 (t : ℝ))) :=
          mul_le_mul h2 ht1_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (1 + 3 * (t : ℝ) + ((t : ℝ) + 1) * Real.logb 2 (t : ℝ)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
          ring_nf
  have h1_le_log : 1 ≤ Real.logb 2 (t : ℝ) := one_le_logb_two_of_two_le ht
  have hexp_le : 1 + 3 * (t : ℝ) + ((t : ℝ) + 1) * Real.logb 2 (t : ℝ) ≤
      5 * (t : ℝ) * Real.logb 2 (t : ℝ) := by
    have ha : (1 : ℝ) ≤ (1 / 2 : ℝ) * (t : ℝ) * Real.logb 2 (t : ℝ) := by nlinarith
    have hb : 3 * (t : ℝ) ≤ 3 * (t : ℝ) * Real.logb 2 (t : ℝ) := by nlinarith
    have hc : ((t : ℝ) + 1) * Real.logb 2 (t : ℝ) ≤
        (3 / 2 : ℝ) * (t : ℝ) * Real.logb 2 (t : ℝ) := by nlinarith
    linarith
  exact ⟨S, hSm, hm_rpow.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le), hShit⟩

/-- Concrete non-vacuity witness for Appendix B at `t = 2`, `s = 4`, `ε = 1 / 2`: there exists a
hitting set for `epsGoodShiftFamily 2 4 (1 / 2)` of size at most `1024 = 2 ^ (5 * 2 * log₂ 2)`. -/
theorem exists_hittingSet_epsGoodShiftFamily_witness :
    ∃ S : Finset (Fin 2 → ZMod 4),
      (#S : ℝ) ≤ (2 : ℝ) ^ (5 * ((2 : ℕ) : ℝ) * Real.logb 2 ((2 : ℕ) : ℝ)) ∧
        Set.IsHittingSet (epsGoodShiftFamily 2 4 (1 / 2 : ℝ)) (S : Set (Fin 2 → ZMod 4)) := by
  have h := exists_hittingSet_epsGoodShiftFamily_O_t_log_t (t := 2) (s := 4)
    (by decide) (by decide)
  dsimp only at h
  rcases h with ⟨S, hSm, hm_le, hShit⟩
  exact ⟨S, (Nat.cast_le.mpr hSm).trans hm_le, by simpa using hShit⟩

end ProbabilisticHittingSet

end Papers.arxiv_2102_11674
