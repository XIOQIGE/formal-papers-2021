module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.RelativeGMeasures

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Primitive 4-State CMD Counterexample to Strict Positivity and Corollary 3.3(2)

This module resolves the strict-positivity error in Theorem 3.2 (`main.tex`, lines 460–471) and
the resulting necessity of explicit positivity in Corollary 3.3(2) (`main.tex`, lines 500–535)
via an explicit primitive `4`-state stationary Markov chain factoring onto the full `3`-shift
`FullRel (Fin 3)` via `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 1`.

## Main declarations

- `Dynamics.cmdCounterexampleMatrix`, `Dynamics.cmdCounterexampleProj`: the `4`-state primitive
  stochastic matrix with rows `(1/3, 1/3, 1/3, 0)`, `(4/5, 1/10, 1/10, 0)`, `(1/3, 0, 1/3, 1/3)`,
  `(1/100, 0, 1/100, 98/100)` and `1`-block projection `![0, 1, 2, 1]` onto `FullRel (Fin 3)`.
- `Dynamics.isIrreducible_cmdCounterexampleMatrix`,
  `Dynamics.surjective_oneSidedFactorMap_cmdCounterexample`: `P^2 > 0` (hence primitive and
  irreducible) and surjective factor onto `FullRel (Fin 3)`.
- `Dynamics.cmdCounterexampleDisintegration`,
  `Dynamics.isContinuousDisintegration_cmdCounterexample`: explicit continuous measure
  disintegration (CMD) of `sftMarkovMeasure P p.toMeasure`, putting mass `1` on `3^∞` at `1^∞`.
- `Dynamics.relativeGFunction_cmdCounterexample_zero_constOne_eq_zero`: `g̃(0 · 1^∞) = 0`,
  refuting the Theorem 3.2 claim (`main.tex`, line 418/470) that `g̃ > 0` everywhere.
- `Dynamics.not_isSomeGMeasure_cmdCounterexample`: the factor measure `ν` admits a CMD yet is NOT
  a $g$-measure for any continuous positive $g$-function, refuting Corollary 3.3(2) without a
  positivity hypothesis (`main.tex`, lines 500–535).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

section CounterexampleMatrix

/-- Transition matrix entries for the `4`-state primitive CMD counterexample. -/
@[expose] noncomputable def cmdCounterexampleRaw : Matrix (Fin 4) (Fin 4) ℝ≥0 :=
  ![ ![1 / 3, 1 / 3, 1 / 3, 0],
     ![4 / 5, 1 / 10, 1 / 10, 0],
     ![1 / 3, 0, 1 / 3, 1 / 3],
     ![1 / 100, 0, 1 / 100, 98 / 100] ]

/-- The `4`-state row-stochastic matrix for the Theorem 3.2 / Corollary 3.3(2) counterexample. -/
@[expose] noncomputable def cmdCounterexampleMatrix : _root_.Matrix.rowStochastic ℝ≥0 (Fin 4) :=
  ⟨cmdCounterexampleRaw, mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
    fin_cases i <;> simp [cmdCounterexampleRaw, Fin.sum_univ_four] <;> norm_num⟩⟩

@[simp] lemma cmdCounterexampleMatrix_val :
    cmdCounterexampleMatrix.val = cmdCounterexampleRaw := rfl

/-- Factor symbol map `0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 1` onto `Fin 3`. -/
@[expose] def cmdCounterexampleProj : Fin 4 → Fin 3 := ![0, 1, 2, 1]

lemma cmdCounterexampleProj_mem (a a' : Fin 4)
    (_ : cmdCounterexampleMatrix.val.supportRel a a') :
    FullRel (Fin 3) (cmdCounterexampleProj a) (cmdCounterexampleProj a') := trivial

lemma pow_two_pos_cmdCounterexampleMatrix (i j : Fin 4) :
    0 < (cmdCounterexampleMatrix.val ^ 2) i j := by
  rw [pow_two, Matrix.mul_apply, Fin.sum_univ_four, cmdCounterexampleMatrix_val]
  fin_cases i <;> fin_cases j <;> simp [cmdCounterexampleRaw]

/-- `cmdCounterexampleMatrix` has `P^2 > 0`, hence is primitive and irreducible. -/
theorem isIrreducible_cmdCounterexampleMatrix :
    Papers.arxiv_2101_00608.Matrix.rowStochastic.IsIrreducible cmdCounterexampleMatrix := by
  rw [Papers.arxiv_2101_00608.Matrix.rowStochastic.isIrreducible_iff]
  refine (Matrix.isIrreducible_iff_exists_pow_pos (fun _ _ ↦ NNReal.coe_nonneg _)).mpr
    fun i j ↦ ⟨2, Nat.succ_pos 1, ?_⟩
  have hcast : ((cmdCounterexampleMatrix.val.map (↑· : ℝ≥0 → ℝ)) ^ 2) i j =
      ((cmdCounterexampleMatrix.val ^ 2) i j : ℝ) := by
    rw [pow_two, pow_two, Matrix.mul_apply, Matrix.mul_apply, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.map_apply]
  change 0 < ((cmdCounterexampleMatrix.val.map (↑· : ℝ≥0 → ℝ)) ^ 2) i j
  rw [hcast, NNReal.coe_pos]
  exact pow_two_pos_cmdCounterexampleMatrix i j

end CounterexampleMatrix

section ContinuousLifts

/-- Deterministic lift transition: from state `s : Fin 4` seeing output `b : Fin 3`, pick the
unique `P`-admissible next state in `π⁻¹(b)`. -/
@[expose] def cmdLiftStep : Fin 4 → Fin 3 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 3 | 2, 2 => 2
  | 3, 0 => 0 | 3, 1 => 3 | 3, 2 => 2

private lemma cmdCounterexampleProj_cmdLiftStep (s : Fin 4) (b : Fin 3) :
    cmdCounterexampleProj (cmdLiftStep s b) = b := by
  fin_cases s <;> fin_cases b <;> rfl

private lemma supportRel_cmdLiftStep (s : Fin 4) (b : Fin 3) :
    cmdCounterexampleMatrix.val.supportRel s (cmdLiftStep s b) := by
  rw [Matrix.supportRel_iff, cmdCounterexampleMatrix_val]
  fin_cases s <;> fin_cases b <;> simp [cmdLiftStep, cmdCounterexampleRaw]

private lemma eq_cmdLiftStep_of_supportRel {s a : Fin 4}
    (hsa : cmdCounterexampleMatrix.val.supportRel s a) :
    a = cmdLiftStep s (cmdCounterexampleProj a) := by
  rw [Matrix.supportRel_iff, cmdCounterexampleMatrix_val] at hsa
  fin_cases s <;> fin_cases a <;>
    simp [cmdLiftStep, cmdCounterexampleProj, cmdCounterexampleRaw] at hsa ⊢

private lemma cmdLiftStep_zero_eq (b : Fin 3) (hb : b ≠ 1) :
    cmdLiftStep 1 b = cmdLiftStep 3 b := by
  fin_cases b
  · rfl
  · exact absurd rfl hb
  · rfl

/-- Sequence lift starting from virtual predecessor `s : Fin 4`. -/
def cmdLiftSeq (s : Fin 4) (y : ℕ → Fin 3) : ℕ → Fin 4
  | 0 => cmdLiftStep s (y 0)
  | n + 1 => cmdLiftStep (cmdLiftSeq s y n) (y (n + 1))

private lemma cmdCounterexampleProj_cmdLiftSeq (s : Fin 4) (y : ℕ → Fin 3) (n : ℕ) :
    cmdCounterexampleProj (cmdLiftSeq s y n) = y n := by
  cases n with
  | zero => exact cmdCounterexampleProj_cmdLiftStep s (y 0)
  | succ n => exact cmdCounterexampleProj_cmdLiftStep _ (y (n + 1))

lemma supportRel_cmdLiftSeq (s : Fin 4) (y : ℕ → Fin 3) (n : ℕ) :
    cmdCounterexampleMatrix.val.supportRel (cmdLiftSeq s y n) (cmdLiftSeq s y (n + 1)) :=
  supportRel_cmdLiftStep (cmdLiftSeq s y n) (y (n + 1))

/-- Continuous lift `cmdLift s` into `OneSidedMarkovSpace P.val.supportRel` initialized from
predecessor `s : Fin 4`. For `s = 1` and `s = 3`, these two branches exhaust every fibre `Ω_y`. -/
@[expose] def cmdLift (s : Fin 4) (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel :=
  ⟨cmdLiftSeq s y.1, supportRel_cmdLiftSeq s y.1⟩

/-- Upper fibre branch (`1` along leading run of `1`s). -/
abbrev cmdLift₁ : OneSidedMarkovSpace (FullRel (Fin 3)) →
    OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel := cmdLift 1

/-- Lower fibre branch (`3` along leading run of `1`s). -/
abbrev cmdLift₃ : OneSidedMarkovSpace (FullRel (Fin 3)) →
    OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel := cmdLift 3

lemma cmdLift_mem_fiber (s : Fin 4) (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    cmdLift s y ∈ oneSidedFactorFiber cmdCounterexampleProj cmdCounterexampleProj_mem y :=
  mem_oneSidedFactorFiber_iff.mpr (cmdCounterexampleProj_cmdLiftSeq s y.1)

/-- Surjectivity of the 1-block factor map onto `FullRel (Fin 3)`. -/
theorem surjective_oneSidedFactorMap_cmdCounterexample :
    Function.Surjective (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem) :=
  fun y ↦ ⟨cmdLift₁ y, Subtype.ext (funext fun n ↦ cmdCounterexampleProj_cmdLiftSeq 1 y.1 n)⟩

private lemma continuous_cmdLift (s : Fin 4) : Continuous (cmdLift s) := by
  refine continuous_induced_rng.mpr (continuous_pi fun n ↦ ?_)
  induction n with
  | zero =>
    exact (continuous_of_discreteTopology (f := cmdLiftStep s)).comp
      ((continuous_apply 0).comp continuous_subtype_val)
  | succ n ih =>
    exact (continuous_of_discreteTopology (f := Function.uncurry cmdLiftStep)).comp
      (ih.prodMk ((continuous_apply (n + 1)).comp continuous_subtype_val))

private lemma cmdLift_constOne_zero :
    (cmdLift₃ (constOneSidedFull (1 : Fin 3))).1 0 = 3 := rfl

end ContinuousLifts

section DisintegrationConstruction

/-- Shorthand for `cmdCounterexampleMatrix`. -/
noncomputable abbrev cmdP : _root_.Matrix.rowStochastic ℝ≥0 (Fin 4) := cmdCounterexampleMatrix

/-- Unique stationary PMF of `cmdCounterexampleMatrix`. -/
noncomputable abbrev cmdStationary : PMF (Fin 4) :=
  stationaryPMF cmdP isIrreducible_cmdCounterexampleMatrix

/-- Stationary SFT Markov measure of `cmdCounterexampleMatrix`. -/
noncomputable abbrev cmdMu : Measure (OneSidedMarkovSpace cmdP.val.supportRel) :=
  sftMarkovMeasure cmdP cmdStationary.toMeasure

/-- Factor measure `cmdNu = cmdMu ∘ π⁻¹` on `FullRel (Fin 3)`. -/
noncomputable abbrev cmdNu : Measure (OneSidedMarkovSpace (FullRel (Fin 3))) :=
  cmdMu.map (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem)

private instance instIsProbCmdMu : IsProbabilityMeasure cmdMu := inferInstance

private instance instIsProbCmdNu : IsProbabilityMeasure cmdNu :=
  ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap _ _) .univ, Set.preimage_univ,
    measure_univ]⟩

private noncomputable def cmdConstConfig (c : Fin 4) (hc : c = 1 ∨ c = 3) :
    OneSidedMarkovSpace cmdP.val.supportRel :=
  ⟨fun _ ↦ c, fun _ ↦ by
    rw [Matrix.supportRel_iff, cmdCounterexampleMatrix_val]
    rcases hc with rfl | rfl <;> simp [cmdCounterexampleRaw]⟩

/-- Prefix word `c^{m+1} a` of length `m + 2` in `Fin 4` where `c ∈ {1, 3}` and `a` is the
unique lift of `b ∈ Fin 3`. -/
def cmdPrefixWord (c : Fin 4) (m : ℕ) (b : Fin 3) : Fin (m + 2) → Fin 4 :=
  fun i ↦ if i.1 ≤ m then c else cmdLiftStep c b

/-- Factor prefix word `1^{m+1} b` of length `m + 2` in `Fin 3`. -/
def cmdFactorPrefixWord (m : ℕ) (b : Fin 3) : Fin (m + 2) → Fin 3 :=
  fun i ↦ if i.1 ≤ m then 1 else b

private lemma cmdPrefixWord_isMarkov {c : Fin 4} (hc : c = 1 ∨ c = 3) (m : ℕ) (b : Fin 3) :
    IsMarkovWord cmdP.val.supportRel (cmdPrefixWord c m b) := fun j ↦ by
  by_cases hj : j.1 + 1 ≤ m
  · have hj0 : j.1 ≤ m := Nat.le_of_succ_le hj
    simp only [cmdPrefixWord, Fin.val_castSucc, Fin.val_succ, hj0, hj, ↓reduceIte]
    rcases hc with rfl | rfl <;> rw [Matrix.supportRel_iff, cmdCounterexampleMatrix_val] <;>
      simp [cmdCounterexampleRaw]
  · have hj0 : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    simp only [cmdPrefixWord, Fin.val_castSucc, Fin.val_succ, hj0, hj, ↓reduceIte]
    exact supportRel_cmdLiftStep c b

private lemma cmdPrefixWord_proj {c : Fin 4} (hc : c = 1 ∨ c = 3) (m : ℕ) (b : Fin 3) :
    (fun i : Fin (m + 2) ↦ cmdCounterexampleProj (cmdPrefixWord c m b i)) =
      cmdFactorPrefixWord m b := by
  funext i; dsimp only [cmdPrefixWord, cmdFactorPrefixWord]
  split_ifs
  · rcases hc with rfl | rfl <;> rfl
  · exact cmdCounterexampleProj_cmdLiftStep c b

private lemma preimage_cmdFactorPrefixWord_eq (m : ℕ) {b : Fin 3} (_hb : b ≠ 1) :
    oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
        oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b) =
      oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m b) ∪
        oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b) := by
  ext x; constructor
  · intro hx
    have hxπ : ∀ i : Fin (m + 2), cmdCounterexampleProj (x.1 i.1) = cmdFactorPrefixWord m b i :=
      fun i ↦ by
        have h := mem_oneSidedCylinder_iff.mp hx i
        rw [oneSidedFactorMap_val_apply] at h; exact h
    have hx0 := hxπ 0
    have h0_eq : cmdCounterexampleProj (x.1 0) = 1 := by simpa [cmdFactorPrefixWord] using hx0
    have hc : x.1 0 = 1 ∨ x.1 0 = 3 := by
      generalize hx0_eq : x.1 0 = a at h0_eq ⊢
      fin_cases a <;> simp [cmdCounterexampleProj] at h0_eq <;> simp
    have hrun : ∀ (c : Fin 4), (c = 1 ∨ c = 3) → x.1 0 = c →
        x ∈ oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c m b) := by
      intro c hc0 hx0c
      rw [mem_oneSidedCylinder_iff]; intro i
      have hprefix : ∀ k ≤ m, x.1 k = c := by
        intro k hk; induction k with
        | zero => exact hx0c
        | succ k ih =>
          have hstep := eq_cmdLiftStep_of_supportRel (x.2 k)
          have hpk := hxπ ⟨k + 1, by omega⟩
          simp only [cmdFactorPrefixWord, hk, ↓reduceIte] at hpk
          rw [hstep, ih (Nat.le_of_succ_le hk), hpk]
          rcases hc0 with rfl | rfl <;> rfl
      dsimp only [cmdPrefixWord]
      split_ifs with him
      · exact hprefix i.1 him
      · have hi_eq : i.1 = m + 1 := by omega
        have hstep := eq_cmdLiftStep_of_supportRel (x.2 m)
        have hpm := hxπ ⟨m + 1, lt_add_one (m + 1)⟩
        simp only [cmdFactorPrefixWord, show ¬ m + 1 ≤ m by omega, ↓reduceIte] at hpm
        rw [hi_eq, hstep, hprefix m (le_refl m), hpm]
    rcases hc with h1 | h3
    · exact Or.inl (hrun 1 (Or.inl rfl) h1)
    · exact Or.inr (hrun 3 (Or.inr rfl) h3)
  · rintro (hx | hx) <;> rw [Set.mem_preimage, mem_oneSidedCylinder_iff] <;> intro i <;>
      have hxi := mem_oneSidedCylinder_iff.mp hx i
    · rw [oneSidedFactorMap_val_apply, hxi, ← cmdPrefixWord_proj (Or.inl rfl) m b]
    · rw [oneSidedFactorMap_val_apply, hxi, ← cmdPrefixWord_proj (Or.inr rfl) m b]

private lemma disjoint_cmdPrefixWord (m : ℕ) (b : Fin 3) :
    Disjoint (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m b))
      (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b)) := by
  refine Set.disjoint_left.mpr fun x h1 h3 ↦ ?_
  have h10 := mem_oneSidedCylinder_iff.mp h1 0
  have h30 := mem_oneSidedCylinder_iff.mp h3 0
  simp only [cmdPrefixWord, Fin.val_zero, Nat.zero_le, ↓reduceIte] at h10 h30
  exact absurd (h10.symm.trans h30) (by decide)

private lemma cmdMu_real_cmdPrefixWord {c : Fin 4} (_ : c = 1 ∨ c = 3) (m : ℕ) (b : Fin 3) :
    cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c m b)) =
      (cmdStationary c).toReal * (cmdP.val c c : ℝ) ^ m *
        (cmdP.val c (cmdLiftStep c b) : ℝ) := by
  rw [← Fin.cons_self_tail (cmdPrefixWord c m b), sftMarkovMeasure_real_oneSidedCylinder_cons,
    Fin.cons_self_tail]
  have h0 : cmdPrefixWord c m b 0 = c := by simp [cmdPrefixWord]
  have hp : cmdStationary.toMeasure.real {cmdPrefixWord c m b 0} = (cmdStationary c).toReal := by
    rw [h0, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hp, Fin.prod_univ_succAbove _ (Fin.last m)]
  have hlast : (cmdP.val (cmdPrefixWord c m b (Fin.last m).castSucc)
      (cmdPrefixWord c m b (Fin.last m).succ) : ℝ) = (cmdP.val c (cmdLiftStep c b) : ℝ) := by
    simp [cmdPrefixWord]
  have hrest : ∀ j : Fin m, (cmdP.val (cmdPrefixWord c m b ((Fin.last m).succAbove j).castSucc)
      (cmdPrefixWord c m b ((Fin.last m).succAbove j).succ) : ℝ) = (cmdP.val c c : ℝ) := by
    intro j
    have hj_lt : j.1 < m := j.2
    simp [cmdPrefixWord, hj_lt.le, Nat.succ_le_of_lt hj_lt]
  rw [hlast, Finset.prod_congr rfl (fun j _ ↦ hrest j), Finset.prod_const, Finset.card_fin]
  ring

private lemma cmdNu_real_cmdFactorPrefixWord_eq (m : ℕ) {b : Fin 3} (hb : b ≠ 1) :
    cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m b)) +
        cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b)) := by
  rw [Measure.real, Measure.map_apply (measurable_oneSidedFactorMap _ _)
      (measurableSet_oneSidedCylinder _ _), preimage_cmdFactorPrefixWord_eq m hb,
    measure_union (disjoint_cmdPrefixWord m b) (measurableSet_oneSidedCylinder _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  rfl

private lemma cmdMu_real_cmdPrefixWord_pos {c : Fin 4} (hc : c = 1 ∨ c = 3) (m : ℕ) {b : Fin 3}
    (hb : b ≠ 1) :
    0 < cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c m b)) := by
  rw [cmdMu_real_cmdPrefixWord hc m b]
  have hp := stationaryPMF_toReal_pos cmdP isIrreducible_cmdCounterexampleMatrix c
  have hcc : 0 < (cmdP.val c c : ℝ) := by
    rw [cmdCounterexampleMatrix_val]
    rcases hc with rfl | rfl <;> simp [cmdCounterexampleRaw]
  have hcb : 0 < (cmdP.val c (cmdLiftStep c b) : ℝ) := by
    rw [cmdCounterexampleMatrix_val]
    rcases hc with rfl | rfl <;> fin_cases b <;>
      simp [cmdLiftStep, cmdCounterexampleRaw] at hb ⊢
  positivity

private lemma cmdNu_real_cmdFactorPrefixWord_pos (m : ℕ) {b : Fin 3} (hb : b ≠ 1) :
    0 < cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) := by
  rw [cmdNu_real_cmdFactorPrefixWord_eq m hb]
  exact add_pos (cmdMu_real_cmdPrefixWord_pos (Or.inl rfl) m hb)
    (cmdMu_real_cmdPrefixWord_pos (Or.inr rfl) m hb)

/-- Conditional weight `μ([1^{m+1} b]) / ν([1^{m+1} b])` on the fibre over `1^{m+1} b · ...`. -/
noncomputable def cmdAlphaVal (m : ℕ) (b : Fin 3) : ℝ :=
  cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m b)) /
    cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b))

private lemma cmdAlphaVal_mem_Icc (m : ℕ) (b : Fin 3) : cmdAlphaVal m b ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hb : b = 1
  · subst hb
    rw [cmdAlphaVal]
    refine ⟨div_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
    by_cases h0 : cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m 1)) = 0
    · simp [h0]
    · have hle : cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m 1)) ≤
          cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m 1)) := by
        rw [Measure.real, Measure.real, Measure.map_apply (measurable_oneSidedFactorMap _ _)
            (measurableSet_oneSidedCylinder _ _)]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun x hx ↦ ?_)
        rw [Set.mem_preimage, mem_oneSidedCylinder_iff]; intro i
        have hxi := mem_oneSidedCylinder_iff.mp hx i
        rw [oneSidedFactorMap_val_apply, hxi, ← cmdPrefixWord_proj (Or.inl rfl) m 1]
      exact (div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).mpr hle
  · rw [cmdAlphaVal, cmdNu_real_cmdFactorPrefixWord_eq m hb]
    have h1 := (cmdMu_real_cmdPrefixWord_pos (Or.inl rfl) m hb).le
    have hsum := cmdNu_real_cmdFactorPrefixWord_pos m hb
    rw [cmdNu_real_cmdFactorPrefixWord_eq m hb] at hsum
    refine ⟨div_nonneg h1 hsum.le, (div_le_one hsum).mpr ?_⟩
    linarith [(cmdMu_real_cmdPrefixWord_pos (Or.inr rfl) m hb).le]

private lemma one_sub_cmdAlphaVal (m : ℕ) {b : Fin 3} (hb : b ≠ 1) :
    1 - cmdAlphaVal m b =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b)) /
        cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) := by
  rw [cmdAlphaVal, one_sub_div (cmdNu_real_cmdFactorPrefixWord_pos m hb).ne',
    cmdNu_real_cmdFactorPrefixWord_eq m hb]
  ring

private lemma cmdAlphaVal_le_geom (m : ℕ) {b : Fin 3} (hb : b ≠ 1) :
    cmdAlphaVal m b ≤
      ((cmdStationary 1).toReal * 80 / (cmdStationary 3).toReal) * ((5 : ℝ) / 49) ^ m := by
  have h3_pos := cmdMu_real_cmdPrefixWord_pos (Or.inr rfl) m hb
  have hnu_ge : cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b)) ≤
      cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) := by
    rw [cmdNu_real_cmdFactorPrefixWord_eq m hb]
    linarith [(cmdMu_real_cmdPrefixWord_pos (Or.inl rfl) m hb).le]
  calc cmdAlphaVal m b
      ≤ cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 1 m b)) /
          cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord 3 m b)) :=
        div_le_div_of_nonneg_left (cmdMu_real_cmdPrefixWord_pos (Or.inl rfl) m hb).le
          h3_pos hnu_ge
    _ = ((cmdStationary 1).toReal * ((1 : ℝ) / 10) ^ m * (cmdP.val 1 (cmdLiftStep 1 b) : ℝ)) /
          ((cmdStationary 3).toReal * ((98 : ℝ) / 100) ^ m *
            (cmdP.val 3 (cmdLiftStep 3 b) : ℝ)) := by
        rw [cmdMu_real_cmdPrefixWord (Or.inl rfl) m b, cmdMu_real_cmdPrefixWord (Or.inr rfl) m b]
        have h11 : (cmdP.val 1 1 : ℝ) = 1 / 10 := by
          rw [cmdCounterexampleMatrix_val]; simp [cmdCounterexampleRaw]
        have h33 : (cmdP.val 3 3 : ℝ) = 98 / 100 := by
          rw [cmdCounterexampleMatrix_val]; simp [cmdCounterexampleRaw]
        rw [h11, h33]
    _ ≤ ((cmdStationary 1).toReal * 80 / (cmdStationary 3).toReal) * ((5 : ℝ) / 49) ^ m := by
        have hp3 := stationaryPMF_toReal_pos cmdP isIrreducible_cmdCounterexampleMatrix 3
        have hp1 := stationaryPMF_toReal_pos cmdP isIrreducible_cmdCounterexampleMatrix 1
        have hP1b : (cmdP.val 1 (cmdLiftStep 1 b) : ℝ) ≤ 4 / 5 := by
          rw [cmdCounterexampleMatrix_val]
          fin_cases b
          · simp [cmdLiftStep, cmdCounterexampleRaw]
          · exact absurd rfl hb
          · simp [cmdLiftStep, cmdCounterexampleRaw]; norm_num
        have hP3b : (cmdP.val 3 (cmdLiftStep 3 b) : ℝ) = 1 / 100 := by
          rw [cmdCounterexampleMatrix_val]
          fin_cases b <;> simp [cmdLiftStep, cmdCounterexampleRaw] at hb ⊢
        have h98 : 0 < ((98 : ℝ) / 100) ^ m := by positivity
        have hnum : (cmdStationary 1).toReal * ((1 : ℝ) / 10) ^ m *
            (cmdP.val 1 (cmdLiftStep 1 b) : ℝ) ≤
            (cmdStationary 1).toReal * ((1 : ℝ) / 10) ^ m * (4 / 5) :=
          mul_le_mul_of_nonneg_left hP1b (by positivity)
        have hle := div_le_div_of_nonneg_right hnum
          (mul_pos (mul_pos hp3 h98) (by norm_num : (0 : ℝ) < 1 / 100)).le
        rw [hP3b]
        refine hle.trans_eq ?_
        rw [show ((5 : ℝ) / 49) ^ m = ((1 : ℝ) / 10) ^ m / ((98 : ℝ) / 100) ^ m by
          rw [← div_pow]; congr 1; norm_num]
        field_simp [hp3.ne', h98.ne']
        ring

/-- Weight `α(y) ∈ [0, 1]` assigned to the upper lift `cmdLift₁ y` over `y`. -/
noncomputable def cmdAlpha (y : OneSidedMarkovSpace (FullRel (Fin 3))) : ℝ := by
  classical
  exact if y.1 0 = 1 then
    if h : ∃ k : ℕ, y.1 k ≠ 1 then cmdAlphaVal (Nat.find h - 1) (y.1 (Nat.find h)) else 0
  else 0

private lemma cmdAlpha_mem_Icc (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    cmdAlpha y ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  dsimp only [cmdAlpha]
  split_ifs
  · exact cmdAlphaVal_mem_Icc _ _
  · exact ⟨le_refl 0, zero_le_one⟩
  · exact ⟨le_refl 0, zero_le_one⟩

private lemma cmdAlpha_constOne : cmdAlpha (constOneSidedFull (1 : Fin 3)) = 0 := by
  classical
  simp [cmdAlpha, constOneSidedFull]

private lemma cmdAlpha_eq_of_eqOn {y z : OneSidedMarkovSpace (FullRel (Fin 3))}
    (hy : y.1 0 = 1) (h : ∃ k : ℕ, y.1 k ≠ 1)
    (heq : ∀ k ≤ Nat.find h, z.1 k = y.1 k) : cmdAlpha z = cmdAlpha y := by
  classical
  let m := Nat.find h
  have hz0 : z.1 0 = 1 := (heq 0 (Nat.zero_le m)).trans hy
  have hzm : ∃ k : ℕ, z.1 k ≠ 1 := ⟨m, by rw [heq m (le_refl m)]; exact Nat.find_spec h⟩
  have hm_le : Nat.find hzm ≤ m :=
    Nat.find_min' hzm (by rw [heq m (le_refl m)]; exact Nat.find_spec h)
  have hm_eq : Nat.find hzm = m := le_antisymm hm_le
    (Nat.find_min' h (by rw [← heq (Nat.find hzm) hm_le]; exact Nat.find_spec hzm))
  have hval : z.1 m = y.1 (Nat.find h) := heq m (le_refl m)
  dsimp only [cmdAlpha]
  rw [ite_eq_left hy, ite_eq_left hz0, dite_eq_left h, dite_eq_left hzm, hm_eq, hval]

private lemma cmdAlpha_eq_of_prefix_one {y : OneSidedMarkovSpace (FullRel (Fin 3))} (N : ℕ)
    (hy : ∀ k < N + 1, y.1 k = 1) :
    cmdAlpha y ≤
      ((cmdStationary 1).toReal * 80 / (cmdStationary 3).toReal) * ((5 : ℝ) / 49) ^ N := by
  classical
  by_cases hex : ∃ k : ℕ, y.1 k ≠ 1
  · have hm_ge : N + 1 ≤ Nat.find hex := by
      by_contra! hlt
      exact Nat.find_spec hex (hy (Nat.find hex) hlt)
    have hval : cmdAlpha y = cmdAlphaVal (Nat.find hex - 1) (y.1 (Nat.find hex)) := by
      simp [cmdAlpha, hy 0 (Nat.succ_pos N), dite_eq_left hex]
    rw [hval]
    refine (cmdAlphaVal_le_geom (Nat.find hex - 1) (Nat.find_spec hex)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
        (by positivity))
  · have hzero : cmdAlpha y = 0 := by simp [cmdAlpha, dite_eq_right hex]
    rw [hzero]; positivity

private lemma continuous_cmdAlpha : Continuous cmdAlpha := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy0 : y.1 0 = 1
  · by_cases hex : ∃ k : ℕ, y.1 k ≠ 1
    · let m := Nat.find hex
      let U : Set (OneSidedMarkovSpace (FullRel (Fin 3))) := {z | ∀ k ≤ m, z.1 k = y.1 k}
      have hU_open : IsOpen U := by
        rw [show U = ⋂ k ∈ Finset.range (m + 1),
            (fun z : OneSidedMarkovSpace (FullRel (Fin 3)) ↦ z.1 k) ⁻¹' {y.1 k} by
          ext z; simp [U]]
        exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage
          ((continuous_apply k).comp continuous_subtype_val)
      refine (continuousOn_const.congr fun z hz ↦
        (cmdAlpha_eq_of_eqOn hy0 hex hz).trans rfl).continuousAt (hU_open.mem_nhds fun _ _ ↦ rfl)
    · have hy_eq : cmdAlpha y = 0 := by classical simp [cmdAlpha, dite_eq_right hex]
      rw [ContinuousAt, hy_eq, Metric.tendsto_nhds]
      intro ε hε
      let C : ℝ := (cmdStationary 1).toReal * 80 / (cmdStationary 3).toReal
      have hC_nn : 0 ≤ C := by positivity
      have hpow : Tendsto (fun N : ℕ ↦ C * ((5 : ℝ) / 49) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (5 : ℝ) / 49 < 1)).const_mul C
      obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hpow ε hε).exists
      have hN' : C * ((5 : ℝ) / 49) ^ N < ε := by
        have h_nn : 0 ≤ C * ((5 : ℝ) / 49) ^ N := mul_nonneg hC_nn (by positivity)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg h_nn] at hN
      let U : Set (OneSidedMarkovSpace (FullRel (Fin 3))) := {z | ∀ k < N + 1, z.1 k = 1}
      have hU_open : IsOpen U := by
        rw [show U = ⋂ k ∈ Finset.range (N + 1),
            (fun z : OneSidedMarkovSpace (FullRel (Fin 3)) ↦ z.1 k) ⁻¹' ({1} : Set (Fin 3)) by
          ext z; simp [U]]
        exact isOpen_biInter_finset fun k _ ↦ (isOpen_discrete _).preimage
          ((continuous_apply k).comp continuous_subtype_val)
      have hyU : y ∈ U := fun k _ ↦ by by_contra hne; exact hex ⟨k, hne⟩
      filter_upwards [hU_open.mem_nhds hyU] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (cmdAlpha_mem_Icc z).1]
      exact (cmdAlpha_eq_of_prefix_one N hz).trans_lt hN'
  · let U : Set (OneSidedMarkovSpace (FullRel (Fin 3))) :=
      (fun z : OneSidedMarkovSpace (FullRel (Fin 3)) ↦ z.1 0) ⁻¹' ({1} : Set (Fin 3))ᶜ
    have hU_open : IsOpen U := (isOpen_discrete _).preimage
      ((continuous_apply 0).comp continuous_subtype_val)
    have hzero : ∀ z ∈ U, cmdAlpha z = 0 := fun z hz ↦ by
      classical simp [cmdAlpha, show z.1 0 ≠ 1 from hz]
    exact (continuousOn_const.congr fun z hz ↦ hzero z hz).continuousAt (hU_open.mem_nhds hy0)

/-- The explicit continuous measure disintegration `μ_y` for `cmdMu`. -/
noncomputable def cmdCounterexampleDisintegration (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    Measure (OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel) :=
  ENNReal.ofReal (cmdAlpha y) • Measure.dirac (cmdLift₁ y) +
    ENNReal.ofReal (1 - cmdAlpha y) • Measure.dirac (cmdLift₃ y)

private lemma cmdCounterexampleDisintegration_apply_set
    (y : OneSidedMarkovSpace (FullRel (Fin 3)))
    {s : Set (OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel)} (hs : MeasurableSet s) :
    cmdCounterexampleDisintegration y s =
      ENNReal.ofReal (cmdAlpha y) * s.indicator 1 (cmdLift₁ y) +
        ENNReal.ofReal (1 - cmdAlpha y) * s.indicator 1 (cmdLift₃ y) := by
  simp only [cmdCounterexampleDisintegration, add_apply, smul_apply, Measure.dirac_apply' _ hs,
    smul_eq_mul]

private lemma cmdCounterexampleDisintegration_real_apply_set
    (y : OneSidedMarkovSpace (FullRel (Fin 3)))
    {s : Set (OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel)} (hs : MeasurableSet s) :
    (cmdCounterexampleDisintegration y).real s =
      cmdAlpha y * s.indicator (1 : OneSidedMarkovSpace cmdP.val.supportRel → ℝ) (cmdLift₁ y) +
        (1 - cmdAlpha y) *
          s.indicator (1 : OneSidedMarkovSpace cmdP.val.supportRel → ℝ) (cmdLift₃ y) := by
  have h1_top : s.indicator (1 : OneSidedMarkovSpace cmdP.val.supportRel → ℝ≥0∞) (cmdLift₁ y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_apply_le fun _ ↦ le_rfl)
  have h3_top : s.indicator (1 : OneSidedMarkovSpace cmdP.val.supportRel → ℝ≥0∞) (cmdLift₃ y) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Set.indicator_apply_le fun _ ↦ le_rfl)
  rw [Measure.real, cmdCounterexampleDisintegration_apply_set y hs,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h3_top),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (cmdAlpha_mem_Icc y).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cmdAlpha_mem_Icc y).2)]
  congr 2
  · by_cases h : cmdLift₁ y ∈ s
    · simp only [Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one]
    · simp only [Set.indicator_of_notMem h, ENNReal.toReal_zero]
  · by_cases h : cmdLift₃ y ∈ s
    · simp only [Set.indicator_of_mem h, Pi.one_apply, ENNReal.toReal_one]
    · simp only [Set.indicator_of_notMem h, ENNReal.toReal_zero]

private lemma cmdCounterexampleDisintegration_isProb
    (y : OneSidedMarkovSpace (FullRel (Fin 3))) :
    IsProbabilityMeasure (cmdCounterexampleDisintegration y) := by
  refine ⟨?_⟩
  simp only [cmdCounterexampleDisintegration_apply_set y MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, mul_one,
    ← ENNReal.ofReal_add (cmdAlpha_mem_Icc y).1 (sub_nonneg.mpr (cmdAlpha_mem_Icc y).2)]
  simp

private lemma cmdCounterexampleDisintegration_integral
    (y : OneSidedMarkovSpace (FullRel (Fin 3)))
    {f : OneSidedMarkovSpace cmdCounterexampleMatrix.val.supportRel → ℝ}
    (hf : Continuous f) :
    ∫ x, f x ∂(cmdCounterexampleDisintegration y) =
      cmdAlpha y * f (cmdLift₁ y) + (1 - cmdAlpha y) * f (cmdLift₃ y) := by
  dsimp only [cmdCounterexampleDisintegration]
  have _ : IsProbabilityMeasure (Measure.dirac (cmdLift₁ y)) := inferInstance
  have _ : IsProbabilityMeasure (Measure.dirac (cmdLift₃ y)) := inferInstance
  have hf_int₁ : Integrable f (ENNReal.ofReal (cmdAlpha y) • Measure.dirac (cmdLift₁ y)) :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).smul_measure
      ENNReal.ofReal_ne_top
  have hf_int₃ : Integrable f (ENNReal.ofReal (1 - cmdAlpha y) • Measure.dirac (cmdLift₃ y)) :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).smul_measure
      ENNReal.ofReal_ne_top
  rw [integral_add_measure hf_int₁ hf_int₃, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (cmdAlpha_mem_Icc y).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (cmdAlpha_mem_Icc y).2), smul_eq_mul, smul_eq_mul]

private lemma cmdLift_mem_cylinder_iff_of_ne_one {n : ℕ} {w : Fin (n + 1) → Fin 4}
    (hw : IsMarkovWord cmdP.val.supportRel w) (hw0 : w 0 = 0 ∨ w 0 = 2)
    (y : OneSidedMarkovSpace (FullRel (Fin 3))) (s : Fin 4) :
    cmdLift s y ∈ oneSidedCylinder cmdP.val.supportRel w ↔
      y ∈ oneSidedCylinder (FullRel (Fin 3)) (fun i ↦ cmdCounterexampleProj (w i)) := by
  constructor
  · intro h
    rw [mem_oneSidedCylinder_iff]; intro i
    have hi := mem_oneSidedCylinder_iff.mp h i
    dsimp only [cmdLift] at hi
    rw [← cmdCounterexampleProj_cmdLiftSeq s y.1 i.1, hi]
  · intro h
    rw [mem_oneSidedCylinder_iff]; intro i
    have hi : ∀ j : ℕ, (hj : j < n + 1) → (cmdLift s y).1 j = w ⟨j, hj⟩ := by
      intro j hj; induction j with
      | zero =>
        have hy0 : y.1 0 = cmdCounterexampleProj (w 0) := mem_oneSidedCylinder_iff.mp h 0
        change cmdLiftStep s (y.1 0) = w ⟨0, hj⟩
        rw [hy0]
        rcases hw0 with h0 | h0 <;> rw [show (⟨0, hj⟩ : Fin (n + 1)) = 0 from rfl, h0] <;>
          fin_cases s <;> rfl
      | succ j ih =>
        have hj0 : j < n + 1 := Nat.lt_of_succ_lt hj
        have hj_n : j < n := by omega
        have hyj : y.1 (j + 1) = cmdCounterexampleProj (w ⟨j + 1, hj⟩) :=
          mem_oneSidedCylinder_iff.mp h ⟨j + 1, hj⟩
        change cmdLiftStep ((cmdLift s y).1 j) (y.1 (j + 1)) = w ⟨j + 1, hj⟩
        rw [ih hj0, hyj]
        have hstep := eq_cmdLiftStep_of_supportRel (hw ⟨j, hj_n⟩)
        have hcast : (⟨j, hj_n⟩ : Fin n).castSucc = ⟨j, hj0⟩ := Fin.ext rfl
        have hsucc : (⟨j, hj_n⟩ : Fin n).succ = ⟨j + 1, hj⟩ := Fin.ext rfl
        rw [hcast, hsucc] at hstep
        exact hstep.symm
    exact hi i.1 i.2

private lemma preimage_cylinder_eq_of_ne_one {n : ℕ} {w : Fin (n + 1) → Fin 4}
    (hw : IsMarkovWord cmdP.val.supportRel w) (hw0 : w 0 = 0 ∨ w 0 = 2) :
    oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
        oneSidedCylinder (FullRel (Fin 3)) (fun i ↦ cmdCounterexampleProj (w i)) =
      oneSidedCylinder cmdP.val.supportRel w := by
  ext x; constructor
  · intro hx
    rw [mem_oneSidedCylinder_iff]; intro i
    have hi : ∀ j : ℕ, (hj : j < n + 1) → x.1 j = w ⟨j, hj⟩ := by
      intro j hj; induction j with
      | zero =>
        have hy0 : cmdCounterexampleProj (x.1 0) = cmdCounterexampleProj (w 0) :=
          mem_oneSidedCylinder_iff.mp hx 0
        have h0_fin : (⟨0, hj⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
        rw [h0_fin]
        rcases hw0 with h0 | h0 <;> rw [h0] at hy0 ⊢
        · generalize hx0_eq : x.1 0 = a at hy0 ⊢
          fin_cases a <;> simp [cmdCounterexampleProj] at hy0 ⊢
        · generalize hx0_eq : x.1 0 = a at hy0 ⊢
          fin_cases a <;> simp [cmdCounterexampleProj] at hy0 ⊢
      | succ j ih =>
        have hj0 : j < n + 1 := Nat.lt_of_succ_lt hj
        have hj_n : j < n := by omega
        have hyj : cmdCounterexampleProj (x.1 (j + 1)) = cmdCounterexampleProj (w ⟨j + 1, hj⟩) :=
          mem_oneSidedCylinder_iff.mp hx ⟨j + 1, hj⟩
        have hstep := eq_cmdLiftStep_of_supportRel (hw ⟨j, hj_n⟩)
        have hcast : (⟨j, hj_n⟩ : Fin n).castSucc = ⟨j, hj0⟩ := Fin.ext rfl
        have hsucc : (⟨j, hj_n⟩ : Fin n).succ = ⟨j + 1, hj⟩ := Fin.ext rfl
        rw [hcast, hsucc] at hstep
        rw [eq_cmdLiftStep_of_supportRel (x.2 j), hstep, ih hj0, hyj]
    exact hi i.1 i.2
  · intro hx; rw [Set.mem_preimage, mem_oneSidedCylinder_iff]; intro i
    rw [oneSidedFactorMap_val_apply, mem_oneSidedCylinder_iff.mp hx i]

private lemma cmdMu_constConfig_singleton (c : Fin 4) (hc : c = 1 ∨ c = 3) :
    cmdMu {cmdConstConfig c hc} = 0 := by
  have hle : ∀ n : ℕ, cmdMu.real {cmdConstConfig c hc} ≤ (cmdP.val c c : ℝ) ^ n := fun n ↦ by
    let u : Fin (n + 1) → Fin 4 := fun _ ↦ c
    have hsub : {cmdConstConfig c hc} ⊆ oneSidedCylinder cmdP.val.supportRel u := by
      intro x hx; rw [Set.mem_singleton_iff.mp hx, mem_oneSidedCylinder_iff]; intro _; rfl
    have hm : cmdMu.real {cmdConstConfig c hc} ≤
        cmdMu.real (oneSidedCylinder cmdP.val.supportRel u) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    refine hm.trans ?_
    rw [← Fin.cons_self_tail u, sftMarkovMeasure_real_oneSidedCylinder_cons, Fin.cons_self_tail,
      Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have hprod : (∏ j : Fin n, (cmdP.val (u j.castSucc) (u j.succ) : ℝ)) =
        (cmdP.val c c : ℝ) ^ n := by
      simp [u, Finset.prod_const]
    have hu0 : u 0 = c := rfl
    rw [hu0, hprod]
    have hp_le : (cmdStationary c).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one cmdStationary c)
    nlinarith [pow_nonneg (NNReal.coe_nonneg (cmdP.val c c)) n]
  have hlt1 : (cmdP.val c c : ℝ) < 1 := by
    rw [cmdCounterexampleMatrix_val]
    rcases hc with rfl | rfl <;> simp [cmdCounterexampleRaw] <;> norm_num
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _) hlt1
  have hzero_real : cmdMu.real {cmdConstConfig c hc} = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle))
      measureReal_nonneg
  rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at hzero_real

private lemma cmdNu_constOne_singleton : cmdNu {constOneSidedFull (1 : Fin 3)} = 0 := by
  rw [Measure.map_apply (measurable_oneSidedFactorMap _ _) (measurableSet_singleton _)]
  have hpre : oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
      {constOneSidedFull (1 : Fin 3)} =
      {cmdConstConfig 1 (Or.inl rfl)} ∪ {cmdConstConfig 3 (Or.inr rfl)} := by
    ext x; constructor
    · intro hx
      have hxπ : ∀ n, cmdCounterexampleProj (x.1 n) = 1 := fun n ↦ by
        have h := congrArg (fun y ↦ y.1 n) (Set.mem_preimage.mp hx)
        rw [oneSidedFactorMap_val_apply] at h; exact h
      have h0 : x.1 0 = 1 ∨ x.1 0 = 3 := by
        have h0' := hxπ 0
        generalize hx0_eq : x.1 0 = a at h0' ⊢
        fin_cases a <;> simp [cmdCounterexampleProj] at h0' ⊢
      have hconst : ∀ (c : Fin 4) (hc : c = 1 ∨ c = 3), x.1 0 = c → x = cmdConstConfig c hc := by
        intro c hc hx0
        refine Subtype.ext (funext fun n ↦ ?_)
        induction n with
        | zero => exact hx0
        | succ n ih =>
          rw [eq_cmdLiftStep_of_supportRel (x.2 n), ih, hxπ (n + 1)]
          rcases hc with rfl | rfl <;> rfl
      rcases h0 with h1 | h3
      · exact Or.inl (hconst 1 (Or.inl rfl) h1)
      · exact Or.inr (hconst 3 (Or.inr rfl) h3)
    · rintro (rfl | rfl) <;> refine Subtype.ext (funext fun n ↦ ?_) <;>
        simp [cmdConstConfig, constOneSidedFull, cmdCounterexampleProj]
  rw [hpre, measure_union_null (cmdMu_constConfig_singleton 1 (Or.inl rfl))
    (cmdMu_constConfig_singleton 3 (Or.inr rfl))]

private lemma cmdMu_real_swapPrefix_factor {n : ℕ} {w : Fin (n + 1) → Fin 4}
    (hw : IsMarkovWord cmdP.val.supportRel w) {c d : Fin 4} (hc : c = 1 ∨ c = 3)
    (hd : d = 1 ∨ d = 3) (m : ℕ) (hm : m < n)
    (hm_run : ∀ j : ℕ, (hj : j ≤ m) → w ⟨j, by omega⟩ = c)
    (hm_ne : cmdCounterexampleProj (w ⟨m + 1, by omega⟩) ≠ 1) :
    let b := cmdCounterexampleProj (w ⟨m + 1, by omega⟩)
    let wd : Fin (n + 1) → Fin 4 := fun i ↦ if i.1 ≤ m then d else w i
    cmdMu.real (oneSidedCylinder cmdP.val.supportRel wd) =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord d m b)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.1),
          (cmdP.val (w j.castSucc) (w j.succ) : ℝ) := by
  intro b wd
  rw [← Fin.cons_self_tail wd, sftMarkovMeasure_real_oneSidedCylinder_cons, Fin.cons_self_tail,
    cmdMu_real_cmdPrefixWord hd m b]
  have h0 : wd 0 = d := by simp [wd]
  have hp : cmdStationary.toMeasure.real {wd 0} = (cmdStationary d).toReal := by
    rw [h0, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [hp, ← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun j : Fin n ↦ j.1 ≤ m)]
  have hnot_eq : Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 ≤ m) =
      Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.1) := by
    ext j; simp
  rw [hnot_eq]
  have htail : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.1),
      (cmdP.val (wd j.castSucc) (wd j.succ) : ℝ) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.1),
        (cmdP.val (w j.castSucc) (w j.succ) : ℝ) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj_ge : m + 1 ≤ j.1 := (Finset.mem_filter.mp hj).2
    have h1 : ¬ j.castSucc.1 ≤ m := by simp; omega
    have h2 : ¬ j.succ.1 ≤ m := by simp; omega
    dsimp only [wd]; rw [ite_eq_right h1, ite_eq_right h2]
  rw [htail, ← mul_assoc (cmdStationary d).toReal]
  congr 1
  have hsplit : Finset.univ.filter (fun j : Fin n ↦ j.1 ≤ m) =
      insert ⟨m, hm⟩ (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)) := by
    ext j; simp [Fin.ext_iff]; omega
  have hm_not : ⟨m, hm⟩ ∉ Finset.univ.filter (fun j : Fin n ↦ j.1 < m) := by simp
  rw [hsplit, Finset.prod_insert hm_not]
  have hm_term : (cmdP.val (wd (⟨m, hm⟩ : Fin n).castSucc)
      (wd (⟨m, hm⟩ : Fin n).succ) : ℝ) = (cmdP.val d (cmdLiftStep d b) : ℝ) := by
    have hm_le : (⟨m, hm⟩ : Fin n).castSucc.1 ≤ m := by simp
    have hm_nle : ¬ (⟨m, hm⟩ : Fin n).succ.1 ≤ m := by simp
    have hw_m1 : w (⟨m, hm⟩ : Fin n).succ = cmdLiftStep c b := by
      have heq : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
      have hsucc := eq_cmdLiftStep_of_supportRel (hw ⟨m, hm⟩)
      have hcast : w (⟨m, hm⟩ : Fin n).castSucc = c := hm_run m (le_refl m)
      rw [hcast, heq] at hsucc; exact hsucc
    have hlift_eq : cmdLiftStep d b = cmdLiftStep c b := by
      rcases hd with rfl | rfl <;> rcases hc with rfl | rfl
      · rfl
      · exact cmdLiftStep_zero_eq b hm_ne
      · exact (cmdLiftStep_zero_eq b hm_ne).symm
      · rfl
    dsimp only [wd]; rw [ite_eq_left hm_le, ite_eq_right hm_nle, hw_m1, ← hlift_eq]
  have hlt_eq : Finset.univ.filter (fun j : Fin n ↦ j.1 < m) =
      Finset.univ.map ⟨fun i : Fin m ↦ (⟨i.1, i.2.trans hm⟩ : Fin n),
        fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩,
      fun ⟨i, hi⟩ ↦ by subst hi; exact i.2⟩
  have hlt_card : (Finset.univ.filter (fun j : Fin n ↦ j.1 < m)).card = m := by
    rw [hlt_eq, Finset.card_map, Finset.card_fin]
  have hlt_prod : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
      (cmdP.val (wd j.castSucc) (wd j.succ) : ℝ) = (cmdP.val d d : ℝ) ^ m := by
    have hcongr : ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m),
        (cmdP.val (wd j.castSucc) (wd j.succ) : ℝ) =
        ∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < m), (cmdP.val d d : ℝ) := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj_lt : j.1 < m := (Finset.mem_filter.mp hj).2
      have hj0 : j.castSucc.1 ≤ m := hj_lt.le
      have hj1 : j.succ.1 ≤ m := Nat.succ_le_of_lt hj_lt
      dsimp only [wd]; rw [ite_eq_left hj0, ite_eq_left hj1]
    rw [hcongr, Finset.prod_const, hlt_card]
  rw [hm_term, hlt_prod]
  ring

private lemma cmdBind_real_cylinder_of_nonOne_in {n : ℕ} {w : Fin (n + 1) → Fin 4}
    (hw : IsMarkovWord cmdP.val.supportRel w) {c : Fin 4} (hc : c = 1 ∨ c = 3) (hw0 : w 0 = c)
    (m : ℕ) (hm : m < n) (hm_run : ∀ j : ℕ, (hj : j ≤ m) → w ⟨j, by omega⟩ = c)
    (hm_ne : cmdCounterexampleProj (w ⟨m + 1, by omega⟩) ≠ 1) :
    ∫ y, (cmdCounterexampleDisintegration y).real (oneSidedCylinder cmdP.val.supportRel w) ∂cmdNu =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel w) := by
  let b : Fin 3 := cmdCounterexampleProj (w ⟨m + 1, by omega⟩)
  let v : Fin (n + 1) → Fin 3 := fun i ↦ cmdCounterexampleProj (w i)
  let w₁ : Fin (n + 1) → Fin 4 := fun i ↦ if i.1 ≤ m then 1 else w i
  let w₃ : Fin (n + 1) → Fin 4 := fun i ↦ if i.1 ≤ m then 3 else w i
  let tailProd : ℝ := ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ m + 1 ≤ j.1),
    (cmdP.val (w j.castSucc) (w j.succ) : ℝ)
  have hpre : oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
      oneSidedCylinder (FullRel (Fin 3)) v =
      oneSidedCylinder cmdP.val.supportRel w₁ ∪ oneSidedCylinder cmdP.val.supportRel w₃ := by
    ext x; constructor
    · intro hx
      have hxπ : ∀ i : Fin (n + 1), cmdCounterexampleProj (x.1 i.1) = v i := fun i ↦ by
        have h := mem_oneSidedCylinder_iff.mp hx i
        rw [oneSidedFactorMap_val_apply] at h; exact h
      have h0 : x.1 0 = 1 ∨ x.1 0 = 3 := by
        have hv0 : v 0 = 1 := by
          dsimp only [v]; rw [hw0]; rcases hc with rfl | rfl <;> rfl
        have hx0 : cmdCounterexampleProj (x.1 0) = 1 := by
          simpa [hv0] using hxπ 0
        generalize hx0_eq : x.1 0 = a at hx0 ⊢
        fin_cases a
        · exact absurd hx0 (by decide)
        · exact Or.inl rfl
        · exact absurd hx0 (by decide)
        · exact Or.inr rfl
      have hmem : ∀ d : Fin 4, (d = 1 ∨ d = 3) → x.1 0 = d →
          x ∈ oneSidedCylinder cmdP.val.supportRel (fun i ↦ if i.1 ≤ m then d else w i) := by
        intro d hd hxd
        rw [mem_oneSidedCylinder_iff]; intro i
        have hi : ∀ j : ℕ, (hj : j < n + 1) →
            x.1 j = (if j ≤ m then d else w ⟨j, hj⟩) := by
          intro j hj; induction j with
          | zero => simp [hxd]
          | succ j ih =>
            have hj0 : j < n + 1 := Nat.lt_of_succ_lt hj
            have hstep_x := eq_cmdLiftStep_of_supportRel (x.2 j)
            have hxj := hxπ ⟨j + 1, hj⟩
            dsimp only [v] at hxj
            rw [hstep_x, ih hj0, hxj]
            by_cases hj1 : j + 1 ≤ m
            · have hjm : j ≤ m := Nat.le_of_succ_le hj1
              have hwm_proj : cmdCounterexampleProj (w ⟨j + 1, hj⟩) = 1 := by
                rw [hm_run (j + 1) hj1]; rcases hc with rfl | rfl <;> rfl
              simp only [hjm, hj1, ↓reduceIte, hwm_proj]
              rcases hd with rfl | rfl <;> rfl
            · by_cases hjm : j ≤ m
              · have hj_eq : j = m := by omega
                simp only [hjm, hj1, ↓reduceIte]
                have hwm_eq : (⟨j + 1, hj⟩ : Fin (n + 1)) = (⟨m, hm⟩ : Fin n).succ :=
                  Fin.ext (by simp [hj_eq])
                rw [hwm_eq]
                have hw_m1 := eq_cmdLiftStep_of_supportRel (hw ⟨m, hm⟩)
                have hcast : w (⟨m, hm⟩ : Fin n).castSucc = c := hm_run m (le_refl m)
                rw [hcast] at hw_m1
                have hlift_eq : cmdLiftStep d (cmdCounterexampleProj (w (⟨m, hm⟩ : Fin n).succ)) =
                    cmdLiftStep c (cmdCounterexampleProj (w (⟨m, hm⟩ : Fin n).succ)) := by
                  have hne' : cmdCounterexampleProj (w (⟨m, hm⟩ : Fin n).succ) ≠ 1 := by
                    simpa [Fin.ext_iff] using hm_ne
                  rcases hd with rfl | rfl <;> rcases hc with rfl | rfl
                  · rfl
                  · exact cmdLiftStep_zero_eq _ hne'
                  · exact (cmdLiftStep_zero_eq _ hne').symm
                  · rfl
                rw [hlift_eq, ← hw_m1]
              · simp only [hjm, hj1, ↓reduceIte]
                have hstep_w := eq_cmdLiftStep_of_supportRel (hw ⟨j, by omega⟩)
                have hcast' : (⟨j, by omega⟩ : Fin n).castSucc = ⟨j, hj0⟩ := Fin.ext rfl
                have hsucc' : (⟨j, by omega⟩ : Fin n).succ = ⟨j + 1, hj⟩ := Fin.ext rfl
                rw [hcast', hsucc'] at hstep_w
                exact hstep_w.symm
        exact hi i.1 i.2
      rcases h0 with h1 | h3
      · exact Or.inl (hmem 1 (Or.inl rfl) h1)
      · exact Or.inr (hmem 3 (Or.inr rfl) h3)
    · rintro (hx | hx)
      · rw [Set.mem_preimage, mem_oneSidedCylinder_iff]; intro i
        have hxi := mem_oneSidedCylinder_iff.mp hx i
        simp only [oneSidedFactorMap_val_apply, hxi]
        by_cases him : i.1 ≤ m
        · dsimp only [w₁, v]; rw [ite_eq_left him, show w i = c from by
            simpa [Fin.ext_iff] using hm_run i.1 him]
          rcases hc with rfl | rfl <;> rfl
        · dsimp only [w₁, v]; rw [ite_eq_right him]
      · rw [Set.mem_preimage, mem_oneSidedCylinder_iff]; intro i
        have hxi := mem_oneSidedCylinder_iff.mp hx i
        simp only [oneSidedFactorMap_val_apply, hxi]
        by_cases him : i.1 ≤ m
        · dsimp only [w₃, v]; rw [ite_eq_left him, show w i = c from by
            simpa [Fin.ext_iff] using hm_run i.1 him]
          rcases hc with rfl | rfl <;> rfl
        · dsimp only [w₃, v]; rw [ite_eq_right him]
  have hdisj : Disjoint (oneSidedCylinder cmdP.val.supportRel w₁)
      (oneSidedCylinder cmdP.val.supportRel w₃) := Set.disjoint_left.mpr fun x h1 h3 ↦ by
    have h10 := mem_oneSidedCylinder_iff.mp h1 0
    have h30 := mem_oneSidedCylinder_iff.mp h3 0
    simp only [w₁, w₃, Fin.val_zero, Nat.zero_le, ↓reduceIte] at h10 h30
    exact absurd (h10.symm.trans h30) (by decide)
  have hnu_v : cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) v) =
      cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) * tailProd := by
    rw [Measure.real, Measure.map_apply (measurable_oneSidedFactorMap _ _)
        (measurableSet_oneSidedCylinder _ _), hpre,
      measure_union hdisj (measurableSet_oneSidedCylinder _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change cmdMu.real (oneSidedCylinder cmdP.val.supportRel w₁) +
        cmdMu.real (oneSidedCylinder cmdP.val.supportRel w₃) = _
    rw [cmdMu_real_swapPrefix_factor hw hc (Or.inl rfl) m hm hm_run hm_ne,
      cmdMu_real_swapPrefix_factor hw hc (Or.inr rfl) m hm hm_run hm_ne, ← add_mul,
      cmdNu_real_cmdFactorPrefixWord_eq m hm_ne]
  have hw_eq_swap : w = fun i : Fin (n + 1) ↦ if i.1 ≤ m then c else w i := by
    funext i; split_ifs with him
    · exact (congrArg w (Fin.ext rfl)).trans (hm_run i.1 him)
    · rfl
  have hmu_w : cmdMu.real (oneSidedCylinder cmdP.val.supportRel w) =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c m b)) * tailProd := by
    conv_lhs => rw [hw_eq_swap]
    exact cmdMu_real_swapPrefix_factor hw hc hc m hm hm_run hm_ne
  have hintegrand : ∀ y : OneSidedMarkovSpace (FullRel (Fin 3)),
      (cmdCounterexampleDisintegration y).real (oneSidedCylinder cmdP.val.supportRel w) =
        (oneSidedCylinder (FullRel (Fin 3)) v).indicator
          (fun _ ↦ if c = 1 then cmdAlphaVal m b else 1 - cmdAlphaVal m b) y := fun y ↦ by
    rw [cmdCounterexampleDisintegration_real_apply_set y (measurableSet_oneSidedCylinder _ _)]
    by_cases hyv : y ∈ oneSidedCylinder (FullRel (Fin 3)) v
    · rw [Set.indicator_of_mem hyv]
      have hy0 : y.1 0 = 1 := by
        have h := mem_oneSidedCylinder_iff.mp hyv 0
        dsimp only [v] at h; rw [hw0] at h; rcases hc with rfl | rfl <;> exact h
      have hy_run : ∀ j ≤ m, y.1 j = 1 := fun j hj ↦ by
        have h := mem_oneSidedCylinder_iff.mp hyv ⟨j, by omega⟩
        dsimp only [v] at h; rw [hm_run j hj] at h; rcases hc with rfl | rfl <;> exact h
      have hy_m1 : y.1 (m + 1) = b := mem_oneSidedCylinder_iff.mp hyv ⟨m + 1, by omega⟩
      have hex : ∃ k : ℕ, y.1 k ≠ 1 := ⟨m + 1, by rwa [hy_m1]⟩
      have hfind : Nat.find hex = m + 1 := le_antisymm
        (Nat.find_min' hex (by rwa [hy_m1]))
        (by by_contra! hlt; exact Nat.find_spec hex (hy_run _ (Nat.lt_succ_iff.mp hlt)))
      have halpha : cmdAlpha y = cmdAlphaVal m b := by
        classical simp [cmdAlpha, hy0, dite_eq_left hex, hfind, hy_m1]
      have hlift_mem : ∀ d : Fin 4, (d = 1 ∨ d = 3) →
          cmdLift d y ∈ oneSidedCylinder cmdP.val.supportRel (fun i ↦ if i.1 ≤ m then d else w i) :=
        fun d hd ↦ by
          rw [mem_oneSidedCylinder_iff]; intro i
          have hi : ∀ j : ℕ, (hj : j < n + 1) →
              (cmdLift d y).1 j = if j ≤ m then d else w ⟨j, hj⟩ := by
            intro j hj; induction j with
            | zero =>
              simp only [Nat.zero_le, ↓reduceIte]; change cmdLiftStep d (y.1 0) = d
              rw [hy0]; rcases hd with rfl | rfl <;> rfl
            | succ j ih =>
              have hj0 : j < n + 1 := Nat.lt_of_succ_lt hj
              have hyj : y.1 (j + 1) = cmdCounterexampleProj (w ⟨j + 1, hj⟩) :=
                mem_oneSidedCylinder_iff.mp hyv ⟨j + 1, hj⟩
              change cmdLiftStep ((cmdLift d y).1 j) (y.1 (j + 1)) =
                if j + 1 ≤ m then d else w ⟨j + 1, hj⟩
              rw [ih hj0, hyj]
              by_cases hj1 : j + 1 ≤ m
              · have hjm : j ≤ m := Nat.le_of_succ_le hj1
                have hwm_proj : cmdCounterexampleProj (w ⟨j + 1, hj⟩) = 1 := by
                  rw [hm_run (j + 1) hj1]; rcases hc with rfl | rfl <;> rfl
                simp only [hjm, hj1, ↓reduceIte, hwm_proj]
                rcases hd with rfl | rfl <;> rfl
              · by_cases hjm : j ≤ m
                · have hj_eq : j = m := by omega
                  simp only [hjm, hj1, ↓reduceIte]
                  have hwm_eq : (⟨j + 1, hj⟩ : Fin (n + 1)) = ⟨m + 1, by omega⟩ :=
                    Fin.ext (by simp [hj_eq])
                  rw [hwm_eq]
                  have hw_m1 := eq_cmdLiftStep_of_supportRel (hw ⟨m, hm⟩)
                  have hcast' : (⟨m, hm⟩ : Fin n).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
                  have hsucc' : (⟨m, hm⟩ : Fin n).succ = ⟨m + 1, by omega⟩ := Fin.ext rfl
                  rw [hcast', hsucc', hm_run m (le_refl m)] at hw_m1
                  conv_rhs => rw [hw_m1]
                  rcases hd with rfl | rfl <;> rcases hc with rfl | rfl
                  · rfl
                  · exact cmdLiftStep_zero_eq _ hm_ne
                  · exact (cmdLiftStep_zero_eq _ hm_ne).symm
                  · rfl
                · simp only [hjm, hj1, ↓reduceIte]
                  have hj_n : j < n := by omega
                  have hw_j := eq_cmdLiftStep_of_supportRel (hw ⟨j, hj_n⟩)
                  have hcast' : (⟨j, hj_n⟩ : Fin n).castSucc = ⟨j, hj0⟩ := Fin.ext rfl
                  have hsucc' : (⟨j, hj_n⟩ : Fin n).succ = ⟨j + 1, hj⟩ := Fin.ext rfl
                  rw [hcast', hsucc'] at hw_j
                  exact hw_j.symm
          exact hi i.1 i.2
      rw [halpha]
      rcases hc with rfl | rfl
      · have h1 : cmdLift₁ y ∈ oneSidedCylinder cmdP.val.supportRel w := by
          rw [hw_eq_swap]; exact hlift_mem 1 (Or.inl rfl)
        have h3 : cmdLift₃ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦ by
          have h0' := mem_oneSidedCylinder_iff.mp h 0
          rw [hw0] at h0'
          dsimp only [Fin.val_zero, cmdLift, cmdLiftSeq] at h0'
          have hneq : ∀ b' : Fin 3, cmdLiftStep 3 b' ≠ 1 := by decide
          exact hneq (y.1 0) h0'
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h3, Pi.one_apply, mul_one,
          mul_zero, add_zero, ↓reduceIte]
      · have h1 : cmdLift₁ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦ by
          have h0' := mem_oneSidedCylinder_iff.mp h 0
          rw [hw0] at h0'
          dsimp only [Fin.val_zero, cmdLift, cmdLiftSeq] at h0'
          have hneq : ∀ b' : Fin 3, cmdLiftStep 1 b' ≠ 3 := by decide
          exact hneq (y.1 0) h0'
        have h3 : cmdLift₃ y ∈ oneSidedCylinder cmdP.val.supportRel w := by
          rw [hw_eq_swap]; exact hlift_mem 3 (Or.inr rfl)
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h3, Pi.one_apply, mul_zero,
          zero_add, mul_one, show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte]
    · rw [Set.indicator_of_notMem hyv]
      have hnot₁ : cmdLift₁ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦ hyv (by
        rw [mem_oneSidedCylinder_iff]; intro i
        have hπ : (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem
            (cmdLift₁ y)).1 i.1 = y.1 i.1 := cmdCounterexampleProj_cmdLiftSeq 1 y.1 i.1
        rw [oneSidedFactorMap_val_apply] at hπ
        rw [← hπ]; exact congrArg cmdCounterexampleProj (mem_oneSidedCylinder_iff.mp h i))
      have hnot₃ : cmdLift₃ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦ hyv (by
        rw [mem_oneSidedCylinder_iff]; intro i
        have hπ : (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem
            (cmdLift₃ y)).1 i.1 = y.1 i.1 := cmdCounterexampleProj_cmdLiftSeq 3 y.1 i.1
        rw [oneSidedFactorMap_val_apply] at hπ
        rw [← hπ]; exact congrArg cmdCounterexampleProj (mem_oneSidedCylinder_iff.mp h i))
      simp only [Set.indicator_of_notMem hnot₁, Set.indicator_of_notMem hnot₃, mul_zero, add_zero]
  simp_rw [hintegrand]
  rw [integral_indicator (measurableSet_oneSidedCylinder _ _), setIntegral_const, smul_eq_mul,
    hnu_v]
  have hratio : (if c = 1 then cmdAlphaVal m b else 1 - cmdAlphaVal m b) =
      cmdMu.real (oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c m b)) /
        cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) := by
    rcases hc with rfl | rfl
    · simp [cmdAlphaVal]
    · rw [ite_eq_right (by decide), one_sub_cmdAlphaVal m hm_ne]
  rw [hratio, mul_comm (cmdNu.real (oneSidedCylinder (FullRel (Fin 3)) (cmdFactorPrefixWord m b)) *
      tailProd),
    ← mul_assoc, div_mul_cancel₀ _ (cmdNu_real_cmdFactorPrefixWord_pos m hm_ne).ne', hmu_w]

private lemma cmdBind_cylinder_const {n : ℕ} {c : Fin 4} (hc : c = 1 ∨ c = 3)
    (κ : Kernel (OneSidedMarkovSpace (FullRel (Fin 3)))
      (OneSidedMarkovSpace cmdP.val.supportRel))
    (hκ : ∀ y, κ y = cmdCounterexampleDisintegration y)
    (hbind_apply : ∀ {s : Set (OneSidedMarkovSpace cmdP.val.supportRel)}, MeasurableSet s →
      (cmdNu.bind κ).real s = ∫ y, (cmdCounterexampleDisintegration y).real s ∂cmdNu) :
    (cmdNu.bind κ) (oneSidedCylinder cmdP.val.supportRel (fun _ : Fin (n + 1) ↦ c)) =
      cmdMu (oneSidedCylinder cmdP.val.supportRel (fun _ : Fin (n + 1) ↦ c)) := by
  let μbind := cmdNu.bind κ
  let S := oneSidedCylinder cmdP.val.supportRel (fun _ : Fin (n + 1) ↦ c)
  let C : ℕ × Fin 2 → Set (OneSidedMarkovSpace cmdP.val.supportRel) := fun p ↦
    oneSidedCylinder cmdP.val.supportRel (cmdPrefixWord c (n + p.1) (if p.2 = 0 then 0 else 2))
  have hpart : S = {cmdConstConfig c hc} ∪ ⋃ p : ℕ × Fin 2, C p := by
    ext x; constructor
    · intro hx
      by_cases hconst : x = cmdConstConfig c hc
      · exact Or.inl hconst
      · right
        have hex' : ∃ j : ℕ, x.1 j ≠ c := by
          by_contra! hall; exact hconst (Subtype.ext (funext hall))
        let j := Nat.find hex'
        have hj_ge : n + 1 ≤ j := by
          by_contra! hlt
          exact Nat.find_spec hex' (mem_oneSidedCylinder_iff.mp hx ⟨j, hlt⟩)
        let k := j - (n + 1)
        have hx_prev : x.1 (j - 1) = c := by
          by_contra hne; exact absurd (Nat.find_min' hex' hne) (by omega)
        have hx_step := eq_cmdLiftStep_of_supportRel (x.2 (j - 1))
        rw [show (j - 1) + 1 = j by omega, hx_prev] at hx_step
        have hproj_ne : cmdCounterexampleProj (x.1 j) ≠ 1 := by
          intro h1'
          exact Nat.find_spec hex' (by rw [hx_step, h1']; rcases hc with rfl | rfl <;> rfl)
        let i₂ : Fin 2 := if cmdCounterexampleProj (x.1 j) = 0 then 0 else 1
        refine Set.mem_iUnion.mpr ⟨(k, i₂), mem_oneSidedCylinder_iff.mpr fun t ↦ ?_⟩
        dsimp only [C, cmdPrefixWord]
        by_cases htn : t.1 ≤ n + k
        · rw [ite_eq_left htn]
          have ht_lt : t.1 < j := by omega
          by_contra hne; exact absurd (Nat.find_min' hex' hne) (not_le_of_gt ht_lt)
        · rw [ite_eq_right htn]
          have ht_eq : t.1 = j := by omega
          rw [ht_eq, hx_step]
          have hb_cases : cmdCounterexampleProj (x.1 j) = 0 ∨
              cmdCounterexampleProj (x.1 j) = 2 := by
            generalize hq : cmdCounterexampleProj (x.1 j) = q at hproj_ne ⊢
            fin_cases q
            · exact Or.inl rfl
            · exact absurd rfl hproj_ne
            · exact Or.inr rfl
          rcases hb_cases with hb0 | hb2
          · have hi0 : i₂ = 0 := by simp [i₂, hb0]
            rw [hb0, hi0]; rfl
          · have hi1 : i₂ = 1 := by simp [i₂, hb2]
            rw [hb2, hi1]; rfl
    · rintro (rfl | hx)
      · rw [mem_oneSidedCylinder_iff]; intro _; rfl
      · obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx
        rw [mem_oneSidedCylinder_iff]; intro t
        have hpt := mem_oneSidedCylinder_iff.mp hp ⟨t.1, by omega⟩
        have htle : t.1 ≤ n + p.1 := by omega
        simpa [C, cmdPrefixWord, htle] using hpt
  have hdisj_C : Pairwise (Disjoint on C) := fun p₁ p₂ hne ↦ by
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
    by_cases hlen : p₁.1 = p₂.1
    · obtain ⟨p1_1, p1_2⟩ := p₁
      obtain ⟨p2_1, p2_2⟩ := p₂
      dsimp only at hlen
      subst hlen
      have hlast1 := mem_oneSidedCylinder_iff.mp hx₁ (Fin.last (n + p1_1 + 1))
      have hlast2 := mem_oneSidedCylinder_iff.mp hx₂ (Fin.last (n + p1_1 + 1))
      dsimp only [C, cmdPrefixWord] at hlast1 hlast2
      simp only [Fin.val_last] at hlast1 hlast2
      rw [ite_eq_right (by omega)] at hlast1 hlast2
      have hlift := hlast1.symm.trans hlast2
      have hp2 : p1_2 = p2_2 := by
        by_contra hne_p
        have hne_lift : ∀ a b' : Fin 2, a ≠ b' →
            cmdLiftStep c (if a = 0 then 0 else 2) ≠ cmdLiftStep c (if b' = 0 then 0 else 2) := by
          intro a b' hab
          fin_cases a <;> fin_cases b' <;> rcases hc with rfl | rfl <;>
            first | exact absurd rfl hab | decide
        exact hne_lift p1_2 p2_2 hne_p hlift
      exact Prod.ext rfl hp2
    · have hlt_aux : ∀ (q₁ q₂ : ℕ × Fin 2), q₁.1 < q₂.1 →
          x ∈ C q₁ → x ∈ C q₂ → False := fun q₁ q₂ hlt hq₁ hq₂ ↦ by
        have h1 := mem_oneSidedCylinder_iff.mp hq₁ (Fin.last (n + q₁.1 + 1))
        have h2 := mem_oneSidedCylinder_iff.mp hq₂ ⟨n + q₁.1 + 1, by omega⟩
        dsimp only [C, cmdPrefixWord] at h1 h2
        simp only [Fin.val_last] at h1
        rw [ite_eq_right (by omega)] at h1
        rw [ite_eq_left (by omega)] at h2
        have hne_c : cmdLiftStep c (if q₁.2 = 0 then 0 else 2) ≠ c := by
          generalize hq_eq : q₁.2 = q
          rcases hc with rfl | rfl <;> fin_cases q <;> decide
        exact absurd (h1.symm.trans h2) hne_c
      rcases lt_or_gt_of_ne hlen with hlt | hgt
      · exact False.elim (hlt_aux p₁ p₂ hlt hx₁ hx₂)
      · exact False.elim (hlt_aux p₂ p₁ hgt hx₂ hx₁)
  have hdisj_sing : Disjoint {cmdConstConfig c hc} (⋃ p : ℕ × Fin 2, C p) := by
    refine Set.disjoint_left.mpr fun x hsing hU ↦ ?_
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hU
    have hx_eq := Set.mem_singleton_iff.mp hsing
    have hlast := mem_oneSidedCylinder_iff.mp hp (Fin.last (n + p.1 + 1))
    rw [hx_eq] at hlast
    dsimp only [cmdConstConfig, C, cmdPrefixWord] at hlast
    simp only [Fin.val_last] at hlast
    rw [ite_eq_right (by omega)] at hlast
    have hne_c : c ≠ cmdLiftStep c (if p.2 = 0 then 0 else 2) := by
      generalize hp_eq : p.2 = q
      rcases hc with rfl | rfl <;> fin_cases q <;> decide
    exact hne_c hlast
  have _ : IsProbabilityMeasure μbind := by
    refine ⟨?_⟩
    rw [Measure.bind_apply .univ κ.aemeasurable]
    simp_rw [hκ, show ∀ y, cmdCounterexampleDisintegration y Set.univ = 1 from
      fun y ↦ by have _ := cmdCounterexampleDisintegration_isProb y; exact measure_univ]
    rw [lintegral_one, measure_univ]
  have hC_eq : ∀ p : ℕ × Fin 2, μbind (C p) = cmdMu (C p) := fun p ↦ by
    have hreal : μbind.real (C p) = cmdMu.real (C p) := by
      rw [hbind_apply (measurableSet_oneSidedCylinder _ _)]
      have hb_ne : (if p.2 = 0 then (0 : Fin 3) else 2) ≠ 1 := by split_ifs <;> decide
      exact cmdBind_real_cylinder_of_nonOne_in (cmdPrefixWord_isMarkov hc (n + p.1) _) hc
        (by simp [cmdPrefixWord]) (n + p.1) (lt_add_one _) (fun j hj ↦ by simp [cmdPrefixWord, hj])
        (by simp [cmdPrefixWord, cmdCounterexampleProj_cmdLiftStep, hb_ne])
    rwa [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  have hbind_sing : μbind {cmdConstConfig c hc} = 0 := by
    have hsub : {cmdConstConfig c hc} ⊆
        oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
          {constOneSidedFull (1 : Fin 3)} := by
      intro x hx; rw [Set.mem_singleton_iff.mp hx]
      refine Subtype.ext (funext fun k ↦ ?_)
      simp only [oneSidedFactorMap_val_apply, cmdConstConfig, constOneSidedFull]
      rcases hc with rfl | rfl <;> rfl
    have hmap_pre : μbind (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
        {constOneSidedFull (1 : Fin 3)}) = 0 := by
      rw [Measure.bind_apply (measurableSet_singleton _ |>.preimage
        (measurable_oneSidedFactorMap _ _)) κ.aemeasurable]
      have hcongr : (fun y ↦ κ y (oneSidedFactorMap cmdCounterexampleProj
          cmdCounterexampleProj_mem ⁻¹' {constOneSidedFull (1 : Fin 3)})) =
          ({constOneSidedFull (1 : Fin 3)} : Set _).indicator 1 := funext fun y ↦ by
        rw [hκ y]
        by_cases hy : y = constOneSidedFull (1 : Fin 3)
        · rw [Set.indicator_of_mem hy, Pi.one_apply]
          have hsub_fib : oneSidedFactorFiber cmdCounterexampleProj
              cmdCounterexampleProj_mem y ⊆
              oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem ⁻¹'
                {constOneSidedFull (1 : Fin 3)} := fun x hx ↦ by
            rw [oneSidedFactorFiber_def, hy] at hx; exact hx
          have h1' : cmdCounterexampleDisintegration y (oneSidedFactorFiber cmdCounterexampleProj
              cmdCounterexampleProj_mem y) = 1 := by
            simp only [cmdCounterexampleDisintegration_apply_set y
                (measurableSet_oneSidedFactorFiber _ _ _),
              Set.indicator_of_mem (cmdLift_mem_fiber 1 y),
              Set.indicator_of_mem (cmdLift_mem_fiber 3 y), Pi.one_apply, mul_one,
              ← ENNReal.ofReal_add (cmdAlpha_mem_Icc y).1 (sub_nonneg.mpr (cmdAlpha_mem_Icc y).2)]
            simp
          exact le_antisymm
            (by have _ := cmdCounterexampleDisintegration_isProb y; exact prob_le_one)
            (h1' ▸ measure_mono hsub_fib)
        · rw [Set.indicator_of_notMem hy]
          have h1' : cmdLift₁ y ∉ oneSidedFactorMap cmdCounterexampleProj
              cmdCounterexampleProj_mem ⁻¹' {constOneSidedFull (1 : Fin 3)} := fun h ↦
            hy (by simpa [oneSidedFactorFiber_def] using (cmdLift_mem_fiber 1 y).symm.trans h)
          have h3' : cmdLift₃ y ∉ oneSidedFactorMap cmdCounterexampleProj
              cmdCounterexampleProj_mem ⁻¹' {constOneSidedFull (1 : Fin 3)} := fun h ↦
            hy (by simpa [oneSidedFactorFiber_def] using (cmdLift_mem_fiber 3 y).symm.trans h)
          rw [cmdCounterexampleDisintegration_apply_set y ((measurableSet_singleton _).preimage
            (measurable_oneSidedFactorMap _ _))]
          simp only [Set.indicator_of_notMem h1', Set.indicator_of_notMem h3', mul_zero, add_zero]
      rw [hcongr, lintegral_indicator_one (measurableSet_singleton _), cmdNu_constOne_singleton]
    exact measure_mono_null hsub hmap_pre
  have hmeas_C : ∀ p : ℕ × Fin 2, MeasurableSet (C p) := fun _ ↦
    measurableSet_oneSidedCylinder _ _
  calc μbind S
      = μbind {cmdConstConfig c hc} + μbind (⋃ p : ℕ × Fin 2, C p) := by
          rw [hpart, measure_union hdisj_sing (MeasurableSet.iUnion hmeas_C)]
    _ = ∑' p : ℕ × Fin 2, μbind (C p) := by
          rw [hbind_sing, zero_add, measure_iUnion hdisj_C hmeas_C]
    _ = ∑' p : ℕ × Fin 2, cmdMu (C p) := by simp_rw [hC_eq]
    _ = cmdMu {cmdConstConfig c hc} + cmdMu (⋃ p : ℕ × Fin 2, C p) := by
          rw [cmdMu_constConfig_singleton c hc, zero_add, measure_iUnion hdisj_C hmeas_C]
    _ = cmdMu S := by rw [hpart, measure_union hdisj_sing (MeasurableSet.iUnion hmeas_C)]

private lemma cmdCounterexampleDisintegration_isFiberDisintegration :
    IsFiberDisintegration cmdCounterexampleProj cmdCounterexampleProj_mem
      cmdMu cmdCounterexampleDisintegration := by
  have _ : ∀ y, IsProbabilityMeasure (cmdCounterexampleDisintegration y) :=
    cmdCounterexampleDisintegration_isProb
  have hmeas : ∀ s : Set (OneSidedMarkovSpace cmdP.val.supportRel), MeasurableSet s →
      Measurable fun y ↦ cmdCounterexampleDisintegration y s := by
    intro s hs
    rw [show (fun y ↦ cmdCounterexampleDisintegration y s) = fun y ↦
        ENNReal.ofReal (cmdAlpha y) * s.indicator 1 (cmdLift₁ y) +
          ENNReal.ofReal (1 - cmdAlpha y) * s.indicator 1 (cmdLift₃ y) from
      funext fun y ↦ cmdCounterexampleDisintegration_apply_set y hs]
    exact ((ENNReal.measurable_ofReal.comp continuous_cmdAlpha.measurable).mul
        ((measurable_const.indicator hs).comp (continuous_cmdLift 1).measurable)).add
      ((ENNReal.measurable_ofReal.comp (continuous_const.sub continuous_cmdAlpha).measurable).mul
        ((measurable_const.indicator hs).comp (continuous_cmdLift 3).measurable))
  let κ : Kernel (OneSidedMarkovSpace (FullRel (Fin 3)))
      (OneSidedMarkovSpace cmdP.val.supportRel) :=
    ⟨cmdCounterexampleDisintegration, Measure.measurable_of_measurable_coe _ hmeas⟩
  have _ : IsMarkovKernel κ := ⟨cmdCounterexampleDisintegration_isProb⟩
  let μbind : Measure (OneSidedMarkovSpace cmdP.val.supportRel) := cmdNu.bind κ
  have _ : IsProbabilityMeasure μbind := by
    refine ⟨?_⟩
    rw [Measure.bind_apply .univ κ.aemeasurable]
    simp_rw [measure_univ]
    rw [lintegral_one, measure_univ]
  have hbind_apply : ∀ {s : Set (OneSidedMarkovSpace cmdP.val.supportRel)}, MeasurableSet s →
      μbind.real s = ∫ y, (cmdCounterexampleDisintegration y).real s ∂cmdNu := fun {s} hs ↦ by
    rw [Measure.real, Measure.bind_apply hs κ.aemeasurable]
    simp_rw [show ∀ y, κ y s = cmdCounterexampleDisintegration y s from fun _ ↦ rfl]
    rw [← integral_toReal (hmeas s hs).aemeasurable
      (Eventually.of_forall fun _ ↦ lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)]
    rfl
  have hcyl : ∀ s ∈ oneSidedCylinders cmdP.val.supportRel, μbind s = cmdMu s := by
    rintro _ ⟨n, w, rfl⟩
    cases n with
    | zero =>
      have huniv : oneSidedCylinder cmdP.val.supportRel w = Set.univ :=
        Set.eq_univ_of_forall fun _ ↦ mem_oneSidedCylinder_iff.mpr fun i ↦ Fin.elim0 i
      rw [huniv, measure_univ, measure_univ]
    | succ n =>
      by_cases hw : IsMarkovWord cmdP.val.supportRel w
      · by_cases hw0_ne : w 0 = 0 ∨ w 0 = 2
        · rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
            ← Measure.real_def, ← Measure.real_def,
            hbind_apply (measurableSet_oneSidedCylinder _ _)]
          let v : Fin (n + 1) → Fin 3 := fun i ↦ cmdCounterexampleProj (w i)
          have hpre := preimage_cylinder_eq_of_ne_one hw hw0_ne
          have hint_eq : ∀ y, (cmdCounterexampleDisintegration y).real
              (oneSidedCylinder cmdP.val.supportRel w) =
              (oneSidedCylinder (FullRel (Fin 3)) v).indicator 1 y := fun y ↦ by
            rw [cmdCounterexampleDisintegration_real_apply_set y
              (measurableSet_oneSidedCylinder _ _)]
            by_cases hy : y ∈ oneSidedCylinder (FullRel (Fin 3)) v
            · have h1 : cmdLift₁ y ∈ oneSidedCylinder cmdP.val.supportRel w :=
                (cmdLift_mem_cylinder_iff_of_ne_one hw hw0_ne y 1).mpr hy
              have h3 : cmdLift₃ y ∈ oneSidedCylinder cmdP.val.supportRel w :=
                (cmdLift_mem_cylinder_iff_of_ne_one hw hw0_ne y 3).mpr hy
              simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h3, Set.indicator_of_mem hy,
                Pi.one_apply, mul_one]
              ring
            · have h1 : cmdLift₁ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦
                hy ((cmdLift_mem_cylinder_iff_of_ne_one hw hw0_ne y 1).mp h)
              have h3 : cmdLift₃ y ∉ oneSidedCylinder cmdP.val.supportRel w := fun h ↦
                hy ((cmdLift_mem_cylinder_iff_of_ne_one hw hw0_ne y 3).mp h)
              simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h3,
                Set.indicator_of_notMem hy, mul_zero, add_zero]
          simp_rw [hint_eq]
          rw [integral_indicator_one (measurableSet_oneSidedCylinder _ _),
            Measure.real, Measure.map_apply (measurable_oneSidedFactorMap _ _)
              (measurableSet_oneSidedCylinder _ _)]
          dsimp only [v]
          rw [hpre]
          rfl
        · have hw0_13 : w 0 = 1 ∨ w 0 = 3 := by
            generalize hw0_eq : w 0 = a at hw0_ne ⊢
            fin_cases a <;> simp at hw0_ne ⊢
          rcases hw0_13 with hw0_1 | hw0_3
          all_goals
            obtain ⟨c, hc, hwc⟩ : ∃ c : Fin 4, (c = 1 ∨ c = 3) ∧ w 0 = c := by
              first | exact ⟨1, Or.inl rfl, hw0_1⟩ | exact ⟨3, Or.inr rfl, hw0_3⟩
            by_cases hex : ∃ j : Fin (n + 1), cmdCounterexampleProj (w j) ≠ 1
            · rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
                ← Measure.real_def, ← Measure.real_def,
                hbind_apply (measurableSet_oneSidedCylinder _ _)]
              classical
              have hex' : ∃ j : ℕ, ∃ hj : j < n + 1, cmdCounterexampleProj (w ⟨j, hj⟩) ≠ 1 :=
                let ⟨j, hj⟩ := hex; ⟨j.1, j.2, hj⟩
              let k : ℕ := Nat.find hex'
              obtain ⟨hk_lt, hk_ne⟩ := Nat.find_spec hex'
              have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by
                have hk_eq : (0 : Fin (n + 1)) = ⟨k, hk_lt⟩ := Fin.ext (by simp [hk0])
                have h0' : cmdCounterexampleProj (w 0) ≠ 1 := hk_eq ▸ hk_ne
                rw [hwc] at h0'; rcases hc with rfl | rfl <;> exact h0' rfl
              let m := k - 1
              have hm_run : ∀ j : ℕ, (hj : j ≤ m) → w ⟨j, by omega⟩ = c := fun j hj ↦ by
                induction j with
                | zero => exact hwc
                | succ j ih =>
                  have hj_lt : j + 1 < k := by omega
                  have hproj : cmdCounterexampleProj (w ⟨j + 1, by omega⟩) = 1 := by
                    by_contra hne
                    exact absurd (Nat.find_min' hex' ⟨by omega, hne⟩) (not_le_of_gt hj_lt)
                  have hstep := eq_cmdLiftStep_of_supportRel (hw ⟨j, by omega⟩)
                  have hcast' : (⟨j, by omega⟩ : Fin n).castSucc = ⟨j, by omega⟩ := Fin.ext rfl
                  have hsucc' : (⟨j, by omega⟩ : Fin n).succ = ⟨j + 1, by omega⟩ := Fin.ext rfl
                  rw [hcast', hsucc'] at hstep
                  rw [hstep, ih (by omega), hproj]
                  rcases hc with rfl | rfl <;> rfl
              have hm_eq : (⟨m + 1, by omega⟩ : Fin (n + 1)) = ⟨k, hk_lt⟩ :=
                Fin.ext (by simp [m, Nat.sub_add_cancel hk_pos])
              have hm_ne : cmdCounterexampleProj (w ⟨m + 1, by omega⟩) ≠ 1 := hm_eq ▸ hk_ne
              exact cmdBind_real_cylinder_of_nonOne_in hw hc hwc m (by omega) hm_run hm_ne
            · have hw_const : w = fun _ ↦ c := by
                funext i; induction i using Fin.induction with
                | zero => exact hwc
                | succ i ih =>
                  have hproj : cmdCounterexampleProj (w i.succ) = 1 := by
                    by_contra hne; exact hex ⟨i.succ, hne⟩
                  rw [eq_cmdLiftStep_of_supportRel (hw i), ih, hproj]
                  rcases hc with rfl | rfl <;> rfl
              rw [hw_const]
              exact cmdBind_cylinder_const hc κ (fun _ ↦ rfl) hbind_apply
      · have hemp : oneSidedCylinder cmdP.val.supportRel w = ∅ := by
          ext x; simp only [mem_empty_iff_false, iff_false]
          intro hx; apply hw; intro j
          have h0 := mem_oneSidedCylinder_iff.mp hx j.castSucc
          have h1 := mem_oneSidedCylinder_iff.mp hx j.succ
          rw [← h0, ← h1]; exact x.2 j.1
        rw [hemp, measure_empty, measure_empty]
  have hbind_eq : μbind = cmdMu :=
    ext_of_generate_finite (oneSidedCylinders cmdP.val.supportRel)
      generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders cmdP.val.supportRel)
      hcyl (by simp only [measure_univ])
  refine ⟨cmdCounterexampleDisintegration_isProb, fun y ↦ ?_, hmeas, fun f hf ↦ ?_⟩
  · dsimp only [cmdCounterexampleDisintegration]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber _ _ _).compl,
      Measure.dirac_apply' _ (measurableSet_oneSidedFactorFiber _ _ _).compl,
      Set.indicator_of_notMem (not_not.mpr (cmdLift_mem_fiber 1 y)),
      Set.indicator_of_notMem (not_not.mpr (cmdLift_mem_fiber 3 y)),
      smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]
  · have hf' : Integrable f μbind := hbind_eq ▸ hf
    conv_lhs => rw [← hbind_eq]
    rw [Measure.integral_bind κ.aemeasurable hf']
    rfl

/-- **CMD existence**: `cmdCounterexampleDisintegration` is a continuous measure disintegration of
`cmdMu`. -/
theorem isContinuousDisintegration_cmdCounterexample :
    IsContinuousDisintegration cmdCounterexampleProj cmdCounterexampleProj_mem
      cmdMu cmdCounterexampleDisintegration := by
  refine ⟨cmdCounterexampleDisintegration_isFiberDisintegration, fun f ↦ ?_⟩
  rw [show (fun y ↦ ∫ x, f x ∂(cmdCounterexampleDisintegration y)) = fun y ↦
      cmdAlpha y * f (cmdLift₁ y) + (1 - cmdAlpha y) * f (cmdLift₃ y) from
    funext fun y ↦ cmdCounterexampleDisintegration_integral y f.continuous]
  exact (continuous_cmdAlpha.mul (f.continuous.comp (continuous_cmdLift 1))).add
    ((continuous_const.sub continuous_cmdAlpha).mul (f.continuous.comp (continuous_cmdLift 3)))

end DisintegrationConstruction

section CounterexampleTheorems

/-- **Refutation of Theorem 3.2 strict positivity (`main.tex`, lines 418/470)**: at
`y = 0 · 1^∞`, `relativeGFunction` for the unique CMD equals `0`. -/
theorem relativeGFunction_cmdCounterexample_zero_constOne_eq_zero :
    relativeGFunction cmdP cmdStationary cmdCounterexampleProj
        cmdCounterexampleDisintegration
        (oneSidedMarkovCons (0 : Fin 3) (constOneSidedFull 1)
          (show FullRel (Fin 3) 0 ((constOneSidedFull (1 : Fin 3)).1 0) from trivial)) = 0 := by
  rw [relativeGFunction_apply, oneSidedMarkovShift_oneSidedMarkovCons,
    cmdCounterexampleDisintegration_integral _
      (continuous_fiberBackwardWeight cmdP cmdStationary cmdCounterexampleProj _),
    cmdAlpha_constOne, sub_zero, zero_mul, zero_add, one_mul]
  simp only [oneSidedMarkovCons_val_zero, fiberBackwardWeight_apply,
    cmdLift_constOne_zero, markovBackwardRatio_apply]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  have ha0 : a = 0 := by
    have h := (Finset.mem_filter.mp ha).2
    fin_cases a <;> simp [cmdCounterexampleProj] at h ⊢
  rw [ha0]
  have h03 : (cmdP.val 0 3 : ℝ) = 0 := by
    rw [cmdCounterexampleMatrix_val]; simp [cmdCounterexampleRaw]
  rw [h03, mul_zero, zero_div]

private lemma cmdNu_support_eq_univ : cmdNu.support = Set.univ := by
  rw [Measure.support_eq_forall_isOpen]
  ext y; simp only [Set.mem_univ, iff_true, Set.mem_ofPred_eq]
  intro U hyU hU_open
  obtain ⟨x, rfl⟩ := surjective_oneSidedFactorMap_cmdCounterexample y
  rw [Measure.map_apply (measurable_oneSidedFactorMap _ _) hU_open.measurableSet]
  have hx_supp : x ∈ cmdMu.support :=
    support_sftMarkovMeasure_stationaryPMF isIrreducible_cmdCounterexampleMatrix ▸ Set.mem_univ x
  rw [Measure.support_eq_forall_isOpen] at hx_supp
  exact hx_supp _ hyU (hU_open.preimage
    (continuous_oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem))

/-- **Refutation of Corollary 3.3(2) without positivity (`main.tex`, lines 500–535)**:
`cmdNu` admits a continuous measure disintegration (`isContinuousDisintegration_cmdCounterexample`)
onto `FullRel (Fin 3)`, yet is NOT a $g$-measure for any continuous positive $g$-function. -/
theorem not_isSomeGMeasure_cmdCounterexample :
    ¬ IsSomeGMeasure (FullRel (Fin 3))
      ((sftMarkovMeasure cmdCounterexampleMatrix
        (stationaryPMF cmdCounterexampleMatrix
          isIrreducible_cmdCounterexampleMatrix).toMeasure).map
        (oneSidedFactorMap cmdCounterexampleProj cmdCounterexampleProj_mem)) := by
  rintro ⟨g, hg⟩
  have hcmd := isContinuousDisintegration_cmdCounterexample
  have hae : g =ᵐ[cmdNu] relativeGFunction cmdP cmdStationary cmdCounterexampleProj
      cmdCounterexampleDisintegration :=
    hg.ae_eq_relativeGFunction (invariant_stationaryPMF cmdP isIrreducible_cmdCounterexampleMatrix)
      (stationaryPMF_pos cmdP isIrreducible_cmdCounterexampleMatrix) cmdCounterexampleProj_mem
      hcmd.isFiberDisintegration
  have hcont_g : Continuous g := hg.isGFunction.continuous
  have hcont_rel : Continuous (relativeGFunction cmdP cmdStationary cmdCounterexampleProj
      cmdCounterexampleDisintegration) := hcmd.continuous_relativeGFunction
  have heq : g = relativeGFunction cmdP cmdStationary cmdCounterexampleProj
      cmdCounterexampleDisintegration := by
    ext y
    by_contra hne
    have hU : IsOpen {z | g z ≠ relativeGFunction cmdP cmdStationary cmdCounterexampleProj
        cmdCounterexampleDisintegration z} := isOpen_ne_fun hcont_g hcont_rel
    have hpos : 0 < cmdNu {z | g z ≠ relativeGFunction cmdP cmdStationary cmdCounterexampleProj
        cmdCounterexampleDisintegration z} := by
      have hy_supp : y ∈ cmdNu.support := cmdNu_support_eq_univ ▸ Set.mem_univ y
      rw [Measure.support_eq_forall_isOpen] at hy_supp
      exact hy_supp _ hne hU
    exact hpos.ne' (ae_iff.mp hae)
  have h0 := congrFun heq (oneSidedMarkovCons (0 : Fin 3) (constOneSidedFull 1)
    (show FullRel (Fin 3) 0 ((constOneSidedFull (1 : Fin 3)).1 0) from trivial))
  rw [relativeGFunction_cmdCounterexample_zero_constOne_eq_zero] at h0
  exact (hg.isGFunction.pos _).ne' h0

end CounterexampleTheorems

end Dynamics

end Papers.arxiv_2101_00608
