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

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
public import PaperLib.Dynamics.HyperbolicMarkovCoding.RuelleGibbs
public import PaperLib.Dynamics.ThermodynamicFormalism.TransferOperator
public import PaperLib.Dynamics.TopologicalEntropy.VariationalPrinciple
public import Mathlib.Topology.UniformSpace.OfCompactT2
public import Papers.arxiv_2101_00608.BackwardLumpability
public import Papers.arxiv_2101_00608.Disintegration
public import Papers.arxiv_2101_00608.GMeasure
public import Papers.arxiv_2101_00608.Lumpability

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Section 5.2 Markov Factor Counterexample Without Continuous Disintegration

Formalization of Section 5.2 (*Markov factor without continuous measure disintegration*,
`main.tex`, lines 1010–1062) of Berghout–Verbitskiy (`arXiv:2101.00608v1`).
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open Papers.arxiv_2101_00608.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Four-State Chain, Three-State Factor SFT, and Stationary Measures -/

section CounterexampleSetup

/-- The 4-state row-stochastic transition matrix `P` of Section 5.2 (`main.tex`, lines 1013–1018).
-/
@[expose] noncomputable def mfCounterP : _root_.Matrix.rowStochastic ℝ≥0 (Fin 4) :=
  ⟨![ ![1 / 2, 1 / 2, 0, 0],
      ![1 / 2, 0, 1 / 2, 0],
      ![0, 0, 1 / 2, 1 / 2],
      ![1 / 2, 0, 1 / 2, 0] ],
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_four] <;> norm_num⟩⟩

/-- Definitional unfolding of `mfCounterP`. -/
theorem mfCounterP_def :
    mfCounterP.val =
      ![ ![1 / 2, 1 / 2, 0, 0],
         ![1 / 2, 0, 1 / 2, 0],
         ![0, 0, 1 / 2, 1 / 2],
         ![1 / 2, 0, 1 / 2, 0] ] := rfl

/-- Entrywise evaluation of `mfCounterP`. -/
@[simp, grind =]
theorem mfCounterP_val_apply (i j : Fin 4) :
    mfCounterP.val i j =
      (![ ![1 / 2, 1 / 2, 0, 0],
          ![1 / 2, 0, 1 / 2, 0],
          ![0, 0, 1 / 2, 1 / 2],
          ![1 / 2, 0, 1 / 2, 0] ] : _root_.Matrix (Fin 4) (Fin 4) ℝ≥0) i j := rfl

/-- The `{0, 1}`-transition matrix `M` defining the 4-state SFT (`main.tex`, lines 1048–1056). -/
@[expose] noncomputable def mfCounterZeroOne : _root_.Matrix (Fin 4) (Fin 4) ℝ :=
  ![ ![1, 1, 0, 0],
     ![1, 0, 1, 0],
     ![0, 0, 1, 1],
     ![1, 0, 1, 0] ]

/-- Definitional unfolding of `mfCounterZeroOne`. -/
theorem mfCounterZeroOne_def :
    mfCounterZeroOne =
      ![ ![1, 1, 0, 0],
         ![1, 0, 1, 0],
         ![0, 0, 1, 1],
         ![1, 0, 1, 0] ] := rfl

/-- Entrywise evaluation of `mfCounterZeroOne`. -/
@[simp, grind =]
theorem mfCounterZeroOne_apply (i j : Fin 4) :
    mfCounterZeroOne i j =
      (![ ![1, 1, 0, 0],
          ![1, 0, 1, 0],
          ![0, 0, 1, 1],
          ![1, 0, 1, 0] ] : _root_.Matrix (Fin 4) (Fin 4) ℝ) i j := rfl

/-- Real cast identity `P = (1 / 2) • M`. -/
theorem mfCounterP_coe_eq_half_smul_mfCounterZeroOne :
    mfCounterP.val.map (↑· : ℝ≥0 → ℝ) = (1 / 2 : ℝ) • mfCounterZeroOne := by
  ext i j
  rw [_root_.Matrix.map_apply, _root_.Matrix.smul_apply, smul_eq_mul,
    mfCounterP_def, mfCounterZeroOne_def]
  fin_cases i <;> fin_cases j <;> simp

/-- The `{0, 1}` transition matrix of `mfCounterP.val.supportRel` equals `mfCounterZeroOne`. -/
theorem transitionMatrix_supportRel_mfCounterP :
    _root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel = mfCounterZeroOne := by
  classical
  ext i j
  rw [_root_.Matrix.transitionMatrix_apply, _root_.Matrix.supportRel_iff,
    mfCounterP_def, mfCounterZeroOne_def]
  fin_cases i <;> fin_cases j <;> simp

/-- The 1-block factor symbol map `π : Fin 4 → Fin 3` sending `0, 2 ↦ 0` (`a`), `1 ↦ 1` (`b`),
and `3 ↦ 2` (`c`) (`main.tex`, line 1020). -/
@[expose] def mfCounterProj : Fin 4 → Fin 3 := ![0, 1, 0, 2]

/-- Definitional unfolding of `mfCounterProj`. -/
theorem mfCounterProj_def : mfCounterProj = ![0, 1, 0, 2] := rfl

/-- Pointwise evaluation of `mfCounterProj`. -/
@[simp, grind =]
theorem mfCounterProj_apply (i : Fin 4) : mfCounterProj i = (![0, 1, 0, 2] : Fin 4 → Fin 3) i :=
  rfl

/-- Surjectivity of `mfCounterProj`. -/
theorem surjective_mfCounterProj : Function.Surjective mfCounterProj
  | 0 => ⟨0, rfl⟩
  | 1 => ⟨1, rfl⟩
  | 2 => ⟨3, rfl⟩

/-- The 3-state factor row-stochastic matrix `P̃` of Section 5.2 (`main.tex`, lines 1025–1029). -/
@[expose] noncomputable def mfCounterTargetP : _root_.Matrix.rowStochastic ℝ≥0 (Fin 3) :=
  ⟨![ ![1 / 2, 1 / 4, 1 / 4],
      ![1, 0, 0],
      ![1, 0, 0] ],
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun i ↦ by
      fin_cases i <;> simp [Fin.sum_univ_three]; norm_num⟩⟩

/-- Definitional unfolding of `mfCounterTargetP`. -/
theorem mfCounterTargetP_def :
    mfCounterTargetP.val =
      ![ ![1 / 2, 1 / 4, 1 / 4],
         ![1, 0, 0],
         ![1, 0, 0] ] := rfl

/-- Entrywise evaluation of `mfCounterTargetP`. -/
@[simp, grind =]
theorem mfCounterTargetP_val_apply (i j : Fin 3) :
    mfCounterTargetP.val i j =
      (![ ![1 / 2, 1 / 4, 1 / 4],
          ![1, 0, 0],
          ![1, 0, 0] ] : _root_.Matrix (Fin 3) (Fin 3) ℝ≥0) i j := rfl

/-- Admissibility relation of the 3-state target SFT (`mfCounterTargetP.val.supportRel`),
equivalent to `i = 0 ∨ j = 0`, i.e., forbidding `{bb, cc, bc, cb}`. -/
@[expose] def mfCounterTargetRel (i j : Fin 3) : Prop := mfCounterTargetP.val.supportRel i j

/-- Definitional unfolding of `mfCounterTargetRel`. -/
theorem mfCounterTargetRel_def : mfCounterTargetRel = mfCounterTargetP.val.supportRel := rfl

/-- Decidable characterization of `mfCounterTargetRel`: `mfCounterTargetRel i j ↔ i = 0 ∨ j = 0`.
-/
@[simp, grind =]
theorem mfCounterTargetRel_iff (i j : Fin 3) : mfCounterTargetRel i j ↔ i = 0 ∨ j = 0 := by
  rw [mfCounterTargetRel_def, _root_.Matrix.supportRel_iff, mfCounterTargetP_def]
  fin_cases i <;> fin_cases j <;> simp

/-- Forbidden-word characterization of `mfCounterTargetRel` matching `{bb, cc, bc, cb}`
(`main.tex`, line 1020). -/
theorem mfCounterTargetRel_forbid_iff (i j : Fin 3) :
    ¬ mfCounterTargetRel i j ↔
      (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> simp

/-- `mfCounterProj` preserves admissible transitions from `mfCounterP.val.supportRel` to
`mfCounterTargetRel`. -/
theorem mfCounterProj_mem (i j : Fin 4) (h : mfCounterP.val.supportRel i j) :
    mfCounterTargetRel (mfCounterProj i) (mfCounterProj j) := by
  rw [_root_.Matrix.supportRel_iff, mfCounterP_def] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- The stationary probability vector `p = (1/3, 1/6, 1/3, 1/6)` of `mfCounterP`
(`main.tex`, line 1022). -/
noncomputable def mfCounterStationaryPMF : PMF (Fin 4) :=
  PMF.ofFintype (fun i : Fin 4 ↦ ((![1 / 3, 1 / 6, 1 / 3, 1 / 6] : Fin 4 → ℝ≥0) i : ℝ≥0∞))
    (by exact_mod_cast (by simp [Fin.sum_univ_four]; norm_num :
      ∑ i : Fin 4, (![1 / 3, 1 / 6, 1 / 3, 1 / 6] : Fin 4 → ℝ≥0) i = 1))

/-- Definitional unfolding of `mfCounterStationaryPMF`. -/
theorem mfCounterStationaryPMF_def :
    mfCounterStationaryPMF =
      PMF.ofFintype (fun i : Fin 4 ↦ ((![1 / 3, 1 / 6, 1 / 3, 1 / 6] : Fin 4 → ℝ≥0) i : ℝ≥0∞))
        (by exact_mod_cast (by simp [Fin.sum_univ_four]; norm_num :
          ∑ i : Fin 4, (![1 / 3, 1 / 6, 1 / 3, 1 / 6] : Fin 4 → ℝ≥0) i = 1)) := by rfl

/-- Pointwise evaluation of `mfCounterStationaryPMF`. -/
@[simp, grind =]
theorem mfCounterStationaryPMF_apply (i : Fin 4) :
    mfCounterStationaryPMF i = ((![1 / 3, 1 / 6, 1 / 3, 1 / 6] : Fin 4 → ℝ≥0) i : ℝ≥0∞) := by
  rw [mfCounterStationaryPMF_def, PMF.ofFintype_apply]

/-- Strict positivity of `mfCounterStationaryPMF`. -/
theorem mfCounterStationaryPMF_pos (i : Fin 4) : 0 < mfCounterStationaryPMF i := by
  fin_cases i <;> simp

/-- Stationarity of `mfCounterStationaryPMF` under `toKernel mfCounterP`. -/
theorem invariant_mfCounterStationaryPMF :
    (toKernel mfCounterP).Invariant mfCounterStationaryPMF.toMeasure := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  fin_cases j <;>
    simp only [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      mfCounterStationaryPMF_apply, ENNReal.toNNReal_coe, mfCounterP_val_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

/-- The stationary probability vector `p̃ = (2/3, 1/6, 1/6)` of `mfCounterTargetP`. -/
noncomputable def mfCounterTargetStationaryPMF : PMF (Fin 3) :=
  PMF.ofFintype (fun i : Fin 3 ↦ ((![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ≥0) i : ℝ≥0∞))
    (by exact_mod_cast (by simp [Fin.sum_univ_three]; norm_num :
      ∑ i : Fin 3, (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ≥0) i = 1))

/-- Definitional unfolding of `mfCounterTargetStationaryPMF`. -/
theorem mfCounterTargetStationaryPMF_def :
    mfCounterTargetStationaryPMF =
      PMF.ofFintype (fun i : Fin 3 ↦ ((![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ≥0) i : ℝ≥0∞))
        (by exact_mod_cast (by simp [Fin.sum_univ_three]; norm_num :
          ∑ i : Fin 3, (![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ≥0) i = 1)) := by rfl

/-- Pointwise evaluation of `mfCounterTargetStationaryPMF`. -/
@[simp, grind =]
theorem mfCounterTargetStationaryPMF_apply (i : Fin 3) :
    mfCounterTargetStationaryPMF i = ((![2 / 3, 1 / 6, 1 / 6] : Fin 3 → ℝ≥0) i : ℝ≥0∞) := by
  rw [mfCounterTargetStationaryPMF_def, PMF.ofFintype_apply]

/-- Strict positivity of `mfCounterTargetStationaryPMF`. -/
theorem mfCounterTargetStationaryPMF_pos (i : Fin 3) : 0 < mfCounterTargetStationaryPMF i := by
  fin_cases i <;> simp

/-- Stationarity of `mfCounterTargetStationaryPMF` under `toKernel mfCounterTargetP`. -/
theorem invariant_mfCounterTargetStationaryPMF :
    (toKernel mfCounterTargetP).Invariant mfCounterTargetStationaryPMF.toMeasure := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]
  ext j
  fin_cases j <;>
    simp only [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      mfCounterTargetStationaryPMF_apply, ENNReal.toNNReal_coe, mfCounterTargetP_val_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    norm_num

/-- Pushing `mfCounterStationaryPMF` along `mfCounterProj` yields `mfCounterTargetStationaryPMF`.
-/
theorem mfCounterStationaryPMF_map_proj :
    mfCounterStationaryPMF.map mfCounterProj = mfCounterTargetStationaryPMF := by
  ext b
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
  (fin_cases b <;> simp [Fin.sum_univ_four]); norm_num

/-- The stationary Markov measure `μ` on `OneSidedMarkovSpace mfCounterP.val.supportRel`. -/
noncomputable def mfCounterMu : Measure (OneSidedMarkovSpace mfCounterP.val.supportRel) :=
  sftMarkovMeasure mfCounterP mfCounterStationaryPMF.toMeasure

/-- Definitional unfolding of `mfCounterMu`. -/
theorem mfCounterMu_def :
    mfCounterMu = sftMarkovMeasure mfCounterP mfCounterStationaryPMF.toMeasure := by rfl

/-- Probability measure instance for `mfCounterMu`. -/
instance instIsProbabilityMeasureMfCounterMu : IsProbabilityMeasure mfCounterMu :=
  mfCounterMu_def.symm ▸ inferInstance

/-- The 1-block factor measure `ν = μ ∘ π⁻¹` on `OneSidedMarkovSpace mfCounterTargetRel`. -/
noncomputable def mfCounterNu : Measure (OneSidedMarkovSpace mfCounterTargetRel) :=
  mfCounterMu.map (oneSidedFactorMap mfCounterProj mfCounterProj_mem)

/-- Definitional unfolding of `mfCounterNu`. -/
theorem mfCounterNu_def :
    mfCounterNu = mfCounterMu.map (oneSidedFactorMap mfCounterProj mfCounterProj_mem) := by rfl

/-- Probability measure instance for `mfCounterNu`. -/
instance instIsProbabilityMeasureMfCounterNu : IsProbabilityMeasure mfCounterNu :=
  ⟨by rw [mfCounterNu_def, Measure.map_apply
    (measurable_oneSidedFactorMap mfCounterProj mfCounterProj_mem) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

end CounterexampleSetup

/-! ### 2. Primitivity, Irreducibility, Stationary Uniqueness, and Factor Surjectivity -/

section PrimitivityAndSurjectivity

/-- Every entry of `mfCounterZeroOne ^ 3` is strictly positive. -/
theorem pow_three_pos_mfCounterZeroOne (i j : Fin 4) : 0 < (mfCounterZeroOne ^ 3) i j := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
  fin_cases i <;> fin_cases j <;>
    simp_rw [_root_.Matrix.mul_apply, Fin.sum_univ_four, mfCounterZeroOne_def] <;>
    norm_num

/-- Every entry of `mfCounterP.val ^ 3` is strictly positive. -/
theorem pow_three_pos_mfCounterP (i j : Fin 4) : 0 < (mfCounterP.val ^ 3) i j := by
  rw [← NNReal.coe_pos]
  have hcast : ∀ (n : ℕ) (a b : Fin 4),
      ((mfCounterP.val ^ n) a b : ℝ) = ((mfCounterP.val.map (↑· : ℝ≥0 → ℝ)) ^ n) a b := by
    intro n
    induction n with
    | zero => intro a b; by_cases h : a = b <;> simp [h]
    | succ k ih =>
      intro a b
      rw [pow_succ, pow_succ, _root_.Matrix.mul_apply, _root_.Matrix.mul_apply, NNReal.coe_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by
        rw [NNReal.coe_mul, ih a c, _root_.Matrix.map_apply]
  rw [hcast 3 i j, mfCounterP_coe_eq_half_smul_mfCounterZeroOne, smul_pow,
    _root_.Matrix.smul_apply, smul_eq_mul]
  exact mul_pos (by positivity) (pow_three_pos_mfCounterZeroOne i j)

/-- `mfCounterZeroOne` is primitive. -/
theorem isPrimitive_mfCounterZeroOne : mfCounterZeroOne.IsPrimitive :=
  ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [mfCounterZeroOne_def],
    ⟨3, by omega, pow_three_pos_mfCounterZeroOne⟩⟩

/-- The SFT transition matrix `_root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel` is
primitive. -/
theorem isPrimitive_mfCounter :
    (_root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel).IsPrimitive := by
  rw [transitionMatrix_supportRel_mfCounterP]
  exact isPrimitive_mfCounterZeroOne

/-- `mfCounterZeroOne` is irreducible. -/
theorem isIrreducible_mfCounterZeroOne : mfCounterZeroOne.IsIrreducible :=
  isPrimitive_mfCounterZeroOne.isIrreducible

/-- `mfCounterP` is irreducible. -/
theorem isIrreducible_mfCounterP : IsIrreducible mfCounterP :=
  isIrreducible_iff_transitionMatrix_supportRel.mpr isPrimitive_mfCounter.isIrreducible

/-- `mfCounterStationaryPMF` is the unique `stationaryPMF` of `mfCounterP`. -/
theorem mfCounterStationaryPMF_eq :
    mfCounterStationaryPMF = stationaryPMF mfCounterP isIrreducible_mfCounterP :=
  stationaryPMF_unique isIrreducible_mfCounterP invariant_mfCounterStationaryPMF

/-- Every entry of `mfCounterTargetP.val ^ 2` is strictly positive. -/
theorem pow_two_pos_mfCounterTargetP (i j : Fin 3) : 0 < (mfCounterTargetP.val ^ 2) i j := by
  rw [sq, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp

/-- The 3-state factor SFT transition matrix is primitive. -/
theorem isPrimitive_mfCounterTarget :
    (_root_.Matrix.transitionMatrix ℝ mfCounterTargetRel).IsPrimitive := by
  classical
  refine ⟨_root_.Matrix.transitionMatrix_nonneg ℝ mfCounterTargetRel, ⟨2, by omega, fun i j ↦ ?_⟩⟩
  rw [sq, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  simp only [_root_.Matrix.transitionMatrix_apply, mfCounterTargetRel_iff]
  fin_cases i <;> fin_cases j <;> norm_num

/-- `mfCounterTargetP` is irreducible. -/
theorem isIrreducible_mfCounterTargetP : IsIrreducible mfCounterTargetP :=
  isIrreducible_iff_transitionMatrix_supportRel.mpr isPrimitive_mfCounterTarget.isIrreducible

/-- `mfCounterTargetStationaryPMF` is the unique `stationaryPMF` of `mfCounterTargetP`. -/
theorem mfCounterTargetStationaryPMF_eq :
    mfCounterTargetStationaryPMF =
      stationaryPMF mfCounterTargetP isIrreducible_mfCounterTargetP :=
  stationaryPMF_unique isIrreducible_mfCounterTargetP invariant_mfCounterTargetStationaryPMF

private noncomputable def mfCounterLiftSeq (tail : Fin 4)
    (y : OneSidedMarkovSpace mfCounterTargetRel) (n : ℕ) : Fin 4 := by
  classical
  exact if y.1 n = 1 then 1
    else if y.1 n = 2 then 3
    else if h : ∃ m ≥ n, y.1 m ≠ 0 then
      if y.1 (Nat.find h) = 1 then 0 else 2
    else tail

private lemma mfCounterLiftSeq_mem_tail (tail : Fin 4) (htail : tail = 0 ∨ tail = 2)
    (y : OneSidedMarkovSpace mfCounterTargetRel) (n : ℕ) (hy0 : y.1 n = 0) :
    mfCounterLiftSeq tail y n = 0 ∨ mfCounterLiftSeq tail y n = 2 := by
  classical
  dsimp only [mfCounterLiftSeq]
  rw [ite_eq_right (by rw [hy0]; decide), ite_eq_right (by rw [hy0]; decide)]
  split_ifs <;> simp [htail]

private lemma mfCounterLiftSeq_eq_of_first_nonzero (tail : Fin 4)
    (y : OneSidedMarkovSpace mfCounterTargetRel) {n m : ℕ} (hmn : n ≤ m)
    (h0 : ∀ k, n ≤ k → k < m → y.1 k = 0) (hm : y.1 m ≠ 0) :
    mfCounterLiftSeq tail y n =
      if n = m then (if y.1 m = 1 then 1 else 3) else (if y.1 m = 1 then 0 else 2) := by
  classical
  have hex : ∃ r ≥ n, y.1 r ≠ 0 := ⟨m, hmn, hm⟩
  have hfind : Nat.find hex = m := le_antisymm (Nat.find_min' hex ⟨hmn, hm⟩) <| by
    by_contra! hlt; exact (Nat.find_spec hex).2 (h0 _ (Nat.find_spec hex).1 hlt)
  by_cases heq : n = m
  · subst heq
    have hm12 : y.1 n = 1 ∨ y.1 n = 2 := by
      generalize hc : y.1 n = c at hm ⊢; fin_cases c <;> simp at hm ⊢
    dsimp only [mfCounterLiftSeq]
    rcases hm12 with h | h <;> simp [h]
  · have hn0 : y.1 n = 0 := h0 n le_rfl (lt_of_le_of_ne hmn heq)
    dsimp only [mfCounterLiftSeq]
    rw [ite_eq_right (by rw [hn0]; decide), ite_eq_right (by rw [hn0]; decide),
      dite_eq_left hex, hfind]
    simp [heq]

private lemma mfCounterLiftSeq_eq_tail_of_forall_zero (tail : Fin 4)
    (y : OneSidedMarkovSpace mfCounterTargetRel) {n : ℕ} (h : ∀ m ≥ n, y.1 m = 0) :
    mfCounterLiftSeq tail y n = tail := by
  classical
  have hn0 : y.1 n = 0 := h n le_rfl
  have hnex : ¬ ∃ m ≥ n, y.1 m ≠ 0 := fun ⟨m, hm, hne⟩ ↦ hne (h m hm)
  dsimp only [mfCounterLiftSeq]
  rw [ite_eq_right (by rw [hn0]; decide), ite_eq_right (by rw [hn0]; decide), dite_eq_right hnex]

private lemma mfCounterLiftSeq_admissible (tail : Fin 4) (htail : tail = 0 ∨ tail = 2)
    (y : OneSidedMarkovSpace mfCounterTargetRel) (n : ℕ) :
    mfCounterP.val.supportRel (mfCounterLiftSeq tail y n) (mfCounterLiftSeq tail y (n + 1)) := by
  classical
  rw [_root_.Matrix.supportRel_iff]
  by_cases hn : ∃ m ≥ n, y.1 m ≠ 0
  · let m := Nat.find hn
    have hmn : n ≤ m := (Nat.find_spec hn).1
    have hm : y.1 m ≠ 0 := (Nat.find_spec hn).2
    have h0 : ∀ k, n ≤ k → k < m → y.1 k = 0 := fun k hk1 hk2 ↦ by
      by_contra hne; exact Nat.lt_le_asymm hk2 (Nat.find_min' hn ⟨hk1, hne⟩)
    rw [mfCounterLiftSeq_eq_of_first_nonzero tail y hmn h0 hm]
    rcases eq_or_lt_of_le hmn with hnm | hlt
    · have hy12 : y.1 n = 1 ∨ y.1 n = 2 := by
        have hne : y.1 n ≠ 0 := hnm ▸ hm
        generalize hc : y.1 n = c at hne ⊢; fin_cases c <;> simp at hne ⊢
      have hy1 : y.1 (n + 1) = 0 := ((mfCounterTargetRel_iff _ _).mp (y.2 n)).resolve_left
        (by rcases hy12 with h | h <;> simp [h])
      rcases mfCounterLiftSeq_mem_tail tail htail y (n + 1) hy1 with hr | hr <;>
        rcases hy12 with h | h <;> rw [hr, ← hnm, h] <;> simp
    · have h0' : ∀ k, n + 1 ≤ k → k < m → y.1 k = 0 := fun k hk1 hk2 ↦ h0 k (by omega) hk2
      rw [mfCounterLiftSeq_eq_of_first_nonzero tail y hlt h0' hm, ite_eq_right hlt.ne]
      by_cases h1 : n + 1 = m <;> by_cases hm1 : y.1 m = 1 <;> simp [h1, hm1]
  · push Not at hn
    rw [mfCounterLiftSeq_eq_tail_of_forall_zero tail y hn,
      mfCounterLiftSeq_eq_tail_of_forall_zero tail y fun m hm ↦ hn m (by omega)]
    rcases htail with rfl | rfl <;> simp

private noncomputable def mfCounterLift (tail : Fin 4) (htail : tail = 0 ∨ tail = 2)
    (y : OneSidedMarkovSpace mfCounterTargetRel) :
    OneSidedMarkovSpace mfCounterP.val.supportRel :=
  ⟨mfCounterLiftSeq tail y, mfCounterLiftSeq_admissible tail htail y⟩

private lemma mfCounterLift_mem_fiber (tail : Fin 4) (htail : tail = 0 ∨ tail = 2)
    (y : OneSidedMarkovSpace mfCounterTargetRel) :
    mfCounterLift tail htail y ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y := by
  rw [mem_oneSidedFactorFiber_iff]
  intro n
  change mfCounterProj (mfCounterLiftSeq tail y n) = y.1 n
  have hy : y.1 n = 0 ∨ y.1 n = 1 ∨ y.1 n = 2 := by generalize y.1 n = c; fin_cases c <;> simp
  rcases hy with hn | hn | hn
  · rcases mfCounterLiftSeq_mem_tail tail htail y n hn with h0 | h0 <;> simp [hn, h0]
  · have : mfCounterLiftSeq tail y n = 1 := by dsimp only [mfCounterLiftSeq]; rw [ite_eq_left hn]
    rw [this, hn]; rfl
  · have : mfCounterLiftSeq tail y n = 3 := by
      dsimp only [mfCounterLiftSeq]; rw [ite_eq_right (by rw [hn]; decide), ite_eq_left hn]
    rw [this, hn]; rfl

/-- Explicit `0^∞`-tail preimage section of `oneSidedFactorMap mfCounterProj mfCounterProj_mem`. -/
noncomputable def mfCounterLiftZero (y : OneSidedMarkovSpace mfCounterTargetRel) :
    OneSidedMarkovSpace mfCounterP.val.supportRel :=
  mfCounterLift 0 (Or.inl rfl) y

/-- Coordinate formula for `mfCounterLiftZero` at and before the first nonzero coordinate. -/
theorem mfCounterLiftZero_val_of_first_nonzero (y : OneSidedMarkovSpace mfCounterTargetRel)
    {n m : ℕ} (hmn : n ≤ m) (h0 : ∀ k, n ≤ k → k < m → y.1 k = 0) (hm : y.1 m ≠ 0) :
    (mfCounterLiftZero y).1 n =
      if n = m then (if y.1 m = 1 then 1 else 3) else (if y.1 m = 1 then 0 else 2) :=
  mfCounterLiftSeq_eq_of_first_nonzero 0 y hmn h0 hm

/-- Coordinate formula for `mfCounterLiftZero` on an all-zero tail. -/
theorem mfCounterLiftZero_val_of_forall_zero (y : OneSidedMarkovSpace mfCounterTargetRel) {n : ℕ}
    (h : ∀ m ≥ n, y.1 m = 0) : (mfCounterLiftZero y).1 n = 0 :=
  mfCounterLiftSeq_eq_tail_of_forall_zero 0 y h

/-- Explicit `2^∞`-tail preimage section of `oneSidedFactorMap mfCounterProj mfCounterProj_mem`. -/
noncomputable def mfCounterLiftTwo (y : OneSidedMarkovSpace mfCounterTargetRel) :
    OneSidedMarkovSpace mfCounterP.val.supportRel :=
  mfCounterLift 2 (Or.inr rfl) y

/-- Coordinate formula for `mfCounterLiftTwo` at and before the first nonzero coordinate. -/
theorem mfCounterLiftTwo_val_of_first_nonzero (y : OneSidedMarkovSpace mfCounterTargetRel)
    {n m : ℕ} (hmn : n ≤ m) (h0 : ∀ k, n ≤ k → k < m → y.1 k = 0) (hm : y.1 m ≠ 0) :
    (mfCounterLiftTwo y).1 n =
      if n = m then (if y.1 m = 1 then 1 else 3) else (if y.1 m = 1 then 0 else 2) :=
  mfCounterLiftSeq_eq_of_first_nonzero 2 y hmn h0 hm

/-- Coordinate formula for `mfCounterLiftTwo` on an all-zero tail. -/
theorem mfCounterLiftTwo_val_of_forall_zero (y : OneSidedMarkovSpace mfCounterTargetRel) {n : ℕ}
    (h : ∀ m ≥ n, y.1 m = 0) : (mfCounterLiftTwo y).1 n = 2 :=
  mfCounterLiftSeq_eq_tail_of_forall_zero 2 y h

/-- `mfCounterLiftZero` is a right inverse to `oneSidedFactorMap mfCounterProj mfCounterProj_mem`.
-/
@[simp]
theorem oneSidedFactorMap_mfCounterLiftZero (y : OneSidedMarkovSpace mfCounterTargetRel) :
    oneSidedFactorMap mfCounterProj mfCounterProj_mem (mfCounterLiftZero y) = y :=
  mfCounterLift_mem_fiber 0 (Or.inl rfl) y

/-- `mfCounterLiftTwo` is a right inverse to `oneSidedFactorMap mfCounterProj mfCounterProj_mem`.
-/
@[simp]
theorem oneSidedFactorMap_mfCounterLiftTwo (y : OneSidedMarkovSpace mfCounterTargetRel) :
    oneSidedFactorMap mfCounterProj mfCounterProj_mem (mfCounterLiftTwo y) = y :=
  mfCounterLift_mem_fiber 2 (Or.inr rfl) y

/-- The 1-block factor map `oneSidedFactorMap mfCounterProj mfCounterProj_mem` is surjective. -/
theorem surjective_oneSidedFactorMap_mfCounter :
    Function.Surjective (oneSidedFactorMap mfCounterProj mfCounterProj_mem) := fun y ↦
  ⟨mfCounterLiftZero y, oneSidedFactorMap_mfCounterLiftZero y⟩

end PrimitivityAndSurjectivity

/-! ### 3. Lumpability Dichotomy, Exact Target Law, and Non-Strict $g$-Measure -/

section LumpabilityAndGMeasure

open TauCeti.Probability

/-- `mfCounterP` is **not** strongly lumpable with respect to `mfCounterProj` (`main.tex`,
line 1022). -/
theorem not_isStronglyLumpable_mfCounterP : ¬ IsStronglyLumpable mfCounterP mfCounterProj := by
  intro hL
  have h := hL 0 2 2 rfl
  have hfilt : Finset.univ.filter (fun x₂ : Fin 4 ↦ mfCounterProj x₂ = 2) = {3} := by decide
  rw [hfilt, Finset.sum_singleton, Finset.sum_singleton] at h
  simp [mfCounterP_val_apply] at h

/-- `mfCounterP` is **not** weakly lumpable with respect to `mfCounterProj` at initial
distribution `PMF.pure 0` (`(1, 0, 0, 0)`) (`main.tex`, line 1022). -/
theorem not_isWeaklyLumpableAt_pure_zero_mfCounterP :
    ¬ IsWeaklyLumpableAt mfCounterP mfCounterProj (PMF.pure 0) := by
  rintro ⟨Q, hQ⟩
  have hpi_m : Measurable mfCounterProj := measurable_of_countable mfCounterProj
  have hpi : Measurable fun x : ℕ → Fin 4 ↦ fun k ↦ mfCounterProj (x k) :=
    measurable_pi_iff.mpr fun k ↦ hpi_m.comp (measurable_pi_apply k)
  let pfxA (n : ℕ) : (ℕ → Fin 4) → (Fin (n + 1) → Fin 4) := fun x i ↦ x i.1
  let pfxB (n : ℕ) : (ℕ → Fin 3) → (Fin (n + 1) → Fin 3) := fun y i ↦ y i.1
  let projPfx (n : ℕ) : (Fin (n + 1) → Fin 4) → (Fin (n + 1) → Fin 3) :=
    fun u i ↦ mfCounterProj (u i)
  have hpref (n : ℕ) (w : Fin (n + 1) → Fin 3) :
      ((markovChainLaw (Measure.dirac (0 : Fin 4)) (toKernel mfCounterP)).map (pfxA n))
          (projPfx n ⁻¹' {w}) =
        (Measure.dirac (0 : Fin 3)) {w 0} *
          ∏ i : Fin n, (toKernel Q (w i.castSucc)) {w i.succ} := by
    have hcon := congrArg (fun μ : Measure (ℕ → Fin 3) ↦ (μ.map (pfxB n)) {w}) hQ
    have hpm : Measurable (projPfx n) :=
      measurable_pi_iff.mpr fun i ↦ hpi_m.comp (measurable_pi_apply i)
    rw [PMF.toMeasure_pure, PMF.pure_map, PMF.toMeasure_pure, show mfCounterProj 0 = 0 from rfl,
      markovChainLaw_map_prefix_apply_singleton _ _ n w, Measure.map_map (by fun_prop) hpi,
      show pfxB n ∘ (fun x k ↦ mfCounterProj (x k)) = projPfx n ∘ pfxA n from rfl,
      ← Measure.map_map hpm (by fun_prop), Measure.map_apply hpm (measurableSet_singleton w)]
      at hcon
    exact hcon
  have hQ02 : Q.val 0 2 = 0 := by
    let w₁ : Fin 2 → Fin 3 := ![0, 2]
    have h1 := hpref 1 w₁
    let s : Finset (Fin 2 → Fin 4) := Finset.univ.filter fun u ↦ projPfx 1 u = w₁
    have hpre1 : projPfx 1 ⁻¹' ({w₁} : Set (Fin 2 → Fin 3)) =
        ⋃ u ∈ s, ({u} : Set (Fin 2 → Fin 4)) := by ext u; simp [s]
    have hdisj : (s : Set (Fin 2 → Fin 4)).PairwiseDisjoint fun u ↦ ({u} : Set (Fin 2 → Fin 4)) :=
      fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
    rw [hpre1, measure_biUnion_finset hdisj (fun u _ ↦ measurableSet_singleton u)] at h1
    have hzero : ∑ u ∈ s,
        ((markovChainLaw (Measure.dirac (0 : Fin 4)) (toKernel mfCounterP)).map (pfxA 1)) {u} =
          0 := Finset.sum_eq_zero fun u hu ↦ by
      have hp1 : mfCounterProj (u 1) = 2 := by
        simpa [projPfx, w₁] using congrFun (Finset.mem_filter.mp hu).2 1
      have hu1 : u 1 = 3 := by generalize u 1 = c at hp1 ⊢; fin_cases c <;> simp at hp1 ⊢
      rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_one, Fin.castSucc_zero,
        Fin.succ_zero_eq_one, toKernel_apply_singleton, hu1]
      by_cases hu0 : u 0 = 0
      · simp [hu0]
      · simp [Measure.dirac_apply' _ (measurableSet_singleton _), hu0]
    rw [hzero, Fin.prod_univ_one, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      toKernel_apply_singleton, show w₁ 0 = 0 from rfl, show w₁ 1 = 2 from rfl,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, one_mul] at h1
    exact ENNReal.coe_eq_zero.mp h1.symm
  let w₃ : Fin 4 → Fin 3 := ![0, 1, 0, 2]
  let u₃ : Fin 4 → Fin 4 := ![0, 1, 2, 3]
  have hu₃_mem : u₃ ∈ projPfx 3 ⁻¹' {w₃} := by
    rw [Set.mem_preimage, Set.mem_singleton_iff]; ext i; fin_cases i <;> rfl
  have hle := (hpref 3 w₃) ▸ measure_mono (Set.singleton_subset_iff.mpr hu₃_mem)
  have hRHS0 : (Measure.dirac (0 : Fin 3)) {w₃ 0} *
      ∏ i : Fin 3, (toKernel Q (w₃ i.castSucc)) {w₃ i.succ} = 0 := by
    rw [Fin.prod_univ_three]
    have h2 : (toKernel Q (w₃ 2)) {w₃ 3} = 0 := by
      rw [toKernel_apply_singleton]; change (Q.val 0 2 : ℝ≥0∞) = 0; simp [hQ02]
    simp [Fin.castSucc, Fin.succ, h2]
  have hLHS_pos : 0 <
      ((markovChainLaw (Measure.dirac (0 : Fin 4)) (toKernel mfCounterP)).map (pfxA 3)) {u₃} := by
    rw [markovChainLaw_map_prefix_apply_singleton, Fin.prod_univ_three]
    simp [toKernel_apply_singleton, u₃, Measure.dirac_apply' _ (measurableSet_singleton _)]
  exact absurd (hLHS_pos.trans_le (hle.trans_eq hRHS0)) (lt_irrefl 0)

/-- `mfCounterP` is backward lumpable with respect to `mfCounterStationaryPMF` and
`mfCounterProj`. -/
theorem isBackwardLumpable_mfCounterP :
    IsBackwardLumpable mfCounterP mfCounterStationaryPMF mfCounterProj := by
  have hcase (b : Fin 3) :
      (∑ a ∈ Finset.univ.filter (fun a : Fin 4 ↦ mfCounterProj a = b),
        markovBackwardRatio mfCounterP mfCounterStationaryPMF a 0) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin 4 ↦ mfCounterProj a = b),
        markovBackwardRatio mfCounterP mfCounterStationaryPMF a 2 := by
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_four, Fin.sum_univ_four]
    fin_cases b <;>
      simp only [markovBackwardRatio_apply, mfCounterStationaryPMF_apply, ENNReal.coe_toReal,
        mfCounterP_val_apply, mfCounterProj_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  intro b a₁' a₂' hπ
  fin_cases a₁' <;> fin_cases a₂'
  all_goals first | rfl | exact hcase b | exact (hcase b).symm | exact absurd hπ (by decide)

/-- `mfCounterP` is weakly lumpable with respect to `mfCounterProj` at the stationary distribution
`mfCounterStationaryPMF` (`main.tex`, lines 1022–1030). -/
theorem isWeaklyLumpableAt_mfCounterP :
    IsWeaklyLumpableAt mfCounterP mfCounterProj mfCounterStationaryPMF :=
  isBackwardLumpable_mfCounterP.isWeaklyLumpableAt invariant_mfCounterStationaryPMF
    mfCounterStationaryPMF_pos

private lemma markovChainLaw_map_mfCounterProj :
    (markovChainLaw mfCounterStationaryPMF.toMeasure (toKernel mfCounterP)).map
        (fun x n ↦ mfCounterProj (x n)) =
      markovChainLaw mfCounterTargetStationaryPMF.toMeasure (toKernel mfCounterTargetP) := by
  let P_rev := timeReversedMatrix mfCounterP mfCounterStationaryPMF
    invariant_mfCounterStationaryPMF mfCounterStationaryPMF_pos
  have hS_rev : IsStronglyLumpable P_rev mfCounterProj :=
    (isBackwardLumpable_iff_isStronglyLumpable_timeReversedMatrix _ _ _ _ _).mp
      isBackwardLumpable_mfCounterP
  obtain ⟨hq_inv, hq_pos, hlaw⟩ := markovChainLaw_map_eq_of_isBackwardLumpable
    invariant_mfCounterStationaryPMF mfCounterStationaryPMF_pos surjective_mfCounterProj
    isBackwardLumpable_mfCounterP
  let Q := timeReversedMatrix (lumpedMatrix P_rev surjective_mfCounterProj)
    (mfCounterStationaryPMF.map mfCounterProj) hq_inv hq_pos
  have hQ_eq : Q = mfCounterTargetP := by
    apply Subtype.ext; ext i j; dsimp only [Q]
    rw [coe_timeReversedMatrix_val_apply, mfCounterStationaryPMF_map_proj]
    have hm : ∃ x' : Fin 4, mfCounterProj x' = j ∧ (x' = 0 ∨ x' = 1 ∨ x' = 3) := by
      fin_cases j
      · exact ⟨0, rfl, Or.inl rfl⟩
      · exact ⟨1, rfl, Or.inr (Or.inl rfl)⟩
      · exact ⟨3, rfl, Or.inr (Or.inr rfl)⟩
    obtain ⟨x', hxj, hx'⟩ := hm
    rw [← hxj, lumpedMatrix_val_apply P_rev surjective_mfCounterProj hS_rev x' i,
      NNReal.coe_sum, Finset.sum_filter, Fin.sum_univ_four]
    have hrev (a : Fin 4) : (if mfCounterProj a = i then (P_rev.val x' a : ℝ) else 0) =
        if mfCounterProj a = i then (mfCounterStationaryPMF a).toReal *
          (mfCounterP.val a x' : ℝ) / (mfCounterStationaryPMF x').toReal else 0 := by
      split_ifs
      · exact coe_timeReversedMatrix_val_apply mfCounterP mfCounterStationaryPMF
          invariant_mfCounterStationaryPMF mfCounterStationaryPMF_pos x' a
      · rfl
    simp_rw [hrev]
    rcases hx' with rfl | rfl | rfl <;> fin_cases i <;>
      (simp only [mfCounterTargetStationaryPMF_apply, mfCounterStationaryPMF_apply,
        ENNReal.coe_toReal, mfCounterP_val_apply, mfCounterTargetP_val_apply, mfCounterProj_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; norm_num)
  change (markovChainLaw mfCounterStationaryPMF.toMeasure (toKernel mfCounterP)).map
      (fun x n ↦ mfCounterProj (x n)) =
    markovChainLaw (mfCounterStationaryPMF.map mfCounterProj).toMeasure (toKernel Q) at hlaw
  rwa [hQ_eq, mfCounterStationaryPMF_map_proj] at hlaw

/-- Exact identification `mfCounterNu = sftMarkovMeasure mfCounterTargetP
mfCounterTargetStationaryPMF.toMeasure` (`main.tex`, lines 1023–1030). -/
theorem mfCounterNu_eq_sftMarkovMeasure :
    mfCounterNu = sftMarkovMeasure mfCounterTargetP mfCounterTargetStationaryPMF.toMeasure := by
  apply (MeasurableEmbedding.subtype_coe
    (isClosed_oneSidedMarkovSet mfCounterTargetRel).measurableSet).map_injective
  have hpi : Measurable fun x : ℕ → Fin 4 ↦ fun k ↦ mfCounterProj (x k) :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_of_countable mfCounterProj).comp (measurable_pi_apply k)
  rw [mfCounterNu_def,
    Measure.map_map measurable_subtype_coe (measurable_oneSidedFactorMap mfCounterProj _),
    show (Subtype.val : OneSidedMarkovSpace mfCounterTargetRel → ℕ → Fin 3) ∘
        oneSidedFactorMap mfCounterProj mfCounterProj_mem =
      (fun x k ↦ mfCounterProj (x k)) ∘
        (Subtype.val : OneSidedMarkovSpace mfCounterP.val.supportRel → ℕ → Fin 4) from rfl,
    ← Measure.map_map hpi measurable_subtype_coe, mfCounterMu_def,
    map_subtype_val_sftMarkovMeasure, markovChainLaw_map_mfCounterProj,
    ← map_subtype_val_sftMarkovMeasure mfCounterTargetP mfCounterTargetStationaryPMF.toMeasure]
  rfl

/-- `markovGFunction mfCounterTargetP mfCounterTargetStationaryPMF` is a `(0, 1]`-valued
$g$-function on `OneSidedMarkovSpace mfCounterTargetRel`. -/
theorem isGFunction_mfCounterTarget :
    IsGFunction mfCounterTargetRel
      (markovGFunction mfCounterTargetP mfCounterTargetStationaryPMF) :=
  isGFunction_iff.mpr ⟨continuous_markovGFunction mfCounterTargetP mfCounterTargetStationaryPMF,
    markovGFunction_mem_Ioc invariant_mfCounterTargetStationaryPMF
      mfCounterTargetStationaryPMF_pos,
    sftBranchTransferOp_markovGFunction_one invariant_mfCounterTargetStationaryPMF
      mfCounterTargetStationaryPMF_pos⟩

/-- `mfCounterNu` is a $g$-measure for `markovGFunction mfCounterTargetP
mfCounterTargetStationaryPMF`. -/
theorem isGMeasure_mfCounterNu :
    IsGMeasure mfCounterTargetRel
      (markovGFunction mfCounterTargetP mfCounterTargetStationaryPMF) mfCounterNu := by
  have hGM : IsGMeasure mfCounterTargetP.val.supportRel
      (markovGFunction mfCounterTargetP mfCounterTargetStationaryPMF)
      (sftMarkovMeasure mfCounterTargetP mfCounterTargetStationaryPMF.toMeasure) :=
    isGMeasure_iff.mpr ⟨inferInstance, isGFunction_mfCounterTarget,
      measurePreserving_oneSidedMarkovShift_sftMarkovMeasure invariant_mfCounterTargetStationaryPMF,
      fun _ hh hb ↦
        integral_sftMarkovMeasure_eq_sftBranchTransferOp mfCounterTargetStationaryPMF_pos hh hb⟩
  exact mfCounterNu_eq_sftMarkovMeasure.symm ▸ hGM

/-- `mfCounterNu` is a $g$-measure (`IsSomeGMeasure`). -/
theorem isSomeGMeasure_mfCounterNu : IsSomeGMeasure mfCounterTargetRel mfCounterNu :=
  ⟨_, isGMeasure_mfCounterNu⟩

/-- No strict `(0, 1)`-valued $g$-function exists on `OneSidedMarkovSpace mfCounterTargetRel`
(since state `1` has unique admissible predecessor `0`, forcing `g(1 0 ...) = 1`). -/
theorem not_exists_isStrictGFunction_mfCounterTarget :
    ¬ ∃ g : OneSidedMarkovSpace mfCounterTargetRel → ℝ,
      IsStrictGFunction mfCounterTargetRel g := by
  rintro ⟨g, hg⟩
  let yAlt : OneSidedMarkovSpace mfCounterTargetRel :=
    ⟨fun n ↦ if n % 2 = 0 then 1 else 0, fun n ↦ by
      rw [mfCounterTargetRel_iff]
      by_cases hn : n % 2 = 0
      · right; dsimp only; rw [ite_eq_right (by omega : (n + 1) % 2 ≠ 0)]
      · left; dsimp only; rw [ite_eq_right hn]⟩
  obtain ⟨b₁, b₂, h12, hb₁, hb₂⟩ :=
    (isStrictGFunction_iff_isGFunction_and_nontrivial_predecessors.mp hg).2 yAlt
  have hy0 : yAlt.1 0 = 1 := rfl
  rw [hy0, mfCounterTargetRel_iff] at hb₁ hb₂
  rcases hb₁ with rfl | h1 <;> [rcases hb₂ with rfl | h2; exact absurd h1 (by decide)]
  · exact h12 rfl
  · exact absurd h2 (by decide)

/-- `mfCounterNu` admits no strict `(0, 1)`-valued $g$-function (`Erratum 1` confirmation). -/
theorem not_exists_isStrictGFunction_mfCounterNu :
    ¬ ∃ g : OneSidedMarkovSpace mfCounterTargetRel → ℝ,
      IsStrictGFunction mfCounterTargetRel g ∧ IsGMeasure mfCounterTargetRel g mfCounterNu :=
  fun ⟨g, hg, _⟩ ↦ not_exists_isStrictGFunction_mfCounterTarget ⟨g, hg⟩

end LumpabilityAndGMeasure

/-! ### 4. Finite-to-One Fibre Structure and Non-Existence of Continuous Disintegration -/

section FiniteToOneAndNonCMD

private lemma fiber_val_of_one {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk : y.1 k = 1) : x.1 k = 1 := by
  have hpi : mfCounterProj (x.1 k) = 1 := ((mem_oneSidedFactorFiber_iff.mp hx) k).trans hk
  generalize hc : x.1 k = c at hpi ⊢; fin_cases c <;> simp at hpi ⊢

private lemma fiber_val_of_two {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk : y.1 k = 2) : x.1 k = 3 := by
  have hpi : mfCounterProj (x.1 k) = 2 := ((mem_oneSidedFactorFiber_iff.mp hx) k).trans hk
  generalize hc : x.1 k = c at hpi ⊢; fin_cases c <;> simp at hpi ⊢

private lemma fiber_val_mem_zero_two {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk : y.1 k = 0) : x.1 k = 0 ∨ x.1 k = 2 := by
  have hpi : mfCounterProj (x.1 k) = 0 := ((mem_oneSidedFactorFiber_iff.mp hx) k).trans hk
  generalize hc : x.1 k = c at hpi ⊢; fin_cases c <;> simp at hpi ⊢

private lemma fiber_step_zero_zero {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk0 : y.1 k = 0) (hk1 : y.1 (k + 1) = 0) : x.1 k = x.1 (k + 1) := by
  have hadm : mfCounterP.val (x.1 k) (x.1 (k + 1)) ≠ 0 := _root_.Matrix.supportRel_iff.mp (x.2 k)
  rcases fiber_val_mem_zero_two hx hk0 with ha | ha <;>
    rcases fiber_val_mem_zero_two hx hk1 with hb | hb <;>
    rw [ha, hb] at hadm ⊢ <;> simp at hadm ⊢

private lemma fiber_step_zero_one {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk0 : y.1 k = 0) (hk1 : y.1 (k + 1) = 1) : x.1 k = 0 := by
  have hadm : mfCounterP.val (x.1 k) (x.1 (k + 1)) ≠ 0 := _root_.Matrix.supportRel_iff.mp (x.2 k)
  rw [fiber_val_of_one hx hk1] at hadm
  rcases fiber_val_mem_zero_two hx hk0 with ha | ha
  · exact ha
  · rw [ha] at hadm; simp at hadm

private lemma fiber_step_zero_two {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {k : ℕ} (hk0 : y.1 k = 0) (hk1 : y.1 (k + 1) = 2) : x.1 k = 2 := by
  have hadm : mfCounterP.val (x.1 k) (x.1 (k + 1)) ≠ 0 := _root_.Matrix.supportRel_iff.mp (x.2 k)
  rw [fiber_val_of_two hx hk1] at hadm
  rcases fiber_val_mem_zero_two hx hk0 with ha | ha
  · rw [ha] at hadm; simp at hadm
  · exact ha

private lemma fiber_eq_of_first_nonzero {y : OneSidedMarkovSpace mfCounterTargetRel}
    {x₁ x₂ : OneSidedMarkovSpace mfCounterP.val.supportRel}
    (hx₁ : x₁ ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    (hx₂ : x₂ ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {n m : ℕ} (hmn : n ≤ m) (h0 : ∀ k, n ≤ k → k < m → y.1 k = 0) (hm : y.1 m ≠ 0) :
    x₁.1 n = x₂.1 n := by
  obtain ⟨d, hdm⟩ := Nat.exists_eq_add_of_le hmn
  induction d generalizing n with
  | zero =>
    have hn_ne : y.1 n ≠ 0 := by convert hm using 2; omega
    have hy12 : y.1 n = 1 ∨ y.1 n = 2 := by
      generalize hc : y.1 n = c at hn_ne ⊢; fin_cases c <;> simp at hn_ne ⊢
    rcases hy12 with h1 | h2
    · exact (fiber_val_of_one hx₁ h1).trans (fiber_val_of_one hx₂ h1).symm
    · exact (fiber_val_of_two hx₁ h2).trans (fiber_val_of_two hx₂ h2).symm
  | succ d ih =>
    have hn0 : y.1 n = 0 := h0 n le_rfl (by omega)
    by_cases h1 : y.1 (n + 1) = 0
    · rw [fiber_step_zero_zero hx₁ hn0 h1, fiber_step_zero_zero hx₂ hn0 h1]
      exact ih (by omega) (fun k hk1 hk2 ↦ h0 k (by omega) hk2) (by omega)
    · have hy12 : y.1 (n + 1) = 1 ∨ y.1 (n + 1) = 2 := by
        generalize hc : y.1 (n + 1) = c at h1 ⊢; fin_cases c <;> simp at h1 ⊢
      rcases hy12 with h | h
      · exact (fiber_step_zero_one hx₁ hn0 h).trans (fiber_step_zero_one hx₂ hn0 h).symm
      · exact (fiber_step_zero_two hx₁ hn0 h).trans (fiber_step_zero_two hx₂ hn0 h).symm

private lemma fiber_tail_const_of_forall_zero {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
    {y : OneSidedMarkovSpace mfCounterTargetRel}
    (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y)
    {n : ℕ} (h0 : ∀ m ≥ n, y.1 m = 0) {m : ℕ} (hm : n ≤ m) : x.1 m = x.1 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← add_assoc, ← fiber_step_zero_zero hx (h0 (n + d) (by omega)) (h0 (n + d + 1) (by omega)),
      ih (Nat.le_add_right n d)]

/-- When `y` does not end in `0^∞`, its fibre under `oneSidedFactorMap mfCounterProj` consists of a
unique preimage `mfCounterLiftZero y` (`main.tex`, lines 1035–1036). -/
theorem oneSidedFactorFiber_mfCounter_unique_of_not_eventually_zero
    (y : OneSidedMarkovSpace mfCounterTargetRel) (hy : ∀ n, ∃ m ≥ n, y.1 m ≠ 0) :
    ∃! x, x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y := by
  classical
  refine ⟨mfCounterLiftZero y, mfCounterLift_mem_fiber 0 (Or.inl rfl) y, fun x hx ↦
    Subtype.ext (funext fun k ↦ ?_)⟩
  have hm := Nat.find_spec (hy k)
  exact fiber_eq_of_first_nonzero hx (mfCounterLift_mem_fiber 0 (Or.inl rfl) y) hm.1
    (fun r hr1 hr2 ↦ by
      by_contra hr_ne; exact Nat.lt_le_asymm hr2 (Nat.find_min' (hy k) ⟨hr1, hr_ne⟩))
    hm.2

/-- When `y` ends in `0^∞`, its fibre under `oneSidedFactorMap mfCounterProj` consists of the two
distinct sequences `mfCounterLiftZero y` and `mfCounterLiftTwo y` (`main.tex`, lines 1037–1038). -/
theorem oneSidedFactorFiber_mfCounter_eq_pair_of_eventually_zero
    (y : OneSidedMarkovSpace mfCounterTargetRel) (hy : ∃ n, ∀ m ≥ n, y.1 m = 0) :
    mfCounterLiftZero y ≠ mfCounterLiftTwo y ∧
      oneSidedFactorFiber mfCounterProj mfCounterProj_mem y =
        {mfCounterLiftZero y, mfCounterLiftTwo y} := by
  classical
  obtain ⟨n, hn⟩ := hy
  refine ⟨fun heq ↦ ?_, Set.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
  · have h0 := congrArg (fun x : OneSidedMarkovSpace mfCounterP.val.supportRel ↦ x.1 n) heq
    rw [mfCounterLiftZero_val_of_forall_zero y hn, mfCounterLiftTwo_val_of_forall_zero y hn] at h0
    exact absurd h0 (by decide)
  · have hmatch (z : OneSidedMarkovSpace mfCounterP.val.supportRel)
        (hzf : z ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem y) (hxz : x.1 n = z.1 n) :
        x = z := by
      refine Subtype.ext (funext fun k ↦ ?_)
      by_cases hex : ∃ m ≥ k, y.1 m ≠ 0
      · have hm := Nat.find_spec hex
        exact fiber_eq_of_first_nonzero hx hzf hm.1
          (fun r hr1 hr2 ↦ by
            by_contra hr_ne; exact Nat.lt_le_asymm hr2 (Nat.find_min' hex ⟨hr1, hr_ne⟩))
          hm.2
      · push Not at hex
        rw [← fiber_tail_const_of_forall_zero hx hex (le_max_left k n),
          fiber_tail_const_of_forall_zero hx hn (le_max_right k n), hxz,
          ← fiber_tail_const_of_forall_zero hzf hn (le_max_right k n),
          fiber_tail_const_of_forall_zero hzf hex (le_max_left k n)]
    rcases fiber_val_mem_zero_two hx (hn n le_rfl) with hxn | hxn
    · exact Or.inl (hmatch _ (mfCounterLift_mem_fiber 0 (Or.inl rfl) y)
        (hxn.trans (mfCounterLiftZero_val_of_forall_zero y hn).symm))
    · exact Or.inr (hmatch _ (mfCounterLift_mem_fiber 2 (Or.inr rfl) y)
        (hxn.trans (mfCounterLiftTwo_val_of_forall_zero y hn).symm))
  · rcases hx with rfl | rfl
    · exact mfCounterLift_mem_fiber 0 (Or.inl rfl) y
    · exact mfCounterLift_mem_fiber 2 (Or.inr rfl) y

/-- Every fibre of `oneSidedFactorMap mfCounterProj mfCounterProj_mem` is finite with cardinality
`≤ 2` (`main.tex`, lines 1032–1038). -/
theorem oneSidedFactorFiber_mfCounter_card_le_two (y : OneSidedMarkovSpace mfCounterTargetRel) :
    (oneSidedFactorFiber mfCounterProj mfCounterProj_mem y).Finite ∧
      (oneSidedFactorFiber mfCounterProj mfCounterProj_mem y).ncard ≤ 2 := by
  by_cases hy : ∃ n, ∀ m ≥ n, y.1 m = 0
  · rw [(oneSidedFactorFiber_mfCounter_eq_pair_of_eventually_zero y hy).2]
    exact ⟨Set.toFinite _, (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])⟩
  · push Not at hy
    obtain ⟨x, hx, huniq⟩ := oneSidedFactorFiber_mfCounter_unique_of_not_eventually_zero y hy
    have heq : oneSidedFactorFiber mfCounterProj mfCounterProj_mem y = {x} :=
      Set.ext fun z ↦ ⟨fun hz ↦ huniq z hz, fun hz ↦ hz ▸ hx⟩
    rw [heq]
    exact ⟨Set.finite_singleton x, by simp⟩

/-- `mfCounterNu` has full topological support `Set.univ` (so every nonempty cylinder `[a^n b]` and
`[a^n c]` has positive `mfCounterNu`-measure, `main.tex`, line 1044). -/
theorem support_mfCounterNu : Measure.support mfCounterNu = Set.univ := by
  have hsup : Measure.support
      (sftMarkovMeasure mfCounterTargetP mfCounterTargetStationaryPMF.toMeasure) = Set.univ := by
    rw [mfCounterTargetStationaryPMF_eq]
    exact support_sftMarkovMeasure_stationaryPMF isIrreducible_mfCounterTargetP
  exact mfCounterNu_eq_sftMarkovMeasure.symm ▸ hsup

/-- **Non-existence of continuous measure disintegration (`main.tex`, lines 1039–1044)**:
`mfCounterMu` admits no continuous measure disintegration along `mfCounterProj` (discontinuity at
`z = 0^∞`). -/
theorem not_exists_isContinuousDisintegration_mfCounter :
    ¬ ∃ μy, IsContinuousDisintegration mfCounterProj mfCounterProj_mem mfCounterMu μy := by
  rintro ⟨μy, hCMD⟩
  let s₀ : Set (OneSidedMarkovSpace mfCounterP.val.supportRel) :=
    oneSidedCylinder mfCounterP.val.supportRel (Fin.cons 0 Fin.elim0)
  let f : C(OneSidedMarkovSpace mfCounterP.val.supportRel, ℝ) :=
    ⟨s₀.indicator fun _ ↦ 1, continuous_indicator_of_isClopen (isClopen_oneSidedCylinder _ _)⟩
  have hf_int (y : OneSidedMarkovSpace mfCounterTargetRel) :
      ∫ x, f x ∂(μy y) = (μy y).real s₀ :=
    integral_indicator_one (measurableSet_oneSidedCylinder _ _)
  let z : OneSidedMarkovSpace mfCounterTargetRel :=
    ⟨fun _ ↦ 0, fun _ ↦ (mfCounterTargetRel_iff _ _).mpr (Or.inl rfl)⟩
  let seq (c : Fin 3) (n : ℕ) : OneSidedMarkovSpace mfCounterTargetRel :=
    ⟨fun k ↦ if k = n + 1 then c else 0, fun k ↦ by
      rw [mfCounterTargetRel_iff]
      by_cases hk : k = n + 1
      · right; dsimp only; rw [ite_eq_right (by omega)]
      · left; dsimp only; rw [ite_eq_right hk]⟩
  have htend (c : Fin 3) : Tendsto (seq c) atTop (𝓝 z) :=
    tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun k ↦
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k, fun n hn ↦ by
        symm; change (if k = n + 1 then c else 0) = 0; rw [ite_eq_right (by omega)]⟩))
  have hfib_zero (c : Fin 3) (hc : c ≠ 0) (n : ℕ)
      {x : OneSidedMarkovSpace mfCounterP.val.supportRel}
      (hx : x ∈ oneSidedFactorFiber mfCounterProj mfCounterProj_mem (seq c n)) :
      x.1 0 = if c = 1 then 0 else 2 := by
    have h0 : ∀ k, 0 ≤ k → k < n + 1 → (seq c n).1 k = 0 := fun k _ hk ↦ by
      change (if k = n + 1 then c else 0) = 0; rw [ite_eq_right hk.ne]
    have hm : (seq c n).1 (n + 1) ≠ 0 := by
      change (if n + 1 = n + 1 then c else 0) ≠ 0; simp [hc]
    have hx0 := fiber_eq_of_first_nonzero hx (mfCounterLift_mem_fiber 0 (Or.inl rfl) (seq c n))
      (Nat.zero_le (n + 1)) h0 hm
    have hl : (mfCounterLiftZero (seq c n)).1 0 = if c = 1 then 0 else 2 := by
      rw [mfCounterLiftZero_val_of_first_nonzero (seq c n) (Nat.zero_le (n + 1)) h0 hm,
        ite_eq_right_iff.mpr (by omega)]
      change (if (if n + 1 = n + 1 then c else 0) = 1 then (0 : Fin 4) else 2) = _; simp
    exact hx0.trans hl
  have hval₁ (n : ℕ) : ∫ x, f x ∂(μy (seq 1 n)) = 1 := by
    have hsub : oneSidedFactorFiber mfCounterProj mfCounterProj_mem (seq 1 n) ⊆ s₀ := fun x hx ↦ by
      rw [mem_oneSidedCylinder_iff, Fin.forall_fin_one]; simpa using hfib_zero 1 (by decide) n hx
    have _ := hCMD.1.isProbabilityMeasure (seq 1 n)
    have hμ1 : μy (seq 1 n) s₀ = 1 :=
      le_antisymm prob_le_one (hCMD.1.fiber_eq_one (seq 1 n) ▸ measure_mono hsub)
    rw [hf_int]; simp [Measure.real, hμ1]
  have hval₂ (n : ℕ) : ∫ x, f x ∂(μy (seq 2 n)) = 0 := by
    have hsub : s₀ ⊆ (oneSidedFactorFiber mfCounterProj mfCounterProj_mem (seq 2 n))ᶜ :=
        fun x hxs hxf ↦ by
      rw [mem_oneSidedCylinder_iff, Fin.forall_fin_one] at hxs
      exact absurd (hxs.symm.trans (by simpa using hfib_zero 2 (by decide) n hxf)) (by decide)
    have hμ0 : μy (seq 2 n) s₀ = 0 :=
      le_antisymm ((measure_mono hsub).trans (le_of_eq (hCMD.1.fiber_compl_eq_zero (seq 2 n))))
        zero_le
    rw [hf_int]; simp [Measure.real, hμ0]
  have hcont := hCMD.2 f
  have hc₁ : ∫ x, f x ∂(μy z) = 1 := tendsto_nhds_unique (hcont.continuousAt.tendsto.comp
    (htend 1)) (tendsto_const_nhds.congr fun n ↦ (hval₁ n).symm)
  have hc₂ : ∫ x, f x ∂(μy z) = 0 := tendsto_nhds_unique (hcont.continuousAt.tendsto.comp
    (htend 2)) (tendsto_const_nhds.congr fun n ↦ (hval₂ n).symm)
  exact one_ne_zero (hc₁.symm.trans hc₂)

end FiniteToOneAndNonCMD

/-! ### 5. Characteristic Polynomial, Perron Eigenvalue, Entropy, and Variational Principle -/

section EntropyAndSpectrum

/-- Characteristic polynomial of `mfCounterZeroOne` in factored form (`main.tex`, line 1057). -/
theorem charpoly_mfCounterZeroOne :
    mfCounterZeroOne.charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X - 2) := by
  change mfCounterZeroOne.charmatrix.det = _
  rw [_root_.Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp_rw [_root_.Matrix.det_fin_three, _root_.Matrix.submatrix_apply,
    _root_.Matrix.charmatrix_apply, _root_.Matrix.diagonal_apply, mfCounterZeroOne_apply]
  simp [Fin.succAbove]
  ring

/-- Characteristic polynomial of `mfCounterZeroOne` in expanded form:
`λ^4 - 2λ^3 - λ^2 + 2λ` (`main.tex`, line 1057). -/
theorem charpoly_mfCounterZeroOne_expanded :
    mfCounterZeroOne.charpoly =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [charpoly_mfCounterZeroOne]; ring

/-- Characteristic polynomial of `_root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel`. -/
theorem charpoly_transitionMatrix_mfCounter :
    (_root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X + 1) * (Polynomial.X - 2) := by
  rw [transitionMatrix_supportRel_mfCounterP, charpoly_mfCounterZeroOne]

/-- Perron–Frobenius eigenvalue of `mfCounterZeroOne` at potential `0` equals `2`
(`main.tex`, line 1057). -/
theorem ruelleEigenvalue_mfCounterZeroOne :
    _root_.Matrix.ruelleEigenvalue isIrreducible_mfCounterZeroOne 0 = 2 := by
  symm
  refine _root_.Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg
    isIrreducible_mfCounterZeroOne 0 (v := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun h ↦ one_ne_zero (congrFun h 0)) ?_
  rw [_root_.Matrix.ruelleMatrix_zero_potential]
  ext i
  simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four, mfCounterZeroOne_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  fin_cases i <;> norm_num

/-- Perron–Frobenius eigenvalue of `_root_.Matrix.transitionMatrix ℝ mfCounterP.val.supportRel`
equals `2`. -/
theorem ruelleEigenvalue_mfCounter :
    _root_.Matrix.ruelleEigenvalue isPrimitive_mfCounter.isIrreducible 0 = 2 := by
  symm
  refine _root_.Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg
    isPrimitive_mfCounter.isIrreducible 0 (v := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (fun h ↦ one_ne_zero (congrFun h 0)) ?_
  rw [_root_.Matrix.ruelleMatrix_zero_potential, transitionMatrix_supportRel_mfCounterP]
  ext i
  simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_four, mfCounterZeroOne_apply,
    Pi.smul_apply, smul_eq_mul, mul_one]
  fin_cases i <;> norm_num

/-- Perron–Frobenius eigenvalue of `_root_.Matrix.transitionMatrix ℝ mfCounterTargetRel` equals
`2` (right eigenvector `![2, 1, 1]`). -/
theorem ruelleEigenvalue_mfCounterTarget :
    _root_.Matrix.ruelleEigenvalue isPrimitive_mfCounterTarget.isIrreducible 0 = 2 := by
  classical
  symm
  let v : Fin 3 → ℝ := ![2, 1, 1]
  refine _root_.Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg
    isPrimitive_mfCounterTarget.isIrreducible 0 (v := v)
    (fun i ↦ by fin_cases i <;> norm_num [v])
    (fun h ↦ by have h0 := congrFun h 0; norm_num [v] at h0) ?_
  rw [_root_.Matrix.ruelleMatrix_zero_potential]
  ext i
  simp only [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    _root_.Matrix.transitionMatrix_apply, mfCounterTargetRel_iff, v]
  fin_cases i <;> simp; norm_num

private lemma kolmogorovSinaiEntropy_sftMarkovMeasure_eq {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [BorelSpace A] {P : _root_.Matrix.rowStochastic ℝ≥0 A} {p : PMF A}
    (hp_inv : (_root_.Matrix.rowStochastic.toKernel P).Invariant p.toMeasure)
    (hp_pos : ∀ a : A, 0 < p a) :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift P.val.supportRel)
        (sftMarkovMeasure P p.toMeasure) =
      ENNReal.ofReal (∑ a : A, ∑ b : A, (p a).toReal * Real.negMulLog (P.val a b : ℝ)) := by
  classical
  let T := P.val.supportRel
  let μ := sftMarkovMeasure P p.toMeasure
  have hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ :=
    measurePreserving_oneSidedMarkovShift_sftMarkovMeasure hp_inv
  have hG : IsGFunction T (markovGFunction P p) :=
    isGFunction_iff.mpr ⟨continuous_markovGFunction P p, markovGFunction_mem_Ioc hp_inv hp_pos,
      sftBranchTransferOp_markovGFunction_one hp_inv hp_pos⟩
  have hGM : IsGMeasure T (markovGFunction P p) μ :=
    isGMeasure_iff.mpr ⟨inferInstance, hG, hmp, fun _ hh hb ↦
      integral_sftMarkovMeasure_eq_sftBranchTransferOp hp_pos hh hb⟩
  have hbr := (isGMeasure_iff_branchCondProb hG hmp).mp hGM
  have htoReal : (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ).toReal =
      ∑ a : A, ∑ b : A, (p b).toReal * Real.negMulLog (markovBackwardRatio P p a b) := by
    rw [kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hmp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_congr_ae ((hbr a).mono fun x hx ↦ congrArg Real.negMulLog hx)]
    have huniv : (Set.univ : Set (OneSidedMarkovSpace T)) =
        ⋃ b ∈ (Finset.univ : Finset A), oneSidedAtomSet T b := by ext x; simp [oneSidedAtomSet_def]
    have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (oneSidedAtomSet T) :=
      fun b₁ _ b₂ _ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne ((mem_oneSidedAtomSet_iff.mp hx₁).symm.trans (mem_oneSidedAtomSet_iff.mp hx₂))
    have hint : Integrable
        (fun x ↦ Real.negMulLog (branchWeight T (markovGFunction P p) a x)) μ :=
      Integrable.of_bound
        ((Real.continuous_negMulLog.measurable.comp
          (measurable_branchWeight (continuous_markovGFunction P p).measurable
            a)).aestronglyMeasurable)
        (∑ b : A, |Real.negMulLog (markovBackwardRatio P p a b)|)
        (Eventually.of_forall fun x ↦ by
          rw [branchWeight_markovGFunction, Real.norm_eq_abs]
          exact Finset.single_le_sum (f := fun b ↦ |Real.negMulLog (markovBackwardRatio P p a b)|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (x.1 0)))
    rw [← setIntegral_univ, huniv, MeasureTheory.integral_biUnion_finset Finset.univ
      (fun b _ ↦ measurableSet_oneSidedAtomSet T b) hdisj (fun _ _ ↦ hint.integrableOn)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfun : ∫ x in oneSidedAtomSet T b,
          Real.negMulLog (branchWeight T (markovGFunction P p) a x) ∂μ =
        ∫ _ in oneSidedAtomSet T b, Real.negMulLog (markovBackwardRatio P p a b) ∂μ :=
      setIntegral_congr_fun (measurableSet_oneSidedAtomSet T b) fun x hx ↦ by
        rw [branchWeight_markovGFunction, mem_oneSidedAtomSet_iff.mp hx]
    have hpre : oneSidedAtomSet T b = oneSidedCylinder T (Fin.cons b Fin.elim0 : Fin 1 → A) := by
      ext x; simp [mem_oneSidedAtomSet_iff, mem_oneSidedCylinder_iff, Fin.forall_fin_one]
    rw [hfun, setIntegral_const, smul_eq_mul, Measure.real, hpre,
      sftMarkovMeasure_oneSidedCylinder_cons, Fin.prod_univ_zero, mul_one,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have hterm (a b : A) : (p b).toReal * Real.negMulLog (markovBackwardRatio P p a b) =
      (p a).toReal * Real.negMulLog (P.val a b : ℝ) -
        (p a).toReal * (P.val a b : ℝ) * Real.log (p a).toReal +
        (p a).toReal * (P.val a b : ℝ) * Real.log (p b).toReal := by
    by_cases hPab : P.val a b = 0
    · simp [markovBackwardRatio_apply, hPab]
    · have hpa := ENNReal.toReal_pos (hp_pos a).ne' (p.apply_ne_top a)
      have hpb := ENNReal.toReal_pos (hp_pos b).ne' (p.apply_ne_top b)
      have hP : 0 < (P.val a b : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hPab)
      simp only [markovBackwardRatio_apply, Real.negMulLog_def]
      rw [Real.log_div (mul_pos hpa hP).ne' hpb.ne', Real.log_mul hpa.ne' hP.ne']
      field_simp [hpb.ne']; ring
  have hrow (a : A) : ∑ b : A, (P.val a b : ℝ) = 1 :=
    mod_cast (mem_rowStochastic_iff_sum.mp P.2).2 a
  have hstat (b : A) : ∑ a : A, (p a).toReal * (P.val a b : ℝ) = (p b).toReal := by
    have h0 := congrArg (fun f : A → ℝ≥0 ↦ (f b : ℝ))
      ((invariant_toKernel_toMeasure_iff_vecMul P p).mp hp_inv)
    simp only [_root_.Matrix.vecMul, dotProduct, NNReal.coe_sum, NNReal.coe_mul] at h0
    simpa only [← ENNReal.coe_toReal, ENNReal.coe_toNNReal (p.apply_ne_top _)] using h0
  have hsum_sub : (∑ a : A, ∑ b : A, (p a).toReal * (P.val a b : ℝ) * Real.log (p a).toReal) =
      ∑ a : A, (p a).toReal * Real.log (p a).toReal :=
    Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum, hrow a, mul_one]
  have hsum_add : (∑ a : A, ∑ b : A, (p a).toReal * (P.val a b : ℝ) * Real.log (p b).toReal) =
      ∑ b : A, (p b).toReal * Real.log (p b).toReal := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_mul, hstat b]
  have hsum_eq : (∑ a : A, ∑ b : A, (p b).toReal * Real.negMulLog (markovBackwardRatio P p a b)) =
      ∑ a : A, ∑ b : A, (p a).toReal * Real.negMulLog (P.val a b : ℝ) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_sub, hsum_add, sub_add_cancel]
  rw [← ENNReal.ofReal_toReal (kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top hmp).ne,
    htoReal, hsum_eq]

/-- Kolmogorov–Sinai entropy of `mfCounterMu` equals `log 2` (`main.tex`, lines 1058–1061). -/
theorem kolmogorovSinaiEntropy_mfCounterMu :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift mfCounterP.val.supportRel)
        mfCounterMu =
      ENNReal.ofReal (Real.log 2) := by
  rw [mfCounterMu_def, kolmogorovSinaiEntropy_sftMarkovMeasure_eq
    invariant_mfCounterStationaryPMF mfCounterStationaryPMF_pos]
  congr 1
  have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
  simp only [Fin.sum_univ_four, mfCounterStationaryPMF_apply, ENNReal.coe_toReal,
    mfCounterP_val_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    NNReal.coe_zero, Real.negMulLog_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [hhalf]; ring

/-- Kolmogorov–Sinai entropy of `mfCounterNu` equals `log 2` (`main.tex`, lines 1061–1062). -/
theorem kolmogorovSinaiEntropy_mfCounterNu :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift mfCounterTargetRel) mfCounterNu =
      ENNReal.ofReal (Real.log 2) := by
  have hnu : MeasureTheory.kolmogorovSinaiEntropy
        (oneSidedMarkovShift mfCounterTargetP.val.supportRel)
        (sftMarkovMeasure mfCounterTargetP mfCounterTargetStationaryPMF.toMeasure) =
      ENNReal.ofReal (Real.log 2) := by
    rw [kolmogorovSinaiEntropy_sftMarkovMeasure_eq
      invariant_mfCounterTargetStationaryPMF mfCounterTargetStationaryPMF_pos]
    congr 1
    have hhalf : Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      simp only [Real.negMulLog_def, one_div, Real.log_inv]; ring
    have hquarter : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
      simp only [Real.negMulLog_def]
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num; ring
    simp only [Fin.sum_univ_three, mfCounterTargetStationaryPMF_apply, ENNReal.coe_toReal,
      mfCounterTargetP_val_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      NNReal.coe_zero, Real.negMulLog_zero, NNReal.coe_one, Real.negMulLog_one,
      NNReal.coe_ofNat, NNReal.coe_div]
    rw [hhalf, hquarter]; ring
  exact mfCounterNu_eq_sftMarkovMeasure.symm ▸ hnu

private lemma sftTopologicalPressure_zero_eq_log_two {ι : Type*} [Fintype ι]
    {T : ι → ι → Prop} (hne : Nonempty (OneSidedMarkovSpace T)) {u : ι → ℝ} (cmin cmax : ℝ)
    (hcmin : 0 < cmin) (hcmax : 0 < cmax) (hlo : ∀ i, cmin ≤ u i) (hhi : ∀ i, u i ≤ cmax)
    (heig : u ᵥ* _root_.Matrix.transitionMatrix ℝ T = (2 : ℝ) • u) :
    sftTopologicalPressure T 0 = Real.log 2 := by
  classical
  have : Nonempty (OneSidedMarkovSpace T) := hne
  let M := _root_.Matrix.transitionMatrix ℝ T
  have heig_pow (k : ℕ) : u ᵥ* M ^ k = ((2 : ℝ) ^ k) • u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← _root_.Matrix.vecMul_vecMul, ih, _root_.Matrix.smul_vecMul, heig,
        smul_smul, ← pow_succ]
  let vlo : ι → ℝ := (1 / cmax) • u
  let vhi : ι → ℝ := (1 / cmin) • u
  have hvlo_nn (b : ι) : 0 ≤ vlo b := mul_nonneg (by positivity) (hcmin.le.trans (hlo b))
  have hvhi_nn (b : ι) : 0 ≤ vhi b := mul_nonneg (by positivity) (hcmin.le.trans (hlo b))
  have hvlo_le (y : OneSidedMarkovSpace T) : vlo (y.1 0) ≤ 1 := by
    change (1 / cmax) * u (y.1 0) ≤ 1
    rw [one_div_mul_eq_div, div_le_one hcmax]
    exact hhi (y.1 0)
  have hvhi_ge (y : OneSidedMarkovSpace T) : 1 ≤ vhi (y.1 0) := by
    change 1 ≤ (1 / cmin) * u (y.1 0)
    rw [one_div_mul_eq_div, one_le_div hcmin]
    exact hlo (y.1 0)
  have hop : sftTransferOp T 0 =
      sftBranchTransferOp T (fun y ↦ Real.exp ((0 : OneSidedMarkovSpace T → ℝ) y)) :=
    funext fun φ ↦ funext fun z ↦ sftTransferOp_apply T 0 φ z
  have hpart_bounds (k : ℕ) : (cmin / cmax) * (2 : ℝ) ^ k ≤ sftPartitionSum T 0 k ∧
      sftPartitionSum T 0 k ≤ (cmax / cmin) * (2 : ℝ) ^ k := by
    have hx_bounds (x : OneSidedMarkovSpace T) :
        (cmin / cmax) * (2 : ℝ) ^ k ≤ (sftTransferOp T 0)^[k] (fun _ ↦ 1) x ∧
          (sftTransferOp T 0)^[k] (fun _ ↦ 1) x ≤ (cmax / cmin) * (2 : ℝ) ^ k := by
      have hb := sftBranchTransferOp_iterate_vecMul_bounds (T := T) (ψ := 0) (f := fun _ ↦ 1)
        (B := 0) (fun _ ↦ by simp) hvlo_nn hvhi_nn hvlo_le hvhi_ge k x
      rw [← hop] at hb; simp only [mul_zero, Real.exp_zero, one_mul] at hb
      have hlo_v : (cmin / cmax) * (2 : ℝ) ^ k ≤ (vlo ᵥ* M ^ k) (x.1 0) := by
        dsimp [vlo]; rw [_root_.Matrix.smul_vecMul, heig_pow k, Pi.smul_apply, smul_eq_mul]
        calc (cmin / cmax) * (2 : ℝ) ^ k = (1 / cmax) * ((2 : ℝ) ^ k * cmin) := by ring
          _ ≤ (1 / cmax) * ((2 : ℝ) ^ k * u (x.1 0)) := by gcongr; exact hlo _
      have hhi_v : (vhi ᵥ* M ^ k) (x.1 0) ≤ (cmax / cmin) * (2 : ℝ) ^ k := by
        dsimp [vhi]; rw [_root_.Matrix.smul_vecMul, heig_pow k, Pi.smul_apply, smul_eq_mul]
        calc (1 / cmin) * ((2 : ℝ) ^ k * u (x.1 0)) ≤ (1 / cmin) * ((2 : ℝ) ^ k * cmax) := by
              gcongr; exact hhi _
          _ = (cmax / cmin) * (2 : ℝ) ^ k := by ring
      exact ⟨hlo_v.trans hb.1, hb.2.trans hhi_v⟩
    rw [sftPartitionSum_def]; obtain ⟨x₀⟩ := hne
    have hbdd : BddAbove (Set.range fun x : OneSidedMarkovSpace T ↦
        (sftTransferOp T 0)^[k] (fun _ ↦ 1) x) :=
      ⟨(cmax / cmin) * (2 : ℝ) ^ k, by rintro _ ⟨x, rfl⟩; exact (hx_bounds x).2⟩
    exact ⟨(hx_bounds x₀).1.trans (le_csSup hbdd ⟨x₀, rfl⟩),
      csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact (hx_bounds x).2)⟩
  have htend (c : ℝ) : Tendsto (fun k : ℕ ↦ Real.log c / k + Real.log 2) atTop (𝓝 (Real.log 2)) :=
    by simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add_const (Real.log 2)
  refine sftTopologicalPressure_eq_of_tendsto
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' (htend (cmin / cmax)) (htend (cmax / cmin)) ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog := Real.log_le_log (by positivity : 0 < (cmin / cmax) * (2 : ℝ) ^ k)
      (hpart_bounds k).1
    rw [Real.log_mul (div_pos hcmin hcmax).ne' (by positivity), Real.log_pow] at hlog
    rw [show Real.log (cmin / cmax) / k + Real.log 2 =
      (Real.log (cmin / cmax) + k * Real.log 2) / k by field_simp [hk_pos.ne']]
    exact div_le_div_of_nonneg_right hlog hk_pos.le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hlog := Real.log_le_log (lt_of_lt_of_le (by positivity : 0 < (cmin / cmax) * (2 : ℝ) ^ k)
      (hpart_bounds k).1) (hpart_bounds k).2
    rw [Real.log_mul (div_pos hcmax hcmin).ne' (by positivity), Real.log_pow] at hlog
    rw [show Real.log (cmax / cmin) / k + Real.log 2 =
      (Real.log (cmax / cmin) + k * Real.log 2) / k by field_simp [hk_pos.ne']]
    exact div_le_div_of_nonneg_right hlog hk_pos.le

/-- Topological pressure (entropy) of the 4-state SFT at zero potential equals `log 2`
(`main.tex`, line 1057). -/
theorem sftTopologicalPressure_mfCounter :
    sftTopologicalPressure mfCounterP.val.supportRel 0 = Real.log 2 := by
  let z₀ : OneSidedMarkovSpace mfCounterP.val.supportRel :=
    ⟨fun _ ↦ 0, fun _ ↦ by rw [_root_.Matrix.supportRel_iff]; simp⟩
  let u : Fin 4 → ℝ := ![2, 1, 2, 1]
  refine sftTopologicalPressure_zero_eq_log_two ⟨z₀⟩ (u := u) 1 2 one_pos two_pos
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun i ↦ by fin_cases i <;> norm_num [u]) ?_
  ext j
  rw [transitionMatrix_supportRel_mfCounterP]
  simp only [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_four, mfCounterZeroOne_apply, u]
  fin_cases j <;> simp <;> norm_num

/-- Topological pressure (entropy) of the 3-state factor SFT at zero potential equals `log 2`. -/
theorem sftTopologicalPressure_mfCounterTarget :
    sftTopologicalPressure mfCounterTargetRel 0 = Real.log 2 := by
  classical
  let z₀ : OneSidedMarkovSpace mfCounterTargetRel :=
    ⟨fun _ ↦ 0, fun _ ↦ (mfCounterTargetRel_iff _ _).mpr (Or.inl rfl)⟩
  let u : Fin 3 → ℝ := ![2, 1, 1]
  refine sftTopologicalPressure_zero_eq_log_two ⟨z₀⟩ (u := u) 1 2 one_pos two_pos
    (fun i ↦ by fin_cases i <;> norm_num [u]) (fun i ↦ by fin_cases i <;> norm_num [u]) ?_
  ext j
  simp only [_root_.Matrix.vecMul, dotProduct, Fin.sum_univ_three,
    _root_.Matrix.transitionMatrix_apply, mfCounterTargetRel_iff, u]
  fin_cases j <;> simp; norm_num

private lemma akmEntropy_eq_log_two_of_pressure {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι] [BorelSpace ι]
    {T : ι → ι → Prop} (hprim : (_root_.Matrix.transitionMatrix ℝ T).IsPrimitive)
    (hpress : sftTopologicalPressure T 0 = Real.log 2)
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hks : MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ =
      ENNReal.ofReal (Real.log 2)) :
    akmEntropy (oneSidedMarkovShift T) Set.univ = (Real.log 2 : EReal) := by
  have : Nonempty (OneSidedMarkovSpace T) := nonempty_of_isProbabilityMeasure μ
  have _ : μ.Regular := inferInstance
  refine le_antisymm ?_ ?_
  · rw [variationalPrinciple_akmEntropy (continuous_oneSidedMarkovShift T)]
    refine iSup₂_le fun ν _ ↦ iSup₂_le fun _ hν ↦ ?_
    have hle : (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) ν).toReal ≤
        Real.log 2 := by
      rw [← measureFreeEnergy_zero (oneSidedMarkovShift T) ν, ← hpress]
      exact measureFreeEnergy_oneSided_le_sftTopologicalPressure hprim
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        (isOneSidedHolder_zero (by norm_num)) hν
    rw [← ENNReal.ofReal_toReal (kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top hν).ne,
      EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, EReal.coe_le_coe_iff]
    exact hle
  · have hle := kolmogorovSinaiEntropy_le_akmEntropy (continuous_oneSidedMarkovShift T) hmp
    rwa [hks, EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num))] at hle

/-- Topological (`akmEntropy`) entropy of `oneSidedMarkovShift mfCounterP.val.supportRel` equals
`log 2` (`main.tex`, lines 1057–1061). -/
theorem akmEntropy_mfCounter :
    akmEntropy (oneSidedMarkovShift mfCounterP.val.supportRel) Set.univ = (Real.log 2 : EReal) :=
  akmEntropy_eq_log_two_of_pressure isPrimitive_mfCounter sftTopologicalPressure_mfCounter
    (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure invariant_mfCounterStationaryPMF)
    kolmogorovSinaiEntropy_mfCounterMu

/-- Topological (`akmEntropy`) entropy of `oneSidedMarkovShift mfCounterTargetRel` equals `log 2`
(`main.tex`, lines 1061–1062). -/
theorem akmEntropy_mfCounterTarget :
    akmEntropy (oneSidedMarkovShift mfCounterTargetRel) Set.univ = (Real.log 2 : EReal) :=
  akmEntropy_eq_log_two_of_pressure isPrimitive_mfCounterTarget
    sftTopologicalPressure_mfCounterTarget
    (mfCounterNu_eq_sftMarkovMeasure.symm ▸
      measurePreserving_oneSidedMarkovShift_sftMarkovMeasure invariant_mfCounterTargetStationaryPMF)
    kolmogorovSinaiEntropy_mfCounterNu

/-- Topological (`coverEntropy`) entropy of `oneSidedMarkovShift mfCounterP.val.supportRel` equals
`log 2` (`main.tex`, lines 1057–1061). -/
theorem coverEntropy_mfCounter :
    let _ : UniformSpace (OneSidedMarkovSpace mfCounterP.val.supportRel) :=
      uniformSpaceOfCompactR1
    coverEntropy (oneSidedMarkovShift mfCounterP.val.supportRel) Set.univ =
      (Real.log 2 : EReal) := by
  dsimp only
  rw [← @akmEntropy_eq_coverEntropy _ uniformSpaceOfCompactR1 _ _ isCompact_univ
    (Set.mapsTo_univ _ _)]
  exact akmEntropy_mfCounter

/-- Topological (`coverEntropy`) entropy of `oneSidedMarkovShift mfCounterTargetRel` equals
`log 2` (`main.tex`, lines 1061–1062). -/
theorem coverEntropy_mfCounterTarget :
    let _ : UniformSpace (OneSidedMarkovSpace mfCounterTargetRel) := uniformSpaceOfCompactR1
    coverEntropy (oneSidedMarkovShift mfCounterTargetRel) Set.univ = (Real.log 2 : EReal) := by
  dsimp only
  rw [← @akmEntropy_eq_coverEntropy _ uniformSpaceOfCompactR1 _ _ isCompact_univ
    (Set.mapsTo_univ _ _)]
  exact akmEntropy_mfCounterTarget

end EntropyAndSpectrum

end Dynamics
end Papers.arxiv_2101_00608
