module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Problem Setup and One-Dimensional Higher-Order Sobolev Calculus

This module formalizes under standard Lean axioms the domain, grid, sample-grouping, and
higher-order one-dimensional Sobolev space infrastructure for statistical numerical differentiation
on `(0, 1)`:

1. **Grids, sample grouping, and sample means**: the open unit interval `unitIntervalOpen`, the
   fine uniform grid `fineGrid` with mesh `fineMesh L = 1 / L`, the coarse uniform grid
   `coarseGrid` with mesh `coarseMesh M = 1 / M`, the `M × N` sample-grouping bijection
   `groupSampleEquiv : Fin M × Fin N ≃ Fin (M * N)` (`L = M * N`), sub-subinterval localization,
   grouped sample means `groupSampleMean` and `groupExactMean`, and the grouped noise statistic
   `noiseGroupStatSq`.
2. **Canonical one-dimensional higher-order Sobolev calculus on `TauCeti.Wkp`**: the isometric
   evaluation functional `evalOnesIteratedCLM` on `TauCeti.IteratedGradient ℝ j`, the weak
   derivative step operator `lineDerivStepL`, iterated weak-derivative operators
   `iteratedWeakDerivWkpL` and `weakDerivLpL`, continuous interval representatives `contRep1DL`
   for orders `j < k`, endpoint traces `endpointVal0` and `endpointVal1`, the boundary-constrained
   admissible set `admissibleSet`, and the classical `C^k([0, 1])` Sobolev constructor
   `wkpOfContDiffOn`.

## Main declarations

* `Papers.«arxiv-2102.09128».unitIntervalOpen`, `Papers.«arxiv-2102.09128».fineMesh`,
  `Papers.«arxiv-2102.09128».coarseMesh`, `Papers.«arxiv-2102.09128».fineGrid`,
  `Papers.«arxiv-2102.09128».coarseGrid`, `Papers.«arxiv-2102.09128».fineSamplePoint`,
  `Papers.«arxiv-2102.09128».groupSampleIdx`, `Papers.«arxiv-2102.09128».groupSampleEquiv`,
  `Papers.«arxiv-2102.09128».groupSampleMean`, `Papers.«arxiv-2102.09128».groupExactMean`,
  `Papers.«arxiv-2102.09128».noiseGroupStatSq`
* `Papers.«arxiv-2102.09128».evalOnesIteratedCLM`, `Papers.«arxiv-2102.09128».lineDerivStepL`,
  `Papers.«arxiv-2102.09128».iteratedWeakDerivWkpL`, `Papers.«arxiv-2102.09128».weakDerivLpL`,
  `Papers.«arxiv-2102.09128».contRep1DL`, `Papers.«arxiv-2102.09128».endpointVal0`,
  `Papers.«arxiv-2102.09128».endpointVal1`, `Papers.«arxiv-2102.09128».admissibleSet`,
  `Papers.«arxiv-2102.09128».admissibleForTarget`, `Papers.«arxiv-2102.09128».wkpOfContDiffOn`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 2.1, `\eqref{G}`, `\eqref{newgrid}`, `\eqref{new sample}`: `fineMesh`, `coarseMesh`,
    `fineGrid`, `coarseGrid`, `fineSamplePoint`, `groupSampleIdx`, `groupSampleEquiv`,
    `groupSampleMean`, `groupExactMean`.
  * Section 2.1, admissible space `\mathcal{H}`: `admissibleSet`, `admissibleForTarget`.
  * Section 3, `\eqref{triangle}`: `noiseGroupStatSq`.

-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2102_09128

/-! ### 1. Grids, Grouping, and Sample Means -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
@[reducible, expose] def unitIntervalOpen : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
theorem unitIntervalOpen_def : unitIntervalOpen = ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ := rfl
@[simp, grind =]
theorem coe_unitIntervalOpen : (unitIntervalOpen : Set ℝ) = Set.Ioo (0 : ℝ) 1 := rfl

/-- The fine uniform mesh size `1 / L` on `[0, 1]`. -/
@[expose] def fineMesh (L : ℕ) : ℝ := 1 / (L : ℝ)
theorem fineMesh_def (L : ℕ) : fineMesh L = 1 / (L : ℝ) := rfl
theorem fineMesh_nonneg (L : ℕ) : 0 ≤ fineMesh L := by rw [fineMesh_def]; positivity
theorem fineMesh_pos {L : ℕ} (hL : 0 < L) : 0 < fineMesh L := by rw [fineMesh_def]; positivity

/-- The coarse uniform mesh size `1 / M` on `[0, 1]`. -/
@[expose] def coarseMesh (M : ℕ) : ℝ := 1 / (M : ℝ)
theorem coarseMesh_def (M : ℕ) : coarseMesh M = 1 / (M : ℝ) := rfl
theorem coarseMesh_nonneg (M : ℕ) : 0 ≤ coarseMesh M := by rw [coarseMesh_def]; positivity
theorem coarseMesh_pos {M : ℕ} (hM : 0 < M) : 0 < coarseMesh M := by rw [coarseMesh_def]; positivity

theorem fineMesh_mul_eq_coarseMesh_div (M N : ℕ) :
    fineMesh (M * N) = coarseMesh M / (N : ℝ) := by
  simp only [fineMesh_def, coarseMesh_def, Nat.cast_mul, div_div]

theorem mul_coarseMesh_cancel {M : ℕ} (hM : 0 < M) : (M : ℝ) * coarseMesh M = 1 := by
  rw [coarseMesh_def, mul_one_div_cancel (Nat.cast_ne_zero.mpr hM.ne')]

/-- The `j`-th node `j / L` of the fine uniform grid on `[0, 1]`. -/
@[expose] def fineGrid (L j : ℕ) : ℝ := (j : ℝ) / (L : ℝ)
theorem fineGrid_def (L j : ℕ) : fineGrid L j = (j : ℝ) / (L : ℝ) := rfl
@[simp, grind =] theorem fineGrid_zero (L : ℕ) : fineGrid L 0 = 0 := by simp [fineGrid_def]
theorem fineGrid_self {L : ℕ} (hL : 0 < L) : fineGrid L L = 1 :=
  div_self (Nat.cast_ne_zero.mpr hL.ne')
theorem fineGrid_succ_sub (L j : ℕ) : fineGrid L (j + 1) - fineGrid L j = fineMesh L := by
  simp only [fineGrid_def, fineMesh_def, Nat.cast_add, Nat.cast_one]; ring
theorem fineGrid_mono (L : ℕ) : Monotone (fineGrid L) := fun _ _ hj ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hj) (Nat.cast_nonneg L)

/-- The `i`-th node `i / M` of the coarse uniform grid on `[0, 1]`. -/
@[expose] def coarseGrid (M i : ℕ) : ℝ := (i : ℝ) / (M : ℝ)
theorem coarseGrid_def (M i : ℕ) : coarseGrid M i = (i : ℝ) / (M : ℝ) := rfl
@[simp, grind =] theorem coarseGrid_zero (M : ℕ) : coarseGrid M 0 = 0 := by simp [coarseGrid_def]
theorem coarseGrid_self {M : ℕ} (hM : 0 < M) : coarseGrid M M = 1 :=
  div_self (Nat.cast_ne_zero.mpr hM.ne')
theorem coarseGrid_succ_sub (M i : ℕ) : coarseGrid M (i + 1) - coarseGrid M i = coarseMesh M := by
  simp only [coarseGrid_def, coarseMesh_def, Nat.cast_add, Nat.cast_one]; ring
theorem coarseGrid_lt_succ {M : ℕ} (hM : 0 < M) (i : ℕ) :
    coarseGrid M i < coarseGrid M (i + 1) := by
  linarith [coarseGrid_succ_sub M i, coarseMesh_pos hM]
theorem coarseGrid_mono (M : ℕ) : Monotone (coarseGrid M) := fun _ _ hi ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg M)

theorem coarseGrid_eq_fineGrid_mul (M : ℕ) {N : ℕ} (hN : 0 < N) (i : ℕ) :
    coarseGrid M i = fineGrid (M * N) (i * N) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [coarseGrid_def, fineGrid_def, Nat.cast_mul, mul_div_mul_right _ _ hN0]

theorem coarseGrid_mem_Icc {M i : ℕ} (hi : i ≤ M) : coarseGrid M i ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [coarseGrid_def]
  · exact ⟨by rw [coarseGrid_def]; positivity, coarseGrid_self hM ▸ coarseGrid_mono M hi⟩

theorem Ioo_coarseGrid_subset (M : ℕ) (i : Fin M) :
    Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)) ⊆ Set.Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (coarseGrid_mem_Icc i.isLt.le).1 hx.1,
    lt_of_lt_of_le hx.2 (coarseGrid_mem_Icc (Nat.succ_le_of_lt i.isLt)).2⟩

/-- The `(idx.val + 1)`-th observation location on the `M * N` fine grid. -/
@[expose] def fineSamplePoint (M N : ℕ) (idx : Fin (M * N)) : ℝ :=
  ((idx.val + 1 : ℕ) : ℝ) / ((M * N : ℕ) : ℝ)
theorem fineSamplePoint_def (M N : ℕ) (idx : Fin (M * N)) :
    fineSamplePoint M N idx = ((idx.val + 1 : ℕ) : ℝ) / ((M * N : ℕ) : ℝ) := rfl
theorem fineSamplePoint_eq_fineGrid (M N : ℕ) (idx : Fin (M * N)) :
    fineSamplePoint M N idx = fineGrid (M * N) (idx.val + 1) := rfl

theorem fineSamplePoint_mem_Icc (M N : ℕ) (idx : Fin (M * N)) :
    fineSamplePoint M N idx ∈ Set.Icc (0 : ℝ) 1 := by
  have hMN : 0 < M * N := lt_of_le_of_lt (Nat.zero_le _) idx.isLt
  exact ⟨by rw [fineSamplePoint_def]; positivity,
    fineSamplePoint_eq_fineGrid M N idx ▸ fineGrid_self hMN ▸
      fineGrid_mono (M * N) (Nat.succ_le_of_lt idx.isLt)⟩

/-- Linearized sample index `i * N + r` in `Fin (M * N)`. -/
@[expose] def groupSampleIdx (M N : ℕ) (i : Fin M) (r : Fin N) : Fin (M * N) :=
  ⟨i.val * N + r.val, by
    calc
      i.val * N + r.val < i.val * N + N := Nat.add_lt_add_left r.isLt _
      _ = (i.val + 1) * N := by ring
      _ ≤ M * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.isLt)⟩
theorem groupSampleIdx_def (M N : ℕ) (i : Fin M) (r : Fin N) :
    (groupSampleIdx M N i r).val = i.val * N + r.val := rfl
@[simp, grind =]
theorem val_groupSampleIdx (M N : ℕ) (i : Fin M) (r : Fin N) :
    (groupSampleIdx M N i r).val = i.val * N + r.val := rfl

/-- Canonical equivalence `Fin M × Fin N ≃ Fin (M * N)` via `groupSampleIdx`. -/
@[expose] def groupSampleEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun p := groupSampleIdx M N p.1 p.2
  invFun idx :=
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with rfl | hpos
      · exact absurd idx.isLt (by simp)
      · exact hpos
    (⟨idx.val / N, (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt⟩, ⟨idx.val % N, Nat.mod_lt _ hN⟩)
  left_inv := fun ⟨i, r⟩ ↦ by
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) r.isLt
    ext
    · change (i.val * N + r.val) / N = i.val
      rw [Nat.mul_comm i.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt r.isLt, add_zero]
    · change (i.val * N + r.val) % N = r.val
      rw [Nat.mul_comm i.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv idx := by
    ext; change idx.val / N * N + idx.val % N = idx.val; exact Nat.div_add_mod' idx.val N

@[simp, grind =]
theorem groupSampleEquiv_apply (M N : ℕ) (p : Fin M × Fin N) :
    groupSampleEquiv M N p = groupSampleIdx M N p.1 p.2 := rfl

theorem fineSamplePoint_groupSampleIdx_eq (M N : ℕ) (i : Fin M) (r : Fin N) :
    fineSamplePoint M N (groupSampleIdx M N i r) = fineGrid (M * N) (i.val * N + r.val + 1) := rfl

theorem fineGrid_group_sub_eq (M N : ℕ) (i : Fin M) (r : Fin N) :
    fineGrid (M * N) (i.val * N + r.val + 1) - fineGrid (M * N) (i.val * N + r.val) =
      coarseMesh M / (N : ℝ) := by rw [fineGrid_succ_sub, fineMesh_mul_eq_coarseMesh_div]

theorem coarseGrid_le_fineGrid_group (M N : ℕ) (i : Fin M) (r : Fin N) :
    coarseGrid M i.val ≤ fineGrid (M * N) (i.val * N + r.val) := by
  rw [coarseGrid_eq_fineGrid_mul M (lt_of_le_of_lt (Nat.zero_le _) r.isLt) i.val]
  exact fineGrid_mono (M * N) (Nat.le_add_right _ _)

theorem fineGrid_group_succ_le_coarseGrid_succ (M N : ℕ) (i : Fin M) (r : Fin N) :
    fineGrid (M * N) (i.val * N + r.val + 1) ≤ coarseGrid M (i.val + 1) := by
  rw [coarseGrid_eq_fineGrid_mul M (lt_of_le_of_lt (Nat.zero_le _) r.isLt) (i.val + 1)]
  exact fineGrid_mono (M * N) (by
    calc
      i.val * N + r.val + 1 ≤ i.val * N + N := by omega
      _ = (i.val + 1) * N := by ring)

theorem fineGrid_group_le_fineSamplePoint (M N : ℕ) (i : Fin M) (r : Fin N) :
    fineGrid (M * N) (i.val * N + r.val) ≤ fineSamplePoint M N (groupSampleIdx M N i r) :=
  fineGrid_mono (M * N) (Nat.le_succ _)

theorem coarseGrid_le_fineSamplePoint (M N : ℕ) (i : Fin M) (r : Fin N) :
    coarseGrid M i.val ≤ fineSamplePoint M N (groupSampleIdx M N i r) :=
  (coarseGrid_le_fineGrid_group M N i r).trans (fineGrid_group_le_fineSamplePoint M N i r)

theorem fineSamplePoint_le_coarseGrid_succ (M N : ℕ) (i : Fin M) (r : Fin N) :
    fineSamplePoint M N (groupSampleIdx M N i r) ≤ coarseGrid M (i.val + 1) :=
  fineGrid_group_succ_le_coarseGrid_succ M N i r

/-- Partition of a coarse-cell integral into the `N` fine sub-subinterval integrals in group `i`. -/
theorem integral_coarseGrid_eq_sum_fineGrid (M : ℕ) {N : ℕ} (hN : 0 < N) (i : Fin M) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), g x =
      ∑ r : Fin N,
        ∫ x in fineGrid (M * N) (i.val * N + r.val)..fineGrid (M * N) (i.val * N + r.val + 1),
          g x := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hsub : ∀ m ≤ N, ∀ k ≤ m,
      IntervalIntegrable g volume (fineGrid (M * N) (i.val * N + k))
        (fineGrid (M * N) (i.val * N + m)) := fun m hm k hkm ↦ by
    refine hg.mono_set ?_
    rw [uIcc_of_le (fineGrid_mono (M * N) (Nat.add_le_add_left hkm _)),
      uIcc_of_le (coarseGrid_lt_succ hM i.val).le,
      coarseGrid_eq_fineGrid_mul M hN i.val, coarseGrid_eq_fineGrid_mul M hN (i.val + 1)]
    exact Set.Icc_subset_Icc (fineGrid_mono (M * N) (Nat.le_add_right _ _))
      (fineGrid_mono (M * N) (by
        calc
          i.val * N + m ≤ i.val * N + N := Nat.add_le_add_left hm _
          _ = (i.val + 1) * N := by ring))
  have hstep : ∀ k ≤ N,
      ∫ x in fineGrid (M * N) (i.val * N)..fineGrid (M * N) (i.val * N + k), g x =
        ∑ r ∈ Finset.range k,
          ∫ x in fineGrid (M * N) (i.val * N + r)..fineGrid (M * N) (i.val * N + r + 1), g x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      have h1 := hsub k hk_le 0 (Nat.zero_le k)
      rw [Nat.add_zero] at h1
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 (hsub (k + 1) hk k (Nat.le_succ k)),
        ih hk_le, Finset.sum_range_succ, Nat.add_assoc]
  rw [coarseGrid_eq_fineGrid_mul M hN i.val, coarseGrid_eq_fineGrid_mul M hN (i.val + 1),
    show (i.val + 1) * N = i.val * N + N by ring, hstep N le_rfl, ← Fin.sum_univ_eq_sum_range]

/-- Arithmetic sample mean over the `N` fine observations in group `i`. -/
@[expose] def groupSampleMean (M N : ℕ) (yObs : Fin (M * N) → ℝ) (i : Fin M) : ℝ :=
  (∑ r : Fin N, yObs (groupSampleIdx M N i r)) / (N : ℝ)
theorem groupSampleMean_def (M N : ℕ) (yObs : Fin (M * N) → ℝ) (i : Fin M) :
    groupSampleMean M N yObs i = (∑ r : Fin N, yObs (groupSampleIdx M N i r)) / (N : ℝ) := rfl
theorem groupSampleMean_add (M N : ℕ) (yExact η : Fin (M * N) → ℝ) (i : Fin M) :
    groupSampleMean M N (yExact + η) i =
      groupSampleMean M N yExact i + groupSampleMean M N η i := by
  simp only [groupSampleMean_def, Pi.add_apply, Finset.sum_add_distrib, add_div]
theorem groupSampleMean_sub (M N : ℕ) (y₁ y₂ : Fin (M * N) → ℝ) (i : Fin M) :
    groupSampleMean M N (y₁ - y₂) i =
      groupSampleMean M N y₁ i - groupSampleMean M N y₂ i := by
  simp only [groupSampleMean_def, Pi.sub_apply, Finset.sum_sub_distrib, sub_div]
theorem groupSampleMean_smul (M N : ℕ) (c : ℝ) (yObs : Fin (M * N) → ℝ) (i : Fin M) :
    groupSampleMean M N (c • yObs) i = c * groupSampleMean M N yObs i := by
  simp only [groupSampleMean_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]
@[simp, grind =]
theorem groupSampleMean_zero (M N : ℕ) (i : Fin M) : groupSampleMean M N 0 i = 0 := by
  simp [groupSampleMean_def]

/-- Exact group sample mean of an underlying function `yFun : ℝ → ℝ` over group `i`. -/
@[expose] def groupExactMean (M N : ℕ) (yFun : ℝ → ℝ) (i : Fin M) : ℝ :=
  groupSampleMean M N (fun idx ↦ yFun (fineSamplePoint M N idx)) i
theorem groupExactMean_def (M N : ℕ) (yFun : ℝ → ℝ) (i : Fin M) :
    groupExactMean M N yFun i =
      groupSampleMean M N (fun idx ↦ yFun (fineSamplePoint M N idx)) i := rfl

theorem groupSampleMean_add_noise_sub_exact (M N : ℕ) (yFun : ℝ → ℝ) (η : Fin (M * N) → ℝ)
    (i : Fin M) :
    groupSampleMean M N (fun idx ↦ yFun (fineSamplePoint M N idx) + η idx) i -
        groupExactMean M N yFun i =
      groupSampleMean M N η i := by
  change groupSampleMean M N ((fun idx ↦ yFun (fineSamplePoint M N idx)) + η) i -
      groupExactMean M N yFun i = _
  rw [groupSampleMean_add, groupExactMean_def, add_sub_cancel_left]

/-- Mean squared group noise discrepancy `(∑ i, (yTilde i - Y i) ^ 2) / M`. -/
@[expose] def noiseGroupStatSq (M : ℕ) (yTilde Y : Fin M → ℝ) : ℝ :=
  (∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ)
theorem noiseGroupStatSq_def (M : ℕ) (yTilde Y : Fin M → ℝ) :
    noiseGroupStatSq M yTilde Y = (∑ i : Fin M, (yTilde i - Y i) ^ 2) / (M : ℝ) := rfl
theorem noiseGroupStatSq_nonneg (M : ℕ) (yTilde Y : Fin M → ℝ) :
    0 ≤ noiseGroupStatSq M yTilde Y :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg M)
@[simp, grind =] theorem noiseGroupStatSq_self (M : ℕ) (Y : Fin M → ℝ) :
    noiseGroupStatSq M Y Y = 0 := by simp [noiseGroupStatSq_def]

/-! ### 2. Canonical One-Dimensional Higher-Order Sobolev Calculus on `TauCeti.Wkp` -/

/-- Recursive evaluation of a one-dimensional iterated gradient tensor at `(1, …, 1)`. -/
@[expose] def evalOnesIteratedCLM : ∀ j : ℕ, TauCeti.IteratedGradient ℝ j →L[ℝ] ℝ
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 =>
      (evalOnesIteratedCLM j).comp
        (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ j) (1 : ℝ))

theorem evalOnesIteratedCLM_zero (x : ℝ) : evalOnesIteratedCLM 0 x = x := rfl

theorem evalOnesIteratedCLM_succ (j : ℕ) (A : TauCeti.IteratedGradient ℝ (j + 1)) :
    evalOnesIteratedCLM (j + 1) A = evalOnesIteratedCLM j (A (1 : ℝ)) := rfl

private def smulOnesIteratedCLM : ∀ j : ℕ, ℝ →L[ℝ] TauCeti.IteratedGradient ℝ j
  | 0 => ContinuousLinearMap.id ℝ ℝ
  | j + 1 =>
      (ContinuousLinearMap.smulRightL ℝ ℝ (TauCeti.IteratedGradient ℝ j)
        (ContinuousLinearMap.id ℝ ℝ)).comp (smulOnesIteratedCLM j)

private lemma evalOnes_smulOnes (j : ℕ) (c : ℝ) :
    evalOnesIteratedCLM j (smulOnesIteratedCLM j c) = c := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change evalOnesIteratedCLM j (((ContinuousLinearMap.id ℝ ℝ).smulRight
      (smulOnesIteratedCLM j c)) 1) = c
    simpa using ih

private lemma smulOnes_evalOnes :
    ∀ (j : ℕ) (A : TauCeti.IteratedGradient ℝ j),
      smulOnesIteratedCLM j (evalOnesIteratedCLM j A) = A
  | 0, _ => rfl
  | j + 1, A => by
    refine ContinuousLinearMap.ext fun t ↦ ?_
    change t • smulOnesIteratedCLM j (evalOnesIteratedCLM j (A 1)) = A t
    rw [smulOnes_evalOnes j (A 1)]
    simpa only [smul_eq_mul, mul_one] using (map_smul A t (1 : ℝ)).symm

private lemma opNorm_clm_real_eq_norm_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : ℝ →L[ℝ] F) : ‖A‖ = ‖A (1 : ℝ)‖ := by
  refine le_antisymm ?_ (by simpa using A.le_opNorm (1 : ℝ))
  refine A.opNorm_le_bound (norm_nonneg (A 1)) fun t ↦ ?_
  have ht : A t = t • A 1 := by simpa only [smul_eq_mul, mul_one] using map_smul A t (1 : ℝ)
  rw [ht, norm_smul, Real.norm_eq_abs, mul_comm]

/-- Evaluating a 1D iterated gradient at `(1, …, 1)` preserves its norm identically. -/
theorem norm_evalOnesIteratedCLM_apply (j : ℕ) (A : TauCeti.IteratedGradient ℝ j) :
    ‖evalOnesIteratedCLM j A‖ = ‖A‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [evalOnesIteratedCLM_succ, ih (A 1), ← opNorm_clm_real_eq_norm_one A]

private lemma norm_evalOnesIteratedCLM_le (j : ℕ) : ‖evalOnesIteratedCLM j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul, norm_evalOnesIteratedCLM_apply]

private lemma norm_smulOnesIteratedCLM_le (j : ℕ) : ‖smulOnesIteratedCLM j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    rw [one_mul, ← norm_evalOnesIteratedCLM_apply, evalOnes_smulOnes]

private lemma norm_compLpL_evalOnesIteratedCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ)
    (f : Lp (TauCeti.IteratedGradient ℝ j) p (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖(evalOnesIteratedCLM j).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1)) f‖ = ‖f‖ := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let E := (evalOnesIteratedCLM j).compLpL p μ
  let S := (smulOnesIteratedCLM j).compLpL p μ
  have hE : ‖E‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ) (L := evalOnesIteratedCLM j)).trans
      (norm_evalOnesIteratedCLM_le j)
  have hS : ‖S‖ ≤ 1 :=
    (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ) (L := smulOnesIteratedCLM j)).trans
      (norm_smulOnesIteratedCLM_le j)
  have hSE : S (E f) = f := by
    apply Lp.ext
    filter_upwards [(smulOnesIteratedCLM j).coeFn_compLpL (E f),
      (evalOnesIteratedCLM j).coeFn_compLpL f] with x hx1 hx2
    rw [hx1, hx2, smulOnes_evalOnes]
  refine le_antisymm (by simpa only [one_mul] using E.le_of_opNorm_le hE f) ?_
  calc ‖f‖ = ‖S (E f)‖ := by rw [hSE]
    _ ≤ ‖E f‖ := by simpa only [one_mul] using S.le_of_opNorm_le hS (E f)

private def contractOneCLM :
    ∀ j : ℕ, TauCeti.IteratedGradient ℝ (j + 1) →L[ℝ] TauCeti.IteratedGradient ℝ j
  | 0 => ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  | j + 1 =>
      ContinuousLinearMap.compL ℝ ℝ (TauCeti.IteratedGradient ℝ (j + 1))
        (TauCeti.IteratedGradient ℝ j) (contractOneCLM j)

private lemma evalOnes_comp_contractOne (j : ℕ) :
    (evalOnesIteratedCLM j).comp (contractOneCLM j) = evalOnesIteratedCLM (j + 1) := by
  induction j with
  | zero => exact ContinuousLinearMap.ext fun _ ↦ rfl
  | succ j ih =>
    refine ContinuousLinearMap.ext fun A ↦ ?_
    change evalOnesIteratedCLM j (contractOneCLM j (A 1)) = evalOnesIteratedCLM (j + 1) (A 1)
    exact DFunLike.congr_fun ih (A 1)

private lemma norm_contractOneCLM_le (j : ℕ) : ‖contractOneCLM j‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ by
    rw [one_mul, ← norm_evalOnesIteratedCLM_apply j (contractOneCLM j A)]
    have heq := DFunLike.congr_fun (evalOnes_comp_contractOne j) A
    rw [ContinuousLinearMap.comp_apply] at heq
    rw [heq, norm_evalOnesIteratedCLM_apply]

private def lineDerivStepOneFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume unitIntervalOpen p 2) : TauCeti.W1p volume unitIntervalOpen p :=
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let g := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u)
  let h := (contractOneCLM 0).compLpL p μ (TauCeti.Wkp.iteratedGradient 1 u)
  have hweak : TauCeti.HasWeakFDerivOn volume unitIntervalOpen g (fun x ↦ innerSL ℝ (h x)) := by
    have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
    rw [TauCeti.Wkp.iteratedGradient_zero] at hH
    refine hH.congr_ae_deriv ?_
    filter_upwards [(contractOneCLM 0).coeFn_compLpL (μ := μ) (p := p)
      (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [hx, innerSL_apply_apply, real_inner_eq_re_inner, RCLike.re_to_real]
    have hv : TauCeti.Wkp.iteratedGradient 1 u x v =
        v * TauCeti.Wkp.iteratedGradient 1 u x 1 := by
      simpa only [smul_eq_mul, mul_one] using
        map_smul (TauCeti.Wkp.iteratedGradient 1 u x) v (1 : ℝ)
    have hc0 : contractOneCLM 0 (TauCeti.Wkp.iteratedGradient 1 u x) =
        TauCeti.Wkp.iteratedGradient 1 u x 1 := rfl
    rw [hc0, hv, RCLike.inner_apply, conj_trivial]
  TauCeti.W1p.mk g h hweak

private lemma value_lineDerivStepOneFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume unitIntervalOpen p 2) :
    TauCeti.W1p.value (lineDerivStepOneFun u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) :=
  TauCeti.W1p.value_mk _ _ _

private lemma gradient_lineDerivStepOneFun {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume unitIntervalOpen p 2) :
    TauCeti.W1p.gradient (lineDerivStepOneFun u) =
      (contractOneCLM 0).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient 1 u) :=
  TauCeti.W1p.gradient_mk _ _ _

private def lineDerivStepOneL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    TauCeti.Wkp volume unitIntervalOpen p 2 →L[ℝ] TauCeti.Wkp volume unitIntervalOpen p 1 :=
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  LinearMap.mkContinuous
    { toFun := fun u ↦ (lineDerivStepOneFun u : TauCeti.W1p volume unitIntervalOpen p)
      map_add' := fun u v ↦ by
        apply TauCeti.W1p.ext_value
        change TauCeti.W1p.value (lineDerivStepOneFun (u + v)) =
          TauCeti.W1p.value (lineDerivStepOneFun u + lineDerivStepOneFun v)
        rw [value_lineDerivStepOneFun, ← TauCeti.W1p.valueL_apply, map_add,
          TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, value_lineDerivStepOneFun,
          value_lineDerivStepOneFun, ← TauCeti.Wkp.iteratedGradient_zero,
          ← TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.iteratedGradient_zero,
          ← TauCeti.Wkp.iteratedGradientL_apply 0, ← TauCeti.Wkp.lowerOrderL_apply 1,
          map_add, map_add, TauCeti.Wkp.iteratedGradientL_apply 0,
          TauCeti.Wkp.iteratedGradientL_apply 0, TauCeti.Wkp.lowerOrderL_apply 1,
          TauCeti.Wkp.lowerOrderL_apply 1]
      map_smul' := fun c u ↦ by
        apply TauCeti.W1p.ext_value
        change TauCeti.W1p.value (lineDerivStepOneFun (c • u)) =
          TauCeti.W1p.value (c • lineDerivStepOneFun u)
        rw [value_lineDerivStepOneFun, ← TauCeti.W1p.valueL_apply, map_smul,
          TauCeti.W1p.valueL_apply, value_lineDerivStepOneFun,
          ← TauCeti.Wkp.iteratedGradient_zero, ← TauCeti.Wkp.iteratedGradient_zero,
          ← TauCeti.Wkp.iteratedGradientL_apply 0, ← TauCeti.Wkp.lowerOrderL_apply 1,
          map_smul, map_smul, TauCeti.Wkp.iteratedGradientL_apply 0,
          TauCeti.Wkp.lowerOrderL_apply 1] }
    2 fun u ↦ by
      have h1 : ‖TauCeti.W1p.value (lineDerivStepOneFun u)‖ ≤ ‖u‖ := by
        rw [value_lineDerivStepOneFun]
        exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 u)
      have hc : ‖(contractOneCLM 0).compLpL p μ‖ ≤ 1 :=
        (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ)
          (L := contractOneCLM 0)).trans (norm_contractOneCLM_le 0)
      have h2 : ‖TauCeti.W1p.gradient (lineDerivStepOneFun u)‖ ≤ ‖u‖ := by
        rw [gradient_lineDerivStepOneFun]
        exact ((ContinuousLinearMap.compLpL p μ (contractOneCLM 0)).le_of_opNorm_le hc _).trans
          (by simpa only [one_mul] using TauCeti.Wkp.norm_iteratedGradient_le 1 u)
      have hsum := TauCeti.W1p.norm_le_norm_value_add_norm_gradient (lineDerivStepOneFun u)
      change ‖lineDerivStepOneFun u‖ ≤ 2 * ‖u‖
      linarith

private inductive LineDerivStepTower (p : ℝ≥0∞) [Fact (1 ≤ p)] : ℕ → Type where
  | zero : LineDerivStepTower p 0
  | succ (m : ℕ) (prev : LineDerivStepTower p m)
      (prevL : TauCeti.Wkp volume unitIntervalOpen p (m + 1) →L[ℝ]
        TauCeti.Wkp volume unitIntervalOpen p m)
      (L : TauCeti.Wkp volume unitIntervalOpen p (m + 2) →L[ℝ]
        TauCeti.Wkp volume unitIntervalOpen p (m + 1))
      (hig : ∀ u, TauCeti.Wkp.iteratedGradient m (L u) =
        (contractOneCLM m).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (TauCeti.Wkp.iteratedGradient (m + 1) u))
      (hlo : ∀ u, TauCeti.Wkp.lowerOrder m (L u) = prevL (TauCeti.Wkp.lowerOrder (m + 1) u)) :
      LineDerivStepTower p (m + 1)

private def LineDerivStepTower.op {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {k : ℕ}, LineDerivStepTower p k →
      TauCeti.Wkp volume unitIntervalOpen p (k + 1) →L[ℝ]
        TauCeti.Wkp volume unitIntervalOpen p k
  | 0, .zero => TauCeti.W1p.gradientL
  | _ + 1, .succ _ _ _ L _ _ => L

private theorem LineDerivStepTower.higProp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {m : ℕ} (T : LineDerivStepTower p (m + 1))
      (w : TauCeti.Wkp volume unitIntervalOpen p (m + 2)),
      TauCeti.Wkp.iteratedGradient m (T.op w) =
        (contractOneCLM m).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
          (TauCeti.Wkp.iteratedGradient (m + 1) w)
  | _, .succ _ _ _ _ hig _ => hig

private theorem LineDerivStepTower.hloProp {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ {m : ℕ} (T : LineDerivStepTower p (m + 1))
      (w : TauCeti.Wkp volume unitIntervalOpen p (m + 2)),
      TauCeti.Wkp.lowerOrder m (T.op w) =
        match T with
        | .succ _ _ prevL _ _ _ => prevL (TauCeti.Wkp.lowerOrder (m + 1) w)
  | _, .succ _ _ _ _ _ hlo => hlo

private def buildLineDerivStepTower {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ k : ℕ, LineDerivStepTower p k
  | 0 => .zero
  | 1 =>
    .succ 0 .zero TauCeti.W1p.gradientL lineDerivStepOneL
      (fun u ↦ by
        change TauCeti.Wkp.iteratedGradient 0 (lineDerivStepOneL u) = _
        have h : TauCeti.Wkp.iteratedGradient 0 (lineDerivStepOneL u) =
            TauCeti.W1p.gradient (lineDerivStepOneFun u) :=
          TauCeti.Wkp.iteratedGradient_zero (lineDerivStepOneFun u)
        rw [h, gradient_lineDerivStepOneFun])
      (fun u ↦ by
        change TauCeti.Wkp.lowerOrder 0 (lineDerivStepOneL u) = _
        have h : TauCeti.Wkp.lowerOrder 0 (lineDerivStepOneL u) =
            TauCeti.W1p.value (lineDerivStepOneFun u) :=
          TauCeti.Wkp.lowerOrder_zero (lineDerivStepOneFun u)
        rw [h, value_lineDerivStepOneFun]
        exact (TauCeti.W1p.gradientL_apply (TauCeti.Wkp.lowerOrder 1 u)).symm)
  | m + 2 =>
    let Tprev := buildLineDerivStepTower (p := p) (m + 1)
    let prevL := Tprev.op
    let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let mkFun : TauCeti.Wkp volume unitIntervalOpen p (m + 3) →
        TauCeti.Wkp volume unitIntervalOpen p (m + 2) := fun u ↦
      let d := prevL (TauCeti.Wkp.lowerOrder (m + 2) u)
      let D := (contractOneCLM (m + 1)).compLpL p μ (TauCeti.Wkp.iteratedGradient (m + 2) u)
      have hD : TauCeti.HasWeakFDerivOn volume unitIntervalOpen
          (TauCeti.Wkp.iteratedGradient m d) D := by
        rw [Tprev.higProp (TauCeti.Wkp.lowerOrder (m + 2) u)]
        have hstep := (TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (m + 1) u).clm_comp
          (contractOneCLM m)
        refine (hstep.congr_ae ((contractOneCLM m).coeFn_compLpL _).symm).congr_ae_deriv ?_
        filter_upwards [(contractOneCLM (m + 1)).coeFn_compLpL (p := p) (μ := μ)
          (TauCeti.Wkp.iteratedGradient (m + 2) u)] with x hx
        change (contractOneCLM m).comp (TauCeti.Wkp.iteratedGradient (m + 2) u x) = D x
        rw [hx]; rfl
      TauCeti.Wkp.mk m d D hD
    let Lnext : TauCeti.Wkp volume unitIntervalOpen p (m + 3) →L[ℝ]
        TauCeti.Wkp volume unitIntervalOpen p (m + 2) :=
      LinearMap.mkContinuous
        { toFun := mkFun
          map_add' := fun u v ↦ by
            apply TauCeti.Wkp.ext (m + 2)
            rw [TauCeti.Wkp.value_add]
            simp only [mkFun, TauCeti.Wkp.value_mk, ← TauCeti.Wkp.lowerOrderL_apply (m + 2),
              ← TauCeti.Wkp.valueL_apply (m + 1), map_add]
          map_smul' := fun c u ↦ by
            apply TauCeti.Wkp.ext (m + 2)
            rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
            simp only [mkFun, TauCeti.Wkp.value_mk, ← TauCeti.Wkp.lowerOrderL_apply (m + 2),
              ← TauCeti.Wkp.valueL_apply (m + 1), map_smul] }
        (‖prevL‖ + 1) fun u ↦ by
          have h1 : ‖TauCeti.Wkp.lowerOrder (m + 1) (mkFun u)‖ ≤ ‖prevL‖ * ‖u‖ := by
            simp only [mkFun, TauCeti.Wkp.lowerOrder_mk]
            exact (prevL.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_lowerOrder_le (m + 2) u)
                (norm_nonneg prevL))
          have hc : ‖(contractOneCLM (m + 1)).compLpL p μ‖ ≤ 1 :=
            (ContinuousLinearMap.norm_compLpL_le (p := p) (μ := μ)
              (L := contractOneCLM (m + 1))).trans (norm_contractOneCLM_le (m + 1))
          have h2 : ‖TauCeti.Wkp.iteratedGradient (m + 1) (mkFun u)‖ ≤ ‖u‖ := by
            simp only [mkFun, TauCeti.Wkp.iteratedGradient_mk]
            exact ((ContinuousLinearMap.compLpL p μ (contractOneCLM (m + 1))).le_of_opNorm_le
              hc _).trans (by simpa only [one_mul] using
                TauCeti.Wkp.norm_iteratedGradient_le (m + 2) u)
          have hsum := TauCeti.Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (m + 1)
            (mkFun u)
          change ‖mkFun u‖ ≤ (‖prevL‖ + 1) * ‖u‖
          linarith
    .succ (m + 1) Tprev prevL Lnext
      (fun _ ↦ TauCeti.Wkp.iteratedGradient_mk m _ _ _)
      (fun _ ↦ TauCeti.Wkp.lowerOrder_mk m _ _ _)

/-- One-dimensional weak-derivative step operator `W^{k+1,p}(0, 1) →L[ℝ] W^{k,p}(0, 1)`. -/
def lineDerivStepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    TauCeti.Wkp volume unitIntervalOpen p (k + 1) →L[ℝ]
      TauCeti.Wkp volume unitIntervalOpen p k :=
  (buildLineDerivStepTower (p := p) k).op

theorem lineDerivStepL_zero_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume unitIntervalOpen p 1) :
    lineDerivStepL 0 u = TauCeti.W1p.gradient u := TauCeti.W1p.gradientL_apply u

theorem lowerOrder_lineDerivStepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 2)) :
    TauCeti.Wkp.lowerOrder k (lineDerivStepL (k + 1) u) =
      lineDerivStepL k (TauCeti.Wkp.lowerOrder (k + 1) u) := by
  cases k with
  | zero => exact (buildLineDerivStepTower (p := p) 1).hloProp u
  | succ m => exact (buildLineDerivStepTower (p := p) (m + 2)).hloProp u

private lemma iteratedGradient_lineDerivStepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 2)) :
    TauCeti.Wkp.iteratedGradient k (lineDerivStepL (k + 1) u) =
      (contractOneCLM k).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient (k + 1) u) :=
  (buildLineDerivStepTower (p := p) (k + 1)).higProp u

theorem evalOnes_iteratedGradient_lineDerivStepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 2)) :
    (evalOnesIteratedCLM k).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient k (lineDerivStepL (k + 1) u)) =
      (evalOnesIteratedCLM (k + 1)).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient (k + 1) u) := by
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  let G : Lp (TauCeti.IteratedGradient ℝ (k + 1)) p μ := TauCeti.Wkp.iteratedGradient (k + 1) u
  let C : Lp (TauCeti.IteratedGradient ℝ k) p μ := (contractOneCLM k).compLpL p μ G
  rw [iteratedGradient_lineDerivStepL k u]
  apply Lp.ext
  filter_upwards [(evalOnesIteratedCLM k).coeFn_compLpL C,
    (contractOneCLM k).coeFn_compLpL G,
    (evalOnesIteratedCLM (k + 1)).coeFn_compLpL G] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, ← evalOnes_comp_contractOne k, ContinuousLinearMap.comp_apply]

/-- The `L^p` value of `lineDerivStepL k u` is the weak line derivative of `Wkp.value (k + 1) u` in
direction `1`. -/
theorem hasWeakLineDerivOn_lineDerivStepL {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 1)) :
    TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
      (TauCeti.Wkp.value (k + 1) u) (TauCeti.Wkp.value k (lineDerivStepL k u)) 1 := by
  induction k with
  | zero =>
    rw [TauCeti.Wkp.value_one, TauCeti.Wkp.value_zero, lineDerivStepL_zero_apply]
    simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  | succ k ih =>
    rw [TauCeti.Wkp.value_succ (k + 1) u, TauCeti.Wkp.value_succ k (lineDerivStepL (k + 1) u),
      lowerOrder_lineDerivStepL]
    exact ih (TauCeti.Wkp.lowerOrder (k + 1) u)

/-- Cast operator `W^{m,p}(0, 1) →L[ℝ] W^{n,p}(0, 1)` along `m = n`. -/
@[expose] def wkpCastL {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ} (h : m = n) :
    TauCeti.Wkp volume unitIntervalOpen p m →L[ℝ] TauCeti.Wkp volume unitIntervalOpen p n :=
  h ▸ ContinuousLinearMap.id ℝ (TauCeti.Wkp volume unitIntervalOpen p m)

private lemma wkpCastL_rfl {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p m) : wkpCastL (rfl : m = m) u = u := rfl

private lemma value_wkpCastL {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ} (h : m = n)
    (u : TauCeti.Wkp volume unitIntervalOpen p m) :
    TauCeti.Wkp.value n (wkpCastL h u) = TauCeti.Wkp.value m u := by subst h; rfl

/-- Iterated weak-derivative operator `W^{k,p}(0, 1) →L[ℝ] W^{k-j,p}(0, 1)` for `j ≤ k`. -/
@[expose] def iteratedWeakDerivWkpL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (j k : ℕ), j ≤ k →
      TauCeti.Wkp volume unitIntervalOpen p k →L[ℝ]
        TauCeti.Wkp volume unitIntervalOpen p (k - j)
  | 0, k, _ => wkpCastL (Nat.sub_zero k).symm
  | j + 1, 0, hjk => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk =>
      (wkpCastL (Nat.succ_sub_succ_eq_sub k j).symm).comp
        ((iteratedWeakDerivWkpL j k (Nat.le_of_succ_le_succ hjk)).comp (lineDerivStepL k))

theorem iteratedWeakDerivWkpL_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    iteratedWeakDerivWkpL 0 k (Nat.zero_le k) u = u := wkpCastL_rfl k u

theorem iteratedWeakDerivWkpL_succ_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ)
    (hjk : j + 1 ≤ k + 1) (u : TauCeti.Wkp volume unitIntervalOpen p (k + 1)) :
    iteratedWeakDerivWkpL (j + 1) (k + 1) hjk u =
      wkpCastL (Nat.succ_sub_succ_eq_sub k j).symm
        (iteratedWeakDerivWkpL j k (Nat.le_of_succ_le_succ hjk) (lineDerivStepL k u)) := rfl

/-- Scalar `j`-th order weak derivative in `L^p(0, 1)` for `u ∈ W^{k,p}(0, 1)` (`j ≤ k`). -/
def weakDerivLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j ≤ k) :
    TauCeti.Wkp volume unitIntervalOpen p k →L[ℝ]
      MeasureTheory.Lp ℝ p (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (TauCeti.Wkp.valueL (Omega := unitIntervalOpen) (k - j)).comp (iteratedWeakDerivWkpL j k hjk)

theorem weakDerivLpL_def {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j ≤ k)
    (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    weakDerivLpL j k hjk u =
      TauCeti.Wkp.value (k - j) (iteratedWeakDerivWkpL j k hjk u) := by
  unfold weakDerivLpL; rw [ContinuousLinearMap.comp_apply, TauCeti.Wkp.valueL_apply]

@[simp, grind =]
theorem weakDerivLpL_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    weakDerivLpL 0 k (Nat.zero_le k) u = TauCeti.Wkp.value k u := by
  rw [weakDerivLpL_def, iteratedWeakDerivWkpL_zero]; rfl

theorem weakDerivLpL_succ_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j + 1 ≤ k + 1)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 1)) :
    weakDerivLpL (j + 1) (k + 1) hjk u =
      weakDerivLpL j k (Nat.le_of_succ_le_succ hjk) (lineDerivStepL k u) := by
  rw [weakDerivLpL_def, weakDerivLpL_def, iteratedWeakDerivWkpL_succ_succ, value_wkpCastL]

theorem weakDerivLpL_one_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.Wkp volume unitIntervalOpen p 1) :
    weakDerivLpL 1 1 le_rfl u = TauCeti.W1p.gradient u := by
  rw [weakDerivLpL_succ_succ, weakDerivLpL_zero, TauCeti.Wkp.value_zero, lineDerivStepL_zero_apply]

theorem weakDerivLpL_lowerOrder {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (j k : ℕ) (hjk : j ≤ k) (hjk' : j ≤ k + 1)
      (u : TauCeti.Wkp volume unitIntervalOpen p (k + 1)),
      weakDerivLpL j (k + 1) hjk' u = weakDerivLpL j k hjk (TauCeti.Wkp.lowerOrder k u)
  | 0, k, _, _, u => by rw [weakDerivLpL_zero, weakDerivLpL_zero, TauCeti.Wkp.value_succ]
  | j + 1, 0, hjk, _, _ => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk, hjk', u => by
    rw [weakDerivLpL_succ_succ, weakDerivLpL_succ_succ,
      weakDerivLpL_lowerOrder j k (Nat.le_of_succ_le_succ hjk)
        (Nat.le_of_succ_le_succ hjk') (lineDerivStepL (k + 1) u),
      lowerOrder_lineDerivStepL]

theorem weakDerivLpL_one_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (m + 1)) (h1 : 1 ≤ m + 1 := Nat.succ_pos m) :
    weakDerivLpL 1 (m + 1) h1 u = TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder m u) := by
  induction m with
  | zero => rw [TauCeti.Wkp.firstOrder_zero]; exact weakDerivLpL_one_one u
  | succ m ih =>
    rw [weakDerivLpL_lowerOrder 1 (m + 1) (Nat.succ_pos m) h1 u, ih (TauCeti.Wkp.lowerOrder _ u),
      TauCeti.Wkp.firstOrder_succ]

theorem weakDerivLpL_succ_self_eq_evalOnes {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (m + 1)) :
    weakDerivLpL (m + 1) (m + 1) le_rfl u =
      (evalOnesIteratedCLM m).compLpL p (volume.restrict (Set.Ioo (0 : ℝ) 1))
        (TauCeti.Wkp.iteratedGradient m u) := by
  induction m with
  | zero =>
    rw [weakDerivLpL_one_one, ← TauCeti.Wkp.iteratedGradient_zero]
    apply Lp.ext
    filter_upwards [(evalOnesIteratedCLM 0).coeFn_compLpL (TauCeti.Wkp.iteratedGradient 0 u)]
      with _ hx
    exact hx.symm
  | succ m ih =>
    rw [weakDerivLpL_succ_succ, ih (lineDerivStepL (m + 1) u),
      evalOnes_iteratedGradient_lineDerivStepL]

theorem norm_weakDerivLpL_succ_self {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (m + 1)) :
    ‖weakDerivLpL (m + 1) (m + 1) le_rfl u‖ = ‖TauCeti.Wkp.iteratedGradient m u‖ := by
  rw [weakDerivLpL_succ_self_eq_evalOnes, norm_compLpL_evalOnesIteratedCLM]

theorem hasWeakLineDerivOn_weakDerivLpL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (j k : ℕ) (hjk : j + 1 ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen p k),
      TauCeti.HasWeakLineDerivOn volume unitIntervalOpen
        (weakDerivLpL j k (Nat.le_of_succ_le hjk) u) (weakDerivLpL (j + 1) k hjk u) 1
  | _, 0, hjk, _ => absurd hjk (Nat.not_succ_le_zero _)
  | 0, k + 1, _, u => by
    rw [weakDerivLpL_zero, weakDerivLpL_succ_succ, weakDerivLpL_zero]
    exact hasWeakLineDerivOn_lineDerivStepL k u
  | j + 1, k + 1, hjk, u => by
    rw [weakDerivLpL_succ_succ, weakDerivLpL_succ_succ]
    exact hasWeakLineDerivOn_weakDerivLpL j k (Nat.le_of_succ_le_succ hjk) (lineDerivStepL k u)

private def wkpFirstOrderOfPosL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (m : ℕ), 0 < m →
      TauCeti.Wkp volume unitIntervalOpen p m →L[ℝ] TauCeti.W1p volume unitIntervalOpen p
  | 0, hm => absurd hm (lt_irrefl 0)
  | m + 1, _ => TauCeti.Wkp.firstOrderL m

private lemma value_wkpFirstOrderOfPosL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (m : ℕ) (hm : 0 < m) (w : TauCeti.Wkp volume unitIntervalOpen p m),
      TauCeti.W1p.value (wkpFirstOrderOfPosL m hm w) = TauCeti.Wkp.value m w
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | m + 1, _, w => by
    change TauCeti.W1p.value (TauCeti.Wkp.firstOrderL m w) = TauCeti.Wkp.value (m + 1) w
    rw [TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.value_firstOrder]

private lemma gradient_wkpFirstOrderOfPosL {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (m : ℕ) (hm : 0 < m) (w : TauCeti.Wkp volume unitIntervalOpen p m),
      TauCeti.W1p.gradient (wkpFirstOrderOfPosL m hm w) = weakDerivLpL 1 m hm w
  | 0, hm, _ => absurd hm (lt_irrefl 0)
  | m + 1, hm, w => by
    change TauCeti.W1p.gradient (TauCeti.Wkp.firstOrderL m w) = weakDerivLpL 1 (m + 1) hm w
    rw [TauCeti.Wkp.firstOrderL_apply, weakDerivLpL_one_succ m w hm]

private lemma firstOrderOfPosL_wkpCastL {p : ℝ≥0∞} [Fact (1 ≤ p)] {m n : ℕ} (h : m = n)
    (hm : 0 < m) (hn : 0 < n) (u : TauCeti.Wkp volume unitIntervalOpen p m) :
    wkpFirstOrderOfPosL n hn (wkpCastL h u) = wkpFirstOrderOfPosL m hm u := by subst h; rfl

/-- Continuous representative on `[0, 1]` of the `j`-th weak derivative of `u ∈ W^{k,p}(0, 1)`
for `j < k`. -/
def contRep1DL {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j < k) :
    TauCeti.Wkp volume unitIntervalOpen p k →L[ℝ] C(Set.Icc (0 : ℝ) 1, ℝ) :=
  (TauCeti.W1p.intervalRepresentativeL (p := p) (zero_lt_one : (0 : ℝ) < 1)).comp
    ((wkpFirstOrderOfPosL (k - j) (Nat.sub_pos_of_lt hjk)).comp
      (iteratedWeakDerivWkpL j k hjk.le))

theorem contRep1DL_zero_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (m : ℕ)
    (u : TauCeti.Wkp volume unitIntervalOpen p (m + 1)) (h0 : 0 < m + 1 := Nat.succ_pos m) :
    contRep1DL 0 (m + 1) h0 u =
      TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1)
        (TauCeti.Wkp.firstOrder m u) := by
  unfold contRep1DL
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, iteratedWeakDerivWkpL_zero]
  change TauCeti.W1p.intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1)
      (TauCeti.Wkp.firstOrderL m u) = _
  rw [TauCeti.Wkp.firstOrderL_apply]

theorem contRep1DL_succ_succ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j + 1 < k + 1)
    (u : TauCeti.Wkp volume unitIntervalOpen p (k + 1)) :
    contRep1DL (j + 1) (k + 1) hjk u =
      contRep1DL j k (Nat.lt_of_succ_lt_succ hjk) (lineDerivStepL k u) := by
  unfold contRep1DL
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    iteratedWeakDerivWkpL_succ_succ, firstOrderOfPosL_wkpCastL]

theorem weakDerivLpL_ae_eq_contRep1DL {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j < k)
    (u : TauCeti.Wkp volume unitIntervalOpen p k) :
    (weakDerivLpL j k hjk.le u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ contRep1DL j k hjk u (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  unfold contRep1DL
  rw [weakDerivLpL_def, ← value_wkpFirstOrderOfPosL (p := p) (k - j) (Nat.sub_pos_of_lt hjk)]
  exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL (zero_lt_one : (0 : ℝ) < 1) _

private lemma weakDerivLpL_succ_eq_one_iterated {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (j k : ℕ) (hjk : j < k) (u : TauCeti.Wkp volume unitIntervalOpen p k),
      weakDerivLpL (j + 1) k hjk u =
        weakDerivLpL 1 (k - j) (Nat.sub_pos_of_lt hjk) (iteratedWeakDerivWkpL j k hjk.le u)
  | 0, k, hjk, u => by
    rw [iteratedWeakDerivWkpL_zero]
    cases k with
    | zero => exact absurd hjk (lt_irrefl 0)
    | succ m =>
      have hm1 : 1 ≤ m + 1 - 0 := by omega
      rw [weakDerivLpL_one_succ m u hjk, ← gradient_wkpFirstOrderOfPosL (p := p) (m + 1 - 0) hm1 u,
        ← TauCeti.Wkp.firstOrderL_apply m u]
      have hcast : wkpFirstOrderOfPosL (m + 1 - 0) hm1 u =
          wkpFirstOrderOfPosL (m + 1) hjk (wkpCastL (Nat.sub_zero (m + 1)) u) :=
        (firstOrderOfPosL_wkpCastL (Nat.sub_zero (m + 1)) hm1 hjk u).symm
      rw [hcast]; rfl
  | j + 1, 0, hjk, _ => absurd hjk (Nat.not_lt_zero _)
  | j + 1, k + 1, hjk, u => by
    rw [weakDerivLpL_succ_succ,
      weakDerivLpL_succ_eq_one_iterated j k (Nat.lt_of_succ_lt_succ hjk) (lineDerivStepL k u),
      iteratedWeakDerivWkpL_succ_succ, ← gradient_wkpFirstOrderOfPosL (p := p),
      ← gradient_wkpFirstOrderOfPosL (p := p), firstOrderOfPosL_wkpCastL]

theorem integral_weakDerivLpL_succ_eq_contRep1DL_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ)
    (hjk : j < k) (u : TauCeti.Wkp volume unitIntervalOpen p k) (s t : Set.Icc (0 : ℝ) 1) :
    ∫ r in s.val..t.val, weakDerivLpL (j + 1) k hjk u r =
      contRep1DL j k hjk u t - contRep1DL j k hjk u s := by
  unfold contRep1DL
  rw [weakDerivLpL_succ_eq_one_iterated j k hjk u,
    ← gradient_wkpFirstOrderOfPosL (p := p) (k - j) (Nat.sub_pos_of_lt hjk)]
  exact TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub
    (zero_lt_one : (0 : ℝ) < 1) _ s t

/-- Left endpoint trace `u(0)` for `u ∈ H^k(0, 1)` (`1 ≤ k`). -/
@[expose] def endpointVal0 (k : ℕ) (hk : 1 ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    ℝ :=
  contRep1DL 0 k hk u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
theorem endpointVal0_def (k : ℕ) (hk : 1 ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal0 k hk u = contRep1DL 0 k hk u ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ := rfl

/-- Right endpoint trace `u(1)` for `u ∈ H^k(0, 1)` (`1 ≤ k`). -/
@[expose] def endpointVal1 (k : ℕ) (hk : 1 ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    ℝ :=
  contRep1DL 0 k hk u ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩
theorem endpointVal1_def (k : ℕ) (hk : 1 ≤ k) (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal1 k hk u = contRep1DL 0 k hk u ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ := rfl

@[simp, grind =]
theorem endpointVal0_add (k : ℕ) (hk : 1 ≤ k) (u v : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal0 k hk (u + v) = endpointVal0 k hk u + endpointVal0 k hk v := by
  simp only [endpointVal0_def, map_add, ContinuousMap.add_apply]
@[simp, grind =]
theorem endpointVal0_sub (k : ℕ) (hk : 1 ≤ k) (u v : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal0 k hk (u - v) = endpointVal0 k hk u - endpointVal0 k hk v := by
  simp only [endpointVal0_def, map_sub, ContinuousMap.sub_apply]
@[simp, grind =]
theorem endpointVal0_smul (k : ℕ) (hk : 1 ≤ k) (c : ℝ)
    (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal0 k hk (c • u) = c * endpointVal0 k hk u := by
  simp only [endpointVal0_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
@[simp, grind =] theorem endpointVal0_zero (k : ℕ) (hk : 1 ≤ k) : endpointVal0 k hk 0 = 0 := by
  simp only [endpointVal0_def, map_zero, ContinuousMap.zero_apply]
@[simp, grind =]
theorem endpointVal1_add (k : ℕ) (hk : 1 ≤ k) (u v : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal1 k hk (u + v) = endpointVal1 k hk u + endpointVal1 k hk v := by
  simp only [endpointVal1_def, map_add, ContinuousMap.add_apply]
@[simp, grind =]
theorem endpointVal1_sub (k : ℕ) (hk : 1 ≤ k) (u v : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal1 k hk (u - v) = endpointVal1 k hk u - endpointVal1 k hk v := by
  simp only [endpointVal1_def, map_sub, ContinuousMap.sub_apply]
@[simp, grind =]
theorem endpointVal1_smul (k : ℕ) (hk : 1 ≤ k) (c : ℝ)
    (u : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    endpointVal1 k hk (c • u) = c * endpointVal1 k hk u := by
  simp only [endpointVal1_def, map_smul, ContinuousMap.smul_apply, smul_eq_mul]
@[simp, grind =] theorem endpointVal1_zero (k : ℕ) (hk : 1 ≤ k) : endpointVal1 k hk 0 = 0 := by
  simp only [endpointVal1_def, map_zero, ContinuousMap.zero_apply]

/-- Boundary-constrained admissible affine subspace `{f ∈ H^k(0, 1) | f(0) = y₀ ∧ f(1) = y₁}`. -/
@[expose] def admissibleSet (k : ℕ) (hk : 1 ≤ k) (y₀ y₁ : ℝ) :
    Set (TauCeti.Wkp volume unitIntervalOpen 2 k) :=
  {f | endpointVal0 k hk f = y₀ ∧ endpointVal1 k hk f = y₁}
theorem admissibleSet_def (k : ℕ) (hk : 1 ≤ k) (y₀ y₁ : ℝ) :
    admissibleSet k hk y₀ y₁ = {f | endpointVal0 k hk f = y₀ ∧ endpointVal1 k hk f = y₁} := rfl
@[simp, grind =]
theorem mem_admissibleSet_iff (k : ℕ) (hk : 1 ≤ k) (y₀ y₁ : ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    f ∈ admissibleSet k hk y₀ y₁ ↔ endpointVal0 k hk f = y₀ ∧ endpointVal1 k hk f = y₁ := Iff.rfl

/-- Admissible set matching the endpoint values of a target `y ∈ H^k(0, 1)`. -/
@[expose] def admissibleForTarget (k : ℕ) (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    Set (TauCeti.Wkp volume unitIntervalOpen 2 k) :=
  admissibleSet k hk (endpointVal0 k hk y) (endpointVal1 k hk y)
theorem admissibleForTarget_def (k : ℕ) (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    admissibleForTarget k hk y =
      admissibleSet k hk (endpointVal0 k hk y) (endpointVal1 k hk y) := rfl
theorem self_mem_admissibleForTarget (k : ℕ) (hk : 1 ≤ k)
    (y : TauCeti.Wkp volume unitIntervalOpen 2 k) : y ∈ admissibleForTarget k hk y := ⟨rfl, rfl⟩

theorem sub_mem_admissibleSet_zero {k : ℕ} {hk : 1 ≤ k} {y₀ y₁ : ℝ}
    {f g : TauCeti.Wkp volume unitIntervalOpen 2 k} (hf : f ∈ admissibleSet k hk y₀ y₁)
    (hg : g ∈ admissibleSet k hk y₀ y₁) :
    f - g ∈ admissibleSet k hk 0 0 := by
  rw [mem_admissibleSet_iff, endpointVal0_sub, endpointVal1_sub, hf.1, hg.1, hf.2, hg.2,
    sub_self, sub_self]
  exact ⟨rfl, rfl⟩

private lemma exists_wkp_of_contDiffOn_Icc {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) :
    ∃ u : TauCeti.Wkp volume unitIntervalOpen p k,
      (TauCeti.Wkp.value k u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  refine TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn k (hg.mono Set.Ioo_subset_Icc_self)
    fun i hi ↦ ?_
  have hcont_within := hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hi) huniq
  have hmem_within :
      MemLp (iteratedDerivWithin i g (Set.Icc (0 : ℝ) 1)) p
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hcont_within.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Set.Ioo_subset_Icc_self p
  have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i g)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (ContinuousOn.continuousOn_iteratedFDeriv (hg.mono Set.Ioo_subset_Icc_self) isOpen_Ioo
      (by exact_mod_cast hi)).aestronglyMeasurable measurableSet_Ioo
  refine hmem_within.congr_norm hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hcdAt : ContDiffAt ℝ i g x :=
    ((hg x (Set.Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le
      (by exact_mod_cast hi)
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDerivWithin_eq_iteratedDeriv huniq hcdAt (Set.Ioo_subset_Icc_self hx)]

/-- Canonical `W^{k,p}(0, 1)` element associated to a classical `C^k([0, 1])` function `g`. -/
def wkpOfContDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) : TauCeti.Wkp volume unitIntervalOpen p k :=
  (exists_wkp_of_contDiffOn_Icc k g hg).choose

theorem value_wkpOfContDiffOn_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) :
    (TauCeti.Wkp.value k (wkpOfContDiffOn (p := p) k g hg) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  unfold wkpOfContDiffOn; exact (exists_wkp_of_contDiffOn_Icc k g hg).choose_spec

private lemma contDiffOn_derivWithin_Icc {k : ℕ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ (k + 1 : ℕ) g (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ k (derivWithin g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv huniq] at hg ⊢
  refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · rw [← iteratedDerivWithin_succ']; exact hg.1 (m + 1) (Nat.succ_le_succ hm)
  · rw [← iteratedDerivWithin_succ']; exact hg.2 (m + 1) (Nat.succ_lt_succ hm)

private lemma lineDerivStepL_wkpOfContDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ (k + 1 : ℕ) g (Set.Icc (0 : ℝ) 1)) :
    lineDerivStepL k (wkpOfContDiffOn (p := p) (k + 1) g hg) =
      wkpOfContDiffOn (p := p) k (derivWithin g (Set.Icc (0 : ℝ) 1))
        (contDiffOn_derivWithin_Icc hg) := by
  have hg' := contDiffOn_derivWithin_Icc hg
  have hw1 := (hasWeakLineDerivOn_lineDerivStepL k
    (wkpOfContDiffOn (p := p) (k + 1) g hg)).congr_ae
      (value_wkpOfContDiffOn_ae (p := p) (k + 1) g hg)
  have hw2 : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen g
      (derivWithin g (Set.Icc (0 : ℝ) 1)) 1 := by
    refine TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hg.continuousOn.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hg'.continuousOn.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ ?_
    have hcdAt : ContDiffAt ℝ 1 g x :=
      ((hg x (Set.Ioo_subset_Icc_self hx)).contDiffAt (Icc_mem_nhds hx.1 hx.2)).of_le
        (by exact_mod_cast Nat.succ_pos k)
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hcdAt.differentiableAt one_ne_zero).hasDerivAt.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hae := (hw1.ae_eq hw2).trans (value_wkpOfContDiffOn_ae (p := p) k _ hg').symm
  exact TauCeti.Wkp.ext k (Lp.ext hae)

private lemma contDiffOn_iteratedDerivWithin_Icc :
    ∀ (j k : ℕ), j ≤ k → ∀ {g : ℝ → ℝ},
      ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1) →
      ContDiffOn ℝ (k - j : ℕ) (iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)
  | 0, k, _, _, hg => by simpa only [Nat.sub_zero, iteratedDerivWithin_zero] using hg
  | j + 1, 0, hjk, _, _ => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk, _, hg => by
    rw [Nat.succ_sub_succ_eq_sub, iteratedDerivWithin_succ']
    exact contDiffOn_iteratedDerivWithin_Icc j k (Nat.le_of_succ_le_succ hjk)
      (contDiffOn_derivWithin_Icc hg)

private lemma iteratedWeakDerivWkpL_wkpOfContDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∀ (j k : ℕ) (hjk : j ≤ k) (g : ℝ → ℝ) (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)),
      TauCeti.Wkp.value (k - j)
          (iteratedWeakDerivWkpL j k hjk (wkpOfContDiffOn (p := p) k g hg)) =
        TauCeti.Wkp.value (k - j)
          (wkpOfContDiffOn (p := p) (k - j) (iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1))
            (contDiffOn_iteratedDerivWithin_Icc j k hjk hg))
  | 0, k, hjk, g, hg => by
    rw [iteratedWeakDerivWkpL_zero]
    apply Lp.ext
    filter_upwards [value_wkpOfContDiffOn_ae (p := p) k g hg,
      value_wkpOfContDiffOn_ae (p := p) (k - 0) (iteratedDerivWithin 0 g (Set.Icc (0 : ℝ) 1))
        (contDiffOn_iteratedDerivWithin_Icc 0 k hjk hg)] with x hx1 hx2
    have h1 : (TauCeti.Wkp.value (k - 0) (wkpOfContDiffOn (p := p) k g hg)) x =
        (TauCeti.Wkp.value k (wkpOfContDiffOn (p := p) k g hg)) x := by
      cases Nat.sub_zero k; rfl
    rw [h1, hx1, hx2, iteratedDerivWithin_zero]
  | j + 1, 0, hjk, _, _ => absurd hjk (Nat.not_succ_le_zero j)
  | j + 1, k + 1, hjk, g, hg => by
    rw [iteratedWeakDerivWkpL_succ_succ, value_wkpCastL, lineDerivStepL_wkpOfContDiffOn]
    have hrec := iteratedWeakDerivWkpL_wkpOfContDiffOn (p := p) j k (Nat.le_of_succ_le_succ hjk)
      (derivWithin g (Set.Icc (0 : ℝ) 1)) (contDiffOn_derivWithin_Icc hg)
    have hae1 : (TauCeti.Wkp.value (k - j)
        (iteratedWeakDerivWkpL j k (Nat.le_of_succ_le_succ hjk)
          (wkpOfContDiffOn (p := p) k (derivWithin g (Set.Icc (0 : ℝ) 1))
            (contDiffOn_derivWithin_Icc hg))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      iteratedDerivWithin j (derivWithin g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) := by
      rw [hrec]
      exact value_wkpOfContDiffOn_ae (p := p) (k - j) _ _
    have hae2 := value_wkpOfContDiffOn_ae (p := p) (k + 1 - (j + 1))
      (iteratedDerivWithin (j + 1) g (Set.Icc (0 : ℝ) 1))
      (contDiffOn_iteratedDerivWithin_Icc (j + 1) (k + 1) hjk hg)
    have hfin : (TauCeti.Wkp.value (k - j)
        (iteratedWeakDerivWkpL j k (Nat.le_of_succ_le_succ hjk)
          (wkpOfContDiffOn (p := p) k (derivWithin g (Set.Icc (0 : ℝ) 1))
            (contDiffOn_derivWithin_Icc hg))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
      TauCeti.Wkp.value (k + 1 - (j + 1))
        (wkpOfContDiffOn (p := p) (k + 1 - (j + 1))
          (iteratedDerivWithin (j + 1) g (Set.Icc (0 : ℝ) 1))
          (contDiffOn_iteratedDerivWithin_Icc (j + 1) (k + 1) hjk hg)) := by
      filter_upwards [hae1, hae2] with x hx1 hx2
      rw [hx1, ← iteratedDerivWithin_succ', hx2]
    exact Lp.ext hfin

/-- For `g ∈ C^k([0, 1])` and `j ≤ k`, `weakDerivLpL j k hjk (wkpOfContDiffOn k g hg)` agrees
almost everywhere on `(0, 1)` with `iteratedDerivWithin j g (Set.Icc 0 1)`. -/
theorem weakDerivLpL_wkpOfContDiffOn_ae_within {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j ≤ k)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) :
    (weakDerivLpL j k hjk (wkpOfContDiffOn (p := p) k g hg) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1) := by
  rw [weakDerivLpL_def, iteratedWeakDerivWkpL_wkpOfContDiffOn]
  exact value_wkpOfContDiffOn_ae (p := p) (k - j) _ _

/-- For `g ∈ C^k([0, 1])` and `j ≤ k`, `weakDerivLpL j k hjk (wkpOfContDiffOn k g hg)` agrees
almost everywhere on `(0, 1)` with `iteratedDeriv j g`. -/
theorem weakDerivLpL_wkpOfContDiffOn_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j ≤ k)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) :
    (weakDerivLpL j k hjk (wkpOfContDiffOn (p := p) k g hg) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] iteratedDeriv j g := by
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  filter_upwards [weakDerivLpL_wkpOfContDiffOn_ae_within (p := p) j k hjk g hg,
    ae_restrict_mem measurableSet_Ioo] with x hx hxI
  have hcdAt : ContDiffAt ℝ j g x :=
    ((hg x (Set.Ioo_subset_Icc_self hxI)).contDiffAt (Icc_mem_nhds hxI.1 hxI.2)).of_le
      (by exact_mod_cast hjk)
  rw [hx, iteratedDerivWithin_eq_iteratedDeriv huniq hcdAt (Set.Ioo_subset_Icc_self hxI)]

/-- For `g ∈ C^k([0, 1])` and `j < k`, `contRep1DL j k hjk (wkpOfContDiffOn k g hg)` evaluates at
every `t ∈ [0, 1]` to `iteratedDerivWithin j g (Set.Icc 0 1) t.val`. -/
theorem contRep1DL_wkpOfContDiffOn_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j < k)
    (g : ℝ → ℝ) (hg : ContDiffOn ℝ k g (Set.Icc (0 : ℝ) 1)) (t : Set.Icc (0 : ℝ) 1) :
    contRep1DL j k hjk (wkpOfContDiffOn (p := p) k g hg) t =
      iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1) t.val := by
  unfold contRep1DL
  simp only [ContinuousLinearMap.comp_apply]
  have huniq : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1)
  have hcont : ContinuousOn (iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) :=
    hg.continuousOn_iteratedDerivWithin (by exact_mod_cast hjk.le) huniq
  have hval : (TauCeti.W1p.value (wkpFirstOrderOfPosL (p := p) (k - j) (Nat.sub_pos_of_lt hjk)
      (iteratedWeakDerivWkpL j k hjk.le (wkpOfContDiffOn (p := p) k g hg))) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)] iteratedDerivWithin j g (Set.Icc (0 : ℝ) 1) := by
    rw [value_wkpFirstOrderOfPosL, ← weakDerivLpL_def]
    exact weakDerivLpL_wkpOfContDiffOn_ae_within (p := p) j k hjk.le g hg
  exact TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn (zero_lt_one : (0 : ℝ) < 1)
    _ hcont hval t.property

theorem contRep1DL_wkpOfContDiff_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ) (hjk : j < k)
    (g : ℝ → ℝ) (hg : ContDiff ℝ k g) (t : Set.Icc (0 : ℝ) 1) :
    contRep1DL j k hjk (wkpOfContDiffOn (p := p) k g hg.contDiffOn) t =
      iteratedDeriv j g t.val := by
  rw [contRep1DL_wkpOfContDiffOn_apply,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1))
      (hg.contDiffAt.of_le (by exact_mod_cast hjk.le)) t.property]

end Papers.arxiv_2102_09128

end
