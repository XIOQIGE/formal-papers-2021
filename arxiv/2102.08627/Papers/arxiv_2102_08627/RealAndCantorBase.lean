/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import PaperLib.Dynamics.IntervalMap.CantorRealBase
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.PSeries

/-!
# Real and Cantor Base Expansions and Transformations

Formalizes Section 2, the general base-sequence definitions of Section 3, and Section 3.3 of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`), building on `Dynamics.betaMap` on `[0, 1)` from
`PaperLib.Dynamics.IntervalMap.BetaTransformation` and on `Numeration.baseProd`,
`Numeration.IsCantorRep`, `Numeration.IsCantorBase`, `Numeration.HasDivergentProd`,
`Numeration.greedyRem`, and `Numeration.greedyDigit` from
`PaperLib.Dynamics.IntervalMap.CantorRealBase`:

1. **General base sequences and Cantor bases**: `Papers.«arxiv-2102.08627».baseWeight`,
   `Papers.«arxiv-2102.08627».baseProd`,
   `Papers.«arxiv-2102.08627».IsBaseRepresentation`, `Papers.«arxiv-2102.08627».IsCantorBase`,
   `Papers.«arxiv-2102.08627».maxBaseValue`,
   `Papers.«arxiv-2102.08627».maxBaseValue_isGreatest`,
   tail-shift formulas, lower bound `1 ≤ maxBaseValue`, and the harmonic Cantor base
   `n ↦ 1 + 1 / (n + 1)` whose maximal representable value diverges (`¬ Summable`).
2. **Real-base extended greedy and lazy transformations**: `Papers.«arxiv-2102.08627».realMaxValue`,
   `Papers.«arxiv-2102.08627».realMaxValue_isGreatest`, `Papers.«arxiv-2102.08627».extBetaMap`,
   `Papers.«arxiv-2102.08627».lazyBetaMap`, `Papers.«arxiv-2102.08627».lazyBetaDigit`, branch
   overlaps (`betaMap_eq_mul_sub_ceil_sub_one_on_overlap`,
   `int_ceil_sub_realMaxValue_eq_zero_on_overlap`), domain invariance, core surjectivity
   `surjOn_lazyBetaMap_Ioc_core` and `image_lazyBetaMap_Ioc_core`, eventual entry into `[0, 1)`
   and `(x_β - 1, x_β]`, lazy-algorithm characterizations
   `Papers.«arxiv-2102.08627».lazyBetaDigit_isLeast` and
   `Papers.«arxiv-2102.08627».lazyBetaDigit_isLeast_tsum`, convergence
   `Papers.«arxiv-2102.08627».isBaseRepresentation_lazyBetaDigit`, and worked `φ²` examples.
3. **Greedy Cantor expansions and compositions**: `Papers.«arxiv-2102.08627».seqGreedyCompose`,
   `Papers.«arxiv-2102.08627».greedyRem`, `Papers.«arxiv-2102.08627».greedyDigit`,
   bridge lemmas `Papers.«arxiv-2102.08627».greedyRem_eq_numeration_greedyRem` and
   `Papers.«arxiv-2102.08627».greedyDigit_eq_numeration_greedyDigit`,
   `Papers.«arxiv-2102.08627».greedyDigit_const_eq_floor_betaMap`,
   `Papers.«arxiv-2102.08627».greedyTuple_isGreatest`,
   `Papers.«arxiv-2102.08627».greedyDigit_isGreatest`,
   `Papers.«arxiv-2102.08627».seqGreedyCompose_eq_of_isGreatest`,
   and convergence `Papers.«arxiv-2102.08627».isBaseRepresentation_greedyDigit_real` and
   `Papers.«arxiv-2102.08627».isBaseRepresentation_greedyDigit_of_isCantorBase`.

## Main declarations

- `Papers.«arxiv-2102.08627».baseWeight`, `Papers.«arxiv-2102.08627».baseProd`,
  `Papers.«arxiv-2102.08627».IsBaseRepresentation`,
  `Papers.«arxiv-2102.08627».IsCantorBase`, `Papers.«arxiv-2102.08627».maxBaseValue`,
  `Papers.«arxiv-2102.08627».maxBaseValue_isGreatest`,
  `Papers.«arxiv-2102.08627».one_le_maxBaseValue`,
  `Papers.«arxiv-2102.08627».isCantorBase_one_add_inv`,
  `Papers.«arxiv-2102.08627».not_summable_maxBaseValue_one_add_inv`.
- `Papers.«arxiv-2102.08627».realMaxValue`, `Papers.«arxiv-2102.08627».realMaxValue_isGreatest`,
  `Papers.«arxiv-2102.08627».extBetaMap`,
  `Papers.«arxiv-2102.08627».betaMap_eq_mul_sub_ceil_sub_one_on_overlap`,
  `Papers.«arxiv-2102.08627».lazyBetaMap`,
  `Papers.«arxiv-2102.08627».int_ceil_sub_realMaxValue_eq_zero_on_overlap`,
  `Papers.«arxiv-2102.08627».lazyBetaDigit`,
  `Papers.«arxiv-2102.08627».lazyBetaDigit_eq_ceil_of_mem_core`,
  `Papers.«arxiv-2102.08627».lazyBetaDigit_isLeast`,
  `Papers.«arxiv-2102.08627».lazyBetaDigit_isLeast_tsum`,
  `Papers.«arxiv-2102.08627».isBaseRepresentation_lazyBetaDigit`,
  `Papers.«arxiv-2102.08627».mapsTo_extBetaMap_Ico`,
  `Papers.«arxiv-2102.08627».eventually_mem_Ico_one_extBetaMap`,
  `Papers.«arxiv-2102.08627».mapsTo_lazyBetaMap_Ioc_core`,
  `Papers.«arxiv-2102.08627».surjOn_lazyBetaMap_Ioc_core`,
  `Papers.«arxiv-2102.08627».image_lazyBetaMap_Ioc_core`,
  `Papers.«arxiv-2102.08627».eventually_mem_Ioc_core_lazyBetaMap`,
  `Papers.«arxiv-2102.08627».ceil_goldenRatio_sq`,
  `Papers.«arxiv-2102.08627».realMaxValue_goldenRatio_sq`,
  `Papers.«arxiv-2102.08627».realMaxValue_goldenRatio_sq_eq_two_div`.
- `Papers.«arxiv-2102.08627».seqGreedyCompose`, `Papers.«arxiv-2102.08627».greedyRem`,
  `Papers.«arxiv-2102.08627».greedyRem_eq_numeration_greedyRem`,
  `Papers.«arxiv-2102.08627».greedyDigit`,
  `Papers.«arxiv-2102.08627».greedyDigit_eq_numeration_greedyDigit`,
  `Papers.«arxiv-2102.08627».greedyDigit_const_eq_floor_betaMap`,
  `Papers.«arxiv-2102.08627».greedyTuple_isGreatest`,
  `Papers.«arxiv-2102.08627».greedyDigit_isGreatest`,
  `Papers.«arxiv-2102.08627».seqGreedyCompose_eq_of_isGreatest`,
  `Papers.«arxiv-2102.08627».isBaseRepresentation_greedyDigit_real`,
  `Papers.«arxiv-2102.08627».isBaseRepresentation_greedyDigit_of_isCantorBase`.

## Source correspondence

Corresponds to `Charlier-Cisternino-Dajani.tex`
(`arXiv:2102.08627v1`):
- Section 2 (`Section : RealBases`, `Ex : Tbeta`, `Fig : Tbeta`, `Fig : TbetaExt`, `Fig : Lbeta`):
  `realMaxValue`, `realMaxValue_isGreatest`, `extBetaMap`,
  `betaMap_eq_mul_sub_ceil_sub_one_on_overlap`, `lazyBetaMap`,
  `int_ceil_sub_realMaxValue_eq_zero_on_overlap`, `lazyBetaDigit`,
  `lazyBetaDigit_eq_ceil_of_mem_core`, `lazyBetaDigit_isLeast`, `lazyBetaDigit_isLeast_tsum`,
  `isBaseRepresentation_lazyBetaDigit`, `isBaseRepresentation_greedyDigit_real`,
  `greedyDigit_const_eq_floor_betaMap`, overlap, invariance, core surjectivity, eventual-entry
  lemmas, and `Real.goldenRatio ^ 2` branch formulas. Section 2's invariant-measure uniqueness
  (`Thm : uniqueMeasure`) and non-singularity remark (`Rem : NonSing`) live in
  `Papers.«arxiv-2102.08627».CompositionDynamics` (`CompositionDynamics.lean`).
- Section 3 (`Section : AlternateBases`, `Eq : valueAlternatBase`): `baseWeight`, `baseProd`,
  `IsBaseRepresentation`.
- Section 3.3 (`Sec : Cantor`, `Pro : CompositionGreedyCantor`): `IsCantorBase`,
  `maxBaseValue_isGreatest`, `isCantorBase_one_add_inv`,
  `not_summable_maxBaseValue_one_add_inv`,
  `isBaseRepresentation_greedyDigit_of_isCantorBase`, `seqGreedyCompose`,
  `seqGreedyCompose_eq_of_isGreatest`, `greedyRem_eq_numeration_greedyRem`,
  `greedyDigit_eq_numeration_greedyDigit`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Dynamics

section BaseSequencesAndCantor
open Filter Set

/-- Cumulative base weight $\prod_{k=0}^n \beta_k$ for a real base sequence `β : ℕ → ℝ`. -/
noncomputable def baseWeight (β : ℕ → ℝ) (n : ℕ) : ℝ := Numeration.baseProd β (n + 1)

lemma baseWeight_def (β : ℕ → ℝ) (n : ℕ) :
    baseWeight β n = ∏ k ∈ Finset.range (n + 1), β k := rfl
@[simp, grind =] lemma baseWeight_zero (β : ℕ → ℝ) : baseWeight β 0 = β 0 := by simp [baseWeight]
@[simp, grind =] lemma baseWeight_succ (β : ℕ → ℝ) (n : ℕ) :
    baseWeight β (n + 1) = baseWeight β n * β (n + 1) := by
  simp [baseWeight]
lemma baseWeight_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k) (n : ℕ) : 0 < baseWeight β n := by
  rw [baseWeight_def]; exact Finset.prod_pos fun k _ ↦ hβ k

/-- Segment base product $\prod_{k=m}^{n-1} \beta_k$ (`1` when $n \le m$). -/
noncomputable def baseProd (β : ℕ → ℝ) (m n : ℕ) : ℝ := ∏ k ∈ Finset.Ico m n, β k

lemma baseProd_def (β : ℕ → ℝ) (m n : ℕ) : baseProd β m n = ∏ k ∈ Finset.Ico m n, β k := rfl
@[simp, grind =] lemma baseProd_self (β : ℕ → ℝ) (n : ℕ) : baseProd β n n = 1 := by simp [baseProd]
@[simp, grind =] lemma baseProd_zero_succ (β : ℕ → ℝ) (n : ℕ) :
    baseProd β 0 (n + 1) = baseWeight β n := by
  simp [baseProd, baseWeight_def, Nat.Ico_zero_eq_range]
lemma baseProd_succ_right (β : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    baseProd β m (n + 1) = baseProd β m n * β n := by simp [baseProd, Finset.prod_Ico_succ_top h]
lemma baseProd_mul_baseProd (β : ℕ → ℝ) {m n r : ℕ} (hmn : m ≤ n) (hnr : n ≤ r) :
    baseProd β m n * baseProd β n r = baseProd β m r := by
  simp [baseProd, Finset.prod_Ico_consecutive _ hmn hnr]
lemma baseProd_pos {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k) (m n : ℕ) : 0 < baseProd β m n :=
  Finset.prod_pos fun k _ ↦ hβ k
lemma baseWeight_add (β : ℕ → ℝ) (s n : ℕ) :
    baseWeight β (s + n) = baseProd β 0 s * baseWeight (fun k ↦ β (s + k)) n := by
  simp [baseWeight_def, baseProd, Nat.Ico_zero_eq_range, add_assoc, Finset.prod_range_add]

lemma baseProd_div_baseProd {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k) {k n : ℕ} (hk : k < n) :
    baseProd β (k + 1) n / baseProd β 0 n = 1 / baseWeight β k := by
  have h1 := baseProd_mul_baseProd β (Nat.zero_le (k + 1)) hk
  rw [baseProd_zero_succ] at h1
  rw [div_eq_div_iff (baseProd_pos hβ 0 n).ne' (baseWeight_pos hβ k).ne']; linarith

lemma sum_mul_baseProd_div_eq {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k) (n : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, baseProd β (k + 1) n * c k) / baseProd β 0 n =
      ∑ k ∈ Finset.range n, c k / baseWeight β k := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mul_div_right_comm, baseProd_div_baseProd hβ (Finset.mem_range.mp hk), one_div_mul_eq_div]

lemma sum_fin_div_baseWeight {β : ℕ → ℝ} (hpos : ∀ k, 0 < β k) (n : ℕ) (c : Fin n → ℕ) :
    (∑ k : Fin n, baseProd β (k.1 + 1) n * (c k : ℝ)) / baseProd β 0 n =
      ∑ k : Fin n, (c k : ℝ) / baseWeight β k.1 := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_div_right_comm, baseProd_div_baseProd hpos k.2, one_div_mul_eq_div]

/-- A sequence `a : ℕ → ℕ` is a `β`-representation of `x` when
$\sum_{n=0}^{\infty} a_n / \prod_{k=0}^n \beta_k = x$. -/
abbrev IsBaseRepresentation := Numeration.IsCantorRep

lemma isBaseRepresentation_def (β : ℕ → ℝ) (x : ℝ) (a : ℕ → ℕ) :
    IsBaseRepresentation β x a = HasSum (fun n ↦ (a n : ℝ) / baseWeight β n) x := rfl
lemma isBaseRepresentation_iff {β : ℕ → ℝ} {x : ℝ} {a : ℕ → ℕ} :
    IsBaseRepresentation β x a ↔ HasSum (fun n ↦ (a n : ℝ) / baseWeight β n) x := .rfl
lemma IsBaseRepresentation.summable {β : ℕ → ℝ} {x : ℝ} {a : ℕ → ℕ}
    (h : IsBaseRepresentation β x a) : Summable (fun n ↦ (a n : ℝ) / baseWeight β n) :=
  HasSum.summable h

/-- Positive witness: `1 = ∑' n, 1 / 2^(n + 1)` in base `2`. -/
theorem isBaseRepresentation_binary_one :
    IsBaseRepresentation (fun _ ↦ (2 : ℝ)) 1 (fun _ ↦ 1) := by
  rw [isBaseRepresentation_iff]
  have hterm : (fun n : ℕ ↦ ((1 : ℕ) : ℝ) / baseWeight (fun _ ↦ (2 : ℝ)) n) =
      fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; simp [baseWeight_def, pow_succ', mul_comm]
  rw [hterm]
  convert (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
  norm_num

/-- Negative witness: the all-ones sequence does not represent `0` in base `2`. -/
theorem not_isBaseRepresentation_binary_zero :
    ¬ IsBaseRepresentation (fun _ ↦ (2 : ℝ)) 0 (fun _ ↦ 1) := fun h ↦ by
  have := h.unique isBaseRepresentation_binary_one; norm_num at this

/-- A sequence `β : ℕ → ℝ` is a Cantor base when `1 < β n` for all `n` and
$\prod_{k=0}^n \beta_k \to \infty$. -/
def IsCantorBase (β : ℕ → ℝ) : Prop :=
  Numeration.IsCantorBase β ∧ Numeration.HasDivergentProd β

lemma isCantorBase_def (β : ℕ → ℝ) :
    IsCantorBase β = (Numeration.IsCantorBase β ∧ Numeration.HasDivergentProd β) := rfl
@[simp, grind =] lemma isCantorBase_iff {β : ℕ → ℝ} :
    IsCantorBase β ↔ (∀ n, 1 < β n) ∧ Tendsto (baseWeight β) atTop atTop := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.comp (tendsto_add_atTop_nat 1)⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
  rw [Numeration.hasDivergentProd_iff, tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp h2 b
  refine ⟨N₀ + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show N₀ + 1 + m = (N₀ + m) + 1 by omega]
  exact hN₀ (N₀ + m) (by omega)

/-- Positive witness: constant base `2` is a Cantor base. -/
theorem isCantorBase_const_two : IsCantorBase (fun _ ↦ (2 : ℝ)) :=
  ⟨Numeration.isCantorBase_const_two, Numeration.hasDivergentProd_const_two⟩

/-- Negative witness: constant base `1` is not a Cantor base. -/
theorem not_isCantorBase_const_one : ¬ IsCantorBase (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.1 0)

lemma tendsto_const_div_baseProd_zero {β : ℕ → ℝ} (hβ : IsCantorBase β) (C : ℝ) :
    Tendsto (fun n ↦ C / baseProd β 0 n) atTop (nhds 0) := by
  have heq : (fun n ↦ C / baseProd β 0 n) = fun n ↦ C / Numeration.baseProd β n := by
    ext n; simp [baseProd, Numeration.baseProd_def, Nat.Ico_zero_eq_range]
  rw [heq]
  exact hβ.2.tendsto_div_nhds_zero C

lemma isBaseRepresentation_of_rem_le {β : ℕ → ℝ} (hβ : IsCantorBase β)
    {x C : ℝ} {a : ℕ → ℕ} {rem : ℕ → ℝ}
    (hrem : ∀ n, rem n = baseProd β 0 n * x -
      ∑ k ∈ Finset.range n, baseProd β (k + 1) n * (a k : ℝ))
    (hbd : ∀ n, 0 ≤ rem n ∧ rem n ≤ C) : IsBaseRepresentation β x a := by
  have hpos : ∀ k, 0 < β k := fun k ↦ zero_lt_one.trans (hβ.1 k)
  rw [isBaseRepresentation_iff, hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    div_nonneg (Nat.cast_nonneg _) (baseWeight_pos hpos n).le]
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.range n, (a k : ℝ) / baseWeight β k =
      x - rem n / baseProd β 0 n := fun n ↦ by
    rw [← sum_mul_baseProd_div_eq hpos, hrem n, sub_div,
      mul_div_cancel_left₀ _ (baseProd_pos hpos 0 n).ne']; ring
  simp_rw [hsum]
  have hlim0 : Tendsto (fun n ↦ rem n / baseProd β 0 n) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_baseProd_zero hβ C)
      (fun n ↦ div_nonneg (hbd n).1 (baseProd_pos hpos 0 n).le)
      (fun n ↦ div_le_div_of_nonneg_right (hbd n).2 (baseProd_pos hpos 0 n).le)
  simpa using tendsto_const_nhds.sub hlim0

/-- The maximal representable value $x_{\boldsymbol{\beta}} =
\sum_{n=0}^{\infty} (\lceil \beta_n \rceil - 1) / \prod_{k=0}^n \beta_k$ (when summable). -/
noncomputable def maxBaseValue (β : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n

lemma maxBaseValue_def (β : ℕ → ℝ) :
    maxBaseValue β = ∑' n : ℕ, ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n := rfl

/-- When the maximal-digit series converges, `maxBaseValue β` is the greatest real number
admitting a `β`-representation over the digit alphabet `a n < ⌈β n⌉`. -/
theorem maxBaseValue_isGreatest {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k)
    (hs : Summable (fun n ↦ ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n)) :
    IsGreatest
      {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, a n < Nat.ceil (β n)) ∧ IsBaseRepresentation β x a}
      (maxBaseValue β) := by
  refine ⟨⟨fun n ↦ Nat.ceil (β n) - 1,
    fun n ↦ Nat.sub_lt (Nat.ceil_pos.mpr (hβ n)) zero_lt_one, ?_⟩, ?_⟩
  · rw [isBaseRepresentation_iff, maxBaseValue_def]
    exact hs.hasSum
  · rintro x ⟨a, ha_lt, ha_rep⟩
    refine hasSum_le (fun n ↦ ?_) ha_rep hs.hasSum
    refine div_le_div_of_nonneg_right ?_ (baseWeight_pos hβ n).le
    exact_mod_cast Nat.le_sub_one_of_lt (ha_lt n)

private lemma sum_sub_one_div_baseWeight {β : ℕ → ℝ} (hβ : ∀ k, 0 < β k) (N : ℕ) :
    ∑ n ∈ Finset.range N, (β n - 1) / baseWeight β n = 1 - 1 / baseProd β 0 N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← baseProd_zero_succ, baseProd_succ_right _ (Nat.zero_le N)]
    have hpn : baseProd β 0 N ≠ 0 := (baseProd_pos hβ 0 N).ne'
    have hbn : β N ≠ 0 := (hβ N).ne'
    field_simp; ring

/-- For any Cantor base whose `maxBaseValue` series is summable, `1 ≤ maxBaseValue β`. -/
theorem one_le_maxBaseValue {β : ℕ → ℝ} (hβ : IsCantorBase β)
    (hs : Summable (fun n ↦ ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n)) :
    1 ≤ maxBaseValue β := by
  have hpos : ∀ k, 0 < β k := fun k ↦ zero_lt_one.trans (hβ.1 k)
  have hlim1 : Tendsto (fun N ↦ 1 - 1 / baseProd β 0 N) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_baseProd_zero hβ 1)
  refine le_of_tendsto_of_tendsto hlim1 hs.hasSum.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  change 1 - 1 / baseProd β 0 N ≤ _
  rw [← sum_sub_one_div_baseWeight hpos N]
  refine Finset.sum_le_sum fun n _ ↦ div_le_div_of_nonneg_right ?_ (baseWeight_pos hpos n).le
  have h1 : ((Nat.ceil (β n) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (β n) : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (hpos n)).ne')
  linarith [Nat.le_ceil (β n)]

lemma summable_maxBaseValue_shift {β : ℕ → ℝ} (hpos : ∀ k, 0 < β k)
    (hs : Summable (fun n ↦ ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n)) (s : ℕ) :
    Summable (fun n ↦ ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) /
      baseWeight (fun k ↦ β (s + k)) n) := by
  have h1 : Summable (fun n ↦ ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight β (s + n)) := by
    simpa [add_comm] using (summable_nat_add_iff s).mpr hs
  have h2 : (fun n ↦ ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight (fun k ↦ β (s + k)) n) =
      fun n ↦ baseProd β 0 s * (((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight β (s + n)) := by
    ext n; rw [baseWeight_add]
    have hp : baseProd β 0 s ≠ 0 := (baseProd_pos hpos 0 s).ne'; field_simp
  rw [h2]; exact h1.mul_left (baseProd β 0 s)

lemma maxBaseValue_tail_eq {β : ℕ → ℝ} (hpos : ∀ k, 0 < β k)
    (hs : Summable (fun n ↦ ((Nat.ceil (β n) - 1 : ℕ) : ℝ) / baseWeight β n)) (s : ℕ) :
    ∑' n : ℕ, ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight β (s + n) =
      maxBaseValue (fun k ↦ β (s + k)) / baseProd β 0 s := by
  have hsh := summable_maxBaseValue_shift hpos hs s
  have hsum : HasSum (fun n ↦ ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight β (s + n))
      (maxBaseValue (fun k ↦ β (s + k)) / baseProd β 0 s) := by
    have h2 : (fun n ↦ ((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight β (s + n)) =
        fun n ↦ (((Nat.ceil (β (s + n)) - 1 : ℕ) : ℝ) / baseWeight (fun k ↦ β (s + k)) n) /
          baseProd β 0 s := by
      ext n; rw [baseWeight_add]
      have hp : baseProd β 0 s ≠ 0 := (baseProd_pos hpos 0 s).ne'; field_simp
    rw [h2, maxBaseValue_def]
    exact hsh.hasSum.div_const (baseProd β 0 s)
  exact hsum.tsum_eq

lemma baseWeight_one_add_inv (n : ℕ) :
    baseWeight (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) n = (n : ℝ) + 2 := by
  induction n with
  | zero => simp; norm_num
  | succ n ih =>
    rw [baseWeight_succ, ih]; have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp; ring

/-- The sequence `n ↦ 1 + 1 / (n + 1)` is a Cantor base. -/
theorem isCantorBase_one_add_inv : IsCantorBase (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) := by
  rw [isCantorBase_iff]
  refine ⟨fun k ↦ lt_add_of_pos_right 1 (by positivity), ?_⟩
  change Tendsto (fun n ↦ baseWeight (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) n) atTop atTop
  simp_rw [baseWeight_one_add_inv]
  exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

/-- For the harmonic Cantor base `n ↦ 1 + 1 / (n + 1)`, the `maxBaseValue` series diverges,
corresponding to `x_B = ∞`. -/
theorem not_summable_maxBaseValue_one_add_inv :
    ¬ Summable (fun n : ℕ ↦ ((Nat.ceil (1 + 1 / ((n : ℝ) + 1)) - 1 : ℕ) : ℝ) /
        baseWeight (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) n) := by
  have hceil : ∀ n : ℕ, Nat.ceil (1 + 1 / ((n : ℝ) + 1)) = 2 := fun n ↦
    le_antisymm (Nat.ceil_le.mpr (by
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      norm_num; linarith)) (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by norm_num; positivity)))
  have heq : (fun n : ℕ ↦ ((Nat.ceil (1 + 1 / ((n : ℝ) + 1)) - 1 : ℕ) : ℝ) /
        baseWeight (fun k : ℕ ↦ 1 + 1 / ((k : ℝ) + 1)) n) =
      fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2) := by
    ext n; rw [hceil n, baseWeight_one_add_inv]; norm_num
  rw [heq]; intro hs
  have hs0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    rw [← summable_nat_add_iff 2]; simpa [Nat.cast_add, Nat.cast_ofNat] using hs
  exact Real.not_summable_one_div_natCast hs0
end BaseSequencesAndCantor

section RealBaseMaps
open Filter Set

/-- The maximal representable value $x_\beta = (\lceil \beta \rceil - 1) / (\beta - 1)$
for a real base $\beta > 1$. -/
noncomputable def realMaxValue (β : ℝ) : ℝ := ((Nat.ceil β - 1 : ℕ) : ℝ) / (β - 1)

lemma realMaxValue_def (β : ℝ) :
    realMaxValue β = ((Nat.ceil β - 1 : ℕ) : ℝ) / (β - 1) := rfl
lemma real_ceil_sub_one_add_one {t : ℝ} (ht : 0 < t) :
    ((Nat.ceil t - 1 : ℕ) : ℝ) + 1 = (Nat.ceil t : ℝ) := by
  exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr ht).ne')
lemma nat_ceil_lt_add_one_of_neg_one_lt {y : ℝ} (hy : -1 < y) :
    (Nat.ceil y : ℝ) < y + 1 := by
  by_cases hy0 : y ≤ 0
  · rw [Nat.ceil_eq_zero.mpr hy0, Nat.cast_zero]; linarith
  · exact Nat.ceil_lt_add_one (not_le.mp hy0).le

/-- For $\beta > 1$, `1 ≤ realMaxValue β`. -/
theorem one_le_realMaxValue {β : ℝ} (hβ : 1 < β) : 1 ≤ realMaxValue β := by
  rw [realMaxValue_def, one_le_div (sub_pos.mpr hβ)]
  have h1 := real_ceil_sub_one_add_one (zero_lt_one.trans hβ); linarith [Nat.le_ceil β]

lemma realMaxValue_mul_sub_one {β : ℝ} (hβ : 1 < β) :
    (β - 1) * realMaxValue β = ((Nat.ceil β - 1 : ℕ) : ℝ) := by
  rw [realMaxValue_def, mul_div_cancel₀ _ (sub_pos.mpr hβ).ne']

lemma realMaxValue_eq_maxBaseValue_const {β : ℝ} (hβ : 1 < β) :
    realMaxValue β = maxBaseValue (fun _ ↦ β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hterm : (fun n : ℕ ↦ ((Nat.ceil β - 1 : ℕ) : ℝ) / baseWeight (fun _ ↦ β) n) =
      fun n ↦ (((Nat.ceil β - 1 : ℕ) : ℝ) / β) * (1 / β) ^ n := by
    ext n; simp only [baseWeight_def, Finset.prod_const, Finset.card_range, pow_succ', one_div,
      inv_pow]
    ring
  rw [maxBaseValue_def, hterm, tsum_mul_left,
    tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ), realMaxValue_def]
  field_simp [hβ0.ne', (sub_pos.mpr hβ).ne']

/-- For $\beta > 1$, `realMaxValue β` is the greatest real number admitting a $\beta$-representation
over the alphabet $[\![0, \lceil \beta \rceil - 1]\!]$. -/
theorem realMaxValue_isGreatest {β : ℝ} (hβ : 1 < β) :
    IsGreatest
      {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, a n < Nat.ceil β) ∧ IsBaseRepresentation (fun _ ↦ β) x a}
      (realMaxValue β) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hterm : (fun n : ℕ ↦ ((Nat.ceil β - 1 : ℕ) : ℝ) / baseWeight (fun _ ↦ β) n) =
      fun n ↦ (((Nat.ceil β - 1 : ℕ) : ℝ) / β) * (1 / β) ^ n := by
    ext n; simp only [baseWeight_def, Finset.prod_const, Finset.card_range, pow_succ', one_div,
      inv_pow]
    ring
  have hs : Summable (fun n : ℕ ↦ ((Nat.ceil β - 1 : ℕ) : ℝ) / baseWeight (fun _ ↦ β) n) := by
    rw [hterm]
    exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ)).mul_left _
  rw [realMaxValue_eq_maxBaseValue_const hβ]
  exact maxBaseValue_isGreatest (fun _ ↦ hβ0) hs

/-- The extended greedy $\beta$-transformation on $[0, x_\beta)$. -/
noncomputable def extBetaMap (β x : ℝ) : ℝ :=
  if x < 1 then betaMap β x else β * x - ((Nat.ceil β - 1 : ℕ) : ℝ)

lemma extBetaMap_def (β x : ℝ) :
    extBetaMap β x = if x < 1 then betaMap β x else β * x - ((Nat.ceil β - 1 : ℕ) : ℝ) := rfl
lemma extBetaMap_of_lt_one (β : ℝ) {x : ℝ} (hx : x < 1) : extBetaMap β x = betaMap β x := by
  simp [extBetaMap, hx]
lemma extBetaMap_of_one_le (β : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    extBetaMap β x = β * x - ((Nat.ceil β - 1 : ℕ) : ℝ) := by
  simp [extBetaMap, not_lt.mpr hx]

/-- On $[(\lceil \beta \rceil - 1)/\beta, \lceil \beta \rceil / \beta)$, the extended greedy
formula coincides with `betaMap β`. -/
theorem extBetaMap_eq_betaMap_on_Ico {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ico (((Nat.ceil β - 1 : ℕ) : ℝ) / β) ((Nat.ceil β : ℝ) / β)) :
    extBetaMap β x = betaMap β x := by
  by_cases h1 : x < 1
  · exact extBetaMap_of_lt_one β h1
  · rw [extBetaMap_of_one_le β (not_lt.mp h1), betaMap_apply]; symm; rw [Int.fract_eq_iff]
    have hc := real_ceil_sub_one_add_one hβ
    exact ⟨by linarith [(div_le_iff₀' hβ).mp hx.1], by linarith [(lt_div_iff₀' hβ).mp hx.2],
      ((Nat.ceil β - 1 : ℕ) : ℤ), by push_cast; ring⟩

/-- On the overlap $[(\lceil \beta \rceil - 1)/\beta, 1)$, `betaMap β` agrees with the upper
branch $\beta x - (\lceil \beta \rceil - 1)$ of `extBetaMap β`. -/
theorem betaMap_eq_mul_sub_ceil_sub_one_on_overlap {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ico (((Nat.ceil β - 1 : ℕ) : ℝ) / β) 1) :
    betaMap β x = β * x - ((Nat.ceil β - 1 : ℕ) : ℝ) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [betaMap_apply, Int.fract_eq_iff]
  have hc := real_ceil_sub_one_add_one hβ0
  have hle : ((Nat.ceil β - 1 : ℕ) : ℝ) ≤ β * x := (div_le_iff₀' hβ0).mp hx.1
  have hlt : β * x < (Nat.ceil β : ℝ) :=
    (mul_lt_of_lt_one_right hβ0 hx.2).trans_le (Nat.le_ceil β)
  exact ⟨by linarith, by linarith, ((Nat.ceil β - 1 : ℕ) : ℤ), by push_cast; ring⟩

/-- For $\beta > 1$, `extBetaMap β` maps $[0, x_\beta)$ into $[0, x_\beta)$. -/
theorem mapsTo_extBetaMap_Ico {β : ℝ} (hβ : 1 < β) :
    MapsTo (extBetaMap β) (Ico 0 (realMaxValue β)) (Ico 0 (realMaxValue β)) := by
  intro x hx
  by_cases h1 : x < 1
  · rw [extBetaMap_of_lt_one β h1]
    exact ⟨(betaMap_mem_Ico β x).1, (betaMap_mem_Ico β x).2.trans_le (one_le_realMaxValue hβ)⟩
  · rw [extBetaMap_of_one_le β (not_lt.mp h1)]
    have hc : ((Nat.ceil β - 1 : ℕ) : ℝ) < β :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (zero_lt_one.trans hβ)) zero_lt_one)
    have hmul := realMaxValue_mul_sub_one hβ
    exact ⟨by nlinarith [not_lt.mp h1], by nlinarith [hx.2, zero_lt_one.trans hβ]⟩

lemma extBetaMap_iterate_eq_betaMap_iterate (β : ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    (extBetaMap β)^[n] x = (betaMap β)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact extBetaMap_of_lt_one β (((mapsTo_betaMap_Ico β).iterate n) hx).2

/-- For $\beta > 1$ and $x \in [0, x_\beta)$, the orbit under `extBetaMap β` eventually enters
and stays in $[0, 1)$. -/
theorem eventually_mem_Ico_one_extBetaMap {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ico 0 (realMaxValue β)) :
    ∃ N : ℕ, ∀ n ≥ N, (extBetaMap β)^[n] x ∈ Ico 0 1 := by
  have h1 : ∃ N : ℕ, (extBetaMap β)^[N] x ∈ Ico 0 1 := by
    by_contra hno; push Not at hno
    have hge : ∀ n : ℕ, 1 ≤ (extBetaMap β)^[n] x := fun n ↦
      by_contra fun hlt ↦ hno n ⟨((mapsTo_extBetaMap_Ico hβ).iterate n hx).1, not_le.mp hlt⟩
    have hdiff : ∀ n : ℕ, realMaxValue β - (extBetaMap β)^[n] x =
        β ^ n * (realMaxValue β - x) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', extBetaMap_of_one_le β (hge n), pow_succ']
        have hmul := realMaxValue_mul_sub_one hβ; nlinarith
    have hpos : 0 < realMaxValue β - x := sub_pos.mpr hx.2
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ)
      (realMaxValue β / (realMaxValue β - x))).exists
    have hlt : realMaxValue β ≤ β ^ N * (realMaxValue β - x) := by
      simpa [div_mul_cancel₀ _ hpos.ne'] using mul_le_mul_of_nonneg_right hN hpos.le
    linarith [hdiff N, hge N]
  obtain ⟨N, hN⟩ := h1; refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, extBetaMap_iterate_eq_betaMap_iterate β hN]
  exact ((mapsTo_betaMap_Ico β).iterate k) hN

/-- The lazy $\beta$-transformation $L_\beta$ on $(0, x_\beta]$. -/
noncomputable def lazyBetaMap (β x : ℝ) : ℝ :=
  if x ≤ realMaxValue β - 1 then β * x else β * x - (Nat.ceil (β * x - realMaxValue β) : ℝ)

lemma lazyBetaMap_def (β x : ℝ) :
    lazyBetaMap β x = if x ≤ realMaxValue β - 1 then β * x
      else β * x - (Nat.ceil (β * x - realMaxValue β) : ℝ) := rfl
lemma lazyBetaMap_of_le (β : ℝ) {x : ℝ} (hx : x ≤ realMaxValue β - 1) :
    lazyBetaMap β x = β * x := by simp [lazyBetaMap, hx]
lemma lazyBetaMap_of_lt (β : ℝ) {x : ℝ} (hx : realMaxValue β - 1 < x) :
    lazyBetaMap β x = β * x - (Nat.ceil (β * x - realMaxValue β) : ℝ) := by
  simp [lazyBetaMap, not_le.mpr hx]

/-- On $((x_\beta - 1)/\beta, x_\beta / \beta]$, the two branches of `lazyBetaMap β` coincide. -/
theorem lazyBetaMap_eq_mul_on_Ioc {β x : ℝ} (hβ : 0 < β)
    (hx : x ∈ Ioc ((realMaxValue β - 1) / β) (realMaxValue β / β)) :
    lazyBetaMap β x = β * x := by
  by_cases hle : x ≤ realMaxValue β - 1
  · exact lazyBetaMap_of_le β hle
  · rw [lazyBetaMap_of_lt β (not_le.mp hle)]
    have hc : Nat.ceil (β * x - realMaxValue β) = 0 :=
      Nat.ceil_eq_zero.mpr (by linarith [(le_div_iff₀' hβ).mp hx.2])
    simp [hc]

/-- On the overlap $((x_\beta - 1)/\beta, x_\beta / \beta]$, the integer ceiling
$\lceil \beta x - x_\beta \rceil$ equals `0`. -/
theorem int_ceil_sub_realMaxValue_eq_zero_on_overlap {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ioc ((realMaxValue β - 1) / β) (realMaxValue β / β)) :
    Int.ceil (β * x - realMaxValue β) = 0 := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [Int.ceil_eq_iff]
  simp only [Int.cast_zero, zero_sub]
  exact ⟨by linarith [(div_lt_iff₀' hβ0).mp hx.1],
    by linarith [(le_div_iff₀' hβ0).mp hx.2]⟩

/-- For $\beta > 1$, `lazyBetaMap β` maps $(x_\beta - 1, x_\beta]$ into $(x_\beta - 1, x_\beta]$. -/
theorem mapsTo_lazyBetaMap_Ioc_core {β : ℝ} (hβ : 1 < β) :
    MapsTo (lazyBetaMap β)
      (Ioc (realMaxValue β - 1) (realMaxValue β))
      (Ioc (realMaxValue β - 1) (realMaxValue β)) := by
  intro x hx; rw [lazyBetaMap_of_lt β hx.1]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hmul : β * realMaxValue β - realMaxValue β = ((Nat.ceil β - 1 : ℕ) : ℝ) := by
    linarith [realMaxValue_mul_sub_one hβ]
  have hy : -1 < β * x - realMaxValue β := by
    have hceil : (β : ℝ) ≤ ((Nat.ceil β - 1 : ℕ) : ℝ) + 1 := by
      rw [real_ceil_sub_one_add_one hβ0]; exact Nat.le_ceil β
    nlinarith [hx.1]
  exact ⟨by linarith [nat_ceil_lt_add_one_of_neg_one_lt hy],
    by linarith [Nat.le_ceil (β * x - realMaxValue β)]⟩

/-- For $\beta > 1$, `lazyBetaMap β` maps $(x_\beta - 1, x_\beta]$ surjectively onto itself. -/
theorem surjOn_lazyBetaMap_Ioc_core {β : ℝ} (hβ : 1 < β) :
    SurjOn (lazyBetaMap β)
      (Ioc (realMaxValue β - 1) (realMaxValue β))
      (Ioc (realMaxValue β - 1) (realMaxValue β)) := by
  intro y hy
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hmul := realMaxValue_mul_sub_one hβ
  let c : ℕ := Nat.ceil β - 1
  have hx1 : realMaxValue β - 1 < (y + (c : ℝ)) / β := by
    rw [lt_div_iff₀ hβ0]; nlinarith [hy.1]
  have hx2 : (y + (c : ℝ)) / β ≤ realMaxValue β := by
    rw [div_le_iff₀ hβ0]; nlinarith [hy.2]
  refine ⟨(y + (c : ℝ)) / β, ⟨hx1, hx2⟩, ?_⟩
  rw [lazyBetaMap_of_lt β hx1, mul_div_cancel₀ _ hβ0.ne']
  have hceil : Nat.ceil (y + (c : ℝ) - realMaxValue β) = c := by
    refine le_antisymm (Nat.ceil_le.mpr (by linarith [hy.2])) ?_
    by_contra hlt
    have hle : (Nat.ceil (y + (c : ℝ) - realMaxValue β) : ℝ) + 1 ≤ (c : ℝ) := by
      exact_mod_cast not_le.mp hlt
    linarith [Nat.le_ceil (y + (c : ℝ) - realMaxValue β), hy.1]
  rw [hceil]; ring

/-- For $\beta > 1$, `lazyBetaMap β '' (x_\beta - 1, x_\beta] = (x_\beta - 1, x_\beta]`. -/
theorem image_lazyBetaMap_Ioc_core {β : ℝ} (hβ : 1 < β) :
    lazyBetaMap β '' Ioc (realMaxValue β - 1) (realMaxValue β) =
      Ioc (realMaxValue β - 1) (realMaxValue β) :=
  (mapsTo_lazyBetaMap_Ioc_core hβ).image_subset.antisymm (surjOn_lazyBetaMap_Ioc_core hβ)

/-- For $\beta > 1$, `lazyBetaMap β` maps $(0, x_\beta]$ into $(0, x_\beta]$. -/
theorem mapsTo_lazyBetaMap_Ioc {β : ℝ} (hβ : 1 < β) :
    MapsTo (lazyBetaMap β) (Ioc 0 (realMaxValue β)) (Ioc 0 (realMaxValue β)) := by
  intro x hx
  by_cases hle : x ≤ realMaxValue β - 1
  · rw [lazyBetaMap_of_le β hle]; have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hc : ((Nat.ceil β - 1 : ℕ) : ℝ) < β := by
      have h1 := real_ceil_sub_one_add_one hβ0; linarith [Nat.ceil_lt_add_one hβ0.le]
    have hmul := realMaxValue_mul_sub_one hβ
    exact ⟨mul_pos hβ0 hx.1, by nlinarith⟩
  · have hm := mapsTo_lazyBetaMap_Ioc_core hβ ⟨not_le.mp hle, hx.2⟩
    exact ⟨(sub_nonneg.mpr (one_le_realMaxValue hβ)).trans_lt hm.1, hm.2⟩

/-- For $\beta > 1$ and $x \in (0, x_\beta]$, the orbit under `lazyBetaMap β` eventually enters
and stays in $(x_\beta - 1, x_\beta]$. -/
theorem eventually_mem_Ioc_core_lazyBetaMap {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ioc 0 (realMaxValue β)) :
    ∃ N : ℕ, ∀ n ≥ N, (lazyBetaMap β)^[n] x ∈ Ioc (realMaxValue β - 1) (realMaxValue β) := by
  have h1 : ∃ N : ℕ, (lazyBetaMap β)^[N] x ∈ Ioc (realMaxValue β - 1) (realMaxValue β) := by
    by_contra hno; push Not at hno
    have hle : ∀ n : ℕ, (lazyBetaMap β)^[n] x ≤ realMaxValue β - 1 := fun n ↦
      by_contra fun hgt ↦ hno n ⟨not_le.mp hgt, ((mapsTo_lazyBetaMap_Ioc hβ).iterate n hx).2⟩
    have hpow : ∀ n : ℕ, (lazyBetaMap β)^[n] x = β ^ n * x := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', lazyBetaMap_of_le β (hle n), ih, pow_succ']; ring
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hβ)
      (realMaxValue β / x)).exists
    have hgt : realMaxValue β ≤ β ^ N * x := by
      simpa [div_mul_cancel₀ _ hx.1.ne'] using mul_le_mul_of_nonneg_right hN hx.1.le
    linarith [hpow N, hle N]
  obtain ⟨N, hN⟩ := h1; refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  exact ((mapsTo_lazyBetaMap_Ioc_core hβ).iterate k) hN

/-- The $n$-th digit of the lazy $\beta$-expansion of `x` for a real base $\beta$. -/
noncomputable def lazyBetaDigit (β x : ℝ) (n : ℕ) : ℕ :=
  if (lazyBetaMap β)^[n] x ≤ realMaxValue β - 1 then 0
  else Nat.ceil (β * (lazyBetaMap β)^[n] x - realMaxValue β)

lemma lazyBetaDigit_def (β x : ℝ) (n : ℕ) :
    lazyBetaDigit β x n =
      if (lazyBetaMap β)^[n] x ≤ realMaxValue β - 1 then 0
      else Nat.ceil (β * (lazyBetaMap β)^[n] x - realMaxValue β) := rfl

/-- On $(x_\beta - 1, x_\beta]$, the lazy digit is given by
$a_n = \lceil \beta L_\beta^n(x) - x_\beta \rceil$ for all $n \in \mathbb{N}$. -/
theorem lazyBetaDigit_eq_ceil_of_mem_core {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ioc (realMaxValue β - 1) (realMaxValue β)) (n : ℕ) :
    lazyBetaDigit β x n = Nat.ceil (β * (lazyBetaMap β)^[n] x - realMaxValue β) := by
  have hxn := ((mapsTo_lazyBetaMap_Ioc_core hβ).iterate n) hx
  simp [lazyBetaDigit_def, not_le.mpr hxn.1]

lemma lazyBetaDigit_eq_ceil {β : ℝ} (hβ : 1 < β) (x : ℝ) (n : ℕ) :
    lazyBetaDigit β x n = Nat.ceil (β * (lazyBetaMap β)^[n] x - realMaxValue β) := by
  rw [lazyBetaDigit_def]
  split_ifs with hle
  · have hβ0 : 0 < β := zero_lt_one.trans hβ
    have hc : ((Nat.ceil β - 1 : ℕ) : ℝ) < β :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hβ0) zero_lt_one)
    have hmul := realMaxValue_mul_sub_one hβ
    have hneg : β * (lazyBetaMap β)^[n] x - realMaxValue β ≤ 0 := by nlinarith
    exact (Nat.ceil_eq_zero.mpr hneg).symm
  · rfl

lemma lazyBetaDigit_lt_ceil {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ioc 0 (realMaxValue β)) (n : ℕ) :
    lazyBetaDigit β x n < Nat.ceil β := by
  rw [lazyBetaDigit_eq_ceil hβ x n]
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hxn := ((mapsTo_lazyBetaMap_Ioc hβ).iterate n) hx
  have hmul := realMaxValue_mul_sub_one hβ
  have hle : β * (lazyBetaMap β)^[n] x - realMaxValue β ≤ ((Nat.ceil β - 1 : ℕ) : ℝ) := by
    nlinarith [hxn.2]
  have hceil := Nat.ceil_le.mpr hle
  have hpos : 0 < Nat.ceil β := Nat.ceil_pos.mpr hβ0
  omega

lemma lazyBetaMap_iterate_succ (β x : ℝ) (n : ℕ) :
    (lazyBetaMap β)^[n + 1] x = β * (lazyBetaMap β)^[n] x - (lazyBetaDigit β x n : ℝ) := by
  rw [Function.iterate_succ_apply', lazyBetaMap_def, lazyBetaDigit_def]
  split_ifs <;> simp

private lemma sum_lazyBetaDigit_div_pow {β : ℝ} (hβ : 0 < β) (x : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (lazyBetaDigit β x n : ℝ) / β ^ (n + 1) =
      x - (lazyBetaMap β)^[N] x / β ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, lazyBetaMap_iterate_succ, pow_succ]
    have hne : β ^ N ≠ 0 := pow_ne_zero N hβ.ne'
    have hbne : β ≠ 0 := hβ.ne'
    field_simp
    ring

/-- Step-by-step lazy algorithm characterization for a real base $\beta > 1$:
`lazyBetaDigit β x N` is the least digit in $[\![0, \lceil \beta \rceil - 1]\!]$ such that
$\sum_{n=0}^{N-1} a_n / \beta^{n+1} + d / \beta^{N+1} + x_\beta / \beta^{N+1} \ge x$. -/
theorem lazyBetaDigit_isLeast {β : ℝ} (hβ : 1 < β) {x : ℝ} (hx : x ∈ Ioc 0 (realMaxValue β))
    (N : ℕ) :
    IsLeast
      {d : ℕ | d < Nat.ceil β ∧
        x ≤ (∑ n ∈ Finset.range N, (lazyBetaDigit β x n : ℝ) / β ^ (n + 1)) +
          (d : ℝ) / β ^ (N + 1) + realMaxValue β / β ^ (N + 1)}
      (lazyBetaDigit β x N) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have hsum := sum_lazyBetaDigit_div_pow hβ0 x N
  have hiff (d : ℕ) :
      x ≤ (∑ n ∈ Finset.range N, (lazyBetaDigit β x n : ℝ) / β ^ (n + 1)) +
        (d : ℝ) / β ^ (N + 1) + realMaxValue β / β ^ (N + 1) ↔
        β * (lazyBetaMap β)^[N] x - realMaxValue β ≤ (d : ℝ) := by
    rw [hsum, pow_succ]
    have hpN : 0 < β ^ N := pow_pos hβ0 N
    have hden : 0 < β ^ N * β := mul_pos hpN hβ0
    constructor <;> intro h
    · have h' : (lazyBetaMap β)^[N] x / β ^ N ≤
          ((d : ℝ) + realMaxValue β) / (β ^ N * β) := by rw [add_div]; linarith
      rw [div_le_div_iff₀ hpN hden] at h'; nlinarith
    · have h' : (lazyBetaMap β)^[N] x / β ^ N ≤
          ((d : ℝ) + realMaxValue β) / (β ^ N * β) := by
        rw [div_le_div_iff₀ hpN hden]; nlinarith
      rw [add_div] at h'; linarith
  refine ⟨⟨lazyBetaDigit_lt_ceil hβ hx N, (hiff _).mpr ?_⟩, fun d ⟨_, hd2⟩ ↦ ?_⟩
  · rw [lazyBetaDigit_eq_ceil hβ x N]; exact Nat.le_ceil _
  · rw [lazyBetaDigit_eq_ceil hβ x N]; exact Nat.ceil_le.mpr ((hiff d).mp hd2)

/-- Equivalent infinite-tail formulation of the lazy algorithm for a real base $\beta > 1$:
`lazyBetaDigit β x N` is the least digit in $[\![0, \lceil \beta \rceil - 1]\!]$ such that
$\sum_{n=0}^{N-1} a_n / \beta^{n+1} + d / \beta^{N+1} +
\sum_{n=N+1}^{\infty} (\lceil \beta \rceil - 1) / \beta^{n+1} \ge x$. -/
theorem lazyBetaDigit_isLeast_tsum {β : ℝ} (hβ : 1 < β) {x : ℝ}
    (hx : x ∈ Ioc 0 (realMaxValue β)) (N : ℕ) :
    IsLeast
      {d : ℕ | d < Nat.ceil β ∧
        x ≤ (∑ n ∈ Finset.range N, (lazyBetaDigit β x n : ℝ) / β ^ (n + 1)) +
          (d : ℝ) / β ^ (N + 1) +
          ∑' m : ℕ, ((Nat.ceil β - 1 : ℕ) : ℝ) / β ^ (N + 1 + m + 1)}
      (lazyBetaDigit β x N) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  have htail : ∑' m : ℕ, ((Nat.ceil β - 1 : ℕ) : ℝ) / β ^ (N + 1 + m + 1) =
      realMaxValue β / β ^ (N + 1) := by
    have hterm : (fun m : ℕ ↦ ((Nat.ceil β - 1 : ℕ) : ℝ) / β ^ (N + 1 + m + 1)) =
        fun m ↦ (((Nat.ceil β - 1 : ℕ) : ℝ) / β ^ (N + 2)) * (1 / β) ^ m := by
      ext m
      rw [show N + 1 + m + 1 = (N + 2) + m by omega, pow_add, one_div, inv_pow]
      ring
    rw [hterm, tsum_mul_left,
      tsum_geometric_of_lt_one (by positivity) ((div_lt_one hβ0).mpr hβ), realMaxValue_def,
      show N + 2 = (N + 1) + 1 by omega, pow_succ]
    have hne1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
    have hne2 : β ^ (N + 1) ≠ 0 := pow_ne_zero _ hβ0.ne'
    field_simp [hβ0.ne', hne1, hne2]
  simpa [htail] using lazyBetaDigit_isLeast hβ hx N

/-- Convergence of the lazy $\beta$-expansion on $(0, x_\beta]$. -/
theorem isBaseRepresentation_lazyBetaDigit {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ioc 0 (realMaxValue β)) :
    IsBaseRepresentation (fun _ ↦ β) x (lazyBetaDigit β x) := by
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [isBaseRepresentation_iff, hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    div_nonneg (Nat.cast_nonneg _) (baseWeight_pos (fun _ ↦ hβ0) n).le]
  have hbw : ∀ n : ℕ, baseWeight (fun _ ↦ β) n = β ^ (n + 1) := fun n ↦ by
    simp [baseWeight_def]
  simp_rw [hbw, sum_lazyBetaDigit_div_pow hβ0 x]
  have hlimC : Tendsto (fun N : ℕ ↦ realMaxValue β / β ^ N) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := realMaxValue β)).mul
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hβ))
  have hlim0 : Tendsto (fun N : ℕ ↦ (lazyBetaMap β)^[N] x / β ^ N) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimC (fun N ↦ ?_)
      (fun N ↦ ?_)
    · exact div_nonneg (((mapsTo_lazyBetaMap_Ioc hβ).iterate N) hx).1.le (pow_nonneg hβ0.le N)
    · exact div_le_div_of_nonneg_right (((mapsTo_lazyBetaMap_Ioc hβ).iterate N) hx).2
        (pow_nonneg hβ0.le N)
  simpa using tendsto_const_nhds.sub hlim0
end RealBaseMaps

section CantorGreedy
open Filter Set

/-- Iterated composition $T_{\beta_{n-1}} \circ \cdots \circ T_{\beta_0}(x)$ of greedy
real-base transformations along a sequence `β : ℕ → ℝ`. -/
noncomputable def seqGreedyCompose (β : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Nat.recOn n x fun k y ↦ betaMap (β k) y

lemma seqGreedyCompose_def (β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    seqGreedyCompose β n x = Nat.recOn n x (fun k y ↦ betaMap (β k) y) := rfl
@[simp, grind =] lemma seqGreedyCompose_zero (β : ℕ → ℝ) (x : ℝ) :
    seqGreedyCompose β 0 x = x := rfl
@[simp, grind =] lemma seqGreedyCompose_succ (β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    seqGreedyCompose β (n + 1) x = betaMap (β n) (seqGreedyCompose β n x) := rfl
lemma seqGreedyCompose_const (β : ℝ) (n : ℕ) (x : ℝ) :
    seqGreedyCompose (fun _ ↦ β) n x = (betaMap β)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [seqGreedyCompose_succ, Function.iterate_succ_apply', ih]
lemma seqGreedyCompose_mem_Ico (β : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) :
    ∀ n : ℕ, seqGreedyCompose β n x ∈ Ico 0 1
  | 0 => hx
  | _ + 1 => betaMap_mem_Ico _ _

/-- Remainder sequence $y_n$ generated by the extended greedy algorithm along `β : ℕ → ℝ`. -/
noncomputable def greedyRem (β : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Nat.recOn n x fun k y ↦ extBetaMap (β k) y

lemma greedyRem_def (β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    greedyRem β n x = Nat.recOn n x (fun k y ↦ extBetaMap (β k) y) := rfl
@[simp, grind =] lemma greedyRem_zero (β : ℕ → ℝ) (x : ℝ) : greedyRem β 0 x = x := rfl
@[simp, grind =] lemma greedyRem_succ (β : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    greedyRem β (n + 1) x = extBetaMap (β n) (greedyRem β n x) := rfl

lemma greedyRem_eq_seqGreedyCompose (β : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyRem β n x = seqGreedyCompose β n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [greedyRem_succ, seqGreedyCompose_succ, ih]
    exact extBetaMap_of_lt_one _ (seqGreedyCompose_mem_Ico β hx n).2

/-- On $[0, 1)$, `greedyRem` agrees with `Numeration.greedyRem`. -/
theorem greedyRem_eq_numeration_greedyRem {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k)
    {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyRem β n x = Numeration.greedyRem β x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hmem := Numeration.greedyRem_mem_Ico hβ hx n
    rw [greedyRem_succ, ih, extBetaMap_of_lt_one _ hmem.2, betaMap_apply, Int.fract,
      Numeration.greedyRem_succ, Numeration.greedyDigit_def]
    have hnn : 0 ≤ β n * Numeration.greedyRem β x n :=
      mul_nonneg (zero_lt_one.trans (hβ n)).le hmem.1
    rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
      by exact_mod_cast Nat.lt_floor_add_one (β n * Numeration.greedyRem β x n)⟩,
      Int.cast_natCast]

/-- The $n$-th digit of the greedy expansion of $x$ in base sequence `β : ℕ → ℝ`. -/
noncomputable def greedyDigit (β : ℕ → ℝ) (x : ℝ) (n : ℕ) : ℕ :=
  if greedyRem β n x < 1 then Nat.floor (β n * greedyRem β n x) else Nat.ceil (β n) - 1

lemma greedyDigit_def (β : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    greedyDigit β x n =
      if greedyRem β n x < 1 then Nat.floor (β n * greedyRem β n x) else Nat.ceil (β n) - 1 := rfl
lemma greedyDigit_eq_floor_of_mem_Ico (β : ℕ → ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyDigit β x n = Nat.floor (β n * seqGreedyCompose β n x) := by
  simp [greedyDigit_def, greedyRem_eq_seqGreedyCompose β hx n, (seqGreedyCompose_mem_Ico β hx n).2]

/-- On $[0, 1)$, `greedyDigit` agrees with `Numeration.greedyDigit`. -/
theorem greedyDigit_eq_numeration_greedyDigit {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k)
    {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyDigit β x n = Numeration.greedyDigit β x n := by
  simp [greedyDigit_def, greedyRem_eq_numeration_greedyRem hβ hx n,
    (Numeration.greedyRem_mem_Ico hβ hx n).2, Numeration.greedyDigit_def]

/-- For a real base $\beta$ and $x \in [0, 1)$, the $n$-th greedy digit is
$a_n = \lfloor \beta T_\beta^n(x) \rfloor$. -/
theorem greedyDigit_const_eq_floor_betaMap (β : ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyDigit (fun _ ↦ β) x n = Nat.floor (β * (betaMap β)^[n] x) := by
  rw [greedyDigit_eq_floor_of_mem_Ico (fun _ ↦ β) hx n, seqGreedyCompose_const]

lemma greedyRem_nonneg {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ greedyRem β n x := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [greedyRem_succ]
    by_cases h1 : greedyRem β n x < 1
    · rw [extBetaMap_of_lt_one _ h1]; exact (betaMap_mem_Ico _ _).1
    · rw [extBetaMap_of_one_le _ (not_lt.mp h1)]
      have hbn : 0 < β n := zero_lt_one.trans (hβ n)
      have hc : ((Nat.ceil (β n) - 1 : ℕ) : ℝ) < β n :=
        Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hbn) zero_lt_one)
      nlinarith [not_lt.mp h1]

lemma greedyDigit_lt_ceil {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    greedyDigit β x n < Nat.ceil (β n) := by
  rw [greedyDigit_def]; have hbn : 0 < β n := zero_lt_one.trans (hβ n)
  split_ifs with h1
  · exact Nat.lt_ceil.mpr
      ((Nat.floor_le (mul_nonneg hbn.le (greedyRem_nonneg hβ hx n))).trans_lt
        (mul_lt_of_lt_one_right hbn h1))
  · exact Nat.sub_lt (Nat.ceil_pos.mpr hbn) zero_lt_one

lemma greedyRem_eq_sub_sum {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    greedyRem β n x =
      baseProd β 0 n * x -
        ∑ k ∈ Finset.range n, baseProd β (k + 1) n * (greedyDigit β x k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : greedyRem β (n + 1) x = β n * greedyRem β n x - (greedyDigit β x n : ℝ) := by
      rw [greedyRem_succ, greedyDigit_def]
      split_ifs with h1
      · rw [extBetaMap_of_lt_one _ h1, betaMap_apply, Int.fract]
        have hnn : 0 ≤ β n * greedyRem β n x :=
          mul_nonneg (zero_lt_one.trans (hβ n)).le (greedyRem_nonneg hβ hx n)
        rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast Nat.floor_le hnn,
          by exact_mod_cast Nat.lt_floor_add_one (β n * greedyRem β n x)⟩, Int.cast_natCast]
      · rw [extBetaMap_of_one_le _ (not_lt.mp h1)]
    rw [hstep, ih, baseProd_succ_right _ (Nat.zero_le n), Finset.sum_range_succ,
      baseProd_self, one_mul, mul_sub, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, β n * (baseProd β (k + 1) n * (greedyDigit β x k : ℝ)) =
        ∑ k ∈ Finset.range n, baseProd β (k + 1) (n + 1) * (greedyDigit β x k : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [baseProd_succ_right _ (Finset.mem_range.mp hk)]; ring
    rw [hsum]; ring

/-- The greedy tuple `(greedyDigit β x 0, ..., greedyDigit β x (n - 1))` is the lexicographically
greatest `n`-tuple in $\prod_{k=0}^{n-1} [\![0, \lceil \beta_k \rceil - 1]\!]$ whose weighted sum
does not exceed `x`. -/
theorem greedyTuple_isGreatest {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    IsGreatest
      {c : Lex (Fin n → ℕ) | (∀ k, c k < Nat.ceil (β k.1)) ∧
        (∑ k : Fin n, baseProd β (k.1 + 1) n * (c k : ℝ)) / baseProd β 0 n ≤ x}
      (toLex fun k : Fin n ↦ greedyDigit β x k.1) := by
  have hpos : ∀ k, 0 < β k := fun k ↦ zero_lt_one.trans (hβ k)
  refine ⟨⟨fun k ↦ greedyDigit_lt_ceil hβ hx k.1, ?_⟩, fun c' ⟨hc'_lt, hc'_le⟩ ↦ ?_⟩
  · simp only [Pi.toLex_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ baseProd β (k + 1) n * (greedyDigit β x k : ℝ)),
      div_le_iff₀ (baseProd_pos hpos 0 n)]
    linarith [greedyRem_eq_sub_sum hβ hx n, greedyRem_nonneg hβ hx n]
  · refine not_lt.mp fun hlt ↦ ?_; obtain ⟨m, hm_eq, hm_lt⟩ := hlt; have hm := m.2
    have hfull : ∑ k : Fin n, (c' k : ℝ) / baseWeight β k.1 ≤ x := by
      rwa [← sum_fin_div_baseWeight hpos n (fun k ↦ c' k)]
    have hsub : ∑ k ∈ Finset.range (m.1 + 1),
        (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) / baseWeight β k ≤ x := by
      refine le_trans ?_ hfull
      have h1 : ∑ k ∈ Finset.range (m.1 + 1),
            (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) / baseWeight β k =
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k.1 ≤ m.1),
            (c' k : ℝ) / baseWeight β k.1 :=
        Finset.sum_bij (fun k hk ↦ ⟨k, by simp only [Finset.mem_range] at hk; omega⟩)
          (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_range] at hk; dsimp only; omega⟩)
          (fun _ _ _ _ h ↦ Fin.val_eq_of_eq h)
          (fun k hk ↦ ⟨k.1, Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2), rfl⟩)
          (fun k hk ↦ by simp only [Finset.mem_range] at hk; simp [show k < n by omega])
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun k _ _ ↦ div_nonneg (Nat.cast_nonneg _) (baseWeight_pos hpos k.1).le)
    have hmul : ∑ k ∈ Finset.range (m.1 + 1), baseProd β (k + 1) (m.1 + 1) *
        (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) ≤ x * baseProd β 0 (m.1 + 1) := by
      rwa [← div_le_iff₀ (baseProd_pos hpos 0 (m.1 + 1)), sum_mul_baseProd_div_eq hpos]
    rw [Finset.sum_range_succ, baseProd_self, one_mul] at hmul
    simp only [hm, ↓reduceDIte] at hmul
    have hpref : ∑ k ∈ Finset.range m.1, baseProd β (k + 1) (m.1 + 1) *
        (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) =
        β m.1 * ∑ k ∈ Finset.range m.1, baseProd β (k + 1) m.1 * (greedyDigit β x k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m.1 := Finset.mem_range.mp hk
      have heq : greedyDigit β x k = c' ⟨k, by omega⟩ := hm_eq ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr hkm)
      simp only [show k < n by omega, ↓reduceDIte, ← heq, baseProd_succ_right _ hkm]; ring
    rw [hpref, baseProd_succ_right _ (Nat.zero_le m.1)] at hmul
    have hrem := greedyRem_eq_sub_sum hβ hx m.1
    have hle_rem : (c' m : ℝ) ≤ β m.1 * greedyRem β m.1 x := by
      have hm_eq' : (⟨m.1, hm⟩ : Fin n) = m := rfl
      have hcomm : x * (baseProd β 0 m.1 * β m.1) = β m.1 * (baseProd β 0 m.1 * x) := by ring
      rw [hm_eq', hcomm] at hmul; rw [hrem, mul_sub]; linarith
    have hm_succ : (greedyDigit β x m.1 : ℝ) + 1 ≤ (c' m : ℝ) := by exact_mod_cast hm_lt
    rw [greedyDigit_def] at hm_succ
    split_ifs at hm_succ with h1
    · linarith [Nat.lt_floor_add_one (β m.1 * greedyRem β m.1 x)]
    · have hlt_ceil : (c' m : ℝ) < Nat.ceil (β m.1) := by exact_mod_cast hc'_lt m
      linarith [real_ceil_sub_one_add_one (hpos m.1)]

/-- Step-by-step greedy algorithm characterization: `greedyDigit β x N` is the greatest digit in
$[\![0, \lceil \beta_N \rceil - 1]\!]$ whose cumulative series up to index `N` is `≤ x`. -/
theorem greedyDigit_isGreatest {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k) {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    IsGreatest
      {d : ℕ | d < Nat.ceil (β N) ∧
        (∑ n ∈ Finset.range N, (greedyDigit β x n : ℝ) / baseWeight β n) +
          (d : ℝ) / baseWeight β N ≤ x}
      (greedyDigit β x N) := by
  have hpos : ∀ k, 0 < β k := fun k ↦ zero_lt_one.trans (hβ k)
  have hsum : ∑ n ∈ Finset.range N, (greedyDigit β x n : ℝ) / baseWeight β n =
      x - greedyRem β N x / baseProd β 0 N := by
    rw [← sum_mul_baseProd_div_eq hpos, greedyRem_eq_sub_sum hβ hx N, sub_div,
      mul_div_cancel_left₀ _ (baseProd_pos hpos 0 N).ne']; ring
  have hiff (d : ℕ) : (∑ n ∈ Finset.range N, (greedyDigit β x n : ℝ) / baseWeight β n) +
        (d : ℝ) / baseWeight β N ≤ x ↔ (d : ℝ) ≤ β N * greedyRem β N x := by
    rw [hsum, ← baseProd_zero_succ, baseProd_succ_right _ (Nat.zero_le N)]
    have hp0 : 0 < baseProd β 0 N := baseProd_pos hpos 0 N
    have hden : 0 < baseProd β 0 N * β N := mul_pos hp0 (hpos N)
    constructor <;> intro h
    · have h' : (d : ℝ) / (baseProd β 0 N * β N) ≤ greedyRem β N x / baseProd β 0 N := by linarith
      rw [div_le_div_iff₀ hden hp0] at h'; nlinarith
    · have h' : (d : ℝ) / (baseProd β 0 N * β N) ≤ greedyRem β N x / baseProd β 0 N := by
        rw [div_le_div_iff₀ hden hp0]; nlinarith
      linarith
  refine ⟨⟨greedyDigit_lt_ceil hβ hx N, (hiff _).mpr ?_⟩, fun d ⟨hd1, hd2⟩ ↦ ?_⟩
  · rw [greedyDigit_def]; split_ifs with h1
    · exact Nat.floor_le (mul_nonneg (hpos N).le (greedyRem_nonneg hβ hx N))
    · have hlt : ((Nat.ceil (β N) - 1 : ℕ) : ℝ) < β N :=
        Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (hpos N)) zero_lt_one)
      nlinarith [not_lt.mp h1]
  · have hd_le := (hiff d).mp hd2
    rw [greedyDigit_def]; split_ifs with h1
    · exact Nat.le_floor hd_le
    · omega

/-- For any base sequence `β` with `1 < β n`, `x ∈ [0, 1)`, and the lexicographically greatest
tuple `c`, $T_{\beta_{n-1}} \circ \cdots \circ T_{\beta_0}(x)$ equals
$\beta_{n-1}\cdots \beta_0 x - \sum_{k=0}^{n-1} \beta_{n-1}\cdots\beta_{k+1} c_k$. -/
theorem seqGreedyCompose_eq_of_isGreatest {β : ℕ → ℝ} (hβ : ∀ k, 1 < β k)
    {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) {c : Lex (Fin n → ℕ)}
    (hc : IsGreatest
      {c : Lex (Fin n → ℕ) | (∀ k, c k < Nat.ceil (β k.1)) ∧
        (∑ k : Fin n, baseProd β (k.1 + 1) n * (c k : ℝ)) / baseProd β 0 n ≤ x} c) :
    seqGreedyCompose β n x =
      baseProd β 0 n * x - ∑ k : Fin n, baseProd β (k.1 + 1) n * (c k : ℝ) := by
  have heq : c = toLex fun k : Fin n ↦ greedyDigit β x k.1 :=
    hc.unique (greedyTuple_isGreatest hβ hx.1 n)
  subst heq
  rw [← greedyRem_eq_seqGreedyCompose β hx n, greedyRem_eq_sub_sum hβ hx.1 n,
    ← Fin.sum_univ_eq_sum_range]; simp

/-- Convergence of the greedy expansion for any Cantor base on $[0, 1)$. -/
theorem isBaseRepresentation_greedyDigit_of_isCantorBase {β : ℕ → ℝ} (hβ : IsCantorBase β)
    {x : ℝ} (hx : x ∈ Ico 0 1) : IsBaseRepresentation β x (greedyDigit β x) :=
  isBaseRepresentation_of_rem_le hβ (greedyRem_eq_sub_sum hβ.1 hx.1) fun n ↦ by
    rw [greedyRem_eq_seqGreedyCompose β hx n]
    exact ⟨(seqGreedyCompose_mem_Ico β hx n).1, (seqGreedyCompose_mem_Ico β hx n).2.le⟩

private lemma isCantorBase_const {β : ℝ} (hβ : 1 < β) : IsCantorBase (fun _ ↦ β) := by
  rw [isCantorBase_iff]
  refine ⟨fun _ ↦ hβ, ?_⟩
  have hpow : baseWeight (fun _ ↦ β) = fun n ↦ β ^ (n + 1) := by
    ext n; simp [baseWeight_def]
  rw [hpow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hβ).comp (tendsto_add_atTop_nat 1)

private lemma greedyRem_const (β : ℝ) (n : ℕ) (x : ℝ) :
    greedyRem (fun _ ↦ β) n x = (extBetaMap β)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => rw [greedyRem_succ, Function.iterate_succ_apply', ih]

/-- Convergence of the extended greedy $\beta$-expansion for a real base $\beta > 1$ on
$[0, x_\beta)$. -/
theorem isBaseRepresentation_greedyDigit_real {β : ℝ} (hβ : 1 < β)
    {x : ℝ} (hx : x ∈ Ico 0 (realMaxValue β)) :
    IsBaseRepresentation (fun _ ↦ β) x (greedyDigit (fun _ ↦ β) x) :=
  isBaseRepresentation_of_rem_le (isCantorBase_const hβ)
    (greedyRem_eq_sub_sum (fun _ ↦ hβ) hx.1) fun n ↦ by
      rw [greedyRem_const]
      have hn := ((mapsTo_extBetaMap_Ico hβ).iterate n) hx
      exact ⟨hn.1, hn.2.le⟩
end CantorGreedy

section GoldenRatioSqExample
open Set

private lemma two_lt_goldenRatio_sq : (2 : ℝ) < Real.goldenRatio ^ 2 := by
  linarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]

private lemma goldenRatio_sq_lt_three : Real.goldenRatio ^ 2 < 3 := by
  linarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]

private lemma one_lt_goldenRatio_sq : 1 < Real.goldenRatio ^ 2 :=
  by linarith [two_lt_goldenRatio_sq]

private lemma goldenRatio_sq_pos : 0 < Real.goldenRatio ^ 2 :=
  zero_lt_one.trans one_lt_goldenRatio_sq

private lemma mul_sub_two_div_eq {b k : ℝ} (hb0 : b ≠ 0) (hb1 : b - 1 ≠ 0) :
    b * (2 / (b - 1) - k / b) - 2 / (b - 1) = 2 - k := by
  field_simp; ring

/-- $\lceil \varphi^2 \rceil = 3$ for the golden ratio $\varphi = (1 + \sqrt{5}) / 2$. -/
theorem ceil_goldenRatio_sq : Nat.ceil (Real.goldenRatio ^ 2) = 3 :=
  le_antisymm
    (Nat.ceil_le.mpr (by rw [Nat.cast_ofNat]; exact goldenRatio_sq_lt_three.le))
    (Nat.add_one_le_iff.mpr
      (Nat.lt_ceil.mpr (by rw [Nat.cast_ofNat]; exact two_lt_goldenRatio_sq)))

/-- Maximal representable value $x_{\varphi^2} = 2 / (\varphi^2 - 1)$ for base $\varphi^2$. -/
theorem realMaxValue_goldenRatio_sq :
    realMaxValue (Real.goldenRatio ^ 2) = 2 / (Real.goldenRatio ^ 2 - 1) := by
  rw [realMaxValue_def, ceil_goldenRatio_sq]
  norm_num

/-- Equivalent simplified form $x_{\varphi^2} = 2 / \varphi$. -/
theorem realMaxValue_goldenRatio_sq_eq_two_div :
    realMaxValue (Real.goldenRatio ^ 2) = 2 / Real.goldenRatio := by
  rw [realMaxValue_goldenRatio_sq, Real.goldenRatio_sq]
  ring_nf

/-- Branch 0 of $T_{\varphi^2}$: on $[0, 1/\varphi^2)$, $T_{\varphi^2}(x) = \varphi^2 x$. -/
theorem betaMap_goldenRatio_sq_branch_zero {x : ℝ}
    (hx : x ∈ Ico 0 (1 / Real.goldenRatio ^ 2)) :
    betaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x := by
  rw [betaMap_apply, Int.fract_eq_iff]
  have hpos := goldenRatio_sq_pos
  exact ⟨mul_nonneg hpos.le hx.1, (lt_div_iff₀' hpos).mp hx.2, 0, by simp⟩

/-- Branch 1 of $T_{\varphi^2}$: on $[1/\varphi^2, 2/\varphi^2)$,
$T_{\varphi^2}(x) = \varphi^2 x - 1$. -/
theorem betaMap_goldenRatio_sq_branch_one {x : ℝ}
    (hx : x ∈ Ico (1 / Real.goldenRatio ^ 2) (2 / Real.goldenRatio ^ 2)) :
    betaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x - 1 := by
  rw [betaMap_apply, Int.fract_eq_iff]
  have hpos := goldenRatio_sq_pos
  exact ⟨by linarith [(div_le_iff₀' hpos).mp hx.1],
    by linarith [(lt_div_iff₀' hpos).mp hx.2], 1, by simp⟩

/-- Branch 2 of $T_{\varphi^2}$: on $[2/\varphi^2, 1)$,
$T_{\varphi^2}(x) = \varphi^2 x - 2$. -/
theorem betaMap_goldenRatio_sq_branch_two {x : ℝ}
    (hx : x ∈ Ico (2 / Real.goldenRatio ^ 2) 1) :
    betaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x - 2 := by
  rw [betaMap_apply, Int.fract_eq_iff]
  have hpos := goldenRatio_sq_pos
  have hlt : Real.goldenRatio ^ 2 * x < 3 := by
    nlinarith [goldenRatio_sq_lt_three, hx.2]
  exact ⟨by linarith [(div_le_iff₀' hpos).mp hx.1], by linarith, 2, by norm_num⟩

/-- On $[0, 1)$, the extended greedy map $T_{\varphi^2}$ coincides with `betaMap`. -/
theorem extBetaMap_goldenRatio_sq_eq_betaMap {x : ℝ} (hx : x ∈ Ico 0 1) :
    extBetaMap (Real.goldenRatio ^ 2) x = betaMap (Real.goldenRatio ^ 2) x :=
  extBetaMap_of_lt_one (Real.goldenRatio ^ 2) hx.2

/-- Top branch of the extended greedy map $T_{\varphi^2}$: on $[2/\varphi^2, 2/(\varphi^2 - 1))$,
$T_{\varphi^2}(x) = \varphi^2 x - 2$. -/
theorem extBetaMap_goldenRatio_sq_top_branch {x : ℝ}
    (hx : x ∈ Ico (2 / Real.goldenRatio ^ 2) (2 / (Real.goldenRatio ^ 2 - 1))) :
    extBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x - 2 := by
  by_cases h1 : x < 1
  · rw [extBetaMap_of_lt_one _ h1]
    exact betaMap_goldenRatio_sq_branch_two ⟨hx.1, h1⟩
  · rw [extBetaMap_of_one_le _ (not_lt.mp h1), ceil_goldenRatio_sq]
    norm_num

/-- Pre-core branch of $L_{\varphi^2}$: on $(0, 2/(\varphi^2 - 1) - 1]$,
$L_{\varphi^2}(x) = \varphi^2 x$. -/
theorem lazyBetaMap_goldenRatio_sq_branch_precore {x : ℝ}
    (hx : x ∈ Ioc 0 (2 / (Real.goldenRatio ^ 2 - 1) - 1)) :
    lazyBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x :=
  lazyBetaMap_of_le (Real.goldenRatio ^ 2) (by rw [realMaxValue_goldenRatio_sq]; exact hx.2)

/-- Core zero-digit subbranch of $L_{\varphi^2}$: on
$(2/(\varphi^2 - 1) - 1, 2/(\varphi^2 - 1) - 2/\varphi^2]$, $L_{\varphi^2}(x) = \varphi^2 x$. -/
theorem lazyBetaMap_goldenRatio_sq_branch_core_zero {x : ℝ}
    (hx : x ∈ Ioc (2 / (Real.goldenRatio ^ 2 - 1) - 1)
      (2 / (Real.goldenRatio ^ 2 - 1) - 2 / Real.goldenRatio ^ 2)) :
    lazyBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x := by
  have hlt : realMaxValue (Real.goldenRatio ^ 2) - 1 < x := by
    rw [realMaxValue_goldenRatio_sq]; exact hx.1
  rw [lazyBetaMap_of_lt _ hlt, realMaxValue_goldenRatio_sq]
  have hmul_pt := mul_sub_two_div_eq goldenRatio_sq_pos.ne'
    (sub_pos.mpr one_lt_goldenRatio_sq).ne' (k := 2)
  have hle0 : Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1) ≤ 0 := by
    nlinarith [hx.2, goldenRatio_sq_pos, hmul_pt]
  rw [Nat.ceil_eq_zero.mpr hle0, Nat.cast_zero, sub_zero]

/-- Full first branch of $L_{\varphi^2}$: on $(0, 2/(\varphi^2 - 1) - 2/\varphi^2]$,
$L_{\varphi^2}(x) = \varphi^2 x$. -/
theorem lazyBetaMap_goldenRatio_sq_branch_zero {x : ℝ}
    (hx : x ∈ Ioc 0 (2 / (Real.goldenRatio ^ 2 - 1) - 2 / Real.goldenRatio ^ 2)) :
    lazyBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x := by
  by_cases hle : x ≤ 2 / (Real.goldenRatio ^ 2 - 1) - 1
  · exact lazyBetaMap_goldenRatio_sq_branch_precore ⟨hx.1, hle⟩
  · exact lazyBetaMap_goldenRatio_sq_branch_core_zero ⟨not_le.mp hle, hx.2⟩

/-- Core one-digit branch of $L_{\varphi^2}$: on
$(2/(\varphi^2 - 1) - 2/\varphi^2, 2/(\varphi^2 - 1) - 1/\varphi^2]$,
$L_{\varphi^2}(x) = \varphi^2 x - 1$. -/
theorem lazyBetaMap_goldenRatio_sq_branch_one {x : ℝ}
    (hx : x ∈ Ioc (2 / (Real.goldenRatio ^ 2 - 1) - 2 / Real.goldenRatio ^ 2)
      (2 / (Real.goldenRatio ^ 2 - 1) - 1 / Real.goldenRatio ^ 2)) :
    lazyBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x - 1 := by
  have hgt2 : 2 / Real.goldenRatio ^ 2 < 1 :=
    (div_lt_one goldenRatio_sq_pos).mpr two_lt_goldenRatio_sq
  have hlt : realMaxValue (Real.goldenRatio ^ 2) - 1 < x := by
    rw [realMaxValue_goldenRatio_sq]; linarith [hx.1]
  rw [lazyBetaMap_of_lt _ hlt, realMaxValue_goldenRatio_sq]
  have hne1 : Real.goldenRatio ^ 2 - 1 ≠ 0 := (sub_pos.mpr one_lt_goldenRatio_sq).ne'
  have hlo := mul_sub_two_div_eq goldenRatio_sq_pos.ne' hne1 (k := 2)
  have hhi := mul_sub_two_div_eq goldenRatio_sq_pos.ne' hne1 (k := 1)
  have hpos_val : 0 < Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1) := by
    nlinarith [hx.1, goldenRatio_sq_pos, hlo]
  have hle_val : Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1) ≤ 1 := by
    nlinarith [hx.2, goldenRatio_sq_pos, hhi]
  have hceil : Nat.ceil (Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1)) = 1 :=
    le_antisymm
      (Nat.ceil_le.mpr (by rw [Nat.cast_one]; exact hle_val))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; exact hpos_val)))
  rw [hceil, Nat.cast_one]

/-- Core two-digit branch of $L_{\varphi^2}$: on
$(2/(\varphi^2 - 1) - 1/\varphi^2, 2/(\varphi^2 - 1)]$,
$L_{\varphi^2}(x) = \varphi^2 x - 2$. -/
theorem lazyBetaMap_goldenRatio_sq_branch_two {x : ℝ}
    (hx : x ∈ Ioc (2 / (Real.goldenRatio ^ 2 - 1) - 1 / Real.goldenRatio ^ 2)
      (2 / (Real.goldenRatio ^ 2 - 1))) :
    lazyBetaMap (Real.goldenRatio ^ 2) x = Real.goldenRatio ^ 2 * x - 2 := by
  have hgt1 : 1 / Real.goldenRatio ^ 2 < 1 :=
    (div_lt_one goldenRatio_sq_pos).mpr one_lt_goldenRatio_sq
  have hlt : realMaxValue (Real.goldenRatio ^ 2) - 1 < x := by
    rw [realMaxValue_goldenRatio_sq]; linarith [hx.1]
  rw [lazyBetaMap_of_lt _ hlt, realMaxValue_goldenRatio_sq]
  have hne1 : Real.goldenRatio ^ 2 - 1 ≠ 0 := (sub_pos.mpr one_lt_goldenRatio_sq).ne'
  have hlo := mul_sub_two_div_eq goldenRatio_sq_pos.ne' hne1 (k := 1)
  have hhi := mul_sub_two_div_eq goldenRatio_sq_pos.ne' hne1 (k := 0)
  rw [zero_div, sub_zero, sub_zero] at hhi
  have hgt_val : 1 < Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1) := by
    nlinarith [hx.1, goldenRatio_sq_pos, hlo]
  have hle_val : Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1) ≤ 2 := by
    nlinarith [hx.2, goldenRatio_sq_pos, hhi]
  have hceil : Nat.ceil (Real.goldenRatio ^ 2 * x - 2 / (Real.goldenRatio ^ 2 - 1)) = 2 :=
    le_antisymm
      (Nat.ceil_le.mpr (by rw [Nat.cast_ofNat]; exact hle_val))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact hgt_val)))
  rw [hceil, Nat.cast_ofNat]
end GoldenRatioSqExample
end Papers.arxiv_2102_08627
