module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zezu Liang, Yuan Liu, Tat-Ming Lok, Kaibin
   Huang, "Multi-Cell Mobile Edge Computing: Joint Service Migration and Resource Allocation",
   arXiv:2102.03036 (v1), https://arxiv.org/abs/2102.03036. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.Optimization.DiscreteAllocation.SeparableProximity
public import Papers.arxiv_2102_03036.HotspotMitigation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hotspot Mitigation Rounding, Counterexamples, and Subtractive Solver

Separable strictly convex rounding counterexample and sharp repairs (`lemma2_counterexample_fin3`,
`lemma2_repair_card_two`, `lemma2_repair_one_sided`, `lemma2_repair_proximity`), `(P4)` rounding
rule (`hotspotMarginalGain`, `hotspotRuleRound`, `hotspotRuleIsMaxMarginal`), `N ≥ 2` floor/ceiling
counterexample (`prop3_prop4_counterexample_fin3`) and sharp repairs (`prop3_repair_general`,
`prop3_repair_N_eq_one`, `prop4_repair_N_eq_one`), and the Section 4.2 subtractive-form solver
(`hotspotP4ReducedObj`, `hotspotP4OptCoord`, `prop5_repaired_isMaxOn`,
`prop5_original_formula_counterexample`) from `arXiv:2102.03036v1` under standard Lean axioms.

## Source correspondence
`multicell_MEC.tex` (`arXiv:2102.03036v1`): Sec 4.1
(`\label{pro4}`, `\label{pro5}`, `\eqref{eqn:optimalround}`, `\eqref{eqn:rule}`), App. C
(`\label{pro8}`, `\eqref{eqn:integerprob}`), and Sec 4.2 (`\eqref{eqn:multi3}`, `\label{pro6}`,
`\eqref{eqn:pro6}`).

## Formalization notes
- Lemma 2 (`\label{pro8}`): coordinatewise strict convexity on `ℤ_+^N` with sum constraint does
  not imply `m*_i ∈ {⌊m'_i⌋, ⌈m'_i⌉}` for `N ≥ 3` (`lemma2_counterexample_fin3`); repaired via
  exact `N = 2` rounding and general `N - 1` / one-sided proximity bounds.
- Propositions 3 and 4 (`\label{pro4}`, `\label{pro5}`): fail for `N ≥ 2`
  (`prop3_prop4_counterexample_fin3`); repaired at `N = 1` (`Fin 2`) and via `N`-proximity and
  one-sided rounding bounds for general `N ≥ 1`.
- Proposition 5 (`\label{pro6}`, `\eqref{eqn:pro6}`): omits `/ ln(1 + d_n)` scaling inside the
  logarithm and sign guard `α_n + z_n - ν ≤ 0` (`prop5_original_formula_counterexample`);
  repaired in `hotspotP4OptCoord` and `prop5_repaired_isMaxOn`.
-/

public section
namespace Papers.arxiv_2102_03036
open Finset
open scoped ContDiff

/-! ### 1. Separable Strictly Convex Rounding Counterexample and Sharp Repairs -/

/-- Counterexample on `Fin 3` refuting universal floor-or-ceiling rounding for separable smooth
strictly convex minimization over the nonnegative integer simplex. -/
theorem lemma2_counterexample_fin3 :
    ∃ (f : Fin 3 → ℝ → ℝ) (m' : Fin 3 → ℝ) (mStar : Fin 3 → ℤ),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ StrictConvexOn ℝ Set.univ (f i)) ∧
      m' ∈ Optimization.nonnegSimplex (2 : ℝ) ∧
      IsMinOn (fun x ↦ ∑ i, f i (x i)) (Optimization.nonnegSimplex (2 : ℝ)) m' ∧
      (∀ y ∈ Optimization.nonnegSimplex (2 : ℝ),
        IsMinOn (fun x ↦ ∑ i, f i (x i)) (Optimization.nonnegSimplex (2 : ℝ)) y → y = m') ∧
      mStar ∈ Optimization.nonnegIntegerSimplex 2 ∧
      IsMinOn (fun m : Fin 3 → ℤ ↦ ∑ i, f i (m i : ℝ))
        (Optimization.nonnegIntegerSimplex 2) mStar ∧
      (∀ m ∈ Optimization.nonnegIntegerSimplex 2, IsMinOn (fun m : Fin 3 → ℤ ↦
        ∑ i, f i (m i : ℝ)) (Optimization.nonnegIntegerSimplex 2) m → m = mStar) ∧
      mStar 0 ≠ ⌊m' 0⌋ ∧ mStar 0 ≠ ⌈m' 0⌉ := by
  refine ⟨Optimization.cubicQuarticCounterObj, Optimization.cubicQuarticCounterCont,
    Optimization.cubicQuarticCounterInt, fun i ↦ ⟨?_,
      Optimization.strictConvexOn_cubicQuarticCounterObj i⟩,
    Optimization.isMinOn_cubicQuarticCounterCont.1,
    Optimization.isMinOn_cubicQuarticCounterCont.2.1,
    Optimization.isMinOn_cubicQuarticCounterCont.2.2,
    Optimization.isMinOn_cubicQuarticCounterInt.1,
    Optimization.isMinOn_cubicQuarticCounterInt.2.1,
    Optimization.isMinOn_cubicQuarticCounterInt.2.2,
    Optimization.cubicQuarticCounterInt_ne_floor_ceil.1,
    Optimization.cubicQuarticCounterInt_ne_floor_ceil.2⟩
  rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [show Optimization.cubicQuarticCounterObj 0 = fun x : ℝ ↦ (x - 11 / 10) ^ 2 by ext; simp]
    exact (contDiff_id.sub contDiff_const).pow 2
  all_goals
    rw [show Optimization.cubicQuarticCounterObj _ = fun x : ℝ ↦
        100 * ((3 / 2 - x) ^ 4 + (46296 / 10000 : ℝ) * x) + x ^ 2 / 10 by ext; simp]
    exact (contDiff_const.mul (((contDiff_const.sub contDiff_id).pow 4).add
      (contDiff_const.mul contDiff_id))).add ((contDiff_id.pow 2).div_const 10)

/-- Exact floor-or-ceiling rounding property for two-coordinate separable strictly convex
minimization over the nonnegative integer simplex. -/
theorem lemma2_repair_card_two {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {K : ℕ}
    (hf : ∀ i, StrictConvexOn ℝ Set.univ (f i)) {m' : ι → ℝ}
    (hm'mem : m' ∈ Optimization.nonnegSimplex (K : ℝ)) (hm'min : IsMinOn (fun x ↦ ∑ i, f i (x i))
      (Optimization.nonnegSimplex (K : ℝ)) m') {mStar : ι → ℤ}
    (hmStar_mem : mStar ∈ Optimization.nonnegIntegerSimplex K)
    (hmStar_min : IsMinOn (fun m : ι → ℤ ↦ ∑ i, f i (m i : ℝ))
      (Optimization.nonnegIntegerSimplex K) mStar) (hcard : Fintype.card ι = 2) (i : ι) :
    mStar i = ⌊m' i⌋ ∨ mStar i = ⌈m' i⌉ :=
  Optimization.exact_floor_ceil_strictConvex_of_card_eq_two hf hm'mem hm'min hmStar_mem
    hmStar_min hcard i

/-- One-sided rounding bound for separable strictly convex minimization over any finite index
set. -/
theorem lemma2_repair_one_sided {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {K : ℕ}
    (hf : ∀ i, StrictConvexOn ℝ Set.univ (f i)) {m' : ι → ℝ}
    (hm'mem : m' ∈ Optimization.nonnegSimplex (K : ℝ)) (hm'min : IsMinOn (fun x ↦ ∑ i, f i (x i))
      (Optimization.nonnegSimplex (K : ℝ)) m') {mStar : ι → ℤ}
    (hmStar_mem : mStar ∈ Optimization.nonnegIntegerSimplex K)
    (hmStar_min : IsMinOn (fun m : ι → ℤ ↦ ∑ i, f i (m i : ℝ))
      (Optimization.nonnegIntegerSimplex K) mStar) :
    (∀ i, (mStar i : ℝ) < m' i + 1) ∨ (∀ i, m' i - 1 < (mStar i : ℝ)) :=
  Optimization.one_sided_rounding_bound_strictConvex hf hm'mem hm'min hmStar_mem hmStar_min

/-- Sharp `|ι| - 1` coordinatewise proximity bound for separable strictly convex minimization
with at least two coordinates. -/
theorem lemma2_repair_proximity {ι : Type*} [Fintype ι] {f : ι → ℝ → ℝ} {K : ℕ}
    (hf : ∀ i, StrictConvexOn ℝ Set.univ (f i)) {m' : ι → ℝ}
    (hm'mem : m' ∈ Optimization.nonnegSimplex (K : ℝ)) (hm'min : IsMinOn (fun x ↦ ∑ i, f i (x i))
      (Optimization.nonnegSimplex (K : ℝ)) m') {mStar : ι → ℤ}
    (hmStar_mem : mStar ∈ Optimization.nonnegIntegerSimplex K)
    (hmStar_min : IsMinOn (fun m : ι → ℤ ↦ ∑ i, f i (m i : ℝ))
      (Optimization.nonnegIntegerSimplex K) mStar) (hcard : 2 ≤ Fintype.card ι) (i : ι) :
    |(mStar i : ℝ) - m' i| < (Fintype.card ι : ℝ) - 1 :=
  Optimization.proximity_bound_strictConvex_of_two_le_card hf hm'mem hm'min hmStar_mem
    hmStar_min hcard i

/-! ### 2. Problem `(P4)` Rounding Rule, `Fin 3` Counterexample, and Sharp Repairs -/

/-- Marginal utility gain `R_n(⌈y'_n⌉) - R_n(⌊y'_n⌋)` from rounding BS `n` up rather than down. -/
noncomputable def hotspotMarginalGain {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : ℝ :=
  hotspotTerm (r n) (f n) (d n) lam (c n) (⌈y' n⌉ : ℝ) -
    hotspotTerm (r n) (f n) (d n) lam (c n) (⌊y' n⌋ : ℝ)
theorem hotspotMarginalGain_def {N : ℕ} : hotspotMarginalGain (N := N) = fun r f d lam c y' n ↦
    hotspotTerm (r n) (f n) (d n) lam (c n) (⌈y' n⌉ : ℝ) -
      hotspotTerm (r n) (f n) (d n) lam (c n) (⌊y' n⌋ : ℝ) := by rfl
@[simp, grind =] theorem hotspotMarginalGain_apply {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) (n : Fin (N + 1)) : hotspotMarginalGain r f d lam c y' n =
      hotspotTerm (r n) (f n) (d n) lam (c n) (⌈y' n⌉ : ℝ) -
        hotspotTerm (r n) (f n) (d n) lam (c n) (⌊y' n⌋ : ℝ) := by rfl

/-- Integer rounding of continuous load vector `y'` taking `⌈y' n⌉` on `S` and `⌊y' n⌋` off `S`. -/
noncomputable def hotspotRuleRound {N : ℕ} (y' : Fin (N + 1) → ℝ)
    (S : Finset (Fin (N + 1))) (n : Fin (N + 1)) : ℤ := Optimization.simplexRound y' S n
theorem hotspotRuleRound_def {N : ℕ} : hotspotRuleRound (N := N) =
    fun y' S n ↦ Optimization.simplexRound y' S n := by rfl
@[simp, grind =] theorem hotspotRuleRound_apply {N : ℕ} (y' : Fin (N + 1) → ℝ)
    (S : Finset (Fin (N + 1))) (n : Fin (N + 1)) :
    hotspotRuleRound y' S n = if n ∈ S then ⌈y' n⌉ else ⌊y' n⌋ := by
  change Optimization.simplexRound y' S n = _; rw [Optimization.simplexRound_apply]

/-- Objective decomposition of `hotspotRuleRound y' S` into base floor utility plus selected
marginal rounding gains. -/
theorem hotspotObj_hotspotRuleRound {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) (S : Finset (Fin (N + 1))) :
    hotspotObj r f d lam c (fun n ↦ (hotspotRuleRound y' S n : ℝ)) =
      ∑ n : Fin (N + 1), hotspotTerm (r n) (f n) (d n) lam (c n) (⌊y' n⌋ : ℝ) +
        ∑ n ∈ S, hotspotMarginalGain r f d lam c y' n := by
  have hterm (n : Fin (N + 1)) : hotspotTerm (r n) (f n) (d n) lam (c n)
        (hotspotRuleRound y' S n : ℝ) = hotspotTerm (r n) (f n) (d n) lam (c n) (⌊y' n⌋ : ℝ) +
          if n ∈ S then hotspotMarginalGain r f d lam c y' n else 0 := by
    rw [hotspotRuleRound_apply]; split_ifs
    · rw [hotspotMarginalGain_apply]; ring
    · rw [add_zero]
  rw [hotspotObj_apply]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Predicate asserting `S` has cardinality `s` and selects the `s` largest marginal gains. -/
def hotspotRuleIsMaxMarginal {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) (s : ℕ) (S : Finset (Fin (N + 1))) : Prop :=
  S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S,
    hotspotMarginalGain r f d lam c y' j ≤ hotspotMarginalGain r f d lam c y' i
theorem hotspotRuleIsMaxMarginal_def {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) (s : ℕ) (S : Finset (Fin (N + 1))) :
    hotspotRuleIsMaxMarginal r f d lam c y' s S = (S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S,
      hotspotMarginalGain r f d lam c y' j ≤ hotspotMarginalGain r f d lam c y' i) := by rfl
@[simp, grind =] theorem hotspotRuleIsMaxMarginal_iff {N : ℕ} {r f d : Fin (N + 1) → ℝ}
    {lam : ℝ} {c y' : Fin (N + 1) → ℝ} {s : ℕ} {S : Finset (Fin (N + 1))} :
    hotspotRuleIsMaxMarginal r f d lam c y' s S ↔ S.card = s ∧ ∀ i ∈ S, ∀ j ∉ S,
      hotspotMarginalGain r f d lam c y' j ≤ hotspotMarginalGain r f d lam c y' i := by rfl

/-- Existence of a subset of cardinality `s` maximizing marginal rounding gains whenever
`s ≤ N + 1`. -/
theorem exists_hotspotRuleIsMaxMarginal {N : ℕ} (r f d : Fin (N + 1) → ℝ) (lam : ℝ)
    (c y' : Fin (N + 1) → ℝ) {s : ℕ} (hs : s ≤ N + 1) :
    ∃ S : Finset (Fin (N + 1)), hotspotRuleIsMaxMarginal r f d lam c y' s S := by
  induction s with
  | zero => exact ⟨∅, by simp⟩
  | succ k ih =>
    obtain ⟨S, hSc, hSt⟩ := ih (Nat.le_of_succ_le hs)
    have hne : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr fun h ↦ by
      have := Finset.card_le_card h; rw [Finset.card_univ, Fintype.card_fin, hSc] at this; omega
    obtain ⟨m, hm, hmax⟩ :=
      Finset.exists_max_image (Finset.univ \ S) (hotspotMarginalGain r f d lam c y') hne
    refine ⟨insert m S, hotspotRuleIsMaxMarginal_iff.mpr
      ⟨by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hm).2, hSc], fun i hi j hj ↦ ?_⟩⟩
    rw [Finset.mem_insert] at hi hj; push Not at hj
    exact hi.elim (fun h ↦ h ▸ hmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj.2⟩))
      (fun h ↦ hSt i h j hj.2)

private lemma hotspotObj_hotspotRuleRound_le_of_isMaxMarginal {N : ℕ} {r f d : Fin (N + 1) → ℝ}
    {lam : ℝ} {c y' : Fin (N + 1) → ℝ} {s : ℕ} {S T : Finset (Fin (N + 1))}
    (hS : hotspotRuleIsMaxMarginal r f d lam c y' s S) (hT : T.card = s) :
    hotspotObj r f d lam c (fun n ↦ (hotspotRuleRound y' T n : ℝ)) ≤
      hotspotObj r f d lam c (fun n ↦ (hotspotRuleRound y' S n : ℝ)) := by
  rw [hotspotObj_hotspotRuleRound, hotspotObj_hotspotRuleRound, add_le_add_iff_left]
  rcases hotspotRuleIsMaxMarginal_iff.mp hS with ⟨hScard, hSmax⟩
  let g := hotspotMarginalGain r f d lam c y'; change ∑ n ∈ T, g n ≤ ∑ n ∈ S, g n
  rw [← Finset.sum_inter_add_sum_sdiff S T g, ← Finset.sum_inter_add_sum_sdiff T S g,
    Finset.inter_comm T S, add_le_add_iff_left]
  have hcardST : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S T
    have h2 := Finset.card_inter_add_card_sdiff T S; rw [Finset.inter_comm T S] at h2; omega
  by_cases hAne : (S \ T).Nonempty
  · obtain ⟨m, hm, hm_min⟩ := Finset.exists_min_image (S \ T) g hAne
    have hTle : ∑ j ∈ T \ S, g j ≤ (T \ S).card • g m := (Finset.sum_le_sum fun j hj ↦
      hSmax m (Finset.mem_sdiff.mp hm).1 j (Finset.mem_sdiff.mp hj).2).trans_eq (Finset.sum_const _)
    have hSle : (S \ T).card • g m ≤ ∑ i ∈ S \ T, g i :=
      (Finset.sum_const _).symm.trans_le (Finset.sum_le_sum fun i hi ↦ hm_min i hi)
    rw [← hcardST] at hTle; exact hTle.trans hSle
  · have hAempty : S \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    have hBempty : T \ S = ∅ :=
      Finset.card_eq_zero.mp (by rw [← hcardST, hAempty, Finset.card_empty])
    simp [hAempty, hBempty]

/-- Feasibility of `hotspotRuleRound y' S` whenever `y'` is feasible, every index in `S` is
strictly fractional, and `S` matches the integer rounding deficit. -/
theorem hotspotRuleRound_mem_hotspotIntFeasSet {N : ℕ} {M : Fin (N + 1) → ℕ} {K : ℕ}
    {y' : Fin (N + 1) → ℝ} {S : Finset (Fin (N + 1))}
    (hy'mem : y' ∈ hotspotRelaxedFeasSet M (K : ℝ)) (hSfrac : ∀ n ∈ S, (⌊y' n⌋ : ℝ) < y' n)
    (hScard : S.card = ((K : ℤ) - ∑ n, ⌊y' n⌋).toNat) :
    hotspotRuleRound y' S ∈ hotspotIntFeasSet M K := by
  rcases mem_hotspotRelaxedFeasSet_iff.mp hy'mem with ⟨hy'box, hy'sum⟩
  refine mem_hotspotIntFeasSet_iff.mpr ⟨fun n ↦ ?_, ?_⟩
  · have h0 : (0 : ℤ) ≤ ⌊y' n⌋ := Int.floor_nonneg.mpr (hy'box n).1
    have hM : ⌈y' n⌉ ≤ (M n : ℤ) := Int.ceil_le.mpr (by exact_mod_cast (hy'box n).2)
    rw [hotspotRuleRound_apply]; split_ifs
    exacts [⟨h0.trans (Int.floor_le_ceil _), hM⟩, ⟨h0, (Int.floor_le_ceil _).trans hM⟩]
  · have hterm (n : Fin (N + 1)) :
        hotspotRuleRound y' S n = ⌊y' n⌋ + if n ∈ S then (1 : ℤ) else 0 := by
      rw [hotspotRuleRound_apply]; split_ifs with hn
      · have := Int.lt_ceil.mpr (hSfrac n hn); have := Int.ceil_le_floor_add_one (y' n); omega
      · rw [add_zero]
    have hdef : 0 ≤ (K : ℤ) - ∑ n, ⌊y' n⌋ := by
      rw [sub_nonneg]; exact Int.cast_le (R := ℝ).mp
        (by simpa [← hy'sum] using Finset.sum_le_sum fun n _ ↦ Int.floor_le (y' n))
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hScard, Int.toNat_of_nonneg hdef]; ring

private lemma hotspotRoot_gt_of_hotspotNumDeriv_pos {r f d lam c u : ℝ} (hr : 0 < r) (hf : 0 < f)
    (hd : 0 < d) (hlc : lam * c = 0) (hu0 : 0 ≤ u) (hpos : 0 < hotspotNumDeriv r f d u) :
    u < hotspotRoot r f d lam c := by
  have hle : lam * c ≤ 1 / (1 / r + 1 / (f * (1 + d))) := by rw [hlc]; positivity
  have hg_root : hotspotNumDeriv r f d (hotspotRoot r f d lam c) = 0 := by
    rw [hotspotRoot_spec hr hf hd hlc.ge hle, hlc, zero_mul]
  by_contra hle_u; push Not at hle_u
  rcases hle_u.eq_or_lt with heq | hlt
  · rw [← heq, hg_root] at hpos; exact lt_irrefl 0 hpos
  · linarith [strictAntiOn_hotspotNumDeriv r hf hd (hotspotRoot_nonneg r f d lam c) hu0 hlt]

private lemma fin_int_max_exists {N : ℕ} {M : Fin (N + 1) → ℕ} {K : ℕ}
    (r f d : Fin (N + 1) → ℝ) (lam : ℝ) (c : Fin (N + 1) → ℝ) {y0 : Fin (N + 1) → ℤ}
    (hy0 : y0 ∈ hotspotIntFeasSet M K) : ∃ yStar ∈ hotspotIntFeasSet M K,
      IsMaxOn (fun y : Fin (N + 1) → ℤ ↦ hotspotObj r f d lam c (fun n ↦ (y n : ℝ)))
        (hotspotIntFeasSet M K) yStar := by
  have hfin : (hotspotIntFeasSet M K).Finite :=
    (Set.Finite.pi' fun n ↦ Set.finite_Icc (0 : ℤ) (M n : ℤ)).subset
      fun z hz n ↦ (mem_hotspotIntFeasSet_iff.mp hz).1 n
  obtain ⟨yStar, hyStar_fs, hyStar_mfs⟩ := Finset.exists_max_image hfin.toFinset
    (fun y ↦ hotspotObj r f d lam c (fun n ↦ (y n : ℝ))) ⟨y0, hfin.mem_toFinset.mpr hy0⟩
  exact ⟨yStar, hfin.mem_toFinset.mp hyStar_fs, fun y hy ↦ hyStar_mfs y (hfin.mem_toFinset.mpr hy)⟩

/-- Explicit `Fin 3` (`N = 2`) counterexample refuting both the floor-or-ceiling property and the
marginal rounding rule for `(P4)` under `K < K*` with positive MEC parameters. -/
theorem prop3_prop4_counterexample_fin3 :
    let r : Fin 3 → ℝ := ![1, 100, 100]; let f : Fin 3 → ℝ := ![4, 1, 1]
    let d : Fin 3 → ℝ := ![1 / 4, 8, 8]; let lam : ℝ := 1
    let c : Fin 3 → ℝ := ![0, 1 / 100, 1 / 100]
    let M : Fin 3 → ℕ := ![3, 3, 3]; let K : ℕ := 2; let yStar : Fin 3 → ℤ := ![0, 1, 1]
    (∀ n, 0 < r n) ∧ (∀ n, 0 < f n) ∧ (∀ n, 0 < d n) ∧ 0 ≤ lam ∧ c 0 = 0 ∧ (∀ n, 0 ≤ c n) ∧
      (K : ℝ) < hotspotCapacityKStar r f d lam c M ∧
      ∃ y' ∈ hotspotRelaxedFeasSet M (K : ℝ),
        IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y' ∧
        (∀ y ∈ hotspotRelaxedFeasSet M (K : ℝ),
          IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y → y = y') ∧
        ⌊y' 0⌋ = 1 ∧ ⌈y' 0⌉ = 2 ∧ yStar ∈ hotspotIntFeasSet M K ∧
        IsMaxOn (fun y : Fin 3 → ℤ ↦ hotspotObj r f d lam c (fun n ↦ (y n : ℝ)))
          (hotspotIntFeasSet M K) yStar ∧
        (∀ y ∈ hotspotIntFeasSet M K, IsMaxOn (fun y : Fin 3 → ℤ ↦ hotspotObj r f d lam c
          (fun n ↦ (y n : ℝ))) (hotspotIntFeasSet M K) y → y = yStar) ∧
        yStar 0 ≠ ⌊y' 0⌋ ∧ yStar 0 ≠ ⌈y' 0⌉ ∧
        ∀ yHat ∈ hotspotIntFeasSet M K, (∀ n, yHat n = ⌊y' n⌋ ∨ yHat n = ⌈y' n⌉) →
          hotspotObj r f d lam c (fun n ↦ (yHat n : ℝ)) <
            hotspotObj r f d lam c (fun n ↦ (yStar n : ℝ)) := by
  intro r f d lam c M K yStar
  have hr : ∀ n, 0 < r n := fun n ↦ by fin_cases n <;> norm_num [r]
  have hf : ∀ n, 0 < f n := fun n ↦ by fin_cases n <;> norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hc0 : c 0 = 0 := by norm_num [c]
  have hc : ∀ n, 0 ≤ c n := fun n ↦ by fin_cases n <;> norm_num [c]
  have hlog54 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
  have hnum0_pos : 0 < hotspotNumDeriv (r 0) (f 0) (d 0) 2 := by
    rw [hotspotNumDeriv_apply]; simp only [r, f, d, Matrix.cons_val_zero]; norm_num; nlinarith
  have hJ0_gt : 2 < hotspotPeak (r 0) (f 0) (d 0) lam (c 0) (M 0) := by
    have hlt0 : lam * c 0 ≤ 1 / (1 / r 0 + 1 / (f 0 * (1 + d 0))) := by norm_num [lam, c, r, f, d]
    rw [hotspotPeak_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt0 h]
    exact lt_min (hotspotRoot_gt_of_hotspotNumDeriv_pos (hr 0) (hf 0) (hd 0)
      (by norm_num [lam, hc0]) (by norm_num) hnum0_pos) (by norm_num [M])
  have hlog3 : 1035 / 1000 < Real.log 3 := by
    have h2 := Real.log_two_gt_d9
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have h9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) < 9)]
  have hnum12_neg : ∀ n : Fin 3, n ≠ 0 → hotspotNumDeriv (r n) (f n) (d n) (1 / 2) < 0 := by
    intro n hn
    have hlog9 : Real.log 9 = 2 * Real.log 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
    · exact absurd rfl hn
    all_goals
      rw [hotspotNumDeriv_apply]; dsimp only [r, f, d]
      norm_num [show (1 : ℝ) + 8 = 9 by norm_num]; rw [hlog9]; nlinarith
  have hJ1_lt : hotspotPeak (r 1) (f 1) (d 1) lam (c 1) (M 1) < 1 / 2 :=
    (hotspotPeak_le_root (r 1) (f 1) (d 1) lam (c 1) (M 1)).trans_lt
      (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr 1) (hf 1) (hd 1) (mul_nonneg hlam (hc 1))
        (by norm_num) (hnum12_neg 1 (by decide)))
  have hJ2_lt : hotspotPeak (r 2) (f 2) (d 2) lam (c 2) (M 2) < 1 / 2 :=
    (hotspotPeak_le_root (r 2) (f 2) (d 2) lam (c 2) (M 2)).trans_lt
      (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr 2) (hf 2) (hd 2) (mul_nonneg hlam (hc 2))
        (by norm_num) (hnum12_neg 2 (by decide)))
  have hKstar : (K : ℝ) < hotspotCapacityKStar r f d lam c M := by
    rw [hotspotCapacityKStar_apply, Fin.sum_univ_three]
    linarith [hotspotPeak_nonneg (r 1) (f 1) (d 1) lam (c 1) (M 1),
      hotspotPeak_nonneg (r 2) (f 2) (d 2) lam (c 2) (M 2), show (K : ℝ) = 2 by norm_num [K]]
  have hP2 := prop2_property2_lt_kStar hr hf hd hlam hc hKstar
  obtain ⟨y', ⟨hy'mem, hy'max⟩, hy'uniq⟩ := hP2.2 (by norm_num [K])
  rcases mem_hotspotRelaxedFeasSet_iff.mp hy'mem with ⟨hy'box, hy'sum⟩
  have hy'12 : y' 1 < 1 / 2 ∧ y' 2 < 1 / 2 :=
    ⟨(hP2.1 y' hy'mem hy'max 1).trans_lt hJ1_lt, (hP2.1 y' hy'mem hy'max 2).trans_lt hJ2_lt⟩
  have hK2 : (K : ℝ) = 2 := by norm_num [K]
  have hy'sum3 : y' 0 + y' 1 + y' 2 = 2 := by rw [← Fin.sum_univ_three, hy'sum, hK2]
  have hy'0_gt : 1 < y' 0 := by linarith
  have hval_200 : hotspotObj r f d lam c ![2, 0, 0] = 32 / 21 := by
    rw [hotspotObj_apply, Fin.sum_univ_three]; simp [hotspotTerm_apply, r, f, d, c, lam]; norm_num
  have hval_011 : hotspotObj r f d lam c (fun n ↦ (yStar n : ℝ)) = 19798 / 10100 := by
    rw [hotspotObj_apply, Fin.sum_univ_three]
    simp [hotspotTerm_apply, yStar, r, f, d, c, lam]; norm_num
  have h011_rel : (fun n ↦ (yStar n : ℝ)) ∈ hotspotRelaxedFeasSet M (K : ℝ) :=
    mem_hotspotRelaxedFeasSet_iff.mpr ⟨fun n ↦ by fin_cases n <;> norm_num [yStar, M],
      by rw [Fin.sum_univ_three]; norm_num [yStar, K]⟩
  have hy'0_lt : y' 0 < 2 := by
    refine lt_of_le_of_ne (by linarith [(hy'box 1).1, (hy'box 2).1]) fun h2 ↦ ?_
    have hy'eq : y' = ![2, 0, 0] := by
      have h10 : y' 1 = 0 := by linarith [(hy'box 1).1, (hy'box 2).1]
      have h20 : y' 2 = 0 := by linarith [(hy'box 1).1, (hy'box 2).1]
      ext n; fin_cases n <;> simp [h2, h10, h20]
    have hmax : hotspotObj r f d lam c (fun n ↦ (yStar n : ℝ)) ≤ hotspotObj r f d lam c y' :=
      hy'max h011_rel
    rw [hy'eq, hval_200, hval_011] at hmax; norm_num at hmax
  have hfl0 : ⌊y' 0⌋ = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hcl0 : ⌈y' 0⌉ = 2 := Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hyStar_mem : yStar ∈ hotspotIntFeasSet M K := mem_hotspotIntFeasSet_iff.mpr
    ⟨fun n ↦ by fin_cases n <;> norm_num [yStar, M],
      by rw [Fin.sum_univ_three]; norm_num [yStar, K]⟩
  have hstrict_int : ∀ y ∈ hotspotIntFeasSet M K, y ≠ yStar →
      hotspotObj r f d lam c (fun n ↦ (y n : ℝ)) <
        hotspotObj r f d lam c (fun n ↦ (yStar n : ℝ)) := by
    intro y hy hne; rcases mem_hotspotIntFeasSet_iff.mp hy with ⟨hyb, hys⟩
    rw [Fin.sum_univ_three] at hys; have := (hyb 0).1; have := (hyb 1).1; have := (hyb 2).1
    rcases (by omega : y 0 = 0 ∧ y 1 = 1 ∧ y 2 = 1 ∨ y 0 = 1 ∧ y 1 = 1 ∧ y 2 = 0 ∨
        y 0 = 1 ∧ y 1 = 0 ∧ y 2 = 1 ∨ y 0 = 2 ∧ y 1 = 0 ∧ y 2 = 0 ∨
        y 0 = 0 ∧ y 1 = 2 ∧ y 2 = 0 ∨ y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 2) with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · exact absurd (by ext n; fin_cases n <;> simp [yStar, h0, h1, h2]) hne
    all_goals rw [hval_011, hotspotObj_apply, Fin.sum_univ_three]; simp [hotspotTerm_apply, r, f, d,
      c, lam, h0, h1, h2]; norm_num
  have hyStar_max : IsMaxOn (fun y : Fin 3 → ℤ ↦ hotspotObj r f d lam c (fun n ↦ (y n : ℝ)))
      (hotspotIntFeasSet M K) yStar := fun y hy ↦
    (eq_or_ne y yStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict_int y hy h).le
  refine ⟨hr, hf, hd, hlam, hc0, hc, hKstar, y', hy'mem, hy'max,
    fun y hy hmax ↦ hy'uniq y ⟨hy, hmax⟩, hfl0, hcl0, hyStar_mem, hyStar_max,
    fun y hy hmax ↦ by_contra fun hne ↦ by
      have hm : hotspotObj r f d lam c (fun n ↦ (yStar n : ℝ)) ≤
          hotspotObj r f d lam c (fun n ↦ (y n : ℝ)) := hmax hyStar_mem
      linarith [hstrict_int y hy hne],
    by rw [hfl0]; decide, by rw [hcl0]; decide, fun yHat hyHat hfc ↦ ?_⟩
  refine hstrict_int yHat hyHat fun heq ↦ ?_
  have h0 := congrFun heq 0
  rcases hfc 0 with h | h <;> rw [h0] at h <;> [rw [hfl0] at h; rw [hcl0] at h] <;>
    norm_num [yStar] at h

private lemma hotspot_to_unimodal_hyps {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    (hK : (K : ℝ) ≤ hotspotCapacityKStar r f d lam c M) {y' : Fin (N + 1) → ℝ}
    (hy'mem : y' ∈ hotspotRelaxedFeasSet M (K : ℝ))
    (hy'max : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y') :
    let J := fun n ↦ hotspotPeak (r n) (f n) (d n) lam (c n) (M n)
    let R := fun n ↦ hotspotTerm (r n) (f n) (d n) lam (c n)
    let dR := fun n u ↦ hotspotNumDeriv (r n) (f n) (d n) u /
      (hotspotDenom (r n) (f n) (d n) u) ^ 2 - lam * c n
    (∀ n, 0 ≤ J n ∧ J n ≤ (M n : ℝ)) ∧
    (∀ n, ∀ u ∈ Set.Icc 0 (M n : ℝ), HasDerivWithinAt (R n) (dR n u) (Set.Icc 0 (M n : ℝ)) u) ∧
    (∀ n, StrictConcaveOn ℝ (Set.Icc 0 (J n)) (R n)) ∧
    (∀ n, IsMaxOn (R n) (Set.Icc 0 (J n)) (J n)) ∧
    (∀ n, StrictAntiOn (R n) (Set.Icc (J n) (M n : ℝ))) ∧
    y' ∈ Optimization.continuousBoxSimplex J (K : ℝ) ∧
    IsMaxOn (fun y ↦ ∑ n, R n (y n)) (Optimization.continuousBoxSimplex J (K : ℝ)) y' := by
  intro J R dR; rcases mem_hotspotRelaxedFeasSet_iff.mp hy'mem with ⟨hy'box, hy'sum⟩
  have hy'le : ∀ n, y' n ≤ J n := by
    rcases hK.eq_or_lt with hKeq | hKlt
    · have hy'eq := (prop2_property1_eq_kStar (M := M) hr hf hd hlam hc).2.2.1 y'
        (hKeq ▸ hy'mem) (hKeq ▸ hy'max)
      intro n; rw [hy'eq]
    · exact (prop2_property2_lt_kStar hr hf hd hlam hc hKlt).1 y' hy'mem hy'max
  refine ⟨fun n ↦ ⟨hotspotPeak_nonneg _ _ _ _ _ _, hotspotPeak_le_cap _ _ _ _ _ _⟩,
    fun n u _ ↦ (hasDerivAt_hotspotTerm lam (c n) u (hr n) (hf n) (hd n)).hasDerivWithinAt,
    fun n ↦ prop2_strictConcaveOn_Icc_peak (M n) (hr n) (hf n) (hd n) (mul_nonneg hlam (hc n)),
    fun n u hu ↦ hotspotTerm_le_hotspotTerm_peak (hr n) (hf n) (hd n) (mul_nonneg hlam (hc n))
      hu.1 (hu.2.trans (hotspotPeak_le_cap _ _ _ _ _ _)),
    fun n ↦ (lemma1_hotspot_unimodal (M n) (hr n) (hf n) (hd n) (mul_nonneg hlam (hc n))).2,
    Optimization.mem_continuousBoxSimplex_iff.mpr ⟨fun n ↦ ⟨(hy'box n).1, hy'le n⟩, hy'sum⟩,
    fun y hy ↦ by
      rcases Optimization.mem_continuousBoxSimplex_iff.mp hy with ⟨hybox, hysum⟩
      have hmax := hy'max (mem_hotspotRelaxedFeasSet_iff.mpr
        ⟨fun n ↦ ⟨(hybox n).1, (hybox n).2.trans (hotspotPeak_le_cap _ _ _ _ _ _)⟩, hysum⟩)
      simpa only [hotspotObj_apply] using hmax⟩

/-- General sharp rounding repairs for `(P4)` when `K ≤ K*`: one-sided bound for all `N`
and strict `N`-proximity bound for `N ≥ 1`. -/
theorem prop3_repair_general {N : ℕ} {r f d : Fin (N + 1) → ℝ} {lam : ℝ}
    {c : Fin (N + 1) → ℝ} {M : Fin (N + 1) → ℕ} {K : ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam) (hc : ∀ n, 0 ≤ c n)
    (hK : (K : ℝ) ≤ hotspotCapacityKStar r f d lam c M) {y' : Fin (N + 1) → ℝ}
    (hy'mem : y' ∈ hotspotRelaxedFeasSet M (K : ℝ))
    (hy'max : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y')
    {yStar : Fin (N + 1) → ℤ} (hyStar_mem : yStar ∈ hotspotIntFeasSet M K)
    (hyStar_max : IsMaxOn (fun y : Fin (N + 1) → ℤ ↦ hotspotObj r f d lam c
      (fun n ↦ (y n : ℝ))) (hotspotIntFeasSet M K) yStar) :
    ((∀ n, (yStar n : ℝ) < y' n + 1) ∨ (∀ n, y' n - 1 < (yStar n : ℝ))) ∧
      (1 ≤ N → ∀ n, |(yStar n : ℝ) - y' n| < (N : ℝ)) := by
  obtain ⟨hJ, hRd, hRc, hRm, hRa, hy'box, hy'bmax⟩ :=
    hotspot_to_unimodal_hyps hr hf hd hlam hc hK hy'mem hy'max
  have hySm : yStar ∈ Optimization.simplexIntegerSet M K :=
    Optimization.mem_simplexIntegerSet_iff.mpr (mem_hotspotIntFeasSet_iff.mp hyStar_mem)
  have hySmax : IsMaxOn (fun y : Fin (N + 1) → ℤ ↦
      ∑ n, hotspotTerm (r n) (f n) (d n) lam (c n) (y n : ℝ))
      (Optimization.simplexIntegerSet M K) yStar := fun y hy ↦ by
    simpa only [hotspotObj_apply] using
      hyStar_max (mem_hotspotIntFeasSet_iff.mpr (Optimization.mem_simplexIntegerSet_iff.mp hy))
  refine ⟨Optimization.one_sided_rounding_bound hJ hRd hRc hRm hRa hy'box hy'bmax hySm hySmax,
    fun hN n ↦ ?_⟩
  have hprox := Optimization.proximity_bound_of_two_le_card hJ hRd hRc hRm hRa hy'box hy'bmax
    hySm hySmax (by simp; omega) n
  simpa [Nat.cast_add, Nat.cast_one] using hprox

/-- Exact floor-or-ceiling property for two-BS `(P4)` when `N = 1` (`Fin 2`) and `K ≤ K*`. -/
theorem prop3_repair_N_eq_one {r f d : Fin 2 → ℝ} {lam : ℝ} {c : Fin 2 → ℝ} {M : Fin 2 → ℕ}
    {K : ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam)
    (hc : ∀ n, 0 ≤ c n) (hK : (K : ℝ) ≤ hotspotCapacityKStar r f d lam c M) {y' : Fin 2 → ℝ}
    (hy'mem : y' ∈ hotspotRelaxedFeasSet M (K : ℝ))
    (hy'max : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y')
    {yStar : Fin 2 → ℤ} (hyStar_mem : yStar ∈ hotspotIntFeasSet M K)
    (hyStar_max : IsMaxOn (fun y : Fin 2 → ℤ ↦ hotspotObj r f d lam c
      (fun n ↦ (y n : ℝ))) (hotspotIntFeasSet M K) yStar) :
    ∀ n : Fin 2, yStar n = ⌊y' n⌋ ∨ yStar n = ⌈y' n⌉ := by
  obtain ⟨hJ, hRd, hRc, hRm, hRa, hy'box, hy'bmax⟩ :=
    hotspot_to_unimodal_hyps hr hf hd hlam hc hK hy'mem hy'max
  have hySm : yStar ∈ Optimization.simplexIntegerSet M K :=
    Optimization.mem_simplexIntegerSet_iff.mpr (mem_hotspotIntFeasSet_iff.mp hyStar_mem)
  have hySmax : IsMaxOn (fun y : Fin 2 → ℤ ↦
      ∑ n, hotspotTerm (r n) (f n) (d n) lam (c n) (y n : ℝ))
      (Optimization.simplexIntegerSet M K) yStar := fun y hy ↦ by
    simpa only [hotspotObj_apply] using
      hyStar_max (mem_hotspotIntFeasSet_iff.mpr (Optimization.mem_simplexIntegerSet_iff.mp hy))
  exact Optimization.exact_floor_ceil_of_card_eq_two hJ hRd hRc hRm hRa hy'box hy'bmax
    hySm hySmax (Fintype.card_fin 2)

/-- Exact optimality of the marginal-gain rounding rule for two-BS `(P4)` when `N = 1`
(`Fin 2`) and `K ≤ K*`. -/
theorem prop4_repair_N_eq_one {r f d : Fin 2 → ℝ} {lam : ℝ} {c : Fin 2 → ℝ} {M : Fin 2 → ℕ}
    {K : ℕ} (hr : ∀ n, 0 < r n) (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hlam : 0 ≤ lam)
    (hc : ∀ n, 0 ≤ c n) (hK : (K : ℝ) ≤ hotspotCapacityKStar r f d lam c M) {y' : Fin 2 → ℝ}
    (hy'mem : y' ∈ hotspotRelaxedFeasSet M (K : ℝ))
    (hy'max : IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (K : ℝ)) y') :
    let s := ((K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋).toNat
    (∃ S : Finset (Fin 2), hotspotRuleIsMaxMarginal r f d lam c y' s S) ∧
    ∀ S : Finset (Fin 2), hotspotRuleIsMaxMarginal r f d lam c y' s S →
      hotspotRuleRound y' S ∈ hotspotIntFeasSet M K ∧ IsMaxOn (fun y : Fin 2 → ℤ ↦
        hotspotObj r f d lam c (fun n ↦ (y n : ℝ))) (hotspotIntFeasSet M K)
          (hotspotRuleRound y' S) := by
  intro s; rcases mem_hotspotRelaxedFeasSet_iff.mp hy'mem with ⟨_, hy'sum⟩
  have hdef0 : 0 ≤ (K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋ := by
    have h := Optimization.roundingDeficit_nonneg hy'sum
    rwa [Optimization.roundingDeficit_def] at h
  have hdef_lt : ((K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋ : ℤ) < 2 := by
    have hsum := hy'sum; rw [Fin.sum_univ_two] at hsum ⊢
    exact Int.cast_lt (R := ℝ).mp
      (by push_cast; linarith [Int.lt_floor_add_one (y' 0), Int.lt_floor_add_one (y' 1)])
  have hs_le : s ≤ 1 + 1 := by change ((K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋).toNat ≤ 2; omega
  have hfrac_of_eq1 : (K : ℤ) - ∑ m : Fin 2, ⌊y' m⌋ = 1 → ∀ n : Fin 2, (⌊y' n⌋ : ℝ) < y' n := by
    intro hdef1 n; have h1 := congrArg (Int.cast (R := ℝ)) hdef1
    have hsum := hy'sum; rw [Fin.sum_univ_two] at hsum h1; push_cast at h1
    rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;>
      linarith [Int.lt_floor_add_one (y' 0), Int.lt_floor_add_one (y' 1)]
  refine ⟨exists_hotspotRuleIsMaxMarginal r f d lam c y' hs_le, fun S hS ↦ ?_⟩
  have hSfrac : ∀ n ∈ S, (⌊y' n⌋ : ℝ) < y' n := fun n hn ↦ by
    have hs_pos : 0 < s := (hotspotRuleIsMaxMarginal_iff.mp hS).1 ▸ Finset.card_pos.mpr ⟨n, hn⟩
    exact hfrac_of_eq1 (by change 0 < ((K : ℤ) - ∑ m : Fin 2, ⌊y' m⌋).toNat at hs_pos; omega) n
  have hmem : hotspotRuleRound y' S ∈ hotspotIntFeasSet M K :=
    hotspotRuleRound_mem_hotspotIntFeasSet hy'mem hSfrac (hotspotRuleIsMaxMarginal_iff.mp hS).1
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := fin_int_max_exists r f d lam c hmem
  refine ⟨hmem, fun y hy ↦ ?_⟩
  by_cases hs0 : s = 0
  · have hdef0' : (K : ℤ) - ∑ m : Fin 2, ⌊y' m⌋ = 0 := by
      change ((K : ℤ) - ∑ m : Fin 2, ⌊y' m⌋).toNat = 0 at hs0; omega
    have h1 := congrArg (Int.cast (R := ℝ)) hdef0'
    have hsum := hy'sum; rw [Fin.sum_univ_two] at hsum h1; push_cast at h1
    have hfl0 : (⌊y' 0⌋ : ℝ) = y' 0 := by linarith [Int.floor_le (y' 0), Int.floor_le (y' 1)]
    have hfl1 : (⌊y' 1⌋ : ℝ) = y' 1 := by linarith [Int.floor_le (y' 0), Int.floor_le (y' 1)]
    have hSempty : S = ∅ :=
      Finset.card_eq_zero.mp ((hotspotRuleIsMaxMarginal_iff.mp hS).1.trans hs0)
    have hround_eq : (fun n ↦ (hotspotRuleRound y' S n : ℝ)) = y' := by
      ext n; rw [hotspotRuleRound_apply, hSempty, ite_eq_right_iff.mpr fun h ↦ absurd h
        (Finset.notMem_empty n)]
      rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl <;> assumption
    change hotspotObj r f d lam c (fun n ↦ (y n : ℝ)) ≤
      hotspotObj r f d lam c (fun n ↦ (hotspotRuleRound y' S n : ℝ))
    rw [hround_eq]; rcases mem_hotspotIntFeasSet_iff.mp hy with ⟨hyb, hys⟩
    exact hy'max (mem_hotspotRelaxedFeasSet_iff.mpr ⟨fun n ↦ ⟨by exact_mod_cast (hyb n).1,
      by exact_mod_cast (hyb n).2⟩, by rw [← Int.cast_sum, hys, Int.cast_natCast]⟩)
  · have hs1 : s = 1 := by change ((K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋).toNat = 1; omega
    have hfrac_all := hfrac_of_eq1
      (by change ((K : ℤ) - ∑ m : Fin 2, ⌊y' m⌋).toNat = 1 at hs1; omega)
    have hceil_eq : ∀ n : Fin 2, ⌈y' n⌉ = ⌊y' n⌋ + 1 := fun n ↦
      le_antisymm (Int.ceil_le_floor_add_one _) (by have := Int.lt_ceil.mpr (hfrac_all n); omega)
    have hfc := prop3_repair_N_eq_one hr hf hd hlam hc hK hy'mem hy'max hyStar_mem hyStar_max
    let T := Finset.univ.filter (fun n : Fin 2 ↦ yStar n = ⌈y' n⌉)
    have hyStar_eq : yStar = hotspotRuleRound y' T := by
      ext n; rw [hotspotRuleRound_apply]; split_ifs with hn
      · exact (Finset.mem_filter.mp hn).2
      · exact (hfc n).elim id fun h ↦ absurd h fun heq ↦ hn (Finset.mem_filter.mpr
          ⟨Finset.mem_univ n, heq⟩)
    have hTcard : T.card = s := by
      have hsumT : ∀ n : Fin 2, yStar n = ⌊y' n⌋ + if n ∈ T then (1 : ℤ) else 0 := fun n ↦ by
        rw [hyStar_eq, hotspotRuleRound_apply]
        split_ifs <;> [exact hceil_eq n; exact (add_zero _).symm]
      have hKeq : ∑ n : Fin 2, (⌊y' n⌋ + if n ∈ T then (1 : ℤ) else 0) = (K : ℤ) := by
        simpa only [← hsumT] using (mem_hotspotIntFeasSet_iff.mp hyStar_mem).2
      simp_rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at hKeq
      have hTc : (T.card : ℤ) = (K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋ := by linarith
      have hsc : (s : ℤ) = (K : ℤ) - ∑ n : Fin 2, ⌊y' n⌋ := Int.toNat_of_nonneg hdef0
      exact Int.ofNat.inj (hTc.trans hsc.symm)
    have hle_S := hotspotObj_hotspotRuleRound_le_of_isMaxMarginal hS hTcard
    rw [← hyStar_eq] at hle_S
    exact (hyStar_max hy).trans hle_S

/-! ### 3. Section 4.2 Subtractive-Form Problem and Repaired Closed-Form Dual Solver -/

/-- Objective function of the modified subtractive-form problem over `Fin (N + 1)`. -/
noncomputable def hotspotP4ReducedObj {N : ℕ} (r f d z α β γ y : Fin (N + 1) → ℝ) : ℝ :=
  ∑ n : Fin (N + 1),
    (α n * (y n - β n * (1 / r n + (1 + d n) ^ (y n - 1) / f n)) + (y n * z n - γ n))
theorem hotspotP4ReducedObj_def {N : ℕ} : hotspotP4ReducedObj (N := N) =
    fun r f d z α β γ y ↦ ∑ n : Fin (N + 1),
      (α n * (y n - β n * (1 / r n + (1 + d n) ^ (y n - 1) / f n)) + (y n * z n - γ n)) := by rfl
@[simp, grind =] theorem hotspotP4ReducedObj_apply {N : ℕ}
    (r f d z α β γ y : Fin (N + 1) → ℝ) : hotspotP4ReducedObj r f d z α β γ y =
      ∑ n : Fin (N + 1), (α n * (y n - β n * ((r n)⁻¹ + (1 + d n) ^ (y n - 1) / f n)) +
        (y n * z n - γ n)) := by simp [hotspotP4ReducedObj]

private noncomputable def hotspotP4DualTerm (α β z f d ν u : ℝ) : ℝ :=
  (α + z - ν) * u - (α * β / f) * (1 + d) ^ (u - 1)

private lemma hasDerivAt_hotspotP4DualTerm (α β z f : ℝ) {d : ℝ} (hd : 0 < d) (ν u : ℝ) :
    HasDerivAt (hotspotP4DualTerm α β z f d ν)
      ((α + z - ν) - (α * β * Real.log (1 + d) / f) * (1 + d) ^ (u - 1)) u := by
  have h1 : HasDerivAt (fun v : ℝ ↦ (α + z - ν) * v) (α + z - ν) u := by
    simpa using (hasDerivAt_id u).const_mul (α + z - ν)
  have hpow : HasDerivAt (fun v : ℝ ↦ (1 + d) ^ (v - 1))
      ((1 + d) ^ (u - 1) * Real.log (1 + d)) u := by
    simpa using (hasDerivAt_const u (1 + d)).rpow ((hasDerivAt_id u).sub_const 1) (by linarith)
  refine (h1.sub (hpow.const_mul (α * β / f))).congr_deriv ?_; ring

private lemma strictAnti_hotspotP4DualTermDeriv {α β f d : ℝ} (z : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hf : 0 < f) (hd : 0 < d) (ν : ℝ) : StrictAnti (fun u : ℝ ↦ (α + z - ν) -
      (α * β * Real.log (1 + d) / f) * (1 + d) ^ (u - 1)) := fun u v huv ↦ by
  have hcoeff := div_pos (mul_pos (mul_pos hα hβ) (Real.log_pos (by linarith : 1 < 1 + d))) hf
  have hpow := Real.rpow_lt_rpow_of_exponent_lt (by linarith : 1 < 1 + d) (sub_lt_sub_right huv 1)
  nlinarith

private lemma strictConcaveOn_hotspotP4DualTerm {α β f d : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : 0 < f) (hd : 0 < d) (z ν : ℝ) :
    StrictConcaveOn ℝ Set.univ (hotspotP4DualTerm α β z f d ν) := by
  have hder : deriv (hotspotP4DualTerm α β z f d ν) =
      fun u ↦ (α + z - ν) - (α * β * Real.log (1 + d) / f) * (1 + d) ^ (u - 1) :=
    funext fun u ↦ (hasDerivAt_hotspotP4DualTerm α β z f hd ν u).deriv
  exact (hder ▸ strictAnti_hotspotP4DualTermDeriv z hα hβ hf hd ν).strictConcaveOn_univ_of_deriv
    (continuous_iff_continuousAt.mpr fun u ↦
      (hasDerivAt_hotspotP4DualTerm α β z f hd ν u).continuousAt)

private lemma hotspotP4ReducedObj_eq_sum_dualTerm {N : ℕ} (r f d z α β γ y : Fin (N + 1) → ℝ)
    (ν : ℝ) : hotspotP4ReducedObj r f d z α β γ y =
      ∑ n : Fin (N + 1), hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) ν (y n) +
        (ν * ∑ n : Fin (N + 1), y n - ∑ n : Fin (N + 1), (α n * β n / r n + γ n)) := by
  rw [hotspotP4ReducedObj_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp only [hotspotP4DualTerm]; ring

/-- Global strict concavity of the modified subtractive objective on `ℝ^(N + 1)` when
`α > 0`, `β > 0`, `f > 0`, and `d > 0`. -/
theorem strictConcaveOn_hotspotP4ReducedObj {N : ℕ} (r f d z α β γ : Fin (N + 1) → ℝ)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) :
    StrictConcaveOn ℝ Set.univ (hotspotP4ReducedObj r f d z α β γ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, y₁ n₀ ≠ y₂ n₀ := by by_contra h; push Not at h; exact hne (funext h)
  have hsc := fun n ↦ strictConcaveOn_hotspotP4DualTerm (hα n) (hβ n) (hf n) (hd n) (z n) 0
  simp only [hotspotP4ReducedObj_eq_sum_dualTerm _ _ _ _ _ _ _ _ 0, zero_mul, zero_sub, smul_eq_mul]
  have hsum_lt : a * ∑ n, hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) 0 (y₁ n) +
      b * ∑ n, hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) 0 (y₂ n) <
      ∑ n, hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) 0 ((a • y₁ + b • y₂) n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun n _ ↦ (hsc n).concaveOn.2 (Set.mem_univ _) (Set.mem_univ _)
      ha.le hb.le hab) ⟨n₀, Finset.mem_univ n₀,
        (hsc n₀).2 (Set.mem_univ _) (Set.mem_univ _) hn₀ ha hb hab⟩
  have hcsum : (a + b) * ∑ n, (α n * β n / r n + γ n) = ∑ n, (α n * β n / r n + γ n) := by
    rw [hab, one_mul]
  linarith

/-- Repaired coordinatewise closed-form dual maximizer for the subtractive subproblem,
incorporating the `1 / ln(1 + d)` factor and sign guard `α + z - ν ≤ 0`. -/
noncomputable def hotspotP4OptCoord (α β z f d : ℝ) (M : ℕ) (ν : ℝ) : ℝ :=
  if α + z - ν ≤ 0 then 0 else max 0 (min (M : ℝ)
    (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))) / Real.log (1 + d)))
theorem hotspotP4OptCoord_def : hotspotP4OptCoord = fun α β z f d (M : ℕ) ν ↦
    if α + z - ν ≤ 0 then 0 else max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))) / Real.log (1 + d))) := by rfl
@[simp, grind =] theorem hotspotP4OptCoord_apply (α β z f d : ℝ) (M : ℕ) (ν : ℝ) :
    hotspotP4OptCoord α β z f d M ν = if α + z - ν ≤ 0 then 0 else max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))) / Real.log (1 + d))) := by rfl

/-- Vector of repaired coordinatewise dual maximizers over `Fin (N + 1)`. -/
noncomputable def hotspotP4OptVec {N : ℕ} (α β z f d : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ)
    (ν : ℝ) (n : Fin (N + 1)) : ℝ := hotspotP4OptCoord (α n) (β n) (z n) (f n) (d n) (M n) ν
theorem hotspotP4OptVec_def {N : ℕ} : hotspotP4OptVec (N := N) =
    fun α β z f d M ν n ↦ hotspotP4OptCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by rfl
@[simp, grind =] theorem hotspotP4OptVec_apply {N : ℕ} (α β z f d : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (ν : ℝ) (n : Fin (N + 1)) : hotspotP4OptVec α β z f d M ν n =
      hotspotP4OptCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by rfl

private lemma hotspotP4OptCoord_mem_Icc (α β z f d : ℝ) (M : ℕ) (ν : ℝ) :
    hotspotP4OptCoord α β z f d M ν ∈ Set.Icc 0 (M : ℝ) := by
  rw [hotspotP4OptCoord_apply]; split_ifs
  exacts [⟨le_rfl, Nat.cast_nonneg M⟩,
    ⟨le_max_left _ _, max_le (Nat.cast_nonneg M) (min_le_left _ _)⟩]

/-- Strict global maximization of the coordinatewise dual Lagrangian on `[0, M]` by
`hotspotP4OptCoord`. -/
theorem isMaxOn_hotspotP4OptCoord_Icc {α β f d : ℝ} (z : ℝ) (M : ℕ) (ν : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hf : 0 < f) (hd : 0 < d) :
    let g := fun u : ℝ ↦ (α + z - ν) * u - (α * β / f) * (1 + d) ^ (u - 1)
    let uStar := hotspotP4OptCoord α β z f d M ν
    uStar ∈ Set.Icc 0 (M : ℝ) ∧ IsMaxOn g (Set.Icc 0 (M : ℝ)) uStar ∧
      ∀ u ∈ Set.Icc 0 (M : ℝ), u ≠ uStar → g u < g uStar := by
  intro g uStar; have hg_eq : g = hotspotP4DualTerm α β z f d ν := rfl
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_hotspotP4DualTerm α β z f hd ν u).continuousAt
  have hlog_pos : 0 < Real.log (1 + d) := Real.log_pos (by linarith)
  have hstrict : ∀ u ∈ Set.Icc 0 (M : ℝ), u ≠ uStar → g u < g uStar := by
    intro u hu hne; by_cases hsign : α + z - ν ≤ 0
    · have huStar0 : uStar = 0 := by simp [uStar, hotspotP4OptCoord_apply, hsign]
      have hanti : StrictAnti g := strictAnti_of_deriv_neg fun v ↦ by
        rw [hg_eq, (hasDerivAt_hotspotP4DualTerm α β z f hd ν v).deriv]
        have hpos := mul_pos (div_pos (mul_pos (mul_pos hα hβ) hlog_pos) hf)
          (Real.rpow_pos_of_pos (by linarith : 0 < 1 + d) (v - 1))
        linarith
      rw [huStar0] at hne ⊢; exact hanti (lt_of_le_of_ne hu.1 hne.symm)
    · push Not at hsign
      let arg := ((α + z - ν) * f) / (α * β * Real.log (1 + d))
      let u0 := 1 + Real.log arg / Real.log (1 + d)
      have harg_pos := div_pos (mul_pos hsign hf) (mul_pos (mul_pos hα hβ) hlog_pos)
      have hpow0 : (1 + d) ^ (u0 - 1) = arg := by
        rw [show u0 - 1 = Real.log arg / Real.log (1 + d) by ring,
          Real.rpow_def_of_pos (by linarith : 0 < 1 + d), mul_div_cancel₀ _ hlog_pos.ne',
          Real.exp_log harg_pos]
      have hcrit : α + z - ν - (α * β * Real.log (1 + d) / f) * (1 + d) ^ (u0 - 1) = 0 := by
        rw [hpow0]; dsimp only [arg]; field_simp [hα.ne', hβ.ne', hlog_pos.ne', hf.ne']; ring
      have hmono : StrictMonoOn g (Set.Iic u0) :=
        strictMonoOn_of_deriv_pos (convex_Iic u0) hcont.continuousOn fun v hv ↦ by
          rw [interior_Iic] at hv; rw [hg_eq, (hasDerivAt_hotspotP4DualTerm α β z f hd ν v).deriv]
          linarith [strictAnti_hotspotP4DualTermDeriv z hα hβ hf hd ν hv, hcrit]
      have hanti : StrictAntiOn g (Set.Ici u0) :=
        strictAntiOn_of_deriv_neg (convex_Ici u0) hcont.continuousOn fun v hv ↦ by
          rw [interior_Ici] at hv; rw [hg_eq, (hasDerivAt_hotspotP4DualTerm α β z f hd ν v).deriv]
          linarith [strictAnti_hotspotP4DualTermDeriv z hα hβ hf hd ν hv, hcrit]
      have huStar_eq : uStar = max 0 (min (M : ℝ) u0) := by
        simp [uStar, hotspotP4OptCoord_apply, hsign.not_ge, u0, arg]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have huStar_pos : 0 < max 0 (min (M : ℝ) u0) := huStar_eq ▸ lt_of_le_of_lt hu.1 hlt
        rw [lt_max_iff] at huStar_pos
        have huStar_le : uStar ≤ u0 := by
          rw [huStar_eq, max_eq_right (huStar_pos.elim (fun h ↦ absurd h (lt_irrefl 0)) le_of_lt)]
          exact min_le_right _ _
        exact hmono (hlt.le.trans huStar_le) huStar_le hlt
      · have hmin_ltM : min (M : ℝ) u0 < (M : ℝ) :=
          (le_max_right 0 _).trans_lt (huStar_eq ▸ lt_of_lt_of_le hgt hu.2)
        rw [min_lt_iff] at hmin_ltM
        have hu0_le : u0 ≤ uStar := by
          rw [huStar_eq, min_eq_right (hmin_ltM.elim (fun h ↦ absurd h (lt_irrefl _)) le_of_lt)]
          exact le_max_right _ _
        exact hanti hu0_le (hu0_le.trans hgt.le) hgt
  exact ⟨hotspotP4OptCoord_mem_Icc α β z f d M ν, fun u hu ↦ (eq_or_ne u uStar).elim
    (fun h ↦ h ▸ le_rfl) fun h ↦ (hstrict u hu h).le, hstrict⟩

/-- Antitonicity of `hotspotP4OptCoord` in the Lagrange multiplier `ν`. -/
theorem antitone_hotspotP4OptCoord {α β f d : ℝ} (z : ℝ) (M : ℕ)
    (hα : 0 < α) (hβ : 0 < β) (hf : 0 < f) (hd : 0 < d) :
    Antitone (hotspotP4OptCoord α β z f d M) := by
  intro ν₁ ν₂ hν; rw [hotspotP4OptCoord_apply, hotspotP4OptCoord_apply]
  split_ifs with h2 h1 h1
  · exact le_rfl
  · exact le_max_left _ _
  · linarith
  · push Not at h1 h2; have hlog_pos := Real.log_pos (by linarith : 1 < 1 + d)
    have hdiv_le : ((α + z - ν₂) * f) / (α * β * Real.log (1 + d)) ≤
        ((α + z - ν₁) * f) / (α * β * Real.log (1 + d)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hf.le)
        (mul_pos (mul_pos hα hβ) hlog_pos).le
    have hlog_le := Real.log_le_log (div_pos (mul_pos h2 hf) (mul_pos (mul_pos hα hβ) hlog_pos))
      hdiv_le
    exact max_le_max_left 0 (min_le_min_left _
      (add_le_add_right (div_le_div_of_nonneg_right hlog_le hlog_pos.le) 1))

/-- Antitonicity of `hotspotP4OptVec` (both coordinatewise and summed) in `ν`. -/
theorem antitone_hotspotP4OptVec {N : ℕ} {α β f d : Fin (N + 1) → ℝ} (z : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) : Antitone (hotspotP4OptVec α β z f d M) ∧
      Antitone (fun ν ↦ ∑ n, hotspotP4OptVec α β z f d M ν n) := by
  have hvec : Antitone (hotspotP4OptVec α β z f d M) := fun _ _ hν n ↦
    antitone_hotspotP4OptCoord (z n) (M n) (hα n) (hβ n) (hf n) (hd n) hν
  exact ⟨hvec, fun _ _ hν ↦ Finset.sum_le_sum fun n _ ↦ hvec hν n⟩

/-- Continuity of `hotspotP4OptCoord` in `ν : ℝ`. -/
theorem continuous_hotspotP4OptCoord {α β f d : ℝ} (z : ℝ) (M : ℕ)
    (hα : 0 < α) (hβ : 0 < β) (hf : 0 < f) (hd : 0 < d) :
    Continuous (hotspotP4OptCoord α β z f d M) := by
  have hlog_pos := Real.log_pos (by linarith : 1 < 1 + d)
  let c0 : ℝ := α * β * Real.log (1 + d) / (f * (1 + d))
  have hc0 : 0 < c0 := div_pos (mul_pos (mul_pos hα hβ) hlog_pos) (mul_pos hf (by linarith))
  have hzero : ∀ ν : ℝ, α + z - c0 < ν → hotspotP4OptCoord α β z f d M ν = 0 := by
    intro ν hν; rw [hotspotP4OptCoord_apply]; split_ifs with hsign
    · rfl
    · push Not at hsign
      have harg_le : ((α + z - ν) * f) / (α * β * Real.log (1 + d)) ≤ (1 + d)⁻¹ := by
        rw [div_le_iff₀ (mul_pos (mul_pos hα hβ) hlog_pos)]
        have h2 := mul_le_mul_of_nonneg_right (by linarith : α + z - ν ≤ c0) hf.le
        have h3 : c0 * f = (1 + d)⁻¹ * (α * β * Real.log (1 + d)) := by
          dsimp only [c0]; field_simp [hf.ne', (by linarith : (1 + d) ≠ 0)]
        linarith
      have hlog_le : Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))) ≤
          -Real.log (1 + d) := by
        rw [← Real.log_inv]
        exact Real.log_le_log
          (div_pos (mul_pos hsign hf) (mul_pos (mul_pos hα hβ) hlog_pos)) harg_le
      have hdiv := div_le_div_of_nonneg_right hlog_le hlog_pos.le
      rw [neg_div, div_self hlog_pos.ne'] at hdiv
      exact max_eq_left ((min_le_right (M : ℝ) _).trans (by linarith))
  have hcont_lt : ContinuousOn (hotspotP4OptCoord α β z f d M) (Set.Iio (α + z)) := by
    have hlog : ContinuousOn
        (fun ν ↦ Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))))
        (Set.Iio (α + z)) :=
      ContinuousOn.log (by fun_prop) fun ν hν ↦ ne_of_gt <| div_pos
        (mul_pos (sub_pos.mpr (Set.mem_Iio.mp hν)) hf) (mul_pos (mul_pos hα hβ) hlog_pos)
    have hcont_rhs : ContinuousOn (fun ν ↦ max (0 : ℝ) (min (M : ℝ)
        (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))) / Real.log (1 + d))))
        (Set.Iio (α + z)) :=
      continuousOn_const.sup (continuousOn_const.inf (continuousOn_const.add
        (hlog.div_const (Real.log (1 + d)))))
    exact hcont_rhs.congr fun ν hν ↦ by
      rw [hotspotP4OptCoord_apply, ite_eq_right_iff.mpr fun h ↦
        absurd (sub_pos.mpr (Set.mem_Iio.mp hν)) (not_lt.mpr h)]
  have hcont_gt : ContinuousOn (hotspotP4OptCoord α β z f d M) (Set.Ioi (α + z - c0)) :=
    continuousOn_const.congr fun ν hν ↦ hzero ν hν
  refine continuous_iff_continuousAt.mpr fun ν ↦ ?_
  rcases lt_or_ge ν (α + z) with hlt | hge
  · exact hcont_lt.continuousAt (isOpen_Iio.mem_nhds hlt)
  · exact hcont_gt.continuousAt (isOpen_Ioi.mem_nhds (show α + z - c0 < ν by linarith))

/-- Continuity of `hotspotP4OptVec` and its coordinate sum in `ν : ℝ`. -/
theorem continuous_hotspotP4OptVec {N : ℕ} {α β f d : Fin (N + 1) → ℝ} (z : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) (hf : ∀ n, 0 < f n)
    (hd : ∀ n, 0 < d n) : Continuous (hotspotP4OptVec α β z f d M) ∧
      Continuous (fun ν ↦ ∑ n, hotspotP4OptVec α β z f d M ν n) := by
  have hc : Continuous (hotspotP4OptVec α β z f d M) := continuous_pi fun n ↦
    continuous_hotspotP4OptCoord (z n) (M n) (hα n) (hβ n) (hf n) (hd n)
  exact ⟨hc, by fun_prop⟩

/-- Existence of a dual multiplier `ν` achieving exact budget equality
`∑ n, hotspotP4OptVec α β z f d M ν n = K` for any `0 ≤ K ≤ ∑ n, M n`. -/
theorem exists_dual_eq_budget {N : ℕ} {α β f d : Fin (N + 1) → ℝ} (z : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) {K : ℝ} (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n) (hK0 : 0 ≤ K) (hKM : K ≤ ∑ n, (M n : ℝ)) :
    ∃ ν : ℝ, ∑ n, hotspotP4OptVec α β z f d M ν n = K := by
  let νHi : ℝ := Finset.univ.sup' Finset.univ_nonempty fun n ↦ α n + z n
  let thr : Fin (N + 1) → ℝ := fun n ↦ α n + z n -
    (α n * β n * Real.log (1 + d n) / f n) * (1 + d n) ^ ((M n : ℝ) - 1)
  let νLo : ℝ := min νHi (Finset.univ.inf' Finset.univ_nonempty thr)
  have hsumHi : ∑ n, hotspotP4OptVec α β z f d M νHi n = 0 := Finset.sum_eq_zero fun n _ ↦ by
    rw [hotspotP4OptVec_apply, hotspotP4OptCoord_apply, ite_eq_left_iff.mpr fun h ↦
      absurd (sub_nonpos.mpr (Finset.le_sup' (fun m ↦ α m + z m) (Finset.mem_univ n))) h]
  have hsumLo : ∑ n, hotspotP4OptVec α β z f d M νLo n = ∑ n, (M n : ℝ) :=
    Finset.sum_congr rfl fun n _ ↦ by
      have hle_thr := (min_le_right νHi _).trans (Finset.inf'_le thr (Finset.mem_univ n))
      have hlog_pos := Real.log_pos (by linarith [hd n] : 1 < 1 + d n)
      have hgap_pos := mul_pos (div_pos (mul_pos (mul_pos (hα n) (hβ n)) hlog_pos) (hf n))
        (Real.rpow_pos_of_pos (by linarith [hd n] : 0 < 1 + d n) ((M n : ℝ) - 1))
      have hsub_ge : (α n * β n * Real.log (1 + d n) / f n) * (1 + d n) ^ ((M n : ℝ) - 1) ≤
          α n + z n - νLo := by dsimp only [thr] at hle_thr; linarith
      have harg_ge : (1 + d n) ^ ((M n : ℝ) - 1) ≤
          ((α n + z n - νLo) * f n) / (α n * β n * Real.log (1 + d n)) := by
        rw [le_div_iff₀ (mul_pos (mul_pos (hα n) (hβ n)) hlog_pos)]
        have hm := mul_le_mul_of_nonneg_right hsub_ge (hf n).le
        have hfac : ((α n * β n * Real.log (1 + d n) / f n) *
            (1 + d n) ^ ((M n : ℝ) - 1)) * f n =
            (1 + d n) ^ ((M n : ℝ) - 1) * (α n * β n * Real.log (1 + d n)) := by
          field_simp [(hf n).ne']
        linarith
      have hlog_ge : ((M n : ℝ) - 1) * Real.log (1 + d n) ≤
          Real.log (((α n + z n - νLo) * f n) / (α n * β n * Real.log (1 + d n))) := by
        rw [← Real.log_rpow (by linarith [hd n] : 0 < 1 + d n) ((M n : ℝ) - 1)]
        exact Real.log_le_log (Real.rpow_pos_of_pos (by linarith [hd n] : 0 < 1 + d n) _) harg_ge
      have hdiv := div_le_div_of_nonneg_right hlog_ge hlog_pos.le
      rw [mul_div_cancel_right₀ _ hlog_pos.ne'] at hdiv
      rw [hotspotP4OptVec_apply, hotspotP4OptCoord_apply, ite_eq_right_iff.mpr fun h ↦
          absurd (lt_of_lt_of_le hgap_pos hsub_ge) (not_lt.mpr h),
        min_eq_left (by linarith : (M n : ℝ) ≤ _), max_eq_right (Nat.cast_nonneg (M n))]
  obtain ⟨ν, _, hν⟩ := intermediate_value_Icc' (min_le_left νHi _)
    (continuous_hotspotP4OptVec z M hα hβ hf hd).2.continuousOn
    (show K ∈ Set.Icc (∑ n, hotspotP4OptVec α β z f d M νHi n)
      (∑ n, hotspotP4OptVec α β z f d M νLo n) by rw [hsumHi, hsumLo]; exact ⟨hK0, hKM⟩)
  exact ⟨ν, hν⟩

/-- Repaired closed-form optimality for the subtractive subproblem: if `ν*` satisfies the budget
equality, then `hotspotP4OptVec α β z f d M ν*` is the unique global maximizer on
`hotspotRelaxedFeasSet M K`. -/
theorem prop5_repaired_isMaxOn {N : ℕ} {r f d z α β γ : Fin (N + 1) → ℝ}
    {M : Fin (N + 1) → ℕ} {K νStar : ℝ} (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n)
    (hf : ∀ n, 0 < f n) (hd : ∀ n, 0 < d n)
    (hbudget : ∑ n, hotspotP4OptVec α β z f d M νStar n = K) :
    let yStar := hotspotP4OptVec α β z f d M νStar
    yStar ∈ hotspotRelaxedFeasSet M K ∧
    IsMaxOn (hotspotP4ReducedObj r f d z α β γ) (hotspotRelaxedFeasSet M K) yStar ∧
    ∀ y ∈ hotspotRelaxedFeasSet M K,
      IsMaxOn (hotspotP4ReducedObj r f d z α β γ) (hotspotRelaxedFeasSet M K) y → y = yStar := by
  intro yStar
  have hmem : yStar ∈ hotspotRelaxedFeasSet M K := mem_hotspotRelaxedFeasSet_iff.mpr
    ⟨fun n ↦ hotspotP4OptCoord_mem_Icc (α n) (β n) (z n) (f n) (d n) (M n) νStar, hbudget⟩
  have hcoord := fun n ↦
    isMaxOn_hotspotP4OptCoord_Icc (z n) (M n) νStar (hα n) (hβ n) (hf n) (hd n)
  have hstrict : ∀ y ∈ hotspotRelaxedFeasSet M K, y ≠ yStar →
      hotspotP4ReducedObj r f d z α β γ y < hotspotP4ReducedObj r f d z α β γ yStar := by
    intro y hy hne; rcases mem_hotspotRelaxedFeasSet_iff.mp hy with ⟨hybox, hysum⟩
    obtain ⟨n₀, hn₀⟩ : ∃ n₀, y n₀ ≠ yStar n₀ := by by_contra h; push Not at h; exact hne (funext h)
    have hsum_lt :
        ∑ n, hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) νStar (y n) <
          ∑ n, hotspotP4DualTerm (α n) (β n) (z n) (f n) (d n) νStar (yStar n) :=
      Finset.sum_lt_sum (fun n _ ↦ (hcoord n).2.1 (hybox n))
        ⟨n₀, Finset.mem_univ n₀, (hcoord n₀).2.2 (y n₀) (hybox n₀) hn₀⟩
    rw [hotspotP4ReducedObj_eq_sum_dualTerm _ _ _ _ _ _ _ _ νStar,
      hotspotP4ReducedObj_eq_sum_dualTerm _ _ _ _ _ _ _ _ νStar, hysum, hbudget]; linarith
  exact ⟨hmem, fun y hy ↦ (eq_or_ne y yStar).elim (fun h ↦ h ▸ le_rfl) fun h ↦
    (hstrict y hy h).le, fun y hy hmax ↦ by_contra fun hne ↦ by
      have hle : hotspotP4ReducedObj r f d z α β γ yStar ≤
          hotspotP4ReducedObj r f d z α β γ y := hmax hmem
      linarith [hstrict y hy hne]⟩

/-- Sign-guarded version of the paper's formula missing the `1 / ln(1 + d)` factor. -/
noncomputable def hotspotP4PaperFormulaCoord (α β z f d : ℝ) (M : ℕ) (ν : ℝ) : ℝ :=
  if α + z - ν ≤ 0 then 0
  else max 0 (min (M : ℝ) (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d)))))
theorem hotspotP4PaperFormulaCoord_def : hotspotP4PaperFormulaCoord = fun α β z f d (M : ℕ) ν ↦
    if α + z - ν ≤ 0 then 0 else max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))))) := by rfl
@[simp, grind =] theorem hotspotP4PaperFormulaCoord_apply (α β z f d : ℝ) (M : ℕ) (ν : ℝ) :
    hotspotP4PaperFormulaCoord α β z f d M ν = if α + z - ν ≤ 0 then 0 else max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))))) := by rfl

/-- Vector version of `hotspotP4PaperFormulaCoord` over `Fin (N + 1)`. -/
noncomputable def hotspotP4PaperFormulaVec {N : ℕ} (α β z f d : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (ν : ℝ) (n : Fin (N + 1)) : ℝ :=
  hotspotP4PaperFormulaCoord (α n) (β n) (z n) (f n) (d n) (M n) ν
theorem hotspotP4PaperFormulaVec_def {N : ℕ} : hotspotP4PaperFormulaVec (N := N) =
    fun α β z f d M ν n ↦ hotspotP4PaperFormulaCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by
  rfl
@[simp, grind =] theorem hotspotP4PaperFormulaVec_apply {N : ℕ} (α β z f d : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (ν : ℝ) (n : Fin (N + 1)) : hotspotP4PaperFormulaVec α β z f d M ν n =
      hotspotP4PaperFormulaCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by rfl

/-- Unguarded version of the paper's formula missing both `1 / ln(1 + d)` and the sign guard. -/
noncomputable def hotspotP4PaperFormulaUnguardedCoord (α β z f d : ℝ) (M : ℕ) (ν : ℝ) : ℝ :=
  max 0 (min (M : ℝ) (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d)))))
theorem hotspotP4PaperFormulaUnguardedCoord_def : hotspotP4PaperFormulaUnguardedCoord =
    fun α β z f d (M : ℕ) ν ↦ max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))))) := by rfl
@[simp, grind =] theorem hotspotP4PaperFormulaUnguardedCoord_apply (α β z f d : ℝ) (M : ℕ)
    (ν : ℝ) : hotspotP4PaperFormulaUnguardedCoord α β z f d M ν = max 0 (min (M : ℝ)
      (1 + Real.log (((α + z - ν) * f) / (α * β * Real.log (1 + d))))) := by rfl

/-- Vector version of `hotspotP4PaperFormulaUnguardedCoord` over `Fin (N + 1)`. -/
noncomputable def hotspotP4PaperFormulaUnguardedVec {N : ℕ} (α β z f d : Fin (N + 1) → ℝ)
    (M : Fin (N + 1) → ℕ) (ν : ℝ) (n : Fin (N + 1)) : ℝ :=
  hotspotP4PaperFormulaUnguardedCoord (α n) (β n) (z n) (f n) (d n) (M n) ν
theorem hotspotP4PaperFormulaUnguardedVec_def {N : ℕ} :
    hotspotP4PaperFormulaUnguardedVec (N := N) = fun α β z f d M ν n ↦
      hotspotP4PaperFormulaUnguardedCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by rfl
@[simp, grind =] theorem hotspotP4PaperFormulaUnguardedVec_apply {N : ℕ}
    (α β z f d : Fin (N + 1) → ℝ) (M : Fin (N + 1) → ℕ) (ν : ℝ) (n : Fin (N + 1)) :
    hotspotP4PaperFormulaUnguardedVec α β z f d M ν n =
      hotspotP4PaperFormulaUnguardedCoord (α n) (β n) (z n) (f n) (d n) (M n) ν := by rfl

private lemma paperFormula_pair_ne_14 {ν : ℝ} (hne : 1 - ν ≠ 0)
    (h0 : max 0 (min (4 : ℝ) (1 + Real.log (((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2)))) = 1)
    (h1 : max 0 (min (4 : ℝ) (1 + Real.log (((1 - ν) * 4) / (1 * 1 * Real.log 2)))) = 4) :
    False := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog8_lt3 : Real.log 8 < 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num; linarith [Real.log_two_lt_d9]
  have hmin0 : min (4 : ℝ) (1 + Real.log (((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2))) = 1 := by
    rcases max_cases (0 : ℝ)
        (min (4 : ℝ) (1 + Real.log (((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2)))) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hlog0 : 1 + Real.log (((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2)) = 1 := by
    rcases min_cases (4 : ℝ)
        (1 + Real.log (((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2))) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hlog_eq0 : Real.log ((1 - ν) / (2 * Real.log 2)) = 0 := by
    rw [show (1 - ν) / (2 * Real.log 2) = ((1 - ν) * (1 / 2)) / (1 * 1 * Real.log 2) by ring]
    linarith
  have hmul : Real.log (((1 - ν) * 4) / (1 * 1 * Real.log 2)) =
      Real.log 8 + Real.log ((1 - ν) / (2 * Real.log 2)) := by
    rw [show ((1 - ν) * 4) / (1 * 1 * Real.log 2) = 8 * ((1 - ν) / (2 * Real.log 2)) by ring,
      Real.log_mul (by norm_num) (div_ne_zero hne (mul_ne_zero (by norm_num) hlog2_pos.ne'))]
  rw [hmul, hlog_eq0, add_zero] at h1
  have : max 0 (min (4 : ℝ) (1 + Real.log 8)) < 4 :=
    max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))
  linarith

/-- Concrete `Fin 2` counterexample with `c 0 = 0`, `z n = max_m (λ c_m) - λ c_n`, and
`K* < K ≤ ∑ n, M_n`, showing that neither the guarded nor unguarded form of the paper's un-scaled
dual formula can recover the unique maximizer `![1, 4]` for any `ν : ℝ`. -/
theorem prop5_original_formula_counterexample :
    let r : Fin 2 → ℝ := ![1, 1]; let f : Fin 2 → ℝ := ![1 / 2, 4]; let d : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1; let c : Fin 2 → ℝ := ![0, 0]
    let z : Fin 2 → ℝ :=
      fun n ↦ Finset.univ.sup' Finset.univ_nonempty (fun m ↦ lam * c m) - lam * c n
    let α : Fin 2 → ℝ := ![1, 1]; let β : Fin 2 → ℝ := ![1, 1]; let γ : Fin 2 → ℝ := ![0, 0]
    let M : Fin 2 → ℕ := ![4, 4]; let K : ℝ := 5; let yStar : Fin 2 → ℝ := ![1, 4]
    (∀ n, 0 < r n) ∧ (∀ n, 0 < f n) ∧ (∀ n, 0 < d n) ∧ 0 ≤ lam ∧ c 0 = 0 ∧
      (∀ n, 0 ≤ c n) ∧ (∀ n, 0 ≤ z n) ∧ (∀ n, 0 < α n) ∧ (∀ n, 0 < β n) ∧
      hotspotCapacityKStar r f d lam c M < K ∧ K ≤ ∑ n, (M n : ℝ) ∧
      yStar ∈ hotspotRelaxedFeasSet M K ∧
      IsMaxOn (hotspotP4ReducedObj r f d z α β γ) (hotspotRelaxedFeasSet M K) yStar ∧
      (∀ y ∈ hotspotRelaxedFeasSet M K,
        IsMaxOn (hotspotP4ReducedObj r f d z α β γ) (hotspotRelaxedFeasSet M K) y → y = yStar) ∧
      (∀ ν : ℝ, hotspotP4PaperFormulaVec α β z f d M ν ≠ yStar) ∧
      (∀ ν : ℝ, hotspotP4PaperFormulaUnguardedVec α β z f d M ν ≠ yStar) := by
  intro r f d lam c z α β γ M K yStar
  have ⟨hr, hf, hd, hlam, hc0, hc⟩ :
      (∀ n, 0 < r n) ∧ (∀ n, 0 < f n) ∧ (∀ n, 0 < d n) ∧
        0 ≤ lam ∧ c 0 = 0 ∧ (∀ n, 0 ≤ c n) :=
    ⟨Fin.forall_fin_two.mpr ⟨by norm_num [r], by norm_num [r]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [f], by norm_num [f]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [d], by norm_num [d]⟩,
      by norm_num [lam], by norm_num [c],
      Fin.forall_fin_two.mpr ⟨by norm_num [c], by norm_num [c]⟩⟩
  have hz_eq : z = ![0, 0] := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun m : Fin 2 ↦ lam * c m) = 0 :=
      le_antisymm (Finset.sup'_le _ _ fun m _ ↦ by fin_cases m <;> norm_num [c])
        (le_trans (by norm_num [lam, c])
          (Finset.le_sup' (fun m : Fin 2 ↦ lam * c m) (Finset.mem_univ 0)))
    ext n; dsimp only [z]; rw [hsup]; fin_cases n <;> norm_num [lam, c]
  have hz : ∀ n, 0 ≤ z n := by rw [hz_eq]; exact Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hα : ∀ n, 0 < α n := Fin.forall_fin_two.mpr ⟨by norm_num [α], by norm_num [α]⟩
  have hβ : ∀ n, 0 < β n := Fin.forall_fin_two.mpr ⟨by norm_num [β], by norm_num [β]⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt := Real.log_two_gt_d9
  have hJ0_lt2 : hotspotPeak (r 0) (f 0) (d 0) lam (c 0) (M 0) < 2 := by
    have hnum : hotspotNumDeriv (r 0) (f 0) (d 0) 2 < 0 := by
      rw [hotspotNumDeriv_apply]; simp only [r, f, d, Matrix.cons_val_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      linarith
    exact (hotspotPeak_le_root _ _ _ _ _ _).trans_lt
      (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr 0) (hf 0) (hd 0)
        (mul_nonneg hlam (hc 0)) (by norm_num) hnum)
  have hJ1_lt3 : hotspotPeak (r 1) (f 1) (d 1) lam (c 1) (M 1) < 3 := by
    have hnum : hotspotNumDeriv (r 1) (f 1) (d 1) 3 < 0 := by
      rw [hotspotNumDeriv_apply]; simp only [r, f, d, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 by norm_num]
      linarith
    exact (hotspotPeak_le_root _ _ _ _ _ _).trans_lt
      (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr 1) (hf 1) (hd 1)
        (mul_nonneg hlam (hc 1)) (by norm_num) hnum)
  have hK_gt : hotspotCapacityKStar r f d lam c M < K := by
    rw [hotspotCapacityKStar_apply, Fin.sum_univ_two]; change _ + _ < (5 : ℝ); linarith
  have hKM : K ≤ ∑ n, (M n : ℝ) := by
    rw [Fin.sum_univ_two]; norm_num [K, M]
  let νStar : ℝ := 1 - 2 * Real.log 2
  have hopt_eq : hotspotP4OptVec α β z f d M νStar = yStar := by
    ext n; rcases (by fin_cases n <;> simp : n = 0 ∨ n = 1) with rfl | rfl
    · simp only [hotspotP4OptVec_apply, hotspotP4OptCoord_apply, hz_eq, α, β, f, d, M,
        Matrix.cons_val_zero, yStar, νStar, add_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      split_ifs with h
      · exfalso; linarith
      · rw [show (1 - (1 - 2 * Real.log 2)) * (1 / 2) / (1 * 1 * Real.log 2) = 1 by
            field_simp [hlog2_pos.ne']; ring,
          Real.log_one, zero_div]; norm_num
    · simp only [hotspotP4OptVec_apply, hotspotP4OptCoord_apply, hz_eq, α, β, f, d, M,
        Matrix.cons_val_one, Matrix.cons_val_zero, yStar, νStar, add_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num]
      split_ifs with h
      · exfalso; linarith
      · rw [show (1 - (1 - 2 * Real.log 2)) * 4 / (1 * 1 * Real.log 2) = 2 ^ 3 by
            field_simp [hlog2_pos.ne']; ring,
          Real.log_pow, mul_div_cancel_right₀ _ hlog2_pos.ne']; norm_num
  have hbudget : ∑ n, hotspotP4OptVec α β z f d M νStar n = K := by
    rw [hopt_eq, Fin.sum_univ_two]; norm_num [yStar, K]
  have hp5 := prop5_repaired_isMaxOn (r := r) (γ := γ) hα hβ hf hd hbudget
  rw [hopt_eq] at hp5
  refine ⟨hr, hf, hd, hlam, hc0, hc, hz, hα, hβ, hK_gt, hKM, hp5.1, hp5.2.1, hp5.2.2,
    fun ν heq ↦ ?_, fun ν heq ↦ ?_⟩
  · have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [hotspotP4PaperFormulaVec_apply, hotspotP4PaperFormulaCoord_apply, hz_eq, α, β,
      f, d, M, Matrix.cons_val_zero, Matrix.cons_val_one, yStar, add_zero] at h0 h1
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h0 h1
    split_ifs at h0 h1 with hsign
    · norm_num at h0
    · exact paperFormula_pair_ne_14 (ne_of_gt (not_le.mp hsign)) h0 h1
  · have h0 := congrFun heq 0; have h1 := congrFun heq 1
    simp only [hotspotP4PaperFormulaUnguardedVec_apply, hotspotP4PaperFormulaUnguardedCoord_apply,
      hz_eq, α, β, f, d, M, Matrix.cons_val_zero, Matrix.cons_val_one, yStar, add_zero] at h0 h1
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show ((4 : ℕ) : ℝ) = 4 by norm_num] at h0 h1
    by_cases hν1 : 1 - ν = 0
    · simp [hν1] at h1
    · exact paperFormula_pair_ne_14 hν1 h0 h1

/-! ### 4. Concrete `N = 1` (`Fin 2`) Joint Non-Vacuity Witness -/

/-- Concrete `N = 1` (`Fin 2`) non-vacuity witness jointly verifying exact two-BS rounding,
marginal-gain rounding optimality in the `K ≤ K*` regime, and repaired closed-form subtractive
optimality in the `K > K*` regime on positive MEC parameters. -/
theorem sampleHotspotRounding_nonvacuity :
    let r : Fin 2 → ℝ := ![2, 2]; let f : Fin 2 → ℝ := ![2, 2]; let d : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1; let c : Fin 2 → ℝ := ![0, 1 / 2]; let M : Fin 2 → ℕ := ![3, 3]
    let KLo : ℕ := 2; let KHi : ℕ := 5; let α : Fin 2 → ℝ := ![1, 1]
    let β : Fin 2 → ℝ := ![1, 1]; let z : Fin 2 → ℝ := ![1 / 2, 0]; let γ : Fin 2 → ℝ := ![0, 0]
    let KStar := hotspotCapacityKStar r f d lam c M
    (∀ n, 0 < r n) ∧ (∀ n, 0 < f n) ∧ (∀ n, 0 < d n) ∧ 0 ≤ lam ∧ c 0 = 0 ∧ 0 < c 1 ∧
      (KLo : ℝ) < KStar ∧ KStar < (KHi : ℝ) ∧ (KHi : ℝ) ≤ ∑ n, (M n : ℝ) ∧
      (∃ y' ∈ hotspotRelaxedFeasSet M (KLo : ℝ),
        IsMaxOn (hotspotObj r f d lam c) (hotspotRelaxedFeasSet M (KLo : ℝ)) y' ∧
        (∃ yStar ∈ hotspotIntFeasSet M KLo, IsMaxOn (fun y : Fin 2 → ℤ ↦ hotspotObj r f d lam c
          (fun n ↦ (y n : ℝ))) (hotspotIntFeasSet M KLo) yStar ∧
          ∀ n : Fin 2, yStar n = ⌊y' n⌋ ∨ yStar n = ⌈y' n⌉) ∧
        ∃ S : Finset (Fin 2),
          hotspotRuleIsMaxMarginal r f d lam c y' ((KLo : ℤ) - ∑ n, ⌊y' n⌋).toNat S ∧
          hotspotRuleRound y' S ∈ hotspotIntFeasSet M KLo ∧
          IsMaxOn (fun y : Fin 2 → ℤ ↦ hotspotObj r f d lam c (fun n ↦ (y n : ℝ)))
            (hotspotIntFeasSet M KLo) (hotspotRuleRound y' S)) ∧
      ∃ νStar : ℝ, ∑ n, hotspotP4OptVec α β z f d M νStar n = (KHi : ℝ) ∧
        let yOpt := hotspotP4OptVec α β z f d M νStar
        yOpt ∈ hotspotRelaxedFeasSet M (KHi : ℝ) ∧
        IsMaxOn (hotspotP4ReducedObj r f d z α β γ) (hotspotRelaxedFeasSet M (KHi : ℝ)) yOpt ∧
        ∀ y ∈ hotspotRelaxedFeasSet M (KHi : ℝ),
          IsMaxOn (hotspotP4ReducedObj r f d z α β γ)
            (hotspotRelaxedFeasSet M (KHi : ℝ)) y → y = yOpt := by
  intro r f d lam c M KLo KHi α β z γ KStar
  have hr : ∀ n, 0 < r n := fun n ↦ by fin_cases n <;> norm_num [r]
  have hf : ∀ n, 0 < f n := fun n ↦ by fin_cases n <;> norm_num [f]
  have hd : ∀ n, 0 < d n := fun n ↦ by fin_cases n <;> norm_num [d]
  have hlam : 0 ≤ lam := by norm_num [lam]
  have hc0 : c 0 = 0 := by norm_num [c]
  have hc1 : 0 < c 1 := by norm_num [c]
  have hc : ∀ n, 0 ≤ c n := fun n ↦ by fin_cases n <;> norm_num [c]
  have hα : ∀ n, 0 < α n := fun n ↦ by fin_cases n <;> norm_num [α]
  have hβ : ∀ n, 0 < β n := fun n ↦ by fin_cases n <;> norm_num [β]
  have hlog2_lt := Real.log_two_lt_d9; have hlog2_gt := Real.log_two_gt_d9
  have hnum0_2 : 0 < hotspotNumDeriv (r 0) (f 0) (d 0) 2 := by
    rw [hotspotNumDeriv_apply]; simp only [r, f, d, Matrix.cons_val_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; linarith
  have hJ0_gt2 : 2 < hotspotPeak (r 0) (f 0) (d 0) lam (c 0) (M 0) := by
    have hle0 : lam * c 0 ≤ 1 / (1 / r 0 + 1 / (f 0 * (1 + d 0))) := by norm_num [lam, c, r, f, d]
    rw [hotspotPeak_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hle0 h]
    exact lt_min (hotspotRoot_gt_of_hotspotNumDeriv_pos (hr 0) (hf 0) (hd 0)
      (by norm_num [lam, hc0]) (by norm_num) hnum0_2) (by norm_num [M])
  have hlt1 : lam * c 1 < 1 / (1 / r 1 + 1 / (f 1 * (1 + d 1))) := by norm_num [lam, c, r, f, d]
  have hJ1_pos : 0 < hotspotPeak (r 1) (f 1) (d 1) lam (c 1) (M 1) := by
    rw [hotspotPeak_def]; dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt1.le h]
    exact lt_min (hotspotRoot_pos_of_lt (hr 1) (hf 1) (hd 1) (by norm_num [lam, c]) hlt1)
      (by norm_num [M])
  have hnum0_3 : hotspotNumDeriv (r 0) (f 0) (d 0) 3 < 0 := by
    rw [hotspotNumDeriv_apply]; simp only [r, f, d, Matrix.cons_val_zero]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) ^ ((3 : ℝ) - 1) = 4 by norm_num]; nlinarith
  have hJ0_lt3 : hotspotPeak (r 0) (f 0) (d 0) lam (c 0) (M 0) < 3 :=
    (hotspotPeak_le_root (r 0) (f 0) (d 0) lam (c 0) (M 0)).trans_lt
      (hotspotRoot_lt_of_hotspotNumDeriv_neg (hr 0) (hf 0) (hd 0) (mul_nonneg hlam (hc 0))
        (by norm_num) hnum0_3)
  have hJ1_lt2 : hotspotPeak (r 1) (f 1) (d 1) lam (c 1) (M 1) < 2 := by
    have hle1 : lam * c 1 ≤ 1 / (1 / r 1 + 1 / (f 1 * (1 + d 1))) := hlt1.le
    obtain ⟨u0, ⟨hu0, hzu0⟩, _⟩ := existsUnique_hotspotNumDeriv_eq_zero (hr 1) (hf 1) (hd 1)
    have hroot_le_u0 : hotspotRoot (r 1) (f 1) (d 1) lam (c 1) ≤ u0 := by
      by_contra hlt; push Not at hlt
      linarith [hotspotCritSlope_neg_of_gt (hr 1) (hf 1) (hd 1) hu0 hzu0 hlt,
        hotspotRoot_critSlope (hr 1) (hf 1) (hd 1) (mul_nonneg hlam (hc 1)) hle1]
    have hslope2 : hotspotCritSlope (r 1) (f 1) (d 1) 2 < lam * c 1 := by
      rw [hotspotCritSlope_apply, hotspotNumDeriv_apply, hotspotDenom_apply]
      simp only [r, f, d, c, lam, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show (1 : ℝ) + 1 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
        show ((2 : ℝ)⁻¹ + 2 / 2) ^ 2 = 9 / 4 by norm_num]; linarith
    refine (hotspotPeak_le_root (r 1) (f 1) (d 1) lam (c 1) (M 1)).trans_lt ?_
    by_contra hge; push Not at hge
    rcases lt_or_ge u0 2 with hu0_lt | h2_le_u0
    · linarith [hroot_le_u0, hu0_lt]
    · have hlt := (strictAntiOn_hotspotCritSlope_Icc (hr 1) (hf 1) (hd 1) hu0 hzu0).antitoneOn
        ⟨by norm_num, h2_le_u0⟩ ⟨hotspotRoot_nonneg _ _ _ _ _, hroot_le_u0⟩ hge
      rw [hotspotRoot_critSlope (hr 1) (hf 1) (hd 1) (mul_nonneg hlam (hc 1)) hle1] at hlt; linarith
  have hK_lo : (KLo : ℝ) < KStar := by
    dsimp only [KStar]; rw [hotspotCapacityKStar_apply, Fin.sum_univ_two]
    rw [show (KLo : ℝ) = 2 by norm_num [KLo]]; linarith
  have hK_hi : KStar < (KHi : ℝ) := by
    dsimp only [KStar]; rw [hotspotCapacityKStar_apply, Fin.sum_univ_two]
    rw [show (KHi : ℝ) = 5 by norm_num [KHi]]; linarith
  have hsumM : (KHi : ℝ) ≤ ∑ n : Fin 2, (M n : ℝ) := by
    rw [Fin.sum_univ_two]; norm_num [KHi, M]
  obtain ⟨y', hy'mem, hy'max⟩ := exists_isMaxOn_hotspotRelaxed (M := M) (K := (KLo : ℝ)) lam c
    hr hf hd (by norm_num [KLo]) (by rw [Fin.sum_univ_two]; norm_num [KLo, M])
  obtain ⟨yStar, hyStar_mem, hyStar_max⟩ := fin_int_max_exists (M := M) (K := KLo) r f d lam c
    (y0 := ![2, 0]) (mem_hotspotIntFeasSet_iff.mpr ⟨fun n ↦ by fin_cases n <;> norm_num [M],
      by rw [Fin.sum_univ_two]; norm_num [KLo]⟩)
  have hP3 := prop3_repair_N_eq_one hr hf hd hlam hc hK_lo.le hy'mem hy'max hyStar_mem hyStar_max
  obtain ⟨⟨S, hS⟩, hP4⟩ := prop4_repair_N_eq_one hr hf hd hlam hc hK_lo.le hy'mem hy'max
  obtain ⟨νStar, hbudget⟩ := exists_dual_eq_budget z M hα hβ hf hd (by norm_num [KHi]) hsumM
  have hP5 := prop5_repaired_isMaxOn (r := r) (γ := γ) hα hβ hf hd hbudget
  exact ⟨hr, hf, hd, hlam, hc0, hc1, hK_lo, hK_hi, hsumM, ⟨y', hy'mem, hy'max,
    ⟨yStar, hyStar_mem, hyStar_max, hP3⟩, ⟨S, hS, (hP4 S hS).1, (hP4 S hS).2⟩⟩,
    ⟨νStar, hbudget, hP5.1, hP5.2.1, hP5.2.2⟩⟩

end Papers.arxiv_2102_03036
