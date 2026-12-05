module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Values
public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.TFAE

/-!
# The Greedy Algorithm and `β`-Expansions in Cantor Real Bases

The `β`-transformation `Dynamics.betaMap`, greedy `β`-expansions `d_β(x)`, greedy remainders
`r_n(x)`, the set `D_β` of greedy expansions of numbers in `[0, 1)`, shift invariance,
lexicographic maximality, strict monotonicity on `[0, 1]`, and comparison of expansions under base
inequalities, following Section 3 of Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase.iterBetaMap`, `greedyRemainder`, `greedy`,
  `greedyExpansions`: iterated `Dynamics.betaMap`, greedy remainders `r_n(x)`, greedy `β`-expansion
  `d_β(x)`, and `D_β`.
* `CantorRealBase.isRep_greedy`, `val_greedy`, `greedy_maximal_digit`,
  `finVal_prefix_greedy_add_remainder`: convergence and greediness properties of `d_β(x)`.
* `CantorRealBase.shift_greedy_eq`, `greedy_iff_isRep_and_tail_lt`, `greedy_tfae`,
  `mem_greedyExpansions_iff`: shift compatibility and characterizations of greedy expansions.
* `CantorRealBase.toLex_le_greedy_of_isRep`, `lt_iff_toLex_greedy_lt`,
  `toLex_le_greedy_one_of_isRep`, `toLex_greedy_le_of_partialProd_le`,
  `toLex_greedy_le_of_le`: lexicographic maximality, monotonicity on `[0, 1]`, and base comparison.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`),
Section ``:
* Greedy algorithm, `T_β`, `r_n(x)`, `d_β(x)`, `D_β`: `Dynamics.betaMap`, `iterBetaMap`,
  `greedyRemainder`, `greedy`, `greedyExpansions`, `isRep_greedy`, `greedy_maximal_digit`.
* Example (integer `β n`): `shift_greedy_one_of_eq_natCast`.
* Proposition (shift of `d_β`): `shift_greedy_eq`, `greedy_shift_iterBetaMap_mem`.
* Lemma ``: `greedy_iff_isRep_and_tail_lt`,
  `greedy_iff_isRep_and_shift_val_lt_one`.
* Proposition ``: `greedy_tfae`, `greedy_eq_iff_forall_shift_val_lt_one`,
  `greedy_eq_iff_shift_one_mem`.
* Corollary ``: `mem_greedyExpansions_iff`,
  `mem_greedyExpansions_iff_exists_isRep`, `shift_mem_greedyExpansions_of_mem`,
  `prepend_zeros_mem_greedyExpansions`.
* Proposition ``: `toLex_le_greedy_of_isRep`.
* Proposition ``: `lt_iff_toLex_greedy_lt`, `le_iff_toLex_greedy_le`,
  `greedy_injOn`.
* Corollary ``: `toLex_le_greedy_one_of_isRep`,
  `toLex_le_greedy_one_of_ennrealVal_le_one`.
* Proposition and Corollary on base monotonicity, plus counterexample to converse:
  `toLex_greedy_le_of_partialProd_le`, `toLex_greedy_le_of_le`,
  `exists_greedy_one_lt_not_partialProd_le`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

namespace CantorRealBase

/-! ### The `β`-transformation, remainders, and greedy `β`-expansions -/

/-- Iterated `β`-transformation `T_{β_{n-1}} ∘ ⋯ ∘ T_{β_0}` on `x : ℝ` via
`Dynamics.betaMap`. -/
noncomputable def iterBetaMap (β : CantorRealBase) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => Dynamics.betaMap (β n) (iterBetaMap β n x)

/-- Base case of `iterBetaMap` at `0`. -/
@[simp, grind =]
theorem iterBetaMap_zero (β : CantorRealBase) (x : ℝ) : β.iterBetaMap 0 x = x := by rfl

/-- Recursive step of `iterBetaMap` at `n + 1`. -/
@[simp, grind =]
theorem iterBetaMap_succ (β : CantorRealBase) (n : ℕ) (x : ℝ) :
    β.iterBetaMap (n + 1) x = Dynamics.betaMap (β n) (β.iterBetaMap n x) := by rfl

/-- Additivity of `iterBetaMap` along shifts:
`β.iterBetaMap (k + n) x = (β.shift k).iterBetaMap n (β.iterBetaMap k x)`. -/
theorem iterBetaMap_add (β : CantorRealBase) (k n : ℕ) (x : ℝ) :
    β.iterBetaMap (k + n) x = (β.shift k).iterBetaMap n (β.iterBetaMap k x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show k + (n + 1) = (k + n) + 1 by omega, iterBetaMap_succ, iterBetaMap_succ,
      shift_apply, ih]

/-- For a constant base `const b hb`, `iterBetaMap` reduces to iteration of
`Dynamics.betaMap b`. -/
theorem iterBetaMap_const (b : ℝ) (hb : 1 < b) (n : ℕ) (x : ℝ) :
    (const b hb).iterBetaMap n x = (Dynamics.betaMap b)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterBetaMap_succ, const_apply, ih, Function.iterate_succ_apply']

/-- `iterBetaMap` preserves nonnegativity. -/
theorem iterBetaMap_nonneg (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ β.iterBetaMap n x := by
  cases n with
  | zero => exact hx
  | succ m => exact (Dynamics.betaMap_mem_Ico (β m) (β.iterBetaMap m x)).1

/-- For `0 < n`, `β.iterBetaMap n x < 1`. -/
theorem iterBetaMap_lt_one (β : CantorRealBase) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    β.iterBetaMap n x < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (Dynamics.betaMap_mem_Ico (β m) (β.iterBetaMap m x)).2

/-- For `x ∈ [0, 1)`, all iterates `β.iterBetaMap n x` remain in `[0, 1)`. -/
theorem iterBetaMap_mem_Ico (β : CantorRealBase) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (n : ℕ) : β.iterBetaMap n x ∈ Set.Ico (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ m => exact ⟨β.iterBetaMap_nonneg hx.1 (m + 1), β.iterBetaMap_lt_one (Nat.succ_pos m) x⟩

/-- `β.iterBetaMap n 0 = 0` for all `n`. -/
theorem iterBetaMap_zero_right (β : CantorRealBase) (n : ℕ) : β.iterBetaMap n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- The `n`-th greedy remainder `r_n(x) = T_{β_n} ∘ ⋯ ∘ T_{β_0}(x)`. -/
noncomputable def greedyRemainder (β : CantorRealBase) (x : ℝ) (n : ℕ) : ℝ :=
  β.iterBetaMap (n + 1) x

/-- Definitional expansion of `greedyRemainder`. -/
theorem greedyRemainder_def (β : CantorRealBase) (x : ℝ) :
    β.greedyRemainder x = fun n ↦ β.iterBetaMap (n + 1) x := by rfl

/-- Pointwise evaluation of `greedyRemainder`. -/
@[simp, grind =]
theorem greedyRemainder_apply (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    β.greedyRemainder x n = β.iterBetaMap (n + 1) x := by rfl

/-- Initial greedy remainder `r_0(x) = T_{β_0}(x)`. -/
theorem greedyRemainder_zero (β : CantorRealBase) (x : ℝ) :
    β.greedyRemainder x 0 = Dynamics.betaMap (β 0) x := by rfl

/-- Recursive step `r_{n+1}(x) = T_{β_{n+1}}(r_n(x))`. -/
theorem greedyRemainder_succ (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    β.greedyRemainder x (n + 1) = Dynamics.betaMap (β (n + 1)) (β.greedyRemainder x n) := by rfl

/-- Every greedy remainder of a nonnegative real number is nonnegative. -/
theorem greedyRemainder_nonneg (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ β.greedyRemainder x n :=
  β.iterBetaMap_nonneg hx (n + 1)

/-- Every greedy remainder is strictly less than `1`. -/
theorem greedyRemainder_lt_one (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    β.greedyRemainder x n < 1 :=
  (Dynamics.betaMap_mem_Ico (β n) (β.iterBetaMap n x)).2

/-- Every greedy remainder of `x ≥ 0` lies in `[0, 1)`. -/
theorem greedyRemainder_mem_Ico (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    β.greedyRemainder x n ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨β.greedyRemainder_nonneg hx n, β.greedyRemainder_lt_one x n⟩

/-- The `β`-expansion `d_β(x) = (ε_n(x))_{n ∈ ℕ}` produced by the greedy algorithm. -/
noncomputable def greedy (β : CantorRealBase) (x : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (β n * β.iterBetaMap n x)

/-- Definitional expansion of `greedy`. -/
theorem greedy_def (β : CantorRealBase) (x : ℝ) :
    β.greedy x = fun n ↦ Nat.floor (β n * β.iterBetaMap n x) := by rfl

/-- Pointwise evaluation of `greedy`. -/
theorem greedy_apply (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    β.greedy x n = Nat.floor (β n * β.iterBetaMap n x) := by rfl

/-- Initial greedy digit `ε_0(x) = ⌊β_0 * x⌋`. -/
@[simp]
theorem greedy_zero (β : CantorRealBase) (x : ℝ) :
    β.greedy x 0 = Nat.floor (β 0 * x) := by rfl

/-- Recursive greedy digit `ε_{n+1}(x) = ⌊β_{n+1} * r_n(x)⌋`. -/
theorem greedy_succ (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    β.greedy x (n + 1) = Nat.floor (β (n + 1) * β.greedyRemainder x n) := by rfl

/-- Remainder equation `r_n(x) = β_n * iterBetaMap β n x - ε_n(x)` for `0 ≤ x`. -/
theorem greedyRemainder_eq_sub (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    β.greedyRemainder x n = β n * β.iterBetaMap n x - (β.greedy x n : ℝ) := by
  have hy : 0 ≤ β n * β.iterBetaMap n x := mul_nonneg (β.nonneg n) (β.iterBetaMap_nonneg hx n)
  rw [greedyRemainder_apply, iterBetaMap_succ, greedy_apply, Dynamics.betaMap_apply]
  exact Int.fract_eq_iff.2
    ⟨sub_nonneg.2 (Nat.floor_le hy), sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _),
      (Nat.floor (β n * β.iterBetaMap n x) : ℤ), by push_cast; ring⟩

/-- For `x ≤ 1`, every greedy digit `ε_n(x)` is at most `⌊β_n⌋`. -/
theorem greedy_le_floor (β : CantorRealBase) {x : ℝ} (hx : x ≤ 1) (n : ℕ) :
    β.greedy x n ≤ Nat.floor (β n) := by
  rw [greedy_apply]
  refine Nat.floor_mono ?_
  have hle : β.iterBetaMap n x ≤ 1 := by
    cases n with
    | zero => exact hx
    | succ m => exact (β.iterBetaMap_lt_one (Nat.succ_pos m) x).le
  exact mul_le_of_le_one_right (β.nonneg n) hle

/-- For `x ∈ [0, 1]`, every greedy digit `ε_n(x)` belongs to the alphabet `β.alphabet`. -/
theorem greedy_mem_alphabet (β : CantorRealBase) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    β.greedy x n ∈ β.alphabet :=
  β.le_floor_mem_alphabet n (β.greedy_le_floor hx.2 n)

/-- Decomposition of `x ≥ 0` into a prefix sum of `β.greedy x` and the scaled `ℓ`-th iterate. -/
theorem finVal_prefix_greedy_add_iterBetaMap (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    x = β.finVal (List.ofFn fun i : Fin ℓ ↦ β.greedy x i) +
      β.iterBetaMap ℓ x / β.partialProd ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [finVal_ofFn_eq_sum_range, Finset.sum_range_succ, ← finVal_ofFn_eq_sum_range, add_assoc]
    conv_lhs => rw [ih]
    congr 1
    have hrem : β.iterBetaMap (ℓ + 1) x = β ℓ * β.iterBetaMap ℓ x - (β.greedy x ℓ : ℝ) :=
      β.greedyRemainder_eq_sub hx ℓ
    rw [hrem, partialProd_succ]
    have hp : β.partialProd ℓ ≠ 0 := β.partialProd_ne_zero ℓ
    have hb : β ℓ ≠ 0 := β.ne_zero ℓ
    field_simp [hp, hb]
    ring

/-- Decomposition of `x ≥ 0` into the first `ℓ + 1` greedy terms and
`r_ℓ(x) / ∏_{i=0}^ℓ β_i`. -/
theorem finVal_prefix_greedy_add_remainder (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (ℓ : ℕ) :
    x = β.finVal (List.ofFn fun i : Fin (ℓ + 1) ↦ β.greedy x i) +
      β.greedyRemainder x ℓ / β.partialProd (ℓ + 1) :=
  β.finVal_prefix_greedy_add_iterBetaMap hx (ℓ + 1)

/-- For `x ≥ 0`, a digit `d` keeps the `(ℓ + 1)`-st prefix sum `≤ x` iff `d ≤ ε_ℓ(x)`. -/
theorem greedy_le_iff_prefix_add_le (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (ℓ d : ℕ) :
    (∑ i ∈ range ℓ, (β.greedy x i : ℝ) / β.partialProd (i + 1)) +
        (d : ℝ) / β.partialProd (ℓ + 1) ≤ x ↔
      d ≤ β.greedy x ℓ := by
  have hx' := β.finVal_prefix_greedy_add_iterBetaMap hx ℓ
  rw [finVal_ofFn_eq_sum_range] at hx'
  have hmul : (d : ℝ) / β.partialProd (ℓ + 1) ≤ β.iterBetaMap ℓ x / β.partialProd ℓ ↔
      (d : ℝ) ≤ β ℓ * β.iterBetaMap ℓ x := by
    rw [partialProd_succ, div_le_div_iff₀ (mul_pos (β.partialProd_pos ℓ) (β.pos ℓ))
      (β.partialProd_pos ℓ)]
    have hp : 0 < β.partialProd ℓ := β.partialProd_pos ℓ
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have hfloor : (d : ℝ) ≤ β ℓ * β.iterBetaMap ℓ x ↔ d ≤ β.greedy x ℓ := by
    rw [greedy_apply]
    exact (Nat.le_floor_iff (mul_nonneg (β.nonneg ℓ) (β.iterBetaMap_nonneg hx ℓ))).symm
  rw [← hfloor, ← hmul]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- Greediness property: for `x ∈ [0, 1]`, `ε_ℓ(x)` is the largest digit in `{0, ..., ⌊β_ℓ⌋}`
such that `∑_{n=0}^ℓ ε_n(x) / ∏_{i=0}^n β_i ≤ x`. -/
theorem greedy_maximal_digit (β : CantorRealBase) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (ℓ : ℕ) :
    (β.greedy x ℓ ≤ Nat.floor (β ℓ) ∧
      β.finVal (List.ofFn fun i : Fin ℓ ↦ β.greedy x i) +
        (β.greedy x ℓ : ℝ) / β.partialProd (ℓ + 1) ≤ x) ∧
    ∀ d : ℕ, d ≤ Nat.floor (β ℓ) →
      β.finVal (List.ofFn fun i : Fin ℓ ↦ β.greedy x i) +
        (d : ℝ) / β.partialProd (ℓ + 1) ≤ x → d ≤ β.greedy x ℓ := by
  refine ⟨⟨β.greedy_le_floor hx.2 ℓ, ?_⟩, fun d _ hd ↦ ?_⟩
  · rw [finVal_ofFn_eq_sum_range]
    exact (β.greedy_le_iff_prefix_add_le hx.1 ℓ (β.greedy x ℓ)).2 le_rfl
  · rw [finVal_ofFn_eq_sum_range] at hd
    exact (β.greedy_le_iff_prefix_add_le hx.1 ℓ d).1 hd

/-- For every `x ≥ 0`, `β.greedy x` is a `β`-representation of `x`. -/
theorem isRep_greedy (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) : β.IsRep (β.greedy x) x := by
  rw [isRep_iff, hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    div_nonneg (Nat.cast_nonneg _) (β.partialProd_pos (n + 1)).le]
  have hlow : Tendsto (fun N : ℕ ↦ x - (β.partialProd N)⁻¹) atTop (𝓝 x) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub β.tendsto_inv_partialProd_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.2 ⟨1, fun N hN ↦ ?_⟩
    obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hrem := β.finVal_prefix_greedy_add_remainder hx ℓ
    rw [finVal_ofFn_eq_sum_range] at hrem
    have hlt : β.greedyRemainder x ℓ / β.partialProd (ℓ + 1) < (β.partialProd (ℓ + 1))⁻¹ := by
      rw [inv_eq_one_div]
      exact div_lt_div_of_pos_right (β.greedyRemainder_lt_one x ℓ) (β.partialProd_pos (ℓ + 1))
    linarith
  · exact Eventually.of_forall fun N ↦ by
      have hrem := β.finVal_prefix_greedy_add_iterBetaMap hx N
      rw [finVal_ofFn_eq_sum_range] at hrem
      have hnn : 0 ≤ β.iterBetaMap N x / β.partialProd N :=
        div_nonneg (β.iterBetaMap_nonneg hx N) (β.partialProd_pos N).le
      linarith

/-- For every `x ≥ 0`, `β.val (β.greedy x) = x`. -/
theorem val_greedy (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) : β.val (β.greedy x) = x :=
  (β.isRep_greedy hx).val_eq

/-- Formula for `greedy` in a constant real base `const b hb`. -/
theorem greedy_const (b : ℝ) (hb : 1 < b) (x : ℝ) (n : ℕ) :
    (const b hb).greedy x n = Nat.floor (b * (Dynamics.betaMap b)^[n] x) := by
  rw [greedy_apply, const_apply, iterBetaMap_const]

/-- The set `D_β = {d_β(x) | x ∈ [0, 1)}` of all greedy `β`-expansions of real numbers in
`[0, 1)`. -/
def greedyExpansions (β : CantorRealBase) : Set (ℕ → ℕ) :=
  {β.greedy x | x ∈ Set.Ico (0 : ℝ) 1}

/-- Definitional expansion of `greedyExpansions`. -/
theorem greedyExpansions_def (β : CantorRealBase) :
    β.greedyExpansions = {β.greedy x | x ∈ Set.Ico (0 : ℝ) 1} := by rfl

/-- Membership characterization for `greedyExpansions`. -/
@[simp, grind =]
theorem mem_greedyExpansions_iff_exists {β : CantorRealBase} {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔ ∃ x ∈ Set.Ico (0 : ℝ) 1, β.greedy x = a := Iff.rfl

/-- `β.greedy 0` is the all-zero word `0^ω`. -/
theorem greedy_zero_val (β : CantorRealBase) : β.greedy 0 = fun _ ↦ 0 := by
  ext n
  rw [greedy_apply, iterBetaMap_zero_right, mul_zero, Nat.floor_zero]

/-- The all-zero word `0^ω` belongs to `β.greedyExpansions`. -/
theorem zero_word_mem_greedyExpansions (β : CantorRealBase) :
    (fun _ ↦ 0) ∈ β.greedyExpansions :=
  ⟨0, ⟨le_rfl, zero_lt_one⟩, β.greedy_zero_val⟩

/-- Example (Section 3): if `β n` is a natural number `k`, then `(β.shift n).greedy 1 = k 0^ω`. -/
theorem shift_greedy_one_of_eq_natCast {β : CantorRealBase} {n k : ℕ} (h : β n = k) :
    (β.shift n).greedy 1 = padZero [k] := by
  have hr0 : (β.shift n).greedyRemainder 1 0 = 0 := by
    rw [greedyRemainder_zero, Dynamics.betaMap_apply, shift_apply, add_zero, h, mul_one,
      Int.fract_natCast]
  have hr : ∀ m : ℕ, (β.shift n).iterBetaMap (m + 1) 1 = 0 := fun m ↦ by
    induction m with
    | zero => exact hr0
    | succ m ih => rw [iterBetaMap_succ, ih, Dynamics.betaMap_zero]
  ext m
  cases m with
  | zero => simp [shift_apply, h]
  | succ m =>
    rw [greedy_apply, hr m, mul_zero, Nat.floor_zero, padZero_apply_of_le (by simp)]

/-! ### Shifting, Lemma `lem:Greedy`, Proposition `prop:ShiftedGreedy`, and `cor:ShiftedGreedy` -/

/-- Shifting `β.greedy x` by `n` steps yields `(β.shift n).greedy (β.iterBetaMap n x)`. -/
theorem shift_greedy_eq (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    SymbolicDynamics.FullShift.shift n (β.greedy x) =
      (β.shift n).greedy (β.iterBetaMap n x) := by
  ext k
  simp only [SymbolicDynamics.FullShift.shift_apply, greedy_apply, shift_apply,
    ← β.iterBetaMap_add n k x]

/-- Shifting `β.greedy x` by `n + 1` yields `(β.shift (n + 1)).greedy (β.greedyRemainder x n)`. -/
theorem shift_succ_greedy_eq (β : CantorRealBase) (x : ℝ) (n : ℕ) :
    SymbolicDynamics.FullShift.shift (n + 1) (β.greedy x) =
      (β.shift (n + 1)).greedy (β.greedyRemainder x n) :=
  β.shift_greedy_eq x (n + 1)

/-- For `x ∈ [0, 1)`, every shift `σ^n(d_β(x))` belongs to `D_{β^(n)}`. -/
theorem greedy_shift_iterBetaMap_mem (β : CantorRealBase) {x : ℝ}
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (n : ℕ) :
    SymbolicDynamics.FullShift.shift n (β.greedy x) ∈ (β.shift n).greedyExpansions :=
  ⟨β.iterBetaMap n x, β.iterBetaMap_mem_Ico hx n, (β.shift_greedy_eq x n).symm⟩

/-- For `x ≥ 0`, every positive shift `σ^(n+1)(d_β(x))` belongs to `D_{β^(n+1)}`. -/
theorem shift_succ_greedy_mem (β : CantorRealBase) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    SymbolicDynamics.FullShift.shift (n + 1) (β.greedy x) ∈
      (β.shift (n + 1)).greedyExpansions :=
  ⟨β.greedyRemainder x n, β.greedyRemainder_mem_Ico hx n, (β.shift_succ_greedy_eq x n).symm⟩

/-- Relation between `(β.shift (ℓ + 1)).val (shift (ℓ + 1) a)` and the `ℓ`-tail series of `a`. -/
theorem shift_succ_val_eq_partialProd_mul_tail (β : CantorRealBase) (a : ℕ → ℕ) (ℓ : ℕ) :
    (β.shift (ℓ + 1)).val (SymbolicDynamics.FullShift.shift (ℓ + 1) a) =
      β.partialProd (ℓ + 1) *
        ∑' n : ℕ, (a (n + ℓ + 1) : ℝ) / β.partialProd (n + ℓ + 2) := by
  rw [val_def, realVal_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [SymbolicDynamics.FullShift.shift_apply]
  have hprod : β.partialProd (n + ℓ + 2) =
      β.partialProd (ℓ + 1) * (β.shift (ℓ + 1)).partialProd (n + 1) := by
    have := β.partialProd_add (ℓ + 1) (n + 1)
    rwa [show ℓ + 1 + (n + 1) = n + ℓ + 2 by omega] at this
  rw [show ℓ + 1 + n = n + ℓ + 1 by omega, hprod]
  have hp1 : β.partialProd (ℓ + 1) ≠ 0 := β.partialProd_ne_zero (ℓ + 1)
  have hp2 : (β.shift (ℓ + 1)).partialProd (n + 1) ≠ 0 :=
    (β.shift (ℓ + 1)).partialProd_ne_zero (n + 1)
  field_simp [hp1, hp2]

/-- Lemma `lem:Greedy`: for `x ∈ [0, 1]`, `a = d_β(x)` iff `val_β(a) = x` and every tail sum
`∑_{n=ℓ+1}^∞ a_n / ∏_{i=0}^n β_i` is strictly less than `(∏_{i=0}^ℓ β_i)⁻¹`. -/
theorem greedy_iff_isRep_and_tail_lt (β : CantorRealBase) (a : ℕ → ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    a = β.greedy x ↔
      β.IsRep a x ∧
        ∀ ℓ : ℕ,
          (∑' n : ℕ, (a (n + ℓ + 1) : ℝ) / β.partialProd (n + ℓ + 2)) <
            (β.partialProd (ℓ + 1))⁻¹ := by
  constructor
  · rintro rfl
    have hrep := β.isRep_greedy hx.1
    refine ⟨hrep, fun ℓ ↦ ?_⟩
    have hsum : x =
        (∑ i ∈ range (ℓ + 1), (β.greedy x i : ℝ) / β.partialProd (i + 1)) +
          ∑' n : ℕ, (β.greedy x (n + ℓ + 1) : ℝ) / β.partialProd (n + ℓ + 2) := by
      have hs := hrep.summable.sum_add_tsum_nat_add (ℓ + 1)
      rw [HasSum.tsum_eq ((isRep_iff _ _ _).1 hrep)] at hs
      exact hs.symm
    have hrem := β.finVal_prefix_greedy_add_remainder hx.1 ℓ
    rw [finVal_ofFn_eq_sum_range] at hrem
    have heq : ∑' n : ℕ, (β.greedy x (n + ℓ + 1) : ℝ) / β.partialProd (n + ℓ + 2) =
        β.greedyRemainder x ℓ / β.partialProd (ℓ + 1) := by linarith
    rw [heq, inv_eq_one_div]
    exact div_lt_div_of_pos_right (β.greedyRemainder_lt_one x ℓ) (β.partialProd_pos (ℓ + 1))
  · rintro ⟨ha, htail⟩
    have hdigit : ∀ m : ℕ, a m = β.greedy x m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        have hpref_eq : β.finVal (List.ofFn fun i : Fin m ↦ a i) =
            β.finVal (List.ofFn fun i : Fin m ↦ β.greedy x i) := by
          simp only [finVal_ofFn_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [ih i (Finset.mem_range.1 hi)]
        have hx_iter := β.finVal_prefix_greedy_add_iterBetaMap hx.1 m
        rw [← hpref_eq] at hx_iter
        have hle_x : β.finVal (List.ofFn fun i : Fin (m + 1) ↦ a i) ≤ x :=
          β.finVal_le_val_of_isRep ha (m + 1)
        have hsplit : β.finVal (List.ofFn fun i : Fin (m + 1) ↦ a i) =
            β.finVal (List.ofFn fun i : Fin m ↦ a i) +
              (a m : ℝ) / β.partialProd (m + 1) := by
          simp only [finVal_ofFn_eq_sum_range, Finset.sum_range_succ]
        have hlow : (a m : ℝ) ≤ β m * β.iterBetaMap m x := by
          have hdiv : (a m : ℝ) / β.partialProd (m + 1) ≤ β.iterBetaMap m x / β.partialProd m := by
            linarith
          rw [partialProd_succ, div_le_div_iff₀ (mul_pos (β.partialProd_pos m) (β.pos m))
            (β.partialProd_pos m)] at hdiv
          have hp : 0 < β.partialProd m := β.partialProd_pos m
          nlinarith
        have htail_eq : x - β.finVal (List.ofFn fun i : Fin (m + 1) ↦ a i) =
            ∑' n : ℕ, (a (n + m + 1) : ℝ) / β.partialProd (n + m + 2) := by
          have hs := ha.summable.sum_add_tsum_nat_add (m + 1)
          rw [HasSum.tsum_eq ((isRep_iff _ _ _).1 ha), ← finVal_ofFn_eq_sum_range] at hs
          linarith [show (∑' i : ℕ, (a (i + (m + 1)) : ℝ) / β.partialProd (i + (m + 1) + 1)) =
            ∑' n : ℕ, (a (n + m + 1) : ℝ) / β.partialProd (n + m + 2) from
              tsum_congr fun n ↦ by rw [show n + (m + 1) = n + m + 1 by omega,
                show n + m + 1 + 1 = n + m + 2 by omega]]
        have hlt_inv : β.iterBetaMap m x / β.partialProd m -
            (a m : ℝ) / β.partialProd (m + 1) < (β.partialProd (m + 1))⁻¹ := by
          linarith [hx_iter, hsplit, htail_eq, htail m]
        have hhigh : β m * β.iterBetaMap m x < (a m : ℝ) + 1 := by
          have hmul := mul_lt_mul_of_pos_left hlt_inv (β.partialProd_pos (m + 1))
          rw [mul_inv_cancel₀ (β.partialProd_ne_zero (m + 1)), mul_sub,
            mul_div_cancel₀ _ (β.partialProd_ne_zero (m + 1)), partialProd_succ,
            mul_comm (β.partialProd m) (β m), mul_assoc,
            mul_div_cancel₀ _ (β.partialProd_ne_zero m)] at hmul
          linarith
        rw [greedy_apply]
        exact ((Nat.floor_eq_iff (mul_nonneg (β.nonneg m) (β.iterBetaMap_nonneg hx.1 m))).2
          ⟨hlow, hhigh⟩).symm
    exact funext hdigit

/-- Shifted-value formulation of Lemma `lem:Greedy`. -/
theorem greedy_iff_isRep_and_shift_val_lt_one (β : CantorRealBase) (a : ℕ → ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    a = β.greedy x ↔
      β.IsRep a x ∧
        ∀ ℓ : ℕ,
          (β.shift (ℓ + 1)).val (SymbolicDynamics.FullShift.shift (ℓ + 1) a) < 1 := by
  rw [β.greedy_iff_isRep_and_tail_lt a hx]
  refine and_congr_right fun _ ↦ forall_congr' fun ℓ ↦ ?_
  rw [β.shift_succ_val_eq_partialProd_mul_tail a ℓ, inv_eq_one_div,
    lt_div_iff₀ (β.partialProd_pos (ℓ + 1)), mul_comm]

/-- Proposition `prop:ShiftedGreedy`: for a `β`-representation `a` of `x ∈ [0, 1]`, the four
conditions for `a` to be the greedy `β`-expansion `d_β(x)` are equivalent. -/
theorem greedy_tfae (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : β.IsRep a x) :
    List.TFAE
      [a = β.greedy x,
       ∀ n : ℕ, 1 ≤ n → (β.shift n).val (SymbolicDynamics.FullShift.shift n a) < 1,
       SymbolicDynamics.FullShift.shift 1 a ∈ (β.shift 1).greedyExpansions,
       ∀ n : ℕ, 1 ≤ n →
         SymbolicDynamics.FullShift.shift n a ∈ (β.shift n).greedyExpansions] := by
  tfae_have 1 → 4 := by
    rintro rfl n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact β.shift_succ_greedy_mem hx.1 k
  tfae_have 4 → 3 := fun h ↦ h 1 le_rfl
  tfae_have 3 → 2 := by
    rintro ⟨y, hy, hy_eq⟩ n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    cases k with
    | zero =>
      rw [← hy_eq, (β.shift 1).val_greedy hy.1]
      exact hy.2
    | succ k =>
      have hsh : SymbolicDynamics.FullShift.shift (k + 2) a =
          SymbolicDynamics.FullShift.shift (k + 1) ((β.shift 1).greedy y) := by
        rw [hy_eq, ← SymbolicDynamics.FullShift.shift_add 1 (k + 1) a, Nat.add_comm 1 (k + 1)]
      have hshb : β.shift (k + 2) = (β.shift 1).shift (k + 1) := by
        rw [shift_shift, Nat.add_comm 1 (k + 1)]
      change (β.shift (k + 2)).val (SymbolicDynamics.FullShift.shift (k + 2) a) < 1
      rw [hshb, hsh]
      exact (((β.shift 1).greedy_iff_isRep_and_shift_val_lt_one ((β.shift 1).greedy y)
        ⟨hy.1, hy.2.le⟩).1 rfl).2 k
  tfae_have 2 → 1 := fun h ↦
    (β.greedy_iff_isRep_and_shift_val_lt_one a hx).2 ⟨ha, fun ℓ ↦ h (ℓ + 1) (by omega)⟩
  tfae_finish

/-- Characterization of `a = β.greedy x` via shifted values `< 1` for `n ≥ 1`. -/
theorem greedy_eq_iff_forall_shift_val_lt_one (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : β.IsRep a x) :
    a = β.greedy x ↔
      ∀ n : ℕ, 1 ≤ n → (β.shift n).val (SymbolicDynamics.FullShift.shift n a) < 1 :=
  (β.greedy_tfae hx ha).out 1 2

/-- Characterization of `a = β.greedy x` via `σ(a) ∈ D_{β^(1)}`. -/
theorem greedy_eq_iff_shift_one_mem (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : β.IsRep a x) :
    a = β.greedy x ↔ SymbolicDynamics.FullShift.shift 1 a ∈ (β.shift 1).greedyExpansions :=
  (β.greedy_tfae hx ha).out 1 3

/-- Extended-real version of `greedy_eq_iff_forall_shift_val_lt_one`. -/
theorem greedy_eq_iff_forall_shift_ennrealVal_lt_one (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (ha : β.IsRep a x) :
    a = β.greedy x ↔
      ∀ n : ℕ, 1 ≤ n → (β.shift n).ennrealVal (SymbolicDynamics.FullShift.shift n a) < 1 := by
  rw [β.greedy_eq_iff_forall_shift_val_lt_one hx ha]
  refine forall₂_congr fun n _ ↦ ?_
  have hrep : (β.shift n).IsRep (SymbolicDynamics.FullShift.shift n a)
      ((β.shift n).val (SymbolicDynamics.FullShift.shift n a)) := by
    have hsh := β.isRep_shift_of_isRep ha n
    rwa [← hsh.val_eq] at hsh
  rw [hrep.ennrealVal_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]

/-- Corollary `cor:ShiftedGreedy` (`ennrealVal` form): `a ∈ D_β` iff for every `n : ℕ`,
the series `val_{β^(n)}(σ^n(a))` converges to a value strictly less than `1`. -/
theorem mem_greedyExpansions_iff (β : CantorRealBase) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∀ n : ℕ, (β.shift n).ennrealVal (SymbolicDynamics.FullShift.shift n a) < 1 := by
  constructor
  · rintro ⟨x, hx, rfl⟩ n
    have hmem := β.greedy_shift_iterBetaMap_mem hx n
    obtain ⟨y, hy, hy_eq⟩ := hmem
    rw [← hy_eq]
    exact ennrealVal_lt_one_iff.2 ⟨y, hy.2, (β.shift n).isRep_greedy hy.1⟩
  · intro h
    obtain ⟨x, hx1, hxrep⟩ := ennrealVal_lt_one_iff.1 (by simpa using h 0)
    have hx : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hxrep.nonneg, hx1⟩
    refine ⟨x, hx, ?_⟩
    exact ((β.greedy_eq_iff_forall_shift_ennrealVal_lt_one ⟨hx.1, hx.2.le⟩ hxrep).2
      fun n _ ↦ h n).symm

/-- Corollary `cor:ShiftedGreedy` (`IsRep` form): `a ∈ D_β` iff for every `n : ℕ`,
`σ^n(a)` is a `β^(n)`-representation of some real number strictly less than `1`. -/
theorem mem_greedyExpansions_iff_exists_isRep (β : CantorRealBase) {a : ℕ → ℕ} :
    a ∈ β.greedyExpansions ↔
      ∀ n : ℕ, ∃ y < 1, (β.shift n).IsRep (SymbolicDynamics.FullShift.shift n a) y := by
  simp only [mem_greedyExpansions_iff, ennrealVal_lt_one_iff]

/-- If `a ∈ D_β`, then `σ^k(a) ∈ D_{β^(k)}` for all `k : ℕ`. -/
theorem shift_mem_greedyExpansions_of_mem {β : CantorRealBase} {a : ℕ → ℕ}
    (ha : a ∈ β.greedyExpansions) (k : ℕ) :
    SymbolicDynamics.FullShift.shift k a ∈ (β.shift k).greedyExpansions := by
  rw [mem_greedyExpansions_iff] at ha ⊢
  intro m
  rw [shift_shift, ← SymbolicDynamics.FullShift.shift_add k m a]
  exact ha (k + m)

private lemma finVal_replicate_zero (β : CantorRealBase) (n : ℕ) :
    β.finVal (List.replicate n 0) = 0 := by
  rw [finVal_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp

/-- Prepending `0^n` to any word in `D_{β^(n)}` produces a word in `D_β`. -/
theorem prepend_zeros_mem_greedyExpansions {β : CantorRealBase} {a : ℕ → ℕ} {n : ℕ}
    (ha : a ∈ (β.shift n).greedyExpansions) :
    PiNat.prependWord (List.replicate n 0) a ∈ β.greedyExpansions := by
  rw [mem_greedyExpansions_iff] at ha ⊢
  intro m
  rcases le_or_gt n m with hnm | hmn
  · have hsh : SymbolicDynamics.FullShift.shift m (PiNat.prependWord (List.replicate n 0) a) =
        SymbolicDynamics.FullShift.shift (m - n) a := by
      ext j
      rw [SymbolicDynamics.FullShift.shift_apply, SymbolicDynamics.FullShift.shift_apply,
        PiNat.prependWord_apply_of_le (by simp; omega)]
      congr 1; simp; omega
    rw [hsh]
    rw [show β.shift m = (β.shift n).shift (m - n) by rw [shift_shift, Nat.add_sub_cancel' hnm]]
    exact ha (m - n)
  · have hsh : SymbolicDynamics.FullShift.shift m (PiNat.prependWord (List.replicate n 0) a) =
        PiNat.prependWord (List.replicate (n - m) 0) a := by
      ext j
      rw [SymbolicDynamics.FullShift.shift_apply]
      rcases lt_or_ge j (n - m) with hj | hj
      · rw [PiNat.prependWord_apply_of_lt (by simp; omega),
          PiNat.prependWord_apply_of_lt (by simp; omega), List.getElem_replicate,
          List.getElem_replicate]
      · rw [PiNat.prependWord_apply_of_le (by simp; omega),
          PiNat.prependWord_apply_of_le (by simp; omega)]
        simp only [List.length_replicate]
        congr 1; omega
    obtain ⟨y, hy, hyrep⟩ := ennrealVal_lt_one_iff.1 (by simpa using ha 0)
    have hshift : (β.shift m).shift (n - m) = β.shift n := by
      rw [shift_shift, Nat.add_sub_cancel' hmn.le]
    have hrep_pre : (β.shift m).IsRep (PiNat.prependWord (List.replicate (n - m) 0) a)
        (y / (β.shift m).partialProd (n - m)) := by
      have h := (β.shift m).isRep_prependWord (List.replicate (n - m) 0) a y
      rw [(β.shift m).finVal_replicate_zero (n - m), zero_add,
        List.length_replicate, hshift] at h
      exact h.2 hyrep
    rw [hsh]
    refine ennrealVal_lt_one_iff.2 ⟨y / (β.shift m).partialProd (n - m), ?_, hrep_pre⟩
    exact (div_lt_one ((β.shift m).partialProd_pos (n - m))).2
      (hy.trans_le ((β.shift m).partialProd_ge_one (n - m)))

/-! ### Lexicographic maximality, monotonicity, and base comparison -/

/-- Proposition `pro:GreedyLexGreatest`: for any `x` with a `β`-representation `a` (in particular
`x ∈ [0, 1]`), `d_β(x)` is lexicographically maximal among all `β`-representations of `x`. -/
theorem toLex_le_greedy_of_isRep (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (ha : β.IsRep a x) :
    toLex a ≤ toLex (β.greedy x) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ℓ, hpre, hlt_ℓ⟩ := toLex_lt_iff.1 hlt
  have hpref_eq : ∑ i ∈ range ℓ, (β.greedy x i : ℝ) / β.partialProd (i + 1) =
      ∑ i ∈ range ℓ, (a i : ℝ) / β.partialProd (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
  have hle_x : ∑ i ∈ range (ℓ + 1), (a i : ℝ) / β.partialProd (i + 1) ≤ x := by
    rw [← finVal_ofFn_eq_sum_range]
    exact β.finVal_le_val_of_isRep ha (ℓ + 1)
  rw [Finset.sum_range_succ] at hle_x
  have hrem := β.finVal_prefix_greedy_add_remainder ha.nonneg ℓ
  rw [finVal_ofFn_eq_sum_range, Finset.sum_range_succ] at hrem
  have hsucc : (β.greedy x ℓ : ℝ) / β.partialProd (ℓ + 1) + 1 / β.partialProd (ℓ + 1) ≤
      (a ℓ : ℝ) / β.partialProd (ℓ + 1) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (β.partialProd_pos (ℓ + 1)).le
    exact_mod_cast (Nat.succ_le_of_lt hlt_ℓ)
  have hrem_ge : 1 / β.partialProd (ℓ + 1) ≤ β.greedyRemainder x ℓ / β.partialProd (ℓ + 1) := by
    linarith [hle_x, hrem, hpref_eq, hsucc]
  have hlt1 := β.greedyRemainder_lt_one x ℓ
  have hle1 : (1 : ℝ) ≤ β.greedyRemainder x ℓ :=
    (div_le_div_iff_of_pos_right (β.partialProd_pos (ℓ + 1))).1 hrem_ge
  linarith

/-- Proposition `pro:Increasing`: on `[0, 1]`, `d_β` strictly preserves and reflects order:
`x < y ↔ d_β(x) <_{lex} d_β(y)`. -/
theorem lt_iff_toLex_greedy_lt (β : CantorRealBase) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x < y ↔ toLex (β.greedy x) < toLex (β.greedy y) := by
  have h_imp : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v →
      toLex (β.greedy u) < toLex (β.greedy v) → u < v := by
    intro u v hu0 hv0 hlt
    obtain ⟨ℓ, hpre, hlt_ℓ⟩ := toLex_lt_iff.1 hlt
    have hpref_eq : ∑ i ∈ range ℓ, (β.greedy u i : ℝ) / β.partialProd (i + 1) =
        ∑ i ∈ range ℓ, (β.greedy v i : ℝ) / β.partialProd (i + 1) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
    have hu := β.finVal_prefix_greedy_add_remainder hu0 ℓ
    rw [finVal_ofFn_eq_sum_range, Finset.sum_range_succ] at hu
    have hv_le : ∑ i ∈ range (ℓ + 1), (β.greedy v i : ℝ) / β.partialProd (i + 1) ≤ v := by
      rw [← finVal_ofFn_eq_sum_range]
      exact β.finVal_le_val_of_isRep (β.isRep_greedy hv0) (ℓ + 1)
    rw [Finset.sum_range_succ] at hv_le
    have hrem_lt : β.greedyRemainder u ℓ / β.partialProd (ℓ + 1) <
        1 / β.partialProd (ℓ + 1) :=
      div_lt_div_of_pos_right (β.greedyRemainder_lt_one u ℓ) (β.partialProd_pos (ℓ + 1))
    have hsucc_le : (β.greedy u ℓ : ℝ) / β.partialProd (ℓ + 1) + 1 / β.partialProd (ℓ + 1) ≤
        (β.greedy v ℓ : ℝ) / β.partialProd (ℓ + 1) := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (β.partialProd_pos (ℓ + 1)).le
      exact_mod_cast (Nat.succ_le_of_lt hlt_ℓ)
    linarith [hu, hpref_eq, hv_le, hrem_lt, hsucc_le]
  refine ⟨fun hxy ↦ ?_, h_imp hx.1 hy.1⟩
  rcases lt_or_ge (toLex (β.greedy x)) (toLex (β.greedy y)) with hlt | hge
  · exact hlt
  · exfalso
    rcases lt_or_eq_of_le hge with hgt | heq
    · exact hxy.not_gt (h_imp hy.1 hx.1 hgt)
    · have hval : x = y := by
        rw [← β.val_greedy hx.1, ← β.val_greedy hy.1, toLex_inj.1 heq]
      exact hxy.ne hval

/-- Non-strict monotonicity of `d_β` on `[0, 1]`. -/
theorem le_iff_toLex_greedy_le (β : CantorRealBase) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    x ≤ y ↔ toLex (β.greedy x) ≤ toLex (β.greedy y) :=
  le_iff_le_iff_lt_iff_lt.2 (β.lt_iff_toLex_greedy_lt hy hx)

/-- `β.greedy` is injective on `[0, 1]`. -/
theorem greedy_injOn (β : CantorRealBase) : Set.InjOn β.greedy (Set.Icc (0 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← β.val_greedy hx.1, hxy, β.val_greedy hy.1]

/-- Corollary `cor:DB1LexGreatest` (`IsRep` form): `d_β(1)` is lexicographically maximal among
all `β`-representations of real numbers `x ≤ 1`. -/
theorem toLex_le_greedy_one_of_isRep (β : CantorRealBase) {a : ℕ → ℕ} {x : ℝ}
    (hx : x ≤ 1) (ha : β.IsRep a x) :
    toLex a ≤ toLex (β.greedy 1) := by
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨ha.nonneg, hx⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  exact (β.toLex_le_greedy_of_isRep ha).trans ((β.le_iff_toLex_greedy_le hx_mem h1_mem).1 hx)

/-- Corollary `cor:DB1LexGreatest` (`ennrealVal` form): if `β.ennrealVal a ≤ 1`, then
`toLex a ≤ toLex (β.greedy 1)`. -/
theorem toLex_le_greedy_one_of_ennrealVal_le_one (β : CantorRealBase) {a : ℕ → ℕ}
    (ha : β.ennrealVal a ≤ 1) :
    toLex a ≤ toLex (β.greedy 1) := by
  obtain ⟨x, hx1, hxrep⟩ := ennrealVal_le_one_iff.1 ha
  exact β.toLex_le_greedy_one_of_isRep hx1 hxrep

/-- Proposition (Section 3): if `∏_{i=0}^n α_i ≤ ∏_{i=0}^n β_i` for all `n`, then
`d_α(x) ≤_{lex} d_β(x)` for all `x ∈ [0, 1]`. -/
theorem toLex_greedy_le_of_partialProd_le {α β : CantorRealBase}
    (h : ∀ n : ℕ, α.partialProd (n + 1) ≤ β.partialProd (n + 1))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    toLex (α.greedy x) ≤ toLex (β.greedy x) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ℓ, hpre, hlt_ℓ⟩ := toLex_lt_iff.1 hlt
  have hx_β := β.finVal_prefix_greedy_add_remainder hx.1 ℓ
  rw [finVal_ofFn_eq_sum_range, Finset.sum_range_succ] at hx_β
  have hsum_pre : ∑ i ∈ range ℓ, (β.greedy x i : ℝ) / β.partialProd (i + 1) =
      ∑ i ∈ range ℓ, (α.greedy x i : ℝ) / β.partialProd (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.1 hi)]
  have hlt_last : (β.greedy x ℓ : ℝ) / β.partialProd (ℓ + 1) +
        β.greedyRemainder x ℓ / β.partialProd (ℓ + 1) <
      (α.greedy x ℓ : ℝ) / β.partialProd (ℓ + 1) := by
    rw [← add_div]
    refine div_lt_div_of_pos_right ?_ (β.partialProd_pos (ℓ + 1))
    have hsucc : (β.greedy x ℓ : ℝ) + 1 ≤ (α.greedy x ℓ : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hlt_ℓ)
    linarith [β.greedyRemainder_lt_one x ℓ]
  have hstep1 : x < ∑ i ∈ range (ℓ + 1), (α.greedy x i : ℝ) / β.partialProd (i + 1) := by
    rw [Finset.sum_range_succ]
    linarith
  have hstep2 : ∑ i ∈ range (ℓ + 1), (α.greedy x i : ℝ) / β.partialProd (i + 1) ≤
      ∑ i ∈ range (ℓ + 1), (α.greedy x i : ℝ) / α.partialProd (i + 1) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (α.partialProd_pos (i + 1)) (h i)
  have hstep3 : ∑ i ∈ range (ℓ + 1), (α.greedy x i : ℝ) / α.partialProd (i + 1) ≤ x := by
    rw [← finVal_ofFn_eq_sum_range]
    exact α.finVal_le_val_of_isRep (α.isRep_greedy hx.1) (ℓ + 1)
  linarith

/-- Corollary (Section 3): if `α_n ≤ β_n` for all `n`, then `d_α(x) ≤_{lex} d_β(x)` for all
`x ∈ [0, 1]`. -/
theorem toLex_greedy_le_of_le {α β : CantorRealBase} (h : ∀ n : ℕ, α n ≤ β n)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    toLex (α.greedy x) ≤ toLex (β.greedy x) := by
  refine toLex_greedy_le_of_partialProd_le (fun n ↦ ?_) hx
  simpa only [partialProd_def] using
    Finset.prod_le_prod₀ (fun i _ ↦ α.nonneg i) fun i _ ↦ h i

private lemma even_odd_periodic (a b : ℝ) :
    ∀ n : ℕ, (if (n + 2) % 2 = 0 then a else b) = if n % 2 = 0 then a else b := fun n ↦ by
  simp

/-- Example (Section 3): `d_α(1) <_{lex} d_β(1)` does not imply `∏_{i=0}^n α_i ≤ ∏_{i=0}^n β_i`
or `α ≤_{lex} β`, witnessed by `α = (2 + √3, 2)^ω` and `β = (2 + √2, 5)^ω`. -/
theorem exists_greedy_one_lt_not_partialProd_le :
    ∃ α β : CantorRealBase,
      toLex (α.greedy 1) < toLex (β.greedy 1) ∧ β.partialProd 1 < α.partialProd 1 := by
  have hs3_gt : 1 < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs2_gt : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hs2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  let α := ofPeriodic (fun n ↦ if n % 2 = 0 then 2 + Real.sqrt 3 else 2) 2 Nat.zero_lt_two
    (fun n ↦ by split_ifs <;> linarith) (even_odd_periodic (2 + Real.sqrt 3) 2)
  let β := ofPeriodic (fun n ↦ if n % 2 = 0 then 2 + Real.sqrt 2 else 5) 2 Nat.zero_lt_two
    (fun n ↦ by split_ifs <;> linarith) (even_odd_periodic (2 + Real.sqrt 2) 5)
  have hα0 : α.greedy 1 0 = 3 := by
    rw [greedy_zero, ofPeriodic_apply]
    simp only [Nat.zero_mod, ↓reduceIte, mul_one]
    exact (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hβ0 : β.greedy 1 0 = 3 := by
    rw [greedy_zero, ofPeriodic_apply]
    simp only [Nat.zero_mod, ↓reduceIte, mul_one]
    exact (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hrα0 : α.greedyRemainder 1 0 = Real.sqrt 3 - 1 := by
    rw [greedyRemainder_zero, Dynamics.betaMap_apply, ofPeriodic_apply]
    simp only [Nat.zero_mod, ↓reduceIte, mul_one]
    exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, 3, by norm_num; ring⟩
  have hrβ0 : β.greedyRemainder 1 0 = Real.sqrt 2 - 1 := by
    rw [greedyRemainder_zero, Dynamics.betaMap_apply, ofPeriodic_apply]
    simp only [Nat.zero_mod, ↓reduceIte, mul_one]
    exact Int.fract_eq_iff.2 ⟨by linarith, by linarith, 3, by norm_num; ring⟩
  have hα1 : α.greedy 1 1 = 1 := by
    rw [greedy_succ, hrα0, ofPeriodic_apply]
    have hmod : (0 + 1 : ℕ) % 2 = 1 := rfl
    rw [hmod]
    simp only [one_ne_zero, ↓reduceIte]
    have h32 : (3 : ℝ) / 2 < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hβ1 : β.greedy 1 1 = 2 := by
    rw [greedy_succ, hrβ0, ofPeriodic_apply]
    have hmod : (0 + 1 : ℕ) % 2 = 1 := rfl
    rw [hmod]
    simp only [one_ne_zero, ↓reduceIte]
    have h7 : (7 : ℝ) / 5 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h8 : Real.sqrt 2 < 8 / 5 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact (Nat.floor_eq_iff (by linarith)).2 ⟨by norm_num; linarith, by norm_num; linarith⟩
  refine ⟨α, β, toLex_lt_iff.2 ⟨1, fun j hj ↦ ?_, by rw [hα1, hβ1]; omega⟩, ?_⟩
  · have hj0 : j = 0 := by omega
    subst hj0
    exact hα0.trans hβ0.symm
  · simp only [partialProd_one, α, β, ofPeriodic_apply, Nat.zero_mod, ↓reduceIte]
    linarith [Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)]

end CantorRealBase

end Papers.arxiv_2102_07722
