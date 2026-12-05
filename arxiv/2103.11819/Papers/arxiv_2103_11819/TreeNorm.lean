module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Pomata, "Order, Disorder, and
   Transitions in Decorated AKLT States on Bethe Lattices", arXiv:2103.11819 (v1),
   https://arxiv.org/abs/2103.11819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11819.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Order.Field

/-!
# Bethe-Lattice Subgraph Sums, Branch Weights, and Magnetization Limits

This module formalizes the finite subgraph-sum derivations of the Bethe-lattice branch weights,
decoration transfer step, central ball norm and polarization sums, ratio recurrence bridge, and
large-`W` magnetization limit from Section 2 of Nicholas Pomata, *Order, Disorder, and Transitions
in Decorated AKLT States on Bethe Lattices* (`arXiv:2103.11819v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `bareBranchVertexSum`, `bareBranchVertexSum_true`, `bareBranchVertexSum_false`: degree-`z`
  vertex subgraph sum over `z - 1` incoming branches (`eq:Yfull`, `eq:Zfull`, `eq:recur-bare`,
  `eq:decoratedYZ`).
- `decoVertexSum`, `decoVertexSum_true`, `decoVertexSum_false`, `decoVertexSum_eq_transferMat`:
  degree-2 decoration vertex sum and its identification with `decoratedTransferMat`
  (`eq:decoratedYZ`, `eq:transfer`).
- `ballNormSum`, `ballNormSum_eq`: central degree-`z` ball norm-squared sum over all `2^z`
  incident edge subsets (`eq:norm-gen`, `eq:norm-bare`).
- `ballSzSum`, `ballSzSum_eq`, `ballSzSum_div_ballNormSum`: central-spin `S_z^{(0)}` expectation
  sum and exact identification of its normalized ratio with `magnetization` (`eq:sz-exact`).
- `branchY`, `branchZ`, `branchY_div_branchZ_eq_iter`: recursive depth-`M` branch weights under
  classical boundary conditions `(Y_0, Z_0) = (0, 1)` and exact ratio identity
  `Y_M^{(n)} / Z_M^{(n)} = f_{n,z}^{[M]}(0)`.
- `decorated_branch_ratio_eq_recurMap`: direct ratio bridge from `decorated_branch_step` to
  `recurMap` (`eq:recurnz`).
- `tendsto_magnetization_atTop`: large-`W` limit `m_z(W) → -z / 2` as `W → +∞` (Section 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11819

open Finset Filter Matrix Topology

/-! ### Combinatorial helper for finite edge-subset sums -/

private def edgeSubsetEquiv (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun e := Finset.univ.filter fun j ↦ e j = true
  invFun s := fun j ↦ decide (j ∈ s)
  left_inv e := by
    funext j
    simp
  right_inv s := by
    ext j
    simp

private lemma prod_bool_ite (k : ℕ) (s : Finset (Fin k)) (Y Z : ℝ) :
    (∏ j : Fin k, if decide (j ∈ s) then Y else Z) = Y ^ s.card * Z ^ (k - s.card) := by
  have hite :
      (∏ j : Fin k, if decide (j ∈ s) then Y else Z) =
        (∏ j ∈ Finset.univ, if j ∈ s then Y else Z) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hite, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.univ.filter fun j : Fin k ↦ j ∈ s) = s := by
    ext j
    simp
  have h2 : (Finset.univ.filter fun j : Fin k ↦ j ∉ s) = Finset.univ \ s := by
    ext j
    simp
  rw [h1, h2, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]

private lemma sum_bool_weighted_prod (k : ℕ) (w : ℕ → ℝ) (Y Z : ℝ) :
    (∑ e : Fin k → Bool,
        w (Finset.univ.filter (fun j ↦ e j = true)).card *
          ∏ j : Fin k, if e j then Y else Z) =
      ∑ m ∈ range (k + 1), (k.choose m : ℝ) * w m * Y ^ m * Z ^ (k - m) := by
  have heq :
      (∑ e : Fin k → Bool,
          w (Finset.univ.filter (fun j ↦ e j = true)).card *
            ∏ j : Fin k, if e j then Y else Z) =
        ∑ s : Finset (Fin k), w s.card * (Y ^ s.card * Z ^ (k - s.card)) := by
    refine Fintype.sum_equiv (edgeSubsetEquiv k) _ _ fun e ↦ ?_
    have hinv : e = (edgeSubsetEquiv k).symm (edgeSubsetEquiv k e) :=
      ((edgeSubsetEquiv k).symm_apply_apply e).symm
    conv_lhs =>
      arg 2
      rw [hinv]
    simpa [edgeSubsetEquiv] using congrArg (w (edgeSubsetEquiv k e).card * ·)
      (prod_bool_ite k (edgeSubsetEquiv k e) Y Z)
  rw [heq]
  have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin k))), s.card ∈ range (k + 1) := by
    intro s _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using s.card_le_univ))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun m _ ↦ ?_
  have hfiber :
      (Finset.univ.filter fun s : Finset (Fin k) ↦ s.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin k)) := by
    ext s
    simp [Finset.mem_powersetCard]
  have hconst :
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin k) ↦ s.card = m),
          w s.card * (Y ^ s.card * Z ^ (k - s.card)) =
        ∑ _s ∈ Finset.univ.filter (fun s : Finset (Fin k) ↦ s.card = m),
          w m * (Y ^ m * Z ^ (k - m)) := by
    refine sum_congr rfl fun s hs ↦ ?_
    have hcard : s.card = m := (Finset.mem_filter.mp hs).2
    rw [hcard]
  rw [hconst, Finset.sum_const, hfiber, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  ring

private lemma pow_mul_pow_sub_eq_mul_div_pow {k m : ℕ} (hm : m ≤ k) (Y : ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) :
    Y ^ m * Z ^ (k - m) = Z ^ k * (Y / Z) ^ m := by
  rw [div_pow]
  have hZm : Z ^ m ≠ 0 := pow_ne_zero m hZ
  have hmul : Z ^ (k - m) * Z ^ m = Z ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  calc
    Y ^ m * Z ^ (k - m) = (Y ^ m * Z ^ (k - m)) * Z ^ m / Z ^ m := by
      rw [mul_div_cancel_right₀ _ hZm]
    _ = Y ^ m * (Z ^ (k - m) * Z ^ m) / Z ^ m := by ring
    _ = Y ^ m * Z ^ k / Z ^ m := by rw [hmul]
    _ = Z ^ k * (Y ^ m / Z ^ m) := by ring

/-! ### Degree-`z` branch vertex sums and spin-1 decoration sums -/

/-- Edge-subset sum at a degree-`z` branch vertex with `z - 1` incoming sub-branches carrying
weights `(Y, Z)` and root-edge inclusion flag `b : Bool` (`eq:Yfull`, `eq:Zfull`,
`eq:recur-bare`). -/
def bareBranchVertexSum (z : ℕ) (Y Z : ℝ) (b : Bool) : ℝ :=
  ∑ e : Fin (z - 1) → Bool,
    (spinWeight z ((Finset.univ.filter (fun j ↦ e j = true)).card + if b then 1 else 0) : ℝ) *
      ∏ j : Fin (z - 1), if e j then Y else Z

lemma bareBranchVertexSum_def (z : ℕ) (Y Z : ℝ) (b : Bool) :
    bareBranchVertexSum z Y Z b =
      ∑ e : Fin (z - 1) → Bool,
        (spinWeight z ((Finset.univ.filter (fun j ↦ e j = true)).card + if b then 1 else 0) : ℝ) *
          ∏ j : Fin (z - 1), if e j then Y else Z := by
  unfold bareBranchVertexSum
  rfl

/-- Exact evaluation of the degree-`z` branch vertex sum with included root edge (`b = true`),
giving `Y^{(0)}` in `eq:recur-bare` and `eq:decoratedYZ`. -/
theorem bareBranchVertexSum_true {z : ℕ} (hz : 1 ≤ z) (Y Z : ℝ) :
    bareBranchVertexSum z Y Z true =
      ((z - 1).factorial : ℝ) * ∑ m ∈ range z, ((m : ℝ) + 1) * Y ^ m * Z ^ (z - m - 1) := by
  rw [bareBranchVertexSum_def]
  have hsum := sum_bool_weighted_prod (z - 1) (fun m ↦ (spinWeight z (m + 1) : ℝ)) Y Z
  simp only [↓reduceIte] at *
  rw [hsum, Nat.sub_add_cancel hz, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < z := mem_range.mp hm
  have hm_le : m ≤ z - 1 := Nat.le_sub_one_of_lt hm_lt
  have hsub : z - 1 - m = z - m - 1 := by omega
  have hnat : (z - 1).choose m * spinWeight z (m + 1) = (z - 1).factorial * (m + 1) := by
    rw [spinWeight_def]
    have hsub1 : z - (m + 1) = z - 1 - m := by omega
    rw [hsub1, Nat.factorial_succ]
    calc
      (z - 1).choose m * ((m + 1) * m.factorial * (z - 1 - m).factorial)
        = ((z - 1).choose m * m.factorial * (z - 1 - m).factorial) * (m + 1) := by ring
      _ = (z - 1).factorial * (m + 1) := by
          rw [Nat.choose_mul_factorial_mul_factorial hm_le]
  have hreal :
      ((z - 1).choose m : ℝ) * (spinWeight z (m + 1) : ℝ) =
        ((z - 1).factorial : ℝ) * ((m : ℝ) + 1) := by
    exact_mod_cast hnat
  rw [hsub]
  calc
    ((z - 1).choose m : ℝ) * (spinWeight z (m + 1) : ℝ) * Y ^ m * Z ^ (z - m - 1)
      = (((z - 1).choose m : ℝ) * (spinWeight z (m + 1) : ℝ)) * (Y ^ m * Z ^ (z - m - 1)) := by
        ring
    _ = ((z - 1).factorial : ℝ) * ((m : ℝ) + 1) * (Y ^ m * Z ^ (z - m - 1)) := by rw [hreal]
    _ = ((z - 1).factorial : ℝ) * (((m : ℝ) + 1) * Y ^ m * Z ^ (z - m - 1)) := by ring

/-- Exact evaluation of the degree-`z` branch vertex sum with excluded root edge (`b = false`),
giving `Z^{(0)}` in `eq:recur-bare` and `eq:decoratedYZ`. -/
theorem bareBranchVertexSum_false {z : ℕ} (hz : 1 ≤ z) (Y Z : ℝ) :
    bareBranchVertexSum z Y Z false =
      ((z - 1).factorial : ℝ) * ∑ m ∈ range z, ((z : ℝ) - m) * Y ^ m * Z ^ (z - m - 1) := by
  rw [bareBranchVertexSum_def]
  have hsum := sum_bool_weighted_prod (z - 1) (fun m ↦ (spinWeight z m : ℝ)) Y Z
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at *
  rw [hsum, Nat.sub_add_cancel hz, mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < z := mem_range.mp hm
  have hm_le : m ≤ z - 1 := Nat.le_sub_one_of_lt hm_lt
  have hsub : z - 1 - m = z - m - 1 := by omega
  have hnat : (z - 1).choose m * spinWeight z m = (z - 1).factorial * (z - m) := by
    rw [spinWeight_def]
    have hzm : z - m = (z - 1 - m) + 1 := by omega
    rw [hzm, Nat.factorial_succ]
    calc
      (z - 1).choose m * (m.factorial * ((z - 1 - m + 1) * (z - 1 - m).factorial))
        = ((z - 1).choose m * m.factorial * (z - 1 - m).factorial) * (z - 1 - m + 1) := by ring
      _ = (z - 1).factorial * (z - 1 - m + 1) := by
          rw [Nat.choose_mul_factorial_mul_factorial hm_le]
  have hcast : ((z - m : ℕ) : ℝ) = (z : ℝ) - (m : ℝ) := Nat.cast_sub (le_of_lt hm_lt)
  have hreal :
      ((z - 1).choose m : ℝ) * (spinWeight z m : ℝ) =
        ((z - 1).factorial : ℝ) * ((z : ℝ) - (m : ℝ)) := by
    rw [← hcast]
    exact_mod_cast hnat
  rw [hsub]
  calc
    ((z - 1).choose m : ℝ) * (spinWeight z m : ℝ) * Y ^ m * Z ^ (z - m - 1)
      = (((z - 1).choose m : ℝ) * (spinWeight z m : ℝ)) * (Y ^ m * Z ^ (z - m - 1)) := by ring
    _ = ((z - 1).factorial : ℝ) * ((z : ℝ) - (m : ℝ)) * (Y ^ m * Z ^ (z - m - 1)) := by
        rw [hreal]
    _ = ((z - 1).factorial : ℝ) * (((z : ℝ) - (m : ℝ)) * Y ^ m * Z ^ (z - m - 1)) := by ring

/-- Single-decoration (degree-2 vertex) edge-subset sum propagating `(Y, Z)` across one spin-1
decoration site (`eq:decoratedYZ`, `k > 0`). -/
def decoVertexSum (Y Z : ℝ) (b : Bool) : ℝ :=
  ∑ e : Bool,
    (spinWeight 2 ((if e then 1 else 0) + if b then 1 else 0) : ℝ) * (if e then Y else Z)

lemma decoVertexSum_def (Y Z : ℝ) (b : Bool) :
    decoVertexSum Y Z b =
      ∑ e : Bool,
        (spinWeight 2 ((if e then 1 else 0) + if b then 1 else 0) : ℝ) * (if e then Y else Z) := by
  unfold decoVertexSum
  rfl

/-- Evaluation of the single-decoration vertex sum for `b = true`: `2 Y + Z` (`eq:decoratedYZ`). -/
@[simp]
theorem decoVertexSum_true (Y Z : ℝ) : decoVertexSum Y Z true = 2 * Y + Z := by
  rw [decoVertexSum_def, Fintype.sum_bool]
  simp [spinWeight_def]

/-- Evaluation of the single-decoration vertex sum for `b = false`: `Y + 2 Z`
(`eq:decoratedYZ`). -/
@[simp]
theorem decoVertexSum_false (Y Z : ℝ) : decoVertexSum Y Z false = Y + 2 * Z := by
  rw [decoVertexSum_def, Fintype.sum_bool]
  simp [spinWeight_def]

/-- Identification of the single-decoration vertex sum with the transfer matrix
`decoratedTransferMat = [[2, 1], [1, 2]]` (`eq:decoratedYZ`, `eq:transfer`). -/
theorem decoVertexSum_eq_transferMat (Y Z : ℝ) :
    ![decoVertexSum Y Z true, decoVertexSum Y Z false] = decoratedTransferMat.mulVec ![Y, Z] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Central degree-`z` ball norm and `S_z^{(0)}` expectation sums -/

/-- Central degree-`z` ball norm-squared sum over all `2^z` edge subsets incident to the origin
(`eq:norm-gen`, `eq:norm-bare`). -/
def ballNormSum (z : ℕ) (Y Z : ℝ) : ℝ :=
  ∑ e : Fin z → Bool,
    (spinWeight z (Finset.univ.filter (fun j ↦ e j = true)).card : ℝ) *
      ∏ j : Fin z, if e j then Y else Z

lemma ballNormSum_def (z : ℕ) (Y Z : ℝ) :
    ballNormSum z Y Z =
      ∑ e : Fin z → Bool,
        (spinWeight z (Finset.univ.filter (fun j ↦ e j = true)).card : ℝ) *
          ∏ j : Fin z, if e j then Y else Z := by
  unfold ballNormSum
  rfl

/-- Exact evaluation of the central ball norm-squared sum (`eq:norm-bare`):
`ballNormSum z Y Z = z! ∑_{m=0}^z Y^m Z^{z-m}`. -/
theorem ballNormSum_eq (z : ℕ) (Y Z : ℝ) :
    ballNormSum z Y Z = (z.factorial : ℝ) * ∑ m ∈ range (z + 1), Y ^ m * Z ^ (z - m) := by
  rw [ballNormSum_def, sum_bool_weighted_prod z (fun m ↦ (spinWeight z m : ℝ)) Y Z]
  exact bare_norm_eq z Y Z

/-- Central-spin `S_z^{(0)}` expectation numerator over all `2^z` edge subsets incident to the
origin with diagonal weight `z / 2 - m` (Section 2, `eq:sz-exact`). -/
noncomputable def ballSzSum (z : ℕ) (Y Z : ℝ) : ℝ :=
  ∑ e : Fin z → Bool,
    ((z : ℝ) / 2 - ((Finset.univ.filter (fun j ↦ e j = true)).card : ℝ)) *
      (spinWeight z (Finset.univ.filter (fun j ↦ e j = true)).card : ℝ) *
      ∏ j : Fin z, if e j then Y else Z

lemma ballSzSum_def (z : ℕ) (Y Z : ℝ) :
    ballSzSum z Y Z =
      ∑ e : Fin z → Bool,
        ((z : ℝ) / 2 - ((Finset.univ.filter (fun j ↦ e j = true)).card : ℝ)) *
          (spinWeight z (Finset.univ.filter (fun j ↦ e j = true)).card : ℝ) *
          ∏ j : Fin z, if e j then Y else Z := by
  unfold ballSzSum
  rfl

/-- Exact evaluation of the central-spin `S_z^{(0)}` expectation numerator (`eq:sz-exact`). -/
theorem ballSzSum_eq (z : ℕ) (Y Z : ℝ) :
    ballSzSum z Y Z =
      (z.factorial : ℝ) * ∑ m ∈ range (z + 1), ((z : ℝ) / 2 - (m : ℝ)) * Y ^ m * Z ^ (z - m) := by
  rw [ballSzSum_def,
    sum_bool_weighted_prod z (fun m ↦ ((z : ℝ) / 2 - (m : ℝ)) * (spinWeight z m : ℝ)) Y Z,
    mul_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have hfac : (z.choose m : ℝ) * (spinWeight z m : ℝ) = (z.factorial : ℝ) := by
    exact_mod_cast spinWeight_mul_choose hm_le
  calc
    (z.choose m : ℝ) * (((z : ℝ) / 2 - (m : ℝ)) * (spinWeight z m : ℝ)) * Y ^ m * Z ^ (z - m)
      = ((z.choose m : ℝ) * (spinWeight z m : ℝ)) *
          (((z : ℝ) / 2 - (m : ℝ)) * Y ^ m * Z ^ (z - m)) := by ring
    _ = (z.factorial : ℝ) * (((z : ℝ) / 2 - (m : ℝ)) * Y ^ m * Z ^ (z - m)) := by rw [hfac]

/-- Exact identification of the normalized central-spin expectation ratio with `magnetization`
(`eq:sz-exact`): `ballSzSum z Y Z / ballNormSum z Y Z = m_z(Y / Z)` for `Z ≠ 0`. -/
theorem ballSzSum_div_ballNormSum (z : ℕ) (Y : ℝ) {Z : ℝ} (hZ : Z ≠ 0) :
    ballSzSum z Y Z / ballNormSum z Y Z = magnetization z (Y / Z) := by
  rw [ballSzSum_eq, ballNormSum_eq, magnetization_def]
  have hnum :
      (z.factorial : ℝ) * ∑ m ∈ range (z + 1), ((z : ℝ) / 2 - (m : ℝ)) * Y ^ m * Z ^ (z - m) =
        ((z.factorial : ℝ) * Z ^ z) *
          ∑ m ∈ range (z + 1), ((z : ℝ) / 2 - (m : ℝ)) * (Y / Z) ^ m := by
    rw [mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hm)
    have hpow := pow_mul_pow_sub_eq_mul_div_pow hm_le Y hZ
    calc
      (z.factorial : ℝ) * (((z : ℝ) / 2 - (m : ℝ)) * Y ^ m * Z ^ (z - m))
        = (z.factorial : ℝ) * (((z : ℝ) / 2 - (m : ℝ)) * (Y ^ m * Z ^ (z - m))) := by ring
      _ = (z.factorial : ℝ) * (((z : ℝ) / 2 - (m : ℝ)) * (Z ^ z * (Y / Z) ^ m)) := by rw [hpow]
      _ = (z.factorial : ℝ) * (Z ^ z * (((z : ℝ) / 2 - (m : ℝ)) * (Y / Z) ^ m)) := by ring
  have hden :
      (z.factorial : ℝ) * ∑ m ∈ range (z + 1), Y ^ m * Z ^ (z - m) =
        ((z.factorial : ℝ) * Z ^ z) * ∑ m ∈ range (z + 1), (Y / Z) ^ m := by
    rw [mul_assoc, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    have hm_le : m ≤ z := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [pow_mul_pow_sub_eq_mul_div_pow hm_le Y hZ]
  have hfac_ne : (z.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero z)
  have hc_ne : (z.factorial : ℝ) * Z ^ z ≠ 0 := mul_ne_zero hfac_ne (pow_ne_zero z hZ)
  rw [hnum, hden, mul_div_mul_left _ _ hc_ne]

/-! ### Ratio bridge from `decorated_branch_step` to `recurMap` -/

private lemma decorated_branch_num_eq (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (Y : ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) :
    ((z - 1).factorial : ℝ) / 2 *
        ∑ i ∈ range z,
          (((3 : ℝ) ^ n + 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
            Y ^ i * Z ^ (z - i - 1) =
      (((z - 1).factorial : ℝ) / 2 * Z ^ (z - 1)) * recurNum n z (Y / Z) := by
  rw [recurNum_def, mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < (z - 1) + 1 := by
    rw [Nat.sub_add_cancel hz]
    exact mem_range.mp hi
  have hi_le : i ≤ z - 1 := Nat.lt_succ_iff.mp hi_lt
  have hsub : z - i - 1 = z - 1 - i := by omega
  have hpow := pow_mul_pow_sub_eq_mul_div_pow hi_le Y hZ
  rw [hsub]
  calc
    ((z - 1).factorial : ℝ) / 2 *
        ((((3 : ℝ) ^ n + 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
          Y ^ i * Z ^ (z - 1 - i))
      = ((z - 1).factorial : ℝ) / 2 *
          ((((3 : ℝ) ^ n + 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
            (Y ^ i * Z ^ (z - 1 - i))) := by ring
    _ = ((z - 1).factorial : ℝ) / 2 *
          ((((3 : ℝ) ^ n + 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
            (Z ^ (z - 1) * (Y / Z) ^ i)) := by rw [hpow]
    _ = ((z - 1).factorial : ℝ) / 2 *
          (Z ^ (z - 1) *
            (((3 : ℝ) ^ n * ((z : ℝ) + 1) + 2 * (i : ℝ) + 1 - (z : ℝ)) * (Y / Z) ^ i)) := by
        ring

private lemma decorated_branch_den_eq (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (Y : ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) :
    ((z - 1).factorial : ℝ) / 2 *
        ∑ i ∈ range z,
          (((3 : ℝ) ^ n - 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
            Y ^ i * Z ^ (z - i - 1) =
      (((z - 1).factorial : ℝ) / 2 * Z ^ (z - 1)) * recurDen n z (Y / Z) := by
  rw [recurDen_def, mul_assoc, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < (z - 1) + 1 := by
    rw [Nat.sub_add_cancel hz]
    exact mem_range.mp hi
  have hi_le : i ≤ z - 1 := Nat.lt_succ_iff.mp hi_lt
  have hsub : z - i - 1 = z - 1 - i := by omega
  have hpow := pow_mul_pow_sub_eq_mul_div_pow hi_le Y hZ
  rw [hsub]
  calc
    ((z - 1).factorial : ℝ) / 2 *
        ((((3 : ℝ) ^ n - 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
          Y ^ i * Z ^ (z - 1 - i))
      = ((z - 1).factorial : ℝ) / 2 *
          ((((3 : ℝ) ^ n - 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
            (Y ^ i * Z ^ (z - 1 - i))) := by ring
    _ = ((z - 1).factorial : ℝ) / 2 *
          ((((3 : ℝ) ^ n - 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
            (Z ^ (z - 1) * (Y / Z) ^ i)) := by rw [hpow]
    _ = ((z - 1).factorial : ℝ) / 2 *
          (Z ^ (z - 1) *
            (((3 : ℝ) ^ n * ((z : ℝ) + 1) - 2 * (i : ℝ) - 1 + (z : ℝ)) * (Y / Z) ^ i)) := by
        ring

/-- Direct ratio bridge from `decorated_branch_step` to `recurMap` (`eq:recurnz`): dividing the
two combined branch-step expressions yields `f_{n,z}(Y / Z)` for every `z ≥ 1` and `Z ≠ 0`. -/
theorem decorated_branch_ratio_eq_recurMap (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (Y : ℝ) {Z : ℝ}
    (hZ : Z ≠ 0) :
    (((z - 1).factorial : ℝ) / 2 *
        ∑ i ∈ range z,
          (((3 : ℝ) ^ n + 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n - 1) * ((z : ℝ) - i)) *
            Y ^ i * Z ^ (z - i - 1)) /
      (((z - 1).factorial : ℝ) / 2 *
        ∑ i ∈ range z,
          (((3 : ℝ) ^ n - 1) * ((i : ℝ) + 1) + ((3 : ℝ) ^ n + 1) * ((z : ℝ) - i)) *
            Y ^ i * Z ^ (z - i - 1)) =
      recurMap n z (Y / Z) := by
  rw [decorated_branch_num_eq n hz Y hZ, decorated_branch_den_eq n hz Y hZ, recurMap_def]
  have hfac_ne : ((z - 1).factorial : ℝ) / 2 ≠ 0 := by
    have hpos : (0 : ℝ) < ((z - 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (z - 1))
    linarith
  have hc_ne : ((z - 1).factorial : ℝ) / 2 * Z ^ (z - 1) ≠ 0 :=
    mul_ne_zero hfac_ne (pow_ne_zero (z - 1) hZ)
  rw [mul_div_mul_left _ _ hc_ne]

/-! ### Recursive depth-`M` branch weights and iteration of `recurMap` -/

/-- Single spin-1 decoration step acting on a branch-weight pair `(Y, Z)` (`eq:decoratedYZ`). -/
def decoStep (p : ℝ × ℝ) : ℝ × ℝ :=
  (decoVertexSum p.1 p.2 true, decoVertexSum p.1 p.2 false)

lemma decoStep_def (p : ℝ × ℝ) :
    decoStep p = (decoVertexSum p.1 p.2 true, decoVertexSum p.1 p.2 false) := by
  unfold decoStep
  rfl

/-- Closed form for `n` iterations of the spin-1 decoration step (`eq:transfer`). -/
theorem decoStep_iterate (n : ℕ) (Y Z : ℝ) :
    decoStep^[n] (Y, Z) =
      (((3 : ℝ) ^ n + 1) / 2 * Y + ((3 : ℝ) ^ n - 1) / 2 * Z,
        ((3 : ℝ) ^ n - 1) / 2 * Y + ((3 : ℝ) ^ n + 1) / 2 * Z) := by
  have hvec :
      ∀ k : ℕ, ![(decoStep^[k] (Y, Z)).1, (decoStep^[k] (Y, Z)).2] =
        (decoratedTransferMat ^ k).mulVec ![Y, Z] := by
    intro k
    induction k with
    | zero =>
      ext i
      fin_cases i <;> simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec, ← ih]
      exact decoVertexSum_eq_transferMat (decoStep^[k] (Y, Z)).1 (decoStep^[k] (Y, Z)).2
  have hn := hvec n
  rw [decoratedTransferMat_pow] at hn
  apply Prod.ext
  · have h0 := congrFun hn 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
  · have h1 := congrFun hn 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1

private def branchPair (n z : ℕ) : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | M + 1 =>
    decoStep^[n]
      (bareBranchVertexSum z (branchPair n z M).1 (branchPair n z M).2 true,
        bareBranchVertexSum z (branchPair n z M).1 (branchPair n z M).2 false)

/-- Depth-`M` included-edge branch weight `Y_M^{(n)}` under classical boundary conditions
`(Y_0^{(n)}, Z_0^{(n)}) = (0, 1)` (`eq:Yfull`, `eq:decoratedYZ`). -/
def branchY (n z : ℕ) : ℕ → ℝ :=
  fun M ↦ (branchPair n z M).1

/-- Depth-`M` excluded-edge branch weight `Z_M^{(n)}` under classical boundary conditions
`(Y_0^{(n)}, Z_0^{(n)}) = (0, 1)` (`eq:Zfull`, `eq:decoratedYZ`). -/
def branchZ (n z : ℕ) : ℕ → ℝ :=
  fun M ↦ (branchPair n z M).2

@[simp]
lemma branchY_zero (n z : ℕ) : branchY n z 0 = 0 := by
  unfold branchY
  rfl

@[simp]
lemma branchZ_zero (n z : ℕ) : branchZ n z 0 = 1 := by
  unfold branchZ
  rfl

lemma branchY_succ (n z M : ℕ) :
    branchY n z (M + 1) =
      (decoStep^[n]
        (bareBranchVertexSum z (branchY n z M) (branchZ n z M) true,
          bareBranchVertexSum z (branchY n z M) (branchZ n z M) false)).1 := by
  unfold branchY branchZ
  rfl

lemma branchZ_succ (n z M : ℕ) :
    branchZ n z (M + 1) =
      (decoStep^[n]
        (bareBranchVertexSum z (branchY n z M) (branchZ n z M) true,
          bareBranchVertexSum z (branchY n z M) (branchZ n z M) false)).2 := by
  unfold branchY branchZ
  rfl

private lemma branchY_succ_eq (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ)
    (hZ : branchZ n z M ≠ 0) :
    branchY n z (M + 1) =
      (((z - 1).factorial : ℝ) / 2 * (branchZ n z M) ^ (z - 1)) *
        recurNum n z (branchY n z M / branchZ n z M) := by
  rw [branchY_succ, decoStep_iterate, bareBranchVertexSum_true hz, bareBranchVertexSum_false hz]
  dsimp only
  rw [(decorated_branch_step n z (branchY n z M) (branchZ n z M)).1]
  exact decorated_branch_num_eq n hz (branchY n z M) hZ

private lemma branchZ_succ_eq (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ)
    (hZ : branchZ n z M ≠ 0) :
    branchZ n z (M + 1) =
      (((z - 1).factorial : ℝ) / 2 * (branchZ n z M) ^ (z - 1)) *
        recurDen n z (branchY n z M / branchZ n z M) := by
  rw [branchZ_succ, decoStep_iterate, bareBranchVertexSum_true hz, bareBranchVertexSum_false hz]
  dsimp only
  rw [(decorated_branch_step n z (branchY n z M) (branchZ n z M)).2]
  exact decorated_branch_den_eq n hz (branchY n z M) hZ

/-- Exact depth-`M` branch-weight ratio identity and positivity of `Z_M^{(n)}` under classical
boundary conditions (`eq:Yfull`, `eq:Zfull`, `eq:decoratedYZ`, `eq:recurnz`): for `z ≥ 1`,
`Y_M^{(n)} / Z_M^{(n)} = f_{n,z}^{[M]}(0)` and `0 < Z_M^{(n)}` for every depth `M`. -/
theorem branchY_div_branchZ_eq_iter (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ) :
    branchY n z M / branchZ n z M = (recurMap n z)^[M] 0 ∧ 0 < branchZ n z M := by
  have hmain :
      ∀ k : ℕ,
        branchY n z k / branchZ n z k = (recurMap n z)^[k] 0 ∧
          0 ≤ branchY n z k ∧ 0 < branchZ n z k := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      rcases ih with ⟨hratio, hY0, hZpos⟩
      have hZne : branchZ n z k ≠ 0 := ne_of_gt hZpos
      have hW0 : 0 ≤ branchY n z k / branchZ n z k := div_nonneg hY0 (le_of_lt hZpos)
      have hfac_pos : (0 : ℝ) < ((z - 1).factorial : ℝ) / 2 := by
        have hpos : (0 : ℝ) < ((z - 1).factorial : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos (z - 1))
        linarith
      have hc_pos : (0 : ℝ) < ((z - 1).factorial : ℝ) / 2 * (branchZ n z k) ^ (z - 1) :=
        mul_pos hfac_pos (pow_pos hZpos (z - 1))
      have hY_eq := branchY_succ_eq n hz k hZne
      have hZ_eq := branchZ_succ_eq n hz k hZne
      have hnum_pos : 0 < recurNum n z (branchY n z k / branchZ n z k) :=
        recurNum_pos n hz hW0
      have hden_pos : 0 < recurDen n z (branchY n z k / branchZ n z k) :=
        recurDen_pos n hz hW0
      refine ⟨?_, ?_, ?_⟩
      · rw [hY_eq, hZ_eq, mul_div_mul_left _ _ (ne_of_gt hc_pos), ← recurMap_def, hratio,
          Function.iterate_succ_apply']
      · rw [hY_eq]
        exact le_of_lt (mul_pos hc_pos hnum_pos)
      · rw [hZ_eq]
        exact mul_pos hc_pos hden_pos
  exact ⟨(hmain M).1, (hmain M).2.2⟩

/-- End-to-end subgraph-sum formula for the depth-`M` central-spin magnetization (`eq:sz-exact`):
evaluating `ballSzSum / ballNormSum` on `(branchY n z M, branchZ n z M)` gives
`m_z(f_{n,z}^{[M]}(0))`. -/
theorem ballSzSum_div_ballNormSum_branch (n : ℕ) {z : ℕ} (hz : 1 ≤ z) (M : ℕ) :
    ballSzSum z (branchY n z M) (branchZ n z M) /
        ballNormSum z (branchY n z M) (branchZ n z M) =
      magnetization z ((recurMap n z)^[M] 0) := by
  have hiter := branchY_div_branchZ_eq_iter n hz M
  rw [ballSzSum_div_ballNormSum z (branchY n z M) (ne_of_gt hiter.2), hiter.1]

/-! ### Large-`W` limit of the central-spin magnetization -/

private lemma continuousAt_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) :
    ContinuousAt (fun W : ℝ ↦ ∑ i ∈ s, f i W) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousAt_const
  | insert a s ha ih =>
    have ha_cont : ContinuousAt (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hs_cont : ContinuousAt (fun W : ℝ ↦ ∑ i ∈ s, f i W) 0 :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert ha_cont.add hs_cont using 1
    ext W
    exact Finset.sum_insert ha

/-- Continuity of the central-spin magnetization `m_z` at `W = 0`. -/
theorem continuousAt_magnetization_zero (z : ℕ) : ContinuousAt (magnetization z) 0 := by
  have hnum :
      ContinuousAt (fun W : ℝ ↦ ∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) 0 :=
    continuousAt_finset_sum_real (range (z + 1))
      (fun i W ↦ ((z : ℝ) / 2 - (i : ℝ)) * W ^ i)
      fun i _ ↦ (continuous_const.mul (continuous_pow i)).continuousAt
  have hden : ContinuousAt (fun W : ℝ ↦ ∑ i ∈ range (z + 1), W ^ i) 0 :=
    continuousAt_finset_sum_real (range (z + 1)) (fun i W ↦ W ^ i)
      fun i _ ↦ (continuous_pow i).continuousAt
  have hden0 : (∑ i ∈ range (z + 1), (0 : ℝ) ^ i) ≠ 0 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi0
      simp [hi0]
    · intro h0
      exact absurd (mem_range.mpr (Nat.succ_pos z)) h0
  have hdiv :
      ContinuousAt
        (fun W : ℝ ↦
          (∑ i ∈ range (z + 1), ((z : ℝ) / 2 - (i : ℝ)) * W ^ i) /
            ∑ i ∈ range (z + 1), W ^ i)
        0 :=
    hnum.div hden hden0
  convert hdiv using 1
  ext W
  exact magnetization_def z W

/-- Large-`W` limit of the central-spin polarization (Section 2): `m_z(W) → -z / 2` as
`W → +∞`. -/
theorem tendsto_magnetization_atTop (z : ℕ) :
    Filter.Tendsto (magnetization z) Filter.atTop (nhds (-(z : ℝ) / 2)) := by
  have h0 : Filter.Tendsto (magnetization z) (nhds 0) (nhds ((z : ℝ) / 2)) := by
    simpa [magnetization_zero] using (continuousAt_magnetization_zero z).tendsto
  have hcomp :
      Filter.Tendsto (fun W : ℝ ↦ -magnetization z W⁻¹) Filter.atTop (nhds (-(z : ℝ) / 2)) := by
    have hneg := (h0.comp tendsto_inv_atTop_zero).neg
    rwa [← neg_div] at hneg
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with W hW
  have hinv := magnetization_inv z (ne_of_gt hW)
  linarith

end Papers.arxiv_2103_11819

