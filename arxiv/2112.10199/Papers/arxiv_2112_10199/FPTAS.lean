module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10199.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: FPTAS for Constantly Many Asymmetric Agents

This module formalizes Section 5 of Garg, Husić, Murhekar, and Végh, *Tractable Fragments of the
Maximum Nash Welfare Problem* (`arXiv:2112.10199`, `main.tex:504-570`):

* **Algorithm 2** (`alg:pseudopoly`, `main.tex:513-527`): `pseudoPolyTable` (initialized at
  `V_0 = {0}` rather than `∅`) and its exactness theorem `pseudoPolyTable_spec`.
* **Equivalence relation and bucket repair** (`main.tex:531`, `## Formalization Notes`):
  `fptasBucket`, `fptasEquiv`, and counterexamples `literal_closed_interval_not_transitive` and
  `literal_K_misses_sum` showing why half-open buckets `[α^(k-1), α^k)` and upper bound
  `K = ⌈log_α (m * v_max)⌉` (rather than closed intervals and `⌈log_α v_max⌉`) are required.
* **Algorithm 3** (`alg:fptas`, `main.tex:535-550`): `fptasSolve` with step-counted bucket
  reduction (`reduceByBucket`).
* **Theorem 6** (`thm:fptas`, `main.tex:507`): `theorem_fptas`, proving both the `(1 - ε)`
  multiplicative Nash welfare guarantee and the polynomial running-time bound
  `O(m * n^3 * (K + 2)^(2n))` with `K ≤ ⌈(1 + 2m/ε) * log (max (m * v_max) 1)⌉`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Integer-valued additive instances and helper inequalities -/

/-- Construct a `WeightedInstance` from natural-number additive valuations `v : Fin n → Fin m → ℕ`
and strictly positive real weights `η`. -/
noncomputable def natAdditiveInstance {n m : ℕ} (v : Fin n → Fin m → ℕ)
    (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) : WeightedInstance n m :=
  WeightedInstance.ofAdditive
    ⟨fun i j => (v i j : ℝ), fun _ _ => Nat.cast_nonneg _⟩ η hη

/-- Bundle valuation under `natAdditiveInstance` equals the cast natural sum. -/
theorem natAdditiveInstance_val {n m : ℕ} (v : Fin n → Fin m → ℕ) (η : Fin n → ℝ)
    (hη : ∀ i, 0 < η i) (i : Fin n) (S : Finset (Fin m)) :
    (natAdditiveInstance v η hη).val.val i S = ((∑ j ∈ S, v i j : ℕ) : ℝ) := by
  simp [natAdditiveInstance]

/-- Maximum single-item valuation `v_max = max_{i, j} v_{ij}` (`0` if `n = 0` or `m = 0`). -/
def maxItemVal {n m : ℕ} (v : Fin n → Fin m → ℕ) : ℕ :=
  (List.finRange n).foldl (fun acc i =>
    (List.finRange m).foldl (fun a j => max a (v i j)) acc) 0

/-- Every `v i j` is at most `maxItemVal v`. -/
theorem le_maxItemVal {n m : ℕ} (v : Fin n → Fin m → ℕ) (i : Fin n) (j : Fin m) :
    v i j ≤ maxItemVal v := by
  have hinner : ∀ (l : List (Fin m)) (acc : ℕ),
      acc ≤ l.foldl (fun a g => max a (v i g)) acc ∧
      ∀ g ∈ l, v i g ≤ l.foldl (fun a g => max a (v i g)) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons g rest ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (v i g))
      refine ⟨(le_max_left _ _).trans h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact (le_max_right _ _).trans h1
      · exact h2 x hx'
  have houter : ∀ (ls : List (Fin n)) (acc : ℕ),
      acc ≤ ls.foldl (fun a p => (List.finRange m).foldl (fun b g => max b (v p g)) a) acc ∧
      ∀ p ∈ ls, ∀ g : Fin m,
        v p g ≤ ls.foldl (fun a p => (List.finRange m).foldl (fun b g => max b (v p g)) a) acc := by
    intro ls
    induction ls with
    | nil => intro acc; simp
    | cons p rest ih =>
      intro acc
      set acc' := (List.finRange m).foldl (fun b g => max b (v p g)) acc
      have hp_inner : ∀ (l : List (Fin m)) (a : ℕ),
          a ≤ l.foldl (fun b g => max b (v p g)) a ∧
          ∀ g ∈ l, v p g ≤ l.foldl (fun b g => max b (v p g)) a := by
        intro l
        induction l with
        | nil => intro a; simp
        | cons g r ihr =>
          intro a
          obtain ⟨ha1, ha2⟩ := ihr (max a (v p g))
          refine ⟨(le_max_left _ _).trans ha1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact (le_max_right _ _).trans ha1
          · exact ha2 x hx'
      obtain ⟨hacc_le, hp_le⟩ := hp_inner (List.finRange m) acc
      obtain ⟨hrest_le, hrest_all⟩ := ih acc'
      refine ⟨hacc_le.trans hrest_le, fun q hq g => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact (hp_le g (List.mem_finRange g)).trans hrest_le
      · exact hrest_all q hq' g
  exact (houter (List.finRange n) 0).2 i (List.mem_finRange i) j

/-- Every bundle utility is bounded above by `m * maxItemVal v` (`main.tex:511`). -/
theorem bundle_sum_le_mul_maxItemVal {n m : ℕ} (v : Fin n → Fin m → ℕ) (i : Fin n)
    (S : Finset (Fin m)) : ∑ j ∈ S, v i j ≤ m * maxItemVal v := by
  calc ∑ j ∈ S, v i j
      ≤ ∑ _j ∈ S, maxItemVal v := Finset.sum_le_sum fun j _ => le_maxItemVal v i j
    _ = S.card * maxItemVal v := by simp
    _ ≤ m * maxItemVal v :=
      Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ S)

/-- Algebraic inequality `exp (ε / 2) ≤ 1 + ε` for `ε ∈ [0, 1]` (`main.tex:564`). -/
theorem exp_half_le_one_add {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp (ε / 2) ≤ 1 + ε := by
  -- From Mathlib's `Real.exp_bound'` or direct bound `exp x ≤ 1 / (1 - x)` for `x < 1`!
  -- Wait: for `x = ε / 2 ∈ [0, 1/2]`, `1 - x ≥ 1/2 > 0`, and `1 - x ≤ exp (-x)` gives
  -- `exp x ≤ 1 / (1 - x) = 1 / (1 - ε/2) ≤ 1 + ε` since `(1 + ε)(1 - ε/2) = 1 + ε/2 - ε^2/2 ≥ 1`!
  have h1 : 0 < 1 - ε / 2 := by linarith
  have hneg : 1 - ε / 2 ≤ Real.exp (-(ε / 2)) := by
    linarith [Real.add_one_le_exp (-(ε / 2))]
  have hexp_le : Real.exp (ε / 2) ≤ 1 / (1 - ε / 2) := by
    rw [le_div_iff₀ h1]
    have hmul := mul_le_mul_of_nonneg_left hneg (Real.exp_pos (ε / 2)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hrat : 1 / (1 - ε / 2) ≤ 1 + ε := by
    rw [div_le_iff₀ h1]
    nlinarith
  exact hexp_le.trans hrat

/-- Bound `(1 + ε / (2m))^m ≤ 1 + ε` for `m ≥ 1` and `ε ∈ (0, 1]` (`main.tex:564`). -/
theorem one_add_div_two_mul_pow_le {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (1 + ε / (2 * (m : ℝ))) ^ m ≤ 1 + ε := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbase : 1 + ε / (2 * (m : ℝ)) ≤ Real.exp (ε / (2 * (m : ℝ))) := by
    linarith [Real.add_one_le_exp (ε / (2 * (m : ℝ)))]
  have hnonneg : 0 ≤ 1 + ε / (2 * (m : ℝ)) := by positivity
  calc (1 + ε / (2 * (m : ℝ))) ^ m
      ≤ (Real.exp (ε / (2 * (m : ℝ)))) ^ m := pow_le_pow_left₀ hnonneg hbase m
    _ = Real.exp ((m : ℝ) * (ε / (2 * (m : ℝ)))) := (Real.exp_nat_mul _ m).symm
    _ = Real.exp (ε / 2) := by congr 1; field_simp [hmR.ne']
    _ ≤ 1 + ε := exp_half_le_one_add hε0.le hε1

/-- Bound `1 / log (1 + x) ≤ 1 + 1 / x` for `x > 0` (`main.tex:568`). -/
theorem inv_log_one_add_le {x : ℝ} (hx : 0 < x) :
    1 / Real.log (1 + x) ≤ 1 + 1 / x := by
  have h1x : 0 < 1 + x := by linarith
  have hlog_pos : 0 < Real.log (1 + x) := Real.log_pos (by linarith)
  have hlow : x / (1 + x) ≤ Real.log (1 + x) := by
    have h := Real.one_sub_inv_le_log_of_pos h1x
    have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp [h1x.ne']; ring
    linarith
  rw [div_le_iff₀ hlog_pos]
  have hprod : (1 + 1 / x) * (x / (1 + x)) = 1 := by field_simp [hx.ne', h1x.ne']; ring
  have hpos2 : 0 ≤ 1 + 1 / x := by positivity
  calc 1 = (1 + 1 / x) * (x / (1 + x)) := hprod.symm
    _ ≤ (1 + 1 / x) * Real.log (1 + x) := mul_le_mul_of_nonneg_left hlow hpos2

/-! ### Counterexamples to literal Section 5 bucket definitions (`## Formalization Notes`) -/

/-- **Counterexample (`main.tex:531`)**: The literal relation `x ~ y ↔ ∃ k, x, y ∈ [α^(k-1), α^k]`
with closed intervals is not transitive, because `1` and `α` share `[1, α]` and `α` and `α^2`
share `[α, α^2]`, yet `1` and `α^2` share no interval `L_k`. -/
theorem literal_closed_interval_not_transitive {α : ℝ} (hα : 1 < α) :
    (∃ k : ℕ, 1 ≤ k ∧ α ^ (k - 1) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ α ^ k ∧
      α ^ (k - 1) ≤ α ∧ α ≤ α ^ k) ∧
    (∃ k : ℕ, 1 ≤ k ∧ α ^ (k - 1) ≤ α ∧ α ≤ α ^ k ∧
      α ^ (k - 1) ≤ α ^ 2 ∧ α ^ 2 ≤ α ^ k) ∧
    ¬ (∃ k : ℕ, 1 ≤ k ∧ α ^ (k - 1) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ α ^ k ∧
      α ^ (k - 1) ≤ α ^ 2 ∧ α ^ 2 ≤ α ^ k) := by
  refine ⟨⟨1, le_rfl, by simp, by simp [hα.le], by simp; linarith, by simp⟩,
    ⟨2, by omega, by simp, by nlinarith, by simp; nlinarith, by simp⟩, ?_⟩
  rintro ⟨k, hk1, hlo1, _, _, hhi2⟩
  have hk_le : k - 1 = 0 := by
    by_contra hne
    have hpos : 1 ≤ k - 1 := by omega
    have hgt : 1 < α ^ (k - 1) := one_lt_pow₀ hα (by omega)
    linarith
  have hk_eq : k = 1 := by omega
  subst hk_eq
  simp only [pow_one] at hhi2
  nlinarith

/-- **Counterexample (`main.tex:531`)**: With `v_max = 1`, `m = 2`, `ε = 1/2`, the literal upper
bound `K = ⌈log_α v_max⌉` equals `0`, leaving `[K] = ∅`, whereas a feasible bundle has utility
`2 > 1 = v_max`. -/
theorem literal_K_misses_sum :
    ⌈Real.logb (1 + (1 / 2 : ℝ) / (2 * 2)) (1 : ℝ)⌉₊ = 0 := by
  simp [Real.logb_one]

/-! ### Repaired half-open geometric buckets and equivalence relation -/

/-- Half-open geometric bucket index for `α > 1`: `0` maps to `0`, and every positive `x : ℕ`
maps to `⌊log_α x⌋₊ + 1` (so `x ∈ [α^(b-1), α^b)`). -/
noncomputable def fptasBucket (α : ℝ) (x : ℕ) : ℕ :=
  if x = 0 then 0 else ⌊Real.logb α (x : ℝ)⌋₊ + 1

/-- Two utility vectors are bucket-equivalent if every coordinate lands in the same geometric
bucket (`main.tex:531`, repaired with half-open intervals). -/
def fptasEquiv {n : ℕ} (α : ℝ) (u w : Fin n → ℕ) : Prop :=
  ∀ i : Fin n, fptasBucket α (u i) = fptasBucket α (w i)

/-- `fptasEquiv` is a genuine equivalence relation. -/
theorem equivalence_fptasEquiv {n : ℕ} (α : ℝ) : Equivalence (fptasEquiv (n := n) α) :=
  ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h1 h2 i => (h1 i).trans (h2 i)⟩

/-- Key ratio lemma (`main.tex:552`): if `fptasBucket α x = fptasBucket α y` and `α > 1`, then
`(y : ℝ) / α ≤ (x : ℝ)`. -/
theorem div_le_of_fptasBucket_eq {α : ℝ} (hα : 1 < α) {x y : ℕ}
    (heq : fptasBucket α x = fptasBucket α y) :
    (y : ℝ) / α ≤ (x : ℝ) := by
  have hα0 : 0 < α := by linarith
  by_cases hx : x = 0
  · subst hx
    have hy : y = 0 := by
      by_contra hy0
      simp only [fptasBucket, ↓reduceIte, ite_eq_right hy0] at heq
      omega
    subst hy; simp
  · have hy : y ≠ 0 := by
      intro hy0; subst hy0
      simp only [fptasBucket, ite_eq_right hx, ↓reduceIte] at heq
      omega
    simp only [fptasBucket, ite_eq_right hx, ite_eq_right hy, Nat.add_right_cancel_iff] at heq
    set b := ⌊Real.logb α (x : ℝ)⌋₊
    have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
    have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hy
    have hlogx : 0 ≤ Real.logb α (x : ℝ) := Real.logb_nonneg hα hx1
    have hlogy : 0 ≤ Real.logb α (y : ℝ) := Real.logb_nonneg hα hy1
    have hbx : (b : ℝ) ≤ Real.logb α (x : ℝ) := Nat.floor_le hlogx
    have hby : Real.logb α (y : ℝ) < (b : ℝ) + 1 := by
      have := Nat.lt_floor_add_one (Real.logb α (y : ℝ))
      rwa [← heq] at this
    have hx_ge : α ^ b ≤ (x : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_logb hα0 hα.ne' (by linarith : (0 : ℝ) < x)]
      exact Real.rpow_le_rpow_of_exponent_le hα.le hbx
    have hy_lt : (y : ℝ) < α ^ (b + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_logb hα0 hα.ne' (by linarith : (0 : ℝ) < y)]
      exact Real.rpow_lt_rpow_of_exponent_lt hα (by push_cast; exact hby)
    rw [pow_succ] at hy_lt
    rw [div_le_iff₀ hα0]
    nlinarith [mul_le_mul_of_nonneg_right hx_ge hα0.le]

/-- Bucket index upper bound: for `x ≤ M` and `α > 1`,
`fptasBucket α x ≤ ⌈Real.logb α (max M 1)⌉₊ + 1`. -/
theorem fptasBucket_le_ceil {α : ℝ} (hα : 1 < α) {x M : ℕ} (hx : x ≤ M) :
    fptasBucket α x ≤ ⌈Real.logb α ((max M 1 : ℕ) : ℝ)⌉₊ + 1 := by
  by_cases hx0 : x = 0
  · simp [fptasBucket, hx0]
  · simp only [fptasBucket, ite_eq_right hx0]
    have hx_pos : (0 : ℝ) < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx0)
    have hleM : (x : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast hx.trans (le_max_left M 1)
    have hlog_le : Real.logb α (x : ℝ) ≤ Real.logb α ((max M 1 : ℕ) : ℝ) :=
      Real.logb_le_logb_of_le hα hx_pos hleM
    have hfl : ⌊Real.logb α (x : ℝ)⌋₊ ≤ ⌈Real.logb α ((max M 1 : ℕ) : ℝ)⌉₊ := by
      apply Nat.floor_le_of_le
      exact hlog_le.trans (Nat.le_ceil _)
    omega

/-! ### Partial allocations on prefix `{g : Fin m | g.val < j}` and Algorithms 2 & 3 -/

/-- A partial state in Algorithms 2 and 3: an allocation together with its cached integer utility
vector `util : Fin n → ℕ`. -/
structure DPState (n m : ℕ) where
  /-- Utility vector `(v_1, ..., v_n)` of the current partial allocation. -/
  util : Fin n → ℕ
  /-- Partial allocation of goods `{0, ..., j - 1}`. -/
  alloc : BundleAllocation n m

/-- Invariant asserting that a `DPState` faithfully tracks a partial allocation of the first `j`
goods `{g : Fin m | g.val < j}`. -/
def DPState.ValidAt {n m : ℕ} (v : Fin n → Fin m → ℕ) (j : ℕ) (st : DPState n m) : Prop :=
  (∀ g : Fin m, g ∈ st.alloc.allocatedGoods ↔ g.val < j) ∧
  (∀ i : Fin n, st.util i = ∑ g ∈ st.alloc.bundle i, v i g)

/-- Extend a `DPState` valid at step `j` by assigning good `g = ⟨j, hj⟩` to agent `i`. -/
def DPState.assignNext {n m : ℕ} (v : Fin n → Fin m → ℕ) (st : DPState n m)
    (g : Fin m) (hg : g ∉ st.alloc.allocatedGoods) (i : Fin n) : DPState n m where
  util k := if k = i then st.util i + v i g else st.util k
  alloc := st.alloc.giveGood i g hg

/-- `DPState.assignNext` preserves `ValidAt` from `j` to `j + 1`. -/
theorem DPState.validAt_assignNext {n m : ℕ} {v : Fin n → Fin m → ℕ} {j : ℕ}
    {st : DPState n m} (hval : st.ValidAt v j) (hj : j < m) (i : Fin n) :
    let g : Fin m := ⟨j, hj⟩
    let hg : g ∉ st.alloc.allocatedGoods := fun hmem => by
      have := (hval.1 ⟨j, hj⟩).mp hmem; dsimp only at this; omega
    (st.assignNext v g hg i).ValidAt v (j + 1) := by
  intro g hg
  refine ⟨fun x => ?_, fun k => ?_⟩
  · rw [assignNext, BundleAllocation.allocatedGoods_giveGood, Finset.mem_insert, hval.1 x]
    constructor
    · rintro (rfl | hlt)
      · exact Nat.lt_succ_self j
      · exact Nat.lt_succ_of_lt hlt
    · intro hlt
      by_cases hx : x.val = j
      · exact Or.inl (Fin.ext hx)
      · exact Or.inr (by omega)
  · simp only [assignNext]
    by_cases hki : k = i
    · subst hki
      rw [ite_eq_left rfl, BundleAllocation.giveGood_bundle_self]
      have hg_not : g ∉ st.alloc.bundle k := fun hmem =>
        hg (BundleAllocation.mem_allocatedGoods.mpr ⟨k, hmem⟩)
      rw [Finset.sum_insert hg_not, hval.2 k, add_comm]
    · rw [ite_eq_right hki, BundleAllocation.giveGood_bundle_of_ne _ _ _ hki, hval.2 k]

/-- Totalized next-good step helper for Algorithms 2 & 3 (assigns `g` to `i` if unallocated). -/
def expandState {n m : ℕ} (v : Fin n → Fin m → ℕ) (g : Fin m) (st : DPState n m) :
    List (DPState n m) :=
  if hg : g ∉ st.alloc.allocatedGoods then
    (List.finRange n).map fun i => st.assignNext v g hg i
  else
    []

/-- **Algorithm 2** (`alg:pseudopoly`, `main.tex:513-527`, repaired with `V_0 = {0}`):
iteratively computes all reachable `(util, alloc)` states after assigning the first `j` goods. -/
def pseudoPolyTable {n m : ℕ} (v : Fin n → Fin m → ℕ) : (j : ℕ) → List (DPState n m)
  | 0 => [⟨fun _ => 0, BundleAllocation.empty⟩]
  | j + 1 =>
    if hj : j < m then
      (pseudoPolyTable v j).flatMap (expandState v ⟨j, hj⟩)
    else
      pseudoPolyTable v j

/-- Soundness and completeness of Algorithm 2 (`alg:pseudopoly`): every state in
`pseudoPolyTable v j` is valid at `j`, and every partial allocation of `{g | g.val < j}` appears
in `pseudoPolyTable v j`. -/
theorem pseudoPolyTable_spec {n m : ℕ} (v : Fin n → Fin m → ℕ) :
    ∀ j ≤ m,
      (∀ st ∈ pseudoPolyTable v j, st.ValidAt v j) ∧
      (∀ x : BundleAllocation n m,
        (∀ g : Fin m, g ∈ x.allocatedGoods ↔ g.val < j) →
        ∃ st ∈ pseudoPolyTable v j, st.alloc = x) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun st hst => ?_, fun x hx => ?_⟩
    · simp only [pseudoPolyTable, List.mem_singleton] at hst
      subst hst
      exact ⟨fun g => by simp, fun i => by simp⟩
    · refine ⟨⟨fun _ => 0, BundleAllocation.empty⟩, List.mem_singleton.mpr rfl, ?_⟩
      ext i g
      simp only [BundleAllocation.empty_bundle, Finset.notMem_empty, false_iff]
      intro hmem
      have := (hx g).mp (BundleAllocation.mem_allocatedGoods.mpr ⟨i, hmem⟩)
      omega
  | succ j ih =>
    intro hj
    have hjm : j < m := by omega
    obtain ⟨hsound, hcomp⟩ := ih (by omega)
    simp only [pseudoPolyTable, dite_eq_left hjm]
    refine ⟨fun st hst => ?_, fun x hx => ?_⟩
    · obtain ⟨prev, hprev, hst'⟩ := List.mem_flatMap.mp hst
      have hval := hsound prev hprev
      have hg : (⟨j, hjm⟩ : Fin m) ∉ prev.alloc.allocatedGoods := fun hmem => by
        have := (hval.1 ⟨j, hjm⟩).mp hmem; dsimp only at this; omega
      simp only [expandState, dite_eq_left hg, List.mem_map, List.mem_finRange, true_and] at hst'
      obtain ⟨i, rfl⟩ := hst'
      exact DPState.validAt_assignNext hval hjm i
    · -- Remove good `g = ⟨j, hjm⟩` from whichever agent holds it in `x`.
      let g : Fin m := ⟨j, hjm⟩
      have hg_alloc : g ∈ x.allocatedGoods := (hx g).mpr (Nat.lt_succ_self j)
      obtain ⟨i₀, hi₀⟩ := BundleAllocation.mem_allocatedGoods.mp hg_alloc
      let xPrev : BundleAllocation n m :=
        { bundle := fun i => if i = i₀ then x.bundle i₀ \ {g} else x.bundle i
          pairwiseDisjoint := fun a b hab => by
            dsimp only
            split_ifs with ha hb hb
            · exact absurd (ha.trans hb.symm) hab
            · exact (ha ▸ x.pairwiseDisjoint hab).mono_left Finset.sdiff_subset
            · exact (hb ▸ x.pairwiseDisjoint hab).mono_right Finset.sdiff_subset
            · exact x.pairwiseDisjoint hab }
      have hxPrev_alloc : ∀ y : Fin m, y ∈ xPrev.allocatedGoods ↔ y.val < j := by
        intro y
        rw [BundleAllocation.mem_allocatedGoods]
        constructor
        · rintro ⟨i, hi⟩
          simp only [xPrev] at hi
          by_cases hii : i = i₀
          · rw [ite_eq_left hii] at hi
            obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hi
            have hlt := (hx y).mp (BundleAllocation.mem_allocatedGoods.mpr ⟨i₀, hy1⟩)
            have hne : y ≠ g := Finset.notMem_singleton.mp hy2
            have hne' : y.val ≠ j := fun h => hne (Fin.ext h)
            omega
          · rw [ite_eq_right hii] at hi
            have hlt := (hx y).mp (BundleAllocation.mem_allocatedGoods.mpr ⟨i, hi⟩)
            have hne : y ≠ g := fun h => hii (x.eq_of_mem_bundle (h ▸ hi) hi₀)
            have hne' : y.val ≠ j := fun h => hne (Fin.ext h)
            omega
        · intro hlt
          have hy_alloc := (hx y).mpr (Nat.lt_succ_of_lt hlt)
          obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.mp hy_alloc
          refine ⟨i, ?_⟩
          simp only [xPrev]
          by_cases hii : i = i₀
          · rw [ite_eq_left hii]
            exact Finset.mem_sdiff.mpr ⟨hii ▸ hi, Finset.notMem_singleton.mpr
              (fun h => by subst h; dsimp only [g] at hlt; omega)⟩
          · rw [ite_eq_right hii]; exact hi
      obtain ⟨prev, hprev_mem, hprev_eq⟩ := hcomp xPrev hxPrev_alloc
      have hg_not : g ∉ prev.alloc.allocatedGoods := by
        rw [hprev_eq]; intro hmem; have := (hxPrev_alloc g).mp hmem; dsimp only [g] at this; omega
      refine ⟨prev.assignNext v g hg_not i₀, ?_, ?_⟩
      · refine List.mem_flatMap.mpr ⟨prev, hprev_mem, ?_⟩
        rw [expandState, dite_eq_left hg_not]
        exact List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, rfl⟩
      · ext i y
        simp only [DPState.assignNext, hprev_eq]
        by_cases hii : i = i₀
        · subst hii
          rw [BundleAllocation.giveGood_bundle_self]
          simp only [xPrev, ↓reduceIte, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
          constructor
          · rintro (rfl | ⟨hy, _⟩)
            · exact hi₀
            · exact hy
          · intro hy
            by_cases hyg : y = g
            · exact Or.inl hyg
            · exact Or.inr ⟨hy, hyg⟩
        · rw [BundleAllocation.giveGood_bundle_of_ne _ _ _ hii]
          simp [xPrev, hii]

/-- Single step of `reduceByBucket`: append `st` iff its bucket signature has not been seen yet. -/
private noncomputable def reduceStep {n m : ℕ} (α : ℝ) (acc : List (DPState n m))
    (st : DPState n m) : StepM (List (DPState n m)) :=
  let sig : Fin n → ℕ := fun i => fptasBucket α (st.util i)
  let seen : Bool := acc.any fun prev => decide ((fun i => fptasBucket α (prev.util i)) = sig)
  let cost : ℕ := (acc.length + 1) * (n + 1) + 1
  if seen then ⟨acc, cost⟩ else ⟨acc ++ [st], cost⟩

/-- Step-counted bucket-reduction subroutine `Reduce` (`alg:fptas`, Line 6, `main.tex:546`):
scans the list and keeps the first state from each geometric bucket signature. -/
noncomputable def reduceByBucket {n m : ℕ} (α : ℝ) (L : List (DPState n m)) :
    StepM (List (DPState n m)) :=
  StepM.foldlM (reduceStep α) [] L

/-- Specification of `reduceByBucket`: every input state has a bucket-equivalent survivor in the
output, every output state came from the input, output signatures are pairwise distinct, and
`steps ≤ L.length * ((L.length + 1) * (n + 1) + 2) + 1`. -/
theorem reduceByBucket_spec {n m : ℕ} (α : ℝ) (L : List (DPState n m)) :
    let res := reduceByBucket α L
    (∀ st ∈ res.val, st ∈ L) ∧
    (∀ st ∈ L, ∃ st' ∈ res.val, fptasEquiv α st'.util st.util) ∧
    (res.val.map fun st i => fptasBucket α (st.util i)).Nodup ∧
    res.steps ≤ L.length * ((L.length + 1) * (n + 1) + 2) + 1 := by
  let sig : DPState n m → (Fin n → ℕ) := fun st i => fptasBucket α (st.util i)
  have hinv : ∀ (xs acc : List (DPState n m)),
      (acc.map sig).Nodup →
      let out := (StepM.foldlM (reduceStep α) acc xs).val
      (∀ st ∈ out, st ∈ acc ∨ st ∈ xs) ∧
      (∀ st ∈ acc, ∃ st' ∈ out, sig st' = sig st) ∧
      (∀ st ∈ xs, ∃ st' ∈ out, sig st' = sig st) ∧
      (out.map sig).Nodup ∧
      out.length ≤ acc.length + xs.length ∧
      (StepM.foldlM (reduceStep α) acc xs).steps ≤
        xs.length * ((acc.length + xs.length + 1) * (n + 1) + 2) + 1 := by
    intro xs
    induction xs with
    | nil =>
      intro acc hnd
      refine ⟨fun st h => Or.inl h, fun st h => ⟨st, h, rfl⟩,
        fun _ h => absurd h List.not_mem_nil, hnd, by simp, by simp⟩
    | cons x rest ih =>
      intro acc hnd
      set r := reduceStep α acc x
      have hr_nd : (r.val.map sig).Nodup := by
        dsimp only [r, reduceStep]
        split_ifs with hseen
        · exact hnd
        · rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton _, fun s hs s' hs' heq => ?_⟩
          rw [List.mem_singleton] at hs'
          subst hs'
          obtain ⟨prev, hprev, hpsig⟩ := List.mem_map.mp hs
          apply hseen
          rw [List.any_eq_true]
          exact ⟨prev, hprev, decide_eq_true (hpsig.trans heq)⟩
      have hr_len : r.val.length ≤ acc.length + 1 := by
        dsimp only [r, reduceStep]; split_ifs <;> simp
      have hr_steps : r.steps ≤ (acc.length + 1) * (n + 1) + 1 := by
        dsimp only [r, reduceStep]; split_ifs <;> simp
      obtain ⟨hsub, hacc_rep, hrest_rep, hout_nd, hout_len, hout_steps⟩ := ih r.val hr_nd
      have hr_mem : ∀ st ∈ r.val, st ∈ acc ∨ st = x := fun st hst => by
        dsimp only [r, reduceStep] at hst
        split_ifs at hst
        · exact Or.inl hst
        · rcases List.mem_append.mp hst with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_singleton.mp h2)
      have hacc_in_r : ∀ st ∈ acc, st ∈ r.val := fun st hst => by
        dsimp only [r, reduceStep]; split_ifs
        · exact hst
        · exact List.mem_append_left _ hst
      have hx_rep_r : ∃ st' ∈ r.val, sig st' = sig x := by
        dsimp only [r, reduceStep]
        split_ifs with hseen
        · obtain ⟨prev, hprev, hpeq⟩ := List.any_eq_true.mp hseen
          exact ⟨prev, hprev, of_decide_eq_true hpeq⟩
        · exact ⟨x, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      simp only [StepM.foldlM_cons]
      have hr_eq : reduceStep α acc x = r := rfl
      refine ⟨fun st hst => ?_, fun st hst => hacc_rep st (hacc_in_r st hst), fun st hst => ?_,
        hout_nd, by rw [hr_eq]; simp only [List.length_cons]; omega, ?_⟩
      · rcases hsub st hst with hr | hre
        · rcases hr_mem st hr with ha | rfl
          · exact Or.inl ha
          · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem x hre)
      · rcases List.mem_cons.mp hst with rfl | hre
        · obtain ⟨mid, hmid, hmeq⟩ := hx_rep_r
          obtain ⟨st', hst', hsteq⟩ := hacc_rep mid hmid
          exact ⟨st', hst', hsteq.trans hmeq⟩
        · exact hrest_rep st hre
      · rw [hr_eq]
        simp only [List.length_cons]
        have hmul1 : (r.val.length + rest.length + 1) * (n + 1) ≤
            (acc.length + (rest.length + 1) + 1) * (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hmul2 : rest.length * ((r.val.length + rest.length + 1) * (n + 1) + 2) ≤
            rest.length * ((acc.length + (rest.length + 1) + 1) * (n + 1) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul3 : (acc.length + 1) * (n + 1) ≤
            (acc.length + (rest.length + 1) + 1) * (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hexp : (rest.length + 1) * ((acc.length + (rest.length + 1) + 1) * (n + 1) + 2) =
            rest.length * ((acc.length + (rest.length + 1) + 1) * (n + 1) + 2) +
              ((acc.length + (rest.length + 1) + 1) * (n + 1) + 2) := by ring
        omega
  obtain ⟨hsub, _, hrep, hnd, _, hsteps⟩ := hinv L [] List.nodup_nil
  unfold reduceByBucket
  refine ⟨fun st hst => (hsub st hst).elim (fun h => absurd h List.not_mem_nil) id,
    fun st hst => ?_, hnd, by simpa using hsteps⟩
  obtain ⟨st', hst', heq⟩ := hrep st hst
  exact ⟨st', hst', fun i => congrFun heq i⟩

/-- Cardinality bound on a duplicate-free list of bucket signatures whose coordinates lie in
`{0, ..., K + 1}`: its length is at most `(K + 2) ^ n` (`main.tex:567`). -/
theorem length_le_pow_of_nodup_sigs {n K : ℕ} {α : Type*} (sig : α → (Fin n → ℕ))
    (L : List α) (hnd : (L.map sig).Nodup) (hbdd : ∀ a ∈ L, ∀ i : Fin n, sig a i ≤ K + 1) :
    L.length ≤ (K + 2) ^ n := by
  let f : α → (Fin n → Fin (K + 2)) := fun a i =>
    if h : sig a i < K + 2 then ⟨sig a i, h⟩ else ⟨0, by omega⟩
  have hf_nd : (L.map f).Nodup := by
    rw [List.nodup_iff_injective_getElem] at hnd ⊢
    intro x y hxy
    have hval : (⟨x.val, by simpa using x.isLt⟩ : Fin (L.map sig).length) =
        ⟨y.val, by simpa using y.isLt⟩ := hnd (by
      simp only [List.getElem_map] at hxy ⊢
      funext i
      have hx' := hbdd L[x.val] (List.getElem_mem _) i
      have hy' := hbdd L[y.val] (List.getElem_mem _) i
      have hi := congrFun hxy i
      simp only [f, dite_eq_left (by omega : sig L[x.val] i < K + 2),
        dite_eq_left (by omega : sig L[y.val] i < K + 2), Fin.mk.injEq] at hi
      exact hi)
    exact Fin.ext (Fin.mk.inj hval)
  calc L.length = (L.map f).length := (List.length_map f).symm
    _ = (L.map f).toFinset.card := (List.toFinset_card_of_nodup hf_nd).symm
    _ ≤ Fintype.card (Fin n → Fin (K + 2)) := Finset.card_le_univ _
    _ = (K + 2) ^ n := by simp

/-- Step-counted FPTAS table computation (`alg:fptas`, Lines 1–7, `main.tex:540-547`). -/
noncomputable def fptasTable {n m : ℕ} (v : Fin n → Fin m → ℕ) (α : ℝ) :
    ℕ → StepM (List (DPState n m))
  | 0 => StepM.tick 1 [⟨fun _ => 0, BundleAllocation.empty⟩]
  | j + 1 =>
    if hj : j < m then
      let prev := fptasTable v α j
      let expanded := prev.val.flatMap (expandState v ⟨j, hj⟩)
      let reduced := reduceByBucket α expanded
      ⟨reduced.val, prev.steps + expanded.length * (n + 1) + reduced.steps + 1⟩
    else
      fptasTable v α j

/-- **Algorithm 3** (`alg:fptas`, `main.tex:535-550`): FPTAS for maximizing weighted Nash welfare
for constantly many asymmetric agents with additive integer valuations. -/
noncomputable def fptasSolve {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℕ)
    (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) (ε : ℝ) : StepM (BundleAllocation n m) :=
  let α : ℝ := 1 + ε / (2 * (max m 1 : ℕ))
  let tbl := fptasTable v α m
  let I := natAdditiveInstance v η hη
  let defaultAlloc : BundleAllocation n m := BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩
  let best := StepM.foldlM (fun (cur : BundleAllocation n m) (st : DPState n m) =>
    if I.nashWelfare cur < I.nashWelfare st.alloc then
      StepM.tick (n + 1) st.alloc
    else
      StepM.tick (n + 1) cur
  ) defaultAlloc tbl.val
  ⟨best.val, tbl.steps + best.steps + 1⟩

/-- Inductive invariant of Algorithm 3 (`main.tex:554-558`):
at step `j ≤ m`, every state in `V*_j` is valid at `j`, its size is at most `(K + 2)^n`, and for
every state `st` in the exact table `V_j`, there exists `st* ∈ V*_j` with
`(st*.util i : ℝ) ≥ (st.util i : ℝ) / α^j` for all `i : Fin n`. -/
private theorem fptasTable_spec {n m : ℕ} (v : Fin n → Fin m → ℕ) {α : ℝ} (hα : 1 < α) :
    let K := ⌈Real.logb α ((max (m * maxItemVal v) 1 : ℕ) : ℝ)⌉₊
    ∀ j ≤ m,
      let tbl := fptasTable v α j
      (∀ st ∈ tbl.val, st.ValidAt v j) ∧
      tbl.val.length ≤ (K + 2) ^ n ∧
      (∀ st ∈ pseudoPolyTable v j, ∃ st' ∈ tbl.val,
        ∀ i : Fin n, (st.util i : ℝ) / α ^ j ≤ (st'.util i : ℝ)) ∧
      tbl.steps ≤
        j * (n * (K + 2) ^ n * (n + 1) +
          (n * (K + 2) ^ n) * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) + 1 := by
  intro K j
  have hα0 : 0 < α := by linarith
  induction j with
  | zero =>
    intro _
    refine ⟨fun st hst => ?_, ?_, fun st hst => ?_, by simp [fptasTable]⟩
    · simp only [fptasTable, StepM.tick_val, List.mem_singleton] at hst
      subst hst
      exact ⟨fun g => by simp, fun i => by simp⟩
    · simp only [fptasTable, StepM.tick_val, List.length_singleton]
      exact Nat.one_le_pow _ _ (by omega)
    · simp only [pseudoPolyTable, List.mem_singleton] at hst
      subst hst
      exact ⟨⟨fun _ => 0, BundleAllocation.empty⟩, List.mem_singleton.mpr rfl, fun i => by simp⟩
  | succ j ih =>
    intro hj
    have hjm : j < m := by omega
    obtain ⟨hval_prev, hlen_prev, hdom_prev, hsteps_prev⟩ := ih (by omega)
    simp only [fptasTable, dite_eq_left hjm]
    set prev := fptasTable v α j
    set expanded := prev.val.flatMap (expandState v ⟨j, hjm⟩)
    set reduced := reduceByBucket α expanded
    obtain ⟨hred_sub, hred_cov, hred_nd, hred_steps⟩ := reduceByBucket_spec α expanded
    have hexp_valid : ∀ st ∈ expanded, st.ValidAt v (j + 1) := by
      intro st hst
      obtain ⟨p, hp, hst'⟩ := List.mem_flatMap.mp hst
      have hpv := hval_prev p hp
      have hg : (⟨j, hjm⟩ : Fin m) ∉ p.alloc.allocatedGoods := fun hmem => by
        have := (hpv.1 ⟨j, hjm⟩).mp hmem; dsimp only at this; omega
      simp only [expandState, dite_eq_left hg, List.mem_map, List.mem_finRange, true_and] at hst'
      obtain ⟨i, rfl⟩ := hst'
      exact DPState.validAt_assignNext hpv hjm i
    have hred_valid : ∀ st ∈ reduced.val, st.ValidAt v (j + 1) :=
      fun st hst => hexp_valid st (hred_sub st hst)
    have hred_len : reduced.val.length ≤ (K + 2) ^ n := by
      refine length_le_pow_of_nodup_sigs (fun st i => fptasBucket α (st.util i))
        reduced.val hred_nd fun st hst i => ?_
      have hstv := hred_valid st hst
      rw [hstv.2 i]
      exact fptasBucket_le_ceil hα (bundle_sum_le_mul_maxItemVal v i (st.alloc.bundle i))
    have hexp_len : expanded.length ≤ n * (K + 2) ^ n := by
      have hflat : ∀ (L : List (DPState n m)),
          (L.flatMap (expandState v ⟨j, hjm⟩)).length ≤ L.length * n := by
        intro L
        induction L with
        | nil => simp
        | cons p ps ihL =>
          have hp_le : (expandState v ⟨j, hjm⟩ p).length ≤ n := by
            unfold expandState; split_ifs <;> simp
          simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          omega
      calc expanded.length ≤ prev.val.length * n := hflat prev.val
        _ ≤ (K + 2) ^ n * n := Nat.mul_le_mul_right n hlen_prev
        _ = n * (K + 2) ^ n := Nat.mul_comm _ _
    -- Inductive dominance step (`main.tex:554-558`).
    have hdom_next : ∀ st ∈ pseudoPolyTable v (j + 1), ∃ st' ∈ reduced.val,
        ∀ i : Fin n, (st.util i : ℝ) / α ^ (j + 1) ≤ (st'.util i : ℝ) := by
      intro st hst
      simp only [pseudoPolyTable, dite_eq_left hjm, List.mem_flatMap] at hst
      obtain ⟨w, hw_mem, hst_exp⟩ := hst
      have hw_val : w.ValidAt v j := (pseudoPolyTable_spec v j (by omega)).1 w hw_mem
      have hgw : (⟨j, hjm⟩ : Fin m) ∉ w.alloc.allocatedGoods := fun hmem => by
        have := (hw_val.1 ⟨j, hjm⟩).mp hmem; dsimp only at this; omega
      simp only [expandState, dite_eq_left hgw, List.mem_map, List.mem_finRange,
        true_and] at hst_exp
      obtain ⟨ℓ, rfl⟩ := hst_exp
      obtain ⟨w', hw'_mem, hw'_dom⟩ := hdom_prev w hw_mem
      have hw'_val := hval_prev w' hw'_mem
      have hgw' : (⟨j, hjm⟩ : Fin m) ∉ w'.alloc.allocatedGoods := fun hmem => by
        have := (hw'_val.1 ⟨j, hjm⟩).mp hmem; dsimp only at this; omega
      let cand := w'.assignNext v ⟨j, hjm⟩ hgw' ℓ
      have hcand_mem : cand ∈ expanded := by
        refine List.mem_flatMap.mpr ⟨w', hw'_mem, ?_⟩
        simp only [expandState, dite_eq_left hgw', List.mem_map]
        exact ⟨ℓ, List.mem_finRange ℓ, rfl⟩
      obtain ⟨st', hst'_mem, hst'_eqv⟩ := hred_cov cand hcand_mem
      refine ⟨st', hst'_mem, fun i => ?_⟩
      have hratio := div_le_of_fptasBucket_eq hα (hst'_eqv i)
      have hpow_pos : 0 < α ^ j := pow_pos hα0 j
      have hα_ge1 : 1 ≤ α ^ j := one_le_pow₀ hα.le
      by_cases hiℓ : i = ℓ
      · subst hiℓ
        simp only [DPState.assignNext, cand, ↓reduceIte, Nat.cast_add] at hratio ⊢
        have hstep1 : ((w.util i : ℝ) + (v i ⟨j, hjm⟩ : ℝ)) / α ^ (j + 1) ≤
            ((w'.util i : ℝ) + (v i ⟨j, hjm⟩ : ℝ)) / α := by
          rw [pow_succ, ← div_div]
          apply div_le_div_of_nonneg_right _ hα0.le
          rw [add_div]
          have hv_le : (v i ⟨j, hjm⟩ : ℝ) / α ^ j ≤ (v i ⟨j, hjm⟩ : ℝ) :=
            div_le_self (Nat.cast_nonneg _) hα_ge1
          linarith [hw'_dom i]
        exact hstep1.trans hratio
      · simp only [DPState.assignNext, cand, ite_eq_right hiℓ] at hratio ⊢
        rw [pow_succ, ← div_div]
        exact (div_le_div_of_nonneg_right (hw'_dom i) hα0.le).trans hratio
    -- Step bound.
    have hstep_bound : prev.steps + expanded.length * (n + 1) + reduced.steps + 1 ≤
        (j + 1) * (n * (K + 2) ^ n * (n + 1) +
          n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) + 1 := by
      have h1 : expanded.length * (n + 1) ≤ n * (K + 2) ^ n * (n + 1) :=
        Nat.mul_le_mul_right _ hexp_len
      have h2 : expanded.length * ((expanded.length + 1) * (n + 1) + 2) ≤
          n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) :=
        Nat.mul_le_mul hexp_len (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 2)
      have h3 : (j + 1) * (n * (K + 2) ^ n * (n + 1) +
          n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) =
          j * (n * (K + 2) ^ n * (n + 1) +
            n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) +
          (n * (K + 2) ^ n * (n + 1) +
            n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) := by ring
      have hp : prev.steps ≤ j * (n * (K + 2) ^ n * (n + 1) +
          n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) + 2) + 1 := hsteps_prev
      have hr : reduced.steps ≤ expanded.length * ((expanded.length + 1) * (n + 1) + 2) + 1 :=
        hred_steps
      omega
    exact ⟨hred_valid, hred_len, hdom_next, hstep_bound⟩

/-- **Theorem 6** (`thm:fptas`, `main.tex:507`): For any `n ≥ 1` asymmetric agents with integer
additive valuations `v : Fin n → Fin m → ℕ`, positive weights `η`, and `ε ∈ (0, 1)`, Algorithm 3
(`fptasSolve`) returns a complete allocation achieving at least `(1 - ε)` times the optimal Nash
welfare, running in `O(m * n^3 * (K + 2)^(2n))` elementary operations where
`K ≤ ⌈(1 + 2m / ε) * log (max (m * v_max) 1)⌉` (an FPTAS for constant `n`). -/
theorem theorem_fptas {n m : ℕ} (hn : 0 < n) (v : Fin n → Fin m → ℕ)
    (η : Fin n → ℝ) (hη : ∀ i, 0 < η i) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let I := natAdditiveInstance v η hη
    let res := fptasSolve hn v η hη ε
    let K := ⌈(1 + 2 * (max m 1 : ℕ) / ε) * Real.log ((max (m * maxItemVal v) 1 : ℕ) : ℝ)⌉₊
    I.IsApproxMNW (1 - ε) res.val ∧
    res.steps ≤
      (m + 1) * (n * (K + 2) ^ n * (n + 1) +
        n * (K + 2) ^ n * ((n * (K + 2) ^ n + 1) * (n + 1) + 2) +
        (K + 2) ^ n * (n + 2) + 4) + 2 := by
  intro I res K
  set m' : ℕ := max m 1
  have hm' : 0 < m' := lt_of_lt_of_le zero_lt_one (le_max_right m 1)
  have hm'R : (0 : ℝ) < m' := Nat.cast_pos.mpr hm'
  set α : ℝ := 1 + ε / (2 * (m' : ℝ))
  have hα : 1 < α := by simp only [α]; linarith [div_pos hε0 (mul_pos two_pos hm'R)]
  have hα0 : 0 < α := by linarith
  set K₀ := ⌈Real.logb α ((max (m * maxItemVal v) 1 : ℕ) : ℝ)⌉₊
  -- Prove `K₀ ≤ K` (`main.tex:568`).
  have hK_le : K₀ ≤ K := by
    apply Nat.ceil_mono
    rw [Real.logb]
    have hM_ge1 : (1 : ℝ) ≤ ((max (m * maxItemVal v) 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_right (m * maxItemVal v) 1
    have hlogM : 0 ≤ Real.log ((max (m * maxItemVal v) 1 : ℕ) : ℝ) := Real.log_nonneg hM_ge1
    have hinv := inv_log_one_add_le (div_pos hε0 (mul_pos two_pos hm'R))
    have heq_rhs : 1 + 1 / (ε / (2 * (m' : ℝ))) = 1 + 2 * (m' : ℝ) / ε := by
      field_simp [hε0.ne', hm'R.ne']
    rw [heq_rhs] at hinv
    have hmul := mul_le_mul_of_nonneg_right hinv hlogM
    have hdiv_eq : Real.log ((max (m * maxItemVal v) 1 : ℕ) : ℝ) / Real.log α =
        (1 / Real.log α) * Real.log ((max (m * maxItemVal v) 1 : ℕ) : ℝ) := by ring
    linarith
  obtain ⟨hval_m, hlen_m, hdom_m, hsteps_m⟩ := fptasTable_spec v hα m le_rfl
  -- Analyze the final `foldlM` scan of `fptasSolve`.
  set defaultAlloc : BundleAllocation n m := BundleAllocation.ofAssignment fun _ => ⟨0, hn⟩
  let pickStep : BundleAllocation n m → DPState n m → StepM (BundleAllocation n m) :=
    fun cur st =>
      if I.nashWelfare cur < I.nashWelfare st.alloc then StepM.tick (n + 1) st.alloc
      else StepM.tick (n + 1) cur
  have hscan : ∀ (L : List (DPState n m)) (init : BundleAllocation n m),
      init.IsComplete →
      (∀ st ∈ L, st.alloc.IsComplete) →
      let best := StepM.foldlM pickStep init L
      best.val.IsComplete ∧
      I.nashWelfare init ≤ I.nashWelfare best.val ∧
      (∀ st ∈ L, I.nashWelfare st.alloc ≤ I.nashWelfare best.val) ∧
      best.steps ≤ L.length * (n + 2) + 1 := by
    intro L
    induction L with
    | nil =>
      intro init hinit _
      exact ⟨hinit, le_rfl, fun _ h => absurd h List.not_mem_nil, by simp⟩
    | cons a rest ih =>
      intro init hinit hcomp
      have ha_comp : a.alloc.IsComplete := hcomp a List.mem_cons_self
      set next := (pickStep init a).val
      have hnext_comp : next.IsComplete := by
        dsimp only [next, pickStep]; split_ifs <;> assumption
      have hinit_le_next : I.nashWelfare init ≤ I.nashWelfare next := by
        dsimp only [next, pickStep]
        split_ifs with hlt
        · exact hlt.le
        · exact le_rfl
      have ha_le_next : I.nashWelfare a.alloc ≤ I.nashWelfare next := by
        dsimp only [next, pickStep]
        split_ifs with hlt
        · exact le_rfl
        · exact not_lt.mp hlt
      obtain ⟨hb_comp, hnext_le_b, hrest_le_b, hb_steps⟩ :=
        ih next hnext_comp (fun st hst => hcomp st (List.mem_cons_of_mem a hst))
      have hpick_steps : (pickStep init a).steps = n + 1 := by
        dsimp only [pickStep]; split_ifs <;> rfl
      simp only [StepM.foldlM_cons, List.length_cons]
      refine ⟨hb_comp, hinit_le_next.trans hnext_le_b, fun st hst => ?_, ?_⟩
      · rcases List.mem_cons.mp hst with rfl | hre
        · exact ha_le_next.trans hnext_le_b
        · exact hrest_le_b st hre
      · have hexp : (rest.length + 1) * (n + 2) = rest.length * (n + 2) + (n + 2) := by ring
        have hstep_eq : (StepM.foldlM pickStep (pickStep init a).val rest).steps =
            (StepM.foldlM pickStep next rest).steps := rfl
        omega
  have hall_comp : ∀ st ∈ (fptasTable v α m).val, st.alloc.IsComplete := fun st hst => by
    rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ]
    ext g
    simp [(hval_m st hst).1 g, g.isLt]
  obtain ⟨hbest_comp, _, hbest_max, hbest_steps⟩ :=
    hscan (fptasTable v α m).val defaultAlloc (BundleAllocation.isComplete_ofAssignment _) hall_comp
  refine ⟨⟨hbest_comp, fun y hy => ?_⟩, ?_⟩
  · -- Approximation ratio: `y` appears in `pseudoPolyTable v m`, dominated by `st' ∈ V*_m`.
    have hy_alloc : ∀ g : Fin m, g ∈ y.allocatedGoods ↔ g.val < m := fun g => by
      rw [BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.mp hy]; simp [g.isLt]
    obtain ⟨st, hst_mem, hst_alloc⟩ := (pseudoPolyTable_spec v m le_rfl).2 y hy_alloc
    have hst_val := (pseudoPolyTable_spec v m le_rfl).1 st hst_mem
    obtain ⟨st', hst'_mem, hst'_dom⟩ := hdom_m st hst_mem
    have hst'_val := hval_m st' hst'_mem
    have hutil_le : ∀ i : Fin n,
        (1 / α ^ m) * I.val.val i (y.bundle i) ≤ I.val.val i (st'.alloc.bundle i) := by
      intro i
      rw [natAdditiveInstance_val, natAdditiveInstance_val, ← hst'_val.2 i,
        ← hst_alloc, ← hst_val.2 i, one_div, inv_mul_eq_div]
      exact hst'_dom i
    have hscale_nw : (1 / α ^ m) * I.nashWelfare y ≤ I.nashWelfare st'.alloc :=
      I.mul_nashWelfare_le_of_mul_val_le (by positivity) hutil_le
    -- Compare `(1 - ε) ≤ 1 / (1 + ε) ≤ 1 / α^m`.
    have hαm_le : α ^ m ≤ 1 + ε := by
      have hm_le : m ≤ m' := le_max_left m 1
      calc α ^ m ≤ α ^ m' := pow_le_pow_right₀ hα.le hm_le
        _ ≤ 1 + ε := one_add_div_two_mul_pow_le hm' hε0 hε1.le
    have h1sub_le : 1 - ε ≤ 1 / α ^ m := by
      have h1 : 1 - ε ≤ 1 / (1 + ε) := by
        rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε)]
        nlinarith
      have h2 : 1 / (1 + ε) ≤ 1 / α ^ m :=
        one_div_le_one_div_of_le (pow_pos hα0 m) hαm_le
      exact h1.trans h2
    calc (1 - ε) * I.nashWelfare y
        ≤ (1 / α ^ m) * I.nashWelfare y :=
          mul_le_mul_of_nonneg_right h1sub_le (I.nashWelfare_nonneg y)
      _ ≤ I.nashWelfare st'.alloc := hscale_nw
      _ ≤ I.nashWelfare res.val := hbest_max st' hst'_mem
  · -- Running time bound.
    have hpow_mono : (K₀ + 2) ^ n ≤ (K + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    set A₀ := (K₀ + 2) ^ n
    set A := (K + 2) ^ n
    have h1 : n * A₀ * (n + 1) ≤ n * A * (n + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_mono)
    have h2 : n * A₀ * ((n * A₀ + 1) * (n + 1) + 2) ≤ n * A * ((n * A + 1) * (n + 1) + 2) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow_mono)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ hpow_mono) 1)) 2)
    have h3 : (fptasTable v α m).val.length * (n + 2) ≤ A * (n + 2) :=
      Nat.mul_le_mul_right _ (hlen_m.trans hpow_mono)
    have h4 : m * (n * A₀ * (n + 1) + n * A₀ * ((n * A₀ + 1) * (n + 1) + 2) + 2) ≤
        m * (n * A * (n + 1) + n * A * ((n * A + 1) * (n + 1) + 2) + A * (n + 2) + 4) :=
      Nat.mul_le_mul_left m (by omega)
    have h5 : (m + 1) * (n * A * (n + 1) + n * A * ((n * A + 1) * (n + 1) + 2) +
          A * (n + 2) + 4) =
        m * (n * A * (n + 1) + n * A * ((n * A + 1) * (n + 1) + 2) + A * (n + 2) + 4) +
        (n * A * (n + 1) + n * A * ((n * A + 1) * (n + 1) + 2) + A * (n + 2) + 4) := by ring
    change (fptasTable v α m).steps +
      (StepM.foldlM pickStep defaultAlloc (fptasTable v α m).val).steps + 1 ≤ _
    omega

end Papers.arxiv_2112_10199
