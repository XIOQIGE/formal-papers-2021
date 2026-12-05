module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.Defs
public import Papers.arxiv_2104_01777.AdditiveHeuristic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2104_01777.PolygonDecomposition
import Papers.arxiv_2104_01777.EarOps
import Papers.arxiv_2104_01777.AdditiveTheorems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Tight `< 1/3` Relative Error Bound and Theorem 5.3 for the Additive Heuristic

This module establishes the universal sharp relative error bound `< 1/3` for the $O(n)$ additive
polygon triangulation heuristic `heuristicOptimumPolygon` (Section 5 of `arXiv:2104.01777`,
`main.tex:720-759`) together with Theorem 5.3 (extremal strictly monotone polygons, exact cost and
error-ratio formulas, uniqueness of the smallest extremal 5-gon, and tightness up to `1/3`,
including with pairwise distinct positive weights).

## Main definitions

- `monotoneWorstWeight`: the canonical two-level monotone weight assignment on `Fin n` (`n ≥ 5`)
  assigning `t * x` to the two adjacent middle vertices `⌊n/2⌋` and `⌊n/2⌋ + 1` and `x` to all
  other vertices (`main.tex:723-738`).

## Main results

- `additiveWeight_add_const`: shifting every vertex weight by a constant `x` adds
  `3 * (n - 2) * x` to every triangulation weight.
- `additiveWeight_fan_eq`: closed-form additive weight of `Triangulation.fan n hn`.
- `interval_miracle_one`, `interval_miracle_two`, `polygon_miracle_one`, `polygon_miracle_two`:
  exact inductive lower bounds comparing the fan weight to any triangulation weight on non-popping
  reduced polygons.
- `heuristicOptimumPolygon_error_bound_le`: universal sharp relative error bound
  `(W_H - W_opt) / W_opt ≤ (t - 1) / (3 * (t + 2))` for all `n ≥ 3` and `w : Fin n → ℝ` with
  `x ≤ w i ≤ t * x` (`x > 0`, `t ≥ 1`).
- `heuristicOptimumPolygon_error_lt_one_third`: for every `n ≥ 3` and every positive
  `w : Fin n → ℝ`, `0 ≤ (W_H - W_opt) / W_opt < 1 / 3`.
- `heuristicOptimumPolygon_monotoneWorstWeight_cost`, `optWeight_monotoneWorstWeight`,
  `theorem_5_3_error_formula`: exact formulas for `C`, `C_opt`, and
  `E = (t - 1) / (3 * t + 3 + 3 * (n - 4))` (`main.tex:745-755`).
- `theorem_5_3_smallest_extremal_five`: characterizes the smallest extremal polygon (`n = 5`,
  `![x, x, t * x, t * x, x]`).
- `theorem_5_3_tendsto_one_third`, `theorem_5_3_exact_attains`,
  `theorem_5_3_tight_distinct_weights`: tightness of the `1 / 3` upper bound (`main.tex:757-758`).

## References

- Thong Le and Dan Gusfield, *Matrix Chain Multiplication and Polygon Triangulation Revisited and
  Generalized*, `arXiv:2104.01777`, Section 5 (Theorem 5.3, `main.tex:720-759`).
- T. C. Hu and M. T. Shing, *An $O(n)$ algorithm to find a near-optimum partition of a convex
  polygon*, J. Algorithms 2 (1981), 122–138.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Apex Weight Decomposition, Constant Shifts, and Fan Weights -/

/-- Exact weight decomposition of a triangulation `T` at the unique apex `m` on `(0, n - 1)`. -/
private theorem triangulationWeight_apex_decomp {n : ℕ} (hn : 3 ≤ n) (f : TriangleWeightFn)
    (w : Fin n → ℝ) (T : Triangulation n) (m : Fin n)
    (hm1 : 0 < m.val) (hm2 : m.val + 1 < n)
    (h0m : T.isEdge ⟨0, by omega⟩ m) (hmn : T.isEdge m ⟨n - 1, by omega⟩) :
    triangulationWeight f w T =
      f.val (w ⟨0, by omega⟩) (w m) (w ⟨n - 1, by omega⟩) +
      (if hL : 2 ≤ m.val then
        triangulationWeight f (w ∘ leftEmb m.val m.isLt) (T.splitLeft m.val hL m.isLt h0m)
      else 0) +
      (if hR : m.val + 2 < n then
        triangulationWeight f (w ∘ tailEmb m.val m.isLt) (T.splitTail m.val hR hmn)
      else 0) := by
  rw [triangulationWeight_eq_sum,
    Triangulation.triangles_eq_apex_decomp hn T m hm1 hm2 h0m hmn]
  set Lset := if hL : 2 ≤ m.val then
    (T.splitLeft m.val hL m.isLt h0m).triangles.image
      (fun t ↦ (leftEmb m.val m.isLt t.1, leftEmb m.val m.isLt t.2.1,
        leftEmb m.val m.isLt t.2.2)) else ∅
  set Rset := if hR : m.val + 2 < n then
    (T.splitTail m.val hR hmn).triangles.image
      (fun t ↦ (tailEmb m.val m.isLt t.1, tailEmb m.val m.isLt t.2.1,
        tailEmb m.val m.isLt t.2.2)) else ∅
  have hnotMem : (⟨0, by omega⟩, m, ⟨n - 1, by omega⟩) ∉ Lset ∪ Rset := by
    simp only [Finset.mem_union, not_or]
    constructor
    · intro h
      dsimp [Lset] at h; split_ifs at h with hL
      · rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
        have hc := congrArg (fun p ↦ p.2.2.val) heq
        simp only [leftEmb_val] at hc; have := t.2.2.isLt; omega
      · simp at h
    · intro h
      dsimp [Rset] at h; split_ifs at h with hR
      · rcases Finset.mem_image.mp h with ⟨t, _, heq⟩
        have ha := congrArg (fun p ↦ p.1.val) heq
        simp only [tailEmb_val] at ha; omega
      · simp at h
  have hdisj : Disjoint Lset Rset := by
    rw [Finset.disjoint_left]
    intro t htL htR
    dsimp [Lset] at htL; dsimp [Rset] at htR
    split_ifs at htL with hL <;> split_ifs at htR with hR
    · rcases Finset.mem_image.mp htL with ⟨⟨t1, t2, t3⟩, htL', rfl⟩
      rcases Finset.mem_image.mp htR with ⟨tR, _, heq⟩
      rw [Triangulation.mem_triangles_iff] at htL'
      have ha := congrArg (fun p ↦ p.1.val) heq
      simp only [leftEmb_val, tailEmb_val] at ha
      have : t1.val < t2.val := htL'.1
      have : t2.val < t3.val := htL'.2.1
      have := t3.isLt; omega
    · simp at htR
    · simp at htL
    · simp at htL
  rw [Finset.sum_insert hnotMem, Finset.sum_union hdisj, add_assoc]
  congr 1
  congr 1
  · dsimp [Lset]; split_ifs with hL
    · rw [Finset.sum_image, triangulationWeight_eq_sum]
      · rfl
      · intro x _ y _ h
        rw [Prod.mk.injEq, Prod.mk.injEq] at h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp at h
        have hi := (leftEmb m.val m.isLt).injective
        rw [hi h.1, hi h.2.1, hi h.2.2]
    · simp
  · dsimp [Rset]; split_ifs with hR
    · rw [Finset.sum_image, triangulationWeight_eq_sum]
      · rfl
      · intro x _ y _ h
        rw [Prod.mk.injEq, Prod.mk.injEq] at h
        rcases x with ⟨x1, x2, x3⟩; rcases y with ⟨y1, y2, y3⟩
        dsimp at h
        have hi := (tailEmb m.val m.isLt).injective
        rw [hi h.1, hi h.2.1, hi h.2.2]
    · simp

/-- Shifting every vertex weight by a constant `x` adds `3 * (n - 2) * x` to the additive weight
of every triangulation `T` of `P(n)`. -/
theorem additiveWeight_add_const {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (d : Fin n → ℝ)
    (T : Triangulation n) :
    triangulationWeight additiveWeight (fun i ↦ x + d i) T =
      3 * ((n - 2 : ℕ) : ℝ) * x + triangulationWeight additiveWeight d T := by
  rw [triangulationWeight_eq_sum, triangulationWeight_eq_sum]
  have hterm : ∀ t : Fin n × Fin n × Fin n,
      additiveWeight.val (x + d t.1) (x + d t.2.1) (x + d t.2.2) =
        3 * x + additiveWeight.val (d t.1) (d t.2.1) (d t.2.2) := by
    intro t; simp only [additiveWeight_val]; ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Triangulation.card_triangles hn T, nsmul_eq_mul]
  ring

/-- Shifting every vertex weight by a constant `x` adds `3 * (n - 2) * x` to `optWeight`. -/
theorem optWeight_additive_add_const {n : ℕ} (hn : 3 ≤ n) (x : ℝ) (d : Fin n → ℝ) :
    optWeight additiveWeight (fun i ↦ x + d i) hn =
      3 * ((n - 2 : ℕ) : ℝ) * x + optWeight additiveWeight d hn := by
  obtain ⟨T1, hT1⟩ := exists_isOptimal additiveWeight (fun i ↦ x + d i) hn
  obtain ⟨T2, hT2⟩ := exists_isOptimal additiveWeight d hn
  have h1 := (isOptimal_iff_weight_eq additiveWeight (fun i ↦ x + d i) hn T1).mp hT1
  have h2 := (isOptimal_iff_weight_eq additiveWeight d hn T2).mp hT2
  have hle1 : optWeight additiveWeight (fun i ↦ x + d i) hn ≤
      3 * ((n - 2 : ℕ) : ℝ) * x + optWeight additiveWeight d hn := by
    have := optWeight_le additiveWeight (fun i ↦ x + d i) hn T2
    rw [additiveWeight_add_const hn x d T2, h2] at this
    exact this
  have hle2 : 3 * ((n - 2 : ℕ) : ℝ) * x + optWeight additiveWeight d hn ≤
      optWeight additiveWeight (fun i ↦ x + d i) hn := by
    have := optWeight_le additiveWeight d hn T1
    have hshift := additiveWeight_add_const hn x d T1
    linarith
  linarith

/-- Sum of interior vertex weights strictly between `0` and `k - 1`. -/
def interiorSum {k : ℕ} (g : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, if 0 < j.val ∧ j.val + 1 < k then g j else 0

/-- Sum of vertex weights at indices `2 ≤ j < m - 1` (interior to the fan from `0`). -/
def fanMidSum {m : ℕ} (d : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, if 2 ≤ j.val ∧ j.val + 1 < m then d j else 0

/-- Closed-form additive weight of `Triangulation.fan m hm` (`m ≥ 3`):
`((m - 2 : ℕ) : ℝ) * w 0 + w 1 + w (m - 1) + 2 * fanMidSum w`. -/
theorem additiveWeight_fan_eq {m : ℕ} (hm : 3 ≤ m) (w : Fin m → ℝ) :
    triangulationWeight additiveWeight w (Triangulation.fan m hm) =
      ((m - 2 : ℕ) : ℝ) * w ⟨0, by omega⟩ + w ⟨1, by omega⟩ + w ⟨m - 1, by omega⟩ +
        2 * fanMidSum w := by
  rw [Triangulation.additiveWeight_eq_sum_triangleCount]
  have hfilt : ∀ v : Fin m,
      (Finset.univ.filter (fun y : Fin m ↦ s(v, y) ∈ (Triangulation.fan m hm).diags)).card =
        if v.val = 0 then m - 3
        else if 2 ≤ v.val ∧ v.val + 1 < m then 1 else 0 := by
    intro v
    by_cases hv0 : v.val = 0
    · have hveq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hveq]
      simp only [↓reduceIte]
      have hset : Finset.univ.filter
          (fun y : Fin m ↦ s(⟨0, by omega⟩, y) ∈ (Triangulation.fan m hm).diags) =
          Finset.univ.filter (fun y : Fin m ↦ 2 ≤ y.val ∧ y.val + 1 < m) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Triangulation.diags_fan,
          Finset.mem_image]
        constructor
        · rintro ⟨k, hk, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, rfl⟩ | ⟨h1, _⟩
          · exact hk
          · have := congrArg Fin.val h1; dsimp at this; omega
        · intro hy; exact ⟨y, hy, rfl⟩
      rw [hset]
      have hbij : (Finset.univ.filter (fun y : Fin m ↦ 2 ≤ y.val ∧ y.val + 1 < m)).card =
          (Finset.Ico 2 (m - 1)).card := by
        refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      rw [hbij, Nat.card_Ico]; omega
    · simp only [hv0, ↓reduceIte]
      by_cases hmid : 2 ≤ v.val ∧ v.val + 1 < m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmid h)]
        have hset : Finset.univ.filter
            (fun y : Fin m ↦ s(v, y) ∈ (Triangulation.fan m hm).diags) =
            {(⟨0, by omega⟩ : Fin m)} := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Triangulation.diags_fan, Finset.mem_image]
          constructor
          · rintro ⟨k, hk, heq⟩
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, _⟩ | ⟨h0y, rfl⟩
            · have := congrArg Fin.val h1; dsimp at this; omega
            · exact h0y.symm
          · rintro rfl; exact ⟨v, hmid, Sym2.eq_swap⟩
        rw [hset, Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmid)]
        have hset : Finset.univ.filter
            (fun y : Fin m ↦ s(v, y) ∈ (Triangulation.fan m hm).diags) = ∅ := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Triangulation.diags_fan, Finset.mem_image, not_exists, not_and]
          intro k hk heq
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
          · have := congrArg Fin.val h1; dsimp at this; omega
          · rw [← h2] at hmid; exact hmid hk
        rw [hset, Finset.card_empty]
  have htc : ∀ u : Fin m, ((Triangulation.fan m hm).triangleCount u : ℝ) * w u =
      (if u.val = 0 then ((m - 2 : ℕ) : ℝ) * w u else 0) +
      (if u.val = 1 then w u else 0) +
      (if u.val = m - 1 then w u else 0) +
      (if 2 ≤ u.val ∧ u.val + 1 < m then 2 * w u else 0) := by
    intro u
    rw [Triangulation.triangleCount_eq_internalDegree_add_one hm,
      Triangulation.internalDegree_eq_card, hfilt u]
    have hult := u.isLt
    have hsub : ((m - 3 : ℕ) : ℝ) + 1 = ((m - 2 : ℕ) : ℝ) := by
      exact_mod_cast (show m - 3 + 1 = m - 2 by omega)
    split_ifs <;> first
      | omega
      | (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; rw [hsub]; ring)
      | (simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero]; ring)
  simp_rw [htc]
  simp only [Finset.sum_add_distrib]
  have hs0 : (∑ u : Fin m, if u.val = 0 then ((m - 2 : ℕ) : ℝ) * w u else 0) =
      ((m - 2 : ℕ) : ℝ) * w ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs1 : (∑ u : Fin m, if u.val = 1 then w u else 0) = w ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsm : (∑ u : Fin m, if u.val = m - 1 then w u else 0) = w ⟨m - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨m - 1, by omega⟩]
    · simp
    · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsmid : (∑ u : Fin m, if 2 ≤ u.val ∧ u.val + 1 < m then 2 * w u else 0) =
      2 * fanMidSum w := by
    unfold fanMidSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  rw [hs0, hs1, hsm, hsmid]

/-! ### Section 2: Splitting Identities for `interiorSum` and `fanMidSum` -/

/-- Reindexing the suffix sum `{j | c < j ∧ j + 1 < k}` via `tailEmb c`. -/
private theorem sum_tailEmb_interior {k : ℕ} (g : Fin k → ℝ) (c : Fin k) :
    ∑ j : Fin k, (if c.val < j.val ∧ j.val + 1 < k then g j else 0) =
      interiorSum (g ∘ tailEmb c.val c.isLt) := by
  unfold interiorSum
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj ↦ ⟨j.val - c.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
    (fun j hj ↦ ?_) (fun a ha b hb h ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    have hv : a.val - c.val = b.val - c.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨tailEmb c.val c.isLt i, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, tailEmb_val]; omega
    · ext; simp [tailEmb_val]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    dsimp only [Function.comp_apply]
    congr 1; ext; simp [tailEmb_val]; omega

/-- Splitting `interiorSum g` at an interior apex `c` (`0 < c.val`, `c.val + 1 < k`). -/
private theorem interiorSum_split {k : ℕ} (g : Fin k → ℝ) (c : Fin k)
    (hc1 : 0 < c.val) (hc2 : c.val + 1 < k) :
    interiorSum g =
      (if _hL : 2 ≤ c.val then interiorSum (g ∘ leftEmb c.val c.isLt) else 0) +
      g c +
      (if _hR : c.val + 2 < k then interiorSum (g ∘ tailEmb c.val c.isLt) else 0) := by
  unfold interiorSum
  have hsplit : ∀ j : Fin k, (if 0 < j.val ∧ j.val + 1 < k then g j else 0) =
      (if 0 < j.val ∧ j.val < c.val then g j else 0) +
      (if j = c then g j else 0) +
      (if c.val < j.val ∧ j.val + 1 < k then g j else 0) := by
    intro j
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · split_ifs with hL
      · rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_bij (fun j hj ↦ ⟨j.val, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
          (fun j hj ↦ ?_) (fun a _ b _ h ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
        · exact Fin.ext (by simpa using congrArg Fin.val h)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨leftEmb c.val c.isLt i, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftEmb_val]; omega
          · ext; simp [leftEmb_val]
        · rfl
      · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
    · rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ c) h
  · split_ifs with hR
    · exact sum_tailEmb_interior g c
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)

/-- When `c.val = 1`, `fanMidSum d` equals `interiorSum (d ∘ tailEmb c.val c.isLt)`. -/
private theorem fanMidSum_eq_interiorSum_tailOne {m : ℕ} (d : Fin m → ℝ)
    (c : Fin m) (hc : c.val = 1) :
    fanMidSum d = interiorSum (d ∘ tailEmb c.val c.isLt) := by
  rw [← sum_tailEmb_interior d c]
  unfold fanMidSum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : (2 ≤ j.val ∧ j.val + 1 < m) ↔ (c.val < j.val ∧ j.val + 1 < m) := by omega
  simp only [hiff]

/-- Splitting `fanMidSum d` at an apex `c` with `2 ≤ c.val` and `c.val + 1 < m`. -/
private theorem fanMidSum_split {m : ℕ} (d : Fin m → ℝ) (c : Fin m)
    (hc1 : 2 ≤ c.val) (hc2 : c.val + 1 < m) :
    fanMidSum d =
      fanMidSum (d ∘ leftEmb c.val c.isLt) +
      d c +
      (if _hR : c.val + 2 < m then interiorSum (d ∘ tailEmb c.val c.isLt) else 0) := by
  unfold fanMidSum
  have hsplit : ∀ j : Fin m, (if 2 ≤ j.val ∧ j.val + 1 < m then d j else 0) =
      (if 2 ≤ j.val ∧ j.val < c.val then d j else 0) +
      (if j = c then d j else 0) +
      (if c.val < j.val ∧ j.val + 1 < m then d j else 0) := by
    intro j
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | ring
  simp_rw [hsplit]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    · rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun j hj ↦ ⟨j.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩)
        (fun j hj ↦ ?_) (fun a _ b _ h ↦ ?_) (fun i hi ↦ ?_) (fun j _ ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega
      · exact Fin.ext (by simpa using congrArg Fin.val h)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨leftEmb c.val c.isLt i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftEmb_val]; omega
        · ext; simp [leftEmb_val]
      · rfl
    · rw [Finset.sum_eq_single c]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ c) h
  · split_ifs with hR
    · exact sum_tailEmb_interior d c
    · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)

/-! ### Section 3: Interval and Polygon Miracle Lemmas -/

/-- The local non-popping inequality is preserved under `leftEmb`. -/
private theorem nonPop_leftEmb {k : ℕ} (g : Fin k → ℝ) (c : Fin k) {lo : ℕ}
    (hnp : ∀ j : ℕ, lo ≤ j → (hj : j + 1 < k) →
      g ⟨j, by omega⟩ ≤ g ⟨j - 1, by omega⟩ + g ⟨j + 1, hj⟩) :
    ∀ j : ℕ, lo ≤ j → (hj : j + 1 < c.val + 1) →
      (g ∘ leftEmb c.val c.isLt) ⟨j, by omega⟩ ≤
        (g ∘ leftEmb c.val c.isLt) ⟨j - 1, by omega⟩ +
        (g ∘ leftEmb c.val c.isLt) ⟨j + 1, hj⟩ := by
  intro j hj1 hj2
  have h1 := hnp j hj1 (by omega)
  have e1 : leftEmb c.val c.isLt ⟨j, by omega⟩ = ⟨j, by omega⟩ := Fin.ext (leftEmb_val _ _)
  have e2 : leftEmb c.val c.isLt ⟨j - 1, by omega⟩ = ⟨j - 1, by omega⟩ := Fin.ext (leftEmb_val _ _)
  have e3 : leftEmb c.val c.isLt ⟨j + 1, hj2⟩ = ⟨j + 1, by omega⟩ := Fin.ext (leftEmb_val _ _)
  simpa only [Function.comp_apply, e1, e2, e3] using h1

/-- The local non-popping inequality is preserved under `tailEmb`. -/
private theorem nonPop_tailEmb {k : ℕ} (g : Fin k → ℝ) (c : Fin k) {lo : ℕ} (hlo : lo ≤ c.val + 1)
    (hnp : ∀ j : ℕ, lo ≤ j → (hj : j + 1 < k) →
      g ⟨j, by omega⟩ ≤ g ⟨j - 1, by omega⟩ + g ⟨j + 1, hj⟩) :
    ∀ j : ℕ, 1 ≤ j → (hj : j + 1 < k - c.val) →
      (g ∘ tailEmb c.val c.isLt) ⟨j, by omega⟩ ≤
        (g ∘ tailEmb c.val c.isLt) ⟨j - 1, by omega⟩ +
        (g ∘ tailEmb c.val c.isLt) ⟨j + 1, hj⟩ := by
  intro j hj1 hj2
  have h1 := hnp (c.val + j) (by omega) (by omega)
  have e1 : tailEmb c.val c.isLt ⟨j, by omega⟩ = ⟨c.val + j, by omega⟩ :=
    Fin.ext (tailEmb_val _ _)
  have e2 : tailEmb c.val c.isLt ⟨j - 1, by omega⟩ = ⟨c.val + j - 1, by omega⟩ :=
    Fin.ext (by simp [tailEmb_val]; omega)
  have e3 : tailEmb c.val c.isLt ⟨j + 1, hj2⟩ = ⟨c.val + j + 1, by omega⟩ :=
    Fin.ext (by simp [tailEmb_val]; omega)
  simpa only [Function.comp_apply, e1, e2, e3] using h1

/-- **Interval Miracle Lemma 1**: On any `k`-gon (`k ≥ 3`) with nonnegative weights `g` satisfying
the local non-popping inequality `g j ≤ g (j - 1) + g (j + 1)` at every interior vertex
`1 ≤ j < k - 1`, every triangulation `T` satisfies
`2 * g 0 + 2 * g (k - 1) + 6 * interiorSum g ≤ 4 * triangulationWeight additiveWeight g T`. -/
theorem interval_miracle_one {k : ℕ} (hk : 3 ≤ k) (g : Fin k → ℝ)
    (hnn : ∀ i : Fin k, 0 ≤ g i)
    (hnp : ∀ j : ℕ, 1 ≤ j → (hj : j + 1 < k) →
      g ⟨j, by omega⟩ ≤ g ⟨j - 1, by omega⟩ + g ⟨j + 1, hj⟩)
    (T : Triangulation k) :
    2 * g ⟨0, by omega⟩ + 2 * g ⟨k - 1, by omega⟩ + 6 * interiorSum g ≤
      4 * triangulationWeight additiveWeight g T := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk3 : k = 3
    · subst hk3
      have hT : T = Triangulation.fan 3 (by omega) := by
        ext d; rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      rw [hT, triangulationWeight_fan_three]
      have hint : interiorSum g = g ⟨1, by omega⟩ := by
        unfold interiorSum; rw [Fin.sum_univ_three]; simp
      rw [hint]
      have h1 : g 1 ≤ g 0 + g 2 := hnp 1 le_rfl (by omega)
      change 2 * g 0 + 2 * g 2 + 6 * g 1 ≤ 4 * (g 0 + g 1 + g 2)
      linarith
    · obtain ⟨c, ⟨hc1, hc2, h0c, hck⟩, _⟩ := Triangulation.exists_unique_apex hk T
      have hwt := triangulationWeight_apex_decomp hk additiveWeight g T c hc1 hc2 h0c hck
      have hsum := interiorSum_split g c hc1 hc2
      simp only [additiveWeight_val] at hwt
      have hg0 : 0 ≤ g ⟨0, by omega⟩ := hnn _
      have hgc : 0 ≤ g c := hnn c
      have hgk : 0 ≤ g ⟨k - 1, by omega⟩ := hnn _
      by_cases hL : 2 ≤ c.val
      · have hihL := ih (c.val + 1) (by omega) (by omega) (g ∘ leftEmb c.val c.isLt)
          (fun i ↦ hnn _) (nonPop_leftEmb g c hnp) (T.splitLeft c.val hL c.isLt h0c)
        have hL0 : (g ∘ leftEmb c.val c.isLt) ⟨0, by omega⟩ = g ⟨0, by omega⟩ :=
          congrArg g (Fin.ext (leftEmb_val _ _))
        have hLc : (g ∘ leftEmb c.val c.isLt) ⟨c.val + 1 - 1, by omega⟩ = g c :=
          congrArg g (Fin.ext (by simp [leftEmb_val]))
        rw [hL0, hLc] at hihL
        by_cases hR : c.val + 2 < k
        · have hihR := ih (k - c.val) (by omega) (by omega) (g ∘ tailEmb c.val c.isLt)
            (fun i ↦ hnn _) (nonPop_tailEmb g c (by omega) hnp) (T.splitTail c.val hR hck)
          have hR0 : (g ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = g c :=
            congrArg g (Fin.ext (by simp [tailEmb_val]))
          have hRk : (g ∘ tailEmb c.val c.isLt) ⟨k - c.val - 1, by omega⟩ =
              g ⟨k - 1, by omega⟩ :=
            congrArg g (Fin.ext (by simp [tailEmb_val]; omega))
          rw [hR0, hRk] at hihR
          simp only [hL, hR, ↓reduceDIte] at hwt hsum
          linarith
        · simp only [hL, hR, ↓reduceDIte, add_zero] at hwt hsum
          linarith
      · have hR : c.val + 2 < k := by omega
        have hihR := ih (k - c.val) (by omega) (by omega) (g ∘ tailEmb c.val c.isLt)
          (fun i ↦ hnn _) (nonPop_tailEmb g c (by omega) hnp) (T.splitTail c.val hR hck)
        have hR0 : (g ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = g c :=
          congrArg g (Fin.ext (by simp [tailEmb_val]))
        have hRk : (g ∘ tailEmb c.val c.isLt) ⟨k - c.val - 1, by omega⟩ =
            g ⟨k - 1, by omega⟩ :=
          congrArg g (Fin.ext (by simp [tailEmb_val]; omega))
        rw [hR0, hRk] at hihR
        simp only [hL, hR, ↓reduceDIte, add_zero, zero_add] at hwt hsum
        linarith

/-- **Interval Miracle Lemma 2**: Under the same hypotheses plus `g i ≤ M` for all `i`,
every triangulation `T` satisfies
`2 * g 0 + 2 * g (k - 1) + 6 * interiorSum g ≤ 3 * W(T) + (k - 1) * M`. -/
theorem interval_miracle_two {k : ℕ} (hk : 3 ≤ k) (g : Fin k → ℝ) (M : ℝ)
    (hnn : ∀ i : Fin k, 0 ≤ g i) (hle : ∀ i : Fin k, g i ≤ M)
    (hnp : ∀ j : ℕ, 1 ≤ j → (hj : j + 1 < k) →
      g ⟨j, by omega⟩ ≤ g ⟨j - 1, by omega⟩ + g ⟨j + 1, hj⟩)
    (T : Triangulation k) :
    2 * g ⟨0, by omega⟩ + 2 * g ⟨k - 1, by omega⟩ + 6 * interiorSum g ≤
      3 * triangulationWeight additiveWeight g T + ((k - 1 : ℕ) : ℝ) * M := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk3 : k = 3
    · subst hk3
      have hT : T = Triangulation.fan 3 (by omega) := by
        ext d; rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      rw [hT, triangulationWeight_fan_three]
      have hint : interiorSum g = g ⟨1, by omega⟩ := by
        unfold interiorSum; rw [Fin.sum_univ_three]; simp
      rw [hint]
      have h1 : g 1 ≤ g 0 + g 2 := hnp 1 le_rfl (by omega)
      have hM1 := hle 1
      change 2 * g 0 + 2 * g 2 + 6 * g 1 ≤ 3 * (g 0 + g 1 + g 2) + ((3 - 1 : ℕ) : ℝ) * M
      norm_num
      linarith
    · obtain ⟨c, ⟨hc1, hc2, h0c, hck⟩, _⟩ := Triangulation.exists_unique_apex hk T
      have hwt := triangulationWeight_apex_decomp hk additiveWeight g T c hc1 hc2 h0c hck
      have hsum := interiorSum_split g c hc1 hc2
      simp only [additiveWeight_val] at hwt
      have hg0 : 0 ≤ g ⟨0, by omega⟩ := hnn _
      have hgc : 0 ≤ g c := hnn c
      have hgcM : g c ≤ M := hle c
      have hgk : 0 ≤ g ⟨k - 1, by omega⟩ := hnn _
      by_cases hL : 2 ≤ c.val
      · have hihL := ih (c.val + 1) (by omega) (by omega) (g ∘ leftEmb c.val c.isLt)
          (fun i ↦ hnn _) (fun i ↦ hle _) (nonPop_leftEmb g c hnp)
          (T.splitLeft c.val hL c.isLt h0c)
        have hL0 : (g ∘ leftEmb c.val c.isLt) ⟨0, by omega⟩ = g ⟨0, by omega⟩ :=
          congrArg g (Fin.ext (leftEmb_val _ _))
        have hLc : (g ∘ leftEmb c.val c.isLt) ⟨c.val + 1 - 1, by omega⟩ = g c :=
          congrArg g (Fin.ext (by simp [leftEmb_val]))
        rw [hL0, hLc] at hihL
        by_cases hR : c.val + 2 < k
        · have hihR := ih (k - c.val) (by omega) (by omega) (g ∘ tailEmb c.val c.isLt)
            (fun i ↦ hnn _) (fun i ↦ hle _) (nonPop_tailEmb g c (by omega) hnp)
            (T.splitTail c.val hR hck)
          have hR0 : (g ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = g c :=
            congrArg g (Fin.ext (by simp [tailEmb_val]))
          have hRk : (g ∘ tailEmb c.val c.isLt) ⟨k - c.val - 1, by omega⟩ =
              g ⟨k - 1, by omega⟩ :=
            congrArg g (Fin.ext (by simp [tailEmb_val]; omega))
          rw [hR0, hRk] at hihR
          have hnat : ((c.val + 1 - 1 : ℕ) : ℝ) + ((k - c.val - 1 : ℕ) : ℝ) =
              ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show c.val + 1 - 1 + (k - c.val - 1) = k - 1 by omega)
          simp only [hL, hR, ↓reduceDIte] at hwt hsum
          nlinarith
        · have hnat : ((c.val + 1 - 1 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show c.val + 1 - 1 + 1 = k - 1 by omega)
          simp only [hL, hR, ↓reduceDIte, add_zero] at hwt hsum
          nlinarith
      · have hR : c.val + 2 < k := by omega
        have hihR := ih (k - c.val) (by omega) (by omega) (g ∘ tailEmb c.val c.isLt)
          (fun i ↦ hnn _) (fun i ↦ hle _) (nonPop_tailEmb g c (by omega) hnp)
          (T.splitTail c.val hR hck)
        have hR0 : (g ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = g c :=
          congrArg g (Fin.ext (by simp [tailEmb_val]))
        have hRk : (g ∘ tailEmb c.val c.isLt) ⟨k - c.val - 1, by omega⟩ =
            g ⟨k - 1, by omega⟩ :=
          congrArg g (Fin.ext (by simp [tailEmb_val]; omega))
        rw [hR0, hRk] at hihR
        have hnat : ((k - c.val - 1 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show k - c.val - 1 + 1 = k - 1 by omega)
        simp only [hL, hR, ↓reduceDIte, add_zero, zero_add] at hwt hsum
        nlinarith

/-- **Polygon Miracle Lemma 1**: On any ear-free reduced `m`-gon (`m ≥ 3`) with `d 0 = 0`,
`0 ≤ d i`, and non-popping condition `d j ≤ d (j - 1) + d (j + 1)` for `2 ≤ j < m - 1`,
every triangulation `T` satisfies
`3 * W(fan m, d) + d 1 + d (m - 1) ≤ 4 * W(T, d)`. -/
theorem polygon_miracle_one {m : ℕ} (hm : 3 ≤ m) (d : Fin m → ℝ)
    (hd0 : d ⟨0, by omega⟩ = 0) (hnn : ∀ i : Fin m, 0 ≤ d i)
    (hnp : ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < m) →
      d ⟨j, by omega⟩ ≤ d ⟨j - 1, by omega⟩ + d ⟨j + 1, hj⟩)
    (T : Triangulation m) :
    3 * triangulationWeight additiveWeight d (Triangulation.fan m hm) +
        d ⟨1, by omega⟩ + d ⟨m - 1, by omega⟩ ≤
      4 * triangulationWeight additiveWeight d T := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm3 : m = 3
    · subst hm3
      have hT : T = Triangulation.fan 3 (by omega) := by
        ext e; rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      rw [hT, triangulationWeight_fan_three]
      have hd0' : d 0 = 0 := hd0
      change 3 * (d 0 + d 1 + d 2) + d 1 + d 2 ≤ 4 * (d 0 + d 1 + d 2)
      linarith
    · obtain ⟨c, ⟨hc1, hc2, h0c, hcm⟩, _⟩ := Triangulation.exists_unique_apex hm T
      have hwt := triangulationWeight_apex_decomp hm additiveWeight d T c hc1 hc2 h0c hcm
      have hfan := additiveWeight_fan_eq hm d
      simp only [additiveWeight_val, hd0, mul_zero, zero_add] at hwt hfan
      have hd1 : 0 ≤ d ⟨1, by omega⟩ := hnn _
      have hdc : 0 ≤ d c := hnn c
      have hdm : 0 ≤ d ⟨m - 1, by omega⟩ := hnn _
      by_cases hL : 2 ≤ c.val
      · have hihL := ih (c.val + 1) (by omega) (by omega) (d ∘ leftEmb c.val c.isLt)
          hd0 (fun i ↦ hnn _) (nonPop_leftEmb d c hnp) (T.splitLeft c.val hL c.isLt h0c)
        have hfanL := additiveWeight_fan_eq (by omega : 3 ≤ c.val + 1) (d ∘ leftEmb c.val c.isLt)
        have hL0 : (d ∘ leftEmb c.val c.isLt) ⟨0, by omega⟩ = 0 := hd0
        have hL1 : (d ∘ leftEmb c.val c.isLt) ⟨1, by omega⟩ = d ⟨1, by omega⟩ :=
          congrArg d (Fin.ext (leftEmb_val _ _))
        have hLc : (d ∘ leftEmb c.val c.isLt) ⟨c.val + 1 - 1, by omega⟩ = d c :=
          congrArg d (Fin.ext (by simp [leftEmb_val]))
        rw [hL0, hL1, hLc, mul_zero, zero_add] at hfanL
        rw [hL1, hLc, hfanL] at hihL
        have hsum := fanMidSum_split d c hL hc2
        by_cases hR : c.val + 2 < m
        · have hintR := interval_miracle_one (by omega : 3 ≤ m - c.val)
            (d ∘ tailEmb c.val c.isLt) (fun i ↦ hnn _) (nonPop_tailEmb d c (by omega) hnp)
            (T.splitTail c.val hR hcm)
          have hR0 : (d ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = d c :=
            congrArg d (Fin.ext (by simp [tailEmb_val]))
          have hRm : (d ∘ tailEmb c.val c.isLt) ⟨m - c.val - 1, by omega⟩ =
              d ⟨m - 1, by omega⟩ :=
            congrArg d (Fin.ext (by simp [tailEmb_val]; omega))
          rw [hR0, hRm] at hintR
          simp only [hL, hR, ↓reduceDIte] at hwt hsum
          linarith
        · simp only [hL, hR, ↓reduceDIte, add_zero] at hwt hsum
          linarith
      · have hc1_eq : c.val = 1 := by omega
        have hdc_eq : d c = d ⟨1, by omega⟩ := congrArg d (Fin.ext hc1_eq)
        have hR : c.val + 2 < m := by omega
        have hintR := interval_miracle_one (by omega : 3 ≤ m - c.val)
          (d ∘ tailEmb c.val c.isLt) (fun i ↦ hnn _) (nonPop_tailEmb d c (by omega) hnp)
          (T.splitTail c.val hR hcm)
        have hR0 : (d ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = d ⟨1, by omega⟩ :=
          congrArg d (Fin.ext (by simp [tailEmb_val, hc1_eq]))
        have hRm : (d ∘ tailEmb c.val c.isLt) ⟨m - c.val - 1, by omega⟩ =
            d ⟨m - 1, by omega⟩ :=
          congrArg d (Fin.ext (by simp [tailEmb_val]; omega))
        rw [hR0, hRm] at hintR
        have hsum : fanMidSum d = interiorSum (d ∘ tailEmb c.val c.isLt) :=
          fanMidSum_eq_interiorSum_tailOne d c hc1_eq
        simp only [hL, hR, ↓reduceDIte, add_zero] at hwt
        linarith

/-- **Polygon Miracle Lemma 2**: Under the same hypotheses plus `d i ≤ M` for all `i` (`0 ≤ M`),
every triangulation `T` satisfies
`3 * W(fan m, d) ≤ 3 * W(T, d) + (m - 2) * M`. -/
theorem polygon_miracle_two {m : ℕ} (hm : 3 ≤ m) (d : Fin m → ℝ) (M : ℝ)
    (hd0 : d ⟨0, by omega⟩ = 0) (hnn : ∀ i : Fin m, 0 ≤ d i) (hle : ∀ i : Fin m, d i ≤ M)
    (hnp : ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < m) →
      d ⟨j, by omega⟩ ≤ d ⟨j - 1, by omega⟩ + d ⟨j + 1, hj⟩)
    (T : Triangulation m) :
    3 * triangulationWeight additiveWeight d (Triangulation.fan m hm) ≤
      3 * triangulationWeight additiveWeight d T + ((m - 2 : ℕ) : ℝ) * M := by
  have hM : 0 ≤ M := le_trans (hnn ⟨0, by omega⟩) (hle ⟨0, by omega⟩)
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm3 : m = 3
    · subst hm3
      have hT : T = Triangulation.fan 3 (by omega) := by
        ext e; rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
      rw [hT]; norm_num; linarith
    · obtain ⟨c, ⟨hc1, hc2, h0c, hcm⟩, _⟩ := Triangulation.exists_unique_apex hm T
      have hwt := triangulationWeight_apex_decomp hm additiveWeight d T c hc1 hc2 h0c hcm
      have hfan := additiveWeight_fan_eq hm d
      simp only [additiveWeight_val, hd0, mul_zero, zero_add] at hwt hfan
      have hd1 : 0 ≤ d ⟨1, by omega⟩ := hnn _
      have hdc : 0 ≤ d c := hnn c
      have hdm : 0 ≤ d ⟨m - 1, by omega⟩ := hnn _
      by_cases hL : 2 ≤ c.val
      · have hihL := ih (c.val + 1) (by omega) (by omega) (d ∘ leftEmb c.val c.isLt)
          hd0 (fun i ↦ hnn _) (fun i ↦ hle _) (nonPop_leftEmb d c hnp)
          (T.splitLeft c.val hL c.isLt h0c)
        have hfanL := additiveWeight_fan_eq (by omega : 3 ≤ c.val + 1) (d ∘ leftEmb c.val c.isLt)
        have hL0 : (d ∘ leftEmb c.val c.isLt) ⟨0, by omega⟩ = 0 := hd0
        have hL1 : (d ∘ leftEmb c.val c.isLt) ⟨1, by omega⟩ = d ⟨1, by omega⟩ :=
          congrArg d (Fin.ext (leftEmb_val _ _))
        have hLc : (d ∘ leftEmb c.val c.isLt) ⟨c.val + 1 - 1, by omega⟩ = d c :=
          congrArg d (Fin.ext (by simp [leftEmb_val]))
        rw [hL0, hL1, hLc, mul_zero, zero_add] at hfanL
        rw [hfanL] at hihL
        have hsum := fanMidSum_split d c hL hc2
        by_cases hR : c.val + 2 < m
        · have hintR := interval_miracle_two (by omega : 3 ≤ m - c.val)
            (d ∘ tailEmb c.val c.isLt) M (fun i ↦ hnn _) (fun i ↦ hle _)
            (nonPop_tailEmb d c (by omega) hnp) (T.splitTail c.val hR hcm)
          have hR0 : (d ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = d c :=
            congrArg d (Fin.ext (by simp [tailEmb_val]))
          have hRm : (d ∘ tailEmb c.val c.isLt) ⟨m - c.val - 1, by omega⟩ =
              d ⟨m - 1, by omega⟩ :=
            congrArg d (Fin.ext (by simp [tailEmb_val]; omega))
          rw [hR0, hRm] at hintR
          have hnat : ((c.val + 1 - 2 : ℕ) : ℝ) + ((m - c.val - 1 : ℕ) : ℝ) =
              ((m - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show c.val + 1 - 2 + (m - c.val - 1) = m - 2 by omega)
          simp only [hL, hR, ↓reduceDIte] at hwt hsum
          nlinarith
        · have hnat : ((c.val + 1 - 2 : ℕ) : ℝ) + 1 = ((m - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show c.val + 1 - 2 + 1 = m - 2 by omega)
          simp only [hL, hR, ↓reduceDIte, add_zero] at hwt hsum
          nlinarith
      · have hc1_eq : c.val = 1 := by omega
        have hdc_eq : d c = d ⟨1, by omega⟩ := congrArg d (Fin.ext hc1_eq)
        have hR : c.val + 2 < m := by omega
        have hintR := interval_miracle_two (by omega : 3 ≤ m - c.val)
          (d ∘ tailEmb c.val c.isLt) M (fun i ↦ hnn _) (fun i ↦ hle _)
          (nonPop_tailEmb d c (by omega) hnp) (T.splitTail c.val hR hcm)
        have hR0 : (d ∘ tailEmb c.val c.isLt) ⟨0, by omega⟩ = d ⟨1, by omega⟩ :=
          congrArg d (Fin.ext (by simp [tailEmb_val, hc1_eq]))
        have hRm : (d ∘ tailEmb c.val c.isLt) ⟨m - c.val - 1, by omega⟩ =
            d ⟨m - 1, by omega⟩ :=
          congrArg d (Fin.ext (by simp [tailEmb_val]; omega))
        rw [hR0, hRm] at hintR
        have hsum : fanMidSum d = interiorSum (d ∘ tailEmb c.val c.isLt) :=
          fanMidSum_eq_interiorSum_tailOne d c hc1_eq
        have hnat : ((m - c.val - 1 : ℕ) : ℝ) = ((m - 2 : ℕ) : ℝ) := by
          exact_mod_cast (show m - c.val - 1 = m - 2 by omega)
        simp only [hL, hR, ↓reduceDIte, add_zero] at hwt
        nlinarith

/-! ### Section 4: Universal Sharp `< 1/3` Relative Error Bound -/

/-- Helper: `0 < optWeight additiveWeight w hn` whenever every vertex weight is positive. -/
theorem optWeight_additive_pos {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    0 < optWeight additiveWeight w hn := by
  obtain ⟨T, hT⟩ := exists_isOptimal additiveWeight w hn
  rw [← (isOptimal_iff_weight_eq additiveWeight w hn T).mp hT, triangulationWeight_eq_sum]
  have hne : T.triangles.Nonempty := by
    rw [← Finset.card_pos, Triangulation.card_triangles hn T]; omega
  refine Finset.sum_pos (fun t _ ↦ ?_) hne
  simp only [additiveWeight_val]
  linarith [hw t.1, hw t.2.1, hw t.2.2]

/-- **Universal Sharp Relative Error Bound (`main.tex:753-756`)**:
For every `n ≥ 3`, `x > 0`, `t ≥ 1`, and `w : Fin n → ℝ` with `x ≤ w i ≤ t * x` for all `i`,
the relative error of `heuristicOptimumPolygon` satisfies
`(W_H - W_opt) / W_opt ≤ (t - 1) / (3 * (t + 2))`. -/
theorem heuristicOptimumPolygon_error_bound_le {n : ℕ} (hn : 3 ≤ n) {x t : ℝ}
    (hx : 0 < x) (ht : 1 ≤ t) {w : Fin n → ℝ} (hw : ∀ i : Fin n, x ≤ w i ∧ w i ≤ t * x) :
    (triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret -
        optWeight additiveWeight w hn) / optWeight additiveWeight w hn ≤
      (t - 1) / (3 * (t + 2)) := by
  have hw_pos : ∀ i, 0 < w i := fun i ↦ lt_of_lt_of_le hx (hw i).1
  have hopt_pos : 0 < optWeight additiveWeight w hn := optWeight_additive_pos hn hw_pos
  obtain ⟨m, hm, _, w_red, earCost, hrange, hmin0, hear_nn, hwt, hopt, hnp, _⟩ :=
    heuristicOptimumPolygon_decomp hn w
  have hear : 0 ≤ earCost := hear_nn fun u ↦ le_of_lt (hw_pos u)
  set x0 : ℝ := w_red ⟨0, by omega⟩
  have hx0_ge : x ≤ x0 := by
    obtain ⟨j, hj⟩ := hrange ⟨0, by omega⟩; rw [show x0 = w j from hj]; exact (hw j).1
  have hx0_pos : 0 < x0 := lt_of_lt_of_le hx hx0_ge
  have hx0_le : x0 ≤ t * x := by
    obtain ⟨j, hj⟩ := hrange ⟨0, by omega⟩; rw [show x0 = w j from hj]; exact (hw j).2
  set M : ℝ := t * x - x0
  have hM_nn : 0 ≤ M := by linarith
  let d : Fin m → ℝ := fun i ↦ w_red i - x0
  have hd0 : d ⟨0, by omega⟩ = 0 := sub_self x0
  have hd_nn : ∀ i : Fin m, 0 ≤ d i := fun i ↦ by
    obtain ⟨j, hj⟩ := hrange i
    dsimp [d]; linarith [hmin0 j]
  have hd_le : ∀ i : Fin m, d i ≤ M := fun i ↦ by
    obtain ⟨j, hj⟩ := hrange i
    dsimp [d, M]; linarith [(hw j).2]
  have hd_np : ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < m) →
      d ⟨j, by omega⟩ ≤ d ⟨j - 1, by omega⟩ + d ⟨j + 1, hj⟩ := fun j hj1 hj2 ↦ by
    dsimp [d]; linarith [hnp j hj1 hj2]
  have hw_eq : w_red = fun i ↦ x0 + d i := funext fun i ↦ by dsimp [d]; ring
  obtain ⟨T_opt, hT_opt⟩ := exists_isOptimal additiveWeight d hm
  have hT_opt_eq := (isOptimal_iff_weight_eq additiveWeight d hm T_opt).mp hT_opt
  have hF_shift : triangulationWeight additiveWeight w_red (Triangulation.fan m hm) =
      3 * ((m - 2 : ℕ) : ℝ) * x0 +
        triangulationWeight additiveWeight d (Triangulation.fan m hm) := by
    rw [hw_eq]; exact additiveWeight_add_const hm x0 d (Triangulation.fan m hm)
  have hO_shift : optWeight additiveWeight w_red hm =
      3 * ((m - 2 : ℕ) : ℝ) * x0 + triangulationWeight additiveWeight d T_opt := by
    rw [hw_eq, optWeight_additive_add_const hm x0 d, hT_opt_eq]
  have hm1 := polygon_miracle_one hm d hd0 hd_nn hd_np T_opt
  have hm2 := polygon_miracle_two hm d M hd0 hd_nn hd_le hd_np T_opt
  set F := triangulationWeight additiveWeight d (Triangulation.fan m hm)
  set G := triangulationWeight additiveWeight d T_opt
  set Δ := F - G
  have hΔ_nn : 0 ≤ Δ := by
    have := optWeight_le additiveWeight d hm (Triangulation.fan m hm)
    dsimp [Δ, F, G]; linarith [hT_opt_eq]
  have h3Δ_G : 3 * Δ ≤ G := by
    have hd1 : 0 ≤ d ⟨1, by omega⟩ := hd_nn _
    have hdm : 0 ≤ d ⟨m - 1, by omega⟩ := hd_nn _
    dsimp [Δ]; linarith
  have h3Δ_M : 3 * Δ ≤ ((m - 2 : ℕ) : ℝ) * M := by dsimp [Δ]; linarith
  have hcomb : (3 * M + 9 * x0) * Δ ≤ M * optWeight additiveWeight w hn := by
    have h1 : 3 * M * Δ ≤ M * G := by nlinarith
    have h2 : 9 * x0 * Δ ≤ M * (3 * ((m - 2 : ℕ) : ℝ) * x0) := by nlinarith
    have h3 : 3 * ((m - 2 : ℕ) : ℝ) * x0 + G ≤ optWeight additiveWeight w hn := by linarith
    nlinarith
  have hratio_mono : M * (3 * (t + 2)) ≤ (t - 1) * (3 * M + 9 * x0) := by
    have : (t - 1) * (3 * M + 9 * x0) - M * (3 * (t + 2)) = 9 * t * (x0 - x) := by
      dsimp [M]; ring
    nlinarith
  have hden1 : 0 < 3 * M + 9 * x0 := by linarith
  have hden2 : 0 < 3 * (t + 2) := by linarith
  rw [div_le_div_iff₀ hopt_pos hden2]
  have hdiff : triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret -
      optWeight additiveWeight w hn = Δ := by dsimp [Δ, F, G]; linarith
  rw [hdiff]
  nlinarith

/-- **Universal Strict `< 1/3` Relative Error Bound (`main.tex:755`)**:
For every `n ≥ 3` and every positive weight vector `w : Fin n → ℝ`, the heuristic relative error
lies in `[0, 1/3)`. -/
theorem heuristicOptimumPolygon_error_lt_one_third {n : ℕ} (hn : 3 ≤ n) {w : Fin n → ℝ}
    (hw : ∀ i : Fin n, 0 < w i) :
    0 ≤ (triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret -
        optWeight additiveWeight w hn) / optWeight additiveWeight w hn ∧
    (triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret -
        optWeight additiveWeight w hn) / optWeight additiveWeight w hn < 1 / 3 := by
  have hopt_pos : 0 < optWeight additiveWeight w hn := optWeight_additive_pos hn hw
  have hle_opt : optWeight additiveWeight w hn ≤
      triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret :=
    optWeight_le additiveWeight w hn _
  refine ⟨div_nonneg (sub_nonneg.mpr hle_opt) hopt_pos.le, ?_⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨imin, _, himin⟩ := Finset.exists_min_image Finset.univ w hne
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image Finset.univ w hne
  set x := w imin
  have hx : 0 < x := hw imin
  set t := w imax / x
  have ht : 1 ≤ t := by
    rw [le_div_iff₀ hx, one_mul]
    exact himin imax (Finset.mem_univ _)
  have hbounds : ∀ i : Fin n, x ≤ w i ∧ w i ≤ t * x := fun i ↦
    ⟨himin i (Finset.mem_univ _), by
      rw [div_mul_cancel₀ _ hx.ne']; exact himax i (Finset.mem_univ _)⟩
  have hbound := heuristicOptimumPolygon_error_bound_le hn hx ht hbounds
  have hlt : (t - 1) / (3 * (t + 2)) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  exact lt_of_le_of_lt hbound hlt

/-! ### Section 5: Theorem 5.3 — Extremal Monotone Polygons and Exact Formulas -/

/-- The canonical two-level monotone weight assignment on `P(n)` (`n ≥ 5`, `main.tex:723-738`):
vertices `⌊n/2⌋` and `⌊n/2⌋ + 1` have weight `t * x`, and all other vertices have weight `x`. -/
def monotoneWorstWeight (n : ℕ) (x t : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val = n / 2 ∨ i.val = n / 2 + 1 then t * x else x

theorem monotoneWorstWeight_apply {n : ℕ} (x t : ℝ) (i : Fin n) :
    monotoneWorstWeight n x t i =
      if i.val = n / 2 ∨ i.val = n / 2 + 1 then t * x else x := by
  rfl

/-- `monotoneWorstWeight n x t` is unimodal / monotone along both clockwise and counterclockwise
chains from `0` to the peak pair `{⌊n/2⌋, ⌊n/2⌋ + 1}` (`main.tex:724-737`). -/
theorem monotoneWorstWeight_monotone {n : ℕ} {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    (∀ i j : Fin n, i.val ≤ j.val → j.val ≤ n / 2 →
      monotoneWorstWeight n x t i ≤ monotoneWorstWeight n x t j) ∧
    (∀ i j : Fin n, n / 2 + 1 ≤ i.val → i.val ≤ j.val →
      monotoneWorstWeight n x t j ≤ monotoneWorstWeight n x t i) := by
  have hxt : x ≤ t * x := by nlinarith
  constructor
  · intro i j hij hj
    simp only [monotoneWorstWeight_apply]
    split_ifs <;> first | exact le_rfl | exact hxt | omega
  · intro i j hi hij
    simp only [monotoneWorstWeight_apply]
    split_ifs <;> first | exact le_rfl | exact hxt | omega

/-- On `monotoneWorstWeight n x t` (`n ≥ 5`, `x > 0`, `t ≥ 1`), the heuristic pops zero ears
and returns `Triangulation.fan n hn`, with exact cost
`C = (2 * t + 1) * x + 2 * (t + 2) * x + 3 * (n - 5) * x` (`main.tex:746`). -/
theorem heuristicOptimumPolygon_monotoneWorstWeight_cost {n : ℕ} (hn : 5 ≤ n) {x t : ℝ}
    (hx : 0 < x) (ht : 1 ≤ t) :
    (heuristicOptimumPolygon (by omega) (monotoneWorstWeight n x t)).ret =
      Triangulation.fan n (by omega) ∧
    triangulationWeight additiveWeight (monotoneWorstWeight n x t)
        (heuristicOptimumPolygon (by omega) (monotoneWorstWeight n x t)).ret =
      (2 * t + 1) * x + 2 * (t + 2) * x + 3 * ((n - 5 : ℕ) : ℝ) * x := by
  set w := monotoneWorstWeight n x t
  have hxt : x ≤ t * x := by nlinarith
  have hw0 : w ⟨0, by omega⟩ = x := by
    dsimp only [w]; rw [monotoneWorstWeight_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> dsimp at h <;> omega
  have hmin0 : ∀ u : Fin n, w ⟨0, by omega⟩ ≤ w u := fun u ↦ by
    rw [hw0]; dsimp only [w]; rw [monotoneWorstWeight_apply]; split_ifs <;> linarith
  have hnonpop : ∀ k : ℕ, 2 ≤ k → (hk : k + 1 < n) →
      w ⟨0, by omega⟩ + w ⟨k, by omega⟩ ≤ w ⟨k - 1, by omega⟩ + w ⟨k + 1, hk⟩ := by
    intro k hk1 hk2
    rw [hw0]
    simp only [w, monotoneWorstWeight_apply]
    split_ifs <;> first | linarith | omega
  have hT_eq : (heuristicOptimumPolygon (by omega) w).ret = Triangulation.fan n (by omega) :=
    heuristicOptimumPolygon_eq_fan_of_nonPop (by omega) hmin0 hnonpop
  refine ⟨hT_eq, ?_⟩
  rw [hT_eq, additiveWeight_fan_eq (by omega) w]
  have hw1 : w ⟨1, by omega⟩ = x := by
    dsimp only [w]; rw [monotoneWorstWeight_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> dsimp at h <;> omega
  have hwm : w ⟨n - 1, by omega⟩ = x := by
    dsimp only [w]; rw [monotoneWorstWeight_apply]
    exact ite_eq_right_iff.mpr fun h ↦ by rcases h with h | h <;> dsimp at h <;> omega
  rw [hw0, hw1, hwm]
  have hmid : fanMidSum w = 2 * (t * x) + ((n - 5 : ℕ) : ℝ) * x := by
    unfold fanMidSum
    have hsplit : ∀ j : Fin n, (if 2 ≤ j.val ∧ j.val + 1 < n then w j else 0) =
        (if j.val = n / 2 ∨ j.val = n / 2 + 1 then (t - 1) * x else 0) +
        (if 2 ≤ j.val ∧ j.val + 1 < n then x else 0) := by
      intro j
      simp only [w, monotoneWorstWeight_apply]
      split_ifs <;> first | omega | ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have hpk_sum : (∑ j : Fin n, if j.val = n / 2 ∨ j.val = n / 2 + 1 then (t - 1) * x else 0) =
        2 * ((t - 1) * x) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : Finset.univ.filter (fun j : Fin n ↦ j.val = n / 2 ∨ j.val = n / 2 + 1) =
          {⟨n / 2, by omega⟩, ⟨n / 2 + 1, by omega⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
      rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      norm_num
    have hcnt_sum : (∑ j : Fin n, if 2 ≤ j.val ∧ j.val + 1 < n then x else 0) =
        ((n - 3 : ℕ) : ℝ) * x := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hbij : (Finset.univ.filter (fun j : Fin n ↦ 2 ≤ j.val ∧ j.val + 1 < n)).card =
          (Finset.Ico 2 (n - 1)).card := by
        refine Finset.card_bij (fun y _ ↦ y.val) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          rw [Finset.mem_Ico]; omega
        · rw [Finset.mem_Ico] at hk
          exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
            rfl⟩
      rw [hbij, Nat.card_Ico]
      congr 1
    rw [hpk_sum, hcnt_sum]
    have hnat : ((n - 3 : ℕ) : ℝ) = ((n - 5 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show n - 3 = n - 5 + 2 by omega)
    rw [hnat]; ring
  rw [hmid]
  have hnat2 : ((n - 2 : ℕ) : ℝ) = ((n - 5 : ℕ) : ℝ) + 3 := by
    exact_mod_cast (show n - 2 = n - 5 + 3 by omega)
  rw [hnat2]; ring

/-- On `monotoneWorstWeight n x t` (`n ≥ 5`, `x > 0`, `t ≥ 1`), the exact optimal additive
triangulation weight is `C_opt = (2 * t + 1) * x + (t + 2) * x + 3 * (n - 4) * x`
(`main.tex:747`). -/
theorem optWeight_monotoneWorstWeight {n : ℕ} (hn : 5 ≤ n) {x t : ℝ}
    (hx : 0 < x) (ht : 1 ≤ t) :
    optWeight additiveWeight (monotoneWorstWeight n x t) (by omega) =
      (2 * t + 1) * x + (t + 2) * x + 3 * ((n - 4 : ℕ) : ℝ) * x := by
  set w := monotoneWorstWeight n x t
  set M : ℝ := (t - 1) * x
  have hM : 0 ≤ M := mul_nonneg (by linarith) hx.le
  let d : Fin n → ℝ := fun i ↦ if i.val = n / 2 ∨ i.val = n / 2 + 1 then M else 0
  have hw_eq : w = fun i ↦ x + d i := funext fun i ↦ by
    simp only [w, d, M, monotoneWorstWeight_apply]; split_ifs <;> ring
  rw [hw_eq, optWeight_additive_add_const (by omega) x d]
  have hopt_d : optWeight additiveWeight d (by omega) = 3 * M := by
    apply le_antisymm
    · -- Upper bound: glue two ears at `k = n / 2` onto `fan (n - 2)`.
      set k := n / 2
      obtain ⟨m2, hm2⟩ : ∃ m2, n = m2 + 2 := ⟨n - 2, by omega⟩
      subst hm2
      let T0 : Triangulation m2 := Triangulation.fan m2 (by omega)
      let idx1 : Fin (m2 + 1) := ⟨k, by omega⟩
      let idx2 : Fin (m2 + 2) := ⟨k, by omega⟩
      let T1 : Triangulation (m2 + 1) := Triangulation.glueEar T0 idx1 (by omega)
      let T2 : Triangulation (m2 + 2) := Triangulation.glueEar T1 idx2 (by omega)
      have hle := optWeight_le additiveWeight d (by omega) T2
      have hT2 : triangulationWeight additiveWeight d T2 = 3 * M := by
        rw [Triangulation.triangulationWeight_glueEar, Triangulation.triangulationWeight_glueEar]
        have hd0_zero : ∀ j : Fin m2, ((d ∘ idx2.succAbove) ∘ idx1.succAbove) j = 0 := by
          intro j
          dsimp only [Function.comp_apply, d]
          have hne : (idx2.succAbove (idx1.succAbove j)).val ≠ k ∧
              (idx2.succAbove (idx1.succAbove j)).val ≠ k + 1 := by
            by_cases hj : j.val < k
            · have h1 : (idx1.succAbove j).val = j.val := by
                rw [Fin.succAbove_of_castSucc_lt]; · rfl
                · exact Fin.lt_def.mpr hj
              have h2 : (idx2.succAbove (idx1.succAbove j)).val = j.val := by
                rw [Fin.succAbove_of_castSucc_lt]; · exact h1
                · exact Fin.lt_def.mpr (by dsimp [idx2]; omega)
              omega
            · have h1 : (idx1.succAbove j).val = j.val + 1 := by
                rw [Fin.succAbove_of_le_castSucc]; · rfl
                · exact Fin.le_def.mpr (by dsimp [idx1]; omega)
              have h2 : (idx2.succAbove (idx1.succAbove j)).val = j.val + 2 := by
                rw [Fin.succAbove_of_le_castSucc]; · simp [h1]
                · exact Fin.le_def.mpr (by dsimp [idx2]; omega)
              omega
          exact ite_eq_right_iff.mpr (by omega)
        have hT0_zero : triangulationWeight additiveWeight
            ((d ∘ idx2.succAbove) ∘ idx1.succAbove) T0 = 0 := by
          rw [triangulationWeight_eq_sum]
          refine Finset.sum_eq_zero fun tr _ ↦ ?_
          simp only [additiveWeight_val, hd0_zero, add_zero]
        have he1 : (d ∘ idx2.succAbove) (cwPrev idx1) = 0 := by
          dsimp only [Function.comp_apply, d]
          have hprev : (cwPrev idx1).val = k - 1 := by
            rw [cwPrev_val]; dsimp only [idx1]
            have h1 : k + (m2 + 1) - 1 = (k - 1) + (m2 + 1) := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hval : (idx2.succAbove (cwPrev idx1)).val = k - 1 := by
            rw [Fin.succAbove_of_castSucc_lt]; · exact hprev
            · exact Fin.lt_def.mpr (by dsimp [idx2]; omega)
          exact ite_eq_right_iff.mpr (by omega)
        have he2 : (d ∘ idx2.succAbove) idx1 = M := by
          dsimp only [Function.comp_apply, d]
          have hval : (idx2.succAbove idx1).val = k + 1 := by
            rw [Fin.succAbove_of_le_castSucc]; · rfl
            · exact Fin.le_def.mpr (by dsimp [idx1, idx2]; omega)
          exact ite_eq_left_iff.mpr (by omega)
        have he3 : (d ∘ idx2.succAbove) (cwNext idx1) = 0 := by
          dsimp only [Function.comp_apply, d]
          have hnxt : (cwNext idx1).val = k + 1 := by
            rw [cwNext_val]; dsimp only [idx1]
            exact Nat.mod_eq_of_lt (by omega : k + 1 < m2 + 1)
          have hval : (idx2.succAbove (cwNext idx1)).val = k + 2 := by
            rw [Fin.succAbove_of_le_castSucc]; · simp [hnxt]
            · exact Fin.le_def.mpr (by dsimp [idx2]; omega)
          exact ite_eq_right_iff.mpr (by omega)
        have hf1 : d (cwPrev idx2) = 0 := by
          dsimp only [d]
          have hprev : (cwPrev idx2).val = k - 1 := by
            rw [cwPrev_val]; dsimp only [idx2]
            have h1 : k + (m2 + 2) - 1 = (k - 1) + (m2 + 2) := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact ite_eq_right_iff.mpr (by omega)
        have hf2 : d idx2 = M := by
          dsimp only [d, idx2]; exact ite_eq_left_iff.mpr (by omega)
        have hf3 : d (cwNext idx2) = M := by
          dsimp only [d]
          have hnxt : (cwNext idx2).val = k + 1 := by
            rw [cwNext_val]; dsimp only [idx2]
            exact Nat.mod_eq_of_lt (by omega : k + 1 < m2 + 2)
          exact ite_eq_left_iff.mpr (by omega)
        simp only [additiveWeight_val]
        rw [hT0_zero, he1, he2, he3, hf1, hf2, hf3]
        ring
      linarith
    · -- Lower bound via `polygon_miracle_one`: `4 * W(T_opt, d) ≥ 3 * W(fan, d) = 12 * M`.
      obtain ⟨T_o, hT_o⟩ := exists_isOptimal additiveWeight d (by omega)
      rw [← (isOptimal_iff_weight_eq additiveWeight d (by omega) T_o).mp hT_o]
      have hd0 : d ⟨0, by omega⟩ = 0 := by
        dsimp only [d]; exact ite_eq_right_iff.mpr (by omega)
      have hd_nn : ∀ i : Fin n, 0 ≤ d i := fun i ↦ by dsimp [d]; split_ifs <;> linarith
      have hd_np : ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < n) →
          d ⟨j, by omega⟩ ≤ d ⟨j - 1, by omega⟩ + d ⟨j + 1, hj⟩ := fun j hj1 hj2 ↦ by
        dsimp [d]; split_ifs <;> first | linarith | omega
      have hm1 := polygon_miracle_one (by omega) d hd0 hd_nn hd_np T_o
      have hfan_d : triangulationWeight additiveWeight d (Triangulation.fan n (by omega)) =
          4 * M := by
        rw [additiveWeight_fan_eq (by omega) d]
        have hd1 : d ⟨1, by omega⟩ = 0 := by
          dsimp only [d]; exact ite_eq_right_iff.mpr (by omega)
        have hdm : d ⟨n - 1, by omega⟩ = 0 := by
          dsimp only [d]; exact ite_eq_right_iff.mpr (by omega)
        rw [hd0, hd1, hdm]
        have hmid : fanMidSum d = 2 * M := by
          unfold fanMidSum
          have heq : ∀ j : Fin n, (if 2 ≤ j.val ∧ j.val + 1 < n then d j else 0) =
              if j.val = n / 2 ∨ j.val = n / 2 + 1 then M else 0 := fun j ↦ by
            dsimp [d]; split_ifs <;> first | rfl | omega
          simp_rw [heq]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hset : Finset.univ.filter (fun j : Fin n ↦ j.val = n / 2 ∨ j.val = n / 2 + 1) =
              {⟨n / 2, by omega⟩, ⟨n / 2 + 1, by omega⟩} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]
          rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          norm_num
        rw [hmid]; ring
      have hd1 : 0 ≤ d ⟨1, by omega⟩ := hd_nn _
      have hdm : 0 ≤ d ⟨n - 1, by omega⟩ := hd_nn _
      linarith
  rw [hopt_d]
  have hnat : ((n - 2 : ℕ) : ℝ) = ((n - 4 : ℕ) : ℝ) + 2 := by
    exact_mod_cast (show n - 2 = n - 4 + 2 by omega)
  rw [hnat]; dsimp [M]; ring

/-- **Theorem 5.3 Error Formula (`main.tex:751-755`)**:
For `n ≥ 5`, `x > 0`, and `t ≥ 1`, the relative error on `monotoneWorstWeight n x t` equals
`(t - 1) / (3 * t + 3 + 3 * (n - 4))`, which is maximized at `n = 5` with value
`(t - 1) / (3 * (t + 2)) < 1 / 3`. -/
theorem theorem_5_3_error_formula {n : ℕ} (hn : 5 ≤ n) {x t : ℝ} (hx : 0 < x) (ht : 1 ≤ t) :
    (triangulationWeight additiveWeight (monotoneWorstWeight n x t)
        (heuristicOptimumPolygon (by omega) (monotoneWorstWeight n x t)).ret -
      optWeight additiveWeight (monotoneWorstWeight n x t) (by omega)) /
      optWeight additiveWeight (monotoneWorstWeight n x t) (by omega) =
      (t - 1) / (3 * t + 3 + 3 * ((n - 4 : ℕ) : ℝ)) ∧
    (t - 1) / (3 * t + 3 + 3 * ((n - 4 : ℕ) : ℝ)) ≤ (t - 1) / (3 * (t + 2)) ∧
    (t - 1) / (3 * (t + 2)) < 1 / 3 := by
  have hC := (heuristicOptimumPolygon_monotoneWorstWeight_cost hn hx ht).2
  have hO := optWeight_monotoneWorstWeight hn hx ht
  have hnat : ((n - 4 : ℕ) : ℝ) = ((n - 5 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n - 4 = n - 5 + 1 by omega)
  have hge1 : (1 : ℝ) ≤ ((n - 4 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n - 4 by omega)
  have hden_pos : 0 < 3 * t + 3 + 3 * ((n - 4 : ℕ) : ℝ) := by linarith
  have hden5_pos : 0 < 3 * (t + 2) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hC, hO, hnat]
    have hnum : (2 * t + 1) * x + 2 * (t + 2) * x + 3 * ((n - 5 : ℕ) : ℝ) * x -
        ((2 * t + 1) * x + (t + 2) * x + 3 * (((n - 5 : ℕ) : ℝ) + 1) * x) = (t - 1) * x := by ring
    have hden : (2 * t + 1) * x + (t + 2) * x + 3 * (((n - 5 : ℕ) : ℝ) + 1) * x =
        (3 * t + 3 + 3 * (((n - 5 : ℕ) : ℝ) + 1)) * x := by ring
    rw [hnum, hden, mul_div_mul_right _ _ hx.ne']
  · rw [div_le_div_iff₀ hden_pos hden5_pos]
    nlinarith
  · rw [div_lt_div_iff₀ hden5_pos (by norm_num)]
    linarith

/-- **Theorem 5.3 Smallest Extremal Polygon Characterization (`main.tex:720-738`)**:
For any `x > 0` and `t > 1`:
1. Every polygon `P(n, w)` (`n ≥ 3`, `w i ∈ [x, t * x]`) attaining the worst-case ratio
   `(t - 1) / (3 * (t + 2))` must have `n ≥ 5` (since the heuristic is exact for `n = 3, 4`).
2. At `n = 5`, `![x, x, t * x, t * x, x]` attains `(t - 1) / (3 * (t + 2))`.
3. Conversely, EVERY `5`-gon `w : Fin 5 → ℝ` with `w 0 = x` and `∀ i, x ≤ w i ≤ t * x` attaining
   `(t - 1) / (3 * (t + 2))` MUST equal `![x, x, t * x, t * x, x]` (the unique two-level strictly
   monotone cyclic arrangement rooted at `0`). -/
theorem theorem_5_3_smallest_extremal_five {x t : ℝ} (hx : 0 < x) (ht : 1 < t) :
    (∀ (n : ℕ) (hn : 3 ≤ n) (w : Fin n → ℝ), (∀ i, x ≤ w i ∧ w i ≤ t * x) →
      (triangulationWeight additiveWeight w (heuristicOptimumPolygon hn w).ret -
          optWeight additiveWeight w hn) / optWeight additiveWeight w hn =
        (t - 1) / (3 * (t + 2)) → 5 ≤ n) ∧
    ((triangulationWeight additiveWeight (![x, x, t * x, t * x, x] : Fin 5 → ℝ)
        (heuristicOptimumPolygon (by omega) ![x, x, t * x, t * x, x]).ret -
      optWeight additiveWeight (![x, x, t * x, t * x, x] : Fin 5 → ℝ) (by omega)) /
      optWeight additiveWeight (![x, x, t * x, t * x, x] : Fin 5 → ℝ) (by omega) =
        (t - 1) / (3 * (t + 2))) ∧
    (∀ (w : Fin 5 → ℝ), w 0 = x → (∀ i, x ≤ w i ∧ w i ≤ t * x) →
      (triangulationWeight additiveWeight w (heuristicOptimumPolygon (by omega) w).ret -
          optWeight additiveWeight w (by omega)) / optWeight additiveWeight w (by omega) =
        (t - 1) / (3 * (t + 2)) →
      w = ![x, x, t * x, t * x, x]) := by
  have hpos_err : 0 < (t - 1) / (3 * (t + 2)) := div_pos (by linarith) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `n ≥ 5`.
    intro n hn w _ heq
    by_contra hlt
    have hcases : n = 3 ∨ n = 4 := by omega
    rcases hcases with rfl | rfl
    · have hopt := (isOptimal_iff_weight_eq additiveWeight w (by omega) _).mp
        (heuristicOptimumPolygon_optimal_three w)
      rw [hopt, sub_self, zero_div] at heq
      linarith
    · have hopt := (isOptimal_iff_weight_eq additiveWeight w (by omega) _).mp
        (heuristicOptimumPolygon_optimal_four w)
      rw [hopt, sub_self, zero_div] at heq
      linarith
  · -- Part 2: `![x, x, t * x, t * x, x] = monotoneWorstWeight 5 x t` attains `(t-1)/(3(t+2))`.
    have heq_w : (![x, x, t * x, t * x, x] : Fin 5 → ℝ) = monotoneWorstWeight 5 x t := by
      ext i; fin_cases i <;> simp [monotoneWorstWeight_apply]
    rw [heq_w]
    have hf := (theorem_5_3_error_formula (n := 5) le_rfl hx ht.le).1
    rw [hf]; norm_num; ring
  · -- Part 3: Uniqueness of extremal 5-gon with `w 0 = x`.
    intro w hw0 hbounds heq
    have hw_pos : ∀ i, 0 < w i := fun i ↦ lt_of_lt_of_le hx (hbounds i).1
    have hopt_pos : 0 < optWeight additiveWeight w (by omega) :=
      optWeight_additive_pos (by omega) hw_pos
    obtain ⟨m, hm, hm5, w_red, earCost, hrange, hmin0, hear_nn, hwt, hopt, hnp, hfull⟩ :=
      heuristicOptimumPolygon_decomp (by omega) w
    have hear : 0 ≤ earCost := hear_nn fun u ↦ (hw_pos u).le
    have hm_eq5 : m = 5 := by
      by_contra hne
      have hcases : m = 3 ∨ m = 4 := by omega
      have hred_opt : triangulationWeight additiveWeight w_red (Triangulation.fan m hm) =
          optWeight additiveWeight w_red hm := by
        rcases hcases with rfl | rfl
        · rw [← isOptimal_iff_weight_eq additiveWeight w_red (by omega), isOptimal_iff]
          intro T'
          have : T' = Triangulation.fan 3 (by omega) := by
            ext d; rw [Triangulation.diags_eq_empty_three, Triangulation.diags_eq_empty_three]
          rw [this]
        · rw [← isOptimal_iff_weight_eq additiveWeight w_red (by omega), isOptimal_iff]
          intro T'
          have hle : w_red 0 + w_red 2 ≤ w_red 1 + w_red 3 := hnp 2 le_rfl (by omega)
          rcases triangulation_four_cases T' with rfl | rfl
          · exact le_rfl
          · rw [additiveWeight_fan_four, additiveWeight_fan_four_rot1]; linarith
      have hdiff0 :
          triangulationWeight additiveWeight w (heuristicOptimumPolygon (by omega) w).ret -
            optWeight additiveWeight w (by omega) = 0 := by linarith
      rw [hdiff0, zero_div] at heq
      linarith
    subst hm_eq5
    set x0 := w_red 0
    have hx0_ge : x ≤ x0 := by
      obtain ⟨j, hj⟩ := hrange 0; rw [show x0 = w j from hj]; exact (hbounds j).1
    have hx0_le : x0 ≤ x := by have := hmin0 0; rw [hw0] at this; exact this
    have hx0_eq : x0 = x := le_antisymm hx0_le hx0_ge
    set M := (t - 1) * x
    let d : Fin 5 → ℝ := fun i ↦ w_red i - x
    have hd0 : d 0 = 0 := by dsimp [d]; rw [show w_red 0 = x from hx0_eq]; ring
    have hd_nn : ∀ i : Fin 5, 0 ≤ d i := fun i ↦ by
      obtain ⟨j, hj⟩ := hrange i; dsimp [d]; linarith [(hbounds j).1]
    have hd_le : ∀ i : Fin 5, d i ≤ M := fun i ↦ by
      obtain ⟨j, hj⟩ := hrange i; dsimp [d, M]; linarith [(hbounds j).2]
    have hd_np : ∀ j : ℕ, 2 ≤ j → (hj : j + 1 < 5) →
        d ⟨j, by omega⟩ ≤ d ⟨j - 1, by omega⟩ + d ⟨j + 1, hj⟩ := fun j hj1 hj2 ↦ by
      have hnpj := hnp j hj1 hj2
      change w_red 0 + w_red ⟨j, by omega⟩ ≤ w_red ⟨j - 1, by omega⟩ + w_red ⟨j + 1, hj2⟩ at hnpj
      dsimp [d]; linarith [hnpj, show w_red 0 = x from hx0_eq]
    have hw_red_eq : w_red = fun i ↦ x + d i := funext fun i ↦ by dsimp [d]; ring
    obtain ⟨T_opt, hT_opt⟩ := exists_isOptimal additiveWeight d (by omega)
    have hT_opt_eq := (isOptimal_iff_weight_eq additiveWeight d (by omega) T_opt).mp hT_opt
    have hF_shift : triangulationWeight additiveWeight w_red (Triangulation.fan 5 (by omega)) =
        9 * x + triangulationWeight additiveWeight d (Triangulation.fan 5 (by omega)) := by
      rw [hw_red_eq, additiveWeight_add_const (by omega) x d]; norm_num
    have hO_shift : optWeight additiveWeight w_red (by omega) =
        9 * x + triangulationWeight additiveWeight d T_opt := by
      rw [hw_red_eq, optWeight_additive_add_const (by omega) x d, hT_opt_eq]; norm_num
    have hm1 := polygon_miracle_one (by omega) d hd0 hd_nn hd_np T_opt
    have hm2 := polygon_miracle_two (by omega) d M hd0 hd_nn hd_le hd_np T_opt
    set F := triangulationWeight additiveWeight d (Triangulation.fan 5 (by omega))
    set G := triangulationWeight additiveWeight d T_opt
    set Δ := F - G
    have hdiff : triangulationWeight additiveWeight w (heuristicOptimumPolygon (by omega) w).ret -
        optWeight additiveWeight w (by omega) = Δ := by dsimp [Δ, F, G]; linarith
    rw [hdiff, div_eq_div_iff hopt_pos.ne' (by linarith)] at heq
    have hopt_eq : optWeight additiveWeight w (by omega) = earCost + 9 * x + G := by linarith
    have h3Δ_M : Δ ≤ M := by
      have : ((5 - 2 : ℕ) : ℝ) = 3 := by norm_num
      rw [this] at hm2; dsimp [Δ]; linarith
    have h3Δ_G : 3 * Δ + d 1 + d 4 ≤ G := by
      change 3 * F + d 1 + d 4 ≤ 4 * G at hm1
      dsimp [Δ]; linarith
    have hkey2 : (t - 1) * earCost + (t - 1) * (G - 3 * Δ) + 9 * (M - Δ) = 0 := by
      have hmul : (t - 1) * (earCost + 9 * x + G) = 3 * (t + 2) * Δ := by
        rw [← hopt_eq, ← heq]; ring
      dsimp [M]; linarith
    have hd1_nn : 0 ≤ d 1 := hd_nn 1
    have hd4_nn : 0 ≤ d 4 := hd_nn 4
    have hG_ge : 0 ≤ G - 3 * Δ := by linarith
    have hM_ge : 0 ≤ M - Δ := by linarith
    have hG3Δ : G = 3 * Δ := by nlinarith
    have hΔM : Δ = M := by nlinarith
    have hd1_0 : d 1 = 0 := by linarith
    have hd4_0 : d 4 = 0 := by linarith
    have hF_4M : F = 4 * M := by dsimp [Δ] at hΔM; linarith
    have hF_formula : F = d 1 + d 4 + 2 * (d 2 + d 3) := by
      dsimp [F]
      rw [additiveWeight_fan_eq (by omega) d]
      change ((5 - 2 : ℕ) : ℝ) * d 0 + d 1 + d 4 + 2 * fanMidSum d = _
      rw [hd0]
      have hmid5 : fanMidSum d = d 2 + d 3 := by
        unfold fanMidSum
        rw [Fin.sum_univ_five]
        simp
      rw [hmid5]; ring
    have hd2_le : d 2 ≤ M := hd_le 2
    have hd3_le : d 3 ≤ M := hd_le 3
    have hd2_M : d 2 = M := by linarith
    have hd3_M : d 3 = M := by linarith
    have hw_red_vals : w_red = ![x, x, t * x, t * x, x] := by
      ext i; fin_cases i <;>
        (dsimp [d, M] at hd0 hd1_0 hd2_M hd3_M hd4_0; simp; linarith)
    have hw_eq_red : w = w_red := funext fun i ↦
      (hfull (fun j ↦ by change w 0 ≤ w j; rw [hw0]; exact (hbounds j).1) rfl i).symm
    rw [hw_eq_red, hw_red_vals]

/-- **Theorem 5.3 Limit (`main.tex:757`)**:
`lim_{t → ∞} (t - 1) / (3 * (t + 2)) = 1 / 3`. -/
theorem theorem_5_3_tendsto_one_third :
    Filter.Tendsto (fun t : ℝ ↦ (t - 1) / (3 * (t + 2))) Filter.atTop (nhds (1 / 3)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨1 / ε, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos one_pos hε) ht
  have hden : 0 < t + 2 := by linarith
  rw [Real.dist_eq]
  have hdiff : (t - 1) / (3 * (t + 2)) - 1 / 3 = -(1 / (t + 2)) := by
    field_simp; ring
  rw [hdiff, abs_neg, abs_of_pos (div_pos one_pos hden)]
  rw [div_lt_iff₀ hden]
  have h1 : 1 ≤ t * ε := (div_le_iff₀ hε).mp ht
  nlinarith

/-- **Theorem 5.3 Exact Attainment (`main.tex:758`)**:
For every `0 < ε < 1 / 3`, there exists `t > 1` (explicitly `t = 1 / ε - 2`) such that
`(t - 1) / (3 * (t + 2)) = 1 / 3 - ε`. -/
theorem theorem_5_3_exact_attains {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    ∃ t : ℝ, 1 < t ∧ (t - 1) / (3 * (t + 2)) = 1 / 3 - ε := by
  refine ⟨1 / ε - 2, ?_, ?_⟩
  · have : 3 < 1 / ε := (lt_div_iff₀ hε0).mpr (by linarith)
    linarith
  · have hden : (1 / ε - 2) + 2 ≠ 0 := by
      have : (1 / ε - 2) + 2 = 1 / ε := by ring
      rw [this]; exact div_ne_zero one_ne_zero hε0.ne'
    field_simp
    ring

/-- **Tightness of `1 / 3` with Strictly Positive, Pairwise Distinct Weights**:
For every `ε > 0`, there exists a strictly monotone 5-gon `w : Fin 5 → ℝ` with strictly positive,
pairwise distinct weights (`w 0 < w 1 < w 4 < w 2 < w 3`, i.e., cyclic order
`v₁ - v₂ - v₄ - v₅ - v₃`) whose heuristic relative error exceeds `1 / 3 - ε`. -/
theorem theorem_5_3_tight_distinct_weights {ε : ℝ} (hε : 0 < ε) :
    ∃ w : Fin 5 → ℝ,
      (∀ i : Fin 5, 0 < w i) ∧
      Function.Injective w ∧
      w 0 < w 1 ∧ w 1 < w 4 ∧ w 4 < w 2 ∧ w 2 < w 3 ∧
      1 / 3 - ε <
        (triangulationWeight additiveWeight w (heuristicOptimumPolygon (by omega) w).ret -
          optWeight additiveWeight w (by omega)) / optWeight additiveWeight w (by omega) := by
  set T : ℝ := max 3 (2 / ε)
  have hT3 : 3 ≤ T := le_max_left _ _
  have hTε : 2 / ε ≤ T := le_max_right _ _
  let w : Fin 5 → ℝ := ![1, 5 / 4, T, T + 1 / 4, 3 / 2]
  have hw_pos : ∀ i : Fin 5, 0 < w i := fun i ↦ by fin_cases i <;> dsimp [w] <;> linarith
  have hw01 : w 0 < w 1 := by dsimp [w]; norm_num
  have hw14 : w 1 < w 4 := by dsimp [w]; norm_num
  have hw42 : w 4 < w 2 := by dsimp [w]; linarith
  have hw23 : w 2 < w 3 := by dsimp [w]; linarith
  have hw_inj : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [w] at hij <;> first | rfl | linarith
  refine ⟨w, hw_pos, hw_inj, hw01, hw14, hw42, hw23, ?_⟩
  have hmin0 : ∀ i : Fin 5, w 0 ≤ w i := fun i ↦ by fin_cases i <;> dsimp [w] <;> linarith
  have hnp : ∀ k : ℕ, 2 ≤ k → (hk : k + 1 < 5) →
      w ⟨0, by omega⟩ + w ⟨k, by omega⟩ ≤ w ⟨k - 1, by omega⟩ + w ⟨k + 1, hk⟩ := by
    intro k hk1 hk2
    have hcases : k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl <;> (dsimp [w]; linarith)
  have hT_fan : (heuristicOptimumPolygon (by omega) w).ret = Triangulation.fan 5 (by omega) :=
    heuristicOptimumPolygon_eq_fan_of_nonPop (by omega) hmin0 hnp
  have hWH : triangulationWeight additiveWeight w (heuristicOptimumPolygon (by omega) w).ret =
      4 * T + 25 / 4 := by
    rw [hT_fan, additiveWeight_fan_eq (by omega) w]
    have hmid5 : fanMidSum w = w 2 + w 3 := by
      unfold fanMidSum; rw [Fin.sum_univ_five]; simp
    rw [hmid5]; dsimp [w]; ring
  let T0 : Triangulation 3 := Triangulation.fan 3 (by omega)
  let T1 : Triangulation 4 := Triangulation.glueEar T0 (2 : Fin 4) (by omega)
  let T2 : Triangulation 5 := Triangulation.glueEar T1 (2 : Fin 5) (by omega)
  have hW_T2 : triangulationWeight additiveWeight w T2 = 3 * T + 33 / 4 := by
    rw [Triangulation.triangulationWeight_glueEar, Triangulation.triangulationWeight_glueEar,
      triangulationWeight_fan_three]
    simp only [additiveWeight_val, Function.comp_apply]
    have h1 : cwPrev (2 : Fin 5) = 1 := by decide
    have h2 : cwNext (2 : Fin 5) = 3 := by decide
    have h3 : cwPrev (2 : Fin 4) = 1 := by decide
    have h4 : cwNext (2 : Fin 4) = 3 := by decide
    have s0 : (2 : Fin 5).succAbove ((2 : Fin 4).succAbove 0) = 0 := by decide
    have s1 : (2 : Fin 5).succAbove ((2 : Fin 4).succAbove 1) = 1 := by decide
    have s2 : (2 : Fin 5).succAbove ((2 : Fin 4).succAbove 2) = 4 := by decide
    have s3 : (2 : Fin 5).succAbove 1 = 1 := by decide
    have s4 : (2 : Fin 5).succAbove 2 = 3 := by decide
    have s5 : (2 : Fin 5).succAbove 3 = 4 := by decide
    rw [h1, h2, h3, h4, s0, s1, s2, s3, s4, s5]
    dsimp [w]; ring
  have hopt_pos : 0 < optWeight additiveWeight w (by omega) :=
    optWeight_additive_pos (by omega) hw_pos
  have hopt_le : optWeight additiveWeight w (by omega) ≤ 3 * T + 33 / 4 := by
    rw [← hW_T2]; exact optWeight_le additiveWeight w (by omega) T2
  rw [hWH, lt_div_iff₀ hopt_pos]
  have hεT : 2 ≤ T * ε := (div_le_iff₀ hε).mp hTε
  nlinarith

end Papers.arxiv_2104_01777
