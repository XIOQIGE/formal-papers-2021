module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Angriman, Henning Meyerhenke,
   Christian Schulz, Bora Uçar, "Fully-dynamic Weighted Matching Approximation in Practice",
   arXiv:2104.13098, https://arxiv.org/abs/2104.13098. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13098.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Difference Decomposition and Appendix B.1 Lemmas

Component decomposition of the symmetric difference `M ∆ M*` of two matchings into isolated
vertices, alternating simple paths, and alternating even simple cycles, together with the
sliding-window inequality (`main.tex:1050-1114`), cyclic-shift inequality (`main.tex:1116-1133`),
and Appendix B.1 Claim (`main.tex:1139-1144`) for `arXiv:2104.13098`.

## Main results

* `Papers.«arxiv-2104.13098».sliding_window_ineq`: unified ramp-up / sliding / ramp-down
  summation bound `(k - 1) * ∑ o ≤ k * ∑ m` (`main.tex:1050-1114`).
* `Papers.«arxiv-2104.13098».cyclic_shift_ineq`: cyclic shift summation bound for alternating
  cycles with `r ≥ k` edges from `M*` (`main.tex:1116-1133`).
* `Papers.«arxiv-2104.13098».symmDiff_component_classify`: every connected component of
  `M.spanningCoe ∆ M*.spanningCoe` is isolated, spanned by a simple alternating path between
  two degree-1 endpoints, or spanned by a simple alternating even cycle.
* `Papers.«arxiv-2104.13098».appendix_claim_artificial_edge`: Appendix B.1 Claim
  (`main.tex:1139-1144`), proving that adding an artificial vertex with a zero-weight matched
  edge at a free endpoint creates no new weight-augmenting `k`-path.
-/

public section

open scoped symmDiff
open SimpleGraph

namespace Papers.arxiv_2104_13098

variable {V : Type*}

/-! ### Algebraic Summation Bounds (`main.tex:1050-1133`) -/

/-- Unified sliding-window summation inequality (`main.tex:1050-1114`): given `k ≥ 2`, `r : ℕ`,
`m : ℕ → ℝ` nonnegative on `{0, ..., r}`, and `o : ℕ → ℝ`, if every non-empty subinterval
`[a, b] ⊆ {0, ..., r - 1}` of length `b - a + 1 < k` satisfies
`∑ j ∈ Icc a b, o j ≤ ∑ i ∈ Icc a (b + 1), m i`, then
`(k - 1) * ∑ j ∈ range r, o j ≤ k * ∑ i ∈ range (r + 1), m i`. -/
theorem sliding_window_ineq {k r : ℕ} (hk : 2 ≤ k) {m o : ℕ → ℝ}
    (hm : ∀ i ≤ r, 0 ≤ m i)
    (hwin : ∀ a b : ℕ, a ≤ b → b < r → b - a + 1 < k →
      ∑ j ∈ Finset.Icc a b, o j ≤ ∑ i ∈ Finset.Icc a (b + 1), m i) :
    ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, o j ≤
      (k : ℝ) * ∑ i ∈ Finset.range (r + 1), m i := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, Finset.range_one,
      Finset.sum_singleton]
    exact mul_nonneg (Nat.cast_nonneg k) (hm 0 le_rfl)
  · let T : Finset ℤ := Finset.Icc (2 - (k : ℤ)) ((r : ℤ) - 1)
    let a : ℤ → ℕ := fun t ↦ Int.toNat (max 0 t)
    let b : ℤ → ℕ := fun t ↦ Int.toNat (min ((r : ℤ) - 1) (t + (k : ℤ) - 2))
    have hwin_t : ∀ t ∈ T, ∑ j ∈ Finset.Icc (a t) (b t), o j ≤
        ∑ i ∈ Finset.Icc (a t) (b t + 1), m i := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have h1 : (0 : ℤ) ≤ max 0 t := le_max_left _ _
      have h2 : (0 : ℤ) ≤ min ((r : ℤ) - 1) (t + (k : ℤ) - 2) :=
        le_min (by omega) (by omega)
      have ha_eq : (a t : ℤ) = max 0 t := Int.toNat_of_nonneg h1
      have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) := Int.toNat_of_nonneg h2
      have hab : a t ≤ b t := by
        zify; rw [ha_eq, hb_eq]
        exact max_le (le_min (by omega) (by omega)) (le_min ht.2 (by omega))
      have hbr : b t < r := by
        zify; rw [hb_eq]; have := min_le_left ((r : ℤ) - 1) (t + (k : ℤ) - 2); omega
      have hlen : b t - a t + 1 < k := by
        have hba : (b t : ℤ) - (a t : ℤ) ≤ (k : ℤ) - 2 := by
          rw [ha_eq, hb_eq]
          have hle1 : min ((r : ℤ) - 1) (t + (k : ℤ) - 2) ≤ t + (k : ℤ) - 2 := min_le_right _ _
          have hle2 : t ≤ max 0 t := le_max_right _ _
          omega
        omega
      exact hwin (a t) (b t) hab hbr hlen
    have hsum : ∑ t ∈ T, ∑ j ∈ Finset.Icc (a t) (b t), o j ≤
        ∑ t ∈ T, ∑ i ∈ Finset.Icc (a t) (b t + 1), m i :=
      Finset.sum_le_sum hwin_t
    -- Rewrite LHS as `(k - 1) * ∑ j ∈ range r, o j`
    have hlhs : ∑ t ∈ T, ∑ j ∈ Finset.Icc (a t) (b t), o j =
        ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, o j := by
      have hsub : ∀ t ∈ T, Finset.Icc (a t) (b t) ⊆ Finset.range r := by
        intro t ht j hj
        rw [Finset.mem_Icc] at ht hj
        rw [Finset.mem_range]
        have h2 : (0 : ℤ) ≤ min ((r : ℤ) - 1) (t + (k : ℤ) - 2) := le_min (by omega) (by omega)
        have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) := Int.toNat_of_nonneg h2
        have hle := min_le_left ((r : ℤ) - 1) (t + (k : ℤ) - 2)
        omega
      have h1 : ∑ t ∈ T, ∑ j ∈ Finset.Icc (a t) (b t), o j =
          ∑ t ∈ T, ∑ j ∈ Finset.range r, if j ∈ Finset.Icc (a t) (b t) then o j else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub t ht)]
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt : T.filter (fun t ↦ j ∈ Finset.Icc (a t) (b t)) =
          Finset.Icc ((j : ℤ) - ((k : ℤ) - 2)) (j : ℤ) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_Icc, T]
        constructor
        · rintro ⟨⟨ht1, ht2⟩, hja, hjb⟩
          have ha_eq : (a t : ℤ) = max 0 t := Int.toNat_of_nonneg (le_max_left _ _)
          have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) :=
            Int.toNat_of_nonneg (le_min (by omega) (by omega))
          have hle1 : t ≤ (j : ℤ) := (le_max_right 0 t).trans (ha_eq ▸ Int.ofNat_le.mpr hja)
          have hle2 : (j : ℤ) ≤ t + (k : ℤ) - 2 :=
            (Int.ofNat_le.mpr hjb).trans (hb_eq ▸ min_le_right _ _)
          omega
        · rintro ⟨h1, h2⟩
          have ht1 : 2 - (k : ℤ) ≤ t := by omega
          have ht2 : t ≤ (r : ℤ) - 1 := by omega
          have ha_eq : (a t : ℤ) = max 0 t := Int.toNat_of_nonneg (le_max_left _ _)
          have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) :=
            Int.toNat_of_nonneg (le_min (by omega) (by omega))
          refine ⟨⟨ht1, ht2⟩, ?_, ?_⟩
          · zify; rw [ha_eq]; exact max_le (by omega) h2
          · zify; rw [hb_eq]; exact le_min (by omega) (by omega)
      rw [hfilt, Int.card_Icc]
      have hcard : ((j : ℤ) + 1 - ((j : ℤ) - ((k : ℤ) - 2))).toNat = k - 1 := by omega
      rw [hcard]
    -- Upper bound RHS by `k * ∑ i ∈ range (r + 1), m i`
    have hrhs : ∑ t ∈ T, ∑ i ∈ Finset.Icc (a t) (b t + 1), m i ≤
        (k : ℝ) * ∑ i ∈ Finset.range (r + 1), m i := by
      have hsub : ∀ t ∈ T, Finset.Icc (a t) (b t + 1) ⊆ Finset.range (r + 1) := by
        intro t ht i hi
        rw [Finset.mem_Icc] at ht hi
        rw [Finset.mem_range]
        have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) :=
          Int.toNat_of_nonneg (le_min (by omega) (by omega))
        have hle := min_le_left ((r : ℤ) - 1) (t + (k : ℤ) - 2)
        omega
      have h1 : ∑ t ∈ T, ∑ i ∈ Finset.Icc (a t) (b t + 1), m i =
          ∑ t ∈ T, ∑ i ∈ Finset.range (r + 1),
            if i ∈ Finset.Icc (a t) (b t + 1) then m i else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hsub t ht)]
      rw [h1, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (hm i (by omega))
      have hsub_i : T.filter (fun t ↦ i ∈ Finset.Icc (a t) (b t + 1)) ⊆
          Finset.Icc ((i : ℤ) - ((k : ℤ) - 1)) (i : ℤ) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_Icc, T] at ht ⊢
        rcases ht with ⟨⟨ht1, ht2⟩, hia, hib⟩
        have ha_eq : (a t : ℤ) = max 0 t := Int.toNat_of_nonneg (le_max_left _ _)
        have hb_eq : (b t : ℤ) = min ((r : ℤ) - 1) (t + (k : ℤ) - 2) :=
          Int.toNat_of_nonneg (le_min (by omega) (by omega))
        have hle1 : t ≤ (i : ℤ) := (le_max_right 0 t).trans (ha_eq ▸ Int.ofNat_le.mpr hia)
        have hle2 : (i : ℤ) ≤ t + (k : ℤ) - 1 := by
          have := Int.ofNat_le.mpr hib
          have hmr := min_le_right ((r : ℤ) - 1) (t + (k : ℤ) - 2)
          omega
        omega
      have hcard_le : (T.filter (fun t ↦ i ∈ Finset.Icc (a t) (b t + 1))).card ≤ k := by
        calc (T.filter (fun t ↦ i ∈ Finset.Icc (a t) (b t + 1))).card
            ≤ (Finset.Icc ((i : ℤ) - ((k : ℤ) - 1)) (i : ℤ)).card := Finset.card_le_card hsub_i
          _ = k := by
            rw [Int.card_Icc]
            omega
      exact_mod_cast hcard_le
    linarith

/-- Cyclic-shift summation inequality for even cycles with `r ≥ k` edges from `M*`
(`main.tex:1116-1133`). -/
theorem cyclic_shift_ineq {k r : ℕ} (hk : 2 ≤ k) (hr : k ≤ r) {m o : ℕ → ℝ}
    (hshift : ∀ t < r,
      ∑ s ∈ Finset.range (k - 1), o ((t + s) % r) ≤
        ∑ s ∈ Finset.range k, m ((t + s) % r)) :
    ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, o j ≤
      (k : ℝ) * ∑ i ∈ Finset.range r, m i := by
  have hrpos : 0 < r := by omega
  have hsum : ∑ t ∈ Finset.range r, ∑ s ∈ Finset.range (k - 1), o ((t + s) % r) ≤
      ∑ t ∈ Finset.range r, ∑ s ∈ Finset.range k, m ((t + s) % r) :=
    Finset.sum_le_sum fun t ht ↦ hshift t (Finset.mem_range.mp ht)
  have hmod_bij : ∀ (f : ℕ → ℝ) (s : ℕ),
      ∑ t ∈ Finset.range r, f ((t + s) % r) = ∑ j ∈ Finset.range r, f j := by
    intro f s
    refine Finset.sum_nbij (fun t ↦ (t + s) % r)
      (fun t _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hrpos)) ?_ ?_ (fun _ _ ↦ rfl)
    · intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
      have h1 : (t₁ + s) % r = (t₂ + s) % r := heq
      have hmod : (t₁ + s + (r - s % r)) % r = (t₂ + s + (r - s % r)) % r := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hsimp : ∀ t < r, (t + s + (r - s % r)) % r = t := by
        intro t ht
        have hlt : s % r < r := Nat.mod_lt s hrpos
        have hdiv : s + (r - s % r) = (s / r + 1) * r := by
          have hdm := Nat.div_add_mod s r
          rw [add_mul, one_mul, mul_comm (s / r) r]
          omega
        rw [add_assoc, hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
      rw [hsimp t₁ ht₁, hsimp t₂ ht₂] at hmod
      exact hmod
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      refine ⟨(j + (r - s % r)) % r,
        Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ hrpos)), ?_⟩
      dsimp only
      have hlt : s % r < r := Nat.mod_lt s hrpos
      have hdiv : (r - s % r) + s = (s / r + 1) * r := by
        have hdm := Nat.div_add_mod s r
        rw [add_mul, one_mul, mul_comm (s / r) r]
        omega
      rw [Nat.mod_add_mod, add_assoc, hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [Finset.sum_comm] at hsum
  have hl : ∑ s ∈ Finset.range (k - 1), ∑ t ∈ Finset.range r, o ((t + s) % r) =
      ((k - 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range r, o j := by
    simp only [hmod_bij o, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hrt : ∑ t ∈ Finset.range r, ∑ s ∈ Finset.range k, m ((t + s) % r) =
      (k : ℝ) * ∑ i ∈ Finset.range r, m i := by
    rw [Finset.sum_comm]
    simp only [hmod_bij m, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-! ### Component Classification of `M ∆ M*` -/

/-- In the symmetric difference `M.spanningCoe ∆ M'.spanningCoe` of two matchings, every vertex
has at most two neighbors. -/
theorem ncard_neighborSet_symmDiff_le_two [Finite V] {G : SimpleGraph V}
    {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching) (v : V) :
    ((M.spanningCoe ∆ M'.spanningCoe).neighborSet v).ncard ≤ 2 := by
  have hsub : (M.spanningCoe ∆ M'.spanningCoe).neighborSet v ⊆
      M.neighborSet v ∪ M'.neighborSet v := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.symmDiff_adj] at hw
    rcases hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hcard1 : (M.neighborSet v).ncard ≤ 1 := by
    by_cases hv : v ∈ M.verts
    · obtain ⟨w, hw, huniq⟩ := hM hv
      have heq : M.neighborSet v = {w} := Set.ext fun y ↦ ⟨huniq y, by rintro rfl; exact hw⟩
      rw [heq, Set.ncard_singleton]
    · have heq : M.neighborSet v = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy ↦ hv (M.edge_vert hy)
      rw [heq, Set.ncard_empty]
      exact Nat.zero_le 1
  have hcard2 : (M'.neighborSet v).ncard ≤ 1 := by
    by_cases hv : v ∈ M'.verts
    · obtain ⟨w, hw, huniq⟩ := hM' hv
      have heq : M'.neighborSet v = {w} := Set.ext fun y ↦ ⟨huniq y, by rintro rfl; exact hw⟩
      rw [heq, Set.ncard_singleton]
    · have heq : M'.neighborSet v = ∅ :=
        Set.eq_empty_of_forall_notMem fun y hy ↦ hv (M'.edge_vert hy)
      rw [heq, Set.ncard_empty]
      exact Nat.zero_le 1
  calc ((M.spanningCoe ∆ M'.spanningCoe).neighborSet v).ncard
      ≤ (M.neighborSet v ∪ M'.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (M.neighborSet v).ncard + (M'.neighborSet v).ncard := Set.ncard_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add hcard1 hcard2

/-- On a connected component `c` of a finite simple graph `H` of max degree `≤ 2`, if `u ∈ c.supp`
has degree `1` in `H`, then there is a simple path `p : H.Walk u v` (`u ≠ v`) whose subgraph
is the entire component `c.toSimpleGraph.spanningCoe`, with `deg_H(v) = 1`. -/
theorem exists_spanning_path_of_deg_one [Finite V] {H : SimpleGraph V}
    (hdeg : ∀ x : V, (H.neighborSet x).ncard ≤ 2) (c : H.ConnectedComponent)
    {u : V} (hu : u ∈ c.supp) (hu1 : (H.neighborSet u).ncard = 1) :
    ∃ (v : V) (p : H.Walk u v), p.IsPath ∧ ¬p.Nil ∧
      (H.neighborSet v).ncard = 1 ∧
      p.toSubgraph.spanningCoe = c.toSimpleGraph.spanningCoe := by
  classical
  have := Fintype.ofFinite V
  -- Choose a longest simple path in `H` starting at `u`
  let S : Set ℕ := {k | ∃ (v : V) (p : H.Walk u v), p.IsPath ∧ p.length = k}
  have hS_ne : S.Nonempty := ⟨0, u, .nil, Walk.IsPath.nil, rfl⟩
  have hS_bdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨v, p, hp, rfl⟩
    exact le_of_lt hp.length_lt⟩
  let m := sSup S
  have hm_mem : m ∈ S := Nat.sSup_mem hS_ne hS_bdd
  obtain ⟨v, p, hp, hplen⟩ := hm_mem
  have hmax : ∀ (w : V) (q : H.Walk u w), q.IsPath → q.length ≤ p.length := fun w q hq ↦
    hplen.symm ▸ le_csSup hS_bdd ⟨w, q, hq, rfl⟩
  -- `p` is non-nil since `u` has a neighbor
  have hpnil : ¬p.Nil := by
    intro hnil
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (H.neighborSet u).ncard ≠ 0)
    have hq := hmax w (Walk.cons hw .nil) (Walk.IsPath.of_adj hw)
    have h0 : p.length = 0 := Walk.length_eq_zero_iff.mpr hnil
    have h1 : (Walk.cons hw Walk.nil).length = 1 := rfl
    omega
  have hplen_pos : 0 < p.length := by
    by_contra h0
    have hlen0 : p.length = 0 := by omega
    exact hpnil (Walk.length_eq_zero_iff.mp hlen0)
  -- Every neighbor of `v` in `H` must be `p.getVert (p.length - 1)`, so `deg_H(v) = 1`
  have hv_pen_edge : s(p.getVert (p.length - 1), p.getVert p.length) ∈ p.edges := by
    have he := Walk.getElem_edges (p := p) (i := p.length - 1) (by rw [p.length_edges]; omega)
    have hidx : p.length - 1 + 1 = p.length := by omega
    rw [hidx] at he
    exact he ▸ List.getElem_mem _
  have hv_pen : H.Adj v (p.getVert (p.length - 1)) := by
    have hadj : H.Adj (p.getVert (p.length - 1)) v := by
      have := p.edges_subset_edgeSet hv_pen_edge
      rwa [p.getVert_length, SimpleGraph.mem_edgeSet] at this
    exact hadj.symm
  have hv_uniq : ∀ w, H.Adj v w → w = p.getVert (p.length - 1) := by
    intro w hvw
    by_contra hne
    by_cases hmem : w ∈ p.support
    · obtain ⟨i, rfl, hi⟩ := p.mem_support_iff_exists_getVert.mp hmem
      have hi_lt : i < p.length := by
        rcases hi.lt_or_eq with h | h
        · exact h
        · subst h
          rw [p.getVert_length] at hvw
          exact (H.loopless.irrefl v hvw).elim
      have hi_ne_pen : i ≠ p.length - 1 := fun heq ↦ hne (heq ▸ rfl)
      by_cases hi0 : i = 0
      · subst hi0
        have hu_eq : p.getVert 0 = u := p.getVert_zero
        have h1_adj : H.Adj u (p.getVert 1) := by
          have he := Walk.getElem_edges (p := p) (i := 0) (by rw [p.length_edges]; omega)
          rw [hu_eq, zero_add] at he
          exact p.edges_subset_edgeSet (he ▸ List.getElem_mem _)
        have hvu : H.Adj u v := by
          rw [hu_eq] at hvw
          exact hvw.symm
        have hv_eq_1 : v = p.getVert 1 := by
          have hsub : ({v, p.getVert 1} : Set V) ⊆ H.neighborSet u := by
            intro x hx
            rcases hx with rfl | rfl
            · exact hvu
            · exact h1_adj
          by_contra hne1
          have h2 : 2 ≤ (H.neighborSet u).ncard := by
            rw [← Set.ncard_pair hne1]
            exact Set.ncard_le_ncard hsub (Set.toFinite _)
          omega
        have := hp.getVert_injOn (by simp)
          (by rw [Set.mem_ofPred_eq]; omega) (p.getVert_length.trans hv_eq_1)
        omega
      · -- Internal vertex `p.getVert i` has two neighbors on `p` plus `v`
        have hN := hp.neighborSet_toSubgraph_internal hi0 hi_lt
        have hsub : ({p.getVert (i - 1), p.getVert (i + 1), v} : Set V) ⊆
            H.neighborSet (p.getVert i) := by
          intro x hx
          rcases hx with rfl | rfl | rfl
          · have : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet (p.getVert i) := by
              rw [hN]; simp
            exact p.toSubgraph.adj_sub this
          · have : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet (p.getVert i) := by
              rw [hN]; simp
            exact p.toSubgraph.adj_sub this
          · exact hvw.symm
        have hne1 : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h
          omega
        have hne2 : p.getVert (i - 1) ≠ v := fun h ↦ by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by simp) (h.trans p.getVert_length.symm)
          omega
        have hne3 : p.getVert (i + 1) ≠ v := fun h ↦ by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by simp) (h.trans p.getVert_length.symm)
          omega
        have hcard3 : ({p.getVert (i - 1), p.getVert (i + 1), v} : Set V).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by simp [hne1, hne2]), Set.ncard_pair hne3]
        have hle3 : 3 ≤ (H.neighborSet (p.getVert i)).ncard :=
          hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
        have := hdeg (p.getVert i)
        omega
    · -- `w ∉ p.support`, extend `p` by `hvw` contradicting maximality
      let q : H.Walk u w := p.append (Walk.cons hvw .nil)
      have hq_path : q.IsPath := by
        rw [Walk.isPath_def]
        have hsupp : q.support = p.support ++ [w] := by
          simp [q, Walk.support_append]
        rw [hsupp, List.nodup_append]
        refine ⟨hp.support_nodup, List.nodup_singleton w, fun x hx y hy heq ↦ ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy; subst heq
        exact hmem hx
      have hqlen := hmax w q hq_path
      simp [q] at hqlen
  have hv1 : (H.neighborSet v).ncard = 1 := by
    have heq : H.neighborSet v = {p.getVert (p.length - 1)} :=
      Set.ext fun w ↦ ⟨hv_uniq w, by rintro rfl; exact hv_pen⟩
    rw [heq, Set.ncard_singleton]
  -- Every neighbor in `H` of any vertex on `p` is already adjacent on `p`
  have hclosed : ∀ x ∈ p.support, ∀ y, H.Adj x y → p.toSubgraph.Adj x y := by
    intro x hx y hxy
    obtain ⟨i, rfl, hi⟩ := p.mem_support_iff_exists_getVert.mp hx
    by_cases hi0 : i = 0
    · subst hi0
      have h1 : p.toSubgraph.Adj (p.getVert 0) (p.getVert 1) := by
        have he := Walk.getElem_edges (p := p) (i := 0) (by rw [p.length_edges]; omega)
        exact p.adj_toSubgraph_iff_mem_edges.mpr (he ▸ List.getElem_mem _)
      have h1H : H.Adj (p.getVert 0) (p.getVert 1) := p.toSubgraph.adj_sub h1
      have h1u : H.Adj u (p.getVert 1) :=
        Eq.mp (congrArg (fun a ↦ H.Adj a (p.getVert 1)) p.getVert_zero) h1H
      have hxyu : H.Adj u y :=
        Eq.mp (congrArg (fun a ↦ H.Adj a y) p.getVert_zero) hxy
      have hsub : ({p.getVert 1, y} : Set V) ⊆ H.neighborSet u := by
        intro z hz; rcases hz with rfl | rfl
        · exact h1u
        · exact hxyu
      have hy1 : y = p.getVert 1 := by
        by_contra hne
        have h2 : 2 ≤ (H.neighborSet u).ncard := by
          rw [← Set.ncard_pair (Ne.symm hne)]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        omega
      exact hy1 ▸ h1
    · by_cases hil : i = p.length
      · subst hil
        have hy_pen : y = p.getVert (p.length - 1) := hv_uniq y (p.getVert_length ▸ hxy)
        subst hy_pen
        exact (p.adj_toSubgraph_iff_mem_edges.mpr hv_pen_edge).symm
      · have hN := hp.neighborSet_toSubgraph_internal hi0 (by omega)
        have hne : p.getVert (i - 1) ≠ p.getVert (i + 1) := fun h ↦ by
          have := hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
            (by rw [Set.mem_ofPred_eq]; omega) h
          omega
        have hsub_p : p.toSubgraph.neighborSet (p.getVert i) ⊆ H.neighborSet (p.getVert i) :=
          p.toSubgraph.neighborSet_subset _
        have hcard_p : (p.toSubgraph.neighborSet (p.getVert i)).ncard = 2 := by
          rw [hN, Set.ncard_pair hne]
        have heq_N : p.toSubgraph.neighborSet (p.getVert i) = H.neighborSet (p.getVert i) :=
          Set.eq_of_subset_of_ncard_le hsub_p
            (by have := hdeg (p.getVert i); omega) (Set.toFinite _)
        change y ∈ p.toSubgraph.neighborSet (p.getVert i)
        rw [heq_N]
        exact hxy
  -- Every vertex in `c.supp` is reachable from `u`, hence lies in `p.support`
  have hsupp_eq : {x : V | x ∈ p.support} = c.supp := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hreach : H.Reachable u x := (p.takeUntil x hx).reachable
      rw [ConnectedComponent.mem_supp_iff] at hu ⊢
      rw [← hu]
      exact ConnectedComponent.sound hreach.symm
    · intro hx
      rw [ConnectedComponent.mem_supp_iff] at hu hx
      have hreach : H.Reachable u x := ConnectedComponent.exact (hu.trans hx.symm)
      obtain ⟨r⟩ := hreach
      suffices ∀ (a b : V) (q : H.Walk a b), a ∈ p.support → b ∈ p.support from
        this u x r p.start_mem_support
      intro a b q
      induction q with
      | nil => exact id
      | @cons a₁ a₂ b₁ hadj q' ih =>
        intro ha₁
        exact ih (p.mem_support_of_adj_toSubgraph (hclosed a₁ ha₁ a₂ hadj).symm)
  refine ⟨v, p, hp, hpnil, hv1, ?_⟩
  ext x y
  simp only [Subgraph.spanningCoe_adj, ConnectedComponent.adj_spanningCoe_toSimpleGraph]
  constructor
  · intro hxy
    have hx : x ∈ c.supp := by
      rw [← hsupp_eq]; exact p.mem_support_of_adj_toSubgraph hxy
    exact ⟨hx, p.toSubgraph.adj_sub hxy⟩
  · rintro ⟨hx, hxy⟩
    have hxp : x ∈ p.support := by
      rw [← hsupp_eq] at hx; exact hx
    exact hclosed x hxp y hxy

/-- Component classification for the symmetric difference `H = M.spanningCoe ∆ M'.spanningCoe`
of two matchings on a finite graph: every connected component `c` of `H` is either
(1) an isolated vertex (no edges),
(2) spanned by a non-empty simple path between two degree-1 vertices in `H`, or
(3) spanned by a simple cycle in `H`. -/
theorem symmDiff_component_classify [Finite V] {G : SimpleGraph V}
    {M M' : G.Subgraph} (hM : M.IsMatching) (hM' : M'.IsMatching)
    (c : (M.spanningCoe ∆ M'.spanningCoe).ConnectedComponent) :
    let H := M.spanningCoe ∆ M'.spanningCoe
    let K := c.toSimpleGraph.spanningCoe
    (K.edgeSet = ∅) ∨
    (∃ (u v : V) (p : H.Walk u v), p.IsPath ∧ ¬p.Nil ∧
      (H.neighborSet u).ncard = 1 ∧ (H.neighborSet v).ncard = 1 ∧
      p.toSubgraph.spanningCoe = K) ∨
    (∃ (u : V) (p : H.Walk u u), p.IsCycle ∧ p.toSubgraph.spanningCoe = K) := by
  classical
  intro H K
  have := Fintype.ofFinite V
  have hdeg : ∀ x : V, (H.neighborSet x).ncard ≤ 2 :=
    ncard_neighborSet_symmDiff_le_two hM hM'
  by_cases hempty : K.edgeSet = ∅
  · exact Or.inl hempty
  · right
    by_cases hex1 : ∃ u ∈ c.supp, (H.neighborSet u).ncard = 1
    · left
      obtain ⟨u, hu, hu1⟩ := hex1
      obtain ⟨v, p, hp, hpnil, hv1, hK⟩ := exists_spanning_path_of_deg_one hdeg c hu hu1
      exact ⟨u, v, p, hp, hpnil, hu1, hv1, hK⟩
    · right
      push Not at hex1
      -- Since `K` has an edge, `c` has at least two vertices, so every `x ∈ c.supp` has degree 2
      have hne_edge : K.edgeSet.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨e, he⟩ := hne_edge
      induction e using Sym2.ind with
      | _ u₀ v₀ =>
        rw [SimpleGraph.mem_edgeSet, ConnectedComponent.adj_spanningCoe_toSimpleGraph] at he
        have hu₀ : u₀ ∈ c.supp := he.1
        have hK_cycles : K.IsCycles := by
          intro x ⟨y, hxy⟩
          rw [SimpleGraph.mem_neighborSet, c.adj_spanningCoe_toSimpleGraph] at hxy
          have hx_c : x ∈ c.supp := hxy.1
          have hN_eq : K.neighborSet x = H.neighborSet x := by
            ext z
            simp only [SimpleGraph.mem_neighborSet, K, c.adj_spanningCoe_toSimpleGraph]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx_c, h⟩⟩
          rw [hN_eq]
          have hne0 : (H.neighborSet x).ncard ≠ 0 := by
            intro h0
            have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
            exact Set.eq_empty_iff_forall_notMem.mp hemp y hxy.2
          have hne1 : (H.neighborSet x).ncard ≠ 1 := hex1 x hx_c
          have hle2 := hdeg x
          omega
        have hu₀_ne : (K.neighborSet u₀).Nonempty :=
          ⟨v₀, c.adj_spanningCoe_toSimpleGraph.mpr he⟩
        have hK_le : K ≤ H := fun x y h ↦ (c.adj_spanningCoe_toSimpleGraph.mp h).2
        obtain ⟨q, hqc, hqverts⟩ :=
          hK_cycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
            (c := K.connectedComponentMk u₀) (v := u₀) rfl hu₀_ne
        have hq_adj : ∀ x ∈ q.toSubgraph.verts, ∀ y, q.toSubgraph.Adj x y ↔ K.Adj x y :=
          fun x hx y ↦ hqc.adj_toSubgraph_iff_of_isCycles hK_cycles hx y
        have hsupp_K : (K.connectedComponentMk u₀).supp = c.supp := by
          ext x
          simp only [ConnectedComponent.mem_supp_iff]
          constructor
          · intro hx
            have hr : K.Reachable u₀ x := (ConnectedComponent.exact hx).symm
            have hu₀' : H.connectedComponentMk u₀ = c := hu₀
            rw [← hu₀']
            exact ConnectedComponent.sound (hr.map (SimpleGraph.Hom.ofLE hK_le)).symm
          · intro hx
            have hu₀' : H.connectedComponentMk u₀ = c := hu₀
            have hr : H.Reachable u₀ x := ConnectedComponent.exact (hu₀'.trans hx.symm)
            obtain ⟨w⟩ := hr
            have hw_K : K.Reachable u₀ x := by
              suffices ∀ (a b : V) (w : H.Walk a b), a ∈ c.supp → K.Reachable a b from
                this u₀ x w hu₀
              intro a b w
              induction w with
              | nil => intro _; exact Reachable.refl _
              | @cons a₁ a₂ b₁ hadj w' ih =>
                intro ha₁
                have ha₂ : a₂ ∈ c.supp := by
                  rw [ConnectedComponent.mem_supp_iff] at ha₁ ⊢
                  exact (ConnectedComponent.sound hadj.reachable).symm.trans ha₁
                have hk1 : K.Adj a₁ a₂ :=
                  c.adj_spanningCoe_toSimpleGraph.mpr ⟨ha₁, hadj⟩
                exact hk1.reachable.trans (ih ha₂)
            exact ConnectedComponent.sound hw_K.symm
        have hq_span : q.toSubgraph.spanningCoe = K := by
          ext x y
          simp only [Subgraph.spanningCoe_adj]
          constructor
          · intro hxy
            exact (hq_adj x (q.toSubgraph.edge_vert hxy) y).mp hxy
          · intro hxy
            have hx_c : x ∈ c.supp := (c.adj_spanningCoe_toSimpleGraph.mp hxy).1
            have hx_q : x ∈ q.toSubgraph.verts := by
              rw [hqverts, hsupp_K]; exact hx_c
            exact (hq_adj x hx_q y).mpr hxy
        refine ⟨u₀, q.mapLe hK_le, hqc.mapLe hK_le, ?_⟩
        ext x y
        simp only [Subgraph.spanningCoe_adj, Walk.adj_toSubgraph_mapLe]
        exact Iff.of_eq (congrArg (fun G' : SimpleGraph V ↦ G'.Adj x y) hq_span)

/-! ### Appendix B.1 Claim (`main.tex:1135-1144`) -/

/-- Extended graph obtained by adjoining an artificial vertex `none : Option V` connected by a
single edge to a designated vertex `x : V` (`main.tex:1137-1138`). -/
def addArtificialEdgeGraph (G : SimpleGraph V) (x : V) : SimpleGraph (Option V) where
  Adj a b :=
    match a, b with
    | some u, some v => G.Adj u v
    | some u, none => u = x
    | none, some v => v = x
    | none, none => False
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨fun a h ↦ by
    cases a
    · exact h
    · exact G.loopless.irrefl _ h⟩

/-- Extended matching `M'` obtained by adding the artificial edge `{some x, none}` to `M`
(`main.tex:1138`). -/
def addArtificialMatching {G : SimpleGraph V} (M : G.Subgraph) (x : V) :
    (addArtificialEdgeGraph G x).Subgraph where
  verts := (some '' M.verts) ∪ {some x, none}
  Adj a b :=
    match a, b with
    | some u, some v => M.Adj u v
    | some u, none => u = x
    | none, some v => v = x
    | none, none => False
  adj_sub := by
    intro a b h
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact M.adj_sub h
  edge_vert := by
    intro a b h
    cases a <;> cases b
    · exact h.elim
    · exact Or.inr (Or.inr rfl)
    · subst h; exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨_, M.edge_vert h, rfl⟩
  symm := ⟨fun a b h ↦ by
    cases a <;> cases b
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩

/-- Zero-weight extension of `w` assigning weight `0` to any edge incident to the artificial
vertex `none` (`main.tex:1137`). -/
def addArtificialWeight (w : Sym2 V → ℝ) : Sym2 (Option V) → ℝ :=
  Sym2.lift ⟨fun a b ↦
    match a, b with
    | some u, some v => w s(u, v)
    | _, _ => 0,
    fun a b ↦ by cases a <;> cases b <;> simp [Sym2.eq_swap]⟩

theorem addArtificialWeight_some (w : Sym2 V → ℝ) (u v : V) :
    addArtificialWeight w s(some u, some v) = w s(u, v) := by
  rfl

theorem addArtificialWeight_none_left (w : Sym2 V → ℝ) (a : Option V) :
    addArtificialWeight w s(none, a) = 0 := by
  cases a <;> rfl

theorem addArtificialWeight_none_right (w : Sym2 V → ℝ) (a : Option V) :
    addArtificialWeight w s(a, none) = 0 := by
  cases a <;> rfl

theorem addArtificialMatching_isMatching {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {x : V} (hx : x ∉ M.verts) :
    (addArtificialMatching M x).IsMatching := by
  intro a ha
  cases a with
  | none =>
    refine ⟨some x, rfl, ?_⟩
    intro y hy
    cases y with
    | none => exact hy.elim
    | some v => exact congrArg some hy
  | some u =>
    by_cases hux : u = x
    · subst hux
      refine ⟨none, rfl, ?_⟩
      intro y hy
      cases y with
      | none => rfl
      | some v => exact (hx (M.edge_vert hy)).elim
    · have huM : u ∈ M.verts := by
        simp only [addArtificialMatching, Set.mem_union, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, Option.some.injEq, reduceCtorEq, or_false] at ha
        rcases ha with ⟨u', hu', rfl⟩ | rfl
        · exact hu'
        · exact (hux rfl).elim
      obtain ⟨v, huv, huniq⟩ := hM huM
      refine ⟨some v, huv, ?_⟩
      intro y hy
      cases y with
      | none => exact (hux hy).elim
      | some w => exact congrArg some (huniq w hy)

private lemma walk_lift_avoiding_none {G : SimpleGraph V} {x : V} {a b : Option V}
    (p : (addArtificialEdgeGraph G x).Walk a b) (hp : p.IsPath) (hnone : none ∉ p.support) :
    ∃ (u v : V) (_ : a = some u) (_ : b = some v) (q : G.Walk u v),
      q.IsPath ∧
      p.toSubgraph.edgeSet = Sym2.map Option.some '' q.toSubgraph.edgeSet ∧
      (∀ z ∈ q.support, some z ∈ p.support) := by
  induction p with
  | @nil a₀ =>
    cases a₀ with
    | none => exact (hnone (by simp)).elim
    | some u =>
      exact ⟨u, u, rfl, rfl, .nil, Walk.IsPath.nil, by simp, fun z hz ↦ by simpa using hz⟩
  | @cons a₁ a₂ b₁ hstep t ih =>
    cases a₁ with
    | none => exact (hnone (by simp)).elim
    | some u₁ =>
      have hnn' : none ∉ t.support := fun hm ↦ hnone (List.mem_cons_of_mem _ hm)
      obtain ⟨u₂, v, ha₂, hb₁, q', hq'p, hq'e, hq's⟩ := ih hp.of_cons hnn'
      subst ha₂
      have hstepG : G.Adj u₁ u₂ := hstep
      refine ⟨u₁, v, rfl, hb₁, Walk.cons hstepG q', ?_, ?_, ?_⟩
      · rw [Walk.cons_isPath_iff]
        refine ⟨hq'p, fun hmem ↦ ?_⟩
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1 (hq's u₁ hmem)
      · ext e
        induction e using Sym2.ind with
        | _ e₁ e₂ =>
          rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons,
            List.mem_cons]
          constructor
          · rintro (heq | hmem)
            · exact ⟨s(u₁, u₂), by simp, heq.symm⟩
            · have hmem' : s(e₁, e₂) ∈ t.toSubgraph.edgeSet :=
                t.adj_toSubgraph_iff_mem_edges.mpr hmem
              rw [hq'e] at hmem'
              obtain ⟨e', he', heq⟩ := hmem'
              refine ⟨e', ?_, heq⟩
              induction e' using Sym2.ind with
              | _ c₁ c₂ =>
                rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons]
                exact List.mem_cons_of_mem _ (q'.adj_toSubgraph_iff_mem_edges.mp he')
          · rintro ⟨e', he', heq⟩
            induction e' using Sym2.ind with
            | _ c₁ c₂ =>
              rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons,
                List.mem_cons] at he'
              rcases he' with hhd | htl
              · left
                rw [← heq, hhd]; rfl
              · right
                have hmem : s(e₁, e₂) ∈ Sym2.map Option.some '' q'.toSubgraph.edgeSet :=
                  ⟨s(c₁, c₂), q'.adj_toSubgraph_iff_mem_edges.mpr htl, heq⟩
                rw [← hq'e] at hmem
                exact t.adj_toSubgraph_iff_mem_edges.mp hmem
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        rcases hz with rfl | hz'
        · exact Or.inl rfl
        · exact Or.inr (hq's z hz')

private lemma walk_drop_none_start {G : SimpleGraph V} {x : V} {b : Option V}
    (p : (addArtificialEdgeGraph G x).Walk none b) (hp : p.IsPath) (hpnil : ¬p.Nil) :
    ∃ (v : V) (_ : b = some v) (q : G.Walk x v),
      q.IsPath ∧
      (p.toSubgraph.edgeSet =
        insert s(none, some x) (Sym2.map Option.some '' q.toSubgraph.edgeSet)) ∧
      (∀ u ∈ q.support, some u ∈ p.support) := by
  cases p with
  | nil => exact (hpnil Walk.Nil.nil).elim
  | @cons _ a _ hadj tail =>
    cases a with
    | none => exact hadj.elim
    | some u =>
      have hux : u = x := hadj
      subst hux
      have hnone_not : none ∉ tail.support := by
        have hnd := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      obtain ⟨u', v, hu', hb, q, hqp, hqe, hqs⟩ :=
        walk_lift_avoiding_none tail hp.of_cons hnone_not
      cases hu'
      refine ⟨v, hb, q, hqp, ?_, fun z hz ↦ List.mem_cons_of_mem none (hqs z hz)⟩
      ext e
      induction e using Sym2.ind with
      | _ e₁ e₂ =>
        rw [Subgraph.mem_edgeSet, Walk.adj_toSubgraph_iff_mem_edges, Walk.edges_cons,
          List.mem_cons, Set.mem_insert_iff, ← hqe, Subgraph.mem_edgeSet,
          Walk.adj_toSubgraph_iff_mem_edges]

private lemma edgeSetWeight_image_some [Finite V] (w : Sym2 V → ℝ) (s : Set (Sym2 V)) :
    edgeSetWeight (addArtificialWeight w) (Sym2.map Option.some '' s) = edgeSetWeight w s := by
  classical
  have hs : s.Finite := Set.toFinite s
  have hinj : Function.Injective (Sym2.map (@Option.some V)) :=
    Sym2.map.injective (Option.some_injective V)
  have him : (Sym2.map Option.some '' s).Finite := hs.image _
  rw [edgeSetWeight_eq_sum_toFinset _ him, edgeSetWeight_eq_sum_toFinset _ hs]
  have hfin : him.toFinset = hs.toFinset.image (Sym2.map Option.some) := by
    ext e; simp
  rw [hfin, Finset.sum_image (fun a _ b _ h ↦ hinj h)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

/-- **Appendix B.1 Claim (`main.tex:1139-1144`)**: adding an artificial vertex `none` and a
zero-weight matched edge `{some x, none}` creates no new weight-augmenting `k`-paths: any
weight-augmenting `k`-path for `M'` in the extended graph yields (by dropping the artificial edge
if present) a weight-augmenting `k`-path for `M` in `G`. (Combined with
`addArtificialMatching_isMatching` when `x ∉ M.verts`, `M'` is a valid matching.) -/
theorem appendix_claim_artificial_edge [Finite V] {G : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {M : G.Subgraph} {x : V} {k : ℕ}
    (h : HasWeightAugmentingKPath (addArtificialWeight w) (addArtificialMatching M x) k) :
    HasWeightAugmentingKPath w M k := by
  classical
  let G' := addArtificialEdgeGraph G x
  let M' := addArtificialMatching M x
  let w' := addArtificialWeight w
  obtain ⟨a, b, p, hp⟩ := hasWeightAugmentingKPath_iff.mp h
  rw [hasWeightAugmentingKPath_iff]
  have hM'_edge : M'.edgeSet = insert s(none, some x) (Sym2.map Option.some '' M.edgeSet) := by
    ext e
    induction e using Sym2.ind with
    | _ e₁ e₂ =>
      cases e₁ <;> cases e₂
      · simp only [M', addArtificialMatching, Subgraph.mem_edgeSet, Set.mem_insert_iff,
          Set.mem_image, Sym2.eq_iff, reduceCtorEq, and_false, false_or, false_iff]
        rintro (⟨h, _⟩ | ⟨e', _, heq⟩)
        · exact h
        · induction e' using Sym2.ind with
          | _ c₁ c₂ =>
            change s(some c₁, some c₂) = s(none, none) at heq
            simp at heq
      · simp only [M', addArtificialMatching, Subgraph.mem_edgeSet, Set.mem_insert_iff,
          Set.mem_image, Sym2.eq_iff, reduceCtorEq, and_false, or_false, Option.some.injEq,
          true_and]
        refine ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
        rcases h with rfl | ⟨e', _, heq⟩
        · rfl
        · induction e' using Sym2.ind with
          | _ c₁ c₂ =>
            change s(some c₁, some c₂) = _ at heq
            simp at heq
      · simp only [M', addArtificialMatching, Subgraph.mem_edgeSet, Set.mem_insert_iff,
          Set.mem_image, Sym2.eq_iff, reduceCtorEq, false_and, Option.some.injEq,
          and_true, false_or]
        refine ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
        rcases h with rfl | ⟨e', _, heq⟩
        · rfl
        · induction e' using Sym2.ind with
          | _ c₁ c₂ =>
            change s(some c₁, some c₂) = _ at heq
            simp at heq
      · simp only [M', addArtificialMatching, Subgraph.mem_edgeSet, Set.mem_insert_iff,
          Set.mem_image]
        constructor
        · intro h; exact Or.inr ⟨s(_, _), h, rfl⟩
        · rintro (h | ⟨e', he', heq⟩)
          · simp at h
          · induction e' using Sym2.ind with
            | _ c₁ c₂ =>
              change s(some c₁, some c₂) = s(some _, some _) at heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · cases h1; cases h2; exact he'
              · cases h1; cases h2; exact he'.symm
  -- Helper: from a lifted path `q : G.Walk u v` whose edge image equals `p.edgeSet \ {s(none, x)}`,
  -- deduce `IsWeightAugmentingKPath w M k q`.
  have finish : ∀ {u v : V} (q : G.Walk u v),
      q.IsPath →
      (p.toSubgraph.edgeSet = Sym2.map Option.some '' q.toSubgraph.edgeSet ∨
        p.toSubgraph.edgeSet =
          insert s(none, some x) (Sym2.map Option.some '' q.toSubgraph.edgeSet)) →
      IsWeightAugmentingKPath w M k q := by
    intro u v q hqp hpe
    have hinj : Function.Injective (Sym2.map (@Option.some V)) :=
      Sym2.map.injective (Option.some_injective V)
    have hnot_some : ∀ s : Set (Sym2 V), s(none, some x) ∉ Sym2.map Option.some '' s := by
      rintro s ⟨e, _, heq⟩
      induction e using Sym2.ind with
      | _ c₁ c₂ =>
        change s(some c₁, some c₂) = s(none, some x) at heq
        simp at heq
    have hsdiff : p.toSubgraph.edgeSet \ M'.edgeSet =
        Sym2.map Option.some '' (q.toSubgraph.edgeSet \ M.edgeSet) := by
      rw [hM'_edge]
      rcases hpe with h1 | h2
      · rw [h1]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro ⟨⟨e', he', rfl⟩, hnot⟩
          refine ⟨e', ⟨he', fun hm ↦ hnot (Or.inr ⟨e', hm, rfl⟩)⟩, rfl⟩
        · rintro ⟨e', ⟨he', hnM⟩, rfl⟩
          refine ⟨⟨e', he', rfl⟩, ?_⟩
          rintro (heq | ⟨e'', he'', heq⟩)
          · exact hnot_some {e'} ⟨e', rfl, heq⟩
          · exact hnM (hinj heq ▸ he'')
      · rw [h2]
        ext e
        simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro ⟨rfl | ⟨e', he', rfl⟩, hnot⟩
          · exact (hnot (Or.inl rfl)).elim
          · refine ⟨e', ⟨he', fun hm ↦ hnot (Or.inr ⟨e', hm, rfl⟩)⟩, rfl⟩
        · rintro ⟨e', ⟨he', hnM⟩, rfl⟩
          refine ⟨Or.inr ⟨e', he', rfl⟩, ?_⟩
          rintro (heq | ⟨e'', he'', heq⟩)
          · exact hnot_some {e'} ⟨e', rfl, heq⟩
          · exact hnM (hinj heq ▸ he'')
    have hinter : M'.edgeSet ∩ p.toSubgraph.edgeSet =
        Sym2.map Option.some '' (M.edgeSet ∩ q.toSubgraph.edgeSet) ∨
        M'.edgeSet ∩ p.toSubgraph.edgeSet =
          insert s(none, some x) (Sym2.map Option.some '' (M.edgeSet ∩ q.toSubgraph.edgeSet)) := by
      rw [hM'_edge]
      rcases hpe with h1 | h2
      · left; rw [h1]
        ext e
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro ⟨rfl | ⟨e₁, he₁, rfl⟩, ⟨e₂, he₂, heq⟩⟩
          · exact (hnot_some {e₂} ⟨e₂, rfl, heq⟩).elim
          · exact ⟨e₁, ⟨he₁, hinj heq ▸ he₂⟩, rfl⟩
        · rintro ⟨e', ⟨he₁, he₂⟩, rfl⟩
          exact ⟨Or.inr ⟨e', he₁, rfl⟩, ⟨e', he₂, rfl⟩⟩
      · right; rw [h2]
        ext e
        simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_image]
        constructor
        · rintro ⟨rfl | ⟨e₁, he₁, rfl⟩, h2' | ⟨e₂, he₂, heq⟩⟩
          · exact Or.inl rfl
          · exact (hnot_some {e₂} ⟨e₂, rfl, heq⟩).elim
          · exact (hnot_some {e₁} ⟨e₁, rfl, h2'⟩).elim
          · exact Or.inr ⟨e₁, ⟨he₁, hinj heq ▸ he₂⟩, rfl⟩
        · rintro (rfl | ⟨e', ⟨he₁, he₂⟩, rfl⟩)
          · exact ⟨Or.inl rfl, Or.inl rfl⟩
          · exact ⟨Or.inr ⟨e', he₁, rfl⟩, Or.inr ⟨e', he₂, rfl⟩⟩
    have hcard : (q.toSubgraph.edgeSet \ M.edgeSet).ncard = k := by
      have hc' : (p.toSubgraph.edgeSet \ M'.edgeSet).ncard = k := hp.card_nonMatching
      rw [← hc', hsdiff, Set.ncard_image_of_injective _ hinj]
    have hwt : matchingWeight w M < matchingWeight w (symmDiffSubgraph M q.toSubgraph) := by
      rw [matchingWeight_symmDiffSubgraph_gt_iff]
      have hwt' : edgeSetWeight w' (M'.edgeSet ∩ p.toSubgraph.edgeSet) <
          edgeSetWeight w' (p.toSubgraph.edgeSet \ M'.edgeSet) :=
        (matchingWeight_symmDiffSubgraph_gt_iff w' M' p.toSubgraph).mp hp.weight_lt
      rw [hsdiff, edgeSetWeight_image_some] at hwt'
      rcases hinter with h1 | h2
      · rw [h1, edgeSetWeight_image_some] at hwt'
        exact hwt'
      · rw [h2] at hwt'
        have hdisj : Disjoint ({s(none, some x)} : Set (Sym2 (Option V)))
            (Sym2.map Option.some '' (M.edgeSet ∩ q.toSubgraph.edgeSet)) :=
          Set.disjoint_singleton_left.mpr (hnot_some _)
        have hunion : insert s(none, some x)
            (Sym2.map Option.some '' (M.edgeSet ∩ q.toSubgraph.edgeSet)) =
            {s(none, some x)} ∪ (Sym2.map Option.some '' (M.edgeSet ∩ q.toSubgraph.edgeSet)) :=
          rfl
        rw [hunion, edgeSetWeight_union_disjoint w' (Set.finite_singleton _) (Set.toFinite _) hdisj,
          edgeSetWeight_singleton] at hwt'
        have hw0 : w' s(none, some x) = 0 := addArtificialWeight_none_left w (some x)
        rw [hw0, zero_add, edgeSetWeight_image_some] at hwt'
        exact hwt'
    have hq_not_nil : ¬q.Nil := by
      intro hnil
      have he : q.toSubgraph.edgeSet = ∅ := by
        cases hnil; simp
      have hk0 : k = 0 := by rw [← hcard, he]; simp
      have h1k := hp.one_le (fun e he ↦ by
        induction e using Sym2.ind with
        | _ e₁ e₂ =>
          cases e₁ <;> cases e₂
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
          · exact hw _ he)
      omega
    have hq_adj_iff : ∀ y z : V, q.toSubgraph.Adj y z ↔ p.toSubgraph.Adj (some y) (some z) := by
      intro y z
      have : s(some y, some z) ∈ p.toSubgraph.edgeSet ↔ s(y, z) ∈ q.toSubgraph.edgeSet := by
        have hmap : s(some y, some z) = Sym2.map Option.some s(y, z) := rfl
        rcases hpe with h1 | h2
        · rw [h1, hmap]
          exact ⟨fun ⟨e', he', heq⟩ ↦ hinj heq ▸ he', fun h ↦ ⟨s(y, z), h, rfl⟩⟩
        · rw [h2, hmap]
          simp only [Set.mem_insert_iff, Set.mem_image]
          constructor
          · rintro (heq | ⟨e', he', heq⟩)
            · simp at heq
            · exact hinj heq ▸ he'
          · intro h; exact Or.inr ⟨s(y, z), h, rfl⟩
      exact this.symm
    have hq_alt : q.toSubgraph.spanningCoe.IsAlternating M.spanningCoe := by
      intro y z₁ z₂ hne hz₁ hz₂
      have hne' : (some z₁ : Option V) ≠ some z₂ := fun h ↦ hne (Option.some.inj h)
      exact hp.isAlternating hne' ((hq_adj_iff y z₁).mp hz₁) ((hq_adj_iff y z₂).mp hz₂)
    have hq_symm : (symmDiffSubgraph M q.toSubgraph).IsMatching := by
      rw [isMatching_symmDiffSubgraph_iff]
      intro y z₁ z₂ hz₁ hz₂
      have hp_match := isMatching_symmDiffSubgraph_iff.mp hp.symmDiff_isMatching
      have h1 : (M'.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj (some y) (some z₁) := by
        rw [SimpleGraph.symmDiff_adj] at hz₁ ⊢
        simp only [Subgraph.spanningCoe_adj, hq_adj_iff] at hz₁ ⊢
        exact hz₁
      have h2 : (M'.spanningCoe ∆ p.toSubgraph.spanningCoe).Adj (some y) (some z₂) := by
        rw [SimpleGraph.symmDiff_adj] at hz₂ ⊢
        simp only [Subgraph.spanningCoe_adj, hq_adj_iff] at hz₂ ⊢
        exact hz₂
      exact Option.some.inj (hp_match (some y) (some z₁) (some z₂) h1 h2)
    exact ⟨⟨hqp, hq_not_nil, hq_alt, hq_symm, hwt⟩, hcard⟩
  -- Split on whether `none ∈ p.support`
  by_cases hnone : none ∈ p.support
  · -- Since `none` has degree 1 in `G'`, `none` must be an endpoint of `p`
    have hend : a = none ∨ b = none := by
      by_contra hnot
      push Not at hnot
      obtain ⟨i, hi_eq, hi_le⟩ := p.mem_support_iff_exists_getVert.mp hnone
      have hi0 : i ≠ 0 := by rintro rfl; exact hnot.1 (p.getVert_zero.symm.trans hi_eq)
      have hil : i < p.length := by
        rcases hi_le.lt_or_eq with h | h
        · exact h
        · subst h; exact (hnot.2 (p.getVert_length.symm.trans hi_eq)).elim
      have hN := hp.isPath.neighborSet_toSubgraph_internal hi0 hil
      have ha1 : G'.Adj none (p.getVert (i - 1)) := by
        have hm : p.getVert (i - 1) ∈ p.toSubgraph.neighborSet (p.getVert i) := by rw [hN]; simp
        rw [← hi_eq]
        exact p.toSubgraph.adj_sub hm
      have ha2 : G'.Adj none (p.getVert (i + 1)) := by
        have hm : p.getVert (i + 1) ∈ p.toSubgraph.neighborSet (p.getVert i) := by rw [hN]; simp
        rw [← hi_eq]
        exact p.toSubgraph.adj_sub hm
      have h1 : p.getVert (i - 1) = some x := by
        cases h : p.getVert (i - 1) with
        | none => rw [h] at ha1; exact ha1.elim
        | some v => rw [h] at ha1; exact congrArg some ha1
      have h2 : p.getVert (i + 1) = some x := by
        cases h : p.getVert (i + 1) with
        | none => rw [h] at ha2; exact ha2.elim
        | some v => rw [h] at ha2; exact congrArg some ha2
      have := hp.isPath.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
        (by rw [Set.mem_ofPred_eq]; omega) (h1.trans h2.symm)
      omega
    rcases hend with rfl | rfl
    · obtain ⟨v, _, q, hqp, hqe, _⟩ := walk_drop_none_start p hp.isPath hp.not_nil
      exact ⟨x, v, q, finish q hqp (Or.inr hqe)⟩
    · have hrev_path : p.reverse.IsPath := hp.isPath.reverse
      have hrev_nil : ¬p.reverse.Nil := fun h ↦ hp.not_nil (by simpa using h)
      obtain ⟨v, _, q, hqp, hqe, _⟩ := walk_drop_none_start p.reverse hrev_path hrev_nil
      have hpe : p.toSubgraph.edgeSet = p.reverse.toSubgraph.edgeSet := by
        ext e
        induction e using Sym2.ind with
        | _ e₁ e₂ => simp [Walk.toSubgraph_reverse]
      exact ⟨x, v, q, finish q hqp (Or.inr (hpe.trans hqe))⟩
  · obtain ⟨u, v, _, _, q, hqp, hqe, _⟩ := walk_lift_avoiding_none p hp.isPath hnone
    exact ⟨u, v, q, finish q hqp (Or.inl hqe)⟩

end Papers.arxiv_2104_13098
