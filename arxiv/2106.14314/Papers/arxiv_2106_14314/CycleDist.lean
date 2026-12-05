module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.Paths
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Distances and Basic Lower Bounds

This module develops shortest-path distance formulas and basic truncated-metric-dimension lemmas
for the cycle graph `cycleGraph n` ($n \ge 3$), supporting Corollary 3.2 of Richard C. Tillquist,
Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs*
(`arXiv:2106.14314v1`):

1. **Cyclic modular arithmetic**: `Papers.arxiv_2106_14314.cyclic_mod_sub_eq_sub` and
   `Papers.arxiv_2106_14314.cyclic_mod_sub_eq_wrap`.
2. **Exact shortest-path distance in `cycleGraph n`**:
   `Papers.arxiv_2106_14314.dist_cycleGraph`,
   `Papers.arxiv_2106_14314.dist_cycleGraph_succ_eq_one`, and
   `Papers.arxiv_2106_14314.cycle_dist_eq_min_arc`.
3. **Basic lower bound and sorting helpers**:
   `Papers.arxiv_2106_14314.two_le_truncatedMetricDim_cycleGraph`,
   `Papers.arxiv_2106_14314.pairwise_lt_sort_cycle`, and
   `Papers.arxiv_2106_14314.min_truncated_cycle_dist_eq_of_le`.

## Main declarations

* `Papers.arxiv_2106_14314.dist_cycleGraph`.
* `Papers.arxiv_2106_14314.two_le_truncatedMetricDim_cycleGraph`.
* `Papers.arxiv_2106_14314.cycle_dist_eq_min_arc`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Supporting cycle distance and $\beta_k(C_n) \ge 2$ prerequisites for Corollary 3.2
    (``): `Papers.arxiv_2106_14314.dist_cycleGraph`,
    `Papers.arxiv_2106_14314.two_le_truncatedMetricDim_cycleGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Cycle Distance and Basic Arithmetic Helpers -/

/-- Cyclic modular subtraction without wrap-around: `(a + n - b) % n = a - b` when
`b ≤ a < n`. -/
theorem cyclic_mod_sub_eq_sub {n a b : ℕ} (ha : a < n) (hb : b ≤ a) :
    (a + n - b) % n = a - b := by
  rw [show a + n - b = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Cyclic modular subtraction with wrap-around: `(a + n - b) % n = a + n - b` when
`a < b < n`. -/
theorem cyclic_mod_sub_eq_wrap {n a b : ℕ} (hb : b < n) (hab : a < b) :
    (a + n - b) % n = a + n - b :=
  Nat.mod_eq_of_lt (by omega)

/-- Shortest-path distance in the cycle graph `cycleGraph n` for `n ≥ 3`:
`min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n)`. -/
theorem dist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (cycleGraph n).dist u v = min ((u.val + n - v.val) % n) ((v.val + n - u.val) % n) := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  apply le_antisymm
  · suffices hstep : ∀ d : ℕ, ∀ a b : Fin n, (a.val + d) % n = b.val →
        (cycleGraph n).dist a b ≤ d by
      refine le_min ?_ ?_
      · rw [dist_comm]
        exact hstep ((u.val + n - v.val) % n) v u (by
          have hv := v.isLt; have hu := u.isLt
          rcases le_total v.val u.val with h | h
          · rw [cyclic_mod_sub_eq_sub hu h, show v.val + (u.val - v.val) = u.val by omega,
              Nat.mod_eq_of_lt hu]
          · rcases eq_or_lt_of_le h with heq | hlt
            · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hv]
            · rw [cyclic_mod_sub_eq_wrap hv hlt,
                show v.val + (u.val + n - v.val) = u.val + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hu])
      · exact hstep ((v.val + n - u.val) % n) u v (by
          have hv := v.isLt; have hu := u.isLt
          rcases le_total u.val v.val with h | h
          · rw [cyclic_mod_sub_eq_sub hv h, show u.val + (v.val - u.val) = v.val by omega,
              Nat.mod_eq_of_lt hv]
          · rcases eq_or_lt_of_le h with heq | hlt
            · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hu]
            · rw [cyclic_mod_sub_eq_wrap hu hlt,
                show u.val + (v.val + n - u.val) = v.val + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt hv])
    intro d
    induction d with
    | zero =>
      intro a b hab
      have : a = b := Fin.ext (by rw [add_zero, Nat.mod_eq_of_lt a.isLt] at hab; exact hab)
      subst this; simp
    | succ d ih =>
      intro a b hab
      have hadj : (cycleGraph n).Adj a (a + 1) := TauCeti.cycleGraph_adj_add_one hn a
      have h1 : (cycleGraph n).dist a (a + 1) = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 : (cycleGraph n).dist (a + 1) b ≤ d := ih (a + 1) b (by
        have hval : (a + 1 : Fin n).val = (a.val + 1) % n := by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hval, Nat.mod_add_mod]
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using hab)
      calc (cycleGraph n).dist a b
          ≤ (cycleGraph n).dist a (a + 1) + (cycleGraph n).dist (a + 1) b :=
            hconn.dist_triangle
        _ ≤ 1 + d := by omega
        _ = d + 1 := by omega
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [← hp]; clear hp
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [Walk.length_cons]
      have hstep := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj
      have htri : min ((a.val + n - c.val) % n) ((c.val + n - a.val) % n) ≤
          min ((b.val + n - c.val) % n) ((c.val + n - b.val) % n) + 1 := by
        have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
        have hstep1 : ∀ x y : Fin n, y = x + 1 →
            min ((x.val + n - c.val) % n) ((c.val + n - x.val) % n) ≤
              min ((y.val + n - c.val) % n) ((c.val + n - y.val) % n) + 1 := by
          intro x y hy
          have hx := x.isLt
          have h1lt : 1 < n := by omega
          have h1val : (1 : Fin n).val = 1 := by
            change 1 % n = 1; exact Nat.mod_eq_of_lt h1lt
          have hyval : y.val = if x.val + 1 = n then 0 else x.val + 1 := by
            rw [hy, Fin.val_add, h1val]
            split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [hyval]
          by_cases hxn : x.val + 1 = n
          · simp only [hxn, ↓reduceIte]
            by_cases hc0 : c.val = 0
            · have h1m : (x.val + n - c.val) % n = x.val := by
                rw [hc0, tsub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              have h2m : (c.val + n - x.val) % n = 1 := by
                rw [hc0, zero_add, show n - x.val = 1 by omega, Nat.mod_eq_of_lt h1lt]
              have h3m : (0 + n - c.val) % n = 0 := by rw [hc0]; simp
              have h4m : (c.val + n - 0) % n = 0 := by rw [hc0]; simp
              rw [h1m, h2m, h3m, h4m]; omega
            · have hcx_le : c.val ≤ x.val := by omega
              rcases eq_or_lt_of_le hcx_le with hcx | hcx_lt
              · rw [hcx, Nat.add_sub_cancel_left, Nat.mod_self]; omega
              · rw [cyclic_mod_sub_eq_sub hx hcx_le, cyclic_mod_sub_eq_wrap hx hcx_lt,
                  Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc,
                  Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - c.val < n)]
                omega
          · simp only [hxn, ↓reduceIte]
            rcases lt_trichotomy x.val c.val with hlt | heq | hgt
            · rw [cyclic_mod_sub_eq_wrap hc hlt, cyclic_mod_sub_eq_sub hc (by omega),
                cyclic_mod_sub_eq_sub hc (by omega)]
              rcases eq_or_lt_of_le (show x.val + 1 ≤ c.val by omega) with hc1 | hc2
              · rw [hc1, Nat.add_sub_cancel_left, Nat.mod_self]; omega
              · rw [cyclic_mod_sub_eq_wrap hc hc2]; omega
            · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
              exact Nat.le_add_left _ _
            · rw [cyclic_mod_sub_eq_sub hx (by omega), cyclic_mod_sub_eq_wrap hx (by omega),
                cyclic_mod_sub_eq_sub (by omega : x.val + 1 < n) (by omega),
                cyclic_mod_sub_eq_wrap (by omega : x.val + 1 < n) (by omega)]
              omega
        rcases hstep with rfl | rfl
        · exact hstep1 a (a + 1) rfl
        · have hx := b.isLt
          have h1lt : 1 < n := by omega
          have h1val : (1 : Fin n).val = 1 := by
            change 1 % n = 1; exact Nat.mod_eq_of_lt h1lt
          have haval : (b + 1 : Fin n).val = if b.val + 1 = n then 0 else b.val + 1 := by
            rw [Fin.val_add, h1val]
            split_ifs with h
            · rw [h, Nat.mod_self]
            · exact Nat.mod_eq_of_lt (by omega)
          rw [haval]
          by_cases hbn : b.val + 1 = n
          · simp only [hbn, ↓reduceIte]
            by_cases hc0 : c.val = 0
            · have h1m : (b.val + n - c.val) % n = b.val := by
                rw [hc0, tsub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
              have h2m : (c.val + n - b.val) % n = 1 := by
                rw [hc0, zero_add, show n - b.val = 1 by omega, Nat.mod_eq_of_lt h1lt]
              have h3m : (0 + n - c.val) % n = 0 := by rw [hc0]; simp
              have h4m : (c.val + n - 0) % n = 0 := by rw [hc0]; simp
              rw [h1m, h2m, h3m, h4m]; omega
            · have hcb_le : c.val ≤ b.val := by omega
              rcases eq_or_lt_of_le hcb_le with hcb | hcb_lt
              · rw [hcb, Nat.add_sub_cancel_left, Nat.mod_self]
                have hm1 : (0 + n - b.val) % n = 1 := by
                  rw [zero_add, show n - b.val = 1 by omega, Nat.mod_eq_of_lt h1lt]
                rw [hm1]; exact (min_le_left _ _).trans (by omega)
              · rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hc,
                  Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - c.val < n),
                  cyclic_mod_sub_eq_sub hx hcb_le,
                  cyclic_mod_sub_eq_wrap hx hcb_lt]
                omega
          · simp only [hbn, ↓reduceIte]
            rcases lt_trichotomy b.val c.val with hlt | heq | hgt
            · rw [cyclic_mod_sub_eq_wrap hc hlt, cyclic_mod_sub_eq_sub hc (by omega),
                cyclic_mod_sub_eq_sub hc (by omega)]
              rcases eq_or_lt_of_le (show b.val + 1 ≤ c.val by omega) with hc1 | hc2
              · have hb1c : b.val + 1 = c.val := by omega
                rw [hb1c, Nat.add_sub_cancel_left, Nat.mod_self]
                omega
              · rw [cyclic_mod_sub_eq_wrap hc hc2]; omega
            · rw [heq, Nat.add_sub_cancel_left, Nat.mod_self]
              have hm1 : (c.val + 1 + n - c.val) % n = 1 := by
                rw [show c.val + 1 + n - c.val = 1 + n by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt h1lt]
              rw [hm1]; exact (min_le_left _ _).trans (by omega)
            · rw [cyclic_mod_sub_eq_sub hb (by omega), cyclic_mod_sub_eq_wrap hb (by omega),
                cyclic_mod_sub_eq_sub (by omega : b.val + 1 < n) (by omega),
                cyclic_mod_sub_eq_wrap (by omega : b.val + 1 < n) (by omega)]
              omega
      omega

/-- Cyclic distance between `u` and `v` in `cycleGraph n` is `1` when
`(u.val + 1) % n = v.val`. -/
theorem dist_cycleGraph_succ_eq_one {n : ℕ} (hn : 3 ≤ n) {u v : Fin n}
    (h : (u.val + 1) % n = v.val) : (cycleGraph n).dist u v = 1 := by
  have : NeZero n := ⟨by omega⟩
  have h1lt : 1 < n := by omega
  have h1val : (1 : Fin n).val = 1 := by change 1 % n = 1; exact Nat.mod_eq_of_lt h1lt
  have hv_eq : v = u + 1 := Fin.ext (by rw [Fin.val_add, h1val, h])
  rw [hv_eq, dist_eq_one_iff_adj]
  exact TauCeti.cycleGraph_adj_add_one hn u

/-- Every cycle $C_n$ ($n \ge 3$) has $k$-truncated metric dimension at least $2$ for $k > 0$. -/
theorem two_le_truncatedMetricDim_cycleGraph {n k : ℕ} (hn : 3 ≤ n) (hk : 0 < k) :
    2 ≤ truncatedMetricDim (cycleGraph n) k := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  have hge1 : 1 ≤ truncatedMetricDim (cycleGraph n) k :=
    one_le_truncatedMetricDim (cycleGraph n) k
  by_contra hlt
  have heq1 : truncatedMetricDim (cycleGraph n) k = 1 := by omega
  obtain ⟨m, -, ⟨f⟩⟩ := (truncatedMetricDim_eq_one_iff_nonempty_iso_pathGraph hconn hk).mp heq1
  have hm : m = n := by simpa using (Fintype.card_congr f.toEquiv).symm
  let v0 : Fin n := f.symm ⟨0, by omega⟩
  have hdeg_c : (cycleGraph n).degree v0 = 2 := by
    have hset : (cycleGraph n).neighborFinset v0 = {v0 - 1, v0 + 1} := by
      ext x
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | h
        · exact Or.inr rfl
        · left; rw [h]; abel
      · rintro (rfl | rfl)
        · have hadj := TauCeti.cycleGraph_adj_add_one hn (v0 - 1)
          simpa [sub_add_cancel] using hadj.symm
        · exact TauCeti.cycleGraph_adj_add_one hn v0
    rw [degree, hset]
    have hne : v0 - 1 ≠ v0 + 1 := by
      intro h
      have h2 : (2 : Fin n) = 0 := by
        have := congrArg (· - v0 + 1) h
        have hr1 : v0 - 1 - v0 + 1 = (0 : Fin n) := by abel
        have hr2 : v0 + 1 - v0 + 1 = (2 : Fin n) := by
          rw [add_sub_cancel_left]
          exact Fin.ext (by
            change (1 % n + 1 % n) % n = 2 % n
            have h1lt : 1 < n := by omega
            have h2lt : 2 < n := by omega
            rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt])
        rw [hr1, hr2] at this
        exact this.symm
      have hval := congrArg Fin.val h2
      have h2lt : 2 < n := by omega
      have h2val : (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt h2lt
      rw [h2val, Fin.val_zero] at hval
      omega
    exact Finset.card_pair hne
  have hdeg_p : (pathGraph m).degree ⟨0, by omega⟩ = 1 := by
    have h1lt : 1 < m := by omega
    have hset : (pathGraph m).neighborFinset ⟨0, by omega⟩ = {⟨1, h1lt⟩} := by
      ext x
      simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [degree, hset, Finset.card_singleton]
  have hdeg_eq : (cycleGraph n).degree v0 = (pathGraph m).degree ⟨0, by omega⟩ := by
    have h0 : f v0 = ⟨0, by omega⟩ := f.apply_symm_apply _
    rw [← h0, f.degree_eq v0]
  omega

/-- Sorting a finite set `S : Finset ℕ` in ascending order produces a strictly increasing
list. -/
theorem pairwise_lt_sort_cycle (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.Nodup] at hnd
  exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2

/-- Shortest-path distance in `cycleGraph n` from `x` to `⟨c, hc⟩` expressed by comparing `x.val`
and `c` without modular arithmetic. -/
theorem cycle_dist_eq_min_arc {n : ℕ} (hn : 3 ≤ n) (x : Fin n) (c : ℕ) (hc : c < n) :
    (cycleGraph n).dist x ⟨c, hc⟩ =
      if x.val ≤ c then min (c - x.val) (x.val + n - c)
      else min (x.val - c) (c + n - x.val) := by
  rw [dist_cycleGraph hn]
  have hx := x.isLt
  split_ifs with h
  · rcases eq_or_lt_of_le h with heq | hlt
    · simp [heq]
    · rw [cyclic_mod_sub_eq_wrap hc hlt, cyclic_mod_sub_eq_sub hc h, min_comm]
  · have hlt_cx : c < x.val := by omega
    have hle_cx : c ≤ x.val := hlt_cx.le
    rw [cyclic_mod_sub_eq_sub hx hle_cx, cyclic_mod_sub_eq_wrap hx hlt_cx]

/-- If two numbers agree under `(k + 1)`-truncation and the first is at most `k`, they are
equal. -/
theorem min_truncated_cycle_dist_eq_of_le (a b k : ℕ) (h : min a (k + 1) = min b (k + 1))
    (ha : a ≤ k) : a = b := by
  omega

end Papers.arxiv_2106_14314
