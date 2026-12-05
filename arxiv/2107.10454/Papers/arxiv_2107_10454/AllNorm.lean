module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# All-norm TSP: 8-Approximation via Geometric-Covering (`main.tex:423-453, 632-681`)

This module formalizes Section 3.1 of Farhadi–Toriello–Tetali (`arXiv:2107.10454`):

* `joinClosedWalks`, `walkLen_joinClosedWalks`, `walkLen_joinClosedWalks_take_prefix`: closed-walk
  concatenation API reused by both Section 3.1 and Section 4.
* `geometricCoveringRoute`, `geometricCovering_stepTime_le_eight`,
  `geometricCovering_isAllNormApprox_eight`: given a family of good $k$-trees, concatenating
  Euler/DFS traversals of maximal good trees of weight at most $b \cdot 2^i$ and shortcutting
  yields an $8$-approximate route simultaneously for every symmetric norm
  (`Seminorm.IsSymmetricGauge`), including $L_p$-TSP, TFP, TRP, and path-TSP.
* `theorem_allNorm_eight_approx`: unconditional existence of an $8$-approximate all-norm-TSP
  route on every finite pseudometric space (`thm:8apx`, instantiating `exists_goodKTree`).
* `geometricCovering_trp_three_gap`: the asymptotic factor-$3$ gap of Algorithm 1 on
  $\{0, 1, 2, 4, \dots, 2^m\}$ for TRP (`main.tex:680`).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped ENNReal BigOperators

/-! ### Helper: Joining closed walks starting and ending at `s` -/

section ClosedWalksBase

variable {V : Type*}

/-- Join a list of closed walks starting and ending at `s` into a single closed walk starting
and ending at `s`, avoiding redundant junction duplicates of `s`. -/
def joinClosedWalks (s : V) : List (List V) → List V
  | [] => [s]
  | w :: ws => w ++ (joinClosedWalks s ws).tail

/-- `joinClosedWalks s ws` starts at `s` when every walk in `ws` starts at `s`. -/
theorem joinClosedWalks_head (s : V) :
    ∀ ws : List (List V), (∀ w ∈ ws, w.head? = some s) →
      (joinClosedWalks s ws).head? = some s
  | [], _ => rfl
  | w :: ws, h => by
    have hw : w.head? = some s := h w List.mem_cons_self
    have hne : w ≠ [] := fun hnil ↦ by rw [hnil] at hw; simp at hw
    unfold joinClosedWalks
    rw [List.head?_append_of_ne_nil _ hne, hw]

/-- Every vertex appearing in any constituent walk `w ∈ ws` appears in `joinClosedWalks s ws`. -/
theorem mem_joinClosedWalks_of_mem (s : V) :
    ∀ (ws : List (List V)) {w : List V} {v : V},
      (∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s) →
      w ∈ ws → v ∈ w → v ∈ joinClosedWalks s ws
  | [], _, _, _, hw, _ => nomatch hw
  | u :: ws, w, v, hall, hw, hv => by
    unfold joinClosedWalks
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact List.mem_append_left _ hv
    · have ih := mem_joinClosedWalks_of_mem s ws
        (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) hmem hv
      have hhead := joinClosedWalks_head s ws
        (fun x hx ↦ (hall x (List.mem_cons_of_mem _ hx)).1)
      cases htail : joinClosedWalks s ws with
      | nil => rw [htail] at hhead; simp at hhead
      | cons a tl =>
        rw [htail] at hhead ih
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a
        rcases List.mem_cons.mp ih with hvs | htl
        · rw [hvs]
          exact List.mem_append_left _ (List.mem_of_mem_head? (hall u List.mem_cons_self).1)
        · exact List.mem_append_right _ (by simpa using htl)

end ClosedWalksBase

section ClosedWalksLen

variable {V : Type*} [PseudoMetricSpace V]

/-- The length of `joinClosedWalks s ws` equals the sum of the lengths of its constituent closed
walks. -/
theorem walkLen_joinClosedWalks (s : V) :
    ∀ ws : List (List V), (∀ w ∈ ws, w.head? = some s ∧ w.getLast? = some s) →
      walkLen (joinClosedWalks s ws) = (ws.map walkLen).sum
  | [], _ => by unfold joinClosedWalks; simp
  | w :: ws, hall => by
    unfold joinClosedWalks
    have hw := hall w List.mem_cons_self
    have hrest : ∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s :=
      fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)
    have ih := walkLen_joinClosedWalks s ws hrest
    have hhead := joinClosedWalks_head s ws (fun u hu ↦ (hrest u hu).1)
    cases htail : joinClosedWalks s ws with
    | nil => rw [htail] at hhead; simp at hhead
    | cons a tl =>
      rw [htail] at hhead ih
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      have hw_ne : w ≠ [] := fun hnil ↦ by rw [hnil] at hw; simp at hw
      have hgl : w.getLast hw_ne = s := by
        have := hw.2
        rw [List.getLast?_eq_some_getLast hw_ne] at this
        exact Option.some.inj this
      have hsplit : w = w.dropLast ++ [s] := by
        rw [← hgl]; exact (List.dropLast_append_getLast hw_ne).symm
      simp only [List.tail_cons, List.map_cons, List.sum_cons]
      conv_lhs => rw [hsplit, List.append_assoc]
      change walkLen (w.dropLast ++ s :: tl) = walkLen w + (ws.map walkLen).sum
      rw [walkLen_append_cons, ← hsplit, ih]

/-- Joining a prefix `ws₁` followed by `ws₂` has `joinClosedWalks s ws₁` as a prefix (up to its
trailing `s` if `ws₂` is nonempty): every vertex in `ws₁` has visit time bounded by the sum of
lengths of `ws₁`. -/
theorem walkLen_joinClosedWalks_take_prefix (s : V)
    (ws₁ ws₂ : List (List V))
    (h1 : ∀ w ∈ ws₁, w.head? = some s ∧ w.getLast? = some s)
    (h2 : ∀ w ∈ ws₂, w.head? = some s ∧ w.getLast? = some s) :
    ∃ suf : List V,
      joinClosedWalks s (ws₁ ++ ws₂) = joinClosedWalks s ws₁ ++ suf ∧
      walkLen (joinClosedWalks s ws₁) = (ws₁.map walkLen).sum := by
  induction ws₁ with
  | nil =>
    have hhd := joinClosedWalks_head s ws₂ (fun u hu ↦ (h2 u hu).1)
    cases hj : joinClosedWalks s ws₂ with
    | nil => rw [hj] at hhd; simp at hhd
    | cons a tl =>
      rw [hj] at hhd
      simp only [List.head?_cons, Option.some.injEq] at hhd
      subst a
      exact ⟨tl, by simp [joinClosedWalks, hj], by simp [joinClosedWalks]⟩
  | cons w rest ih =>
    obtain ⟨suf, hsuf, _⟩ := ih (fun u hu ↦ h1 u (List.mem_cons_of_mem _ hu))
    refine ⟨suf, ?_, walkLen_joinClosedWalks s (w :: rest) h1⟩
    simp only [List.cons_append, joinClosedWalks]
    have hhd_rest := joinClosedWalks_head s rest (fun u hu ↦ (h1 u (List.mem_cons_of_mem _ hu)).1)
    cases hj : joinClosedWalks s rest with
    | nil => rw [hj] at hhd_rest; simp at hhd_rest
    | cons a tl =>
      rw [hsuf, hj]
      simp [List.append_assoc]

omit [PseudoMetricSpace V] in
/-- `joinClosedWalks s l` ends at `s` when every walk in `l` starts and ends at `s`. -/
theorem joinClosedWalks_getLast? (s : V) (l : List (List V))
    (hl : ∀ u ∈ l, u.head? = some s ∧ u.getLast? = some s) :
    (joinClosedWalks s l).getLast? = some s := by
  induction l with
  | nil => simp [joinClosedWalks]
  | cons u rest ih =>
    have hrest : ∀ x ∈ rest, x.head? = some s ∧ x.getLast? = some s :=
      fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    have hhr := joinClosedWalks_head s rest (fun x hx ↦ (hrest x hx).1)
    have hlr := ih hrest
    unfold joinClosedWalks
    cases hj : joinClosedWalks s rest with
    | nil => rw [hj] at hhr; simp at hhr
    | cons a tl =>
      rw [hj] at hlr
      cases tl with
      | nil => simp [(hl u List.mem_cons_self).2]
      | cons b tl' =>
        rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b tl')]
        simpa using hlr

omit [PseudoMetricSpace V] in
/-- Splitting `joinClosedWalks s (l ++ wj :: wsSuf)` at an interior closed walk `wj`. -/
theorem joinClosedWalks_append_cons (s : V) (l : List (List V)) (wj : List V)
    (wsSuf : List (List V))
    (hl : ∀ u ∈ l, u.head? = some s ∧ u.getLast? = some s)
    (hwj : wj.head? = some s ∧ wj.getLast? = some s)
    (_hsuf : ∀ u ∈ wsSuf, u.head? = some s ∧ u.getLast? = some s) :
    joinClosedWalks s (l ++ wj :: wsSuf) =
      (joinClosedWalks s l).dropLast ++ wj ++ (joinClosedWalks s wsSuf).tail := by
  induction l with
  | nil =>
    simp [joinClosedWalks, List.dropLast_singleton]
  | cons u rest ih =>
    have hrest : ∀ x ∈ rest, x.head? = some s ∧ x.getLast? = some s :=
      fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
    have hhr := joinClosedWalks_head s rest (fun x hx ↦ (hrest x hx).1)
    have hrec := ih hrest
    simp only [List.cons_append, joinClosedWalks]
    cases hjr : joinClosedWalks s rest with
    | nil => rw [hjr] at hhr; simp at hhr
    | cons a tl =>
      rw [hjr] at hrec
      have hne_u : u ≠ [] := fun hnil ↦ by
        have := (hl u List.mem_cons_self).1; rw [hnil] at this; simp at this
      cases tl with
      | nil =>
        have ha_s : a = s := by rw [hjr] at hhr; simpa using hhr
        subst a
        have hu_last : u.getLast hne_u = s := by
          have := (hl u List.mem_cons_self).2
          rw [List.getLast?_eq_some_getLast hne_u] at this
          exact Option.some.inj this
        cases hw : wj with
        | nil => rw [hw] at hwj; simp at hwj
        | cons b wt =>
          rw [hw] at hwj hrec
          have hb_s : b = s := by simpa using hwj.1
          subst b
          simp only [List.tail_cons, List.append_nil, List.dropLast_singleton,
            List.nil_append] at hrec ⊢
          rw [hrec, List.cons_append, List.tail_cons]
          have hu_eq : u = u.dropLast ++ [s] := by
            have h := (List.dropLast_append_getLast hne_u).symm
            rw [hu_last] at h
            exact h
          conv_lhs => rw [hu_eq, List.append_assoc]
          simp [List.append_assoc]
      | cons b tl' =>
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b tl'),
          List.cons_append] at hrec
        rw [hrec]
        simp only [List.tail_cons, List.dropLast_append_of_ne_nil (List.cons_ne_nil b tl'),
          List.append_assoc]

/-- Appending a closed walk `wLast` to `joinClosedWalks s prev` admits any prefix `pre` of `wLast`
as a prefix `(joinClosedWalks s prev).dropLast ++ pre` of `joinClosedWalks s (prev ++ [wLast])`
whose walk length equals `(prev.map walkLen).sum + walkLen pre`. -/
theorem exists_prefix_joinClosedWalks_append {s : V} (prev : List (List V))
    (wLast pre suf : List V)
    (hprev : ∀ u ∈ prev, u.head? = some s ∧ u.getLast? = some s)
    (hwLast : wLast.head? = some s ∧ wLast.getLast? = some s)
    (hpre_hd : pre.head? = some s) (hwsplit : wLast = pre ++ suf) :
    ∃ tail : List V,
      joinClosedWalks s (prev ++ [wLast]) =
        ((joinClosedWalks s prev).dropLast ++ pre) ++ tail ∧
      walkLen ((joinClosedWalks s prev).dropLast ++ pre) =
        (prev.map walkLen).sum + walkLen pre := by
  have hmid := joinClosedWalks_append_cons s prev wLast [] hprev hwLast (by simp)
  simp only [joinClosedWalks, List.tail_cons, List.append_nil] at hmid
  have hpre_ne : joinClosedWalks s prev ≠ [] := fun hnil ↦ by
    have := joinClosedWalks_head s prev (fun u hu ↦ (hprev u hu).1)
    rw [hnil] at this; simp at this
  have hpre_last : (joinClosedWalks s prev).getLast hpre_ne = s := by
    have := joinClosedWalks_getLast? s prev hprev
    rw [List.getLast?_eq_some_getLast hpre_ne] at this
    exact Option.some.inj this
  have hpre_split : joinClosedWalks s prev = (joinClosedWalks s prev).dropLast ++ [s] := by
    have h := (List.dropLast_append_getLast hpre_ne).symm
    rw [hpre_last] at h
    exact h
  have hlen_prev : walkLen (joinClosedWalks s prev) = (prev.map walkLen).sum :=
    walkLen_joinClosedWalks s prev hprev
  refine ⟨suf, ?_, ?_⟩
  · rw [hmid, hwsplit, List.append_assoc]
  · cases hpr : pre with
    | nil => rw [hpr] at hpre_hd; simp at hpre_hd
    | cons a tl =>
      rw [hpr] at hpre_hd
      have ha_s : a = s := by simpa using hpre_hd
      subst a
      rw [walkLen_append_cons, ← hpre_split, hlen_prev]

end ClosedWalksLen

/-! ### Section 3.1: Algorithm 1 (`Geometric-Covering`) and `thm:8apx` (`main.tex:637-681`) -/

section AllNormEightApprox

/-- A family of good $k$-trees for every `1 ≤ k ≤ |V|`. -/
abbrev GoodKTreeFamily (V : Type*) [Fintype V] [PseudoMetricSpace V] (s : V) :=
  ∀ (k : ℕ), 0 < k → k ≤ Fintype.card V → GoodKTree V s k

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

/-- Closed walk of length `0` visiting every vertex at distance `0` from `s` back to `s`. -/
noncomputable def zeroClusterWalk (s : V) : List V := by
  classical
  exact s :: ((Finset.univ.filter fun v : V ↦ dist s v = 0).toList) ++ [s]

/-- Specification of `zeroClusterWalk`: starts and ends at `s`, covers all distance-`0` vertices,
and has walk length `0`. -/
theorem zeroClusterWalk_spec (s : V) :
    (zeroClusterWalk s).head? = some s ∧
    (zeroClusterWalk s).getLast? = some s ∧
    (∀ v : V, dist s v = 0 → v ∈ zeroClusterWalk s) ∧
    walkLen (zeroClusterWalk s) = 0 := by
  classical
  have hdef : zeroClusterWalk s =
      (s :: (Finset.univ.filter fun v : V ↦ dist s v = 0).toList) ++ [s] := by
    unfold zeroClusterWalk
    rfl
  refine ⟨?_, ?_, fun v hv ↦ ?_, ?_⟩
  · rw [hdef]; simp
  · rw [hdef, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
  · rw [hdef]; simp [hv]
  · have hmem0 : ∀ x ∈ zeroClusterWalk s, dist s x = 0 := by
      intro x hx
      rw [hdef] at hx
      simp only [List.mem_append, List.mem_cons, Finset.mem_toList, Finset.mem_filter,
        Finset.mem_univ, true_and, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | h) | rfl
      · simp
      · exact h
      · simp
    have hzero : ∀ l : List V, (∀ x ∈ l, dist s x = 0) → walkLen l = 0 := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hl
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [walkLen_cons_cons, ih (fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)), add_zero]
          have ha : dist s a = 0 := hl a List.mem_cons_self
          have hb : dist s b = 0 := hl b (List.mem_cons_of_mem _ List.mem_cons_self)
          have htri := dist_triangle a s b
          rw [dist_comm a s] at htri
          linarith [dist_nonneg (x := a) (y := b)]
    exact hzero _ hmem0

/-- The largest `k ∈ {1, ..., |V|}` whose good `k`-tree has total edge weight at most `budget`. -/
noncomputable def maxCoveredSize {s : V} (trees : GoodKTreeFamily V s) (budget : ℝ) : ℕ :=
  let ks := (Finset.Icc 1 (Fintype.card V)).filter fun k ↦
    if h : 0 < k ∧ k ≤ Fintype.card V then treeWeight (trees k h.1 h.2).tree ≤ budget else False
  if hne : ks.Nonempty then ks.max' hne else 1

private theorem maxCoveredSize_spec {s : V} (trees : GoodKTreeFamily V s) {budget : ℝ}
    (hb : 0 ≤ budget) :
    let k := maxCoveredSize trees budget
    ∃ (hk1 : 0 < k) (hk2 : k ≤ Fintype.card V),
      treeWeight (trees k hk1 hk2).tree ≤ budget ∧
      ∀ (j : ℕ) (hj1 : 0 < j) (hj2 : j ≤ Fintype.card V),
        treeWeight (trees j hj1 hj2).tree ≤ budget → j ≤ k := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨s⟩
  have h1wt : treeWeight (trees 1 Nat.zero_lt_one hn).tree ≤ budget := by
    have hle := (trees 1 Nat.zero_lt_one hn).weight_le
    have hopt0 : optKPath s 1 ≤ 0 := by
      have ⟨σ⟩ := nonempty_route s
      have h := optKPath_le_stepTime σ Nat.zero_lt_one hn
      simpa using h
    linarith
  set ks := (Finset.Icc 1 (Fintype.card V)).filter fun k ↦
    if h : 0 < k ∧ k ≤ Fintype.card V then treeWeight (trees k h.1 h.2).tree ≤ budget else False
  have h1mem : 1 ∈ ks := by
    simp only [ks, Finset.mem_filter, Finset.mem_Icc, le_refl, hn, and_self, true_and,
      Nat.zero_lt_one, ↓reduceDIte]
    exact h1wt
  have hne : ks.Nonempty := ⟨1, h1mem⟩
  have heq : maxCoveredSize trees budget = ks.max' hne := by
    change (if h : ks.Nonempty then ks.max' h else 1) = ks.max' hne
    split_ifs
    rfl
  have hmax_mem : ks.max' hne ∈ ks := Finset.max'_mem ks hne
  simp only [ks, Finset.mem_filter, Finset.mem_Icc] at hmax_mem
  have hk1 : 0 < ks.max' hne := Nat.lt_of_lt_of_le Nat.zero_lt_one hmax_mem.1.1
  have hk2 : ks.max' hne ≤ Fintype.card V := hmax_mem.1.2
  have hwt : treeWeight (trees (ks.max' hne) hk1 hk2).tree ≤ budget := by
    have h2 := hmax_mem.2
    split_ifs at h2 with h
    exact h2
  dsimp only
  rw [heq]
  refine ⟨hk1, hk2, hwt, fun j hj1 hj2 hjwt ↦ ?_⟩
  refine Finset.le_max' ks j ?_
  simp only [ks, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, hj2⟩, ?_⟩
  simp only [hj1, hj2, and_self, ↓reduceDIte]
  exact hjwt

/-- Pick a DFS closed walk for the largest good `k`-tree of weight at most `budget`. -/
noncomputable def geometricSubtour {s : V} (trees : GoodKTreeFamily V s) (budget : ℝ) : List V :=
  if hb : 0 ≤ budget then
    let spec := maxCoveredSize_spec trees hb
    let G := trees (maxCoveredSize trees budget) spec.choose spec.choose_spec.choose
    (exists_tree_dfs_walk G.tree G.isTree G.start_mem).choose
  else [s]

/-- Specification of `geometricSubtour`: starts and ends at `s`, has length at most `2 * budget`,
and visits at least `k` vertices whenever the good `k`-tree has weight at most `budget`. -/
theorem geometricSubtour_spec [DecidableEq V] {s : V} (trees : GoodKTreeFamily V s)
    {budget : ℝ} (hb : 0 ≤ budget) :
    let w := geometricSubtour trees budget
    w.head? = some s ∧ w.getLast? = some s ∧
    walkLen w ≤ 2 * budget ∧
    ∀ (k : ℕ) (hk1 : 0 < k) (hk2 : k ≤ Fintype.card V),
      treeWeight (trees k hk1 hk2).tree ≤ budget → k ≤ w.toFinset.card := by
  have hdef : geometricSubtour trees budget =
      let spec := maxCoveredSize_spec trees hb
      let G := trees (maxCoveredSize trees budget) spec.choose spec.choose_spec.choose
      (exists_tree_dfs_walk G.tree G.isTree G.start_mem).choose := by
    unfold geometricSubtour
    simp only [hb, ↓reduceDIte]
  set spec := maxCoveredSize_spec trees hb
  set kmax := maxCoveredSize trees budget
  set hk1 := spec.choose
  set hk2 := spec.choose_spec.choose
  have hmax_wt : treeWeight (trees kmax hk1 hk2).tree ≤ budget := spec.choose_spec.choose_spec.1
  have hmax_ge : ∀ (j : ℕ) (hj1 : 0 < j) (hj2 : j ≤ Fintype.card V),
      treeWeight (trees j hj1 hj2).tree ≤ budget → j ≤ kmax := spec.choose_spec.choose_spec.2
  set G := trees kmax hk1 hk2
  have hw := (exists_tree_dfs_walk G.tree G.isTree G.start_mem).choose_spec
  dsimp only
  rw [hdef]
  refine ⟨hw.1, hw.2.1, ?_, fun k hk1' hk2' hkwt ↦ ?_⟩
  · linarith [hw.2.2.2, hmax_wt]
  · have hsub : G.verts ⊆ (exists_tree_dfs_walk G.tree G.isTree G.start_mem).choose.toFinset :=
      fun v hv ↦ List.mem_toFinset.mpr (hw.2.2.1 v hv)
    calc k ≤ kmax := hmax_ge k hk1' hk2' hkwt
      _ = G.verts.card := G.card_eq.symm
      _ ≤ _ := Finset.card_le_card hsub

/-- `maxCoveredSize trees` is monotone in the budget. -/
theorem monotone_maxCoveredSize {s : V} (trees : GoodKTreeFamily V s) :
    Monotone (maxCoveredSize trees) := by
  classical
  intro b₁ b₂ hb
  unfold maxCoveredSize
  set ks₁ := (Finset.Icc 1 (Fintype.card V)).filter fun k ↦
    if h : 0 < k ∧ k ≤ Fintype.card V then treeWeight (trees k h.1 h.2).tree ≤ b₁ else False
  set ks₂ := (Finset.Icc 1 (Fintype.card V)).filter fun k ↦
    if h : 0 < k ∧ k ≤ Fintype.card V then treeWeight (trees k h.1 h.2).tree ≤ b₂ else False
  have hsub : ks₁ ⊆ ks₂ := by
    intro k hk
    simp only [ks₁, ks₂, Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have h2 := hk.2
    split_ifs at h2 ⊢ with h
    exact h2.trans hb
  change (if h : ks₁.Nonempty then ks₁.max' h else 1) ≤
    (if h : ks₂.Nonempty then ks₂.max' h else 1)
  by_cases h1 : ks₁.Nonempty
  · have h2 : ks₂.Nonempty := h1.mono hsub
    simp only [h1, h2, ↓reduceDIte]
    exact Finset.le_max' ks₂ _ (hsub (Finset.max'_mem ks₁ h1))
  · by_cases h2 : ks₂.Nonempty
    · simp only [h1, h2, ↓reduceDIte]
      have hmem := Finset.max'_mem ks₂ h2
      simp only [ks₂, Finset.mem_filter, Finset.mem_Icc] at hmem
      exact hmem.1.1
    · simp only [h1, h2, ↓reduceDIte, le_rfl]

/-- `geometricSubtour trees budget` depends on `budget ≥ 0` only through `maxCoveredSize`. -/
theorem geometricSubtour_eq_of_maxCoveredSize_eq {s : V} (trees : GoodKTreeFamily V s)
    {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (heq : maxCoveredSize trees b₁ = maxCoveredSize trees b₂) :
    geometricSubtour trees b₁ = geometricSubtour trees b₂ := by
  unfold geometricSubtour
  simp only [hb₁, hb₂, ↓reduceDIte]
  generalize_proofs h1 h2 h3 h4 h5 h6
  revert h1 h2 h3 h4 h5 h6
  rw [heq]
  intro _ _ _ _ _ _
  rfl

/-- **Algorithm 1 (`Geometric-Covering`, `main.tex:434-449, 658-677`)** with geometric ratio
`c = 2`, starting at the minimum positive distance from `s` (after covering any distance-`0`
cluster) and shortcutting repeated visits. -/
noncomputable def geometricCoveringRoute {s : V} (trees : GoodKTreeFamily V s) : Route V s := by
  classical
  exact if hpos : ∃ v : V, 0 < dist s v then
    let posSet := Finset.univ.filter fun v : V ↦ 0 < dist s v
    have hne : posSet.Nonempty :=
      let ⟨v, hv⟩ := hpos; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    let img := posSet.image fun v : V ↦ dist s v
    let b := img.min' (hne.image _)
    let R := img.max' (hne.image _)
    let L := ⌈Real.log (2 * (Fintype.card V : ℝ) * R / b) / Real.log 2⌉₊ + 1
    let ws := zeroClusterWalk s ::
      (List.range (L + 1)).map fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j)
    let w := joinClosedWalks s ws
    shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact (zeroClusterWalk_spec s).1
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
        have hb : 0 < b := by
          obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hne.image _))
          change 0 < img.min' (hne.image _)
          rw [← heq]
          exact (Finset.mem_filter.mp hv).2
        exact (geometricSubtour_spec trees (by positivity)).1)
  else
    shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1

/-- **Coordinatewise $8$-domination (`main.tex:667-676`)**: For every route `σ'` and every rank
`i`, the `i`-th visit time of `geometricCoveringRoute trees` is at most `8` times the `i`-th
visit time of `σ'`. -/
theorem geometricCovering_stepTime_le_eight {s : V} (trees : GoodKTreeFamily V s)
    (σ' : Route V s) (i : Fin (Fintype.card V)) :
    stepTime (geometricCoveringRoute trees) i ≤ 8 * stepTime σ' i := by
  classical
  by_cases hpos : ∃ v : V, 0 < dist s v
  · -- Non-degenerate case: at least one vertex has positive distance from `s`.
    set posSet := Finset.univ.filter fun v : V ↦ 0 < dist s v
    have hne : posSet.Nonempty :=
      let ⟨v, hv⟩ := hpos; ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    set img := posSet.image fun v : V ↦ dist s v
    set b := img.min' (hne.image _)
    set R := img.max' (hne.image _)
    have hb_pos : 0 < b := by
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (Finset.min'_mem img (hne.image _))
      change 0 < img.min' (hne.image _)
      rw [← heq]
      exact (Finset.mem_filter.mp hv).2
    have hb_le : ∀ v : V, 0 < dist s v → b ≤ dist s v := fun v hv ↦
      Finset.min'_le img _
        (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩)
    have hR_ge : ∀ v : V, dist s v ≤ R := fun v ↦ by
      rcases (dist_nonneg (x := s) (y := v)).eq_or_lt with h0 | hlt
      · rw [← h0]
        exact (hb_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))).le
      · exact Finset.le_max' img _
          (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
    have hR_pos : 0 < R :=
      hb_pos.trans_le (Finset.min'_le img _ (Finset.max'_mem img (hne.image _)))
    let n := Fintype.card V
    have hn_pos : 0 < n := Fintype.card_pos_iff.mpr ⟨s⟩
    set L := ⌈Real.log (2 * (n : ℝ) * R / b) / Real.log 2⌉₊ + 1
    set subtours : List (List V) :=
      (List.range (L + 1)).map fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j)
    set ws : List (List V) := zeroClusterWalk s :: subtours
    set w : List V := joinClosedWalks s ws
    have hall : ∀ u ∈ ws, u.head? = some s ∧ u.getLast? = some s := fun u hu ↦ by
      rcases List.mem_cons.mp hu with rfl | hmem
      · exact ⟨(zeroClusterWalk_spec s).1, (zeroClusterWalk_spec s).2.1⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
        exact ⟨(geometricSubtour_spec trees (by positivity)).1,
          (geometricSubtour_spec trees (by positivity)).2.1⟩
    have hroute_eq : geometricCoveringRoute trees =
        shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1) := by
      unfold geometricCoveringRoute
      simp only [hpos, ↓reduceDIte]
      rfl
    rw [hroute_eq]
    set k := i.val + 1
    have hk1 : 0 < k := Nat.succ_pos _
    have hk2 : k ≤ n := i.isLt
    have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp [k])
    rw [hi_eq]
    -- Helper: bounding `stepTime` by a prefix `ws₁` of `ws` visiting ≥ `k` vertices.
    have hprefix_bound : ∀ (ws₁ ws₂ : List (List V)), ws = ws₁ ++ ws₂ →
        k ≤ (joinClosedWalks s ws₁).toFinset.card →
        stepTime (shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1))
          ⟨k - 1, by omega⟩ ≤ (ws₁.map walkLen).sum := by
      intro ws₁ ws₂ hws hcard
      have h1 : ∀ u ∈ ws₁, u.head? = some s ∧ u.getLast? = some s :=
        fun u hu ↦ hall u (hws ▸ List.mem_append_left _ hu)
      have h2 : ∀ u ∈ ws₂, u.head? = some s ∧ u.getLast? = some s :=
        fun u hu ↦ hall u (hws ▸ List.mem_append_right _ hu)
      obtain ⟨suf, hsuf, hlen1⟩ := walkLen_joinClosedWalks_take_prefix s ws₁ ws₂ h1 h2
      have hws_eq : w = joinClosedWalks s ws₁ ++ suf := by
        simpa [w, hws] using hsuf
      by_contra hgt
      push Not at hgt
      set σ := shortcutWalk w (joinClosedWalks_head s ws fun u hu ↦ (hall u hu).1)
      have hsub : (joinClosedWalks s ws₁).toFinset ⊆
          Finset.univ.image (fun j : Fin (k - 1) ↦ σ.order ⟨j.val, by omega⟩) := by
        intro v hv
        have hv1 : v ∈ joinClosedWalks s ws₁ := List.mem_toFinset.mp hv
        -- First occurrence of `v` in `joinClosedWalks s ws₁` is also its first occurrence in `w`.
        have hfirst : ∃ p q, joinClosedWalks s ws₁ = p ++ v :: q ∧ v ∉ p := by
          have hgen : ∀ (l : List V), v ∈ l → ∃ p q, l = p ++ v :: q ∧ v ∉ p := by
            intro l
            induction l with
            | nil => intro h; cases h
            | cons a tl ih =>
              intro h
              by_cases hva : v = a
              · exact ⟨[], tl, by simp [hva], by simp⟩
              · obtain ⟨p, q, rfl, hvp⟩ := ih ((List.mem_cons.mp h).resolve_left hva)
                exact ⟨a :: p, q, rfl, by simp [hva, hvp]⟩
          exact hgen _ hv1
        obtain ⟨p, q, hpq, hvp⟩ := hfirst
        have hsplit : w = p ++ v :: (q ++ suf) := by rw [hws_eq, hpq, List.append_assoc]; rfl
        have hvle : visitTime σ v ≤ (ws₁.map walkLen).sum := by
          calc visitTime σ v ≤ walkLen (p ++ [v]) :=
                visitTime_shortcutWalk_le_of_prefix _ hsplit hvp
            _ ≤ walkLen (p ++ v :: q) := by
                conv_rhs => rw [walkLen_append_cons]
                linarith [walkLen_nonneg (v :: q)]
            _ = walkLen (joinClosedWalks s ws₁) := by rw [← hpq]
            _ = (ws₁.map walkLen).sum := hlen1
        rw [visitTime_eq_stepTime_symm] at hvle
        have hlt : stepTime σ (σ.order.symm v) < stepTime σ ⟨k - 1, by omega⟩ :=
          lt_of_le_of_lt hvle hgt
        have hidx : (σ.order.symm v).val < k - 1 := by
          by_contra hge
          push Not at hge
          exact not_le.mpr hlt (stepTime_mono σ (Fin.mk_le_mk.mpr hge))
        exact Finset.mem_image.mpr ⟨⟨(σ.order.symm v).val, hidx⟩, Finset.mem_univ _, by simp⟩
      have hc1 := Finset.card_le_card hsub
      have hc2 : (Finset.univ.image (fun j : Fin (k - 1) ↦ σ.order ⟨j.val, by omega⟩)).card ≤
          k - 1 := (Finset.card_image_le).trans (by simp)
      omega
    -- Check whether `stepTime σ' ⟨k - 1, _⟩ = 0` or `> 0`.
    rcases (stepTime_nonneg σ' ⟨k - 1, by omega⟩).eq_or_lt with hst0 | hst_pos
    · -- All first `k` vertices of `σ'` have distance `0` from `s`, covered by `zeroClusterWalk`.
      have hsub : (Finset.univ.image fun j : Fin k ↦ σ'.order ⟨j.val, by omega⟩) ⊆
          (joinClosedWalks s [zeroClusterWalk s]).toFinset := by
        intro v hv
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hd0 : dist s (σ'.order ⟨j.val, by omega⟩) = 0 := by
          have h1 := dist_start_le_stepTime σ' ⟨j.val, by omega⟩
          have h2 := stepTime_mono σ'
            (show (⟨j.val, by omega⟩ : Fin (Fintype.card V)) ≤ ⟨k - 1, by omega⟩ from
              Fin.mk_le_mk.mpr (by omega))
          linarith [dist_nonneg (x := s) (y := σ'.order ⟨j.val, by omega⟩)]
        exact List.mem_toFinset.mpr (mem_joinClosedWalks_of_mem s [zeroClusterWalk s]
          (fun u hu ↦ hall u (by simp [ws, List.mem_singleton.mp hu])) List.mem_cons_self
          ((zeroClusterWalk_spec s).2.2.1 _ hd0))
      have hcard : k ≤ (joinClosedWalks s [zeroClusterWalk s]).toFinset.card := by
        have hinj : Function.Injective (fun j : Fin k ↦ σ'.order ⟨j.val, by omega⟩) :=
          fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val (σ'.order.injective hab))
        calc k = (Finset.univ.image fun j : Fin k ↦ σ'.order ⟨j.val, by omega⟩).card := by
              rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
          _ ≤ _ := Finset.card_le_card hsub
      have hle := hprefix_bound [zeroClusterWalk s] subtours rfl hcard
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        (zeroClusterWalk_spec s).2.2.2] at hle
      linarith
    · -- `stepTime σ' ⟨k - 1, _⟩ > 0`, hence `b ≤ stepTime σ' ⟨k - 1, _⟩`.
      have hb_le_st : b ≤ stepTime σ' ⟨k - 1, by omega⟩ := by
        by_contra hlt
        push Not at hlt
        have hall0 : ∀ j : Fin k, dist s (σ'.order ⟨j.val, by omega⟩) = 0 := fun j ↦ by
          have h1 := dist_start_le_stepTime σ' ⟨j.val, by omega⟩
          have h2 := stepTime_mono σ'
            (show (⟨j.val, by omega⟩ : Fin (Fintype.card V)) ≤ ⟨k - 1, by omega⟩ from
              Fin.mk_le_mk.mpr (by omega))
          by_contra hne0
          have hgt0 : 0 < dist s (σ'.order ⟨j.val, by omega⟩) :=
            lt_of_le_of_ne dist_nonneg (Ne.symm hne0)
          linarith [hb_le _ hgt0]
        have hst_zero : stepTime σ' ⟨k - 1, by omega⟩ = 0 := by
          rw [stepTime_eq_sum]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h1 := hall0 ⟨j.val, by omega⟩
          have h2 := hall0 ⟨j.val + 1, by omega⟩
          have htri := dist_triangle (σ'.order ⟨j.val, by omega⟩) s (σ'.order ⟨j.val + 1, by omega⟩)
          rw [dist_comm _ s] at htri
          linarith [dist_nonneg (x := σ'.order ⟨j.val, by omega⟩)
            (y := σ'.order ⟨j.val + 1, by omega⟩)]
        linarith
      -- Geometric sum bound for `ws₁ = zeroClusterWalk s :: subtours.take (r + 1)` for any `r ≤ L`.
      have hsum_take : ∀ r ≤ L,
          ((zeroClusterWalk s :: subtours.take (r + 1)).map walkLen).sum ≤
            2 * b * ((2 : ℝ) ^ (r + 1) - 1) := by
        intro r hr
        have htake_eq : subtours.take (r + 1) =
            (List.range (r + 1)).map fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j) := by
          dsimp only [subtours]
          rw [← List.map_take, List.take_range, min_eq_left (by omega)]
        rw [List.map_cons, List.sum_cons, (zeroClusterWalk_spec s).2.2.2, zero_add, htake_eq,
          List.map_map]
        have hlen_le : ∀ m : ℕ,
            ((List.range m).map (walkLen ∘ fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j))).sum ≤
              2 * b * ((2 : ℝ) ^ m - 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
            dsimp only [Function.comp_apply]
            have hstep : walkLen (geometricSubtour trees (b * (2 : ℝ) ^ m)) ≤
                2 * (b * (2 : ℝ) ^ m) :=
              (geometricSubtour_spec trees (by positivity)).2.2.1
            calc ((List.range m).map
                    (walkLen ∘ fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j))).sum +
                  walkLen (geometricSubtour trees (b * (2 : ℝ) ^ m))
                ≤ 2 * b * ((2 : ℝ) ^ m - 1) + 2 * (b * (2 : ℝ) ^ m) := add_le_add ihm hstep
              _ = 2 * b * ((2 : ℝ) ^ (m + 1) - 1) := by rw [pow_succ]; ring
        exact hlen_le (r + 1)
      -- Budget at stage `L` dominates `optKPath s k` since `optKPath s k ≤ 2 * n * R ≤ b * 2^L`.
      have hL_budget : 2 * (n : ℝ) * R ≤ b * (2 : ℝ) ^ L := by
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hceil : Real.log (2 * (n : ℝ) * R / b) / Real.log 2 ≤ (L : ℝ) := by
          have := Nat.le_ceil (Real.log (2 * (n : ℝ) * R / b) / Real.log 2)
          dsimp only [L]
          push_cast
          linarith
        have hmul : Real.log (2 * (n : ℝ) * R / b) ≤ (L : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2).mp hceil
        have hexp : 2 * (n : ℝ) * R / b ≤ (2 : ℝ) ^ L := by
          have := Real.exp_le_exp.mpr hmul
          rw [Real.exp_log (by positivity), mul_comm (L : ℝ),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at this
          exact this
        linarith [(div_le_iff₀ hb_pos).mp hexp]
      have hopt_le_2nR : optKPath s k ≤ 2 * (n : ℝ) * R := by
        have ⟨σ0⟩ := nonempty_route s
        have h1 := optKPath_le_stepTime σ0 hk1 hk2
        have h2 : stepTime σ0 ⟨k - 1, by omega⟩ ≤ 2 * (n : ℝ) * R := by
          rw [stepTime_eq_sum]
          have hterm : ∀ j : Fin (k - 1),
              dist (σ0.order ⟨j.val, by omega⟩) (σ0.order ⟨j.val + 1, by omega⟩) ≤ 2 * R := by
            intro j
            have htri := dist_triangle (σ0.order ⟨j.val, by omega⟩) s
              (σ0.order ⟨j.val + 1, by omega⟩)
            rw [dist_comm _ s] at htri
            linarith [hR_ge (σ0.order ⟨j.val, by omega⟩), hR_ge (σ0.order ⟨j.val + 1, by omega⟩)]
          calc ∑ j : Fin (k - 1),
                  dist (σ0.order ⟨j.val, by omega⟩) (σ0.order ⟨j.val + 1, by omega⟩)
              ≤ ∑ _j : Fin (k - 1), (2 * R) := Finset.sum_le_sum fun j _ ↦ hterm j
            _ = ((k - 1 : ℕ) : ℝ) * (2 * R) := by simp
            _ ≤ (n : ℝ) * (2 * R) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k - 1 ≤ n))
                  (by positivity)
            _ = 2 * (n : ℝ) * R := by ring
        exact h1.trans h2
      -- Find `r := min (m + 1) L` where `b * 2^m ≤ stepTime σ' ⟨k - 1, _⟩ < b * 2^(m + 1)`.
      set m := ⌊Real.log (stepTime σ' ⟨k - 1, by omega⟩ / b) / Real.log 2⌋₊
      have hm_le : b * (2 : ℝ) ^ m ≤ stepTime σ' ⟨k - 1, by omega⟩ := by
        have hratio : 1 ≤ stepTime σ' ⟨k - 1, by omega⟩ / b :=
          (one_le_div hb_pos).mpr hb_le_st
        have hlog_nn : 0 ≤ Real.log (stepTime σ' ⟨k - 1, by omega⟩ / b) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hratio) (Real.log_pos (by norm_num)).le
        have hfl := Nat.floor_le hlog_nn
        have hmul : (m : ℝ) * Real.log 2 ≤ Real.log (stepTime σ' ⟨k - 1, by omega⟩ / b) :=
          (le_div_iff₀ (Real.log_pos (by norm_num))).mp hfl
        have hexp : (2 : ℝ) ^ m ≤ stepTime σ' ⟨k - 1, by omega⟩ / b := by
          have := Real.exp_le_exp.mpr hmul
          rw [Real.exp_log (by positivity), mul_comm (m : ℝ),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at this
          exact this
        linarith [(le_div_iff₀ hb_pos).mp hexp]
      have hm_lt : stepTime σ' ⟨k - 1, by omega⟩ < b * (2 : ℝ) ^ (m + 1) := by
        have hlt := Nat.lt_floor_add_one (Real.log (stepTime σ' ⟨k - 1, by omega⟩ / b) / Real.log 2)
        have hmul : Real.log (stepTime σ' ⟨k - 1, by omega⟩ / b) <
            ((m + 1 : ℕ) : ℝ) * Real.log 2 := by
          have h1 := (div_lt_iff₀ (Real.log_pos (by norm_num))).mp hlt
          simpa [Nat.cast_add, Nat.cast_one] using h1
        have hexp : stepTime σ' ⟨k - 1, by omega⟩ / b < (2 : ℝ) ^ (m + 1) := by
          have := Real.exp_lt_exp.mpr hmul
          rw [Real.exp_log (by positivity), mul_comm ((m + 1 : ℕ) : ℝ),
            ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast] at this
          exact this
        have := (div_lt_iff₀ hb_pos).mp hexp
        linarith
      set r := min (m + 1) L
      have hr_le_L : r ≤ L := min_le_right _ _
      have hwt_le_r : treeWeight (trees k hk1 hk2).tree ≤ b * (2 : ℝ) ^ r := by
        rcases le_or_gt (m + 1) L with hml | hlm
        · have hr : r = m + 1 := min_eq_left hml
          rw [hr]
          exact ((trees k hk1 hk2).weight_le.trans (optKPath_le_stepTime σ' hk1 hk2)).trans hm_lt.le
        · have hr : r = L := min_eq_right hlm.le
          rw [hr]
          exact (trees k hk1 hk2).weight_le.trans (hopt_le_2nR.trans hL_budget)
      -- Subtour `r` lies in `ws₁ = zeroClusterWalk s :: subtours.take (r + 1)` and visits `≥ k`.
      set ws₁ := zeroClusterWalk s :: subtours.take (r + 1)
      set ws₂ := subtours.drop (r + 1)
      have hws_split : ws = ws₁ ++ ws₂ := by
        simp [ws, ws₁, ws₂, List.take_append_drop]
      have hmem_r : geometricSubtour trees (b * (2 : ℝ) ^ r) ∈ ws₁ := by
        refine List.mem_cons_of_mem _ ?_
        have htake_eq : subtours.take (r + 1) =
            (List.range (r + 1)).map fun j ↦ geometricSubtour trees (b * (2 : ℝ) ^ j) := by
          dsimp only [subtours]
          rw [← List.map_take, List.take_range, min_eq_left (by omega)]
        rw [htake_eq]
        exact List.mem_map.mpr ⟨r, List.mem_range.mpr (Nat.lt_succ_self r), rfl⟩
      have hcard_r : k ≤ (joinClosedWalks s ws₁).toFinset.card := by
        have h1 : ∀ u ∈ ws₁, u.head? = some s ∧ u.getLast? = some s :=
          fun u hu ↦ hall u (hws_split ▸ List.mem_append_left _ hu)
        have hsub : (geometricSubtour trees (b * (2 : ℝ) ^ r)).toFinset ⊆
            (joinClosedWalks s ws₁).toFinset := fun v hv ↦
          List.mem_toFinset.mpr
            (mem_joinClosedWalks_of_mem s ws₁ h1 hmem_r (List.mem_toFinset.mp hv))
        exact ((geometricSubtour_spec trees (by positivity)).2.2.2 k hk1 hk2 hwt_le_r).trans
          (Finset.card_le_card hsub)
      have hbound := (hprefix_bound ws₁ ws₂ hws_split hcard_r).trans (hsum_take r hr_le_L)
      have hpow_le : (2 : ℝ) ^ (r + 1) ≤ (2 : ℝ) ^ (m + 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow8 : (2 : ℝ) ^ (m + 2) = 4 * (2 : ℝ) ^ m := by
        rw [pow_add]; norm_num; ring
      have hfinal : 2 * b * ((2 : ℝ) ^ (r + 1) - 1) ≤ 8 * (b * (2 : ℝ) ^ m) := by
        nlinarith [hb_pos, hpow_le, hpow8]
      linarith
  · -- Degenerate case: all distances from `s` are `0`.
    have hroute_eq : geometricCoveringRoute trees =
        shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1 := by
      unfold geometricCoveringRoute
      simp only [hpos, ↓reduceDIte]
    rw [hroute_eq]
    have hzero : ∀ v : V, dist s v = 0 := fun v ↦ by
      by_contra hne
      exact hpos ⟨v, lt_of_le_of_ne dist_nonneg (Ne.symm hne)⟩
    have hst0 : stepTime (shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1) i = 0 := by
      set σ := shortcutWalk (zeroClusterWalk s) (zeroClusterWalk_spec s).1
      have hle : visitTime σ (σ.order i) ≤ 0 := by
        have h1 := visitTime_shortcutWalk_le (zeroClusterWalk_spec s).1
          ((zeroClusterWalk_spec s).2.2.1 (σ.order i) (hzero (σ.order i)))
        exact h1.trans (zeroClusterWalk_spec s).2.2.2.le
      rw [visitTime_order] at hle
      linarith [stepTime_nonneg σ i]
    rw [hst0]
    exact mul_nonneg (by norm_num) (stepTime_nonneg σ' i)

/-- **Theorem `thm:8apx` (constructive Geometric-Covering bound, `main.tex:423-425, 656-677`)**:
Given any family of good $k$-trees, `geometricCoveringRoute trees` is simultaneously
$8$-approximate with respect to every symmetric norm (`Seminorm.IsSymmetricGauge`). -/
theorem geometricCovering_isAllNormApprox_eight [DecidableEq V] {s : V}
    (trees : GoodKTreeFamily V s) :
    IsAllNormApprox 8 (geometricCoveringRoute trees) :=
  isAllNormApprox_of_stepTime_le (by norm_num) (geometricCovering_stepTime_le_eight trees)

/-- **Theorem `thm:8apx` (unconditional all-norm-TSP $8$-approximation, `main.tex:423-425`)**:
On every finite pseudometric space `(V, s)`, there exists a route that is simultaneously
$8$-approximate with respect to every symmetric norm (`Seminorm.IsSymmetricGauge`), including
$L_p$-TSP, TFP, TRP, and path-TSP. -/
theorem theorem_allNorm_eight_approx [DecidableEq V] (s : V) :
    ∃ σ : Route V s, IsAllNormApprox 8 σ := by
  have trees : GoodKTreeFamily V s := fun k hk1 hk2 ↦ (exists_goodKTree s hk1 hk2).some
  exact ⟨geometricCoveringRoute trees, geometricCovering_isAllNormApprox_eight trees⟩

/-- **Remark (`main.tex:680`)**: On destinations $\{2^i : i \in \{0, \dots, m\}\}$ starting at `0`,
the optimal TRP ($L_1$-TSP) cost is $2^{m+1} - 1$ while the geometric-covering tour ($b = 1, c = 2$)
has visit times $3 \cdot 2^j - 2$ and total TRP cost $3(2^{m+1} - 1) - 2(m + 1)$, approaching
$3 \times$ optimal as $m \to \infty$. -/
theorem geometricCovering_trp_three_gap (m : ℕ) :
    let optSum : ℕ := ∑ j ∈ Finset.range (m + 1), 2 ^ j
    let algSum : ℕ := ∑ j ∈ Finset.range (m + 1), (3 * 2 ^ j - 2)
    optSum = 2 ^ (m + 1) - 1 ∧
      algSum + 2 * (m + 1) = 3 * optSum := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ, h1]
      have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) + 2 ^ (m + 1) := by rw [pow_succ]; ring
      omega
    · rw [Finset.sum_range_succ (f := fun j ↦ 3 * 2 ^ j - 2),
        Finset.sum_range_succ (f := fun j ↦ 2 ^ j)]
      have hpos : 2 ≤ 3 * 2 ^ (m + 1) := by
        have := Nat.one_le_pow (m + 1) 2 (by norm_num)
        omega
      omega

end AllNormEightApprox

end Papers.arxiv_2107_10454
