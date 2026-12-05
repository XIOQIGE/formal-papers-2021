module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.MatrixDigraph

/-!
# Matrix-Power Walk Sums, Master Walk-Reversal Reduction, and Acyclic Walk Forests

This module connects matrix powers `(A ^ m) u v` with weighted directed walks in
`supportDigraph A`, proves the master walk-reversal reduction for cyclic products of matrix-power
entries, and establishes the arc-reversal and underlying-forest properties for walks in digraphs
satisfying `HasNoLongDirectedCycle`.

## Main declarations

* `Papers.arxiv_2109_10343.pow_apply_eq_sum_walkWeight`: expansion of `(A ^ m) u v` as the sum
  of `walkWeight A p` over `finsetWalkLength m u v`.
* `Papers.arxiv_2109_10343.larcombeFennessey_of_closedWalk_weight_eq`: master cyclic-product
  invariance reduction from weight-preserving closed-walk reversal.
* `Papers.arxiv_2109_10343.mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle`,
  `Papers.arxiv_2109_10343.adj_rev_of_mem_closedWalk_of_hasNoLongDirectedCycle`: arc-reversal
  property of closed walks in digraphs with no directed cycle of length `≥ 3`.
* `Papers.arxiv_2109_10343.walkSimpleGraph`,
  `Papers.arxiv_2109_10343.walkSimpleGraph_isAcyclic_of_hasNoLongDirectedCycle`: underlying
  undirected graph of a walk and acyclicity when `HasNoLongDirectedCycle` holds.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 2 (line 119): `walkSimpleGraph`.
  - Section 3 (lines 164–170): `pow_apply_eq_sum_walkWeight`,
    `larcombeFennessey_of_closedWalk_weight_eq`,
    `mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle`,
    `adj_rev_of_mem_closedWalk_of_hasNoLongDirectedCycle`,
    `walkSimpleGraph_isAcyclic_of_hasNoLongDirectedCycle`.
-/

namespace Papers.arxiv_2109_10343

open Finset Function
open scoped Matrix

public section

/-! ### 1. Matrix Powers as Sums of Walk Weights and Walk-Reversal Reduction -/

section WalkConcatHelpers

variable {V : Type*}

private def arrowWalkCast {Q : V → V → Type*} {u u' v v' : V} (hu : u = u') (hv : v = v')
    (p : TauCeti.ArrowWalk Q u v) : TauCeti.ArrowWalk Q u' v' :=
  hu ▸ hv ▸ p

private theorem arrows_arrowWalkCast {Q : V → V → Type*} {u u' v v' : V}
    (hu : u = u') (hv : v = v') (p : TauCeti.ArrowWalk Q u v) :
    (arrowWalkCast hu hv p).arrows = p.arrows := by
  subst hu hv; rfl

private theorem walkWeight_arrowWalkCast {R : Type*} [CommSemiring R] (A : Matrix V V R)
    {u u' v v' : V} (hu : u = u') (hv : v = v')
    (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u v) :
    walkWeight A (arrowWalkCast hu hv p) = walkWeight A p := by
  subst hu hv; rfl

private def cycleTarget (k : ℕ) (idx : Fin (k + 1) → V) (j : ℕ) : V :=
  if h : j < k + 1 then idx ⟨j, h⟩ else idx 0

private lemma cycleTarget_zero (k : ℕ) (idx : Fin (k + 1) → V) :
    cycleTarget k idx 0 = idx 0 := by
  simp [cycleTarget]

private lemma cycleTarget_self (k : ℕ) (idx : Fin (k + 1) → V) :
    cycleTarget k idx (k + 1) = idx 0 := by
  simp [cycleTarget]

private lemma cycleTarget_of_lt {k : ℕ} (idx : Fin (k + 1) → V) {j : ℕ} (hj : j < k + 1) :
    cycleTarget k idx j = idx ⟨j, hj⟩ := by
  simp [cycleTarget, hj]

private lemma idx_finRotate_eq_cycleTarget {k : ℕ} (idx : Fin (k + 1) → V) {j : ℕ}
    (hj : j < k + 1) :
    idx (finRotate (k + 1) ⟨j, hj⟩) = cycleTarget k idx (j + 1) := by
  by_cases hlt : j + 1 < k + 1
  · have hrot : finRotate (k + 1) ⟨j, hj⟩ = ⟨j + 1, hlt⟩ :=
      finRotate_of_lt (by omega : j < k)
    rw [hrot, cycleTarget_of_lt idx hlt]
  · have hjk : j = k := by omega
    subst j
    have hrot : finRotate (k + 1) ⟨k, Nat.lt_succ_self k⟩ = 0 := finRotate_last'
    rw [hrot, cycleTarget_self]

private def partialConcat {R : Type*} [CommSemiring R] (A : Matrix V V R) {k : ℕ}
    (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (f : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx r) (idx (finRotate (k + 1) r)) //
        p.length = m r}) :
    ∀ j : ℕ, j ≤ k + 1 →
      TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx 0) (cycleTarget k idx j)
  | 0, _ => arrowWalkCast rfl (cycleTarget_zero k idx).symm (TauCeti.ArrowWalk.nil (idx 0))
  | j + 1, hj =>
    let hj' : j < k + 1 := Nat.lt_of_succ_le hj
    (partialConcat A m idx f j (Nat.le_of_lt hj')).comp
      (arrowWalkCast (cycleTarget_of_lt idx hj').symm (idx_finRotate_eq_cycleTarget idx hj')
        (f ⟨j, hj'⟩).1)

private theorem mem_arrows_partialConcat {R : Type*} [CommSemiring R] (A : Matrix V V R) {k : ℕ}
    (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (f : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx r) (idx (finRotate (k + 1) r)) //
        p.length = m r})
    {j : ℕ} (hj : j ≤ k + 1) {r : Fin (k + 1)} (hr : r.1 < j)
    {a : Σ x y, (supportDigraph A).AdjHom x y} (ha : a ∈ (f r).1.arrows) :
    a ∈ (partialConcat A m idx f j hj).arrows := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [partialConcat, TauCeti.ArrowWalk.arrows_comp, arrows_arrowWalkCast, List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact .inl (ih (Nat.le_of_succ_le hj) hlt)
    · right
      have hr_eq : r = ⟨j, Nat.lt_of_succ_le hj⟩ := Fin.ext heq
      subst hr_eq
      exact ha

private theorem walkWeight_partialConcat {R : Type*} [CommSemiring R] (A : Matrix V V R) {k : ℕ}
    (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (f : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx r) (idx (finRotate (k + 1) r)) //
        p.length = m r})
    (j : ℕ) (hj : j ≤ k + 1) :
    walkWeight A (partialConcat A m idx f j hj) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j), walkWeight A (f r).1 := by
  induction j with
  | zero =>
    simp [partialConcat, walkWeight_arrowWalkCast]
  | succ j ih =>
    have hj' : j < k + 1 := Nat.lt_of_succ_le hj
    have hfilt :
        Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j + 1) =
          insert ⟨j, hj'⟩ (Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hj'⟩ : Fin (k + 1)) ∉
        Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j) := by
      simp
    simp only [partialConcat, walkWeight_comp, walkWeight_arrowWalkCast]
    rw [ih (Nat.le_of_lt hj'), hfilt, Finset.prod_insert hnotmem, mul_comm]

private theorem walkWeight_reverseArrowWalk_partialConcat {R : Type*} [CommSemiring R]
    (A : Matrix V V R) {k : ℕ} (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (f : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx r) (idx (finRotate (k + 1) r)) //
        p.length = m r})
    (j : ℕ) (hj : j ≤ k + 1)
    (hrev : ∀ a ∈ (partialConcat A m idx f j hj).arrows, (supportDigraph A).Adj a.2.1 a.1) :
    walkWeight A (reverseArrowWalk (partialConcat A m idx f j hj) hrev) =
      ∏ r ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j),
        ((f r).1.arrows.map fun a ↦ A a.2.1 a.1).prod := by
  rw [walkWeight_reverseArrowWalk]
  induction j with
  | zero =>
    simp [partialConcat, arrows_arrowWalkCast]
  | succ j ih =>
    have hj' : j < k + 1 := Nat.lt_of_succ_le hj
    have hfilt :
        Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j + 1) =
          insert ⟨j, hj'⟩ (Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨j, hj'⟩ : Fin (k + 1)) ∉
        Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < j) := by
      simp
    simp only [partialConcat, TauCeti.ArrowWalk.arrows_comp, arrows_arrowWalkCast, List.map_append,
      List.prod_append]
    rw [ih (Nat.le_of_lt hj') fun a ha ↦ hrev a (by
      simp only [partialConcat, TauCeti.ArrowWalk.arrows_comp, List.mem_append]; exact .inl ha)]
    rw [hfilt, Finset.prod_insert hnotmem, mul_comm]

private def partialConcatRev {R : Type*} [CommSemiring R] (A : Matrix V V R) {k : ℕ}
    (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (g : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx (finRotate (k + 1) r)) (idx r) //
        p.length = m r}) :
    ∀ j : ℕ, j ≤ k + 1 →
      TauCeti.ArrowWalk (supportDigraph A).AdjHom (cycleTarget k idx j) (idx 0)
  | 0, _ => arrowWalkCast (cycleTarget_zero k idx).symm rfl (TauCeti.ArrowWalk.nil (idx 0))
  | j + 1, hj =>
    let hj' : j < k + 1 := Nat.lt_of_succ_le hj
    (arrowWalkCast (idx_finRotate_eq_cycleTarget idx hj') (cycleTarget_of_lt idx hj').symm
        (g ⟨j, hj'⟩).1).comp
      (partialConcatRev A m idx g j (Nat.le_of_lt hj'))

private theorem mem_arrows_partialConcatRev {R : Type*} [CommSemiring R] (A : Matrix V V R)
    {k : ℕ} (m : Fin (k + 1) → ℕ) (idx : Fin (k + 1) → V)
    (g : ∀ r : Fin (k + 1),
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx (finRotate (k + 1) r)) (idx r) //
        p.length = m r})
    {j : ℕ} (hj : j ≤ k + 1) {r : Fin (k + 1)} (hr : r.1 < j)
    {a : Σ x y, (supportDigraph A).AdjHom x y} (ha : a ∈ (g r).1.arrows) :
    a ∈ (partialConcatRev A m idx g j hj).arrows := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [partialConcatRev, TauCeti.ArrowWalk.arrows_comp, arrows_arrowWalkCast,
      List.mem_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact .inr (ih (Nat.le_of_succ_le hj) hlt)
    · left
      have hr_eq : r = ⟨j, Nat.lt_of_succ_le hj⟩ := Fin.ext heq
      subst hr_eq
      exact ha

end WalkConcatHelpers

section MatrixPowerWalkSum

variable {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

/-- The `(u, v)` entry of `A ^ m` equals the sum of `walkWeight A p` over all directed walks `p`
of length `m` from `u` to `v` in `supportDigraph A`. -/
theorem pow_apply_eq_sum_walkWeight (A : Matrix V V R) (m : ℕ) (u v : V) :
    (A ^ m) u v = ∑ p ∈ (supportDigraph A).finsetWalkLength m u v, walkWeight A p := by
  induction m generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv, Digraph.finsetWalkLength_zero_of_ne _ huv]
  | succ m ih =>
    classical
    have hsucc :
        (supportDigraph A).finsetWalkLength (m + 1) u v =
          Finset.univ.biUnion fun w : V ↦
            if hw : (supportDigraph A).Adj w v then
              ((supportDigraph A).finsetWalkLength m u w).map
                ⟨fun p ↦ p.cons ⟨hw⟩, fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
                  have hv := congrArg TauCeti.ArrowWalk.vertices hpq
                  simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                    List.append_cancel_right_eq] at hv
                  exact hv⟩
            else ∅ := by
      rw [Digraph.finsetWalkLength_succ]
      congr!
    rw [pow_succ, Matrix.mul_apply, hsucc, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ih u w]
      by_cases hw : (supportDigraph A).Adj w v
      · simp only [dite_eq_left hw, Finset.sum_map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        change _ = walkWeight A (p.cons ⟨hw⟩)
        rw [walkWeight_cons]
      · have hw0 : A w v = 0 := not_not.mp ((supportDigraph_adj A w v).not.mp hw)
        simp [hw0]
    · intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      split_ifs at hp₁ with hw₁
      · split_ifs at hp₂ with hw₂
        · simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨q₁, _, hq₁⟩
          rcases hp₂ with ⟨q₂, _, hq₂⟩
          have htl :=
            congrArg (@Quiver.Path.toList V ⟨(supportDigraph A).AdjHom⟩ u v) (hq₁.trans hq₂.symm)
          change w₁ :: @Quiver.Path.toList V ⟨(supportDigraph A).AdjHom⟩ u w₁ q₁ =
            w₂ :: @Quiver.Path.toList V ⟨(supportDigraph A).AdjHom⟩ u w₂ q₂ at htl
          exact hne (List.cons_eq_cons.mp htl).1
        · exact (Finset.notMem_empty p hp₂).elim
      · exact (Finset.notMem_empty p hp₁).elim

/-- **Master walk-reversal reduction for generalized Larcombe–Fennessey identities**: if every
closed directed walk in `supportDigraph A` has all reversed arcs present in `supportDigraph A`
and preserves its walk weight under reversal, then every cyclic product of matrix-power entries
equals the reverse-indexed cyclic product. -/
theorem larcombeFennessey_of_closedWalk_weight_eq (A : Matrix V V R)
    (hrev : ∀ (u : V) (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u u),
      ∀ a ∈ p.arrows, (supportDigraph A).Adj a.2.1 a.1)
    (hw : ∀ (u : V) (p : TauCeti.ArrowWalk (supportDigraph A).AdjHom u u),
      walkWeight A p = walkWeight A (reverseArrowWalk p (hrev u p)))
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  cases k with
  | zero => simp
  | succ k =>
    let L (r : Fin (k + 1)) :=
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx r) (idx (finRotate (k + 1) r)) //
        p.length = m r}
    let L' (r : Fin (k + 1)) :=
      {p : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx (finRotate (k + 1) r)) (idx r) //
        p.length = m r}
    have hsum_L (r : Fin (k + 1)) :
        (A ^ (m r)) (idx r) (idx (finRotate (k + 1) r)) = ∑ p : L r, walkWeight A p.1 := by
      rw [pow_apply_eq_sum_walkWeight]
      exact (Finset.sum_subtype
        ((supportDigraph A).finsetWalkLength (m r) (idx r) (idx (finRotate (k + 1) r)))
        (fun _ ↦ Digraph.mem_finsetWalkLength_iff) (fun p ↦ walkWeight A p))
    have hsum_L' (r : Fin (k + 1)) :
        (A ^ (m r)) (idx (finRotate (k + 1) r)) (idx r) = ∑ p : L' r, walkWeight A p.1 := by
      rw [pow_apply_eq_sum_walkWeight]
      exact (Finset.sum_subtype
        ((supportDigraph A).finsetWalkLength (m r) (idx (finRotate (k + 1) r)) (idx r))
        (fun _ ↦ Digraph.mem_finsetWalkLength_iff) (fun p ↦ walkWeight A p))
    simp_rw [hsum_L, hsum_L', Fintype.prod_sum]
    have hrev_f (f : ∀ r : Fin (k + 1), L r) (r : Fin (k + 1)) :
        ∀ a ∈ (f r).1.arrows, (supportDigraph A).Adj a.2.1 a.1 := by
      intro a ha
      let c : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx 0) (idx 0) :=
        arrowWalkCast rfl (cycleTarget_self k idx) (partialConcat A m idx f (k + 1) le_rfl)
      have hac : a ∈ c.arrows := by
        rw [arrows_arrowWalkCast]
        exact mem_arrows_partialConcat A m idx f le_rfl r.2 ha
      exact hrev (idx 0) c a hac
    have hrev_g (g : ∀ r : Fin (k + 1), L' r) (r : Fin (k + 1)) :
        ∀ a ∈ (g r).1.arrows, (supportDigraph A).Adj a.2.1 a.1 := by
      intro a ha
      let c : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx 0) (idx 0) :=
        arrowWalkCast (cycleTarget_self k idx) rfl (partialConcatRev A m idx g (k + 1) le_rfl)
      have hac : a ∈ c.arrows := by
        rw [arrows_arrowWalkCast]
        exact mem_arrows_partialConcatRev A m idx g le_rfl r.2 ha
      exact hrev (idx 0) c a hac
    let Φ : (∀ r : Fin (k + 1), L r) ≃ (∀ r : Fin (k + 1), L' r) :=
      { toFun := fun f r ↦ ⟨reverseArrowWalk (f r).1 (hrev_f f r), by simp [(f r).2]⟩
        invFun := fun g r ↦ ⟨reverseArrowWalk (g r).1 (hrev_g g r), by simp [(g r).2]⟩
        left_inv := fun f ↦ funext fun r ↦
          Subtype.ext (reverseArrowWalk_reverseArrowWalk ..)
        right_inv := fun g ↦ funext fun r ↦
          Subtype.ext (reverseArrowWalk_reverseArrowWalk ..) }
    refine Fintype.sum_equiv Φ _ _ fun f ↦ ?_
    let c : TauCeti.ArrowWalk (supportDigraph A).AdjHom (idx 0) (idx 0) :=
      arrowWalkCast rfl (cycleTarget_self k idx) (partialConcat A m idx f (k + 1) le_rfl)
    have hfilt_univ :
        Finset.univ.filter (fun r : Fin (k + 1) ↦ r.1 < k + 1) = Finset.univ := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact r.2
    have hLHS : ∏ r : Fin (k + 1), walkWeight A (f r).1 = walkWeight A c := by
      dsimp only [c]
      rw [walkWeight_arrowWalkCast, walkWeight_partialConcat, hfilt_univ]
    have hRHS :
        walkWeight A (reverseArrowWalk c (hrev (idx 0) c)) =
          ∏ r : Fin (k + 1), walkWeight A (Φ f r).1 := by
      have hpc_rev : ∀ a ∈ (partialConcat A m idx f (k + 1) le_rfl).arrows,
          (supportDigraph A).Adj a.2.1 a.1 := fun a ha ↦
        hrev (idx 0) c a (by dsimp only [c]; rwa [arrows_arrowWalkCast])
      rw [walkWeight_reverseArrowWalk]
      have har : c.arrows = (partialConcat A m idx f (k + 1) le_rfl).arrows :=
        arrows_arrowWalkCast rfl (cycleTarget_self k idx) _
      rw [har, ← walkWeight_reverseArrowWalk A _ hpc_rev,
        walkWeight_reverseArrowWalk_partialConcat, hfilt_univ]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact (walkWeight_reverseArrowWalk A (f r).1 (hrev_f f r)).symm
    exact hLHS.trans ((hw (idx 0) c).trans hRHS)

end MatrixPowerWalkSum

/-! ### 2. Acyclic-Digraph Walk Theorems -/

section AcyclicDigraphWalks

variable {V : Type*}

/-- In a digraph with no directed cycle of length at least `3`, every arc traversed by a closed
directed walk also appears in reverse within that walk. -/
theorem mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle {D : Digraph V}
    (hD : HasNoLongDirectedCycle D) {u : V} (p : TauCeti.ArrowWalk D.AdjHom u u)
    {a : Σ x y, D.AdjHom x y} (ha : a ∈ p.arrows) :
    ∃ e : D.AdjHom a.2.1 a.1, ⟨a.2.1, a.1, e⟩ ∈ p.arrows := by
  rcases a with ⟨x, y, e⟩
  by_cases hxy : x = y
  · subst hxy
    exact ⟨e, ha⟩
  · obtain ⟨p₁, p₂, rfl⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    let q : TauCeti.ArrowWalk D.AdjHom y x := p₂.comp p₁
    obtain ⟨q', hq'path, hq'sub⟩ := q.exists_isPath_arrows_subset
    have hq'ne : q'.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ _ _ q'
    have hq'head : q'.vertices.head hq'ne = y :=
      @Quiver.Path.vertices_head_eq V ⟨D.AdjHom⟩ _ _ q' hq'ne
    have hq'last : q'.vertices.getLast hq'ne = x :=
      @Quiver.Path.vertices_getLast V ⟨D.AdjHom⟩ _ _ q' hq'ne
    have hcyc : D.IsDirectedCycle q'.vertices :=
      ⟨hq'ne, (TauCeti.ArrowWalk.isPath_def q').mp hq'path, D.isChain_vertices q',
        by rw [hq'last, hq'head]; exact e.down⟩
    have hlt3 : q'.vertices.length < 3 := (hasNoLongDirectedCycle_iff.mp hD) q'.vertices hcyc
    have hq'len_v : q'.vertices.length = q'.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ _ _ q'
    have hq'len_pos : 0 < q'.length := by
      by_contra h0
      have hlen0 : q'.length = 0 := by omega
      exact hxy (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ y x q' hlen0).symm
    have hq'len1 : q'.length = 1 := by omega
    cases q' with
    | nil => simp at hq'len1
    | @cons z _ q'' e' =>
      change D.AdjHom z x at e'
      have hq''0 : TauCeti.ArrowWalk.length q'' = 0 := by
        change TauCeti.ArrowWalk.length q'' + 1 = 1 at hq'len1
        omega
      have hzy : y = z := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ y z q'' hq''0
      subst hzy
      refine ⟨e', ?_⟩
      have he'q : ⟨y, x, e'⟩ ∈ q.arrows := hq'sub (by simp)
      simp only [q, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.mem_append] at he'q ⊢
      rcases he'q with h2 | h1
      · exact .inr (.inr h2)
      · exact .inl h1

/-- In a digraph with no directed cycle of length at least `3`, the reverse of every arc traversed
by a closed directed walk is an arc of the digraph. -/
theorem adj_rev_of_mem_closedWalk_of_hasNoLongDirectedCycle {D : Digraph V}
    (hD : HasNoLongDirectedCycle D) {u : V} (p : TauCeti.ArrowWalk D.AdjHom u u)
    {a : Σ x y, D.AdjHom x y} (ha : a ∈ p.arrows) :
    D.Adj a.2.1 a.1 :=
  let ⟨e, _⟩ := mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle hD p ha
  e.down

/-- The underlying undirected simple graph of a directed walk `p`, joining distinct vertices `x ≠ y`
whenever `p` traverses an arc from `x` to `y` or from `y` to `x`. -/
def walkSimpleGraph {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    SimpleGraph V where
  Adj x y :=
    x ≠ y ∧ ((∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ p.arrows) ∨
      (∃ e : D.AdjHom y x, ⟨y, x, e⟩ ∈ p.arrows))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `walkSimpleGraph`. -/
lemma walkSimpleGraph_def {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    walkSimpleGraph p =
      { Adj := fun x y ↦ x ≠ y ∧ ((∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ p.arrows) ∨
          (∃ e : D.AdjHom y x, ⟨y, x, e⟩ ∈ p.arrows))
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization for `walkSimpleGraph`. -/
@[simp, grind =] theorem walkSimpleGraph_adj {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (x y : V) :
    (walkSimpleGraph p).Adj x y ↔
      x ≠ y ∧ ((∃ e : D.AdjHom x y, ⟨x, y, e⟩ ∈ p.arrows) ∨
        (∃ e : D.AdjHom y x, ⟨y, x, e⟩ ∈ p.arrows)) := by
  rfl

/-- The underlying simple graph of a walk is a subgraph of `D.toSimpleGraphInclusive`. -/
theorem walkSimpleGraph_le_toSimpleGraphInclusive {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    walkSimpleGraph p ≤ D.toSimpleGraphInclusive := by
  intro x y h
  rw [walkSimpleGraph_adj] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with ⟨e, _⟩ | ⟨e, _⟩
  · exact .inl e.down
  · exact .inr e.down

private lemma walkSimpleGraph_cons_adj {D : Digraph V} {u x y : V}
    (q : TauCeti.ArrowWalk D.AdjHom u x) (e : D.AdjHom x y) (a b : V) :
    (walkSimpleGraph (q.cons e)).Adj a b ↔
      (walkSimpleGraph q).Adj a b ∨ (x ≠ y ∧ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) := by
  simp only [walkSimpleGraph_adj, TauCeti.ArrowWalk.arrows_cons, List.mem_append,
    List.mem_singleton]
  constructor
  · rintro ⟨hab, ⟨e', he' | he'⟩ | ⟨e', he' | he'⟩⟩
    · exact .inl ⟨hab, .inl ⟨e', he'⟩⟩
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp he'
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
      exact .inr ⟨hab, .inl ⟨rfl, rfl⟩⟩
    · exact .inl ⟨hab, .inr ⟨e', he'⟩⟩
    · obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.mp he'
      obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h2)
      exact .inr ⟨hab.symm, .inr ⟨rfl, rfl⟩⟩
  · rintro (⟨hab, ⟨e', he'⟩ | ⟨e', he'⟩⟩ | ⟨hxy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact ⟨hab, .inl ⟨e', .inl he'⟩⟩
    · exact ⟨hab, .inr ⟨e', .inl he'⟩⟩
    · exact ⟨hxy, .inl ⟨e, .inr rfl⟩⟩
    · exact ⟨hxy.symm, .inr ⟨e, .inr rfl⟩⟩

private lemma mem_vertices_of_walkSimpleGraph_adj {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} {a b : V} (h : (walkSimpleGraph p).Adj a b) :
    a ∈ p.vertices ∧ b ∈ p.vertices := by
  rw [walkSimpleGraph_adj] at h
  rcases h.2 with ⟨e, he⟩ | ⟨e, he⟩
  · refine ⟨p.source_mem_vertices_of_mem_arrows he, ?_⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) he)
  · refine ⟨?_, p.source_mem_vertices_of_mem_arrows he⟩
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun x ↦ x.2.1) he)

/-- In a digraph with no directed cycle of length at least `3`, the underlying simple graph of any
directed walk is acyclic (a forest). -/
theorem walkSimpleGraph_isAcyclic_of_hasNoLongDirectedCycle {D : Digraph V}
    (hD : HasNoLongDirectedCycle D) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (walkSimpleGraph p).IsAcyclic := by
  classical
  induction p with
  | nil =>
    have hbot : walkSimpleGraph (TauCeti.ArrowWalk.nil u : TauCeti.ArrowWalk D.AdjHom u u) = ⊥ := by
      ext a b
      simp [walkSimpleGraph_adj]
    rw [hbot]
    exact SimpleGraph.isAcyclic_bot
  | @cons x y q e ih =>
    change D.AdjHom x y at e
    let G : SimpleGraph V := walkSimpleGraph q
    let G' : SimpleGraph V := walkSimpleGraph (TauCeti.ArrowWalk.cons q e)
    change G'.IsAcyclic
    by_cases hxy : x = y
    · have hEq : G' = G := by
        ext a b
        simp only [G', G, walkSimpleGraph_cons_adj, hxy, ne_eq, not_true_eq_false, false_and,
          or_false]
      rw [hEq]
      exact ih
    · by_cases hGxy : G.Adj x y
      · have hEq : G' = G := by
          ext a b
          simp only [G', G, walkSimpleGraph_cons_adj]
          constructor
          · rintro (h | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
            · exact h
            · exact hGxy
            · exact hGxy.symm
          · exact .inl
        rw [hEq]
        exact ih
      · by_cases hy : y ∈ TauCeti.ArrowWalk.vertices q
        · exfalso
          obtain ⟨q₁, q₂, hq⟩ :=
            @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ _ _ q y hy
          have hq' : q = TauCeti.ArrowWalk.comp q₁ q₂ := hq
          let c : TauCeti.ArrowWalk D.AdjHom y y := TauCeti.ArrowWalk.cons q₂ e
          have hec : ⟨x, y, e⟩ ∈ c.arrows := by simp [c]
          obtain ⟨e', he'⟩ := mem_arrows_rev_of_closedWalk_of_hasNoLongDirectedCycle hD c hec
          simp only [c, TauCeti.ArrowWalk.arrows_cons, List.mem_append,
            List.mem_singleton] at he'
          rcases he' with he'q₂ | he'eq
          · apply hGxy
            rw [walkSimpleGraph_adj]
            refine ⟨hxy, .inr ⟨e', ?_⟩⟩
            rw [hq', TauCeti.ArrowWalk.arrows_comp]
            exact List.mem_append_right _ he'q₂
          · obtain ⟨hyx, -⟩ := Sigma.mk.inj_iff.mp he'eq
            exact hxy hyx.symm
        · intro w c hc
          by_cases hyc : y ∈ c.support
          · let c' : G'.Walk y y := c.rotate y hyc
            have hc' : c'.IsCycle := hc.rotate hyc
            have huniq : ∀ z : V, G'.Adj y z → z = x := by
              intro z hz
              rw [walkSimpleGraph_cons_adj] at hz
              rcases hz with hGyz | ⟨_, ⟨hyx, _⟩ | ⟨_, rfl⟩⟩
              · exact (hy (mem_vertices_of_walkSimpleGraph_adj hGyz).1).elim
              · exact (hxy hyx.symm).elim
              · rfl
            have hsnd : c'.snd = x := huniq c'.snd (c'.adj_snd hc'.not_nil)
            have hpen : c'.penultimate = x :=
              huniq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
            exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
          · have hedge : ∀ f ∈ c.edges, f ∈ G.edgeSet := by
              intro f hf
              rcases f with ⟨a, b⟩
              have hadj : G'.Adj a b := c.edges_subset_edgeSet hf
              have hay : a ≠ y := fun h ↦ hyc (h ▸ c.fst_mem_support_of_mem_edges hf)
              have hby : b ≠ y := fun h ↦ hyc (h ▸ c.snd_mem_support_of_mem_edges hf)
              rw [walkSimpleGraph_cons_adj] at hadj
              rcases hadj with hG | ⟨_, ⟨_, rfl⟩ | ⟨rfl, _⟩⟩
              · exact hG
              · exact (hby rfl).elim
              · exact (hay rfl).elim
            exact ih (c.transfer G hedge) (hc.transfer hedge)

end AcyclicDigraphWalks

end

end Papers.arxiv_2109_10343
