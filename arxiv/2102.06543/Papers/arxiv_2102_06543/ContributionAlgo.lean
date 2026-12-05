module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Simard, Clémence Magnien, Matthieu
   Latapy, "Computing Betweenness Centrality in Link Streams", arXiv:2102.06543,
   https://arxiv.org/abs/2102.06543, DOI: https://doi.org/10.7155/jgaa.00620. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06543.VSPAlgo
public import Papers.arxiv_2102_06543.ContributionSum
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algorithms 3–4, Lemma 7, and Theorem 3 (`PrevList`, `NextList`, `Contribution`)

This module formalizes the algorithmic half of Section 5 (`sec:contribution`) of Frédéric Simard,
Clémence Magnien, and Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"*
(`arXiv:2102.06543`):

## Main definitions

* `LinkStream.prevListAlgo`: Algorithm 3 (`PrevList`, `main.tex:557-587`).
* `LinkStream.nextListAlgo`: dual Algorithm `NextList` (`main.tex:685-691`).
* `LinkStream.contributionAlgo`: Algorithm 4 (`Contribution`, `main.tex:693-726`).

## Main results

* `LinkStream.prevListAlgo_spec` (Lemma 7, `lem:prevlist`, `main.tex:642-683`): exact
  characterization of the `(s_k, f_k)` pairs produced by Algorithm 3.
* `LinkStream.nextListAlgo_spec` (`main.tex:690-691`): exact dual characterization for `NextList`.
* `LinkStream.contributionAlgo_eq_nodePairContribution` (Theorem 3, `theo:contrib`,
  `main.tex:730-784`): Algorithm 4 computes the exact contribution `C_{tv}(u, w)` for every node
  pair `(u, w)` and temporal node `(t, v)`.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Algorithm 3 (`PrevList`, `main.tex:557-587`) and dual `NextList` (`main.tex:685-691`) -/

/-- Inner backwards scan of Algorithm 3 (`PrevList`, `main.tex:565-582`). -/
private noncomputable def prevListLoop (L : LinkStream V) (u w : V) (s a : ℝ) :
    List (ℝ × ℝ) → Volume → List (ℝ × Volume)
  | [], vol => [(L.alpha, vol)]
  | (s', a') :: rest, vol =>
    let _ : Decidable (a' - s' < a - s) := Classical.propDecidable _
    let _ : Decidable (a' - s' = a - s) := Classical.propDecidable _
    let _ : Decidable (L.edist s' u a' w < L.edist s u a w) := Classical.propDecidable _
    let _ : Decidable (L.edist s' u a' w = L.edist s u a w) := Classical.propDecidable _
    let _ : Decidable (s' = a' ∧ (L.snapshotLeft s').edist u w = L.edist s u a w) :=
      Classical.propDecidable _
    if a' - s' < a - s then [(s', vol)]
    else if a' - s' = a - s then
      if L.edist s' u a' w < L.edist s u a w then [(s', vol)]
      else if L.edist s' u a' w = L.edist s u a w then
        if s' = a' ∧ (L.snapshotLeft s').edist u w = L.edist s u a w then [(s', vol)]
        else (s', vol) :: L.prevListLoop u w s a rest (vol.add (L.vspAlgo s' u a' w))
      else L.prevListLoop u w s a rest vol
    else L.prevListLoop u w s a rest vol

/-- Algorithm 3 (`PrevList`, `main.tex:557-587`): given a latency pair `(s, a)` and the ordered
latency list `LL` from `u` to `w`, computes `[(s_{-1}, f_{-1}), ..., (s_{-l-1} = S, f_{-l-1})]`
(or `[]` when `s = a` and `d^-_s(u, w) = d((s, u), (a, w))`). -/
public noncomputable def prevListAlgo (L : LinkStream V) (u w : V) (s a : ℝ)
    (LL : List (ℝ × ℝ)) : List (ℝ × Volume) :=
  let _ : Decidable (s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w) :=
    Classical.propDecidable _
  let _ : DecidablePred fun p : ℝ × ℝ ↦ p.1 < s := Classical.decPred _
  if s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w then []
  else L.prevListLoop u w s a ((LL.filter fun p ↦ p.1 < s).reverse) Volume.zero

/-- Inner forwards scan of `NextList` (`main.tex:685-691`). -/
private noncomputable def nextListLoop (L : LinkStream V) (u w : V) (s a : ℝ) :
    List (ℝ × ℝ) → Volume → List (ℝ × Volume)
  | [], vol => [(L.omega, vol)]
  | (s', a') :: rest, vol =>
    let _ : Decidable (a' - s' < a - s) := Classical.propDecidable _
    let _ : Decidable (a' - s' = a - s) := Classical.propDecidable _
    let _ : Decidable (L.edist s' u a' w < L.edist s u a w) := Classical.propDecidable _
    let _ : Decidable (L.edist s' u a' w = L.edist s u a w) := Classical.propDecidable _
    let _ : Decidable (s' = a' ∧ (L.snapshotRight a').edist u w = L.edist s u a w) :=
      Classical.propDecidable _
    if a' - s' < a - s then [(a', vol)]
    else if a' - s' = a - s then
      if L.edist s' u a' w < L.edist s u a w then [(a', vol)]
      else if L.edist s' u a' w = L.edist s u a w then
        if s' = a' ∧ (L.snapshotRight a').edist u w = L.edist s u a w then [(a', vol)]
        else (a', vol) :: L.nextListLoop u w s a rest (vol.add (L.vspAlgo s' u a' w))
      else L.nextListLoop u w s a rest vol
    else L.nextListLoop u w s a rest vol

/-- Dual of Algorithm 3 (`NextList`, `main.tex:685-691`): given a latency pair `(s, a)` and the
ordered latency list `LL` from `u` to `w`, computes `[(a_1, g_1), ..., (a_{r+1} = A, g_{r+1})]`
(or `[]` when `s = a` and `d^+_a(u, w) = d((s, u), (a, w))`). -/
public noncomputable def nextListAlgo (L : LinkStream V) (u w : V) (s a : ℝ)
    (LL : List (ℝ × ℝ)) : List (ℝ × Volume) :=
  let _ : Decidable (s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w) :=
    Classical.propDecidable _
  let _ : DecidablePred fun p : ℝ × ℝ ↦ a < p.2 := Classical.decPred _
  if s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w then []
  else L.nextListLoop u w s a (LL.filter fun p ↦ a < p.2) Volume.zero

/-! ### Lemma 7 (`lem:prevlist`, `main.tex:642-683`) and dual `NextList` spec -/

/-- `Volume.listSum` is invariant under list reversal. -/
private theorem listSum_reverse (xs : List Volume) :
    Volume.listSum xs.reverse = Volume.listSum xs := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    rw [List.reverse_cons, Volume.listSum_append, Volume.listSum_cons, Volume.listSum_cons,
      Volume.listSum_nil, Volume.add_zero, ih, Volume.add_comm]

/-- Boolean predicate matching latency pairs with the same duration and shortest-path distance as
`(s, a)`. -/
private noncomputable def sameScorePred (L : LinkStream V) (u w : V) (s a : ℝ) (p : ℝ × ℝ) :
    Bool :=
  @decide (p.2 - p.1 = a - s ∧ L.edist p.1 u p.2 w = L.edist s u a w) (Classical.propDecidable _)

private theorem sameScorePred_eq_true (L : LinkStream V) (u w : V) (s a : ℝ) (p : ℝ × ℝ) :
    L.sameScorePred u w s a p = true ↔
      p.2 - p.1 = a - s ∧ L.edist p.1 u p.2 w = L.edist s u a w := by
  unfold sameScorePred
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- `prevListLoop` stops immediately at any barrier pair `(s₀, a₀)` and returns `[(s₀, vol)]`. -/
private theorem prevListLoop_stop_of_barrier (L : LinkStream V) (u w : V) {s a : ℝ}
    (hle : s ≤ a) (s₀ a₀ : ℝ) (rest : List (ℝ × ℝ)) (vol : Volume)
    (hbar : L.StrictlyBetterPair u w s a s₀ a₀ ∨
      (s₀ = a₀ ∧ L.edist s₀ u a₀ w = L.edist s u a w ∧
        (L.snapshotLeft s₀).edist u w = L.edist s u a w)) :
    L.prevListLoop u w s a ((s₀, a₀) :: rest) vol = [(s₀, vol)] := by
  unfold prevListLoop
  rcases hbar with (h1 | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩
  · simp only [h1, ↓reduceIte]
  · simp only [h1, lt_irrefl, h2, ↓reduceIte]
  · subst h1
    by_cases hlt : s₀ - s₀ < a - s
    · simp only [hlt, ↓reduceIte]
    · have hdur : s₀ - s₀ = a - s := by linarith
      simp only [hdur, lt_irrefl, h2, h3, true_and, ↓reduceIte]

/-- `nextListLoop` stops immediately at any barrier pair `(s₀, a₀)` and returns `[(a₀, vol)]`. -/
private theorem nextListLoop_stop_of_barrier (L : LinkStream V) (u w : V) {s a : ℝ}
    (hle : s ≤ a) (s₀ a₀ : ℝ) (rest : List (ℝ × ℝ)) (vol : Volume)
    (hbar : L.StrictlyBetterPair u w s a s₀ a₀ ∨
      (s₀ = a₀ ∧ L.edist s₀ u a₀ w = L.edist s u a w ∧
        (L.snapshotRight a₀).edist u w = L.edist s u a w)) :
    L.nextListLoop u w s a ((s₀, a₀) :: rest) vol = [(a₀, vol)] := by
  unfold nextListLoop
  rcases hbar with (h1 | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩
  · simp only [h1, ↓reduceIte]
  · simp only [h1, lt_irrefl, h2, ↓reduceIte]
  · subst h1
    by_cases hlt : s₀ - s₀ < a - s
    · simp only [hlt, ↓reduceIte]
    · have hdur : s₀ - s₀ = a - s := by linarith
      simp only [hdur, lt_irrefl, h2, h3, true_and, ↓reduceIte]

/-- Helper: running `prevListLoop` over a prefix of non-barrier pairs `(s', a')` produces the exact
cumulative volume trace followed by the tail call. -/
private theorem prevListLoop_append_nonbarrier (L : LinkStream V) (u w : V) (s a : ℝ)
    (pre suf : List (ℝ × ℝ)) (vol : Volume)
    (hnb : ∀ p ∈ pre, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
      ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
        (L.snapshotLeft p.1).edist u w = L.edist s u a w)) :
    let sel := pre.filter (L.sameScorePred u w s a)
    L.prevListLoop u w s a (pre ++ suf) vol =
      ((List.finRange sel.length).map fun idx ↦
        ((sel[idx.val]'idx.isLt).1,
          vol.add (Volume.listSum ((sel.take idx.val).map fun q ↦ L.spVolume q.1 u q.2 w)))) ++
      L.prevListLoop u w s a suf
        (vol.add (Volume.listSum (sel.map fun q ↦ L.spVolume q.1 u q.2 w))) := by
  induction pre generalizing vol with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨s', a'⟩
    have hp_nb := hnb (s', a') (List.mem_cons_self ..)
    have hrest_nb : ∀ q ∈ rest, ¬ L.StrictlyBetterPair u w s a q.1 q.2 ∧
        ¬ (q.1 = q.2 ∧ L.edist q.1 u q.2 w = L.edist s u a w ∧
          (L.snapshotLeft q.1).edist u w = L.edist s u a w) :=
      fun q hq ↦ hnb q (List.mem_cons_of_mem _ hq)
    have hnot_lt : ¬ (a' - s' < a - s) := fun h ↦ hp_nb.1 (Or.inl h)
    simp only [List.cons_append, prevListLoop, hnot_lt, ↓reduceIte]
    by_cases hdur : a' - s' = a - s
    · have hnot_dlt : ¬ (L.edist s' u a' w < L.edist s u a w) :=
        fun h ↦ hp_nb.1 (Or.inr ⟨hdur, h⟩)
      simp only [hdur, hnot_dlt, ↓reduceIte]
      by_cases hed : L.edist s' u a' w = L.edist s u a w
      · have hnot_inst : ¬ (s' = a' ∧ (L.snapshotLeft s').edist u w = L.edist s u a w) :=
          fun ⟨h1, h2⟩ ↦ hp_nb.2 ⟨h1, hed, h2⟩
        simp only [hed, hnot_inst, ↓reduceIte, L.vspAlgo_eq_spVolume]
        have hpred : L.sameScorePred u w s a (s', a') = true :=
          (L.sameScorePred_eq_true u w s a (s', a')).mpr ⟨hdur, hed⟩
        generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
        have hsel_eq : selAll = (s', a') :: rest.filter (L.sameScorePred u w s a) := by
          simp [← hsel_def, hpred]
        subst hsel_eq
        rw [ih (vol.add (L.spVolume s' u a' w)) hrest_nb]
        simp only [List.length_cons, List.finRange_succ, List.map_cons, List.cons_append,
          List.map_map, Function.comp_def, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
          List.map_nil, Volume.listSum_nil, Volume.add_zero, Fin.val_succ, List.getElem_cons_succ,
          List.take_succ_cons, Volume.listSum_cons, Volume.add_assoc]
      · simp only [hed, ↓reduceIte]
        have hpred : L.sameScorePred u w s a (s', a') = false := by
          rw [Bool.eq_false_iff, ne_eq, L.sameScorePred_eq_true]; exact fun h ↦ hed h.2
        generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
        have hsel_eq : selAll = rest.filter (L.sameScorePred u w s a) := by
          simp [← hsel_def, hpred]
        subst hsel_eq
        exact ih vol hrest_nb
    · simp only [hdur, ↓reduceIte]
      have hpred : L.sameScorePred u w s a (s', a') = false := by
        rw [Bool.eq_false_iff, ne_eq, L.sameScorePred_eq_true]; exact fun h ↦ hdur h.1
      generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
      have hsel_eq : selAll = rest.filter (L.sameScorePred u w s a) := by
        simp [← hsel_def, hpred]
      subst hsel_eq
      exact ih vol hrest_nb

/-- Dual helper for `nextListLoop` over a prefix of non-barrier pairs. -/
private theorem nextListLoop_append_nonbarrier (L : LinkStream V) (u w : V) (s a : ℝ)
    (pre suf : List (ℝ × ℝ)) (vol : Volume)
    (hnb : ∀ p ∈ pre, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
      ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
        (L.snapshotRight p.2).edist u w = L.edist s u a w)) :
    let sel := pre.filter (L.sameScorePred u w s a)
    L.nextListLoop u w s a (pre ++ suf) vol =
      ((List.finRange sel.length).map fun idx ↦
        ((sel[idx.val]'idx.isLt).2,
          vol.add (Volume.listSum ((sel.take idx.val).map fun q ↦ L.spVolume q.1 u q.2 w)))) ++
      L.nextListLoop u w s a suf
        (vol.add (Volume.listSum (sel.map fun q ↦ L.spVolume q.1 u q.2 w))) := by
  induction pre generalizing vol with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨s', a'⟩
    have hp_nb := hnb (s', a') (List.mem_cons_self ..)
    have hrest_nb : ∀ q ∈ rest, ¬ L.StrictlyBetterPair u w s a q.1 q.2 ∧
        ¬ (q.1 = q.2 ∧ L.edist q.1 u q.2 w = L.edist s u a w ∧
          (L.snapshotRight q.2).edist u w = L.edist s u a w) :=
      fun q hq ↦ hnb q (List.mem_cons_of_mem _ hq)
    have hnot_lt : ¬ (a' - s' < a - s) := fun h ↦ hp_nb.1 (Or.inl h)
    simp only [List.cons_append, nextListLoop, hnot_lt, ↓reduceIte]
    by_cases hdur : a' - s' = a - s
    · have hnot_dlt : ¬ (L.edist s' u a' w < L.edist s u a w) :=
        fun h ↦ hp_nb.1 (Or.inr ⟨hdur, h⟩)
      simp only [hdur, hnot_dlt, ↓reduceIte]
      by_cases hed : L.edist s' u a' w = L.edist s u a w
      · have hnot_inst : ¬ (s' = a' ∧ (L.snapshotRight a').edist u w = L.edist s u a w) :=
          fun ⟨h1, h2⟩ ↦ hp_nb.2 ⟨h1, hed, h2⟩
        simp only [hed, hnot_inst, ↓reduceIte, L.vspAlgo_eq_spVolume]
        have hpred : L.sameScorePred u w s a (s', a') = true :=
          (L.sameScorePred_eq_true u w s a (s', a')).mpr ⟨hdur, hed⟩
        generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
        have hsel_eq : selAll = (s', a') :: rest.filter (L.sameScorePred u w s a) := by
          simp [← hsel_def, hpred]
        subst hsel_eq
        rw [ih (vol.add (L.spVolume s' u a' w)) hrest_nb]
        simp only [List.length_cons, List.finRange_succ, List.map_cons, List.cons_append,
          List.map_map, Function.comp_def, Fin.val_zero, List.getElem_cons_zero, List.take_zero,
          List.map_nil, Volume.listSum_nil, Volume.add_zero, Fin.val_succ, List.getElem_cons_succ,
          List.take_succ_cons, Volume.listSum_cons, Volume.add_assoc]
      · simp only [hed, ↓reduceIte]
        have hpred : L.sameScorePred u w s a (s', a') = false := by
          rw [Bool.eq_false_iff, ne_eq, L.sameScorePred_eq_true]; exact fun h ↦ hed h.2
        generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
        have hsel_eq : selAll = rest.filter (L.sameScorePred u w s a) := by
          simp [← hsel_def, hpred]
        subst hsel_eq
        exact ih vol hrest_nb
    · simp only [hdur, ↓reduceIte]
      have hpred : L.sameScorePred u w s a (s', a') = false := by
        rw [Bool.eq_false_iff, ne_eq, L.sameScorePred_eq_true]; exact fun h ↦ hdur h.1
      generalize hsel_def : ((s', a') :: rest).filter (L.sameScorePred u w s a) = selAll
      have hsel_eq : selAll = rest.filter (L.sameScorePred u w s a) := by
        simp [← hsel_def, hpred]
      subst hsel_eq
      exact ih vol hrest_nb

/-- Helper: splitting a strictly decreasing list at a threshold `S` into `(> S) ++ (≤ S)`. -/
private theorem split_decreasing_at {α : Type*} (f : α → ℝ) (S : ℝ) :
    ∀ l : List α, l.Pairwise (fun x y ↦ f y < f x) →
      l = l.filter (fun x ↦ decide (S < f x)) ++ l.filter (fun x ↦ decide (f x ≤ S))
  | [], _ => rfl
  | a :: rest, hpw => by
    have ⟨hgt, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := split_decreasing_at f S rest hpw'
    by_cases ha : S < f a
    · have hnot : ¬ (f a ≤ S) := not_le_of_gt ha
      simp only [List.filter_cons, decide_eq_true ha, decide_eq_false hnot]
      exact congrArg (a :: ·) ih
    · have hle : f a ≤ S := le_of_not_gt ha
      have hall_le : ∀ x ∈ rest, f x ≤ S := fun x hx ↦ (le_of_lt (hgt x hx)).trans hle
      have hfilt_gt : rest.filter (fun x ↦ decide (S < f x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [not_lt_of_ge (hall_le x hx)]
      have hfilt_le : rest.filter (fun x ↦ decide (f x ≤ S)) = rest := by
        rw [List.filter_eq_self]
        intro x hx; simp [hall_le x hx]
      simp [ha, hle, hfilt_gt, hfilt_le]

/-- Helper: splitting a strictly increasing list at a threshold `A` into `(< A) ++ (≥ A)`. -/
private theorem split_increasing_at {α : Type*} (f : α → ℝ) (A : ℝ) :
    ∀ l : List α, l.Pairwise (fun x y ↦ f x < f y) →
      l = l.filter (fun x ↦ decide (f x < A)) ++ l.filter (fun x ↦ decide (A ≤ f x))
  | [], _ => rfl
  | a :: rest, hpw => by
    have ⟨hlt, hpw'⟩ := List.pairwise_cons.mp hpw
    have ih := split_increasing_at f A rest hpw'
    by_cases ha : f a < A
    · have hnot : ¬ (A ≤ f a) := not_le_of_gt ha
      simp only [List.filter_cons, decide_eq_true ha, decide_eq_false hnot]
      exact congrArg (a :: ·) ih
    · have hge : A ≤ f a := le_of_not_gt ha
      have hall_ge : ∀ x ∈ rest, A ≤ f x := fun x hx ↦ hge.trans (le_of_lt (hlt x hx))
      have hfilt_lt : rest.filter (fun x ↦ decide (f x < A)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [not_lt_of_ge (hall_ge x hx)]
      have hfilt_ge : rest.filter (fun x ↦ decide (A ≤ f x)) = rest := by
        rw [List.filter_eq_self]
        intro x hx; simp [hall_ge x hx]
      simp [ha, hge, hfilt_lt, hfilt_ge]

/-- Lemma 7 (`lem:prevlist`, `main.tex:642-683`): for any latency pair `(s, a)` from `u` to `w`,
Algorithm 3 (`prevListAlgo`) returns `[]` when `s = a ∧ d^-_s(u, w) = d((s, u), (a, w))`, and
otherwise returns the exact reversed list `[(s_{-1}, f_{-1}), ..., (s_{-l-1} = S, f_{-l-1})]`
where `f_k = ⊞_{h=k+1}^{-1} σ((s_h, u), (a_h, w))`. -/
public theorem prevListAlgo_spec (L : LinkStream V) (u w : V) {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) :
    let lp := L.centeredLeftPairs u w s a
    let sSeq := L.centeredStartSeq u w s a
    let leftVol : Fin (lp.length + 1) → Volume := fun k ↦
      Volume.listSum ((lp.drop k.val).map fun q ↦ L.spVolume q.1 u q.2 w)
    (s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w →
      L.prevListAlgo u w s a (L.latencyList u w) = [] ∧
      L.contribLeftBound u w s a = s) ∧
    (¬ (s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w) →
      L.prevListAlgo u w s a (L.latencyList u w) =
        (List.finRange (lp.length + 1)).reverse.map fun k ↦ (sSeq k.castSucc, leftVol k)) := by
  classical
  intro lp sSeq leftVol
  set S := L.contribLeftBound u w s a
  constructor
  · rintro ⟨hsa, hleft⟩
    refine ⟨?_, L.contribLeftBound_eq_self_of_inst hlp.1 hsa hleft⟩
    subst hsa
    unfold prevListAlgo
    simp [hleft]
  · intro hnot_self
    unfold prevListAlgo
    simp only [hnot_self, ↓reduceIte]
    let allL := ((L.latencyList u w).filter fun p ↦ decide (p.1 < s)).reverse
    have hallL_pw : allL.Pairwise fun x y ↦ y.1 < x.1 := by
      have hpw := (L.latencyList_pairwise_strict u w).filter (fun p ↦ decide (p.1 < s))
      have hpw1 : ((L.latencyList u w).filter fun p ↦ decide (p.1 < s)).Pairwise
          fun x y ↦ x.1 < y.1 := hpw.imp fun h ↦ h.1
      exact List.pairwise_reverse.mpr hpw1
    have hsplit := split_decreasing_at Prod.fst S allL hallL_pw
    let pre := allL.filter fun p ↦ decide (S < p.1)
    let suf := allL.filter fun p ↦ decide (p.1 ≤ S)
    have hpre_nb : ∀ p ∈ pre, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
        ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
          (L.snapshotLeft p.1).edist u w = L.edist s u a w) := by
      intro p hp
      have hp' := List.mem_filter.mp hp
      have hp_ll : p ∈ L.latencyList u w := (List.mem_filter.mp (List.mem_reverse.mp hp'.1)).1
      have hp_lt : p.1 < s := of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hp'.1)).2
      have hS_lt : S < p.1 := of_decide_eq_true hp'.2
      refine ⟨fun hbet ↦
          not_le_of_gt hS_lt (L.le_contribLeftBound_of_strictlyBetter hp_ll hp_lt hbet),
        fun ⟨h1, h2, h3⟩ ↦
          not_le_of_gt hS_lt (L.le_contribLeftBound_of_instLeft hp_ll hp_lt h1 h2 h3)⟩
    have hfinish : ∀ (pre' suf' : List (ℝ × ℝ)),
        allL = pre' ++ suf' →
        (∀ p ∈ pre', ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
          ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
            (L.snapshotLeft p.1).edist u w = L.edist s u a w)) →
        pre'.filter (L.sameScorePred u w s a) = lp.reverse →
        L.prevListLoop u w s a suf'
          (Volume.listSum (lp.reverse.map fun q ↦ L.spVolume q.1 u q.2 w)) =
          [(S, Volume.listSum (lp.reverse.map fun q ↦ L.spVolume q.1 u q.2 w))] →
        L.prevListLoop u w s a allL Volume.zero =
          (List.finRange (lp.length + 1)).reverse.map fun k ↦ (sSeq k.castSucc, leftVol k) := by
      intro pre' suf' hcat hnb' hsel_eq htail
      rw [hcat, L.prevListLoop_append_nonbarrier u w s a pre' suf' Volume.zero hnb']
      generalize hsel_def : pre'.filter (L.sameScorePred u w s a) = sel at hsel_eq ⊢
      subst hsel_eq
      simp only [Volume.zero_add, htail]
      have hlen_r : lp.reverse.length = lp.length := List.length_reverse
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
      have hidx_lt : idx < lp.length + 1 := by simp at h2; omega
      have hrev_idx : ((List.finRange (lp.length + 1)).reverse[idx]'(by simp; omega)).val =
          lp.length - idx := by
        rw [List.getElem_reverse]
        simp [List.getElem_finRange]
      rw [List.getElem_map]
      by_cases hlt : idx < lp.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
        simp only [Fin.val_cast]
        have hpos : 0 < lp.length - idx := by omega
        have hdrop_eq : (lp.reverse.take idx).reverse = lp.drop (lp.length - idx) := by
          rw [List.reverse_take, List.reverse_reverse, List.length_reverse]
        have hget_lp : lp.reverse[idx]'(by simp [hlt]) = lp[lp.length - 1 - idx]'(by omega) := by
          rw [List.getElem_reverse]
        refine Prod.ext ?_ ?_
        · dsimp only [sSeq]
          have hne0 :
              ((List.finRange (lp.length + 1)).reverse[idx]'(by simp [hidx_lt])).castSucc.val ≠ 0 :=
            by simp only [Fin.val_castSucc, hrev_idx]; omega
          have hsub_lt :
              ((List.finRange (lp.length + 1)).reverse[idx]'(by simp [hidx_lt])).castSucc.val - 1 <
                (L.centeredLeftPairs u w s a).length := by
            simp only [Fin.val_castSucc, hrev_idx]; change lp.length - idx - 1 < lp.length; omega
          rw [L.centeredStartSeq_of_pos_lt u w s a hne0 hsub_lt, hget_lp]
          have hsub_eq : lp.length - idx - 1 = lp.length - 1 - idx := by omega
          simp only [lp, Fin.val_castSucc, hrev_idx, hsub_eq]
        · simp only [leftVol, hrev_idx]
          rw [← listSum_reverse, ← List.map_reverse, hdrop_eq]
      · have hidx_eq : idx = lp.length := by omega
        subst hidx_eq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_finRange, List.length_reverse, Nat.sub_self,
          List.getElem_cons_zero, leftVol, hrev_idx, List.drop_zero]
        refine Prod.ext ?_ ?_
        · dsimp only [sSeq]
          rw [L.centeredStartSeq_of_val_zero u w s a
            (by simp only [Fin.val_castSucc, hrev_idx]; omega)]
        · rw [← listSum_reverse, ← List.map_reverse, List.reverse_reverse]
    -- Helper: if `p₀ ∈ allL` has `p₀.1 = S`, then `p₀` is the head of `suf`.
    have hsuf_head_of : ∀ p₀ ∈ allL, p₀.1 = S → ∃ rest', suf = p₀ :: rest' := by
      intro p₀ hp₀_all hp₀_eq
      have hp₀_suf : p₀ ∈ suf := List.mem_filter.mpr ⟨hp₀_all, decide_eq_true (le_of_eq hp₀_eq)⟩
      have hsuf_pw : suf.Pairwise fun x y ↦ y.1 < x.1 := hallL_pw.filter _
      cases hs : suf with
      | nil => rw [hs] at hp₀_suf; cases hp₀_suf
      | cons q rest' =>
        have hq_mem : q ∈ suf := by rw [hs]; exact List.mem_cons_self ..
        rw [hs] at hp₀_suf hsuf_pw
        rcases List.mem_cons.mp hp₀_suf with rfl | hmem
        · exact ⟨rest', rfl⟩
        · have hgt : p₀.1 < q.1 := (List.pairwise_cons.mp hsuf_pw).1 p₀ hmem
          have hq_le : q.1 ≤ S := of_decide_eq_true (List.mem_filter.mp hq_mem).2
          linarith
    -- Now case split on what attains `S = L.contribLeftBound u w s a`.
    rcases L.contribLeftBound_cases u w s a with hα | ⟨hsa, hleft, _⟩ |
        ⟨p₀, hp₀_ll, hp₀_1, hp₀_lt, hp₀_bet⟩ |
        ⟨p₀, hp₀_ll, hp₀_1, hp₀_lt, hp₀_eq, hp₀_ed, hp₀_left⟩
    · by_cases hex_bar : ∃ p ∈ allL, L.StrictlyBetterPair u w s a p.1 p.2 ∨
          (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
            (L.snapshotLeft p.1).edist u w = L.edist s u a w)
      · rcases hex_bar with ⟨p₀, hp₀_all, hp₀_bar⟩
        have hp₀_ll : p₀ ∈ L.latencyList u w :=
          (List.mem_filter.mp (List.mem_reverse.mp hp₀_all)).1
        have hp₀_lt : p₀.1 < s :=
          of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp hp₀_all)).2
        have hp₀_le_S : p₀.1 ≤ S := by
          rcases hp₀_bar with hbet | ⟨h1, h2, h3⟩
          · exact L.le_contribLeftBound_of_strictlyBetter hp₀_ll hp₀_lt hbet
          · exact L.le_contribLeftBound_of_instLeft hp₀_ll hp₀_lt h1 h2 h3
        have hp₀_ge_S : S ≤ p₀.1 := by
          change L.contribLeftBound u w s a ≤ p₀.1
          rw [hα]; exact (((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2.1).1
        have hp₀_eq_S : p₀.1 = S := le_antisymm hp₀_le_S hp₀_ge_S
        rcases hsuf_head_of p₀ hp₀_all hp₀_eq_S with ⟨rest', hsuf_eq⟩
        have hsel_eq : pre.filter (L.sameScorePred u w s a) = lp.reverse := by
          dsimp only [lp, pre, allL]
          rw [L.centeredLeftPairs_eq_filter]
          simp only [List.filter_reverse, List.filter_filter]
          refine congrArg List.reverse (List.filter_congr fun p hp_ll ↦ ?_)
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
          constructor
          · rintro ⟨⟨hdur, hed⟩, hSlt, hlt⟩
            have hnb := hpre_nb p (List.mem_filter.mpr
              ⟨List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp_ll, decide_eq_true hlt⟩),
                decide_eq_true hSlt⟩)
            exact ⟨le_of_lt hSlt, hlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
          · rintro ⟨hSle, hlt, hdur, hed, hnot_i⟩
            have hSlt : S < p.1 := by
              refine lt_of_le_of_ne hSle fun hpeq ↦ ?_
              have hsame : p = p₀ := by
                by_contra hne
                rcases isLatencyPair_strict_order
                    ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                    ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨h1, _⟩ | ⟨h1, _⟩
                · linarith
                · linarith
              subst hsame
              rcases hp₀_bar with (h1 | ⟨_, h2⟩) | ⟨h1, _, h3⟩
              · linarith
              · exact lt_irrefl _ (hed ▸ h2)
              · exact hnot_i ⟨h1, h3⟩
            exact ⟨⟨hdur, hed⟩, hSlt, hlt⟩
        refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
        rw [hsuf_eq]
        rcases p₀ with ⟨s₀, a₀⟩
        dsimp only at hp₀_eq_S hp₀_bar
        rw [L.prevListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _ hp₀_bar, hp₀_eq_S]
      · have hnb_all : ∀ p ∈ allL, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
            ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
              (L.snapshotLeft p.1).edist u w = L.edist s u a w) := by
          intro p hp
          exact ⟨fun h ↦ hex_bar ⟨p, hp, Or.inl h⟩, fun h ↦ hex_bar ⟨p, hp, Or.inr h⟩⟩
        have hsel_eq : allL.filter (L.sameScorePred u w s a) = lp.reverse := by
          dsimp only [lp, allL]
          rw [L.centeredLeftPairs_eq_filter]
          simp only [List.filter_reverse, List.filter_filter]
          refine congrArg List.reverse (List.filter_congr fun p hp_ll ↦ ?_)
          have hSle : S ≤ p.1 := by
            change L.contribLeftBound u w s a ≤ p.1
            rw [hα]; exact (((L.mem_latencyList_iff u w p).mp hp_ll).2.2.1).1
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
          constructor
          · rintro ⟨⟨hdur, hed⟩, hlt⟩
            have hnb := hnb_all p (List.mem_reverse.mpr
              (List.mem_filter.mpr ⟨hp_ll, decide_eq_true hlt⟩))
            exact ⟨hSle, hlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
          · rintro ⟨_, hlt, hdur, hed, _⟩
            exact ⟨⟨hdur, hed⟩, hlt⟩
        refine hfinish allL [] (List.append_nil _).symm hnb_all hsel_eq ?_
        simp only [prevListLoop]
        exact congrArg (fun x ↦ [(x, _)]) hα.symm
    · exact absurd ⟨hsa, hleft⟩ hnot_self
    · have hp₀_all : p₀ ∈ allL :=
        List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp₀_ll, decide_eq_true hp₀_lt⟩)
      rcases hsuf_head_of p₀ hp₀_all hp₀_1 with ⟨rest', hsuf_eq⟩
      have hsel_eq : pre.filter (L.sameScorePred u w s a) = lp.reverse := by
        dsimp only [lp, pre, allL]
        rw [L.centeredLeftPairs_eq_filter]
        simp only [List.filter_reverse, List.filter_filter]
        refine congrArg List.reverse (List.filter_congr fun p hp_ll ↦ ?_)
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
        constructor
        · rintro ⟨⟨hdur, hed⟩, hSlt, hlt⟩
          have hnb := hpre_nb p (List.mem_filter.mpr
            ⟨List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp_ll, decide_eq_true hlt⟩),
              decide_eq_true hSlt⟩)
          exact ⟨le_of_lt hSlt, hlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
        · rintro ⟨hSle, hlt, hdur, hed, _⟩
          have hSlt : S < p.1 := by
            refine lt_of_le_of_ne hSle fun hpeq ↦ ?_
            have hsame : p = p₀ := by
              by_contra hne
              rcases isLatencyPair_strict_order
                  ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                  ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨h1, _⟩ | ⟨h1, _⟩
              · linarith
              · linarith
            subst hsame
            rcases hp₀_bet with h1 | ⟨_, h2⟩
            · linarith
            · exact lt_irrefl _ (hed ▸ h2)
          exact ⟨⟨hdur, hed⟩, hSlt, hlt⟩
      refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
      rw [hsuf_eq]
      rcases p₀ with ⟨s₀, a₀⟩
      dsimp only at hp₀_1 hp₀_bet
      rw [L.prevListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _ (Or.inl hp₀_bet), hp₀_1]
    · have hp₀_all : p₀ ∈ allL :=
        List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp₀_ll, decide_eq_true hp₀_lt⟩)
      rcases hsuf_head_of p₀ hp₀_all hp₀_1 with ⟨rest', hsuf_eq⟩
      have hsel_eq : pre.filter (L.sameScorePred u w s a) = lp.reverse := by
        dsimp only [lp, pre, allL]
        rw [L.centeredLeftPairs_eq_filter]
        simp only [List.filter_reverse, List.filter_filter]
        refine congrArg List.reverse (List.filter_congr fun p hp_ll ↦ ?_)
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
        constructor
        · rintro ⟨⟨hdur, hed⟩, hSlt, hlt⟩
          have hnb := hpre_nb p (List.mem_filter.mpr
            ⟨List.mem_reverse.mpr (List.mem_filter.mpr ⟨hp_ll, decide_eq_true hlt⟩),
              decide_eq_true hSlt⟩)
          exact ⟨le_of_lt hSlt, hlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
        · rintro ⟨hSle, hlt, hdur, hed, hnot_i⟩
          have hSlt : S < p.1 := by
            refine lt_of_le_of_ne hSle fun hpeq ↦ ?_
            have hsame : p = p₀ := by
              by_contra hne
              rcases isLatencyPair_strict_order
                  ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                  ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨h1, _⟩ | ⟨h1, _⟩
              · linarith
              · linarith
            subst hsame
            exact hnot_i ⟨hp₀_eq, hp₀_left⟩
          exact ⟨⟨hdur, hed⟩, hSlt, hlt⟩
      refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
      rw [hsuf_eq]
      rcases p₀ with ⟨s₀, a₀⟩
      dsimp only at hp₀_1 hp₀_eq hp₀_ed hp₀_left
      rw [L.prevListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _
        (Or.inr ⟨hp₀_eq, hp₀_ed, hp₀_left⟩), hp₀_1]

/-- Dual of Lemma 7 (`main.tex:690-691`): exact characterization of `nextListAlgo`. -/
public theorem nextListAlgo_spec (L : LinkStream V) (u w : V) {s a : ℝ}
    (hlp : L.IsLatencyPair u w s a) :
    let rp := L.centeredRightPairs u w s a
    let aSeq := L.centeredArrivalSeq u w s a
    let rightVol : Fin (rp.length + 1) → Volume := fun k' ↦
      Volume.listSum ((rp.take k'.val).map fun q ↦ L.spVolume q.1 u q.2 w)
    (s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w →
      L.nextListAlgo u w s a (L.latencyList u w) = [] ∧
      L.contribRightBound u w s a = a) ∧
    (¬ (s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w) →
      L.nextListAlgo u w s a (L.latencyList u w) =
        (List.finRange (rp.length + 1)).map fun k' ↦ (aSeq k'.succ, rightVol k')) := by
  classical
  intro rp aSeq rightVol
  set A := L.contribRightBound u w s a
  constructor
  · rintro ⟨hsa, hright⟩
    refine ⟨?_, L.contribRightBound_eq_self_of_inst hlp.2.1 hsa hright⟩
    subst hsa
    unfold nextListAlgo
    simp [hright]
  · intro hnot_self
    unfold nextListAlgo
    simp only [hnot_self, ↓reduceIte]
    let allR := (L.latencyList u w).filter fun p ↦ decide (a < p.2)
    have hallR_pw : allR.Pairwise fun x y ↦ x.2 < y.2 :=
      ((L.latencyList_pairwise_strict u w).filter _).imp fun h ↦ h.2
    have hsplit := split_increasing_at Prod.snd A allR hallR_pw
    let pre := allR.filter fun p ↦ decide (p.2 < A)
    let suf := allR.filter fun p ↦ decide (A ≤ p.2)
    have hpre_nb : ∀ p ∈ pre, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
        ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
          (L.snapshotRight p.2).edist u w = L.edist s u a w) := by
      intro p hp
      have hp' := List.mem_filter.mp hp
      have hp_ll : p ∈ L.latencyList u w := (List.mem_filter.mp hp'.1).1
      have hp_gt : a < p.2 := of_decide_eq_true (List.mem_filter.mp hp'.1).2
      have hA_gt : p.2 < A := of_decide_eq_true hp'.2
      refine ⟨fun hbet ↦
          not_le_of_gt hA_gt (L.contribRightBound_le_of_strictlyBetter hp_ll hp_gt hbet),
        fun ⟨h1, h2, h3⟩ ↦
          not_le_of_gt hA_gt (L.contribRightBound_le_of_instRight hp_ll hp_gt h1 h2 h3)⟩
    have hfinish : ∀ (pre' suf' : List (ℝ × ℝ)),
        allR = pre' ++ suf' →
        (∀ p ∈ pre', ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
          ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
            (L.snapshotRight p.2).edist u w = L.edist s u a w)) →
        pre'.filter (L.sameScorePred u w s a) = rp →
        L.nextListLoop u w s a suf'
          (Volume.listSum (rp.map fun q ↦ L.spVolume q.1 u q.2 w)) =
          [(A, Volume.listSum (rp.map fun q ↦ L.spVolume q.1 u q.2 w))] →
        L.nextListLoop u w s a allR Volume.zero =
          (List.finRange (rp.length + 1)).map fun k' ↦ (aSeq k'.succ, rightVol k') := by
      intro pre' suf' hcat hnb' hsel_eq htail
      rw [hcat, L.nextListLoop_append_nonbarrier u w s a pre' suf' Volume.zero hnb']
      generalize hsel_def : pre'.filter (L.sameScorePred u w s a) = sel at hsel_eq ⊢
      subst hsel_eq
      simp only [Volume.zero_add, htail]
      refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
      have hidx_lt : idx < rp.length + 1 := by simp at h2; omega
      rw [List.getElem_map, List.getElem_finRange]
      by_cases hlt : idx < rp.length
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_map, List.getElem_finRange]
        simp only [Fin.val_cast]
        refine Prod.ext ?_ rfl
        have h1 := L.centeredArrivalSeq_of_pos_lt u w s a
          (idx := (⟨idx, hidx_lt⟩ : Fin (rp.length + 1)).succ) (by simp) (by simpa [rp] using hlt)
        simpa [aSeq, rp] using h1.symm
      · have hidx_eq : idx = rp.length := by omega
        subst hidx_eq
        rw [List.getElem_append_right (by simp)]
        simp only [List.length_map, List.length_finRange, Nat.sub_self, List.getElem_cons_zero,
          rightVol, Fin.val_cast, List.take_of_length_le le_rfl]
        refine Prod.ext ?_ rfl
        dsimp only [aSeq]
        rw [L.centeredArrivalSeq_of_last u w s a (by simp) (by simp [rp])]
    have hsuf_head_of : ∀ p₀ ∈ allR, p₀.2 = A → ∃ rest', suf = p₀ :: rest' := by
      intro p₀ hp₀_all hp₀_eq
      have hp₀_suf : p₀ ∈ suf :=
        List.mem_filter.mpr ⟨hp₀_all, decide_eq_true (le_of_eq hp₀_eq.symm)⟩
      have hsuf_pw : suf.Pairwise fun x y ↦ x.2 < y.2 := hallR_pw.filter _
      cases hs : suf with
      | nil => rw [hs] at hp₀_suf; cases hp₀_suf
      | cons q rest' =>
        have hq_mem : q ∈ suf := by rw [hs]; exact List.mem_cons_self ..
        rw [hs] at hp₀_suf hsuf_pw
        rcases List.mem_cons.mp hp₀_suf with rfl | hmem
        · exact ⟨rest', rfl⟩
        · have hlt : q.2 < p₀.2 := (List.pairwise_cons.mp hsuf_pw).1 p₀ hmem
          have hq_ge : A ≤ q.2 := of_decide_eq_true (List.mem_filter.mp hq_mem).2
          linarith
    rcases L.contribRightBound_cases u w s a with hω | ⟨hsa, hright, _⟩ |
        ⟨p₀, hp₀_ll, hp₀_2, hp₀_gt, hp₀_bet⟩ |
        ⟨p₀, hp₀_ll, hp₀_2, hp₀_gt, hp₀_eq, hp₀_ed, hp₀_right⟩
    · by_cases hex_bar : ∃ p ∈ allR, L.StrictlyBetterPair u w s a p.1 p.2 ∨
          (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
            (L.snapshotRight p.2).edist u w = L.edist s u a w)
      · rcases hex_bar with ⟨p₀, hp₀_all, hp₀_bar⟩
        have hp₀_ll : p₀ ∈ L.latencyList u w := (List.mem_filter.mp hp₀_all).1
        have hp₀_gt : a < p₀.2 := of_decide_eq_true (List.mem_filter.mp hp₀_all).2
        have hp₀_ge_A : A ≤ p₀.2 := by
          rcases hp₀_bar with hbet | ⟨h1, h2, h3⟩
          · exact L.contribRightBound_le_of_strictlyBetter hp₀_ll hp₀_gt hbet
          · exact L.contribRightBound_le_of_instRight hp₀_ll hp₀_gt h1 h2 h3
        have hp₀_le_A : p₀.2 ≤ A := by
          change p₀.2 ≤ L.contribRightBound u w s a
          rw [hω]; exact (((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2.2.1).2
        have hp₀_eq_A : p₀.2 = A := le_antisymm hp₀_le_A hp₀_ge_A
        rcases hsuf_head_of p₀ hp₀_all hp₀_eq_A with ⟨rest', hsuf_eq⟩
        have hsel_eq : pre.filter (L.sameScorePred u w s a) = rp := by
          dsimp only [rp, pre, allR]
          rw [L.centeredRightPairs_eq_filter]
          simp only [List.filter_filter]
          refine List.filter_congr fun p hp_ll ↦ ?_
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
          constructor
          · rintro ⟨⟨hdur, hed⟩, hAlt, hgt⟩
            have hnb := hpre_nb p (List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨hp_ll, decide_eq_true hgt⟩, decide_eq_true hAlt⟩)
            exact ⟨hgt, le_of_lt hAlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
          · rintro ⟨hgt, hAle, hdur, hed, hnot_i⟩
            have hAlt : p.2 < A := by
              refine lt_of_le_of_ne hAle fun hpeq ↦ ?_
              have hsame : p = p₀ := by
                by_contra hne
                rcases isLatencyPair_strict_order
                    ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                    ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨_, h2⟩ | ⟨_, h2⟩
                · linarith
                · linarith
              subst hsame
              rcases hp₀_bar with (h1 | ⟨_, h2⟩) | ⟨h1, _, h3⟩
              · linarith
              · exact lt_irrefl _ (hed ▸ h2)
              · exact hnot_i ⟨h1, h3⟩
            exact ⟨⟨hdur, hed⟩, hAlt, hgt⟩
        refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
        rw [hsuf_eq]
        rcases p₀ with ⟨s₀, a₀⟩
        dsimp only at hp₀_eq_A hp₀_bar
        rw [L.nextListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _ hp₀_bar, hp₀_eq_A]
      · have hnb_all : ∀ p ∈ allR, ¬ L.StrictlyBetterPair u w s a p.1 p.2 ∧
            ¬ (p.1 = p.2 ∧ L.edist p.1 u p.2 w = L.edist s u a w ∧
              (L.snapshotRight p.2).edist u w = L.edist s u a w) := by
          intro p hp
          exact ⟨fun h ↦ hex_bar ⟨p, hp, Or.inl h⟩, fun h ↦ hex_bar ⟨p, hp, Or.inr h⟩⟩
        have hsel_eq : allR.filter (L.sameScorePred u w s a) = rp := by
          dsimp only [rp, allR]
          rw [L.centeredRightPairs_eq_filter]
          simp only [List.filter_filter]
          refine List.filter_congr fun p hp_ll ↦ ?_
          have hAle : p.2 ≤ A := by
            change p.2 ≤ L.contribRightBound u w s a
            rw [hω]; exact (((L.mem_latencyList_iff u w p).mp hp_ll).2.2.2.1).2
          rw [Bool.eq_iff_iff]
          simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
          constructor
          · rintro ⟨⟨hdur, hed⟩, hgt⟩
            have hnb := hnb_all p (List.mem_filter.mpr ⟨hp_ll, decide_eq_true hgt⟩)
            exact ⟨hgt, hAle, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
          · rintro ⟨hgt, _, hdur, hed, _⟩
            exact ⟨⟨hdur, hed⟩, hgt⟩
        refine hfinish allR [] (List.append_nil _).symm hnb_all hsel_eq ?_
        simp only [nextListLoop]
        exact congrArg (fun x ↦ [(x, _)]) hω.symm
    · exact absurd ⟨hsa, hright⟩ hnot_self
    · have hp₀_all : p₀ ∈ allR := List.mem_filter.mpr ⟨hp₀_ll, decide_eq_true hp₀_gt⟩
      rcases hsuf_head_of p₀ hp₀_all hp₀_2 with ⟨rest', hsuf_eq⟩
      have hsel_eq : pre.filter (L.sameScorePred u w s a) = rp := by
        dsimp only [rp, pre, allR]
        rw [L.centeredRightPairs_eq_filter]
        simp only [List.filter_filter]
        refine List.filter_congr fun p hp_ll ↦ ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
        constructor
        · rintro ⟨⟨hdur, hed⟩, hAlt, hgt⟩
          have hnb := hpre_nb p (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hp_ll, decide_eq_true hgt⟩, decide_eq_true hAlt⟩)
          exact ⟨hgt, le_of_lt hAlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
        · rintro ⟨hgt, hAle, hdur, hed, _⟩
          have hAlt : p.2 < A := by
            refine lt_of_le_of_ne hAle fun hpeq ↦ ?_
            have hsame : p = p₀ := by
              by_contra hne
              rcases isLatencyPair_strict_order
                  ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                  ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨_, h2⟩ | ⟨_, h2⟩
              · linarith
              · linarith
            subst hsame
            rcases hp₀_bet with h1 | ⟨_, h2⟩
            · linarith
            · exact lt_irrefl _ (hed ▸ h2)
          exact ⟨⟨hdur, hed⟩, hAlt, hgt⟩
      refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
      rw [hsuf_eq]
      rcases p₀ with ⟨s₀, a₀⟩
      dsimp only at hp₀_2 hp₀_bet
      rw [L.nextListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _ (Or.inl hp₀_bet), hp₀_2]
    · have hp₀_all : p₀ ∈ allR := List.mem_filter.mpr ⟨hp₀_ll, decide_eq_true hp₀_gt⟩
      rcases hsuf_head_of p₀ hp₀_all hp₀_2 with ⟨rest', hsuf_eq⟩
      have hsel_eq : pre.filter (L.sameScorePred u w s a) = rp := by
        dsimp only [rp, pre, allR]
        rw [L.centeredRightPairs_eq_filter]
        simp only [List.filter_filter]
        refine List.filter_congr fun p hp_ll ↦ ?_
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, decide_eq_true_eq, L.sameScorePred_eq_true]
        constructor
        · rintro ⟨⟨hdur, hed⟩, hAlt, hgt⟩
          have hnb := hpre_nb p (List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨hp_ll, decide_eq_true hgt⟩, decide_eq_true hAlt⟩)
          exact ⟨hgt, le_of_lt hAlt, hdur, hed, fun ⟨h1, h2⟩ ↦ hnb.2 ⟨h1, hed, h2⟩⟩
        · rintro ⟨hgt, hAle, hdur, hed, hnot_i⟩
          have hAlt : p.2 < A := by
            refine lt_of_le_of_ne hAle fun hpeq ↦ ?_
            have hsame : p = p₀ := by
              by_contra hne
              rcases isLatencyPair_strict_order
                  ((L.mem_latencyList_iff u w p).mp hp_ll).2.2
                  ((L.mem_latencyList_iff u w p₀).mp hp₀_ll).2.2 hne with ⟨_, h2⟩ | ⟨_, h2⟩
              · linarith
              · linarith
            subst hsame
            exact hnot_i ⟨hp₀_eq, hp₀_right⟩
          exact ⟨⟨hdur, hed⟩, hAlt, hgt⟩
      refine hfinish pre suf hsplit hpre_nb hsel_eq ?_
      rw [hsuf_eq]
      rcases p₀ with ⟨s₀, a₀⟩
      dsimp only at hp₀_2 hp₀_eq hp₀_ed hp₀_right
      rw [L.nextListLoop_stop_of_barrier u w hlp.le s₀ a₀ rest' _
        (Or.inr ⟨hp₀_eq, hp₀_ed, hp₀_right⟩), hp₀_2]

/-! ### Algorithm 4 (`Contribution`, `main.tex:693-726`) and Theorem 3 (`main.tex:730-784`) -/

/-- Search loop of Algorithm 4 (lines 698–705): find the first `(x, y)` in `LL` with `t ∈ [x, y]`,
`(x, u) ⟶ (t, v)`, and `(t, v) ⟶ (y, w)`, and compute `vol_tv` if the distance is additive. -/
private noncomputable def findContribPair (L : LinkStream V) (u w : V) (t : ℝ) (v : V) :
    List (ℝ × ℝ) → Option (ℝ × ℝ × Volume)
  | [] => none
  | (x, y) :: rest =>
    let _ : Decidable (x ≤ t ∧ t ≤ y ∧ L.Reachable x u t v ∧ L.Reachable t v y w) :=
      Classical.propDecidable _
    let _ : Decidable (L.edist x u y w = L.edist x u t v + L.edist t v y w) :=
      Classical.propDecidable _
    if x ≤ t ∧ t ≤ y ∧ L.Reachable x u t v ∧ L.Reachable t v y w then
      if L.edist x u y w = L.edist x u t v + L.edist t v y w then
        some (x, y, (L.vspAlgo x u t v).mul (L.vspAlgo t v y w))
      else
        some (x, y, Volume.zero)
    else
      L.findContribPair u w t v rest

/-- Algorithm 4 (`Contribution`, `main.tex:693-726`): given `L`, nodes `u, w ∈ V`, temporal node
`(t, v)`, and the ordered latency list `LL` from `u` to `w`, computes the contribution
`C_{tv}(u, w)`. -/
public noncomputable def contributionAlgo (L : LinkStream V) (u w : V) (t : ℝ) (v : V)
    (LL : List (ℝ × ℝ)) : ℝ :=
  match L.findContribPair u w t v LL with
  | none => 0
  | some (s, a, vol_tv) =>
    let _ : Decidable (vol_tv = Volume.zero) := Classical.propDecidable _
    if vol_tv = Volume.zero then 0
    else
      let middle := L.vspAlgo s u a w
      let myPrev := L.prevListAlgo u w s a LL
      let myNext := L.nextListAlgo u w s a LL
      (myPrev.foldl (fun (st : ℝ × ℝ) (p : ℝ × Volume) ↦
        let s' := st.1
        let contrib := st.2
        let s_left := p.1
        let left := p.2
        let inner := myNext.foldl (fun (st2 : ℝ × ℝ) (q : ℝ × Volume) ↦
          let a' := st2.1
          let acc := st2.2
          let a_right := q.1
          let right := q.2
          (a_right, acc + (s' - s_left) * (a_right - a') *
            vol_tv.div ((left.add right).add middle))) (a, contrib)
        (s_left, inner.2)) (s, 0)).2

/-- Helper: folding adjacent differences `(a_right - a') * g right` over a `Fin (n + 1)`-mapped list
equals the `Finset.sum` over `Fin (n + 1)`. -/
private theorem foldl_next_sum {n : ℕ} (aSeq : Fin (n + 2) → ℝ) (g : Fin (n + 1) → ℝ)
    (init : ℝ) :
    ((List.finRange (n + 1)).foldl
      (fun (st : ℝ × ℝ) (k' : Fin (n + 1)) ↦
        (aSeq k'.succ, st.2 + (aSeq k'.succ - st.1) * g k'))
      (aSeq 0, init)).2 =
    init + ∑ k' : Fin (n + 1), (aSeq k'.succ - aSeq k'.castSucc) * g k' := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ((List.finRange (n + 1)).take m).foldl
        (fun (st : ℝ × ℝ) (k' : Fin (n + 1)) ↦
          (aSeq k'.succ, st.2 + (aSeq k'.succ - st.1) * g k'))
        (aSeq 0, init) =
      (aSeq ⟨m, by omega⟩,
        init + ∑ k' : Fin (n + 1) with k'.val < m,
          (aSeq k'.succ - aSeq k'.castSucc) * g k') := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hmlt : m < (List.finRange (n + 1)).length := by simp; omega
      have htake : (List.finRange (n + 1)).take (m + 1) =
          (List.finRange (n + 1)).take m ++ [⟨m, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem hmlt, List.getElem_finRange]
        rfl
      rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      refine Prod.ext rfl ?_
      have hfilt : (Finset.univ.filter fun k' : Fin (n + 1) ↦ k'.val < m + 1) =
          insert (⟨m, by omega⟩ : Fin (n + 1))
            (Finset.univ.filter fun k' : Fin (n + 1) ↦ k'.val < m) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, by omega⟩ : Fin (n + 1)) ∉
          Finset.univ.filter fun k' : Fin (n + 1) ↦ k'.val < m := by simp
      have hcast : (⟨m, by omega⟩ : Fin (n + 1)).castSucc = ⟨m, by omega⟩ := rfl
      rw [hfilt, Finset.sum_insert hnot, hcast]
      ring
  have hres := congrArg Prod.snd (hgen (n + 1) le_rfl)
  rw [List.take_of_length_le (by simp)] at hres
  rw [hres]
  refine congrArg (init + ·) (Finset.sum_congr ?_ fun _ _ ↦ rfl)
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact x.isLt

/-- Helper: folding adjacent differences `(s' - s_left) * h left` over a reversed `Fin (n + 1)` list
equals the `Finset.sum` over `Fin (n + 1)`. -/
private theorem foldl_prev_sum {n : ℕ} (sSeq : Fin (n + 2) → ℝ) (h : Fin (n + 1) → ℝ) :
    ((List.finRange (n + 1)).reverse.foldl
      (fun (st : ℝ × ℝ) (k : Fin (n + 1)) ↦
        (sSeq k.castSucc, st.2 + (st.1 - sSeq k.castSucc) * h k))
      (sSeq (Fin.last (n + 1)), 0)).2 =
    ∑ k : Fin (n + 1), (sSeq k.succ - sSeq k.castSucc) * h k := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ n + 1),
      ((List.finRange (n + 1)).reverse.take m).foldl
        (fun (st : ℝ × ℝ) (k : Fin (n + 1)) ↦
          (sSeq k.castSucc, st.2 + (st.1 - sSeq k.castSucc) * h k))
        (sSeq (Fin.last (n + 1)), 0) =
      (sSeq ⟨n + 1 - m, by omega⟩,
        ∑ k : Fin (n + 1) with n + 1 - m ≤ k.val,
          (sSeq k.succ - sSeq k.castSucc) * h k) := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun k : Fin (n + 1) ↦ n + 1 ≤ k.val) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      simp only [List.take_zero, List.foldl_nil, Nat.sub_zero, Fin.last, hemp, Finset.sum_empty]
    | succ m ih =>
      intro hm
      have hmlt : m < (List.finRange (n + 1)).reverse.length := by simp; omega
      have hget : (List.finRange (n + 1)).reverse[m]'hmlt = ⟨n - m, by omega⟩ := by
        rw [List.getElem_reverse]; simp [List.getElem_finRange]
      have htake : (List.finRange (n + 1)).reverse.take (m + 1) =
          (List.finRange (n + 1)).reverse.take m ++ [⟨n - m, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem hmlt, hget]
      rw [htake, List.foldl_append, ih (by omega), List.foldl_cons, List.foldl_nil]
      refine Prod.ext ?_ ?_
      · dsimp only; congr 1; ext; change n - m = n + 1 - (m + 1); omega
      · have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ n + 1 - (m + 1) ≤ k.val) =
            insert (⟨n - m, by omega⟩ : Fin (n + 1))
              (Finset.univ.filter fun k : Fin (n + 1) ↦ n + 1 - m ≤ k.val) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        have hnot : (⟨n - m, by omega⟩ : Fin (n + 1)) ∉
            Finset.univ.filter fun k : Fin (n + 1) ↦ n + 1 - m ≤ k.val := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
          omega
        have hidx : (⟨n + 1 - m, by omega⟩ : Fin (n + 2)) =
            (⟨n - m, by omega⟩ : Fin (n + 1)).succ := by ext; simp; omega
        rw [hfilt, Finset.sum_insert hnot, hidx]
        ring
  have hres := congrArg Prod.snd (hgen (n + 1) le_rfl)
  rw [List.take_of_length_le (by simp)] at hres
  simp only [Nat.sub_self] at hres
  rw [hres]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp

/-- Helper: specification of `findContribPair` on any list of latency pairs. -/
private theorem findContribPair_spec (L : LinkStream V) (u w : V) (t : ℝ) (v : V)
    (l : List (ℝ × ℝ)) :
    (∀ sa vol, L.findContribPair u w t v l = some (sa.1, sa.2, vol) →
      sa ∈ l ∧ sa.1 ≤ t ∧ t ≤ sa.2 ∧ L.Reachable sa.1 u t v ∧ L.Reachable t v sa.2 w ∧
      ((L.edist sa.1 u sa.2 w = L.edist sa.1 u t v + L.edist t v sa.2 w ∧
          vol = (L.spVolume sa.1 u t v).mul (L.spVolume t v sa.2 w)) ∨
        (L.edist sa.1 u sa.2 w ≠ L.edist sa.1 u t v + L.edist t v sa.2 w ∧
          vol = Volume.zero))) ∧
    (L.findContribPair u w t v l = none →
      ∀ sa ∈ l, ¬ (sa.1 ≤ t ∧ t ≤ sa.2 ∧ L.Reachable sa.1 u t v ∧ L.Reachable t v sa.2 w)) := by
  induction l with
  | nil =>
    exact ⟨fun _ _ h ↦ (by cases h), fun _ _ h ↦ (by cases h)⟩
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    constructor
    · intro sa vol h
      unfold findContribPair at h
      by_cases h1 : x ≤ t ∧ t ≤ y ∧ L.Reachable x u t v ∧ L.Reachable t v y w
      · simp only [h1] at h
        by_cases h2 : L.edist x u y w = L.edist x u t v + L.edist t v y w
        · simp only [h2, ite_true] at h
          have hEq := Option.some.inj h
          have hs1 : x = sa.1 := congrArg Prod.fst hEq
          have hs2 : y = sa.2 := congrArg (fun z ↦ z.2.1) hEq
          have hv : (L.vspAlgo x u t v).mul (L.vspAlgo t v y w) = vol :=
            congrArg (fun z ↦ z.2.2) hEq
          subst hs1 hs2 hv
          exact ⟨List.mem_cons_self .., h1.1, h1.2.1, h1.2.2.1, h1.2.2.2,
            Or.inl ⟨h2, by rw [L.vspAlgo_eq_spVolume, L.vspAlgo_eq_spVolume]⟩⟩
        · simp only [h2, ite_false] at h
          have hEq := Option.some.inj h
          have hs1 : x = sa.1 := congrArg Prod.fst hEq
          have hs2 : y = sa.2 := congrArg (fun z ↦ z.2.1) hEq
          have hv : Volume.zero = vol := congrArg (fun z ↦ z.2.2) hEq
          subst hs1 hs2 hv
          exact ⟨List.mem_cons_self .., h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, Or.inr ⟨h2, rfl⟩⟩
      · simp only [h1, ite_false] at h
        obtain ⟨hm, hrest⟩ := ih.1 sa vol h
        exact ⟨List.mem_cons_of_mem _ hm, hrest⟩
    · intro h sa hsa
      unfold findContribPair at h
      by_cases h1 : x ≤ t ∧ t ≤ y ∧ L.Reachable x u t v ∧ L.Reachable t v y w
      · simp only [h1] at h
        by_cases h2 : L.edist x u y w = L.edist x u t v + L.edist t v y w
        · simp only [h2, ite_true] at h; cases h
        · simp only [h2, ite_false] at h; cases h
      · simp only [h1, ite_false] at h
        rcases List.mem_cons.mp hsa with rfl | hmem
        · exact h1
        · exact ih.2 h sa hmem

/-- Helper: if no `(i, j) ∈ T × T` with `i < j` has non-zero contribution, then
`L.nodePairContribution u w t v = 0`. -/
private theorem nodePairContribution_eq_zero_of_zero_off_diag (L : LinkStream V) (u w : V)
    (t : ℝ) (v : V)
    (hzero : ∀ i j, i ∈ L.timeDomain → j ∈ L.timeDomain → i < j →
      L.pairContribution u w t v i j = 0) :
    L.nodePairContribution u w t v = 0 := by
  let μ : MeasureTheory.Measure (ℝ × ℝ) := MeasureTheory.volume.prod MeasureTheory.volume
  have hle_zero : ∀ i j, j < i → L.pairContribution u w t v i j = 0 := fun i j hji ↦
    L.pairContribution_eq_zero_of_not_reachable fun hr ↦ not_le_of_gt hji hr.le
  have hdiag_null : μ {z : ℝ × ℝ | z.1 = z.2} = 0 := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
      isClosed_eq continuous_fst continuous_snd |>.measurableSet
    rw [MeasureTheory.Measure.prod_apply hmeas]
    simp
  have hae : ∀ᵐ z ∂μ, z ∈ L.timeDomain ×ˢ L.timeDomain →
      L.pairContribution u w t v z.1 z.2 = 0 := by
    have hnot_diag : ∀ᵐ z ∂μ, z.1 ≠ z.2 :=
      MeasureTheory.compl_mem_ae_iff.mpr (by simpa [Set.compl_def] using hdiag_null)
    filter_upwards [hnot_diag] with z hne hmem
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hzero z.1 z.2 hmem.1 hmem.2 hlt
    · exact hle_zero z.1 z.2 hgt
  rw [nodePairContribution_eq_integral]
  exact MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero hae

/-- Theorem 3 (`theo:contrib`, `main.tex:730-784`): given a link stream `L`, a temporal node
`(t, v)`, and two nodes `u, w ∈ V`, Algorithm 4 (`contributionAlgo`) computes the exact
contribution `C_{tv}(u, w) = ∫_{T × T} C^{ij}_{tv}(u, w) di dj`. -/
public theorem contributionAlgo_eq_nodePairContribution (L : LinkStream V)
    (u w : V) (t : ℝ) (v : V) :
    L.contributionAlgo u w t v (L.latencyList u w) = L.nodePairContribution u w t v := by
  classical
  -- First handle `u = w`.
  by_cases huw : u = w
  · subst huw
    rw [L.nodePairContribution_self_eq_zero]
    unfold contributionAlgo
    cases hfind : L.findContribPair u u t v (L.latencyList u u) with
    | none => rfl
    | some res =>
      rcases res with ⟨s, a, vol_tv⟩
      dsimp only
      split_ifs with hv0
      · rfl
      · have hspec := (L.findContribPair_spec u u t v (L.latencyList u u)).1 (s, a) vol_tv hfind
        have hlp := ((L.mem_latencyList_iff u u (s, a)).mp hspec.1).2.2
        have hsa : s = a := by
          have hlat := hlp.2.2.2
          have h0 : L.latency s u a u = 0 := by
            have hnil : L.IsPath s u a u (TemporalSeq.nil u) :=
              ⟨hlp.le, rfl, TemporalSeq.last_of_steps_nil rfl, fun _ h ↦ by simp at h,
                fun _ h ↦ by simp at h, fun _ _ h₁ _ _ ↦ by simp at h₁⟩
            exact le_antisymm
              (by simpa [TemporalSeq.duration_of_steps_nil (TemporalSeq.nil_steps u)] using
                L.latency_le_duration hnil)
              (L.latency_nonneg hlp.2.2.1)
          linarith
        have hleft_eq : (L.snapshotLeft s).edist u u = L.edist s u a u := by
          rw [hsa, L.edist_self_eq_snapshot_edist]; simp
        have hprev_nil : L.prevListAlgo u u s a (L.latencyList u u) = [] :=
          ((L.prevListAlgo_spec u u hlp).1 ⟨hsa, hleft_eq⟩).1
        simp [hprev_nil]
  -- Now `u ≠ w`. Helper showing: if `C^{ij}_{tv}(u, w) ≠ 0` for `i < j`, then the unique
  -- contributing latency pair belongs to `L.latencyList u w` and satisfies the 4 conditions.
  have hcontrib_to_ll : ∀ i j, i ∈ L.timeDomain → j ∈ L.timeDomain → i < j →
      L.pairContribution u w t v i j ≠ 0 →
      ∃ sa ∈ L.latencyList u w, sa.1 ≤ t ∧ t ≤ sa.2 ∧
        L.Reachable sa.1 u t v ∧ L.Reachable t v sa.2 w ∧
        L.edist sa.1 u sa.2 w = L.edist sa.1 u t v + L.edist t v sa.2 w := by
    intro i j hi hj hij hc
    obtain ⟨_, _, hc_eq⟩ := L.pairContribution_ne_zero_props hc
    have hth_ne : L.sfpThroughSet i u j w t v ≠ ∅ := by
      intro hemp; apply hc
      rw [hc_eq, sfpThroughVolume_eq_pathSetVolume, hemp, pathSetVolume_empty]
      by_cases hd : Volume.zero.dim = (L.sfpVolume i u j w).dim
      · rw [Volume.div_of_eq_dim hd]; simp
      · exact Volume.div_of_ne_dim hd
    obtain ⟨p, hp_sfp, hp_inv⟩ := Set.nonempty_iff_ne_empty.mpr hth_ne
    have hp_ne : p.steps ≠ [] := hp_inv.1
    have hlp_p := L.isLatencyPair_of_isFastestPath hi hj hp_sfp.1 hp_ne
    set s' := p.startTime hp_ne
    set a' := p.arrivalTime hp_ne
    have hp_sfp' : p ∈ L.sfpThroughSet s' u a' w t v := by
      refine ⟨⟨L.isFastestPath_of_isLatencyPair hlp_p.2.2.1 hlp_p.2.2.2, ?_⟩, hp_inv⟩
      rw [L.sfpEdist_eq_edist_of_isLatencyPair hlp_p.2.2.1]
      apply le_antisymm _ (L.edist_le_length hlp_p.2.2.2)
      rw [hp_sfp.2]
      obtain ⟨q, hq, hqlen⟩ := L.exists_path_length_eq_edist hlp_p.2.2.1.2.2.1
      rw [← hqlen]
      have hq_fast : L.IsFastestPath i u j w q := by
        refine ⟨hq.mono hlp_p.1 hlp_p.2.1, ?_⟩
        have h1 := (L.isFastestPath_of_isLatencyPair hlp_p.2.2.1 hq).2
        rw [hlp_p.2.2.1.2.2.2, ← p.duration_eq_sub hp_ne, hp_sfp.1.2] at h1
        exact h1
      exact L.sfpEdist_le_length hq_fast
    have hcond' : s' ≤ t ∧ t ≤ a' ∧ L.Reachable s' u t v ∧ L.Reachable t v a' w ∧
        L.edist s' u a' w = L.edist s' u t v + L.edist t v a' w := by
      by_contra hnot
      have hemp := (L.sfpThroughSet_eq_concat_of_isLatencyPair huw hlp_p.2.2.1 t v).2 hnot
      rw [hemp] at hp_sfp'
      exact hp_sfp'
    have hth'_ne : L.sfpThroughVolume s' u a' w t v ≠ Volume.zero :=
      (L.sfpThroughVolume_ne_zero_iff huw hlp_p.2.2.1 t v).mpr hcond'
    have hll_mem : (s', a') ∈ L.latencyList u w := by
      by_cases hne' : s' ≠ a'
      · have ⟨h1, h2⟩ := isLatencyPair_eventTimes_of_ne hlp_p.2.2.1 hne'
        exact (L.mem_latencyList_iff u w (s', a')).mpr ⟨h1, h2, hlp_p.2.2.1⟩
      · push Not at hne'
        have hs'_ev : s' ∈ L.eventTimes := by
          by_contra hnot_ev
          -- If `s' = a' ∉ L.eventTimes`, then `S = s'` and `A = s'`, contradicting `i < j`!
          have hno_b :=
            L.mem_contribBounds_of_pairContribution_ne_zero hlp_p.2.2.1 hth'_ne hi hj hc
          -- `snapshotLeft s' = snapshot s'` and `snapshotRight a' = snapshot a'` since `s' ∉ 𝒯`.
          have hls : (L.snapshotLeft s').edist u w = L.edist s' u a' w := by
            rw [L.snapshotLeft_eq_snapshot_of_not_mem hnot_ev, hne',
              L.edist_self_eq_snapshot_edist]
          have hrs : (L.snapshotRight a').edist u w = L.edist s' u a' w := by
            rw [← hne', L.snapshotRight_eq_snapshot_of_not_mem hnot_ev,
              L.edist_self_eq_snapshot_edist]
          have hS_eq := L.contribLeftBound_eq_self_of_inst hlp_p.2.2.1.1 hne' hls
          have hA_eq := L.contribRightBound_eq_self_of_inst hlp_p.2.2.1.2.1 hne' hrs
          rw [hS_eq, hA_eq] at hno_b
          linarith [hno_b.1.1, hno_b.1.2, hno_b.2.1, hno_b.2.2]
        exact (L.mem_latencyList_iff u w (s', a')).mpr ⟨hs'_ev, hne' ▸ hs'_ev, hlp_p.2.2.1⟩
    exact ⟨(s', a'), hll_mem, hcond'⟩
  -- Now analyze `L.findContribPair u w t v (L.latencyList u w)`.
  unfold contributionAlgo
  cases hfind : L.findContribPair u w t v (L.latencyList u w) with
  | none =>
    symm
    refine L.nodePairContribution_eq_zero_of_zero_off_diag u w t v fun i j hi hj hij ↦ ?_
    by_contra hc
    obtain ⟨sa, hsa_ll, h1, h2, h3, h4, _⟩ := hcontrib_to_ll i j hi hj hij hc
    exact (L.findContribPair_spec u w t v (L.latencyList u w)).2 hfind sa hsa_ll ⟨h1, h2, h3, h4⟩
  | some res =>
    rcases res with ⟨s, a, vol_tv⟩
    have hspec := (L.findContribPair_spec u w t v (L.latencyList u w)).1 (s, a) vol_tv hfind
    have hlp := ((L.mem_latencyList_iff u w (s, a)).mp hspec.1).2.2
    dsimp only
    split_ifs with hv0
    · -- `vol_tv = Volume.zero` means distance was NOT additive on the unique pair `(s, a)`, so
      -- no pair in `LL` satisfies all 4 conditions!
      symm
      refine L.nodePairContribution_eq_zero_of_zero_off_diag u w t v fun i j hi hj hij ↦ ?_
      by_contra hc
      obtain ⟨sa, hsa_ll, h1, h2, h3, h4, h5⟩ := hcontrib_to_ll i j hi hj hij hc
      have hsa_lp := ((L.mem_latencyList_iff u w sa).mp hsa_ll).2.2
      have hsame := L.unique_latencyPair_through hsa_lp hlp h3 h4 hspec.2.2.2.1 hspec.2.2.2.2.1
      rcases Prod.mk.inj hsame with ⟨rfl, rfl⟩
      rcases hspec.2.2.2.2.2 with ⟨_, hvol_eq⟩ | ⟨hne_d, _⟩
      · have hne0 := (L.sfpThroughVolume_ne_zero_iff huw hlp t v).mpr
          ⟨h1, h2, h3, h4, h5⟩
        have hvol_th := (L.sfpThroughVolume_eq_mul_of_isLatencyPair huw hlp t v).1
          ⟨h1, h2, h3, h4, h5⟩
        exact hne0 (hvol_th.trans (hvol_eq.symm.trans hv0))
      · exact hne_d h5
    · -- `vol_tv ≠ Volume.zero`: the unique contributing pair `(s, a)` satisfies all 4 conditions!
      rcases hspec.2.2.2.2.2 with ⟨hd_eq, hvol_eq⟩ | ⟨_, hvol0⟩
      · have hcond : s ≤ t ∧ t ≤ a ∧ L.Reachable s u t v ∧ L.Reachable t v a w ∧
            L.edist s u a w = L.edist s u t v + L.edist t v a w :=
          ⟨hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hd_eq⟩
        have hvol_tv_eq : vol_tv = L.sfpThroughVolume s u a w t v :=
          hvol_eq.trans ((L.sfpThroughVolume_eq_mul_of_isLatencyPair huw hlp t v).1 hcond).symm
        have hthrough : L.sfpThroughVolume s u a w t v ≠ Volume.zero := hvol_tv_eq ▸ hv0
        rw [L.nodePairContribution_eq_sum hlp hthrough, L.vspAlgo_eq_spVolume]
        set lp := L.centeredLeftPairs u w s a
        set rp := L.centeredRightPairs u w s a
        set sSeq := L.centeredStartSeq u w s a
        set aSeq := L.centeredArrivalSeq u w s a
        let leftVol : Fin (lp.length + 1) → Volume := fun k ↦
          Volume.listSum ((lp.drop k.val).map fun q ↦ L.spVolume q.1 u q.2 w)
        let rightVol : Fin (rp.length + 1) → Volume := fun k' ↦
          Volume.listSum ((rp.take k'.val).map fun q ↦ L.spVolume q.1 u q.2 w)
        by_cases hL_inst : s = a ∧ (L.snapshotLeft s).edist u w = L.edist s u a w
        · have ⟨hprev_nil, hS_eq⟩ := (L.prevListAlgo_spec u w hlp).1 hL_inst
          have hlp_nil : lp = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro p hp
            have h := (L.mem_centeredLeftPairs_iff u w s a p).mp hp
            linarith [h.2.1, h.2.2.1]
          rw [hprev_nil]
          simp only [List.foldl_nil]
          symm
          refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
          have hlen0 : (L.centeredLeftPairs u w s a).length = 0 := by
            rw [show L.centeredLeftPairs u w s a = [] from hlp_nil]; rfl
          have hk0 : k.val = 0 := by omega
          have hs_eq1 : sSeq k.castSucc = s := by
            dsimp only [sSeq]
            rw [L.centeredStartSeq_of_val_zero u w s a (by simp [hk0]), hS_eq]
          have hs_eq2 : sSeq k.succ = s :=
            L.centeredStartSeq_of_last u w s a (by simp) (by simp [hlen0])
          simp [hs_eq1, hs_eq2]
        · by_cases hR_inst : s = a ∧ (L.snapshotRight a).edist u w = L.edist s u a w
          · have ⟨hnext_nil, hA_eq⟩ := (L.nextListAlgo_spec u w hlp).1 hR_inst
            have hrp_nil : rp = [] := by
              rw [List.eq_nil_iff_forall_not_mem]
              intro p hp
              have h := (L.mem_centeredRightPairs_iff u w s a p).mp hp
              linarith [h.2.1, h.2.2.1]
            have hfold_zero : ∀ (l : List (ℝ × Volume)) (s0 : ℝ),
                (l.foldl (fun (st : ℝ × ℝ) (p : ℝ × Volume) ↦ (p.1, st.2)) (s0, 0)).2 = 0 := by
              intro l
              induction l with
              | nil => intro _; rfl
              | cons _ rest ih => intro _; exact ih _
            simp only [hnext_nil, List.foldl_nil, hfold_zero]
            symm
            refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' _ ↦ ?_
            have hlen0 : (L.centeredRightPairs u w s a).length = 0 := by
              rw [show L.centeredRightPairs u w s a = [] from hrp_nil]; rfl
            have hk0 : k'.val = 0 := by omega
            have ha_eq1 : aSeq k'.castSucc = a :=
              L.centeredArrivalSeq_of_val_zero u w s a (by simp [hk0])
            have ha_eq2 : aSeq k'.succ = a := by
              dsimp only [aSeq]
              rw [L.centeredArrivalSeq_of_last u w s a (by simp) (by simp [hlen0]), hA_eq]
            simp [ha_eq1, ha_eq2]
          · -- Both `PrevList` and `NextList` are non-degenerate!
            have hprev_eq := (L.prevListAlgo_spec u w hlp).2 hL_inst
            have hnext_eq := (L.nextListAlgo_spec u w hlp).2 hR_inst
            dsimp only at hprev_eq hnext_eq
            have hs_last : s = sSeq (Fin.last (lp.length + 1)) :=
              (L.centeredStartSeq_last u w s a).symm
            have ha_zero : a = aSeq 0 := (L.centeredArrivalSeq_zero u w s a).symm
            rw [hprev_eq, hnext_eq, List.foldl_map]
            have hinner : ∀ (s' contrib : ℝ) (k : Fin (lp.length + 1)),
                (((List.finRange (rp.length + 1)).map fun k' ↦ (aSeq k'.succ, rightVol k')).foldl
                  (fun (st2 : ℝ × ℝ) (q : ℝ × Volume) ↦
                    (q.1, st2.2 + (s' - sSeq k.castSucc) * (q.1 - st2.1) *
                      vol_tv.div (((leftVol k).add q.2).add (L.spVolume s u a w))))
                  (a, contrib)).2 =
                contrib + (s' - sSeq k.castSucc) *
                  ∑ k' : Fin (rp.length + 1),
                    (aSeq k'.succ - aSeq k'.castSucc) *
                    (L.sfpThroughVolume s u a w t v).div
                      ((leftVol k).add ((rightVol k').add (L.spVolume s u a w))) := by
              intro s' contrib k
              rw [List.foldl_map]
              rw [show (a, contrib) = (aSeq 0, contrib) from Prod.ext ha_zero rfl]
              have hres := foldl_next_sum aSeq
                (fun k' ↦ (s' - sSeq k.castSucc) *
                  (L.sfpThroughVolume s u a w t v).div
                    ((leftVol k).add ((rightVol k').add (L.spVolume s u a w)))) contrib
              have hstep_eq : (fun (st2 : ℝ × ℝ) (k' : Fin (rp.length + 1)) ↦
                    ((aSeq k'.succ, rightVol k').1,
                      st2.2 + (s' - sSeq k.castSucc) * ((aSeq k'.succ, rightVol k').1 - st2.1) *
                        vol_tv.div (((leftVol k).add (aSeq k'.succ, rightVol k').2).add
                          (L.spVolume s u a w)))) =
                  (fun (st2 : ℝ × ℝ) (k' : Fin (rp.length + 1)) ↦
                    (aSeq k'.succ, st2.2 + (aSeq k'.succ - st2.1) * ((s' - sSeq k.castSucc) *
                      (L.sfpThroughVolume s u a w t v).div
                        ((leftVol k).add ((rightVol k').add (L.spVolume s u a w)))))) := by
                funext st2 k'
                refine Prod.ext rfl ?_
                rw [hvol_tv_eq, Volume.add_assoc]
                ring
              rw [hstep_eq, hres, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun k' _ ↦ by ring
            have houter_fn : (fun (st : ℝ × ℝ) (k : Fin (lp.length + 1)) ↦
                  (sSeq k.castSucc,
                    (((List.finRange (rp.length + 1)).map fun k' ↦
                        (aSeq k'.succ, rightVol k')).foldl
                      (fun (st2 : ℝ × ℝ) (q : ℝ × Volume) ↦
                        (q.1, st2.2 + (st.1 - sSeq k.castSucc) * (q.1 - st2.1) *
                          vol_tv.div (((leftVol k).add q.2).add (L.spVolume s u a w))))
                      (a, st.2)).2)) =
                (fun (st : ℝ × ℝ) (k : Fin (lp.length + 1)) ↦
                  (sSeq k.castSucc, st.2 + (st.1 - sSeq k.castSucc) *
                    ∑ k' : Fin (rp.length + 1),
                      (aSeq k'.succ - aSeq k'.castSucc) *
                      (L.sfpThroughVolume s u a w t v).div
                        ((leftVol k).add ((rightVol k').add (L.spVolume s u a w))))) := by
              funext st k
              exact Prod.ext rfl (hinner st.1 st.2 k)
            rw [houter_fn]
            rw [show (s, (0 : ℝ)) = (sSeq (Fin.last (lp.length + 1)), 0) from
              Prod.ext hs_last rfl]
            rw [foldl_prev_sum sSeq]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k' _ ↦ by ring
      · exact absurd hvol0 hv0

/-- If no latency pair `(s, a) ∈ L.latencyList u w` passes through `(t, v)` with additive distance,
then `L.nodePairContribution u w t v = 0`. -/
public theorem nodePairContribution_eq_zero_of_not_exists (L : LinkStream V) (u w : V)
    (t : ℝ) (v : V)
    (hnone : ¬ ∃ sa ∈ L.latencyList u w, sa.1 ≤ t ∧ t ≤ sa.2 ∧
      L.Reachable sa.1 u t v ∧ L.Reachable t v sa.2 w ∧
      L.edist sa.1 u sa.2 w = L.edist sa.1 u t v + L.edist t v sa.2 w) :
    L.nodePairContribution u w t v = 0 := by
  rw [← L.contributionAlgo_eq_nodePairContribution u w t v]
  unfold contributionAlgo
  cases hfind : L.findContribPair u w t v (L.latencyList u w) with
  | none => rfl
  | some res =>
    rcases res with ⟨s, a, vol_tv⟩
    dsimp only
    split_ifs with hv0
    · rfl
    · exfalso
      have hspec := (L.findContribPair_spec u w t v (L.latencyList u w)).1 (s, a) vol_tv hfind
      rcases hspec.2.2.2.2.2 with ⟨hd, _⟩ | ⟨_, h0⟩
      · exact hnone ⟨(s, a), hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hd⟩
      · exact hv0 h0

end LinkStream

end Papers.arxiv_2102_06543
