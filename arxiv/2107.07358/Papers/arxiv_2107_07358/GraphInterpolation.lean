module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Rafail Ostrovsky, Yuval
   Rabani, Leonard J. Schulman, Rakesh Venkat, "A Refined Approximation for Euclidean k-Means",
   arXiv:2107.07358, https://arxiv.org/abs/2107.07358. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07358.JVAlgorithm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy MIS, Disjoint-Union Single-Defect Interpolation, and Binary Search Over `λ`

Implements the combinatorial graph algorithms and bisection loop supporting the `(k' + 1)`-center
pseudo-approximation in `PseudoApprox.lean`:

1. `greedyMIS`: deterministic pure-list greedy maximal independent set.
2. `repairStep`, `interpStep`, `interpolateDisjoint`: deterministic single-defect interpolation
   producing `(K, I)` with `I ⊆ K`, `|I| = k'`, `|K| ≤ k' + 1`, `I` independent, and `K`
   dominating `V₂`.
3. `distAdj`, `disjointDistAdj`, `runJVCount`, `bisectStep`, `binarySearchLambda`: distance
   conflict adjacencies and exact-rational bisection over opening cost `z` with step-by-step
   denominator bounds.

## Main definitions

* `Papers.arxiv_2107_07358.greedyMIS`: pure-list greedy maximal independent set.
* `Papers.arxiv_2107_07358.repairStep`, `interpStep`, `interpolateDisjoint`: disjoint-union
  single-defect interpolation.
* `Papers.arxiv_2107_07358.distAdj`, `disjointDistAdj`, `runJVCount`, `bisectStep`,
  `binarySearchLambda`: conflict graphs and binary search over `z`.

## Main results

* `Papers.arxiv_2107_07358.greedyMIS_spec`: soundness of `greedyMIS`.
* `Papers.arxiv_2107_07358.interpolateDisjoint_spec`: soundness of `interpolateDisjoint`.
* `Papers.arxiv_2107_07358.binarySearchLambda_bounds`: exact interval, denominator, and
  bracketing invariants at every bisection step.
-/

public section

namespace Papers.arxiv_2107_07358

/-! ### Pure-List Greedy Maximal Independent Set -/

/-- Greedy maximal independent set on a vertex list `V` with symmetric irreflexive adjacency
`adj`. -/
@[expose] public def greedyMIS {α : Type*} [DecidableEq α] (V : List α)
    (adj : α → α → Bool) : List α :=
  V.foldl (fun acc v =>
    if acc.any (fun u => decide (u = v) || adj v u) then acc else v :: acc) []

/-- Specification of `greedyMIS`: output is a duplicate-free independent dominating subset of `V`.
-/
public theorem greedyMIS_spec {α : Type*} [DecidableEq α] (V : List α) (adj : α → α → Bool)
    (hirrefl : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u) :
    let I := greedyMIS V adj
    (∀ u ∈ I, u ∈ V) ∧
    I.Nodup ∧
    (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
    (∀ v ∈ V, v ∈ I ∨ ∃ u ∈ I, adj v u = true) := by
  let step : List α → α → List α := fun acc v =>
    if acc.any (fun u => decide (u = v) || adj v u) then acc else v :: acc
  suffices h : ∀ (l acc : List α),
      (∀ u ∈ acc, u ∈ V) → acc.Nodup →
      (∀ u ∈ acc, ∀ v ∈ acc, adj u v = false) →
      (∀ v ∈ l, v ∈ V) →
      let res := l.foldl step acc
      (∀ u ∈ acc, u ∈ res) ∧
      (∀ u ∈ res, u ∈ V) ∧
      res.Nodup ∧
      (∀ u ∈ res, ∀ v ∈ res, adj u v = false) ∧
      (∀ v ∈ l, v ∈ res ∨ ∃ u ∈ res, adj v u = true) by
    obtain ⟨_, hsub, hnd, hind, hdom⟩ :=
      h V [] (fun _ h => nomatch h) List.nodup_nil (fun _ h => nomatch h) (fun _ h => h)
    exact ⟨hsub, hnd, hind, hdom⟩
  intro l
  induction l with
  | nil =>
    intro acc hsub hnd hind _
    exact ⟨fun _ h => h, hsub, hnd, hind, fun _ h => nomatch h⟩
  | cons x t ih =>
    intro acc hsub hnd hind hl
    have hxV : x ∈ V := hl x List.mem_cons_self
    have htV : ∀ v ∈ t, v ∈ V := fun v hv => hl v (List.mem_cons_of_mem x hv)
    simp only [List.foldl_cons]
    by_cases hany : acc.any (fun u => decide (u = x) || adj x u) = true
    · have hst : step acc x = acc := by simp only [step, hany, ↓reduceIte]
      rw [hst]
      obtain ⟨hgrow, hsub', hnd', hind', hdom'⟩ := ih acc hsub hnd hind htV
      refine ⟨hgrow, hsub', hnd', hind', fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvt
      · obtain ⟨u, hu_acc, hu_pred⟩ := List.any_eq_true.mp hany
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hu_pred
        rcases hu_pred with rfl | hadj
        · exact Or.inl (hgrow u hu_acc)
        · exact Or.inr ⟨u, hgrow u hu_acc, hadj⟩
      · exact hdom' v hvt
    · have hst : step acc x = x :: acc := by
        simp only [step, hany, Bool.false_eq_true, ↓reduceIte]
      rw [hst]
      have hnone : ∀ u ∈ acc, u ≠ x ∧ adj x u = false := by
        intro u hu
        have hf : (decide (u = x) || adj x u) = false := by
          by_contra ht
          apply hany
          refine List.any_eq_true.mpr ⟨u, hu, ?_⟩
          cases hb : (decide (u = x) || adj x u)
          · exact absurd hb ht
          · rfl
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hf
        exact hf
      have hsub1 : ∀ u ∈ x :: acc, u ∈ V := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hxV
        · exact hsub u hu'
      have hnd1 : (x :: acc).Nodup :=
        List.nodup_cons.mpr ⟨fun hx => (hnone x hx).1 rfl, hnd⟩
      have hind1 : ∀ u ∈ x :: acc, ∀ v ∈ x :: acc, adj u v = false := by
        intro u hu v hv
        rcases List.mem_cons.mp hu with rfl | hu' <;>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hirrefl _
        · exact (hnone v hv').2
        · rw [hsym]; exact (hnone u hu').2
        · exact hind u hu' v hv'
      obtain ⟨hgrow, hsub', hnd', hind', hdom'⟩ := ih (x :: acc) hsub1 hnd1 hind1 htV
      refine ⟨fun u hu => hgrow u (List.mem_cons_of_mem x hu), hsub', hnd', hind', fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hvt
      · exact Or.inl (hgrow v List.mem_cons_self)
      · exact hdom' v hvt

/-! ### Disjoint-Union Single-Defect Interpolation -/

private theorem length_filter_ne_of_nodup {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (hnd : l.Nodup) (ha : a ∈ l) :
    (l.filter (fun u => decide (u ≠ a))).length + 1 = l.length := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    obtain ⟨hxt, hndt⟩ := List.nodup_cons.mp hnd
    by_cases hxa : x = a
    · subst hxa
      have hself : t.filter (fun u => decide (u ≠ x)) = t :=
        List.filter_eq_self.mpr fun u hu =>
          decide_eq_true (fun heq => hxt (heq ▸ hu))
      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, hself, List.length_cons]
    · have ha' : a ∈ t := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have hih := ih hndt ha'
      simp only [List.filter_cons, decide_eq_true hxa, ↓reduceIte, List.length_cons]
      omega

private theorem length_filter_add_not {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter (fun u => !p u)).length + (l.filter p).length = l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    cases hpx : p x <;> simp [hpx] <;> omega

private theorem filter_filter_comm {α : Type*} (l : List α) (p q : α → Bool) :
    (l.filter p).filter q = (l.filter q).filter p := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq, ih]

private def listDominates {α : Type*} (V₂ : List α) (adj : α → α → Bool)
    (K : List α) : Prop :=
  ∀ v ∈ V₂, v ∈ K ∨ ∃ u ∈ K, adj v u = true

private theorem any_undom_iff {α : Type*} [DecidableEq α] (V₂ : List α) (adj : α → α → Bool)
    (K : List α) :
    V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u))) = false ↔
      listDominates V₂ adj K := by
  constructor
  · intro hf v hv
    by_contra hnot
    have h1 : K.any (fun u => decide (u = v) || adj v u) = false := by
      rw [List.any_eq_false]
      intro u hu
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]
      exact ⟨fun heq => hnot (Or.inl (heq ▸ hu)), fun hadj => hnot (Or.inr ⟨u, hu, hadj⟩)⟩
    have h2 : V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u))) = true :=
      List.any_eq_true.mpr ⟨v, hv, by simp [h1]⟩
    rw [hf] at h2
    cases h2
  · intro hdom
    rw [List.any_eq_false]
    intro v hv
    simp only [Bool.not_eq_true', Bool.not_eq_false]
    rcases hdom v hv with hvK | ⟨u, huK, hadj⟩
    · exact List.any_eq_true.mpr ⟨v, hvK, by simp⟩
    · exact List.any_eq_true.mpr ⟨u, huK, by simp [hadj]⟩

/-- One repair swap for single-defect interpolation: if some `e ∈ V₂` is not dominated by `K`
and some `a ∈ K` is adjacent to `b`, replace `a` by `e`. -/
@[expose] public def repairStep {α : Type*} [DecidableEq α] (V₂ : List α) (adj : α → α → Bool)
    (b : α) (K : List α) : List α :=
  match V₂.find? (fun v => !(K.any (fun u => decide (u = v) || adj v u))) with
  | none => K
  | some e =>
    match K.find? (fun u => adj u b) with
    | none => K
    | some a => e :: K.filter (fun u => decide (u ≠ a))

/-- One outer interpolation step inserting `b ∈ B` into the current independent set `J` (or
returning a completed `(K, I)` pair once domination of `V₂` is achieved). -/
@[expose] public def interpStep {α : Type*} [DecidableEq α] (V₂ : List α) (adj : α → α → Bool)
    (k' : ℕ) (st : Bool × List α × List α) (b : α) : Bool × List α × List α :=
  if st.1 then st
  else
    let J := st.2.1
    if J.any (fun u => decide (u = b)) then (false, J, [])
    else
      let keep := J.filter (fun u => !adj u b)
      let rem := J.filter (fun u => adj u b)
      if k' ≤ keep.length then (false, b :: keep, [])
      else
        let need := k' - keep.length
        let K₀ := b :: (keep ++ rem.take need)
        let K := (repairStep V₂ adj b)^[k'] K₀
        if !(V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u)))) then
          (true, K, K.filter (fun u => decide (u ≠ b)))
        else (false, K, [])

/-- Deterministic disjoint-union single-defect interpolation: given `A` independent with `|A| > k'`
and `B` independent dominating `V₂` with `|B| < k'`, returns `(K, I)` with `I ⊆ K`, `|I| = k'`,
`|K| ≤ k' + 1`, `I` independent, and `K` dominating `V₂`. -/
@[expose] public def interpolateDisjoint {α : Type*} [DecidableEq α] (V₂ A B : List α)
    (adj : α → α → Bool) (k' : ℕ) : List α × List α :=
  let res := B.foldl (interpStep V₂ adj k') (false, A, [])
  if res.1 then (res.2.1, res.2.2)
  else
    let J := res.2.1
    let K := B ++ (J.filter (fun u => !(B.any (fun b => decide (b = u))))).take (k' - B.length)
    (K, K)

private structure RepairInv {α : Type*} [DecidableEq α] (V V₂ keep : List α) (adj : α → α → Bool)
    (b : α) (k' need step : ℕ) (K : List α) : Prop where
  sub : ∀ u ∈ K, u ∈ V
  nodup : K.Nodup
  len : K.length = k' + 1
  b_mem : b ∈ K
  keep_sub : ∀ u ∈ keep, u ∈ K
  rest_indep : ∀ u ∈ K, ∀ v ∈ K, u ≠ b → v ≠ b → adj u v = false
  progress : listDominates V₂ adj K ∨
    (K.filter (fun u => adj u b)).length = 0 ∨
    (K.filter (fun u => adj u b)).length + step ≤ need

private theorem repairStep_preserves {α : Type*} [DecidableEq α] {V V₂ keep : List α}
    {adj : α → α → Bool} {b : α} {k' need step : ℕ} {K : List α}
    (hirrefl : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hV₂ : ∀ u ∈ V₂, u ∈ V) (hkeep_nonadj : ∀ u ∈ keep, adj u b = false)
    (hinv : RepairInv V V₂ keep adj b k' need step K) :
    RepairInv V V₂ keep adj b k' need (step + 1) (repairStep V₂ adj b K) := by
  unfold repairStep
  cases hfe : V₂.find? (fun v => !(K.any (fun u => decide (u = v) || adj v u))) with
  | none =>
    have hdom : listDominates V₂ adj K := by
      intro v hv
      have hfalse := List.find?_eq_none.mp hfe v hv
      by_contra hnot
      apply hfalse
      simp only [Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true, decide_eq_true_eq, not_or]
      intro u hu
      exact ⟨fun heq => hnot (Or.inl (heq ▸ hu)), fun hadj => hnot (Or.inr ⟨u, hu, hadj⟩)⟩
    exact
      { sub := hinv.sub, nodup := hinv.nodup, len := hinv.len, b_mem := hinv.b_mem,
        keep_sub := hinv.keep_sub, rest_indep := hinv.rest_indep, progress := Or.inl hdom }
  | some e =>
    have heV₂ : e ∈ V₂ := List.mem_of_find?_eq_some hfe
    have he_pred := List.find?_some hfe
    have he_none : ∀ u ∈ K, u ≠ e ∧ adj e u = false := by
      have hfa : K.any (fun u => decide (u = e) || adj e u) = false := by
        simpa using he_pred
      intro u hu
      have h0 := List.any_eq_false.mp hfa u hu
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0
      exact ⟨h0.1, Bool.eq_false_iff.mpr h0.2⟩
    have he_notK : e ∉ K := fun h => (he_none e h).1 rfl
    have he_nonadj_b : adj e b = false := (he_none b hinv.b_mem).2
    cases hfa : K.find? (fun u => adj u b) with
    | none =>
      have hbad0 : (K.filter (fun u => adj u b)).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro u hu
        exact List.find?_eq_none.mp hfa u hu
      exact
        { sub := hinv.sub, nodup := hinv.nodup, len := hinv.len, b_mem := hinv.b_mem,
          keep_sub := hinv.keep_sub, rest_indep := hinv.rest_indep,
          progress := Or.inr (Or.inl hbad0) }
    | some a =>
      have haK : a ∈ K := List.mem_of_find?_eq_some hfa
      have ha_adj := List.find?_some hfa
      have ha_ne_b : a ≠ b := fun heq => by rw [heq, hirrefl] at ha_adj; cases ha_adj
      have ha_not_keep : a ∉ keep := fun h => by rw [hkeep_nonadj a h] at ha_adj; cases ha_adj
      set K' := e :: K.filter (fun u => decide (u ≠ a))
      have hK'_sub : ∀ u ∈ K', u ∈ V := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hV₂ u heV₂
        · exact hinv.sub u (List.mem_filter.mp hu').1
      have hK'_nd : K'.Nodup :=
        List.nodup_cons.mpr
          ⟨fun h => he_notK (List.mem_filter.mp h).1, hinv.nodup.filter _⟩
      have hK'_len : K'.length = k' + 1 := by
        have hfl := length_filter_ne_of_nodup hinv.nodup haK
        have hKl := hinv.len
        simp only [K', List.length_cons]
        omega
      have hb_mem' : b ∈ K' :=
        List.mem_cons_of_mem e (List.mem_filter.mpr ⟨hinv.b_mem, decide_eq_true ha_ne_b.symm⟩)
      have hkeep_sub' : ∀ u ∈ keep, u ∈ K' := by
        intro u hu
        have hne : u ≠ a := fun heq => ha_not_keep (heq ▸ hu)
        exact List.mem_cons_of_mem e
          (List.mem_filter.mpr ⟨hinv.keep_sub u hu, decide_eq_true hne⟩)
      have hrest_indep' : ∀ u ∈ K', ∀ v ∈ K', u ≠ b → v ≠ b → adj u v = false := by
        intro u hu v hv hub hvb
        rcases List.mem_cons.mp hu with rfl | hu' <;>
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact hirrefl _
        · exact (he_none v (List.mem_filter.mp hv').1).2
        · rw [hsym]; exact (he_none u (List.mem_filter.mp hu').1).2
        · exact hinv.rest_indep u (List.mem_filter.mp hu').1 v (List.mem_filter.mp hv').1 hub hvb
      have hbad_drop : (K'.filter (fun u => adj u b)).length + 1 =
          (K.filter (fun u => adj u b)).length := by
        have h1 : K'.filter (fun u => adj u b) =
            (K.filter (fun u => adj u b)).filter (fun u => decide (u ≠ a)) := by
          simp only [K', List.filter_cons, he_nonadj_b, Bool.false_eq_true, ↓reduceIte]
          exact filter_filter_comm K (fun u => decide (u ≠ a)) (fun u => adj u b)
        rw [h1]
        exact length_filter_ne_of_nodup (hinv.nodup.filter _)
          (List.mem_filter.mpr ⟨haK, ha_adj⟩)
      have hprog' : listDominates V₂ adj K' ∨
          (K'.filter (fun u => adj u b)).length = 0 ∨
          (K'.filter (fun u => adj u b)).length + (step + 1) ≤ need := by
        rcases hinv.progress with hdom | h0 | hle
        · exfalso
          rcases hdom e heV₂ with heK | ⟨u, huK, hadj⟩
          · exact he_notK heK
          · rw [(he_none u huK).2] at hadj; cases hadj
        · omega
        · exact Or.inr (Or.inr (by omega))
      exact
        { sub := hK'_sub, nodup := hK'_nd, len := hK'_len, b_mem := hb_mem',
          keep_sub := hkeep_sub', rest_indep := hrest_indep', progress := hprog' }

/-- Soundness of `interpolateDisjoint`: when `A` is independent of size `> k'` and `B` is
independent of size `< k'` dominating `V₂`, `interpolateDisjoint` returns `(K, I)` with
`I ⊆ K ⊆ V`, `K.Nodup`, `I.Nodup`, `I.length = k'`, `K.length ≤ k' + 1`, `I` independent, and `K`
dominating `V₂`. -/
public theorem interpolateDisjoint_spec {α : Type*} [DecidableEq α] (V V₂ A B : List α)
    (adj : α → α → Bool) (k' : ℕ)
    (hirrefl : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hV₂ : ∀ u ∈ V₂, u ∈ V)
    (hA_sub : ∀ u ∈ A, u ∈ V) (hA_nd : A.Nodup)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, adj u v = false) (hA_gt : k' < A.length)
    (hB_sub : ∀ u ∈ B, u ∈ V) (hB_nd : B.Nodup)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, adj u v = false) (hB_lt : B.length < k')
    (hB_dom : ∀ v ∈ V₂, v ∈ B ∨ ∃ u ∈ B, adj v u = true) :
    let (K, I) := interpolateDisjoint V₂ A B adj k'
    (∀ u ∈ K, u ∈ V) ∧
    (∀ u ∈ I, u ∈ K) ∧
    K.Nodup ∧
    I.Nodup ∧
    I.length = k' ∧
    K.length ≤ k' + 1 ∧
    (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
    (∀ v ∈ V₂, v ∈ K ∨ ∃ u ∈ K, adj v u = true) := by
  let Inv (seen : List α) (st : Bool × List α × List α) : Prop :=
    if st.1 then
      let K := st.2.1
      let I := st.2.2
      (∀ u ∈ K, u ∈ V) ∧ (∀ u ∈ I, u ∈ K) ∧ K.Nodup ∧ I.Nodup ∧
      I.length = k' ∧ K.length ≤ k' + 1 ∧
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧ listDominates V₂ adj K
    else
      let J := st.2.1
      (∀ u ∈ J, u ∈ V) ∧ J.Nodup ∧ (∀ u ∈ J, ∀ v ∈ J, adj u v = false) ∧
      k' < J.length ∧ (∀ u ∈ seen, u ∈ J)
  have hstep : ∀ (seen : List α) (b : α) (st : Bool × List α × List α),
      (∀ u ∈ seen, u ∈ B) → b ∈ B → Inv seen st →
      Inv (b :: seen) (interpStep V₂ adj k' st b) := by
    intro seen b st hseenB hbB hinv
    unfold interpStep
    by_cases hdone : st.1 = true
    · simp only [Inv, hdone, ↓reduceIte] at hinv ⊢
      exact hinv
    · have hf : st.1 = false := Bool.eq_false_iff.mpr hdone
      simp only [Inv, hf, Bool.false_eq_true, ↓reduceIte] at hinv ⊢
      obtain ⟨hJ_sub, hJ_nd, hJ_ind, hJ_gt, hseen_sub⟩ := hinv
      set J := st.2.1
      by_cases hbJ : J.any (fun u => decide (u = b)) = true
      · simp only [hbJ, ↓reduceIte, Bool.false_eq_true]
        have hb_mem : b ∈ J := by
          obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hbJ
          exact (of_decide_eq_true heq) ▸ hu
        refine ⟨hJ_sub, hJ_nd, hJ_ind, hJ_gt, fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hus
        · exact hb_mem
        · exact hseen_sub u hus
      · simp only [hbJ, Bool.false_eq_true, ↓reduceIte]
        have hb_notJ : b ∉ J := fun h => hbJ (List.any_eq_true.mpr ⟨b, h, decide_eq_true rfl⟩)
        set keep := J.filter (fun u => !adj u b)
        set rem := J.filter (fun u => adj u b)
        have hseen_keep : ∀ u ∈ seen, u ∈ keep := fun u hu =>
          List.mem_filter.mpr ⟨hseen_sub u hu, by simp [hB_ind u (hseenB u hu) b hbB]⟩
        have hkeep_nonadj : ∀ u ∈ keep, adj u b = false := fun u hu => by
          simpa using (List.mem_filter.mp hu).2
        have hsum_len : keep.length + rem.length = J.length :=
          length_filter_add_not J (fun u => adj u b)
        by_cases hkeep_ge : k' ≤ keep.length
        · simp only [hkeep_ge, ↓reduceIte, Bool.false_eq_true]
          refine ⟨fun u hu => ?_, ?_, ?_, by simp; omega, fun u hu => ?_⟩
          · rcases List.mem_cons.mp hu with rfl | huk
            · exact hB_sub u hbB
            · exact hJ_sub u (List.mem_filter.mp huk).1
          · exact List.nodup_cons.mpr ⟨fun h => hb_notJ (List.mem_filter.mp h).1, hJ_nd.filter _⟩
          · intro u hu v hv
            rcases List.mem_cons.mp hu with rfl | hu' <;>
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hirrefl _
            · rw [hsym]; exact hkeep_nonadj v hv'
            · exact hkeep_nonadj u hu'
            · exact hJ_ind u (List.mem_filter.mp hu').1 v (List.mem_filter.mp hv').1
          · rcases List.mem_cons.mp hu with rfl | hus
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem b (hseen_keep u hus)
        · simp only [hkeep_ge, ↓reduceIte]
          set need := k' - keep.length
          have hneed_le_rem : need ≤ rem.length := by omega
          have hneed_le_k' : need ≤ k' := Nat.sub_le k' keep.length
          set K₀ := b :: (keep ++ rem.take need)
          have hK₀_inv : RepairInv V V₂ keep adj b k' need 0 K₀ := by
            have hrem_take_sub : ∀ u ∈ rem.take need, u ∈ rem := fun u hu =>
              List.mem_of_mem_take hu
            have hK₀_sub : ∀ u ∈ K₀, u ∈ V := by
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hB_sub u hbB
              · rcases List.mem_append.mp hu' with huk | hur
                · exact hJ_sub u (List.mem_filter.mp huk).1
                · exact hJ_sub u (List.mem_filter.mp (hrem_take_sub u hur)).1
            have hdisj : ∀ u ∈ keep, ∀ v ∈ rem.take need, u ≠ v := by
              intro u huk v hur heq
              subst heq
              have h1 := hkeep_nonadj u huk
              have h2 := (List.mem_filter.mp (hrem_take_sub u hur)).2
              rw [h1] at h2; cases h2
            have hK₀_nd : K₀.Nodup := by
              refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr
                ⟨hJ_nd.filter _, (hJ_nd.filter _).take, hdisj⟩⟩
              intro hb_in
              rcases List.mem_append.mp hb_in with h1 | h2
              · exact hb_notJ (List.mem_filter.mp h1).1
              · exact hb_notJ (List.mem_filter.mp (hrem_take_sub b h2)).1
            have hK₀_len : K₀.length = k' + 1 := by
              simp only [K₀, List.length_cons, List.length_append, List.length_take,
                min_eq_left hneed_le_rem]
              omega
            have hK₀_bad : (K₀.filter (fun u => adj u b)).length = need := by
              have hf1 : keep.filter (fun u => adj u b) = [] :=
                List.filter_eq_nil_iff.mpr fun u hu => by simp [hkeep_nonadj u hu]
              have hf2 : (rem.take need).filter (fun u => adj u b) = rem.take need :=
                List.filter_eq_self.mpr fun u hu => (List.mem_filter.mp (hrem_take_sub u hu)).2
              simp only [K₀, List.filter_cons, hirrefl b, Bool.false_eq_true, ↓reduceIte,
                List.filter_append, hf1, hf2, List.nil_append, List.length_take,
                min_eq_left hneed_le_rem]
            exact
              { sub := hK₀_sub
                nodup := hK₀_nd
                len := hK₀_len
                b_mem := List.mem_cons_self
                keep_sub := fun u hu => List.mem_cons_of_mem b (List.mem_append_left _ hu)
                rest_indep := fun u hu v hv hub hvb => by
                  have huJ : u ∈ J := by
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact absurd rfl hub
                    · rcases List.mem_append.mp hu' with huk | hur
                      · exact (List.mem_filter.mp huk).1
                      · exact (List.mem_filter.mp (hrem_take_sub u hur)).1
                  have hvJ : v ∈ J := by
                    rcases List.mem_cons.mp hv with rfl | hv'
                    · exact absurd rfl hvb
                    · rcases List.mem_append.mp hv' with hvk | hvr
                      · exact (List.mem_filter.mp hvk).1
                      · exact (List.mem_filter.mp (hrem_take_sub v hvr)).1
                  exact hJ_ind u huJ v hvJ
                progress := Or.inr (Or.inr (by omega)) }
          have hiter : ∀ s : ℕ, RepairInv V V₂ keep adj b k' need s
              ((repairStep V₂ adj b)^[s] K₀) := by
            intro s
            induction s with
            | zero => exact hK₀_inv
            | succ s ihs =>
              rw [Function.iterate_succ_apply']
              exact repairStep_preserves hirrefl hsym hV₂ hkeep_nonadj ihs
          set K := (repairStep V₂ adj b)^[k'] K₀
          have hK_inv : RepairInv V V₂ keep adj b k' need k' K := hiter k'
          by_cases hdom_b : V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u))) = false
          · simp only [hdom_b, Bool.not_false, ↓reduceIte]
            have hdom : listDominates V₂ adj K := (any_undom_iff V₂ adj K).mp hdom_b
            have hI_len : (K.filter (fun u => decide (u ≠ b))).length = k' := by
              have hfl := length_filter_ne_of_nodup hK_inv.nodup hK_inv.b_mem
              have hKl := hK_inv.len
              omega
            refine ⟨hK_inv.sub, fun u hu => (List.mem_filter.mp hu).1, hK_inv.nodup,
              hK_inv.nodup.filter _, hI_len, hK_inv.len.le, ?_, hdom⟩
            intro u hu v hv
            have hu' := List.mem_filter.mp hu
            have hv' := List.mem_filter.mp hv
            exact hK_inv.rest_indep u hu'.1 v hv'.1 (of_decide_eq_true hu'.2)
              (of_decide_eq_true hv'.2)
          · have htrue :
                V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u))) = true := by
              cases hb : V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u)))
              · exact absurd hb hdom_b
              · rfl
            simp only [htrue, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hnot_dom : ¬ listDominates V₂ adj K := fun hd =>
              hdom_b ((any_undom_iff V₂ adj K).mpr hd)
            have hbad0 : (K.filter (fun u => adj u b)).length = 0 := by
              rcases hK_inv.progress with hd | h0 | hle
              · exact absurd hd hnot_dom
              · exact h0
              · omega
            have hnonadj_b : ∀ u ∈ K, adj u b = false := by
              have hnil : K.filter (fun u => adj u b) = [] := List.length_eq_zero_iff.mp hbad0
              intro u hu
              have h := List.filter_eq_nil_iff.mp hnil u hu
              exact Bool.eq_false_iff.mpr h
            have hK_gt : k' < K.length := by have hKl := hK_inv.len; omega
            refine ⟨hK_inv.sub, hK_inv.nodup, ?_, hK_gt, fun u hu => ?_⟩
            · intro u hu v hv
              by_cases hub : u = b
              · subst hub; rw [hsym]; exact hnonadj_b v hv
              · by_cases hvb : v = b
                · subst hvb; exact hnonadj_b u hu
                · exact hK_inv.rest_indep u hu v hv hub hvb
            · rcases List.mem_cons.mp hu with rfl | hus
              · exact hK_inv.b_mem
              · exact hK_inv.keep_sub u (hseen_keep u hus)
  have hfold : ∀ (l seen : List α) (st : Bool × List α × List α),
      (∀ u ∈ l, u ∈ B) → (∀ u ∈ seen, u ∈ B) → Inv seen st →
      Inv (l.reverse ++ seen) (l.foldl (interpStep V₂ adj k') st) := by
    intro l
    induction l with
    | nil => intro seen st _ _ hinv; simpa using hinv
    | cons b t ih =>
      intro seen st hlB hseenB hinv
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (b :: seen) (interpStep V₂ adj k' st b)
        (fun u hu => hlB u (List.mem_cons_of_mem b hu))
        (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hus
          · exact hlB u List.mem_cons_self
          · exact hseenB u hus)
        (hstep seen b st hseenB (hlB b List.mem_cons_self) hinv)
  have hinit : Inv [] (false, A, []) := by
    simp only [Inv, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hA_sub, hA_nd, hA_ind, hA_gt, fun _ h => nomatch h⟩
  have hfin := hfold B [] (false, A, []) (fun _ h => h) (fun _ h => nomatch h) hinit
  unfold interpolateDisjoint
  set res := B.foldl (interpStep V₂ adj k') (false, A, [])
  by_cases hr : res.1 = true
  · simp only [Inv, hr, ↓reduceIte] at hfin ⊢
    exact hfin
  · have hrf : res.1 = false := Bool.eq_false_iff.mpr hr
    simp only [Inv, hrf, Bool.false_eq_true, ↓reduceIte] at hfin ⊢
    obtain ⟨hJ_sub, hJ_nd, hJ_ind, hJ_gt, hB_in_J⟩ := hfin
    set J := res.2.1
    have hBJ : ∀ u ∈ B, u ∈ J := fun u hu => hB_in_J u (by simp [hu])
    set extra := J.filter (fun u => !(B.any (fun b => decide (b = u))))
    have hextra_sub : ∀ u ∈ extra, u ∈ J ∧ u ∉ B := by
      intro u hu
      have h1 := List.mem_filter.mp hu
      refine ⟨h1.1, fun huB => ?_⟩
      have h2 : B.any (fun b => decide (b = u)) = true :=
        List.any_eq_true.mpr ⟨u, huB, decide_eq_true rfl⟩
      simp [h2] at h1
    have hextra_len : B.length + extra.length = J.length := by
      have hsum : extra.length + (J.filter (fun u => B.any (fun b => decide (b = u)))).length =
          J.length := length_filter_add_not J (fun u => B.any (fun b => decide (b = u)))
      have hinB_eq : (J.filter (fun u => B.any (fun b => decide (b = u)))).length = B.length := by
        have hperm :
            (J.filter (fun u => B.any (fun b => decide (b = u)))).toFinset = B.toFinset := by
          ext u
          simp only [List.mem_toFinset, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨_, b, hb, rfl⟩; exact hb
          · intro huB; exact ⟨hBJ u huB, u, huB, rfl⟩
        have hc1 := List.toFinset_card_of_nodup
          (hJ_nd.filter (fun u => B.any (fun b => decide (b = u))))
        have hc2 := List.toFinset_card_of_nodup hB_nd
        rw [← hc1, hperm, hc2]
      omega
    set K := B ++ extra.take (k' - B.length)
    have htake_le : k' - B.length ≤ extra.length := by omega
    have hK_len : K.length = k' := by
      simp only [K, List.length_append, List.length_take, min_eq_left htake_le]
      omega
    have hK_subJ : ∀ u ∈ K, u ∈ J := by
      intro u hu
      rcases List.mem_append.mp hu with huB | hue
      · exact hBJ u huB
      · exact (hextra_sub u (List.mem_of_mem_take hue)).1
    have hK_nd : K.Nodup :=
      List.nodup_append.mpr ⟨hB_nd, (hJ_nd.filter _).take, fun u huB v hve heq =>
        (hextra_sub v (List.mem_of_mem_take hve)).2 (heq ▸ huB)⟩
    refine ⟨fun u hu => hJ_sub u (hK_subJ u hu), fun _ h => h, hK_nd, hK_nd, hK_len, by omega,
      fun u hu v hv => hJ_ind u (hK_subJ u hu) v (hK_subJ v hv), fun v hv => ?_⟩
    rcases hB_dom v hv with hvB | ⟨u, huB, hadj⟩
    · exact Or.inl (List.mem_append_left _ hvB)
    · exact Or.inr ⟨u, List.mem_append_left _ huB, hadj⟩

/-! ### Distance Conflict Adjacencies and Binary Search Over `z` -/

/-- Pure-distance conflict adjacency on facility indices `i, i' ∈ ℕ` given `F`, opening times
`openTime`, and parameter `δ₀`. -/
@[expose] public def distAdj (F : List RatPoint) (openTime : List ℚ) (δ₀ : ℚ) (i i' : ℕ) : Bool :=
  decide (i ≠ i') &&
    decide (ratSqDist (F.getD i []) (F.getD i' []) ≤
      δ₀ * min (openTime.getD i 0) (openTime.getD i' 0))

/-- Disjoint-union distance conflict adjacency on `(i, b) ∈ ℕ × Bool`, using `t₁` for `b = false`
and `t₂` for `b = true`. -/
@[expose] public def disjointDistAdj (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (u v : ℕ × Bool) : Bool :=
  let tu := if u.2 then t₂.getD u.1 0 else t₁.getD u.1 0
  let tv := if v.2 then t₂.getD v.1 0 else t₁.getD v.1 0
  decide (u ≠ v) && decide (ratSqDist (F.getD u.1 []) (F.getD v.1 []) ≤ δ₀ * min tu tv)

/-- `distAdj` is irreflexive. -/
public theorem distAdj_irrefl (F : List RatPoint) (t : List ℚ) (δ₀ : ℚ) (i : ℕ) :
    distAdj F t δ₀ i i = false := by
  simp [distAdj]

/-- `distAdj` is symmetric. -/
public theorem distAdj_sym (F : List RatPoint) (t : List ℚ) (δ₀ : ℚ) (i i' : ℕ) :
    distAdj F t δ₀ i i' = distAdj F t δ₀ i' i := by
  unfold distAdj
  by_cases h : i = i'
  · subst h; simp
  · simp only [decide_eq_true h, decide_eq_true (Ne.symm h), Bool.true_and,
      ratSqDist_comm (F.getD i []), min_comm (t.getD i 0)]

/-- `disjointDistAdj` is irreflexive. -/
public theorem disjointDistAdj_irrefl (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (u : ℕ × Bool) : disjointDistAdj F t₁ t₂ δ₀ u u = false := by
  simp [disjointDistAdj]

/-- `disjointDistAdj` is symmetric. -/
public theorem disjointDistAdj_sym (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (u v : ℕ × Bool) : disjointDistAdj F t₁ t₂ δ₀ u v = disjointDistAdj F t₁ t₂ δ₀ v u := by
  unfold disjointDistAdj
  by_cases h : u = v
  · subst h; simp
  · simp only [decide_eq_true h, decide_eq_true (Ne.symm h), Bool.true_and,
      ratSqDist_comm (F.getD u.1 []), min_comm (if u.2 then t₂.getD u.1 0 else t₁.getD u.1 0)]

/-- Number of centers opened by Phase 1 + greedy MIS at opening cost `z`. -/
@[expose] public def runJVCount (costs : List (List ℚ)) (F : List RatPoint) (δ₀ z : ℚ) : ℕ :=
  let st := jvDualGrowth costs F.length z
  let O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
  (greedyMIS O (distAdj F st.openTime δ₀)).length

/-- One bisection step maintaining `k' ≤ runJVCount z₁` and `runJVCount z₂ ≤ k'`. -/
@[expose] public def bisectStep (costs : List (List ℚ)) (F : List RatPoint) (δ₀ : ℚ) (k' : ℕ)
    (p : ℚ × ℚ) : ℚ × ℚ :=
  let zMid := (p.1 + p.2) / 2
  if k' ≤ runJVCount costs F δ₀ zMid then (zMid, p.2) else (p.1, zMid)

/-- Binary search over opening cost `z ∈ [zLo, zHi]` for `nBisect` iterations. -/
@[expose] public def binarySearchLambda (costs : List (List ℚ)) (F : List RatPoint) (δ₀ : ℚ)
    (k' : ℕ) (zLo zHi : ℚ) (nBisect : ℕ) : ℚ × ℚ :=
  (bisectStep costs F δ₀ k')^[nBisect] (zLo, zHi)

/-- Exact interval, denominator, and bracketing invariants at every step `r` of
`binarySearchLambda`, used both for correctness and for Turing-machine bit-length bounds. -/
public theorem binarySearchLambda_bounds (costs : List (List ℚ)) (F : List RatPoint) (δ₀ : ℚ)
    (k' : ℕ) (zLo zHi : ℚ) (D_end : ℕ) (hlo_le : zLo ≤ zHi)
    (hlo_den : zLo.den ∣ D_end) (hhi_den : zHi.den ∣ D_end)
    (hlo_cnt : k' ≤ runJVCount costs F δ₀ zLo) (hhi_cnt : runJVCount costs F δ₀ zHi ≤ k')
    (r : ℕ) :
    let p := (bisectStep costs F δ₀ k')^[r] (zLo, zHi)
    zLo ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ zHi ∧
    p.2 - p.1 = (zHi - zLo) / ((2 : ℚ) ^ r) ∧
    p.1.den ∣ D_end * 2 ^ r ∧ p.2.den ∣ D_end * 2 ^ r ∧
    k' ≤ runJVCount costs F δ₀ p.1 ∧ runJVCount costs F δ₀ p.2 ≤ k' := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, mul_one]
    exact ⟨le_rfl, hlo_le, le_rfl, (div_one _).symm, hlo_den, hhi_den, hlo_cnt, hhi_cnt⟩
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3, hdiff, hd1, hd2, hc1, hc2⟩ := ih
    set p := (bisectStep costs F δ₀ k')^[r] (zLo, zHi)
    set zMid := (p.1 + p.2) / 2
    have hmid_den : zMid.den ∣ D_end * 2 ^ (r + 1) := by
      have hadd := rat_den_add_dvd hd1 hd2
      have hdiv := rat_den_div_nat_dvd hadd (by decide : (2 : ℕ) ≠ 0)
      simpa [zMid, pow_succ, mul_assoc] using hdiv
    have hpow2_dvd : D_end * 2 ^ r ∣ D_end * 2 ^ (r + 1) := by
      rw [pow_succ, ← mul_assoc]; exact Nat.dvd_mul_right _ _
    have hmid_diff1 : p.2 - zMid = (zHi - zLo) / ((2 : ℚ) ^ (r + 1)) := by
      dsimp only [zMid]; rw [pow_succ, ← div_div, ← hdiff]; ring
    have hmid_diff2 : zMid - p.1 = (zHi - zLo) / ((2 : ℚ) ^ (r + 1)) := by
      dsimp only [zMid]; rw [pow_succ, ← div_div, ← hdiff]; ring
    have hstep_eq : bisectStep costs F δ₀ k' p =
        if k' ≤ runJVCount costs F δ₀ zMid then (zMid, p.2) else (p.1, zMid) := rfl
    rw [hstep_eq]
    by_cases hcmp : k' ≤ runJVCount costs F δ₀ zMid
    · simp only [hcmp, ↓reduceIte]
      exact ⟨by dsimp [zMid]; linarith, by dsimp [zMid]; linarith, h3, hmid_diff1,
        hmid_den, hd2.trans hpow2_dvd, trivial, hc2⟩
    · simp only [hcmp, ↓reduceIte]
      exact ⟨h1, by dsimp [zMid]; linarith, by dsimp [zMid]; linarith, hmid_diff2,
        hd1.trans hpow2_dvd, hmid_den, hc1, by omega⟩

/-- Match characterization of `repairStep`. -/
public theorem repairStep_eq_match {α : Type*} [DecidableEq α] (V₂ : List α)
    (adj : α → α → Bool) (b : α) (K : List α) :
    repairStep V₂ adj b K =
      match V₂.find? (fun v => !(K.any (fun u => decide (u = v) || adj v u))) with
      | none => K
      | some e =>
        match K.find? (fun u => adj u b) with
        | none => K
        | some a => e :: K.filter (fun u => decide (u ≠ a)) := rfl

private theorem length_filter_ne_lt_of_mem {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∈ l) : (l.filter (fun u => decide (u ≠ a))).length < l.length := by
  induction l with
  | nil => cases ha
  | cons x t ih =>
    rcases List.mem_cons.mp ha with rfl | ht
    · simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    · have hlt := ih ht
      simp only [List.filter_cons, List.length_cons]
      split_ifs
      · simp only [List.length_cons]; omega
      · omega

/-- Unconditional size and element-membership bounds for `repairStep`. -/
public theorem repairStep_length_le_and_mem {α : Type*} [DecidableEq α] (V₂ : List α)
    (adj : α → α → Bool) (b : α) (K : List α) :
    (repairStep V₂ adj b K).length ≤ K.length ∧
      ∀ u ∈ repairStep V₂ adj b K, u ∈ K ∨ u ∈ V₂ := by
  unfold repairStep
  cases hfe : V₂.find? (fun v => !(K.any (fun u => decide (u = v) || adj v u))) with
  | none => exact ⟨le_rfl, fun _ hu => Or.inl hu⟩
  | some e =>
    have heV₂ : e ∈ V₂ := List.mem_of_find?_eq_some hfe
    cases hfa : K.find? (fun u => adj u b) with
    | none => exact ⟨le_rfl, fun _ hu => Or.inl hu⟩
    | some a =>
      have haK : a ∈ K := List.mem_of_find?_eq_some hfa
      have hlt := length_filter_ne_lt_of_mem haK
      refine ⟨by simp; omega, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Or.inr heV₂
      · exact Or.inl (List.mem_filter.mp hu').1

/-- Branching characterization of `interpStep`. -/
public theorem interpStep_eq_ite {α : Type*} [DecidableEq α] (V₂ : List α) (adj : α → α → Bool)
    (k' : ℕ) (st : Bool × List α × List α) (b : α) :
    interpStep V₂ adj k' st b =
      if st.1 then st
      else
        let J := st.2.1
        if J.any (fun u => decide (u = b)) then (false, J, [])
        else
          let keep := J.filter (fun u => !adj u b)
          let rem := J.filter (fun u => adj u b)
          if k' ≤ keep.length then (false, b :: keep, [])
          else
            let need := k' - keep.length
            let K₀ := b :: (keep ++ rem.take need)
            let K := (repairStep V₂ adj b)^[k'] K₀
            if !(V₂.any (fun v => !(K.any (fun u => decide (u = v) || adj v u)))) then
              (true, K, K.filter (fun u => decide (u ≠ b)))
            else (false, K, []) := rfl

/-- Characterization of `distAdj ... = true`. -/
public theorem distAdj_eq_true_iff (F : List RatPoint) (openTime : List ℚ) (δ₀ : ℚ) (i i' : ℕ) :
    distAdj F openTime δ₀ i i' = true ↔
      i ≠ i' ∧
      ratSqDist (F.getD i []) (F.getD i' []) ≤
        δ₀ * min (openTime.getD i 0) (openTime.getD i' 0) := by
  unfold distAdj
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Characterization of `distAdj ... = false` for distinct indices. -/
public theorem distAdj_eq_false_gt {F : List RatPoint} {openTime : List ℚ} {δ₀ : ℚ} {i i' : ℕ}
    (hne : i ≠ i') (h : distAdj F openTime δ₀ i i' = false) :
    δ₀ * min (openTime.getD i 0) (openTime.getD i' 0) <
      ratSqDist (F.getD i []) (F.getD i' []) := by
  unfold distAdj at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact h.resolve_left (not_not.mpr hne)

/-- Characterization of `disjointDistAdj ... = true`. -/
public theorem disjointDistAdj_eq_true_iff (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (u v : ℕ × Bool) :
    disjointDistAdj F t₁ t₂ δ₀ u v = true ↔
      u ≠ v ∧
      ratSqDist (F.getD u.1 []) (F.getD v.1 []) ≤
        δ₀ * min (if u.2 then t₂.getD u.1 0 else t₁.getD u.1 0)
                 (if v.2 then t₂.getD v.1 0 else t₁.getD v.1 0) := by
  unfold disjointDistAdj
  simp only [Bool.and_eq_true, decide_eq_true_eq]

/-- Characterization of `disjointDistAdj ... = false` for distinct vertices. -/
public theorem disjointDistAdj_eq_false_gt {F : List RatPoint} {t₁ t₂ : List ℚ} {δ₀ : ℚ}
    {u v : ℕ × Bool} (hne : u ≠ v) (h : disjointDistAdj F t₁ t₂ δ₀ u v = false) :
    δ₀ * min (if u.2 then t₂.getD u.1 0 else t₁.getD u.1 0)
             (if v.2 then t₂.getD v.1 0 else t₁.getD v.1 0) <
      ratSqDist (F.getD u.1 []) (F.getD v.1 []) := by
  unfold disjointDistAdj at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_le] at h
  exact h.resolve_left (not_not.mpr hne)

/-- On the `false` copy, `disjointDistAdj` restricts to `distAdj` with opening times `t₁`. -/
public theorem disjointDistAdj_false_false (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (i i' : ℕ) :
    disjointDistAdj F t₁ t₂ δ₀ (i, false) (i', false) = distAdj F t₁ δ₀ i i' := by
  simp [disjointDistAdj, distAdj]

/-- On the `true` copy, `disjointDistAdj` restricts to `distAdj` with opening times `t₂`. -/
public theorem disjointDistAdj_true_true (F : List RatPoint) (t₁ t₂ : List ℚ) (δ₀ : ℚ)
    (i i' : ℕ) :
    disjointDistAdj F t₁ t₂ δ₀ (i, true) (i', true) = distAdj F t₂ δ₀ i i' := by
  simp [disjointDistAdj, distAdj]

/-- Characterization of `runJVCount` in terms of `jvDualGrowth` and `greedyMIS`. -/
public theorem runJVCount_eq (costs : List (List ℚ)) (F : List RatPoint) (δ₀ z : ℚ) :
    runJVCount costs F δ₀ z =
      let st := jvDualGrowth costs F.length z
      let O := (List.range F.length).filter (fun i => st.isOpen.getD i false)
      (greedyMIS O (distAdj F st.openTime δ₀)).length := rfl

/-- Characterization of one `bisectStep` update. -/
public theorem bisectStep_eq (costs : List (List ℚ)) (F : List RatPoint) (δ₀ : ℚ) (k' : ℕ)
    (p : ℚ × ℚ) :
    bisectStep costs F δ₀ k' p =
      let zMid := (p.1 + p.2) / 2
      if k' ≤ runJVCount costs F δ₀ zMid then (zMid, p.2) else (p.1, zMid) := rfl

/-- Iteration characterization of `binarySearchLambda`. -/
public theorem binarySearchLambda_eq_iterate (costs : List (List ℚ)) (F : List RatPoint) (δ₀ : ℚ)
    (k' : ℕ) (zLo zHi : ℚ) (nBisect : ℕ) :
    binarySearchLambda costs F δ₀ k' zLo zHi nBisect =
      (bisectStep costs F δ₀ k')^[nBisect] (zLo, zHi) := rfl

end Papers.arxiv_2107_07358
