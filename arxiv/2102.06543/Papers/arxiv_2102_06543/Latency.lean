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

public import Papers.arxiv_2102_06543.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Latency Pairs and Algorithm 2 (`Latency-lists`)

This module formalizes Section 4 (`sec:latencies`) of Frédéric Simard, Clémence Magnien, and
Matthieu Latapy, *"Computing Betweenness Centrality in Link Streams"* (`arXiv:2102.06543`):

## Main definitions

* `LinkStream.IsLatencyPair`: `(s, a) ∈ T × T` is a latency pair from `u` to `w` iff `(s, u) ⟶
  (a, w)` and `ℓ((s, u), (a, w)) = a - s`.
* `LinkStream.latencyList`: the finite componentwise-ordered list of all event-time latency pairs
  from `u` to `w` (`main.tex:429`).
* `LinkStream.latencyStep`, `LinkStream.latencyListsAlgo`: faithful formalization of Algorithm 2
  (`algo:latency-lists`, `main.tex:435-459`).

## Main results

* `LinkStream.isLatencyPair_self_iff`: `(t, t)` is a latency pair iff `t ∈ T` and `u, w` are
  connected in `G_t` (`main.tex:421`).
* `LinkStream.isLatencyPair_not_ssubset` and `LinkStream.isLatencyPair_strict_order`: distinct
  latency pairs are never nested and are strictly componentwise ordered (`main.tex:425-427`).
* `LinkStream.isLatencyPair_eventTimes_of_ne`: every non-instantaneous latency pair `(s, a)` has
  `s, a ∈ 𝒯` (`main.tex:423-425`).
* `LinkStream.latencyListsAlgo_eq_latencyList` (Theorem 2, `main.tex:461-476`): Algorithm 2
  computes the ordered latency lists from `u` to every `w ∈ V`.
-/

public section

namespace Papers.arxiv_2102_06543

namespace LinkStream

variable {V : Type*} [Fintype V]

/-! ### Latency pairs and structural properties (`main.tex:415-430`) -/

/-- `(s, a) ∈ T × T` is a latency pair from `u` to `w` in `L` (`main.tex:415-417`): `(s, u) ⟶
(a, w)` and the latency from `(s, u)` to `(a, w)` equals `a - s`. -/
@[expose]
public def IsLatencyPair (L : LinkStream V) (u w : V) (s a : ℝ) : Prop :=
  s ∈ L.timeDomain ∧ a ∈ L.timeDomain ∧ L.Reachable s u a w ∧ L.latency s u a w = a - s

/-- Every latency pair satisfies `s ≤ a`. -/
public theorem IsLatencyPair.le {L : LinkStream V} {u w : V} {s a : ℝ}
    (h : L.IsLatencyPair u w s a) : s ≤ a :=
  h.2.2.1.le

/-- Instantaneous latency pairs (`main.tex:421`): `(t, t)` is a latency pair from `u` to `w` iff
`t ∈ T` and `u` and `w` are connected in `G_t`. -/
public theorem isLatencyPair_self_iff (L : LinkStream V) (u w : V) (t : ℝ) :
    L.IsLatencyPair u w t t ↔ t ∈ L.timeDomain ∧ (L.snapshot t).Reachable u w := by
  constructor
  · rintro ⟨ht, _, hr, _⟩
    exact ⟨ht, L.reachable_self_iff.mp hr⟩
  · rintro ⟨ht, hr⟩
    have htr : L.Reachable t u t w := L.reachable_self_iff.mpr hr
    refine ⟨ht, ht, htr, le_antisymm ?_ ?_⟩
    · simpa using L.latency_le_sub htr
    · simpa using L.latency_nonneg htr

/-- Non-nesting of latency pairs (`main.tex:425`): no latency pair `[s', a']` is strictly contained
in another latency pair `[s, a]`. -/
public theorem isLatencyPair_not_ssubset {L : LinkStream V} {u w : V} {s a s' a' : ℝ}
    (h : L.IsLatencyPair u w s a) (h' : L.IsLatencyPair u w s' a')
    (hs : s ≤ s') (ha : a' ≤ a) : s = s' ∧ a = a' := by
  have hle : L.latency s u a w ≤ L.latency s' u a' w := L.latency_anti h'.2.2.1 hs ha
  rw [h.2.2.2, h'.2.2.2] at hle
  exact ⟨by linarith, by linarith⟩

/-- Strict componentwise order of distinct latency pairs (`main.tex:427`): any two distinct latency
pairs satisfy `(s < s' ∧ a < a') ∨ (s' < s ∧ a' < a)`. -/
public theorem isLatencyPair_strict_order {L : LinkStream V} {u w : V} {s a s' a' : ℝ}
    (h : L.IsLatencyPair u w s a) (h' : L.IsLatencyPair u w s' a')
    (hne : (s, a) ≠ (s', a')) : (s < s' ∧ a < a') ∨ (s' < s ∧ a' < a) := by
  rcases lt_trichotomy s s' with hlt | rfl | hgt
  · left
    refine ⟨hlt, ?_⟩
    by_contra hle; push Not at hle
    exact absurd (isLatencyPair_not_ssubset h h' (le_of_lt hlt) hle).1 (ne_of_lt hlt)
  · rcases lt_trichotomy a a' with hlt | rfl | hgt
    · exact absurd (isLatencyPair_not_ssubset h' h le_rfl (le_of_lt hlt)).2 (ne_of_gt hlt)
    · exact absurd rfl hne
    · exact absurd (isLatencyPair_not_ssubset h h' le_rfl (le_of_lt hgt)).2 (ne_of_gt hgt)
  · right
    refine ⟨hgt, ?_⟩
    by_contra hle; push Not at hle
    exact absurd (isLatencyPair_not_ssubset h' h (le_of_lt hgt) hle).1 (ne_of_lt hgt)

/-- Every non-instantaneous latency pair `(s, a)` (`s ≠ a`) has both endpoints in `L.eventTimes`
(`main.tex:423-425`). -/
public theorem isLatencyPair_eventTimes_of_ne {L : LinkStream V} {u w : V} {s a : ℝ}
    (h : L.IsLatencyPair u w s a) (hne : s ≠ a) :
    s ∈ L.eventTimes ∧ a ∈ L.eventTimes := by
  have hlt : s < a := lt_of_le_of_ne h.le hne
  obtain ⟨p, hp, hpdur⟩ := L.exists_fastestPath h.2.2.1
  obtain ⟨q, hq, hqle, hq0 | ⟨hqne, hqs, hqa, _⟩⟩ := L.exists_tightened_path hp
  · have h1 := L.latency_le_duration hq
    rw [h.2.2.2, hq0] at h1
    linarith
  · have hqge : a - s ≤ q.duration := h.2.2.2 ▸ L.latency_le_duration hq
    have hlen : 0 < q.steps.length := List.length_pos_of_ne_nil hqne
    have hs_le : s ≤ q.startTime hqne := by
      simpa [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using (hq.2.2.2.2.1 0 hlen).1
    have ha_ge : q.arrivalTime hqne ≤ a := by
      simpa [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
        (hq.2.2.2.2.1 (q.steps.length - 1) (by omega)).2
    rw [q.duration_eq_sub hqne] at hqge
    have hs_eq : s = q.startTime hqne := by linarith
    have ha_eq : a = q.arrivalTime hqne := by linarith
    exact ⟨hs_eq ▸ hqs, ha_eq ▸ hqa⟩

/-- Reachability characterization of latency pairs: `(s, a) ∈ T × T` is a latency pair from `u` to
`w` iff `(s, u) ⟶ (a, w)` and no strictly smaller subinterval `[s', a'] ⊂neq [s, a]` admits a
path from `(s', u)` to `(a', w)`. -/
public theorem isLatencyPair_iff_minimal_window (L : LinkStream V) (u w : V) (s a : ℝ) :
    L.IsLatencyPair u w s a ↔
      s ∈ L.timeDomain ∧ a ∈ L.timeDomain ∧ L.Reachable s u a w ∧
      (∀ s' a', s ≤ s' → a' ≤ a → L.Reachable s' u a' w → s' = s ∧ a' = a) := by
  constructor
  · rintro ⟨hs, ha, hr, hlat⟩
    refine ⟨hs, ha, hr, fun s' a' hss haa hr' ↦ ?_⟩
    have h1 : L.latency s u a w ≤ L.latency s' u a' w := L.latency_anti hr' hss haa
    have h2 : L.latency s' u a' w ≤ a' - s' := L.latency_le_sub hr'
    rw [hlat] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hs, ha, hr, hmin⟩
    refine ⟨hs, ha, hr, le_antisymm (L.latency_le_sub hr) ?_⟩
    obtain ⟨p, hp, hdur⟩ := L.exists_fastestPath hr
    rw [← hdur]
    by_cases hnil : p.steps = []
    · have huw : u = w := by
        have := hp.2.2.1
        rw [p.last_of_steps_nil hnil, hp.2.1] at this
        exact this
      subst huw
      have hss := hmin a a hr.le le_rfl (reachable_refl le_rfl u)
      rw [TemporalSeq.duration_of_steps_nil hnil, hss.1, sub_self]
    · have hlen : 0 < p.steps.length := List.length_pos_of_ne_nil hnil
      have hs_le : s ≤ p.startTime hnil := by
        simpa [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero] using
          (hp.2.2.2.2.1 0 hlen).1
      have ha_ge : p.arrivalTime hnil ≤ a := by
        simpa [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem] using
          (hp.2.2.2.2.1 (p.steps.length - 1) (by omega)).2
      have hst_le : p.startTime hnil ≤ p.arrivalTime hnil := by
        have := hp.duration_nonneg; rw [p.duration_eq_sub hnil] at this; linarith
      have hp_tight : L.IsPath (p.startTime hnil) u (p.arrivalTime hnil) w p := by
        refine ⟨hst_le, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun r hr' ↦ ⟨?_, ?_⟩, hp.2.2.2.2.2⟩
        · have h0 : (p.steps[0]'hlen).1 = p.startTime hnil := by
            simp [TemporalSeq.startTime_eq_head, List.head_eq_getElem_zero]
          rw [← h0]; exact hp.2.2.2.2.2 0 r hlen hr' (Nat.zero_le _)
        · have hl : (p.steps[p.steps.length - 1]'(by omega)).1 = p.arrivalTime hnil := by
            simp [TemporalSeq.arrivalTime_eq_getLast, List.getLast_eq_getElem]
          rw [← hl]; exact hp.2.2.2.2.2 r (p.steps.length - 1) hr' (by omega) (by omega)
      have ⟨hs_eq, ha_eq⟩ := hmin (p.startTime hnil) (p.arrivalTime hnil) hs_le ha_ge ⟨p, hp_tight⟩
      rw [p.duration_eq_sub hnil, hs_eq, ha_eq]

/-- Lexicographic order on `ℝ × ℝ` used to sort latency lists. -/
private def pairLe (p q : ℝ × ℝ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

private theorem pairLe_refl : ∀ p, pairLe p p := fun _ ↦ Or.inr ⟨rfl, le_rfl⟩

private theorem pairLe_trans : ∀ p q r, pairLe p q → pairLe q r → pairLe p r := by
  intro p q r hpq hqr
  rcases hpq with h1 | ⟨e1, h2⟩ <;> rcases hqr with h3 | ⟨e2, h4⟩
  · exact Or.inl (h1.trans h3)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h3)
  · exact Or.inr ⟨e1.trans e2, h2.trans h4⟩

private theorem pairLe_antisymm : ∀ p q, pairLe p q → pairLe q p → p = q := by
  intro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq hqp
  rcases hpq with h1 | ⟨e1, h2⟩ <;> rcases hqp with h3 | ⟨e2, h4⟩
  · exact absurd (h1.trans h3) (lt_irrefl _)
  · exact absurd (e2 ▸ h1) (lt_irrefl _)
  · exact absurd (e1 ▸ h3) (lt_irrefl _)
  · exact Prod.ext e1 (le_antisymm h2 h4)

private theorem pairLe_total : ∀ p q, pairLe p q ∨ pairLe q p := by
  intro p q
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨heq, h2⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, h2⟩)
  · exact Or.inr (Or.inl hgt)

private local instance instTransPairLe : IsTrans (ℝ × ℝ) pairLe := ⟨pairLe_trans⟩
private local instance instAntisymmPairLe : Std.Antisymm pairLe := ⟨pairLe_antisymm⟩
private local instance instTotalPairLe : Std.Total pairLe := ⟨pairLe_total⟩

/-- The finite componentwise-ordered latency list from `u` to `w`: all latency pairs `(s, a)` from
`u` to `w` with `s, a ∈ 𝒯` (`main.tex:429`). -/
public noncomputable def latencyList (L : LinkStream V) (u w : V) : List (ℝ × ℝ) :=
  let _ : DecidableRel pairLe := Classical.decRel _
  let _ : DecidablePred fun sa : ℝ × ℝ ↦ L.IsLatencyPair u w sa.1 sa.2 := Classical.decPred _
  ((L.eventTimes ×ˢ L.eventTimes).filter fun sa ↦ L.IsLatencyPair u w sa.1 sa.2).sort pairLe

/-- Membership characterization of `L.latencyList u w`. -/
public theorem mem_latencyList_iff (L : LinkStream V) (u w : V) (sa : ℝ × ℝ) :
    sa ∈ L.latencyList u w ↔
      sa.1 ∈ L.eventTimes ∧ sa.2 ∈ L.eventTimes ∧ L.IsLatencyPair u w sa.1 sa.2 := by
  classical
  simp [latencyList, Finset.mem_sort, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- `L.latencyList u w` is strictly componentwise increasing in both coordinates. -/
public theorem latencyList_pairwise_strict (L : LinkStream V) (u w : V) :
    (L.latencyList u w).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 < q.2 := by
  classical
  have hle := Finset.pairwise_sort
    ((L.eventTimes ×ˢ L.eventTimes).filter fun sa ↦ L.IsLatencyPair u w sa.1 sa.2) pairLe
  have hnd := Finset.sort_nodup
    ((L.eventTimes ×ˢ L.eventTimes).filter fun sa ↦ L.IsLatencyPair u w sa.1 sa.2) pairLe
  refine List.pairwise_iff_getElem.mpr fun r₁ r₂ h₁ h₂ hlt ↦ ?_
  have hp1 := ((L.mem_latencyList_iff u w _).mp (List.getElem_mem h₁)).2.2
  have hp2 := ((L.mem_latencyList_iff u w _).mp (List.getElem_mem h₂)).2.2
  have hne : (L.latencyList u w)[r₁]'h₁ ≠ (L.latencyList u w)[r₂]'h₂ :=
    (List.pairwise_iff_getElem.mp hnd) r₁ r₂ h₁ h₂ hlt
  have hple : pairLe ((L.latencyList u w)[r₁]'h₁) ((L.latencyList u w)[r₂]'h₂) :=
    (List.pairwise_iff_getElem.mp hle) r₁ r₂ h₁ h₂ hlt
  rcases isLatencyPair_strict_order hp1 hp2 hne with hord | hord
  · exact hord
  · rcases hple with h1 | ⟨e1, _⟩ <;> linarith

/-! ### Algorithm 2 (`algo:latency-lists`, `main.tex:435-459`) and Theorem 2 -/

/-- One event-time iteration of Algorithm 2 (`main.tex:440-453`): append `(t, t)` to `LL[u]`, then
for each connected component `C` of `G_t` find the maximal latest start time `s` and its attaining
subset `X ⊆ C`, and append `(s, t)` to `LL[w]` for all `w ∈ C \ X`. -/
public noncomputable def latencyStep (L : LinkStream V) (u : V)
    (LL : V → List (ℝ × ℝ)) (t : ℝ) : V → List (ℝ × ℝ) :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  let _ : DecidableRel (L.snapshot t).Reachable := Classical.decRel _
  let LL1 := Function.update LL u (LL u ++ [(t, t)])
  fun w ↦
    let C : Finset V := Finset.univ.filter fun z ↦ (L.snapshot t).Reachable w z
    let nonEmpty : Finset V := C.filter fun z ↦ LL1 z ≠ []
    if hne : nonEmpty.Nonempty then
      let starts : Finset ℝ := nonEmpty.image fun z ↦
        match (LL1 z).getLast? with
        | some p => p.1
        | none => t
      let s := starts.max' (hne.image _)
      let X : Finset V := nonEmpty.filter fun z ↦ (LL1 z).getLast?.map Prod.fst = some s
      if w ∈ X then LL1 w else LL1 w ++ [(s, t)]
    else
      LL1 w

/-- Algorithm 2 (`algo:latency-lists`, `main.tex:435-459`): compute the ordered latency list from
`u` to every `w ∈ V`. -/
public noncomputable def latencyListsAlgo (L : LinkStream V) (u : V) :
    V → List (ℝ × ℝ) :=
  let _ : DecidableRel (· ≤ · : ℝ → ℝ → Prop) := Classical.decRel _
  (L.eventTimes.sort (· ≤ ·)).foldl (L.latencyStep u) (fun _ ↦ [])

/-- Helper: if `e ∈ L.eventTimes` is an event time, no edge exists strictly before the minimum
event time. -/
private theorem not_adj_of_lt_all_eventTimes (L : LinkStream V) {τ : ℝ}
    (hlt : ∀ e ∈ L.eventTimes, τ < e) (x y : V) : ¬ (L.snapshot τ).Adj x y := by
  intro hadj
  rcases (L.snapshot_adj_iff τ x y).mp hadj with ⟨I, hI, hlo, _⟩
  have hmem : I.lo ∈ L.eventTimes := (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
  linarith [hlt I.lo hmem]

/-- Helper: any path `p` from `(i, u)` to `(t, w)` (`t ∈ L.eventTimes`) decomposes into a prefix
ending strictly before `t` (at some vertex `z` in `w`'s connected component of `G_t`) and a suffix
at time `t`. -/
private theorem reachable_decomp_at_event (L : LinkStream V) {i t : ℝ}
    {u w : V} (hr : L.Reachable i u t w) :
    (L.snapshot t).Reachable u w ∨
    ∃ z : V, (L.snapshot t).Reachable z w ∧
      ∃ e ∈ L.eventTimes, e < t ∧ i ≤ e ∧ L.Reachable i u e z := by
  classical
  obtain ⟨p, hp⟩ := hr
  let S : Finset (Fin p.steps.length) := Finset.univ.filter fun r ↦ (p.steps[r]).1 < t
  let l : ℕ := if hS : S.Nonempty then (S.max' hS).val + 1 else 0
  have hl_le : l ≤ p.steps.length := by
    dsimp [l]; split_ifs with hS
    · exact Nat.succ_le_of_lt (S.max' hS).isLt
    · exact Nat.zero_le _
  have hsuf : ∀ (m : ℕ) (hm : m < p.steps.length), l ≤ m → (p.steps[m]'hm).1 = t := by
    intro m hm hlm
    have hle := (hp.2.2.2.2.1 m hm).2
    apply le_antisymm hle
    by_contra hlt; push Not at hlt
    have hmem : (⟨m, hm⟩ : Fin p.steps.length) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hSne : S.Nonempty := ⟨⟨m, hm⟩, hmem⟩
    have hle_max := Finset.le_max' S ⟨m, hm⟩ hmem
    dsimp [l] at hlm; simp only [hSne, ↓reduceDIte] at hlm
    exact not_lt_of_ge hle_max (Nat.lt_of_succ_le hlm)
  have hdrop_path : L.IsPath t (p.vertex l) t w (p.drop l) := by
    refine hp.drop hl_le le_rfl fun m hm hlm ↦ le_of_eq (hsuf m hm hlm).symm
  have hcomp : (L.snapshot t).Reachable (p.vertex l) w :=
    L.reachable_self_iff.mp ⟨p.drop l, hdrop_path⟩
  by_cases hl0 : l = 0
  · left
    have hv0 : p.vertex 0 = u := p.vertex_zero.trans hp.2.1
    simpa [hl0, hv0] using hcomp
  · have hpos : 0 < l := Nat.pos_of_ne_zero hl0
    have hpre_lt : ∀ (m : ℕ) (hm : m < p.steps.length), m < l → (p.steps[m]'hm).1 < t := by
      intro m hm hml
      dsimp [l] at hml; split_ifs at hml with hS
      · exact lt_of_le_of_lt
          (hp.2.2.2.2.2 m (S.max' hS).val hm (S.max' hS).isLt (Nat.le_of_lt_succ hml))
          (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      · omega
    -- Check if there is an event time `< t` that is `≥ i`.
    let below := L.eventTimes.filter fun e ↦ e < t
    have hbne : below.Nonempty := by
      have h0 := (L.snapshot_adj_iff _ _ _).mp (hp.2.2.2.1 0 (by omega))
      rcases h0 with ⟨I, hI, hlo, _⟩
      have hlo_mem : I.lo ∈ L.eventTimes :=
        (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
      exact ⟨I.lo, Finset.mem_filter.mpr ⟨hlo_mem, lt_of_le_of_lt hlo (hpre_lt 0 (by omega) hpos)⟩⟩
    let e := below.max' hbne
    have he_mem : e ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).1
    have he_lt : e < t := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2
    have hno : ∀ x ∈ L.eventTimes, ¬ (e < x ∧ x < t) := by
      intro x hx ⟨h1, h2⟩
      exact not_le_of_gt h1 (Finset.le_max' below x (Finset.mem_filter.mpr ⟨hx, h2⟩))
    by_cases hie : i ≤ e
    · right
      -- Shift all steps in `]e, t[` of `p.take l` down to `e`!
      have htake_t : L.IsPath i u t (p.vertex l) (p.take l) :=
        hp.take hl_le hp.1 fun m hm hml ↦ le_of_lt (hpre_lt m hm hml)
      have hsh : L.IsPath i u t (p.vertex l) (shiftDownInIoo (p.take l) e t) :=
        htake_t.shiftDownInIoo hie hno
      have hsh_le_e : L.IsPath i u e (p.vertex l) (shiftDownInIoo (p.take l) e t) := by
        refine ⟨hie, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, fun m hm ↦ ⟨(hsh.2.2.2.2.1 m hm).1, ?_⟩,
          hsh.2.2.2.2.2⟩
        have hm' : m < (p.take l).steps.length := by simpa [shiftDownInIoo] using hm
        have hml : m < l := by simp [TemporalSeq.take_steps] at hm'; omega
        have hmp : m < p.steps.length := lt_of_lt_of_le hml hl_le
        have hlt_t : ((p.take l).steps[m]'hm').1 < t := by
          simpa [TemporalSeq.take_steps] using hpre_lt m hmp hml
        simp only [shiftDownInIoo, List.getElem_map]
        split_ifs with hcond
        · exact le_rfl
        · by_contra hgt; push Not at hgt
          exact hcond ⟨hgt, hlt_t⟩
      exact ⟨p.vertex l, hcomp, e, he_mem, he_lt, hie, ⟨_, hsh_le_e⟩⟩
    · -- `e < i`: all steps of `p.take l` lie in `]e, t[`, hence in `G^+_e ≤ G_t`!
      left
      push Not at hie
      have htake_t : L.IsPath i u t (p.vertex l) (p.take l) :=
        hp.take hl_le hp.1 fun m hm hml ↦ le_of_lt (hpre_lt m hm hml)
      have hsh := htake_t.shiftUpInIoo he_lt le_rfl hno
      have hsh_at_t : L.IsPath t u t (p.vertex l) (shiftUpInIoo (p.take l) e t) := by
        refine ⟨le_rfl, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, fun m hm ↦ ⟨?_, (hsh.2.2.2.2.1 m hm).2⟩,
          hsh.2.2.2.2.2⟩
        have hm' : m < (p.take l).steps.length := by simpa [shiftUpInIoo] using hm
        have hml : m < l := by simp [TemporalSeq.take_steps] at hm'; omega
        have hmp : m < p.steps.length := lt_of_lt_of_le hml hl_le
        have hlt_t : ((p.take l).steps[m]'hm').1 < t := by
          simpa [TemporalSeq.take_steps] using hpre_lt m hmp hml
        have hgt_e : e < ((p.take l).steps[m]'hm').1 :=
          lt_of_lt_of_le hie (by simpa [TemporalSeq.take_steps] using (hp.2.2.2.2.1 m hmp).1)
        simp only [shiftUpInIoo, List.getElem_map, hgt_e, hlt_t, and_self, ↓reduceIte]
        exact le_rfl
      exact (L.reachable_self_iff.mp ⟨_, hsh_at_t⟩).trans hcomp

/-- Helper: if `L.Reachable i u e w` with `e ∈ L.eventTimes` and `i ∈ L.timeDomain`, then there
exists an event-time latency pair `(s, a)` from `u` to `w` with `i ≤ s ≤ a ≤ e`. -/
private theorem exists_event_latencyPair_of_reachable (L : LinkStream V)
    {i e : ℝ} (he : e ∈ L.eventTimes) {u w : V}
    (hr : L.Reachable i u e w) :
    ∃ s a : ℝ, s ∈ L.eventTimes ∧ a ∈ L.eventTimes ∧ i ≤ s ∧ a ≤ e ∧
      L.IsLatencyPair u w s a := by
  classical
  -- Maximize `s ∈ L.eventTimes` with `i ≤ s ≤ e` and `L.Reachable s u e w`?
  -- First find an event time `s₀ ≥ i` with `L.Reachable s₀ u e w`:
  have hex_ev : ∃ s₀ ∈ L.eventTimes, i ≤ s₀ ∧ L.Reachable s₀ u e w := by
    by_cases hi_ev : i ∈ L.eventTimes
    · exact ⟨i, hi_ev, le_rfl, hr⟩
    · let above := L.eventTimes.filter fun x ↦ i < x
      have hane : above.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he,
        lt_of_le_of_ne hr.le (fun h ↦ hi_ev (h ▸ he))⟩⟩
      let t₂ := above.min' hane
      have ht₂_mem : t₂ ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.min'_mem above hane)).1
      have hi_lt_t₂ : i < t₂ := (Finset.mem_filter.mp (Finset.min'_mem above hane)).2
      have ht₂_le_e : t₂ ≤ e := Finset.min'_le above e
        (Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne hr.le (fun h ↦ hi_ev (h ▸ he))⟩)
      have hno : ∀ x ∈ L.eventTimes, ¬ (i < x ∧ x < t₂) := by
        intro x hx ⟨h1, h2⟩
        exact not_le_of_gt h2 (Finset.min'_le above x (Finset.mem_filter.mpr ⟨hx, h1⟩))
      obtain ⟨p, hp⟩ := hr
      -- If `p` has a step at `i`, `i` would be in an open interval `(t₁, t₂)` (no event at `i`),
      -- so shift all steps in `[i, t₂[` up to `t₂`!
      let below := L.eventTimes.filter fun x ↦ x < i
      have hsh_path : L.IsPath t₂ u e w
          ⟨p.head, p.steps.map fun st ↦ (if st.1 < t₂ then t₂ else st.1, st.2)⟩ := by
        let q : TemporalSeq V :=
          ⟨p.head, p.steps.map fun st ↦ (if st.1 < t₂ then t₂ else st.1, st.2)⟩
        have hv : ∀ r ≤ p.steps.length, q.vertex r = p.vertex r := by
          intro r hr'
          cases r with
          | zero => simp [q]
          | succ m =>
            have hm : m < p.steps.length := Nat.lt_of_succ_le hr'
            have hm' : m < q.steps.length := by simpa [q] using hm
            rw [TemporalSeq.vertex_succ _ hm', TemporalSeq.vertex_succ _ hm]
            simp [q]
        refine ⟨ht₂_le_e, hp.2.1, ?_, ?_, ?_, ?_⟩
        · rw [← TemporalSeq.vertex_length, show q.steps.length = p.steps.length by simp [q],
            hv _ le_rfl, p.vertex_length, hp.2.2.1]
        · intro r hr'
          have hrp : r < p.steps.length := by simpa [q] using hr'
          rw [hv r (le_of_lt hrp), hv (r + 1) (Nat.succ_le_of_lt hrp)]
          simp only [List.getElem_map]
          split_ifs with hlt
          · have hadj := (L.snapshot_adj_iff _ _ _).mp (hp.2.2.2.1 r hrp)
            have hge_i : i ≤ (p.steps[r]'hrp).1 := (hp.2.2.2.2.1 r hrp).1
            rcases hadj with ⟨I, hI, hlo, hhi⟩
            have hlo_mem : I.lo ∈ L.eventTimes :=
              (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inl rfl⟩
            have hhi_mem : I.hi ∈ L.eventTimes :=
              (L.mem_eventTimes_iff _).mpr ⟨_, I, hI, Or.inr rfl⟩
            have hhi_ge : t₂ ≤ I.hi := by
              by_contra hlt'; push Not at hlt'
              rcases lt_or_eq_of_le (hge_i.trans hhi) with h1 | h1
              · exact hno I.hi hhi_mem ⟨h1, hlt'⟩
              · exact hi_ev (h1 ▸ hhi_mem)
            exact (L.snapshot_adj_iff _ _ _).mpr ⟨I, hI, hlo.trans (le_of_lt hlt), hhi_ge⟩
          · exact hp.2.2.2.1 r hrp
        · intro r hr'
          have hrp : r < p.steps.length := by simpa [q] using hr'
          simp only [List.getElem_map]
          split_ifs with hlt
          · exact ⟨le_rfl, ht₂_le_e⟩
          · exact ⟨not_lt.mp hlt, (hp.2.2.2.2.1 r hrp).2⟩
        · intro r₁ r₂ h₁ h₂ hle
          have hr₁ : r₁ < p.steps.length := by simpa [q] using h₁
          have hr₂ : r₂ < p.steps.length := by simpa [q] using h₂
          have hm := hp.2.2.2.2.2 r₁ r₂ hr₁ hr₂ hle
          simp only [List.getElem_map]
          split_ifs with g1 g2 g2
          · exact le_rfl
          · exact not_lt.mp g2
          · linarith
          · exact hm
      exact ⟨t₂, ht₂_mem, le_of_lt hi_lt_t₂, _, hsh_path⟩
  -- Pick maximal `s ∈ L.eventTimes` with `i ≤ s ≤ e` and `L.Reachable s u e w`.
  let Sset := L.eventTimes.filter fun s ↦ i ≤ s ∧ s ≤ e ∧ L.Reachable s u e w
  have hSne : Sset.Nonempty := by
    rcases hex_ev with ⟨s₀, hs₀, his, hrs⟩
    exact ⟨s₀, Finset.mem_filter.mpr ⟨hs₀, his, hrs.le, hrs⟩⟩
  let s := Sset.max' hSne
  have hs_mem : s ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).1
  have hs_i : i ≤ s := (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).2.1
  have hs_e : s ≤ e := (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).2.2.1
  have hs_r : L.Reachable s u e w := (Finset.mem_filter.mp (Finset.max'_mem Sset hSne)).2.2.2
  -- Next pick minimal `a ∈ L.eventTimes` with `s ≤ a ≤ e` and `L.Reachable s u a w`.
  let Aset := L.eventTimes.filter fun a ↦ s ≤ a ∧ a ≤ e ∧ L.Reachable s u a w
  have hAne : Aset.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he, hs_e, le_rfl, hs_r⟩⟩
  let a := Aset.min' hAne
  have ha_mem : a ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.min'_mem Aset hAne)).1
  have ha_s : s ≤ a := (Finset.mem_filter.mp (Finset.min'_mem Aset hAne)).2.1
  have ha_e : a ≤ e := (Finset.mem_filter.mp (Finset.min'_mem Aset hAne)).2.2.1
  have ha_r : L.Reachable s u a w := (Finset.mem_filter.mp (Finset.min'_mem Aset hAne)).2.2.2
  refine ⟨s, a, hs_mem, ha_mem, hs_i, ha_e, ?_⟩
  rw [L.isLatencyPair_iff_minimal_window]
  refine ⟨L.eventTimes_subset_timeDomain hs_mem, L.eventTimes_subset_timeDomain ha_mem, ha_r,
    fun s' a' hss haa hr' ↦ ?_⟩
  -- First show `s' = s`: otherwise `s < s'`, so tightening `(s', a')` gives an event time `s₁ > s`
  -- with `L.Reachable s₁ u e w`, contradicting maximality of `s`.
  have hs'_eq : s' = s := by
    apply le_antisymm _ hss
    by_contra hgt; push Not at hgt
    have hre : L.Reachable s' u e w := hr'.mono le_rfl (haa.trans ha_e)
    by_cases hs'_ev : s' ∈ L.eventTimes
    · have hmem : s' ∈ Sset :=
        Finset.mem_filter.mpr ⟨hs'_ev, hs_i.trans hss, hr'.le.trans (haa.trans ha_e), hre⟩
      exact not_le_of_gt hgt (Finset.le_max' Sset s' hmem)
    · let above := L.eventTimes.filter fun x ↦ s' < x
      have hane : above.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨he,
        lt_of_le_of_ne hre.le (fun h ↦ hs'_ev (h ▸ he))⟩⟩
      let t₂ := above.min' hane
      have ht₂_mem : t₂ ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.min'_mem above hane)).1
      have hs'_lt_t₂ : s' < t₂ := (Finset.mem_filter.mp (Finset.min'_mem above hane)).2
      have ht₂_le_e : t₂ ≤ e := Finset.min'_le above e
        (Finset.mem_filter.mpr ⟨he, lt_of_le_of_ne hre.le (fun h ↦ hs'_ev (h ▸ he))⟩)
      have hno : ∀ x ∈ L.eventTimes, ¬ (s < x ∧ x < t₂) := by
        intro x hx ⟨h1, h2⟩
        rcases lt_trichotomy x s' with hlt | heq | hgt'
        · have : L.Reachable x u e w := hre.mono (le_of_lt hlt) le_rfl
          have hmem : x ∈ Sset := Finset.mem_filter.mpr
            ⟨hx, hs_i.trans (le_of_lt h1), le_of_lt (hlt.trans (hs'_lt_t₂.trans_le ht₂_le_e)), this⟩
          exact not_le_of_gt h1 (Finset.le_max' Sset x hmem)
        · exact hs'_ev (heq ▸ hx)
        · exact not_le_of_gt h2 (Finset.min'_le above x (Finset.mem_filter.mpr ⟨hx, hgt'⟩))
      obtain ⟨p, hp⟩ := hre
      have hsh := (hp.mono (le_of_lt hgt) le_rfl).shiftUpInIoo (hgt.trans hs'_lt_t₂) ht₂_le_e hno
      have hsh_t₂ : L.IsPath t₂ u e w (shiftUpInIoo p s t₂) := by
        refine ⟨ht₂_le_e, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1,
          fun r hr1 ↦ ⟨?_, (hsh.2.2.2.2.1 r hr1).2⟩, hsh.2.2.2.2.2⟩
        have hrp : r < p.steps.length := by simpa [shiftUpInIoo] using hr1
        have hgt_s : s < (p.steps[r]'hrp).1 := lt_of_lt_of_le hgt (hp.2.2.2.2.1 r hrp).1
        simp only [shiftUpInIoo, List.getElem_map]
        split_ifs with hcond
        · exact le_rfl
        · by_contra hlt'; push Not at hlt'
          exact hcond ⟨hgt_s, hlt'⟩
      have hmem : t₂ ∈ Sset :=
        Finset.mem_filter.mpr ⟨ht₂_mem, hs_i.trans (le_of_lt (hgt.trans hs'_lt_t₂)), ht₂_le_e,
          ⟨_, hsh_t₂⟩⟩
      exact not_le_of_gt (hgt.trans hs'_lt_t₂) (Finset.le_max' Sset t₂ hmem)
  subst hs'_eq
  refine ⟨rfl, le_antisymm haa ?_⟩
  by_contra hlt; push Not at hlt
  by_cases ha'_ev : a' ∈ L.eventTimes
  · have hmem : a' ∈ Aset :=
      Finset.mem_filter.mpr ⟨ha'_ev, hr'.le, haa.trans ha_e, hr'⟩
    exact not_le_of_gt hlt (Finset.min'_le Aset a' hmem)
  · let below := L.eventTimes.filter fun x ↦ x < a'
    have hbne : below.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs_mem,
      lt_of_le_of_ne hr'.le (fun h ↦ ha'_ev (h ▸ hs_mem))⟩⟩
    let t₁ := below.max' hbne
    have ht₁_mem : t₁ ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).1
    have ht₁_lt_a' : t₁ < a' := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2
    have hs_le_t₁ : s ≤ t₁ := Finset.le_max' below s
      (Finset.mem_filter.mpr ⟨hs_mem, lt_of_le_of_ne hr'.le (fun h ↦ ha'_ev (h ▸ hs_mem))⟩)
    have hno : ∀ x ∈ L.eventTimes, ¬ (t₁ < x ∧ x < a) := by
      intro x hx ⟨h1, h2⟩
      rcases lt_trichotomy x a' with hlt' | heq | hgt'
      · exact not_le_of_gt h1 (Finset.le_max' below x (Finset.mem_filter.mpr ⟨hx, hlt'⟩))
      · exact ha'_ev (heq ▸ hx)
      · have : L.Reachable s u x w := hr'.mono le_rfl (le_of_lt hgt')
        have hmem : x ∈ Aset :=
          Finset.mem_filter.mpr ⟨hx, hs_le_t₁.trans (le_of_lt h1), (le_of_lt h2).trans ha_e, this⟩
        exact not_le_of_gt h2 (Finset.min'_le Aset x hmem)
    obtain ⟨p, hp⟩ := hr'
    have hsh := (hp.mono le_rfl (le_of_lt hlt)).shiftDownInIoo hs_le_t₁ hno
    have hsh_t₁ : L.IsPath s u t₁ w (shiftDownInIoo p t₁ a) := by
      refine ⟨hs_le_t₁, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, fun r hr1 ↦ ⟨(hsh.2.2.2.2.1 r hr1).1, ?_⟩,
        hsh.2.2.2.2.2⟩
      have hrp : r < p.steps.length := by simpa [shiftDownInIoo] using hr1
      have hlt_a : (p.steps[r]'hrp).1 < a := lt_of_le_of_lt (hp.2.2.2.2.1 r hrp).2 hlt
      simp only [shiftDownInIoo, List.getElem_map]
      split_ifs with hcond
      · exact le_rfl
      · by_contra hgt'; push Not at hgt'
        exact hcond ⟨hgt', hlt_a⟩
    have hmem : t₁ ∈ Aset :=
      Finset.mem_filter.mpr ⟨ht₁_mem, hs_le_t₁, (ht₁_lt_a'.trans hlt).le.trans ha_e, ⟨_, hsh_t₁⟩⟩
    exact not_le_of_gt (ht₁_lt_a'.trans hlt) (Finset.min'_le Aset t₁ hmem)

/-- Helper: characterization of the last element of the prefix of `L.latencyList u w` up to time
`t`: it exists iff `L.Reachable L.alpha u t w`, and its first coordinate is the largest event time
`s ≤ t` from which `(t, w)` is reachable. -/
private theorem prefix_latencyList_spec (L : LinkStream V) (u w : V)
    {ts : List ℝ}
    {t : ℝ} (ht : t ∈ L.eventTimes)
    (hts_eq : ∀ e ∈ L.eventTimes, e < t ↔ e ∈ ts)
    {LL : V → List (ℝ × ℝ)}
    (hLL : ∀ z, LL z = (L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts) :
    L.latencyStep u LL t w =
      (L.latencyList u w).filter fun sa ↦ sa.2 ∈ ts ++ [t] := by
  classical
  have ht_dom : t ∈ L.timeDomain := L.eventTimes_subset_timeDomain ht
  have hLL_mem : ∀ z sa, sa ∈ LL z ↔
      sa.1 ∈ L.eventTimes ∧ sa.2 ∈ L.eventTimes ∧ sa.2 < t ∧ L.IsLatencyPair u z sa.1 sa.2 := by
    intro z sa
    rw [hLL z, List.mem_filter, L.mem_latencyList_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, (hts_eq sa.2 h2).mpr h4, h3⟩
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h4⟩, (hts_eq sa.2 h2).mp h3⟩
  have hLL_strict : ∀ z, (LL z).Pairwise fun p q ↦ p.1 < q.1 ∧ p.2 < q.2 := fun z ↦ by
    rw [hLL z]; exact (L.latencyList_pairwise_strict u z).filter _
  -- Helper: any prefix `LL z` plus optional `(s, t)` equals the target filter iff `(s, t)` is the
  -- unique new event-time latency pair at arrival time `t`.
  have hfilter_append : ∀ (z : V) (os : Option ℝ),
      (∀ s, os = some s → s ∈ L.eventTimes ∧ s ≤ t ∧ L.IsLatencyPair u z s t) →
      (∀ s, s ∈ L.eventTimes → L.IsLatencyPair u z s t → os = some s) →
      (match os with | none => LL z | some s => LL z ++ [(s, t)]) =
        (L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts ++ [t] := by
    intro z os hsome hall
    have hsort_rhs : ((L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts ++ [t]).Pairwise pairLe :=
      ((L.latencyList_pairwise_strict u z).filter _).imp fun h ↦ Or.inl h.1
    have hnd_rhs : ((L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts ++ [t]).Nodup :=
      (((L.latencyList_pairwise_strict u z).filter _).imp fun {a b} h ↦
        show a ≠ b from fun heq ↦ ne_of_lt h.1 (congrArg Prod.fst heq))
    cases os with
    | none =>
      have hperm : (LL z).Perm ((L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts ++ [t]) := by
        refine (List.perm_ext_iff_of_nodup ((hLL_strict z).imp fun {a b} h ↦
          show a ≠ b from fun heq ↦ ne_of_lt h.1 (congrArg Prod.fst heq)) hnd_rhs).mpr fun sa ↦ ?_
        rw [hLL_mem, List.mem_filter, L.mem_latencyList_iff]
        simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨h1, h2, hlt, hlp⟩
          exact ⟨⟨h1, h2, hlp⟩, Or.inl ((hts_eq sa.2 h2).mp hlt)⟩
        · rintro ⟨⟨h1, h2, hlp⟩, hts' | heq⟩
          · exact ⟨h1, h2, (hts_eq sa.2 h2).mpr hts', hlp⟩
          · subst heq; exact absurd (hall sa.1 h1 hlp) (by simp)
      exact hperm.eq_of_pairwise' ((hLL_strict z).imp fun {a b} h ↦ show pairLe a b from Or.inl h.1)
        hsort_rhs
    | some s =>
      have ⟨hs_ev, hs_le, hs_lp⟩ := hsome s rfl
      have hlt_all : ∀ p ∈ LL z, p.1 < s ∧ p.2 < t := by
        intro p hp
        obtain ⟨_, _, hplt, hplp⟩ := (hLL_mem z p).mp hp
        have hne : p ≠ (s, t) := fun h ↦ ne_of_lt hplt (congrArg Prod.snd h)
        rcases isLatencyPair_strict_order hplp hs_lp hne with h1 | h2
        · exact h1
        · linarith
      have hsort_lhs : (LL z ++ [(s, t)]).Pairwise pairLe := by
        rw [List.pairwise_append]
        refine ⟨(hLL_strict z).imp fun h ↦ Or.inl h.1, List.pairwise_singleton _ _,
          fun p hp q hq ↦ ?_⟩
        rw [List.mem_singleton.mp hq]
        exact Or.inl (hlt_all p hp).1
      have hnd_lhs : (LL z ++ [(s, t)]).Nodup := by
        rw [List.nodup_append]
        refine ⟨(hLL_strict z).imp fun {a b} h ↦
          show a ≠ b from fun heq ↦ ne_of_lt h.1 (congrArg Prod.fst heq),
          List.nodup_singleton _, fun p hp q hq heq ↦ ?_⟩
        rw [List.mem_singleton.mp hq] at heq
        exact ne_of_lt (hlt_all p hp).2 (congrArg Prod.snd heq)
      have hperm : (LL z ++ [(s, t)]).Perm
          ((L.latencyList u z).filter fun sa ↦ sa.2 ∈ ts ++ [t]) := by
        refine (List.perm_ext_iff_of_nodup hnd_lhs hnd_rhs).mpr fun sa ↦ ?_
        rw [List.mem_append, List.mem_singleton, hLL_mem, List.mem_filter, L.mem_latencyList_iff]
        simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
        constructor
        · rintro (⟨h1, h2, hlt, hlp⟩ | rfl)
          · exact ⟨⟨h1, h2, hlp⟩, Or.inl ((hts_eq sa.2 h2).mp hlt)⟩
          · exact ⟨⟨hs_ev, ht, hs_lp⟩, Or.inr rfl⟩
        · rintro ⟨⟨h1, h2, hlp⟩, hts' | heq⟩
          · exact Or.inl ⟨h1, h2, (hts_eq sa.2 h2).mpr hts', hlp⟩
          · rcases sa with ⟨s', a'⟩
            dsimp only at heq; subst heq
            have heqs := Option.some.inj (hall s' h1 hlp)
            exact Or.inr (Prod.ext heqs.symm rfl)
      exact hperm.eq_of_pairwise' hsort_lhs hsort_rhs
  -- Analyze `LL1` and the connected component `C` of `w` in `G_t`.
  let LL1 := Function.update LL u (LL u ++ [(t, t)])
  have hLL1_spec : ∀ z, (LL1 z).Pairwise (fun p q ↦ p.1 < q.1 ∧ p.2 < q.2) ∧
      (∀ sa ∈ LL1 z, sa.1 ∈ L.eventTimes ∧ sa.2 ∈ L.eventTimes ∧ sa.2 ≤ t ∧
        L.IsLatencyPair u z sa.1 sa.2) := by
    intro z
    rcases eq_or_ne z u with rfl | hzu
    · have hlp_uu : L.IsLatencyPair z z t t := (L.isLatencyPair_self_iff z z t).mpr ⟨ht_dom, .rfl⟩
      have hlt_all : ∀ p ∈ LL z, p.1 < t ∧ p.2 < t := fun p hp ↦ by
        obtain ⟨_, _, hplt, hplp⟩ := (hLL_mem z p).mp hp
        exact ⟨lt_of_le_of_lt hplp.le hplt, hplt⟩
      simp only [LL1, Function.update_self]
      refine ⟨?_, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hLL_strict z, List.pairwise_singleton _ _, fun p hp q hq ↦ ?_⟩
        rw [List.mem_singleton.mp hq]; exact hlt_all p hp
      · intro sa hsa
        rcases List.mem_append.mp hsa with h1 | h2
        · obtain ⟨a, b, c, d⟩ := (hLL_mem z sa).mp h1
          exact ⟨a, b, le_of_lt c, d⟩
        · rw [List.mem_singleton.mp h2]; exact ⟨ht, ht, le_rfl, hlp_uu⟩
    · simp only [LL1, Function.update_of_ne hzu]
      refine ⟨hLL_strict z, fun sa hsa ↦ ?_⟩
      obtain ⟨a, b, c, d⟩ := (hLL_mem z sa).mp hsa
      exact ⟨a, b, le_of_lt c, d⟩
  -- For every `z`, if `LL1 z` is nonempty with last element `(sz, az)`, then `sz` is the largest
  -- start time of any element in `LL1 z`, and `L.Reachable sz u t z`.
  have hlast_max : ∀ z (h : LL1 z ≠ []),
      let last := (LL1 z).getLast h
      last.1 ∈ L.eventTimes ∧ last.2 ≤ t ∧ L.IsLatencyPair u z last.1 last.2 ∧
      (∀ p ∈ LL1 z, p.1 ≤ last.1) := by
    intro z h
    have hmem := List.getLast_mem h
    obtain ⟨h1, _, h2, h3⟩ := (hLL1_spec z).2 _ hmem
    refine ⟨h1, h2, h3, fun p hp ↦ ?_⟩
    rcases List.getElem_of_mem hp with ⟨r, hr, hget⟩
    have hlen : 0 < (LL1 z).length := List.length_pos_of_ne_nil h
    rw [List.getLast_eq_getElem]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hr) with heq | hlt
    · rw [← hget]; simp only [heq]; exact le_rfl
    · have hx := ((List.pairwise_iff_getElem.mp (hLL1_spec z).1) r ((LL1 z).length - 1)
        hr (by omega) hlt).1
      rw [hget] at hx
      exact le_of_lt hx
  -- Now unfold `latencyStep` and match against `hfilter_append w`.
  unfold latencyStep
  dsimp only
  let C : Finset V := Finset.univ.filter fun z ↦ (L.snapshot t).Reachable w z
  let nonEmpty : Finset V := C.filter fun z ↦ LL1 z ≠ []
  split_ifs with hne_step hwX_step
  · have hne : nonEmpty.Nonempty := by convert hne_step
    let starts : Finset ℝ := nonEmpty.image fun z ↦
      match (LL1 z).getLast? with
      | some p => p.1
      | none => t
    let s := starts.max' (hne.image _)
    let X : Finset V := nonEmpty.filter fun z ↦ (LL1 z).getLast?.map Prod.fst = some s
    have hwX : w ∈ X := by convert hwX_step
    have hz0_ex : ∃ z0 ∈ nonEmpty, ∃ h0 : LL1 z0 ≠ [], ((LL1 z0).getLast h0).1 = s := by
      obtain ⟨z0, hz0, hsz0⟩ := Finset.mem_image.mp (Finset.max'_mem starts (hne.image _))
      have h0 : LL1 z0 ≠ [] := (Finset.mem_filter.mp hz0).2
      rw [List.getLast?_eq_some_getLast h0] at hsz0
      exact ⟨z0, hz0, h0, hsz0⟩
    rcases hz0_ex with ⟨z0, hz0, h0, hsz0⟩
    have hs_max_all : ∀ s', L.Reachable s' u t w → s' ≤ s := by
      intro s' hr'
      rcases L.reachable_decomp_at_event hr' with huw | ⟨z, hzw, e, he_ev, he_lt, _, hrz⟩
      · have hu_mem : u ∈ nonEmpty := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm⟩, ?_⟩
          simp [LL1]
        have ht_in : t ∈ starts := by
          refine Finset.mem_image.mpr ⟨u, hu_mem, ?_⟩
          simp [LL1]
        exact hr'.le.trans (Finset.le_max' starts t ht_in)
      · obtain ⟨sz, az, hsz_ev, haz_ev, hs'sz, haz_e, hlp_z⟩ :=
          L.exists_event_latencyPair_of_reachable he_ev hrz
        have hmem_LL1 : (sz, az) ∈ LL1 z := by
          have hmem_LL : (sz, az) ∈ LL z :=
            (hLL_mem z (sz, az)).mpr ⟨hsz_ev, haz_ev, lt_of_le_of_lt haz_e he_lt, hlp_z⟩
          rcases eq_or_ne z u with rfl | hzu
          · simp [LL1, hmem_LL]
          · simp [LL1, Function.update_of_ne hzu, hmem_LL]
        have hz_ne : LL1 z ≠ [] := List.ne_nil_of_mem hmem_LL1
        have hz_mem : z ∈ nonEmpty :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.symm⟩, hz_ne⟩
        have hsz_le_last : sz ≤ ((LL1 z).getLast hz_ne).1 :=
          (hlast_max z hz_ne).2.2.2 (sz, az) hmem_LL1
        have hlast_in : ((LL1 z).getLast hz_ne).1 ∈ starts := by
          refine Finset.mem_image.mpr ⟨z, hz_mem, ?_⟩
          rw [List.getLast?_eq_some_getLast hz_ne]
        exact hs'sz.trans (hsz_le_last.trans (Finset.le_max' starts _ hlast_in))
    have hw_ne : LL1 w ≠ [] := (Finset.mem_filter.mp (Finset.mem_filter.mp hwX).1).2
    have hw_last_s : ((LL1 w).getLast hw_ne).1 = s := by
      have h := (Finset.mem_filter.mp hwX).2
      rw [List.getLast?_eq_some_getLast hw_ne] at h
      simpa using h
    rcases eq_or_ne w u with rfl | hwu
    · simp only [Function.update_self]
      refine hfilter_append w (some t) ?_ ?_
      · intro s' hs'; cases hs'
        exact ⟨ht, le_rfl, (L.isLatencyPair_self_iff w w t).mpr ⟨ht_dom, .rfl⟩⟩
      · intro s' _ hlp
        have hst : s' = t :=
          (isLatencyPair_not_ssubset hlp ((L.isLatencyPair_self_iff w w t).mpr ⟨ht_dom, .rfl⟩)
            hlp.le le_rfl).1
        exact congrArg some hst.symm
    · simp only [Function.update_of_ne hwu]
      have hw_ne' : LL w ≠ [] := by simpa [LL1, Function.update_of_ne hwu] using hw_ne
      have hlast_mem : (LL w).getLast hw_ne' ∈ LL w := List.getLast_mem hw_ne'
      obtain ⟨_, _, hlt_a, hlp_last⟩ := (hLL_mem w _).mp hlast_mem
      have hlast_fst : ((LL w).getLast hw_ne').1 = s := by
        simpa [LL1, Function.update_of_ne hwu] using hw_last_s
      refine hfilter_append w none (fun _ h ↦ by cases h) fun s' _ hlp ↦ ?_
      have hs'_le : s' ≤ s := hs_max_all s' hlp.2.2.1
      have hcontra := isLatencyPair_not_ssubset hlp hlp_last (hlast_fst.symm ▸ hs'_le)
        (le_of_lt hlt_a)
      exact absurd hcontra.2 (ne_of_gt hlt_a)
  · have hne : nonEmpty.Nonempty := by convert hne_step
    let starts : Finset ℝ := nonEmpty.image fun z ↦
      match (LL1 z).getLast? with
      | some p => p.1
      | none => t
    let s := starts.max' (hne.image _)
    let X : Finset V := nonEmpty.filter fun z ↦ (LL1 z).getLast?.map Prod.fst = some s
    have hwX : w ∉ X := by convert hwX_step
    have hz0_ex : ∃ z0 ∈ nonEmpty, ∃ h0 : LL1 z0 ≠ [], ((LL1 z0).getLast h0).1 = s := by
      obtain ⟨z0, hz0, hsz0⟩ := Finset.mem_image.mp (Finset.max'_mem starts (hne.image _))
      have h0 : LL1 z0 ≠ [] := (Finset.mem_filter.mp hz0).2
      rw [List.getLast?_eq_some_getLast h0] at hsz0
      exact ⟨z0, hz0, h0, hsz0⟩
    rcases hz0_ex with ⟨z0, hz0, h0, hsz0⟩
    have hs_ev : s ∈ L.eventTimes := hsz0 ▸ (hlast_max z0 h0).1
    have hs_le_t : s ≤ t := hsz0 ▸ (hlast_max z0 h0).2.2.1.le.trans (hlast_max z0 h0).2.1
    have hs_reach_w : L.Reachable s u t w := by
      have hz0_c : (L.snapshot t).Reachable w z0 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hz0).1).2
      have h1 : L.Reachable s u t z0 :=
        (hsz0 ▸ (hlast_max z0 h0).2.2.1.2.2.1).mono le_rfl (hlast_max z0 h0).2.1
      exact h1.trans (L.reachable_self_iff.mpr hz0_c.symm)
    have hs_max_all : ∀ s', L.Reachable s' u t w → s' ≤ s := by
      intro s' hr'
      rcases L.reachable_decomp_at_event hr' with huw | ⟨z, hzw, e, he_ev, he_lt, _, hrz⟩
      · have hu_mem : u ∈ nonEmpty := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm⟩, ?_⟩
          simp [LL1]
        have ht_in : t ∈ starts := by
          refine Finset.mem_image.mpr ⟨u, hu_mem, ?_⟩
          simp [LL1]
        exact hr'.le.trans (Finset.le_max' starts t ht_in)
      · obtain ⟨sz, az, hsz_ev, haz_ev, hs'sz, haz_e, hlp_z⟩ :=
          L.exists_event_latencyPair_of_reachable he_ev hrz
        have hmem_LL1 : (sz, az) ∈ LL1 z := by
          have hmem_LL : (sz, az) ∈ LL z :=
            (hLL_mem z (sz, az)).mpr ⟨hsz_ev, haz_ev, lt_of_le_of_lt haz_e he_lt, hlp_z⟩
          rcases eq_or_ne z u with rfl | hzu
          · simp [LL1, hmem_LL]
          · simp [LL1, Function.update_of_ne hzu, hmem_LL]
        have hz_ne : LL1 z ≠ [] := List.ne_nil_of_mem hmem_LL1
        have hz_mem : z ∈ nonEmpty :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.symm⟩, hz_ne⟩
        have hsz_le_last : sz ≤ ((LL1 z).getLast hz_ne).1 :=
          (hlast_max z hz_ne).2.2.2 (sz, az) hmem_LL1
        have hlast_in : ((LL1 z).getLast hz_ne).1 ∈ starts := by
          refine Finset.mem_image.mpr ⟨z, hz_mem, ?_⟩
          rw [List.getLast?_eq_some_getLast hz_ne]
        exact hs'sz.trans (hsz_le_last.trans (Finset.le_max' starts _ hlast_in))
    have hwu : w ≠ u := by
      intro heq; subst heq
      apply hwX
      have hu_ne : LL1 w ≠ [] := by simp [LL1]
      have hu_mem : w ∈ nonEmpty :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩, hu_ne⟩
      have ht_le_s : t ≤ s := Finset.le_max' starts t
        (Finset.mem_image.mpr ⟨w, hu_mem, by simp [LL1]⟩)
      refine Finset.mem_filter.mpr ⟨hu_mem, ?_⟩
      simp [LL1, le_antisymm hs_le_t ht_le_s]
    have hlp_st : L.IsLatencyPair u w s t := by
      rw [L.isLatencyPair_iff_minimal_window]
      refine ⟨L.eventTimes_subset_timeDomain hs_ev, ht_dom, hs_reach_w,
        fun s' a' hss haa hr' ↦ ?_⟩
      have hs'_eq : s' = s := le_antisymm (hs_max_all s' (hr'.mono le_rfl haa)) hss
      subst hs'_eq
      refine ⟨rfl, le_antisymm haa ?_⟩
      by_contra hlt_a; push Not at hlt_a
      let below := L.eventTimes.filter fun e ↦ e < t
      have hbne : below.Nonempty := ⟨s, Finset.mem_filter.mpr ⟨hs_ev, lt_of_le_of_lt hr'.le hlt_a⟩⟩
      let e := below.max' hbne
      have he_ev : e ∈ L.eventTimes := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).1
      have he_lt : e < t := (Finset.mem_filter.mp (Finset.max'_mem below hbne)).2
      have hno : ∀ x ∈ L.eventTimes, ¬ (e < x ∧ x < t) := by
        intro x hx ⟨h1, h2⟩
        exact not_le_of_gt h1 (Finset.le_max' below x (Finset.mem_filter.mpr ⟨hx, h2⟩))
      have hs_le_e : s ≤ e := Finset.le_max' below s
        (Finset.mem_filter.mpr ⟨hs_ev, lt_of_le_of_lt hr'.le hlt_a⟩)
      obtain ⟨p, hp⟩ := hr'
      have hsh := (hp.mono le_rfl (le_of_lt hlt_a)).shiftDownInIoo hs_le_e hno
      have hsh_e : L.IsPath s u e w (shiftDownInIoo p e t) := by
        refine ⟨hs_le_e, hsh.2.1, hsh.2.2.1, hsh.2.2.2.1, fun r hr1 ↦ ⟨(hsh.2.2.2.2.1 r hr1).1, ?_⟩,
          hsh.2.2.2.2.2⟩
        have hrp : r < p.steps.length := by simpa [shiftDownInIoo] using hr1
        have hlt_t : (p.steps[r]'hrp).1 < t := lt_of_le_of_lt (hp.2.2.2.2.1 r hrp).2 hlt_a
        simp only [shiftDownInIoo, List.getElem_map]
        split_ifs with hcond
        · exact le_rfl
        · by_contra hgt'; push Not at hgt'; exact hcond ⟨hgt', hlt_t⟩
      obtain ⟨sw, aw, hsw_ev, haw_ev, hs_sw, haw_e, hlp_w⟩ :=
        L.exists_event_latencyPair_of_reachable he_ev ⟨_, hsh_e⟩
      have hmem_w : (sw, aw) ∈ LL1 w := by
        rw [show LL1 w = LL w by simp [LL1, Function.update_of_ne hwu]]
        exact (hLL_mem w (sw, aw)).mpr ⟨hsw_ev, haw_ev, lt_of_le_of_lt haw_e he_lt, hlp_w⟩
      have hw_ne : LL1 w ≠ [] := List.ne_nil_of_mem hmem_w
      have hw_mem : w ∈ nonEmpty :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩, hw_ne⟩
      have hlast_ge : s ≤ ((LL1 w).getLast hw_ne).1 :=
        hs_sw.trans ((hlast_max w hw_ne).2.2.2 (sw, aw) hmem_w)
      have hlast_le : ((LL1 w).getLast hw_ne).1 ≤ s :=
        Finset.le_max' starts _ (Finset.mem_image.mpr ⟨w, hw_mem, by
          rw [List.getLast?_eq_some_getLast hw_ne]⟩)
      apply hwX
      refine Finset.mem_filter.mpr ⟨hw_mem, ?_⟩
      rw [List.getLast?_eq_some_getLast hw_ne]
      simpa using le_antisymm hlast_le hlast_ge
    have hres := hfilter_append w (some s)
      (fun s' hs' ↦ by cases hs'; exact ⟨hs_ev, hs_le_t, hlp_st⟩) fun s' _ hlp ↦ by
        have hsame : s' = s := by
          by_contra hne'
          rcases isLatencyPair_strict_order hlp hlp_st (fun h ↦ hne' (congrArg Prod.fst h)) with
            h1 | h2
          · exact lt_irrefl t h1.2
          · exact lt_irrefl t h2.2
        exact congrArg some hsame.symm
    rw [← hres]
    simp only [Function.update_of_ne hwu]
    congr 3
  · have hne : ¬ nonEmpty.Nonempty := by intro h; exact hne_step (by convert h)
    have hwu : w ≠ u := by
      intro heq; subst heq
      apply hne
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩,
        by simp [LL1]⟩⟩
    simp only [Function.update_of_ne hwu]
    refine hfilter_append w none (fun _ h ↦ by cases h) fun s' _ hlp ↦ ?_
    exfalso
    rcases L.reachable_decomp_at_event hlp.2.2.1 with huw | ⟨z, hzw, e, he_ev, he_lt, _, hrz⟩
    · exact hne ⟨u, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.symm⟩, by simp [LL1]⟩⟩
    · obtain ⟨sz, az, hsz_ev, haz_ev, _, haz_e, hlp_z⟩ :=
        L.exists_event_latencyPair_of_reachable he_ev hrz
      have hmem_LL1 : (sz, az) ∈ LL1 z := by
        have hmem_LL : (sz, az) ∈ LL z :=
          (hLL_mem z (sz, az)).mpr ⟨hsz_ev, haz_ev, lt_of_le_of_lt haz_e he_lt, hlp_z⟩
        rcases eq_or_ne z u with rfl | hzu
        · simp [LL1, hmem_LL]
        · simp [LL1, Function.update_of_ne hzu, hmem_LL]
      exact hne ⟨z, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzw.symm⟩, List.ne_nil_of_mem hmem_LL1⟩⟩

/-- Theorem 2 (`main.tex:461-476`): for any link stream `L` and node `u ∈ V`, Algorithm 2
(`latencyListsAlgo`) computes the ordered latency list `L.latencyList u w` for every `w ∈ V`. -/
public theorem latencyListsAlgo_eq_latencyList (L : LinkStream V) (u w : V) :
    L.latencyListsAlgo u w = L.latencyList u w := by
  classical
  let allEvents := L.eventTimes.sort (· ≤ ·)
  have hall_pw : allEvents.Pairwise (· < ·) := by
    have hle := L.eventTimes.pairwise_sort (· ≤ ·)
    have hnd := L.eventTimes.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hall_mem : ∀ e, e ∈ allEvents ↔ e ∈ L.eventTimes := fun e ↦ Finset.mem_sort (· ≤ ·)
  have hfold : ∀ (done todo : List ℝ) (LL : V → List (ℝ × ℝ)),
      done ++ todo = allEvents →
      (∀ z, LL z = (L.latencyList u z).filter fun sa ↦ sa.2 ∈ done) →
      todo.foldl (L.latencyStep u) LL =
        fun z ↦ (L.latencyList u z).filter fun sa ↦ sa.2 ∈ allEvents := by
    intro done todo
    induction todo generalizing done with
    | nil =>
      intro LL heq hLL
      rw [List.append_nil] at heq; subst heq
      funext z; exact hLL z
    | cons t rest ih =>
      intro LL heq hLL
      have hpw : (done ++ t :: rest).Pairwise (· < ·) := heq ▸ hall_pw
      have ht_ev : t ∈ L.eventTimes :=
        (hall_mem t).mp (heq ▸ List.mem_append_right done (List.mem_cons_self ..))
      have hdone_eq : ∀ e ∈ L.eventTimes, e < t ↔ e ∈ done := by
        intro e he
        constructor
        · intro hlt
          have hmem : e ∈ done ++ t :: rest := heq ▸ (hall_mem e).mpr he
          rcases List.mem_append.mp hmem with hd | htr
          · exact hd
          · rcases List.mem_cons.mp htr with rfl | hr
            · exact absurd hlt (lt_irrefl _)
            · have hpw_tr := (List.pairwise_append.mp hpw).2.1
              have hgt := (List.pairwise_cons.mp hpw_tr).1 e hr
              linarith
        · intro hd
          exact (List.pairwise_append.mp hpw).2.2 e hd t (List.mem_cons_self ..)
      have hstep : L.latencyStep u LL t =
          fun z ↦ (L.latencyList u z).filter fun sa ↦ sa.2 ∈ done ++ [t] := by
        funext z
        exact L.prefix_latencyList_spec u z ht_ev hdone_eq hLL
      simp only [List.foldl_cons, hstep]
      exact ih (done ++ [t]) _ (by simpa [List.append_assoc] using heq) (fun _ ↦ rfl)
  have hres := congrFun (hfold [] allEvents (fun _ ↦ []) rfl (fun z ↦ by simp)) w
  change allEvents.foldl (L.latencyStep u) (fun _ ↦ []) w = L.latencyList u w
  rw [hres, List.filter_eq_self]
  intro sa hsa
  simp only [decide_eq_true_eq]
  exact (hall_mem sa.2).mpr ((L.mem_latencyList_iff u w sa).mp hsa).2.1

end LinkStream

end Papers.arxiv_2102_06543
