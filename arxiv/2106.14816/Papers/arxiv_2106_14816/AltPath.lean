module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14816.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite Alternating Walks, Augmentation, and Cycle Extraction

Foundational lemmas on bipartite alternating walks (`IsBipartiteWalk`, `walkEdges`,
`EdgesAlternate`), path augmentation along a simple heavy alternating path
(`augment_heavyAltPath`, used in Lemma 2 and Theorem `binaryNSW`), and extracting a vertex-simple
alternating cycle from any edge-simple alternating walk with a repeated vertex
(`exists_cycle_of_not_nodup_vertices`).

## Main results

* `walkEdges_length_of_walk`, `walkEdges_getElem_of_walk`, `edgesAlternate_parity`:
  structural indexing and parity invariants for bipartite alternating walks.
* `augment_heavyAltPath`: augmenting an allocation along a heavy alternating path from agent `j`
  (starting with an `A`-edge) to agent `i` transfers utility `p` from `j` to `i` while preserving
  all other bundles and allocated goods.
* `exists_cycle_of_not_nodup_vertices`: any edge-simple alternating walk in `A ⊕ B` with a
  repeated vertex contains a vertex-simple `IsTwoAllocAltCycle A B`.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Bipartite walk indexing and parity lemmas -/

section WalkLemmas

variable {n m : ℕ}

/-- Side indicator of a bipartite vertex: `true` for an agent (`Sum.inl`), `false` for a good. -/
def isAgent : Fin n ⊕ Fin m → Bool
  | Sum.inl _ => true
  | Sum.inr _ => false

theorem bipEdge_isSome_iff (u v : Fin n ⊕ Fin m) :
    (bipEdge u v).isSome ↔ isAgent u ≠ isAgent v := by
  cases u <;> cases v <;> simp [isAgent]

theorem bipEdge_comm (u v : Fin n ⊕ Fin m) : bipEdge u v = bipEdge v u := by
  cases u <;> cases v <;> simp

theorem mem_bipEdge_endpoints {u v : Fin n ⊕ Fin m} {e : Fin n × Fin m}
    (h : bipEdge u v = some e) :
    (u = Sum.inl e.1 ∧ v = Sum.inr e.2) ∨ (u = Sum.inr e.2 ∧ v = Sum.inl e.1) := by
  cases u <;> cases v <;>
    simp only [bipEdge_inl_inr, bipEdge_inr_inl, bipEdge_inl_inl, bipEdge_inr_inr,
      Option.some.injEq, reduceCtorEq] at h
  · left; rcases h with rfl; exact ⟨rfl, rfl⟩
  · right; rcases h with rfl; exact ⟨rfl, rfl⟩

theorem walkEdges_length_of_walk :
    ∀ {vs : List (Fin n ⊕ Fin m)}, IsBipartiteWalk vs → (walkEdges vs).length + 1 = vs.length
  | [], h => False.elim (isBipartiteWalk_nil h)
  | [_], _ => by simp
  | u :: v :: rest, h => by
    obtain ⟨huv, hrest⟩ := (isBipartiteWalk_cons_cons u v rest).1 h
    rw [walkEdges_cons_cons]
    cases he : bipEdge u v with
    | none => simp [he] at huv
    | some e =>
      have ih := walkEdges_length_of_walk hrest
      simp only [List.length_cons] at ih ⊢
      omega

theorem walkEdges_getElem_of_walk :
    ∀ {vs : List (Fin n ⊕ Fin m)} (hw : IsBipartiteWalk vs) {k : ℕ}
      (hk : k < (walkEdges vs).length),
      bipEdge (vs[k]'(by have := walkEdges_length_of_walk hw; omega))
        (vs[k + 1]'(by have := walkEdges_length_of_walk hw; omega)) =
        some ((walkEdges vs)[k]'hk)
  | [], hw, _, _ => False.elim (isBipartiteWalk_nil hw)
  | [_], _, _, hk => by simp at hk
  | u :: v :: rest, hw, k, hk => by
    obtain ⟨huv, hrest⟩ := (isBipartiteWalk_cons_cons u v rest).1 hw
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 huv
    have hcons : walkEdges (u :: v :: rest) = e :: walkEdges (v :: rest) := by
      rw [walkEdges_cons_cons, he]
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, hcons, he]
    | succ k' =>
      have hk' : k' < (walkEdges (v :: rest)).length := by
        rw [hcons, List.length_cons] at hk; omega
      simpa only [List.getElem_cons_succ, hcons] using walkEdges_getElem_of_walk hrest hk'

theorem isAgent_getElem_of_walk :
    ∀ {vs : List (Fin n ⊕ Fin m)}, IsBipartiteWalk vs → ∀ {k : ℕ} (hk : k < vs.length),
      isAgent (vs[k]'hk) =
        (if k % 2 = 0 then isAgent (vs[0]'(by omega)) else !isAgent (vs[0]'(by omega)))
  | [], hw, _, _ => False.elim (isBipartiteWalk_nil hw)
  | [_], _, k, hk => by
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp
  | u :: v :: rest, hw, k, hk => by
    obtain ⟨huv, hrest⟩ := (isBipartiteWalk_cons_cons u v rest).1 hw
    have hne : isAgent u ≠ isAgent v := (bipEdge_isSome_iff u v).1 huv
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < (v :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
      have ih := isAgent_getElem_of_walk hrest hk'
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at ih ⊢
      rw [ih]
      cases hu : isAgent u <;> cases hv : isAgent v <;> simp_all <;>
        by_cases hm : k' % 2 = 0 <;> simp [hm, Nat.succ_mod_two_eq_zero_iff] <;> omega

theorem isBipartiteWalk_of_getElem :
    ∀ (vs : List (Fin n ⊕ Fin m)) (es : List (Fin n × Fin m)) (hlen : vs.length = es.length + 1),
      (∀ (k : ℕ) (hk : k < es.length),
        bipEdge (vs[k]'(by omega)) (vs[k + 1]'(by omega)) = some (es[k]'hk)) →
      IsBipartiteWalk vs ∧ walkEdges vs = es := by
  intro vs
  induction vs with
  | nil => intro _ h; simp at h
  | cons u t ih =>
    intro es hlen hs
    cases t with
    | nil =>
      cases es with
      | nil => exact ⟨isBipartiteWalk_singleton u, walkEdges_singleton u⟩
      | cons _ _ => simp at hlen
    | cons v r =>
      cases es with
      | nil => simp at hlen
      | cons e er =>
        have h0 := hs 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
        have ⟨hwr, her⟩ := ih er (by simp only [List.length_cons] at hlen ⊢; omega) fun k hk => by
          have hk1 : k + 1 < (e :: er).length := by simp only [List.length_cons]; omega
          have hstep := hs (k + 1) hk1
          simp only [List.getElem_cons_succ] at hstep
          exact hstep
        refine ⟨(isBipartiteWalk_cons_cons u v r).2 ⟨by simp [h0], hwr⟩, ?_⟩
        rw [walkEdges_cons_cons, h0, her]

theorem edgesAlternate_of_getElem {S : Finset (Fin n × Fin m)} :
    ∀ (es : List (Fin n × Fin m)),
      (∀ (k : ℕ) (hk : k + 1 < es.length),
        (es[k]'(by omega) ∈ S) ↔ (es[k + 1]'hk ∉ S)) →
      EdgesAlternate S es := by
  intro es
  induction es with
  | nil => intro _; exact edgesAlternate_nil S
  | cons a t ih =>
    intro hs
    cases t with
    | nil => exact edgesAlternate_singleton S a
    | cons b r =>
      refine (edgesAlternate_cons_cons S a b r).2 ⟨hs 0 (by simp), ih fun k hk => ?_⟩
      have hk1 : k + 1 + 1 < (a :: b :: r).length := by simp only [List.length_cons] at hk ⊢; omega
      have hstep := hs (k + 1) hk1
      simp only [List.getElem_cons_succ] at hstep
      exact hstep

theorem edgesAlternate_getElem {S : Finset (Fin n × Fin m)} :
    ∀ {es : List (Fin n × Fin m)}, EdgesAlternate S es →
      ∀ {k : ℕ} (hk : k + 1 < es.length),
        (es[k]'(by omega) ∈ S) ↔ (es[k + 1]'hk ∉ S)
  | [], _, _, hk => by simp at hk
  | [_], _, _, hk => by simp at hk
  | e₁ :: e₂ :: rest, h, k, hk => by
    obtain ⟨h12, hrest⟩ := (edgesAlternate_cons_cons S e₁ e₂ rest).1 h
    cases k with
    | zero => exact h12
    | succ k' => exact edgesAlternate_getElem hrest (by simp at hk ⊢; omega)

theorem edgesAlternate_parity {S : Finset (Fin n × Fin m)} {es : List (Fin n × Fin m)}
    (halt : EdgesAlternate S es) {k : ℕ} (hk : k < es.length) :
    (es[k]'hk ∈ S) ↔ (if k % 2 = 0 then es[0]'(by omega) ∈ S else es[0]'(by omega) ∉ S) := by
  induction k with
  | zero => simp
  | succ k' ih =>
    have hstep := edgesAlternate_getElem halt (k := k') hk
    have hprev := ih (by omega)
    by_cases hm : k' % 2 = 0
    · have hm1 : (k' + 1) % 2 ≠ 0 := by omega
      simp only [hm, ite_true, hm1, ite_false] at hprev ⊢
      tauto
    · have hm1 : (k' + 1) % 2 = 0 := by omega
      simp only [hm, ite_false, hm1, ite_true] at hprev ⊢
      tauto

end WalkLemmas

/-! ### Augmenting along a simple heavy alternating path (for Lemma 2 & Theorem `binaryNSW`) -/

section AugmentPath

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- Augmenting an allocation `A` along a heavy alternating path `vs` from agent `j` (starting
with an `A`-edge) to agent `i` produces an allocation `A'` with the same allocated goods,
decreasing `u_j` by `p`, increasing `u_i` by `p`, and preserving all other bundles. -/
theorem augment_heavyAltPath {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)} {j i : Fin n}
    (hpath : IsHeavyAltPath W p A vs)
    (hhead : vs.head? = some (Sum.inl j))
    (hlast : vs.getLast? = some (Sum.inl i))
    (hfirst : ∀ e, (walkEdges vs).head? = some e → e ∈ allocEdges A) :
    ∃ A' : BundleAllocation n m,
      A'.allocatedGoods = A.allocatedGoods ∧
      (IsHeavyOnly W p A → IsHeavyOnly W p A') ∧
      j ≠ i ∧
      W.bundleVal j (A'.bundle j) = W.bundleVal j (A.bundle j) - p ∧
      W.bundleVal i (A'.bundle i) = W.bundleVal i (A.bundle i) + p ∧
      (∀ k : Fin n, k ≠ j → k ≠ i → W.bundleVal k (A'.bundle k) = W.bundleVal k (A.bundle k)) ∧
      ((A'.bundle j).card + 1 = (A.bundle j).card) ∧
      ((A'.bundle i).card = (A.bundle i).card + 1) ∧
      (∀ k : Fin n, k ≠ j → k ≠ i → (A'.bundle k).card = (A.bundle k).card) := by
  classical
  rw [isHeavyAltPath_iff, isAltPath_iff, isBipartitePath_iff] at hpath
  obtain ⟨⟨⟨hw, hnd, hlen2⟩, halt⟩, hheavy⟩ := hpath
  have hlen := walkEdges_length_of_walk hw
  have hne : vs ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
  have hvs0 : vs[0]'(by omega) = Sum.inl j := by
    rw [List.head?_eq_some_iff] at hhead
    obtain ⟨t, ht⟩ := hhead
    simp [ht]
  have hvslast : vs[vs.length - 1]'(by omega) = Sum.inl i := by
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have hgl := Option.some.inj hlast
    rwa [List.getLast_eq_getElem] at hgl
  have hji : j ≠ i := by
    intro heq
    subst heq
    have hidx := List.nodup_iff_injective_getElem.1 hnd
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨vs.length - 1, by omega⟩) (hvs0.trans hvslast.symm)
    have := Fin.mk.inj hidx
    omega
  have heven : (walkEdges vs).length % 2 = 0 := by
    have ha := isAgent_getElem_of_walk hw (k := vs.length - 1) (by omega)
    rw [hvslast, hvs0] at ha
    simp only [isAgent] at ha
    by_cases hm : (vs.length - 1) % 2 = 0
    · omega
    · simp [hm] at ha
  have hpos_edges : 2 ≤ (walkEdges vs).length := by omega
  have he0_mem : (walkEdges vs)[0]'(by omega) ∈ allocEdges A := by
    apply hfirst
    have hne_e : walkEdges vs ≠ [] := by intro h; rw [h] at hpos_edges; simp at hpos_edges
    rw [List.head?_eq_some_head hne_e, List.head_eq_getElem]
  have hedge_in_A {k : ℕ} (hk : k < (walkEdges vs).length) :
      (walkEdges vs)[k]'hk ∈ allocEdges A ↔ k % 2 = 0 := by
    have hp := edgesAlternate_parity halt hk
    by_cases hm : k % 2 = 0
    · simp [hp, hm, he0_mem]
    · simp [hp, hm, he0_mem]
  have hvs_agent {k : ℕ} (hk : k < vs.length) (hm : k % 2 = 0) :
      ∃ a : Fin n, vs[k]'hk = Sum.inl a := by
    have ha := isAgent_getElem_of_walk hw hk
    rw [hvs0, ite_eq_left hm] at ha
    cases hv : vs[k]'hk with
    | inl a => exact ⟨a, rfl⟩
    | inr g => simp [hv, isAgent] at ha
  have hvs_good {k : ℕ} (hk : k < vs.length) (hm : k % 2 = 1) :
      ∃ g : Fin m, vs[k]'hk = Sum.inr g := by
    have ha := isAgent_getElem_of_walk hw hk
    have hm0 : k % 2 ≠ 0 := by omega
    rw [hvs0, ite_eq_right hm0] at ha
    cases hv : vs[k]'hk with
    | inl a => simp [hv, isAgent] at ha
    | inr g => exact ⟨g, rfl⟩
  set K : Finset (Fin n × Fin m) := (walkEdges vs).toFinset
  have hK_iff (e : Fin n × Fin m) :
      e ∈ K ↔ ∃ (k : ℕ) (hk : k < (walkEdges vs).length), (walkEdges vs)[k]'hk = e := by
    simp [K, List.mem_iff_getElem]
  have hedge_endpoints {k : ℕ} (hk : k < (walkEdges vs).length) :
      if k % 2 = 0 then
        vs[k]'(by omega) = Sum.inl ((walkEdges vs)[k]'hk).1 ∧
          vs[k + 1]'(by omega) = Sum.inr ((walkEdges vs)[k]'hk).2
      else
        vs[k]'(by omega) = Sum.inr ((walkEdges vs)[k]'hk).2 ∧
          vs[k + 1]'(by omega) = Sum.inl ((walkEdges vs)[k]'hk).1 := by
    have hbe := walkEdges_getElem_of_walk hw hk
    rcases mem_bipEdge_endpoints hbe with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hm : k % 2 = 0
      · simp [hm, h1, h2]
      · obtain ⟨g, hg⟩ := hvs_good (k := k) (by omega) (by omega)
        rw [hg] at h1; cases h1
    · by_cases hm : k % 2 = 0
      · obtain ⟨a, ha⟩ := hvs_agent (k := k) (by omega) hm
        rw [ha] at h1; cases h1
      · simp [hm, h1, h2]
  have hgood_pair {a : Fin n} {g : Fin m} (hmem : (a, g) ∈ K) :
      ∃ (r : ℕ) (hr : 2 * r + 1 < (walkEdges vs).length),
        ((walkEdges vs)[2 * r]'(by omega)).2 = g ∧
        ((walkEdges vs)[2 * r + 1]'hr).2 = g ∧
        (∀ (k : ℕ) (hk : k < (walkEdges vs).length),
          ((walkEdges vs)[k]'hk).2 = g → k = 2 * r ∨ k = 2 * r + 1) := by
    obtain ⟨k, hk, hke⟩ := (hK_iff (a, g)).1 hmem
    have hep := hedge_endpoints hk
    by_cases hm : k % 2 = 0
    · rw [ite_eq_left hm] at hep
      set r := k / 2
      have h2r : 2 * r = k := by omega
      have hr : 2 * r + 1 < (walkEdges vs).length := by omega
      have hv_odd : vs[2 * r + 1]'(by omega) = Sum.inr g := by simp only [h2r, hep.2, hke]
      have hep_next := hedge_endpoints hr
      rw [ite_eq_right (by omega)] at hep_next
      have hg_next : ((walkEdges vs)[2 * r + 1]'hr).2 = g :=
        Sum.inr.inj (hep_next.1.symm.trans hv_odd)
      refine ⟨r, hr, by simp [h2r, hke], hg_next, fun k' hk' hg' => ?_⟩
      have hep' := hedge_endpoints hk'
      by_cases hm' : k' % 2 = 0
      · rw [ite_eq_left hm'] at hep'
        have hidx := List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨k' + 1, by omega⟩) (a₂ := ⟨2 * r + 1, by omega⟩)
          (hep'.2.trans (hg' ▸ hv_odd.symm))
        left; have := Fin.mk.inj hidx; omega
      · rw [ite_eq_right hm'] at hep'
        have hidx := List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨k', by omega⟩) (a₂ := ⟨2 * r + 1, by omega⟩)
          (hep'.1.trans (hg' ▸ hv_odd.symm))
        right; exact Fin.mk.inj hidx
    · rw [ite_eq_right hm] at hep
      set r := k / 2
      have h2r1 : 2 * r + 1 = k := by omega
      have hr : 2 * r + 1 < (walkEdges vs).length := by omega
      have hv_odd : vs[2 * r + 1]'(by omega) = Sum.inr g := by simp only [h2r1, hep.1, hke]
      have hep_prev := hedge_endpoints (k := 2 * r) (by omega)
      rw [ite_eq_left (by omega)] at hep_prev
      have hg_prev : ((walkEdges vs)[2 * r]'(by omega)).2 = g :=
        Sum.inr.inj (hep_prev.2.symm.trans hv_odd)
      refine ⟨r, hr, hg_prev, by simp [h2r1, hke], fun k' hk' hg' => ?_⟩
      have hep' := hedge_endpoints hk'
      by_cases hm' : k' % 2 = 0
      · rw [ite_eq_left hm'] at hep'
        have hidx := List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨k' + 1, by omega⟩) (a₂ := ⟨2 * r + 1, by omega⟩)
          (hep'.2.trans (hg' ▸ hv_odd.symm))
        left; have := Fin.mk.inj hidx; omega
      · rw [ite_eq_right hm'] at hep'
        have hidx := List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨k', by omega⟩) (a₂ := ⟨2 * r + 1, by omega⟩)
          (hep'.1.trans (hg' ▸ hv_odd.symm))
        right; exact Fin.mk.inj hidx
  have huniq : ∀ x y g, (x, g) ∈ symmDiff (allocEdges A) K →
      (y, g) ∈ symmDiff (allocEdges A) K → x = y := by
    intro x y g hx hy
    rw [Finset.mem_symmDiff] at hx hy
    by_cases hgK : ∃ a, (a, g) ∈ K
    · obtain ⟨a, ha⟩ := hgK
      obtain ⟨r, hr, hg0, hg1, hunq⟩ := hgood_pair ha
      set e0 := (walkEdges vs)[2 * r]'(by omega)
      set e1 := (walkEdges vs)[2 * r + 1]'hr
      have he0A : e0 ∈ allocEdges A := (hedge_in_A (by omega)).2 (by omega)
      have he1nA : e1 ∉ allocEdges A := fun h => by have := (hedge_in_A hr).1 h; omega
      have he0K : e0 ∈ K := (hK_iff e0).2 ⟨2 * r, by omega, rfl⟩
      have hforce : ∀ z, ((z, g) ∈ allocEdges A ∧ (z, g) ∉ K ∨ (z, g) ∈ K ∧ (z, g) ∉ allocEdges A) →
          z = e1.1 := by
        intro z hz
        rcases hz with ⟨hzA, hznK⟩ | ⟨hzK, hznA⟩
        · have hz_eq : z = e0.1 :=
            A.eq_of_mem_bundle (mem_allocEdges.1 hzA) (hg0 ▸ mem_allocEdges.1 he0A)
          exfalso
          have hpair : (z, g) = e0 := Prod.ext hz_eq hg0.symm
          exact hznK (hpair ▸ he0K)
        · obtain ⟨k, hk, hke⟩ := (hK_iff (z, g)).1 hzK
          rcases hunq k hk (by rw [hke]) with rfl | rfl
          · exact absurd (hke ▸ he0A) hznA
          · exact (congrArg Prod.fst hke).symm
      exact (hforce x hx).trans (hforce y hy).symm
    · push Not at hgK
      have hxA : (x, g) ∈ allocEdges A := hx.elim And.left fun h => absurd h.1 (hgK x)
      have hyA : (y, g) ∈ allocEdges A := hy.elim And.left fun h => absurd h.1 (hgK y)
      exact A.eq_of_mem_bundle (mem_allocEdges.1 hxA) (mem_allocEdges.1 hyA)
  let A' := toggleEdges A K huniq
  have hbundle_eq : ∀ k : Fin n,
      (k = j → ∃ g ∈ A.bundle j, W.weight j g = p ∧ A'.bundle j = A.bundle j \ {g}) ∧
      (k = i → ∃ g ∉ A.bundle i, W.weight i g = p ∧ A'.bundle i = insert g (A.bundle i)) ∧
      (k ≠ j → k ≠ i →
        A'.bundle k = A.bundle k ∨
        ∃ gOut ∈ A.bundle k, ∃ gIn ∉ A.bundle k,
          W.weight k gOut = p ∧ W.weight k gIn = p ∧
          A'.bundle k = insert gIn (A.bundle k \ {gOut})) := by
    intro k
    have hA'_mem (g : Fin m) :
        g ∈ A'.bundle k ↔ (g ∈ A.bundle k ∧ (k, g) ∉ K) ∨ ((k, g) ∈ K ∧ g ∉ A.bundle k) := by
      rw [← mem_allocEdges, allocEdges_toggleEdges, Finset.mem_symmDiff, mem_allocEdges]
    by_cases hk_vs : Sum.inl k ∈ vs
    · rw [List.mem_iff_getElem] at hk_vs
      obtain ⟨idx, hidx, hvs_idx⟩ := hk_vs
      have hidx_even : idx % 2 = 0 := by
        have ha := isAgent_getElem_of_walk hw hidx
        rw [hvs_idx, hvs0] at ha
        simp only [isAgent] at ha
        by_contra hodd
        simp [hodd] at ha
      have hk_edges (g : Fin m) : (k, g) ∈ K ↔
          (∃ h1 : idx < (walkEdges vs).length, (walkEdges vs)[idx]'h1 = (k, g)) ∨
          (∃ _ : 0 < idx, (walkEdges vs)[idx - 1]'(by omega) = (k, g)) := by
        rw [hK_iff]
        constructor
        · rintro ⟨q, hq, hqe⟩
          have hep := hedge_endpoints hq
          by_cases hqm : q % 2 = 0
          · rw [ite_eq_left hqm] at hep
            have hq_idx : q = idx := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
              (a₁ := ⟨q, by omega⟩) (a₂ := ⟨idx, hidx⟩)
              (by dsimp only; exact hep.1.trans (by rw [hqe, hvs_idx])))
            subst hq_idx
            exact Or.inl ⟨hq, hqe⟩
          · rw [ite_eq_right hqm] at hep
            have hq_idx : q + 1 = idx := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
              (a₁ := ⟨q + 1, by omega⟩) (a₂ := ⟨idx, hidx⟩)
              (by dsimp only; exact hep.2.trans (by rw [hqe, hvs_idx])))
            have hqm1 : idx - 1 = q := by omega
            exact Or.inr ⟨by omega, by simp [hqm1, hqe]⟩
        · rintro (⟨h1, he⟩ | ⟨_, he⟩)
          · exact ⟨idx, h1, he⟩
          · exact ⟨idx - 1, by omega, he⟩
      refine ⟨?_, ?_, ?_⟩
      · intro hkj
        subst hkj
        have hidx0 : idx = 0 := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
          (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨0, by omega⟩) (hvs_idx.trans hvs0.symm))
        subst hidx0
        set e0 := (walkEdges vs)[0]'(by omega)
        have he0_fst : e0.1 = k := by
          have hep := hedge_endpoints (k := 0) (by omega)
          rw [ite_eq_left (by omega), hvs0] at hep
          exact (Sum.inl.inj hep.1).symm
        have he0_A : e0.2 ∈ A.bundle k := by
          have hm : e0.2 ∈ A.bundle e0.1 := mem_allocEdges.1 he0_mem
          rwa [he0_fst] at hm
        have he0_H : W.weight k e0.2 = p := by
          have := hheavy e0 (List.getElem_mem _); rwa [he0_fst] at this
        refine ⟨e0.2, he0_A, he0_H, ?_⟩
        ext g
        rw [hA'_mem, Finset.mem_sdiff, Finset.mem_singleton, hk_edges]
        constructor
        · rintro (⟨hgA, hnotK⟩ | ⟨hK, hgnA⟩)
          · exact ⟨hgA, fun hge => hnotK (Or.inl ⟨by omega, Prod.ext he0_fst hge.symm⟩)⟩
          · rcases hK with ⟨_, he⟩ | ⟨h0, _⟩
            · have hge : g = e0.2 := (congrArg Prod.snd he).symm
              exact absurd (hge ▸ he0_A) hgnA
            · omega
        · rintro ⟨hgA, hgne⟩
          left
          refine ⟨hgA, ?_⟩
          rintro (⟨_, he⟩ | ⟨h0, _⟩)
          · exact hgne (congrArg Prod.snd he).symm
          · omega
      · intro hki
        subst hki
        have hidxL : idx = (walkEdges vs).length := by
          have := Fin.mk.inj (List.nodup_iff_injective_getElem.1 hnd
            (a₁ := ⟨idx, hidx⟩) (a₂ := ⟨vs.length - 1, by omega⟩) (hvs_idx.trans hvslast.symm))
          omega
        set eL := (walkEdges vs)[idx - 1]'(by omega)
        have heL_fst : eL.1 = k := by
          have hep := hedge_endpoints (k := idx - 1) (by omega)
          rw [ite_eq_right (by omega)] at hep
          have h1 : vs[idx - 1 + 1]'(by omega) = Sum.inl k := by
            have : idx - 1 + 1 = idx := by omega
            simp [this, hvs_idx]
          rw [h1] at hep
          exact (Sum.inl.inj hep.2).symm
        have heL_nA : eL.2 ∉ A.bundle k := by
          intro hmem
          have h1 : eL ∈ allocEdges A := mem_allocEdges.2 (heL_fst.symm ▸ hmem)
          have := (hedge_in_A (k := idx - 1) (by omega)).1 h1
          omega
        have heL_H : W.weight k eL.2 = p := by
          have := hheavy eL (List.getElem_mem _); rwa [heL_fst] at this
        refine ⟨eL.2, heL_nA, heL_H, ?_⟩
        ext g
        rw [hA'_mem, Finset.mem_insert, hk_edges]
        constructor
        · rintro (⟨hgA, _⟩ | ⟨hK, _⟩)
          · exact Or.inr hgA
          · rcases hK with ⟨h1, _⟩ | ⟨_, he⟩
            · omega
            · exact Or.inl (congrArg Prod.snd he).symm
        · rintro (rfl | hgA)
          · exact Or.inr ⟨Or.inr ⟨by omega, Prod.ext heL_fst rfl⟩, heL_nA⟩
          · left
            refine ⟨hgA, ?_⟩
            rintro (⟨h1, _⟩ | ⟨_, he⟩)
            · omega
            · exact heL_nA ((congrArg Prod.snd he).symm ▸ hgA)
      · intro hkj hki
        right
        have hpos : 0 < idx := by
          by_contra h0
          have hidx0 : idx = 0 := by omega
          subst hidx0
          exact hkj (Sum.inl.inj (hvs_idx.symm.trans hvs0))
        have hltL : idx < (walkEdges vs).length := by
          by_contra hge
          have hidxL : idx = vs.length - 1 := by omega
          exact hki (Sum.inl.inj (hvs_idx.symm.trans (hidxL ▸ hvslast)))
        set eOut := (walkEdges vs)[idx]'hltL
        set eIn := (walkEdges vs)[idx - 1]'(by omega)
        have heOut_fst : eOut.1 = k := by
          have hep := hedge_endpoints hltL
          rw [ite_eq_left hidx_even, hvs_idx] at hep
          exact (Sum.inl.inj hep.1).symm
        have heIn_fst : eIn.1 = k := by
          have hep := hedge_endpoints (k := idx - 1) (by omega)
          rw [ite_eq_right (by omega)] at hep
          have h1 : vs[idx - 1 + 1]'(by omega) = Sum.inl k := by
            have : idx - 1 + 1 = idx := by omega
            simp [this, hvs_idx]
          rw [h1] at hep
          exact (Sum.inl.inj hep.2).symm
        have heOut_A : eOut.2 ∈ A.bundle k := by
          have hm : eOut.2 ∈ A.bundle eOut.1 := mem_allocEdges.1 ((hedge_in_A hltL).2 hidx_even)
          rwa [heOut_fst] at hm
        have heIn_nA : eIn.2 ∉ A.bundle k := by
          intro hmem
          have h1 : eIn ∈ allocEdges A := mem_allocEdges.2 (heIn_fst.symm ▸ hmem)
          have := (hedge_in_A (k := idx - 1) (by omega)).1 h1
          omega
        have heOut_H : W.weight k eOut.2 = p := by
          have := hheavy eOut (List.getElem_mem _); rwa [heOut_fst] at this
        have heIn_H : W.weight k eIn.2 = p := by
          have := hheavy eIn (List.getElem_mem _); rwa [heIn_fst] at this
        refine ⟨eOut.2, heOut_A, eIn.2, heIn_nA, heOut_H, heIn_H, ?_⟩
        ext g
        rw [hA'_mem, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, hk_edges]
        constructor
        · rintro (⟨hgA, hnotK⟩ | ⟨hK, hgnA⟩)
          · right
            exact ⟨hgA, fun hge => hnotK (Or.inl ⟨hltL, Prod.ext heOut_fst hge.symm⟩)⟩
          · rcases hK with ⟨_, he⟩ | ⟨_, he⟩
            · have hge : g = eOut.2 := (congrArg Prod.snd he).symm
              exact absurd (hge ▸ heOut_A) hgnA
            · exact Or.inl (congrArg Prod.snd he).symm
        · rintro (rfl | ⟨hgA, hgne⟩)
          · exact Or.inr ⟨Or.inr ⟨hpos, Prod.ext heIn_fst rfl⟩, heIn_nA⟩
          · left
            refine ⟨hgA, ?_⟩
            rintro (⟨_, he⟩ | ⟨_, he⟩)
            · exact hgne (congrArg Prod.snd he).symm
            · exact heIn_nA ((congrArg Prod.snd he).symm ▸ hgA)
    · have hk_not_K (g : Fin m) : (k, g) ∉ K := by
        intro hmem
        obtain ⟨q, hq, hqe⟩ := (hK_iff (k, g)).1 hmem
        have hep := hedge_endpoints hq
        by_cases hqm : q % 2 = 0
        · rw [ite_eq_left hqm, hqe] at hep
          exact hk_vs (hep.1 ▸ List.getElem_mem _)
        · rw [ite_eq_right hqm, hqe] at hep
          exact hk_vs (hep.2 ▸ List.getElem_mem _)
      have hEq : A'.bundle k = A.bundle k := by
        ext g; rw [hA'_mem]; simp [hk_not_K g]
      refine ⟨fun hkj => absurd (hkj ▸ hvs0 ▸ List.getElem_mem _) hk_vs,
        fun hki => absurd (hki ▸ hvslast ▸ List.getElem_mem _) hk_vs,
        fun _ _ => Or.inl hEq⟩
  refine ⟨A', ?_, ?_, hji, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext g
    simp only [BundleAllocation.mem_allocatedGoods, ← mem_allocEdges, A', allocEdges_toggleEdges,
      Finset.mem_symmDiff]
    by_cases hgK : ∃ a, (a, g) ∈ K
    · obtain ⟨a, ha⟩ := hgK
      obtain ⟨r, hr, hg0, hg1, _⟩ := hgood_pair ha
      set e0 := (walkEdges vs)[2 * r]'(by omega)
      set e1 := (walkEdges vs)[2 * r + 1]'hr
      have he0A : e0 ∈ allocEdges A := (hedge_in_A (by omega)).2 (by omega)
      have he1nA : e1 ∉ allocEdges A := fun h => by have := (hedge_in_A hr).1 h; omega
      have he1K : e1 ∈ K := (hK_iff e1).2 ⟨2 * r + 1, hr, rfl⟩
      exact ⟨fun _ => ⟨e0.1, hg0 ▸ he0A⟩, fun _ => ⟨e1.1, Or.inr ⟨hg1 ▸ he1K, hg1 ▸ he1nA⟩⟩⟩
    · push Not at hgK
      constructor
      · rintro ⟨a, ha | ha⟩
        · exact ⟨a, ha.1⟩
        · exact absurd ha.1 (hgK a)
      · rintro ⟨a, ha⟩
        exact ⟨a, Or.inl ⟨ha, hgK a⟩⟩
  · intro hHA
    rw [isHeavyOnly_iff]
    intro a g hg
    have hmem : (a, g) ∈ symmDiff (allocEdges A) K := by
      have := mem_allocEdges.2 hg; rwa [allocEdges_toggleEdges] at this
    rw [Finset.mem_symmDiff] at hmem
    rcases hmem with ⟨hA, _⟩ | ⟨hK, _⟩
    · exact isHeavyOnly_iff.1 hHA a g (mem_allocEdges.1 hA)
    · exact hheavy (a, g) (List.mem_toFinset.1 hK)
  · obtain ⟨g, hgA, hgH, hEq⟩ := (hbundle_eq j).1 rfl
    rw [hEq, ← W.bundleVal_sdiff_singleton_add hgA, hgH]; ring
  · obtain ⟨g, hgnA, hgH, hEq⟩ := (hbundle_eq i).2.1 rfl
    rw [hEq, W.bundleVal_insert hgnA, hgH]
  · intro k hkj hki
    rcases (hbundle_eq k).2.2 hkj hki with hEq | ⟨gOut, hOut, gIn, hIn, hOutH, hInH, hEq⟩
    · rw [hEq]
    · have hIn_sdiff : gIn ∉ A.bundle k \ {gOut} := fun h => hIn (Finset.mem_sdiff.1 h).1
      rw [hEq, W.bundleVal_insert hIn_sdiff, hInH, ← W.bundleVal_sdiff_singleton_add hOut, hOutH]
  · obtain ⟨g, hgA, _, hEq⟩ := (hbundle_eq j).1 rfl
    rw [hEq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgA), Finset.card_singleton]
    have := Finset.card_pos.2 ⟨g, hgA⟩; omega
  · obtain ⟨g, hgnA, _, hEq⟩ := (hbundle_eq i).2.1 rfl
    rw [hEq, Finset.card_insert_of_notMem hgnA]
  · intro k hkj hki
    rcases (hbundle_eq k).2.2 hkj hki with hEq | ⟨gOut, hOut, gIn, hIn, _, _, hEq⟩
    · rw [hEq]
    · have hIn_sdiff : gIn ∉ A.bundle k \ {gOut} := fun h => hIn (Finset.mem_sdiff.1 h).1
      rw [hEq, Finset.card_insert_of_notMem hIn_sdiff,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hOut), Finset.card_singleton]
      have := Finset.card_pos.2 ⟨gOut, hOut⟩; omega

end AugmentPath

/-! ### Cycle extraction from any repeated vertex in an edge-simple alternating walk -/

section CycleExtraction

variable {n m : ℕ}

/-- Any bipartite alternating walk in `A ⊕ B` with `Nodup` edges whose vertex list has a repeated
vertex contains a vertex-simple alternating cycle `IsTwoAllocAltCycle A B`. -/
theorem exists_cycle_of_not_nodup_vertices {A B : BundleAllocation n m}
    {vs : List (Fin n ⊕ Fin m)}
    (hw : IsBipartiteWalk vs)
    (hnd_e : (walkEdges vs).Nodup)
    (hsd : ∀ e ∈ walkEdges vs, e ∈ symmDiffEdges A B)
    (halt : EdgesAlternate (allocEdges A \ allocEdges B) (walkEdges vs))
    (hrep : ¬ vs.Nodup) :
    ∃ cyc : List (Fin n ⊕ Fin m), IsTwoAllocAltCycle A B cyc := by
  classical
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ (p : ℕ) (hp : p + d < vs.length),
      vs[p]'(by omega) = vs[p + d]'hp := by
    rw [List.nodup_iff_injective_getElem] at hrep
    simp only [Function.Injective] at hrep
    push Not at hrep
    obtain ⟨a, b, hEq, hne⟩ := hrep
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨b.1 - a.1, by omega, a.1, by omega, by convert hEq using 2; omega⟩
    · exact ⟨a.1 - b.1, by omega, b.1, by omega, by convert hEq.symm using 2; omega⟩
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ (p : ℕ) (hp : p + d < vs.length),
      vs[p]'(by omega) = vs[p + d]'hp := Nat.find_spec hex
  have hd_min : ∀ d', d' < d → ¬ (0 < d' ∧ ∃ (p : ℕ) (hp : p + d' < vs.length),
      vs[p]'(by omega) = vs[p + d']'hp) := fun d' hd' => Nat.find_min hex hd'
  obtain ⟨hd_pos, p, hp, hpq⟩ := hd_spec
  have hd_even : d % 2 = 0 := by
    have ha1 := isAgent_getElem_of_walk hw (k := p) (by omega)
    have ha2 := isAgent_getElem_of_walk hw (k := p + d) hp
    rw [hpq] at ha1
    have h12 := ha1.symm.trans ha2
    cases h0 : isAgent (vs[0]'(by omega)) <;>
      by_cases hp2 : p % 2 = 0 <;> by_cases hpd2 : (p + d) % 2 = 0 <;>
      simp [h0, hp2, hpd2] at h12 <;> omega
  have hlen_e := walkEdges_length_of_walk hw
  have hd_ge4 : 4 ≤ d := by
    by_contra hlt4
    have hd2 : d = 2 := by omega
    have he1 := walkEdges_getElem_of_walk hw (k := p) (by omega)
    have he2 := walkEdges_getElem_of_walk hw (k := p + 1) (by omega)
    have hpq2 : vs[p]'(by omega) = vs[p + 2]'(by omega) := by convert hpq using 2; omega
    rw [← hpq2, bipEdge_comm] at he2
    have heEq : (walkEdges vs)[p]'(by omega) = (walkEdges vs)[p + 1]'(by omega) :=
      Option.some.inj (he1.symm.trans he2)
    have hidx := List.nodup_iff_injective_getElem.1 hnd_e
      (a₁ := ⟨p, by omega⟩) (a₂ := ⟨p + 1, by omega⟩) heEq
    have := Fin.mk.inj hidx
    omega
  let cyc := (vs.drop p).take d
  have hcyc_len : cyc.length = d := by
    simp only [cyc, List.length_take, List.length_drop]; omega
  have hcyc_get : ∀ (k : ℕ) (hk : k < d),
      cyc[k]'(by omega) = vs[p + k]'(by omega) := fun k _ => by simp [cyc]
  have hcyc_nd : cyc.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have ha := hcyc_get a.1 (by omega)
      have hb := hcyc_get b.1 (by omega)
      exact hd_min (b.1 - a.1) (by omega) ⟨by omega, p + a.1, by omega, by
        have hadd : p + b.1 = p + a.1 + (b.1 - a.1) := by omega
        calc vs[p + a.1]'(by omega) = cyc[a.1] := ha.symm
          _ = cyc[b.1] := hab
          _ = vs[p + b.1]'(by omega) := hb
          _ = vs[p + a.1 + (b.1 - a.1)]'(by omega) := by congr 1⟩
    · have ha := hcyc_get a.1 (by omega)
      have hb := hcyc_get b.1 (by omega)
      exact hd_min (a.1 - b.1) (by omega) ⟨by omega, p + b.1, by omega, by
        have hadd : p + a.1 = p + b.1 + (a.1 - b.1) := by omega
        calc vs[p + b.1]'(by omega) = cyc[b.1] := hb.symm
          _ = cyc[a.1] := hab.symm
          _ = vs[p + a.1]'(by omega) := ha
          _ = vs[p + b.1 + (a.1 - b.1)]'(by omega) := by congr 1⟩
  let u := vs[p]'(by omega)
  have hhead : cyc.head? = some u := by
    have hne : cyc ≠ [] := by intro h; rw [h] at hcyc_len; simp at hcyc_len; omega
    rw [List.head?_eq_some_head hne, List.head_eq_getElem]
    exact congrArg some (by simpa [u] using hcyc_get 0 (by omega))
  let es' := ((walkEdges vs).drop p).take d
  have hes'_len : es'.length = d := by
    simp only [es', List.length_take, List.length_drop]; omega
  have hcyc_u_get : ∀ (k : ℕ) (hk : k ≤ d),
      (cyc ++ [u])[k]'(by simp [hcyc_len]; omega) = vs[p + k]'(by omega) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [List.getElem_append_right (by omega)]
      have : d - cyc.length = 0 := by omega
      simp [this, u, hpq]
    · rw [List.getElem_append_left (by omega)]
      exact hcyc_get k hlt
  have hstep_cyc : ∀ (k : ℕ) (hk : k < es'.length),
      bipEdge ((cyc ++ [u])[k]'(by simp [hcyc_len]; omega))
        ((cyc ++ [u])[k + 1]'(by simp [hcyc_len]; omega)) = some (es'[k]'hk) := by
    intro k hk
    rw [hcyc_u_get k (by omega), hcyc_u_get (k + 1) (by omega)]
    have : es'[k]'hk = (walkEdges vs)[p + k]'(by omega) := by simp [es']
    rw [this]
    have hadd : p + (k + 1) = (p + k) + 1 := by omega
    convert walkEdges_getElem_of_walk hw (k := p + k) (by omega) using 2
  obtain ⟨hw_cyc, he_cyc⟩ :=
    isBipartiteWalk_of_getElem (cyc ++ [u]) es' (by simp [hcyc_len, hes'_len]) hstep_cyc
  have hsd_cyc : ∀ e ∈ es', e ∈ symmDiffEdges A B := fun e he =>
    hsd e (List.mem_of_mem_drop (List.mem_of_mem_take he))
  have halt_cyc : EdgesAlternate (allocEdges A \ allocEdges B) es' :=
    edgesAlternate_of_getElem es' fun k hk => by
      have h1 : es'[k]'(by omega) = (walkEdges vs)[p + k]'(by omega) := by simp [es']
      have h2 : es'[k + 1]'hk = (walkEdges vs)[p + k + 1]'(by omega) := by
        simp only [es', List.getElem_take, List.getElem_drop]; congr 1
      rw [h1, h2]
      exact edgesAlternate_getElem halt (k := p + k) (by omega)
  refine ⟨cyc, isTwoAllocAltCycle_iff.2 ⟨by omega, hcyc_nd, u, hhead, hw_cyc,
    he_cyc ▸ hsd_cyc, he_cyc ▸ halt_cyc, ?_⟩⟩
  rw [he_cyc]
  have hes'_ne : es' ≠ [] := by intro h; rw [h] at hes'_len; simp at hes'_len; omega
  refine ⟨es'[0]'(by omega), es'[d - 1]'(by omega), ?_, ?_, ?_⟩
  · rw [List.head?_eq_some_head hes'_ne, List.head_eq_getElem]
  · rw [List.getLast?_eq_some_getLast hes'_ne, List.getLast_eq_getElem]
    congr 1; simp [hes'_len]
  · have hp_last := edgesAlternate_parity halt_cyc (k := d - 1) (by omega)
    have hodd : (d - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ite_false] at hp_last
    tauto

end CycleExtraction

end Papers.arxiv_2106_14816
