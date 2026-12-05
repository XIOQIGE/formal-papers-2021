module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Nöllenburg, Anaïs Villedieu, Jules
   Wulms, "Layered Area-Proportional Rectangle Contact Representations", arXiv:2108.10711,
   https://arxiv.org/abs/2108.10711. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10711.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Constraint DAG, Bellman–Ford Compactification, and Gap-Preserving Tightening

Auxiliary structural theorems for `arXiv:2108.10711`:

1. The validity constraints (`NoHorizOverlap`, `F_L`, `F_R`) form a directed acyclic graph
   `ConstraintArc` on `G.Vertex`.
2. A general Bellman–Ford bounded-solution theorem (`exists_diffSystem_solution_head_bounded`) on
   any finite type `α`: any feasible difference-constraint system with head-bounded negative edge
   weights admits a solution bounded in `[-∑ lb, 0]`.
3. As corollaries:
   - every layered graph admits a valid representation fitting inside `[0, G.totalWidth]`
     (`exists_valid_fitsInBox_totalWidth`);
   - every valid representation `R` can be compactified by component-tightening shifts into a valid
     representation `R'` fitting inside `[0, G.totalWidth]` with
     `R'.totalGapLength ≤ R.totalGapLength` (`exists_valid_fitsInBox_le_totalGap`).

## Main results

* `Papers.arxiv_2108_10711.constraintArc_acyclic`: `ConstraintArc G` has no directed cycles.
* `Papers.arxiv_2108_10711.exists_diffSystem_solution_head_bounded`: Bellman–Ford existence of a
  bounded solution to any feasible head-bounded difference-constraint system.
* `Papers.arxiv_2108_10711.exists_valid_fitsInBox_totalWidth`: every layered graph admits a
  valid representation inside `[0, G.totalWidth]`.
* `Papers.arxiv_2108_10711.exists_valid_fitsInBox_le_totalGap`: component-tightening
  compactification preserving validity and non-increasing total gap length.
-/

public section

namespace Papers.arxiv_2108_10711

open Finset

/-! ### Validity constraint graph and acyclicity -/

/-- A directed validity constraint arc `u → v`, representing the inequality
`x u + w u ≤ x v` (either horizontal adjacency, `F_L`, or `F_R`). -/
def ConstraintArc (G : LayeredGraph) (u v : G.Vertex) : Prop :=
  (∃ e : G.HorizEdge, u = G.horizLeft e ∧ v = G.horizRight e) ∨
  (∃ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))),
    G.isFL s j j' ∧ u = ⟨G.stripTop s, j'⟩ ∧ v = ⟨G.stripBot s, j⟩) ∨
  (∃ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
    (j' : Fin (G.layerSize (G.stripTop s))),
    G.isFR s j j' ∧ u = ⟨G.stripBot s, j⟩ ∧ v = ⟨G.stripTop s, j'⟩)

/-- A representation is valid iff it satisfies `x u + w u ≤ x v` on every `ConstraintArc u v`. -/
theorem isValid_iff_constraintArc {G : LayeredGraph} (R : Representation G) :
    R.IsValid ↔ ∀ u v : G.Vertex, ConstraintArc G u v → R.rightX u ≤ R.x v := by
  constructor
  · intro hR u v harc
    rcases harc with ⟨e, rfl, rfl⟩ | ⟨s, j, j', hfl, rfl, rfl⟩ | ⟨s, j, j', hfr, rfl, rfl⟩
    · exact (Representation.noHorizOverlap_iff R).1 hR.noHorizOverlap e
    · exact hR.fl s j j' hfl
    · exact hR.fr s j j' hfr
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [Representation.noHorizOverlap_iff]
      intro e
      exact h _ _ (Or.inl ⟨e, rfl, rfl⟩)
    · intro s j j' hfl
      exact h _ _ (Or.inr (Or.inl ⟨s, j, j', hfl, rfl, rfl⟩))
    · intro s j j' hfr
      exact h _ _ (Or.inr (Or.inr ⟨s, j, j', hfr, rfl, rfl⟩))

private lemma vertex_ext {G : LayeredGraph} {u v : G.Vertex}
    (h1 : u.1 = v.1) (h2 : u.2.1 = v.2.1) : u = v := by
  obtain ⟨ui, uj⟩ := u
  obtain ⟨vi, vj⟩ := v
  dsimp at h1 h2
  subst h1
  exact congrArg (Sigma.mk ui) (Fin.ext h2)

private lemma constraintArc_layer_diff {G : LayeredGraph} {u v : G.Vertex}
    (h : ConstraintArc G u v) :
    (u.1 = v.1 ∧ u.2.1 + 1 = v.2.1) ∨
    (∃ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
      (j' : Fin (G.layerSize (G.stripTop s))),
      G.isFL s j j' ∧ u = ⟨G.stripTop s, j'⟩ ∧ v = ⟨G.stripBot s, j⟩) ∨
    (∃ (s : Fin (G.numLayers - 1)) (j : Fin (G.layerSize (G.stripBot s)))
      (j' : Fin (G.layerSize (G.stripTop s))),
      G.isFR s j j' ∧ u = ⟨G.stripBot s, j⟩ ∧ v = ⟨G.stripTop s, j'⟩) := by
  rcases h with ⟨⟨i, j⟩, rfl, rfl⟩ | hfl | hfr
  · left
    rw [LayeredGraph.horizLeft_mk, LayeredGraph.horizRight_mk]
    exact ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl hfl)
  · exact Or.inr (Or.inr hfr)

private lemma list_split_first_layer {G : LayeredGraph} (m : ℕ) :
    ∀ (L : List G.Vertex),
      (∀ v ∈ L, m ≤ v.1.1) →
      (∃ v ∈ L, v.1.1 = m) →
      ∃ (pref : List G.Vertex) (r : G.Vertex) (suf : List G.Vertex),
        L = pref ++ r :: suf ∧ (∀ v ∈ pref, m + 1 ≤ v.1.1) ∧ r.1.1 = m
  | [], _, ⟨v, hv, _⟩ => by simp at hv
  | x :: xs, hge, hex => by
    by_cases hx : x.1.1 = m
    · exact ⟨[], x, xs, rfl, by simp, hx⟩
    · have hxge : m + 1 ≤ x.1.1 := by have := hge x (by simp); omega
      have hex_xs : ∃ v ∈ xs, v.1.1 = m := by
        rcases hex with ⟨v, hv, hvm⟩
        rcases List.mem_cons.1 hv with rfl | hmem
        · exact absurd hvm hx
        · exact ⟨v, hmem, hvm⟩
      obtain ⟨pref, r, suf, hEq, hpref, hr⟩ :=
        list_split_first_layer m xs (fun v hv ↦ hge v (List.mem_cons_of_mem _ hv)) hex_xs
      refine ⟨x :: pref, r, suf, by simp [hEq], ?_, hr⟩
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hmem
      · exact hxge
      · exact hpref v hmem

/-- Helper: split a nonempty list into `init ++ [last]`. -/
private lemma list_ne_nil_concat {α : Type*} {L : List α} (h : L ≠ []) :
    ∃ (init : List α) (x : α), L = init ++ [x] := by
  rcases List.eq_nil_or_concat L with rfl | ⟨init, x, rfl⟩
  · exact absurd rfl h
  · exact ⟨init, x, List.concat_eq_append⟩

/-- Any nonempty directed path in `ConstraintArc G` staying in layers `≥ m` that starts and ends
on layer `m` strictly increases the column index. -/
private lemma constraint_excursion_lt (G : LayeredGraph) :
    ∀ (d : ℕ) (m : ℕ) (hm : m < G.numLayers) (n : ℕ) (p : List G.Vertex),
      G.numLayers - m = d →
      p.length = n →
      p.IsChain (ConstraintArc G) →
      (∀ v ∈ p, m ≤ v.1.1) →
      ∀ (a b : Fin (G.layerSize ⟨m, hm⟩)),
        p.head? = some ⟨⟨m, hm⟩, a⟩ →
        p.getLast? = some ⟨⟨m, hm⟩, b⟩ →
        2 ≤ p.length →
        a.1 < b.1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ihd =>
    intro m hm n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
      intro p hd hn hchain hge a b hhead hlast hlen
      cases p with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => simp at hlen
        | cons w tail =>
          have hu : u = ⟨⟨m, hm⟩, a⟩ := Option.some.inj (by simpa using hhead)
          subst hu
          have hstep : ConstraintArc G ⟨⟨m, hm⟩, a⟩ w :=
            (List.isChain_cons_cons.1 hchain).1
          have hchain_rest : (w :: tail).IsChain (ConstraintArc G) :=
            (List.isChain_cons_cons.1 hchain).2
          have hge_rest : ∀ v ∈ w :: tail, m ≤ v.1.1 :=
            fun v hv ↦ hge v (List.mem_cons_of_mem _ hv)
          rcases constraintArc_layer_diff hstep with
            ⟨hlay, hcol⟩ | ⟨s, j, j', _, hu_eq, hw_eq⟩ | ⟨s, j, j', hfr, hu_eq, hw_eq⟩
          · -- Horizontal step on layer `m`.
            have hw_lay : w.1 = ⟨m, hm⟩ := hlay.symm
            obtain ⟨wi, wj⟩ := w
            dsimp at hw_lay hcol
            subst hw_lay
            cases tail with
            | nil =>
              have hwb : (⟨⟨m, hm⟩, wj⟩ : G.Vertex) = ⟨⟨m, hm⟩, b⟩ :=
                Option.some.inj (by simpa using hlast)
              have hcol2 : wj.1 = b.1 := congrArg (fun x : G.Vertex ↦ x.2.1) hwb
              omega
            | cons z tail2 =>
              have hlt2 : wj.1 < b.1 :=
                ihn (⟨⟨m, hm⟩, wj⟩ :: z :: tail2).length (by simp at hn ⊢; omega)
                  (⟨⟨m, hm⟩, wj⟩ :: z :: tail2) hd rfl hchain_rest hge_rest wj b
                  rfl (by simpa using hlast) (by simp)
              omega
          · -- `F_L` step goes down from `s + 1` to `s`, impossible since `m ≤ w.1.1`.
            have hm_eq : m = s.1 + 1 := congrArg (fun x : G.Vertex ↦ x.1.1) hu_eq
            have hw_eq1 : w.1.1 = s.1 := congrArg (fun x : G.Vertex ↦ x.1.1) hw_eq
            have hw_ge : m ≤ w.1.1 := hge w (by simp)
            omega
          · -- `F_R` step goes up from layer `m` to layer `m + 1`.
            have hs_eq : s.1 = m := (congrArg (fun x : G.Vertex ↦ x.1.1) hu_eq).symm
            have ha_eq : a.1 = j.1 := congrArg (fun x : G.Vertex ↦ x.2.1) hu_eq
            have hw_lay : w.1.1 = m + 1 := by
              have := congrArg (fun x : G.Vertex ↦ x.1.1) hw_eq
              rw [LayeredGraph.stripTop_val] at this
              omega
            have hlast_w : (w :: tail).getLast? = some ⟨⟨m, hm⟩, b⟩ := by
              simpa [List.getLast?_cons_cons] using hlast
            have hex_return : ∃ v ∈ w :: tail, v.1.1 = m :=
              ⟨⟨⟨m, hm⟩, b⟩, List.mem_of_getLast? hlast_w, rfl⟩
            obtain ⟨pref, r, suf, hEq, hpref_ge, hr_lay⟩ :=
              list_split_first_layer m (w :: tail) hge_rest hex_return
            have hpref_ne : pref ≠ [] := by
              intro hnil
              rw [hnil, List.nil_append] at hEq
              have hwr : w = r := (List.cons.inj hEq).1
              have : w.1.1 = r.1.1 := congrArg (fun x : G.Vertex ↦ x.1.1) hwr
              omega
            obtain ⟨prefInit, y, hpref_eq⟩ := list_ne_nil_concat hpref_ne
            have hchain_app : (pref ++ r :: suf).IsChain (ConstraintArc G) := by
              rwa [← hEq]
            have hchain_pref : pref.IsChain (ConstraintArc G) :=
              (List.isChain_append.1 hchain_app).1
            have hyr : ConstraintArc G y r := by
              have h1 := (List.isChain_append.1 hchain_app).2.2
              exact h1 y (by rw [hpref_eq]; simp) r (by simp)
            have hy_ge : m + 1 ≤ y.1.1 := hpref_ge y (by rw [hpref_eq]; simp)
            rcases constraintArc_layer_diff hyr with
              ⟨hlay_yr, _⟩ | ⟨s2, j2, j2', hfl2, hy_eq, hr_eq⟩ | ⟨s2, _, _, _, hy_eq, hr_eq⟩
            · have : y.1.1 = r.1.1 := congrArg Fin.val hlay_yr
              omega
            · have hs2_eq : s2.1 = m := by
                have := congrArg (fun x : G.Vertex ↦ x.1.1) hr_eq
                rw [LayeredGraph.stripBot_val] at this
                omega
              have hs_same : s2 = s := Fin.ext (hs2_eq.trans hs_eq.symm)
              subst s2
              have hj'_le_j2' : j'.1 ≤ j2'.1 := by
                by_cases hlen1 : pref.length = 1
                · cases prefInit with
                  | nil =>
                    have hEq2 : w :: tail = y :: r :: suf := by simpa [hpref_eq] using hEq
                    have hwy : w = y := (List.cons.inj hEq2).1
                    have hjj : (⟨G.stripTop s, j'⟩ : G.Vertex) = ⟨G.stripTop s, j2'⟩ :=
                      hw_eq.symm.trans (hwy.trans hy_eq)
                    have : j'.1 = j2'.1 := by
                      simpa using congrArg (fun x : G.Vertex ↦ x.2.1) hjj
                    omega
                  | cons _ _ =>
                    simp [hpref_eq] at hlen1
                · have hlen2 : 2 ≤ pref.length := by
                    have : 0 < pref.length := List.length_pos_iff.2 hpref_ne
                    omega
                  have hm1 : m + 1 < G.numLayers := by omega
                  have hhead_pref : pref.head? = some w := by
                    cases pref with
                    | nil => exact absurd rfl hpref_ne
                    | cons p0 ps =>
                      simp only [List.cons_append] at hEq
                      have : w = p0 := (List.cons.inj hEq).1
                      simp [this]
                  have hlast_pref : pref.getLast? = some y := by
                    rw [hpref_eq, List.getLast?_append_of_ne_nil _ (by simp)]
                    simp
                  have hEqTop : G.stripTop s = ⟨m + 1, hm1⟩ := Fin.ext (by
                    rw [LayeredGraph.stripTop_val]; dsimp; omega)
                  let a1 : Fin (G.layerSize ⟨m + 1, hm1⟩) :=
                    ⟨j'.1, by rw [← hEqTop]; exact j'.2⟩
                  let b1 : Fin (G.layerSize ⟨m + 1, hm1⟩) :=
                    ⟨j2'.1, by rw [← hEqTop]; exact j2'.2⟩
                  have hw1 : w = ⟨⟨m + 1, hm1⟩, a1⟩ :=
                    hw_eq.trans (vertex_ext hEqTop rfl)
                  have hy1 : y = ⟨⟨m + 1, hm1⟩, b1⟩ :=
                    hy_eq.trans (vertex_ext hEqTop rfl)
                  have hlt1 := ihd (G.numLayers - (m + 1)) (by omega) (m + 1) hm1
                    pref.length pref rfl rfl hchain_pref hpref_ge a1 b1
                    (hhead_pref.trans (congrArg some hw1))
                    (hlast_pref.trans (congrArg some hy1)) hlen2
                  exact Nat.le_of_lt hlt1
              have hfr' : j'.1 = ((G.strip s).hi j).1 + 1 := (G.isFR_iff s j j').1 hfr
              have hfl2' : j2'.1 + 1 = ((G.strip s).lo j2).1 := (G.isFL_iff s j2 j2').1 hfl2
              have hj_lt_j2 : j.1 < j2.1 := by
                by_contra hcon
                have hle : j2.1 ≤ j.1 := Nat.le_of_not_lt hcon
                have hmono := (G.strip s).lo_mono hle
                have hle2 := (G.strip s).lo_le_hi j
                omega
              let rCol : Fin (G.layerSize ⟨m, hm⟩) :=
                ⟨j2.1, by have hBot : G.stripBot s = ⟨m, hm⟩ := Fin.ext hs_eq
                          rw [← hBot]; exact j2.2⟩
              have hr_eq_m : r = ⟨⟨m, hm⟩, rCol⟩ :=
                hr_eq.trans (vertex_ext (Fin.ext hs_eq) rfl)
              cases suf with
              | nil =>
                have hlast_r : (w :: tail).getLast? = some r := by
                  rw [hEq, List.getLast?_append_of_ne_nil _ (by simp)]
                  simp
                have hrb : r = ⟨⟨m, hm⟩, b⟩ := Option.some.inj (hlast_r.symm.trans hlast_w)
                have hcol_b : j2.1 = b.1 := by
                  have := congrArg (fun x : G.Vertex ↦ x.2.1) (hr_eq_m.symm.trans hrb)
                  simpa [rCol] using this
                omega
              | cons q suf2 =>
                have hchain_suf : (r :: q :: suf2).IsChain (ConstraintArc G) :=
                  (List.isChain_append.1 hchain_app).2.1
                have hge_suf : ∀ v ∈ r :: q :: suf2, m ≤ v.1.1 :=
                  fun v hv ↦ hge_rest v (by rw [hEq]; exact List.mem_append_right _ hv)
                have hlast_suf : (r :: q :: suf2).getLast? = some ⟨⟨m, hm⟩, b⟩ := by
                  rw [hEq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast_w
                  exact hlast_w
                have hlen_lt : (r :: q :: suf2).length < n := by
                  have h1 : (w :: tail).length = pref.length + (r :: q :: suf2).length := by
                    rw [hEq, List.length_append]
                  have h2 : 0 < pref.length := List.length_pos_iff.2 hpref_ne
                  simp only [List.length_cons] at hn h1 ⊢
                  omega
                have hlt_suf : rCol.1 < b.1 :=
                  ihn (r :: q :: suf2).length hlen_lt (r :: q :: suf2) hd rfl
                    hchain_suf hge_suf rCol b (by simp [hr_eq_m]) hlast_suf (by simp)
                dsimp [rCol] at hlt_suf
                omega
            · have : y.1.1 = s2.1 := congrArg (fun x : G.Vertex ↦ x.1.1) hy_eq
              have : r.1.1 = s2.1 + 1 := congrArg (fun x : G.Vertex ↦ x.1.1) hr_eq
              omega

/-- No directed cycle exists in `ConstraintArc G`. -/
theorem constraintArc_acyclic (G : LayeredGraph) (p : List G.Vertex)
    (hchain : p.IsChain (ConstraintArc G)) (hlen : 2 ≤ p.length)
    (v : G.Vertex) (hhead : p.head? = some v) (hlast : p.getLast? = some v) : False := by
  have hne : (p.toFinset).Nonempty :=
    ⟨v, List.mem_toFinset.2 (List.mem_of_head? hhead)⟩
  obtain ⟨u, hu_mem, hu_min⟩ :=
    Finset.exists_min_image p.toFinset (fun x : G.Vertex ↦ x.1.1) hne
  have hu_p : u ∈ p := List.mem_toFinset.1 hu_mem
  have hge_all : ∀ x ∈ p, u.1.1 ≤ x.1.1 :=
    fun x hx ↦ hu_min x (List.mem_toFinset.2 hx)
  by_cases huv : u = v
  · subst huv
    have hlt := constraint_excursion_lt G (G.numLayers - u.1.1) u.1.1 u.1.2 p.length p rfl rfl
      hchain hge_all u.2 u.2 (by simpa using hhead) (by simpa using hlast) hlen
    exact lt_irrefl _ hlt
  · obtain ⟨pref, suf, hp_eq⟩ := List.append_of_mem hu_p
    have hpref_ne : pref ≠ [] := by
      intro hnil
      rw [hnil, List.nil_append] at hp_eq
      rw [hp_eq] at hhead
      exact huv (Option.some.inj hhead)
    have hsuf_ne : suf ≠ [] := by
      intro hnil
      rw [hnil] at hp_eq
      rw [hp_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      exact huv hlast
    cases pref with
    | nil => exact absurd rfl hpref_ne
    | cons p0 prefTail =>
      have hp0 : p0 = v := Option.some.inj (by simpa [hp_eq] using hhead)
      subst p0
      obtain ⟨sufInit, slast, hsuf_eq⟩ := list_ne_nil_concat hsuf_ne
      have hslast : slast = v := by
        rw [hp_eq, hsuf_eq] at hlast
        have hne2 : u :: (sufInit ++ [slast]) ≠ [] := by simp
        rw [List.getLast?_append_of_ne_nil _ hne2] at hlast
        have hne3 : sufInit ++ [slast] ≠ [] := by simp
        rw [List.getLast?_cons_of_ne_nil hne3, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        exact Option.some.inj (by simpa using hlast)
      subst slast
      let q : List G.Vertex := ((u :: sufInit) ++ (v :: prefTail)) ++ [u]
      have hchain_p : ((v :: prefTail) ++ u :: (sufInit ++ [v])).IsChain (ConstraintArc G) := by
        simpa [hp_eq, hsuf_eq] using hchain
      have hchain_left : (v :: prefTail).IsChain (ConstraintArc G) :=
        (List.isChain_append.1 hchain_p).1
      have hchain_right : (u :: (sufInit ++ [v])).IsChain (ConstraintArc G) :=
        (List.isChain_append.1 hchain_p).2.1
      have hlink_pu : ∀ x, (v :: prefTail).getLast? = some x → ConstraintArc G x u :=
        fun x hx ↦ (List.isChain_append.1 hchain_p).2.2 x hx u rfl
      have hchain_right' : ((u :: sufInit) ++ [v]).IsChain (ConstraintArc G) := by
        simpa [List.cons_append] using hchain_right
      have hchain_us : (u :: sufInit).IsChain (ConstraintArc G) :=
        (List.isChain_append.1 hchain_right').1
      have hlink_sv : ∀ x, (u :: sufInit).getLast? = some x → ConstraintArc G x v :=
        fun x hx ↦ (List.isChain_append.1 hchain_right').2.2 x hx v rfl
      have hchain_q : q.IsChain (ConstraintArc G) := by
        change (((u :: sufInit) ++ (v :: prefTail)) ++ [u]).IsChain (ConstraintArc G)
        refine List.isChain_append.2 ⟨?_, List.isChain_singleton _, ?_⟩
        · refine List.isChain_append.2 ⟨hchain_us, hchain_left, ?_⟩
          intro x hx y hy
          have hyv : y = v := Option.some.inj (by simpa using hy.symm)
          subst hyv
          exact hlink_sv x hx
        · intro x hx y hy
          have hyu : y = u := Option.some.inj (by simpa using hy.symm)
          subst hyu
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil v prefTail)] at hx
          exact hlink_pu x hx
      have hge_q : ∀ x ∈ q, u.1.1 ≤ x.1.1 := by
        intro x hx
        change x ∈ ((u :: sufInit) ++ (v :: prefTail)) ++ [u] at hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with ((rfl | hx) | (rfl | hx)) | rfl
        · exact le_rfl
        · exact hge_all x (by rw [hp_eq, hsuf_eq]; simp [hx])
        · exact hge_all x (by rw [hp_eq]; simp)
        · exact hge_all x (by rw [hp_eq]; simp [hx])
        · exact le_rfl
      have hhead_q : q.head? = some u := by simp [q]
      have hlast_q : q.getLast? = some u := by
        change (((u :: sufInit) ++ (v :: prefTail)) ++ [u]).getLast? = some u
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u [])]
        rfl
      have hlen_q : 2 ≤ q.length := by
        dsimp [q]
        simp
        omega
      have hlt := constraint_excursion_lt G (G.numLayers - u.1.1) u.1.1 u.1.2 q.length q rfl rfl
        hchain_q hge_q u.2 u.2 (by simpa using hhead_q) (by simpa using hlast_q) hlen_q
      exact lt_irrefl _ hlt

/-! ### Bellman–Ford bounded solution theorem for difference-constraint systems -/

/-- A directed weighted edge `(src, dst, weight)` in a difference-constraint system, encoding
`x dst - x src ≤ weight`. -/
abbrev DiffEdge (α : Type*) := α × α × ℝ

private inductive DiffWalk {α : Type*} (edges : List (DiffEdge α)) :
    α → α → List α → ℝ → Prop
  | nil (v : α) : DiffWalk edges v v [v] 0
  | cons {u v w : α} {c W : ℝ} {p : List α}
      (he : (u, v, c) ∈ edges) (hw : DiffWalk edges v w p W) :
      DiffWalk edges u w (u :: p) (c + W)

private lemma diffWalk_nonempty {α : Type*} {edges : List (DiffEdge α)} {u w : α} {p : List α}
    {W : ℝ} (h : DiffWalk edges u w p W) : p ≠ [] := by
  cases h <;> simp

private lemma diffWalk_head {α : Type*} {edges : List (DiffEdge α)} {u w : α} {p : List α}
    {W : ℝ} (h : DiffWalk edges u w p W) : p.head? = some u := by
  cases h <;> rfl

private lemma diffWalk_last {α : Type*} {edges : List (DiffEdge α)} {u w : α} {p : List α}
    {W : ℝ} (h : DiffWalk edges u w p W) : p.getLast? = some w := by
  induction h with
  | nil v => rfl
  | cons _ hw ih =>
    rw [List.getLast?_cons_of_ne_nil (diffWalk_nonempty hw)]
    exact ih

private lemma diffWalk_append {α : Type*} {edges : List (DiffEdge α)} {u v w : α}
    {p q : List α} {W₁ W₂ : ℝ} (h1 : DiffWalk edges u v p W₁) (h2 : DiffWalk edges v w q W₂) :
    DiffWalk edges u w (p.dropLast ++ q) (W₁ + W₂) := by
  induction h1 with
  | nil v => simpa using h2
  | @cons a b c c1 W1 p1 he hw ih =>
    have hne := diffWalk_nonempty hw
    have hdrop : (a :: p1).dropLast = a :: p1.dropLast := by
      cases p1 with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    rw [hdrop, List.cons_append, add_assoc]
    exact DiffWalk.cons he (ih h2)

private lemma diffWalk_split {α : Type*} {edges : List (DiffEdge α)} {u w : α}
    {p : List α} {W : ℝ} (h : DiffWalk edges u w p W) :
    ∀ {p₁ p₂ : List α} {x : α}, p = p₁ ++ x :: p₂ →
      ∃ W₁ W₂ : ℝ, W = W₁ + W₂ ∧
        DiffWalk edges u x (p₁ ++ [x]) W₁ ∧ DiffWalk edges x w (x :: p₂) W₂ := by
  induction h with
  | nil v =>
    intro p₁ p₂ x hEq
    cases p₁ with
    | nil =>
      rcases List.cons.inj hEq with ⟨rfl, rfl⟩
      exact ⟨0, 0, by ring, DiffWalk.nil v, DiffWalk.nil v⟩
    | cons a as =>
      cases as <;> simp at hEq
  | @cons a b c c1 W1 p1 he hw ih =>
    intro p₁ p₂ x hEq
    cases p₁ with
    | nil =>
      rcases List.cons.inj hEq with ⟨rfl, rfl⟩
      exact ⟨0, c1 + W1, by ring, DiffWalk.nil a, DiffWalk.cons he hw⟩
    | cons y ys =>
      rcases List.cons.inj hEq with ⟨rfl, htail⟩
      obtain ⟨W₁, W₂, hW, hw1, hw2⟩ := ih htail
      exact ⟨c1 + W₁, W₂, by linarith, DiffWalk.cons he hw1, hw2⟩

private lemma list_dup_split {α : Type*} :
    ∀ {p : List α}, ¬ p.Nodup →
      ∃ (p₁ p₂ p₃ : List α) (x : α), p = p₁ ++ x :: p₂ ++ x :: p₃
  | [], hnd => absurd List.nodup_nil hnd
  | a :: as, hnd => by
    classical
    rw [List.nodup_cons] at hnd
    by_cases ha : a ∈ as
    · obtain ⟨q₁, q₂, hq⟩ := List.append_of_mem ha
      exact ⟨[], q₁, q₂, a, by simp [hq]⟩
    · obtain ⟨p₁, p₂, p₃, x, hEq⟩ := list_dup_split (fun h ↦ hnd ⟨ha, h⟩)
      exact ⟨a :: p₁, p₂, p₃, x, by simp [hEq]⟩

private lemma diffWalk_erase_loop {α : Type*} {edges : List (DiffEdge α)}
    (hcyc : ∀ v p W, DiffWalk edges v v p W → 2 ≤ p.length → 0 ≤ W) :
    ∀ (n : ℕ) {u w : α} {p : List α} {W : ℝ},
      p.length = n → DiffWalk edges u w p W →
      ∃ (p' : List α) (W' : ℝ), p'.Nodup ∧ W' ≤ W ∧ DiffWalk edges u w p' W' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u w p W hn hw
    by_cases hnd : p.Nodup
    · exact ⟨p, W, hnd, le_rfl, hw⟩
    · obtain ⟨p₁, p₂, p₃, x, hEq⟩ := list_dup_split hnd
      have hEq1 : p = p₁ ++ x :: (p₂ ++ x :: p₃) := by simpa [List.append_assoc] using hEq
      obtain ⟨W₁, W₂₃, hW1, hw1, hw23⟩ := diffWalk_split hw hEq1
      obtain ⟨W₂, W₃, hW2, hw2, hw3⟩ := diffWalk_split hw23 (p₁ := x :: p₂) (p₂ := p₃) rfl
      have hcyc_nonneg : 0 ≤ W₂ := hcyc x ((x :: p₂) ++ [x]) W₂ hw2 (by simp)
      have hshort := diffWalk_append hw1 hw3
      have hlen_lt : ((p₁ ++ [x]).dropLast ++ x :: p₃).length < n := by
        have hlen_p : p.length = p₁.length + (1 + p₂.length) + (1 + p₃.length) := by
          rw [hEq]; simp; omega
        have hdl : (p₁ ++ [x]).dropLast = p₁ := by simp
        rw [hdl, List.length_append]
        simp at hlen_p ⊢
        omega
      obtain ⟨p', W', hnd', hW', hw'⟩ := ih _ hlen_lt rfl hshort
      exact ⟨p', W', hnd', by linarith, hw'⟩

private lemma diffWalk_weight_ge_neg_sum_dst {α : Type*} [DecidableEq α]
    {edges : List (DiffEdge α)} {lb : α → ℝ}
    (hneg : ∀ e ∈ edges, -lb e.2.1 ≤ e.2.2) :
    ∀ {u w : α} {p : List α} {W : ℝ},
      DiffWalk edges u w p W → p.Nodup → -(∑ v ∈ p.tail.toFinset, lb v) ≤ W := by
  intro u w p W hw
  induction hw with
  | nil v => intro _; simp
  | @cons a b c c1 W1 p1 he hw1 ih =>
    intro hnd
    have hnd1 : p1.Nodup := (List.nodup_cons.1 hnd).2
    have hih := ih hnd1
    have hne1 := diffWalk_nonempty hw1
    have hhead1 := diffWalk_head hw1
    cases p1 with
    | nil => exact absurd rfl hne1
    | cons b' p2 =>
      have hbb : b' = b := Option.some.inj (by simpa using hhead1)
      subst hbb
      have hb_not_mem : b' ∉ p2 := (List.nodup_cons.1 hnd1).1
      have hmem_fin : b' ∉ p2.toFinset := by simpa using hb_not_mem
      have hsum : ∑ v ∈ (b' :: p2).toFinset, lb v = lb b' + ∑ v ∈ p2.toFinset, lb v := by
        rw [List.toFinset_cons, Finset.sum_insert hmem_fin]
      have hc1 : -lb b' ≤ c1 := hneg (a, b', c1) he
      dsimp only [List.tail_cons] at hih ⊢
      linarith

private lemma diffWalk_weight_ge_neg_sum_src {α : Type*} [DecidableEq α]
    {edges : List (DiffEdge α)} {lb : α → ℝ}
    (hneg : ∀ e ∈ edges, -lb e.1 ≤ e.2.2) :
    ∀ {u w : α} {p : List α} {W : ℝ},
      DiffWalk edges u w p W → p.Nodup →
      -(∑ v ∈ p.dropLast.toFinset, lb v) ≤ W := by
  intro u w p W hw
  induction hw with
  | nil v => intro _; simp
  | @cons a b c c1 W1 p1 he hw1 ih =>
    intro hnd
    have ha_not_mem : a ∉ p1 := (List.nodup_cons.1 hnd).1
    have hnd1 : p1.Nodup := (List.nodup_cons.1 hnd).2
    have hih := ih hnd1
    have hne1 := diffWalk_nonempty hw1
    have hdrop : (a :: p1).dropLast = a :: p1.dropLast := by
      cases p1 with
      | nil => exact absurd rfl hne1
      | cons _ _ => rfl
    have ha_not_drop : a ∉ p1.dropLast := fun hm ↦ ha_not_mem (List.dropLast_subset _ hm)
    have hmem_fin : a ∉ p1.dropLast.toFinset := by simpa using ha_not_drop
    have hsum : ∑ v ∈ (a :: p1).dropLast.toFinset, lb v =
        lb a + ∑ v ∈ p1.dropLast.toFinset, lb v := by
      rw [hdrop, List.toFinset_cons, Finset.sum_insert hmem_fin]
    have hc1 : -lb a ≤ c1 := hneg (a, b, c1) he
    linarith

private def bfStep {α : Type*} [DecidableEq α] (edges : List (DiffEdge α))
    (d : α → ℝ) (v : α) : ℝ :=
  edges.foldl (fun acc e ↦ if e.2.1 = v then min acc (d e.1 + e.2.2) else acc) (d v)

private lemma bfStep_foldl_le {α : Type*} [DecidableEq α] (es : List (DiffEdge α))
    (d : α → ℝ) (v : α) (init : ℝ) :
    es.foldl (fun acc e ↦ if e.2.1 = v then min acc (d e.1 + e.2.2) else acc) init ≤ init := by
  induction es generalizing init with
  | nil => exact le_rfl
  | cons e rest ih =>
    dsimp [List.foldl]
    by_cases h : e.2.1 = v
    · simp only [h, ↓reduceIte]
      exact le_trans (ih _) (min_le_left _ _)
    · simp only [h, ↓reduceIte]
      exact ih _

private lemma bfStep_foldl_le_mem {α : Type*} [DecidableEq α] (es : List (DiffEdge α))
    (d : α → ℝ) (v : α) (init : ℝ) {u : α} {c : ℝ} (hmem : (u, v, c) ∈ es) :
    es.foldl (fun acc e ↦ if e.2.1 = v then min acc (d e.1 + e.2.2) else acc) init ≤
      d u + c := by
  induction es generalizing init with
  | nil => simp at hmem
  | cons e rest ih =>
    dsimp [List.foldl]
    rcases List.mem_cons.1 hmem with rfl | hrest
    · simp only [↓reduceIte]
      exact le_trans (bfStep_foldl_le rest d v _) (min_le_right _ _)
    · exact ih _ hrest

private lemma bfStep_foldl_eq_or_mem {α : Type*} [DecidableEq α] (es : List (DiffEdge α))
    (d : α → ℝ) (v : α) (init : ℝ) :
    let res := es.foldl (fun acc e ↦ if e.2.1 = v then min acc (d e.1 + e.2.2) else acc) init
    res = init ∨ ∃ u c, (u, v, c) ∈ es ∧ res = d u + c := by
  induction es generalizing init with
  | nil => left; rfl
  | cons e rest ih =>
    dsimp [List.foldl]
    by_cases h : e.2.1 = v
    · simp only [h, ↓reduceIte]
      rcases ih (min init (d e.1 + e.2.2)) with h1 | ⟨u, c, hm, h2⟩
      · rcases min_choice init (d e.1 + e.2.2) with hm1 | hm2
        · left; exact h1.trans hm1
        · right
          refine ⟨e.1, e.2.2, ?_, h1.trans hm2⟩
          rcases e with ⟨e1, e2, e3⟩
          dsimp at h
          subst h
          exact List.mem_cons_self
      · right
        exact ⟨u, c, List.mem_cons_of_mem _ hm, h2⟩
    · simp only [h, ↓reduceIte]
      rcases ih init with h1 | ⟨u, c, hm, h2⟩
      · left; exact h1
      · right; exact ⟨u, c, List.mem_cons_of_mem _ hm, h2⟩

private def bfDist {α : Type*} [DecidableEq α] (edges : List (DiffEdge α)) : ℕ → α → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => bfStep edges (bfDist edges k)

private lemma bfDist_le_of_le {α : Type*} [DecidableEq α] (edges : List (DiffEdge α))
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (v : α) : bfDist edges k₂ v ≤ bfDist edges k₁ v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (bfStep_foldl_le edges _ v _) ih

private lemma bfDist_le_walk {α : Type*} [DecidableEq α] (edges : List (DiffEdge α)) :
    ∀ {u w : α} {p : List α} {W : ℝ},
      DiffWalk edges u w p W → bfDist edges (p.length - 1) w ≤ W := by
  suffices ∀ {u w : α} {p : List α} {W : ℝ},
      DiffWalk edges u w p W → ∀ k, bfDist edges (k + (p.length - 1)) w ≤ bfDist edges k u + W by
    intro u w p W hw
    simpa [bfDist] using this hw 0
  intro u w p W hw
  induction hw with
  | nil _ => intro _; simp
  | @cons a b c c1 W1 p1 he hw1 ih =>
    intro k
    have hlen : 1 ≤ p1.length := List.length_pos_iff.2 (diffWalk_nonempty hw1)
    have hstep : bfDist edges (k + 1) b ≤ bfDist edges k a + c1 :=
      bfStep_foldl_le_mem edges (bfDist edges k) b _ he
    have hih := ih (k + 1)
    have hidx : k + ((a :: p1).length - 1) = (k + 1) + (p1.length - 1) := by simp; omega
    rw [hidx]
    linarith

private lemma bfDist_realized_by_walk {α : Type*} [DecidableEq α] (edges : List (DiffEdge α)) :
    ∀ (k : ℕ) (v : α),
      ∃ (u : α) (p : List α), p.length ≤ k + 1 ∧ DiffWalk edges u v p (bfDist edges k v) := by
  intro k
  induction k with
  | zero => intro v; exact ⟨v, [v], le_rfl, DiffWalk.nil v⟩
  | succ k ih =>
    intro v
    rcases bfStep_foldl_eq_or_mem edges (bfDist edges k) v (bfDist edges k v) with
      heq | ⟨u, c, hm, heq⟩
    · obtain ⟨u0, p, hlen, hw⟩ := ih v
      refine ⟨u0, p, by omega, ?_⟩
      simpa [bfDist, bfStep, heq] using hw
    · obtain ⟨u0, p, hlen, hw⟩ := ih u
      have hconcat := diffWalk_append hw (DiffWalk.cons hm (DiffWalk.nil v))
      have hlen2 : (p.dropLast ++ [u, v]).length ≤ k + 1 + 1 := by
        have hp : 1 ≤ p.length := List.length_pos_iff.2 (diffWalk_nonempty hw)
        simp only [List.length_append, List.length_dropLast, List.length_cons, List.length_nil]
        omega
      refine ⟨u0, p.dropLast ++ [u, v], hlen2, ?_⟩
      have hval2 : bfDist edges k u + (c + 0) = bfDist edges (k + 1) v := by
        have : bfDist edges (k + 1) v = bfDist edges k u + c := heq
        linarith
      exact hval2 ▸ hconcat

private lemma exists_diffSystem_solution_bounded {α : Type*} [Finite α]
    (edges : List (DiffEdge α))
    (hcyc : ∀ (v : α) (p : List α) (W : ℝ),
      DiffWalk edges v v p W → 2 ≤ p.length → 0 ≤ W) :
    ∃ d : α → ℝ,
      (∀ v, d v ≤ 0) ∧
      (∀ u v c, (u, v, c) ∈ edges → d v - d u ≤ c) ∧
      (∀ v, ∃ (u : α) (p : List α), p.Nodup ∧ DiffWalk edges u v p (d v)) := by
  have := Fintype.ofFinite α
  classical
  let N := Fintype.card α
  refine ⟨bfDist edges N, ?_, ?_, ?_⟩
  · intro v
    exact bfDist_le_of_le edges (Nat.zero_le N) v
  · intro u v c he
    have hstab : bfDist edges N v ≤ bfDist edges (N + 1) v := by
      obtain ⟨u0, p, _, hw⟩ := bfDist_realized_by_walk edges (N + 1) v
      obtain ⟨p', W', hnd', hW', hw'⟩ := diffWalk_erase_loop hcyc p.length rfl hw
      have hlen' : p'.length ≤ N := hnd'.length_le_card
      have hle1 : bfDist edges N v ≤ bfDist edges (p'.length - 1) v :=
        bfDist_le_of_le edges (by omega) v
      have hle2 : bfDist edges (p'.length - 1) v ≤ W' := bfDist_le_walk edges hw'
      linarith
    have hstep : bfDist edges (N + 1) v ≤ bfDist edges N u + c :=
      bfStep_foldl_le_mem edges (bfDist edges N) v _ he
    linarith
  · intro v
    obtain ⟨u0, p, _, hw⟩ := bfDist_realized_by_walk edges N v
    obtain ⟨p', W', hnd', hW', hw'⟩ := diffWalk_erase_loop hcyc p.length rfl hw
    have hlen' : p'.length ≤ N := hnd'.length_le_card
    have hle1 : bfDist edges N v ≤ bfDist edges (p'.length - 1) v :=
      bfDist_le_of_le edges (by omega) v
    have hle2 : bfDist edges (p'.length - 1) v ≤ W' := bfDist_le_walk edges hw'
    have heq : W' = bfDist edges N v := le_antisymm hW' (le_trans hle1 hle2)
    exact ⟨u0, p', hnd', heq ▸ hw'⟩

/-- **Bellman–Ford head-bounded solution theorem**: any feasible difference-constraint system on
a finite type `α` with edge weights `-lb (dst) ≤ weight` (`lb ≥ 0`) admits a solution
`d : α → ℝ` satisfying `-(∑ u, lb u) ≤ d v ≤ 0` for all `v`. -/
theorem exists_diffSystem_solution_head_bounded {α : Type*} [Fintype α]
    (edges : List (DiffEdge α)) (lb : α → ℝ) (hlb : ∀ v, 0 ≤ lb v)
    (hneg : ∀ e ∈ edges, -lb e.2.1 ≤ e.2.2)
    (hfeas : ∃ x : α → ℝ, ∀ u v c, (u, v, c) ∈ edges → x v - x u ≤ c) :
    ∃ d : α → ℝ,
      (∀ v, -(∑ u : α, lb u) ≤ d v ∧ d v ≤ 0) ∧
      (∀ u v c, (u, v, c) ∈ edges → d v - d u ≤ c) := by
  classical
  have hcyc : ∀ (v : α) (p : List α) (W : ℝ),
      DiffWalk edges v v p W → 2 ≤ p.length → 0 ≤ W := by
    intro v p W hw _
    obtain ⟨x, hx⟩ := hfeas
    have htele : ∀ {a b : α} {q : List α} {Wq : ℝ},
        DiffWalk edges a b q Wq → x b - x a ≤ Wq := by
      intro a b q Wq hwq
      induction hwq with
      | nil _ => simp
      | cons he _ ih =>
        have h1 := hx _ _ _ he
        linarith
    linarith [htele hw]
  obtain ⟨d, hd0, hdfe, hdwalk⟩ := exists_diffSystem_solution_bounded edges hcyc
  refine ⟨d, fun v ↦ ⟨?_, hd0 v⟩, hdfe⟩
  obtain ⟨u0, p, hnd, hw⟩ := hdwalk v
  have hge := diffWalk_weight_ge_neg_sum_dst hneg hw hnd
  have hsub : ∑ x ∈ p.tail.toFinset, lb x ≤ ∑ x : α, lb x :=
    Finset.sum_le_univ_sum_of_nonneg hlb
  linarith

/-! ### Existence of a valid representation inside `[0, totalWidth]` -/

/-- Every layered graph `G` admits a valid representation fitting inside `[0, G.totalWidth]`. -/
theorem exists_valid_fitsInBox_totalWidth (G : LayeredGraph) :
    ∃ R : Representation G, R.IsValid ∧ R.FitsInBox G.totalWidth := by
  classical
  let allPairs : List (G.Vertex × G.Vertex) :=
    (Finset.univ : Finset (G.Vertex × G.Vertex)).toList
  let edges : List (DiffEdge G.Vertex) :=
    (allPairs.filter (fun p ↦ decide (ConstraintArc G p.1 p.2))).map
      (fun p ↦ (p.1, p.2, -G.vWidth p.1))
  have hmem_edges : ∀ u v c, (u, v, c) ∈ edges ↔ ConstraintArc G u v ∧ c = -G.vWidth u := by
    intro u v c
    simp only [edges, allPairs, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq, Prod.exists]
    constructor
    · rintro ⟨a, b, hab, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
      exact ⟨hab, rfl⟩
    · rintro ⟨hab, rfl⟩
      exact ⟨u, v, hab, rfl⟩
  have hcyc : ∀ (v : G.Vertex) (p : List G.Vertex) (W : ℝ),
      DiffWalk edges v v p W → 2 ≤ p.length → 0 ≤ W := by
    intro v p W hw hlen
    have hchain : ∀ {a b : G.Vertex} {q : List G.Vertex} {Wq : ℝ},
        DiffWalk edges a b q Wq → q.IsChain (ConstraintArc G) := by
      intro a b q Wq hwq
      induction hwq with
      | nil x => exact List.isChain_singleton x
      | @cons x y z c1 W1 q1 he hw1 ih =>
        have hxy : ConstraintArc G x y := ((hmem_edges x y c1).1 he).1
        have hhead1 := diffWalk_head hw1
        cases q1 with
        | nil => exact absurd rfl (diffWalk_nonempty hw1)
        | cons y' q2 =>
          have hyy : y' = y := Option.some.inj (by simpa using hhead1)
          subst hyy
          exact List.isChain_cons_cons.2 ⟨hxy, ih⟩
    exact False.elim (constraintArc_acyclic G p (hchain hw) hlen v
      (diffWalk_head hw) (diffWalk_last hw))
  obtain ⟨d, hd0, hdfe, hdwalk⟩ := exists_diffSystem_solution_bounded edges hcyc
  let R : Representation G := ⟨fun v ↦ -d v⟩
  refine ⟨R, ?_, ?_⟩
  · rw [isValid_iff_constraintArc]
    intro u v harc
    have h1 := hdfe u v (-G.vWidth u) ((hmem_edges u v _).2 ⟨harc, rfl⟩)
    rw [Representation.rightX_eq]
    dsimp [R]
    linarith
  · rw [Representation.fitsInBox_iff]
    intro v
    constructor
    · dsimp [R]; linarith [hd0 v]
    · obtain ⟨u0, p, hnd, hw⟩ := hdwalk v
      have hneg : ∀ e ∈ edges, -G.vWidth e.1 ≤ e.2.2 := by
        rintro ⟨a, b, c⟩ he
        have hc := ((hmem_edges a b c).1 he).2
        linarith
      have hge := diffWalk_weight_ge_neg_sum_src hneg hw hnd
      have hv_not_drop : v ∉ p.dropLast := by
        obtain ⟨init, last, hp_eq⟩ := list_ne_nil_concat (diffWalk_nonempty hw)
        have hlast_eq : last = v := Option.some.inj (by
          have hl := diffWalk_last hw
          rw [hp_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hl
          simpa using hl)
        subst last
        rw [hp_eq, List.dropLast_concat]
        rw [hp_eq, List.nodup_append] at hnd
        intro hv_in
        exact hnd.2.2 v hv_in v (by simp) rfl
      have hmem_fin : v ∉ p.dropLast.toFinset := by simpa using hv_not_drop
      have hsum_le : G.vWidth v + ∑ x ∈ p.dropLast.toFinset, G.vWidth x ≤ G.totalWidth := by
        rw [G.totalWidth_eq_sum, ← Finset.sum_insert hmem_fin]
        exact Finset.sum_le_univ_sum_of_nonneg (fun x ↦ le_of_lt (G.vWidth_pos x))
      rw [Representation.rightX_eq]
      dsimp [R]
      linarith

/-! ### Component-tightening compactification for area minimization -/

private def TightAdj {G : LayeredGraph} (R : Representation G) (u v : G.Vertex) : Prop :=
  (ConstraintArc G u v ∧ R.rightX u = R.x v) ∨
  (ConstraintArc G v u ∧ R.rightX v = R.x u)

private lemma tightAdj_symm {G : LayeredGraph} (R : Representation G) {u v : G.Vertex}
    (h : TightAdj R u v) : TightAdj R v u :=
  h.symm

private noncomputable def tightComp {G : LayeredGraph} (R : Representation G) (v : G.Vertex) :
    Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun u ↦ Relation.ReflTransGen (TightAdj R) v u

private lemma mem_tightComp_iff {G : LayeredGraph} (R : Representation G) (v u : G.Vertex) :
    u ∈ tightComp R v ↔ Relation.ReflTransGen (TightAdj R) v u := by
  classical
  simp [tightComp]

private lemma mem_tightComp_self {G : LayeredGraph} (R : Representation G) (v : G.Vertex) :
    v ∈ tightComp R v :=
  (mem_tightComp_iff R v v).2 Relation.ReflTransGen.refl

private lemma tightReach_symm {G : LayeredGraph} (R : Representation G) {u v : G.Vertex}
    (h : Relation.ReflTransGen (TightAdj R) u v) : Relation.ReflTransGen (TightAdj R) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head (tightAdj_symm R hstep) ih

private lemma tightComp_eq_of_mem {G : LayeredGraph} (R : Representation G) {v u : G.Vertex}
    (h : u ∈ tightComp R v) : tightComp R u = tightComp R v := by
  ext x
  rw [mem_tightComp_iff, mem_tightComp_iff]
  have hvu := (mem_tightComp_iff R v u).1 h
  exact ⟨fun hux ↦ hvu.trans hux, fun hvx ↦ (tightReach_symm R hvu).trans hvx⟩

private noncomputable def numTightComps {G : LayeredGraph} (R : Representation G) : ℕ :=
  (Finset.univ.image (tightComp R)).card

private lemma tightReach_span_le {G : LayeredGraph} (R : Representation G) {u v : G.Vertex}
    (h : Relation.ReflTransGen (TightAdj R) u v) :
    R.rightX v - R.x u ≤ G.totalWidth := by
  classical
  have hraw : ∃ p : List G.Vertex,
      p.IsChain (TightAdj R) ∧ p.head? = some u ∧ p.getLast? = some v := by
    induction h with
    | refl => exact ⟨[u], List.isChain_singleton u, rfl, rfl⟩
    | @tail b c _ hstep ih =>
      obtain ⟨p, hch, hh, hl⟩ := ih
      refine ⟨p ++ [c], ?_, ?_, ?_⟩
      · refine List.isChain_append.2 ⟨hch, List.isChain_singleton c, ?_⟩
        intro x hx y hy
        have hxb : x = b := Option.some.inj (hx.symm.trans hl)
        have hyc : y = c := Option.some.inj (by simpa using hy.symm)
        subst hxb; subst hyc
        exact hstep
      · cases p with
        | nil => simp at hh
        | cons _ _ => simpa using hh
      · rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
  have hex : ∃ p : List G.Vertex,
      p.Nodup ∧ p.IsChain (TightAdj R) ∧ p.head? = some u ∧ p.getLast? = some v := by
    obtain ⟨p, hch, hh, hl⟩ := hraw
    suffices ∀ (k : ℕ) (q : List G.Vertex), q.length = k →
        q.IsChain (TightAdj R) → q.head? = some u → q.getLast? = some v →
        ∃ q' : List G.Vertex,
          q'.Nodup ∧ q'.IsChain (TightAdj R) ∧ q'.head? = some u ∧ q'.getLast? = some v by
      exact this p.length p rfl hch hh hl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro q hk hch hh hl
      by_cases hnd : q.Nodup
      · exact ⟨q, hnd, hch, hh, hl⟩
      · obtain ⟨q₁, q₂, q₃, x, hEq⟩ := list_dup_split hnd
        let q' := q₁ ++ x :: q₃
        have hlen_lt : q'.length < k := by
          have : q.length = q₁.length + (1 + q₂.length) + (1 + q₃.length) := by
            rw [hEq]; simp; omega
          dsimp [q']; simp; omega
        have hch_q' : q'.IsChain (TightAdj R) := by
          have h1 : (q₁ ++ x :: (q₂ ++ x :: q₃)).IsChain (TightAdj R) := by
            simpa [hEq, List.append_assoc] using hch
          have hch1 := (List.isChain_append.1 h1).1
          have hlink1 := (List.isChain_append.1 h1).2.2
          have h2 : ((x :: q₂) ++ x :: q₃).IsChain (TightAdj R) := (List.isChain_append.1 h1).2.1
          have hch3 := (List.isChain_append.1 h2).2.1
          refine List.isChain_append.2 ⟨hch1, hch3, fun a ha b hb ↦ hlink1 a ha b hb⟩
        have hh_q' : q'.head? = some u := by
          cases q₁ with
          | nil =>
            simp only [q', List.nil_append, List.head?_cons] at hEq hh ⊢
            simpa [hEq] using hh
          | cons a as =>
            simp only [q', List.cons_append, List.head?_cons] at hEq hh ⊢
            simpa [hEq] using hh
        have hl_q' : q'.getLast? = some v := by
          dsimp [q']
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x q₃)]
          rw [hEq, List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp)] at hl
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x q₃)] at hl
          exact hl
        exact ihk q'.length hlen_lt q' rfl hch_q' hh_q' hl_q'
  obtain ⟨p, hnd, hch, hh, hl⟩ := hex
  have hbound : ∀ {a b : G.Vertex} (q : List G.Vertex),
      q.Nodup → q.IsChain (TightAdj R) → q.head? = some a → q.getLast? = some b →
      R.rightX b - R.x a ≤ ∑ z ∈ q.toFinset, G.vWidth z := by
    intro a b q
    induction q generalizing a with
    | nil => intro _ _ hh'; simp at hh'
    | cons x rest ih =>
      intro hnd' hch' hh' hl'
      have hxa : x = a := Option.some.inj (by simpa using hh')
      subst hxa
      cases rest with
      | nil =>
        have hxb : x = b := Option.some.inj (by simpa using hl')
        subst hxb
        rw [Representation.rightX_eq]
        simp
      | cons y tail =>
        have hstep : TightAdj R x y := (List.isChain_cons_cons.1 hch').1
        have hch_rest : (y :: tail).IsChain (TightAdj R) := (List.isChain_cons_cons.1 hch').2
        have hnd_rest : (y :: tail).Nodup := (List.nodup_cons.1 hnd').2
        have hx_not_mem : x ∉ (y :: tail).toFinset := by
          simpa using (List.nodup_cons.1 hnd').1
        have hsum : ∑ z ∈ (x :: y :: tail).toFinset, G.vWidth z =
            G.vWidth x + ∑ z ∈ (y :: tail).toFinset, G.vWidth z := by
          rw [List.toFinset_cons, Finset.sum_insert hx_not_mem]
        have hih := ih hnd_rest hch_rest rfl (by simpa using hl')
        rw [hsum]
        rcases hstep with ⟨_, heq⟩ | ⟨_, heq⟩
        · rw [Representation.rightX_eq] at heq; linarith
        · rw [Representation.rightX_eq] at heq
          have hwx := G.vWidth_pos x
          have hwy := G.vWidth_pos y
          linarith
  have h1 := hbound p hnd hch hh hl
  have h2 : ∑ z ∈ p.toFinset, G.vWidth z ≤ G.totalWidth := by
    rw [G.totalWidth_eq_sum]
    exact Finset.sum_le_univ_sum_of_nonneg (fun z ↦ le_of_lt (G.vWidth_pos z))
  linarith

private def shiftComp {G : LayeredGraph} (R : Representation G) (C : Finset G.Vertex)
    (t : ℝ) : Representation G :=
  ⟨fun v ↦ if v ∈ C then R.x v + t else R.x v⟩

private def compGapCoeff {G : LayeredGraph} (C : Finset G.Vertex) : ℤ :=
  ∑ i : Fin G.numLayers,
    ((if (⟨i, ⟨G.layerSize i - 1, Nat.sub_lt (G.layerSize_pos i) Nat.one_pos⟩⟩ : G.Vertex) ∈ C
        then (1 : ℤ) else 0) -
     (if (⟨i, ⟨0, G.layerSize_pos i⟩⟩ : G.Vertex) ∈ C then (1 : ℤ) else 0))

private lemma totalGapLength_shiftComp {G : LayeredGraph} (R : Representation G)
    (C : Finset G.Vertex) (t : ℝ) :
    (shiftComp R C t).totalGapLength = R.totalGapLength + (compGapCoeff C : ℝ) * t := by
  rw [Representation.totalGapLength_eq_span_sub_widths,
    Representation.totalGapLength_eq_span_sub_widths]
  dsimp [compGapCoeff]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [shiftComp]
  split_ifs <;> ring

private lemma exists_incoming_of_compGapCoeff_pos {G : LayeredGraph} (C : Finset G.Vertex)
    (hpos : 0 < compGapCoeff C) :
    ∃ u v : G.Vertex, ConstraintArc G u v ∧ u ∉ C ∧ v ∈ C := by
  have hex_i : ∃ i : Fin G.numLayers,
      (⟨i, ⟨0, G.layerSize_pos i⟩⟩ : G.Vertex) ∉ C ∧
      (⟨i, ⟨G.layerSize i - 1, Nat.sub_lt (G.layerSize_pos i) Nat.one_pos⟩⟩ : G.Vertex) ∈ C := by
    by_contra hall
    push Not at hall
    have hle : compGapCoeff C ≤ 0 := by
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases h0 : (⟨i, ⟨0, G.layerSize_pos i⟩⟩ : G.Vertex) ∈ C
      · split_ifs <;> omega
      · have h1 := hall i h0
        simp [h0, h1]
    omega
  obtain ⟨i, h0, hlast⟩ := hex_i
  suffices ∀ (k : ℕ) (hk : k < G.layerSize i),
      (⟨i, ⟨k, hk⟩⟩ : G.Vertex) ∈ C →
      ∃ j : Fin (G.layerSize i - 1),
        G.horizLeft ⟨i, j⟩ ∉ C ∧ G.horizRight ⟨i, j⟩ ∈ C by
    obtain ⟨j, hL, hR⟩ :=
      this (G.layerSize i - 1) (Nat.sub_lt (G.layerSize_pos i) Nat.one_pos) hlast
    exact ⟨G.horizLeft ⟨i, j⟩, G.horizRight ⟨i, j⟩, Or.inl ⟨⟨i, j⟩, rfl, rfl⟩, hL, hR⟩
  intro k
  induction k with
  | zero => intro _ hmem; exact absurd hmem h0
  | succ k ih =>
    intro hk hmem
    by_cases hprev : (⟨i, ⟨k, by omega⟩⟩ : G.Vertex) ∈ C
    · exact ih (by omega) hprev
    · refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · simpa using hprev
      · simpa using hmem

private lemma exists_outgoing_of_compGapCoeff_neg {G : LayeredGraph} (C : Finset G.Vertex)
    (hneg : compGapCoeff C < 0) :
    ∃ u v : G.Vertex, ConstraintArc G u v ∧ u ∈ C ∧ v ∉ C := by
  have hex_i : ∃ i : Fin G.numLayers,
      (⟨i, ⟨0, G.layerSize_pos i⟩⟩ : G.Vertex) ∈ C ∧
      (⟨i, ⟨G.layerSize i - 1, Nat.sub_lt (G.layerSize_pos i) Nat.one_pos⟩⟩ : G.Vertex) ∉ C := by
    by_contra hall
    push Not at hall
    have hge : 0 ≤ compGapCoeff C := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      by_cases h0 : (⟨i, ⟨0, G.layerSize_pos i⟩⟩ : G.Vertex) ∈ C
      · have h1 := hall i h0
        simp [h0, h1]
      · split_ifs <;> omega
    omega
  obtain ⟨i, h0, hlast⟩ := hex_i
  suffices ∀ (k : ℕ) (hk : k < G.layerSize i),
      (⟨i, ⟨k, hk⟩⟩ : G.Vertex) ∉ C →
      ∃ j : Fin (G.layerSize i - 1),
        G.horizLeft ⟨i, j⟩ ∈ C ∧ G.horizRight ⟨i, j⟩ ∉ C by
    obtain ⟨j, hL, hR⟩ :=
      this (G.layerSize i - 1) (Nat.sub_lt (G.layerSize_pos i) Nat.one_pos) hlast
    exact ⟨G.horizLeft ⟨i, j⟩, G.horizRight ⟨i, j⟩, Or.inl ⟨⟨i, j⟩, rfl, rfl⟩, hL, hR⟩
  intro k
  induction k with
  | zero => intro _ hnot; exact absurd h0 hnot
  | succ k ih =>
    intro hk hnot
    by_cases hprev : (⟨i, ⟨k, by omega⟩⟩ : G.Vertex) ∈ C
    · refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · simpa using hprev
      · simpa using hnot
    · exact ih (by omega) hprev

/-- Shifting a tight component `C` preserves every existing tight adjacency. -/
private lemma tightAdj_shiftComp {G : LayeredGraph} (R : Representation G)
    (v₀ : G.Vertex) (t : ℝ) {a b : G.Vertex} (hab : TightAdj R a b) :
    TightAdj (shiftComp R (tightComp R v₀) t) a b := by
  let C := tightComp R v₀
  have hsame : (a ∈ C ↔ b ∈ C) := by
    rw [mem_tightComp_iff, mem_tightComp_iff]
    exact ⟨fun h ↦ h.tail hab, fun h ↦ h.tail (tightAdj_symm R hab)⟩
  rcases hab with ⟨harc, heq⟩ | ⟨harc, heq⟩
  · left
    refine ⟨harc, ?_⟩
    rw [Representation.rightX_eq] at heq ⊢
    dsimp [shiftComp]
    by_cases ha : a ∈ C
    · have hb : b ∈ C := hsame.1 ha; simp [C] at ha hb; simp [ha, hb]; linarith
    · have hb : b ∉ C := fun h ↦ ha (hsame.2 h); simp [C] at ha hb; simp [ha, hb, heq]
  · right
    refine ⟨harc, ?_⟩
    rw [Representation.rightX_eq] at heq ⊢
    dsimp [shiftComp]
    by_cases ha : a ∈ C
    · have hb : b ∈ C := hsame.1 ha; simp [C] at ha hb; simp [ha, hb]; linarith
    · have hb : b ∉ C := fun h ↦ ha (hsame.2 h); simp [C] at ha hb; simp [ha, hb, heq]

/-- Shared component-merging cardinality drop lemma for `shiftComp`. -/
private lemma numTightComps_shiftComp_lt {G : LayeredGraph} (R : Representation G)
    (v₀ w : G.Vertex) (t : ℝ)
    (hw_not : w ∉ tightComp R v₀)
    (hmerge : tightComp (shiftComp R (tightComp R v₀) t) v₀ =
      tightComp (shiftComp R (tightComp R v₀) t) w) :
    numTightComps (shiftComp R (tightComp R v₀) t) < numTightComps R := by
  classical
  let R' := shiftComp R (tightComp R v₀) t
  have hreach_sub : ∀ a b,
      Relation.ReflTransGen (TightAdj R) a b → Relation.ReflTransGen (TightAdj R') a b :=
    fun a b h ↦ Relation.ReflTransGen.mono (fun _ _ hab ↦ tightAdj_shiftComp R v₀ t hab) a b h
  have hne_old : tightComp R v₀ ≠ tightComp R w := by
    intro heq
    exact hw_not (heq ▸ mem_tightComp_self R w)
  let f : Finset G.Vertex → Finset G.Vertex := fun S ↦ S.biUnion (tightComp R')
  have hf_eq : ∀ v, f (tightComp R v) = tightComp R' v := by
    intro v
    ext x
    simp only [f, Finset.mem_biUnion, mem_tightComp_iff]
    exact ⟨fun ⟨z, hvz, hzx⟩ ↦ (hreach_sub v z hvz).trans hzx,
      fun hvx ↦ ⟨v, Relation.ReflTransGen.refl, hvx⟩⟩
  have himg : (Finset.univ.image (tightComp R')).card =
      ((Finset.univ.image (tightComp R)).image f).card := by
    congr 1
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨tightComp R v, ⟨v, rfl⟩, (hf_eq v).trans hv⟩,
      fun ⟨T, ⟨v, hv⟩, hT⟩ ↦ ⟨v, (hf_eq v).symm.trans (hv.symm ▸ hT)⟩⟩
  rw [numTightComps, numTightComps, himg]
  have hsub_erase :
      (Finset.univ.image (tightComp R)).image f =
        ((Finset.univ.image (tightComp R)).erase (tightComp R w)).image f := by
    ext S
    simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨T, hT, rfl⟩
      by_cases hTw : T = tightComp R w
      · subst hTw
        refine ⟨tightComp R v₀, ⟨hne_old, ⟨v₀, Finset.mem_univ v₀, rfl⟩⟩, ?_⟩
        rw [hf_eq, hf_eq, hmerge]
      · exact ⟨T, ⟨hTw, hT⟩, rfl⟩
    · rintro ⟨T, ⟨_, hT⟩, rfl⟩
      exact ⟨T, hT, rfl⟩
  rw [hsub_erase]
  have hle1 := Finset.card_image_le (f := f)
    (s := (Finset.univ.image (tightComp R)).erase (tightComp R w))
  have hlt2 : ((Finset.univ.image (tightComp R)).erase (tightComp R w)).card <
      (Finset.univ.image (tightComp R)).card :=
    Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  omega

private lemma tighten_right {G : LayeredGraph} {R : Representation G} (hR : R.IsValid)
    {v₀ : G.Vertex}
    (hex : ∃ u v : G.Vertex,
      ConstraintArc G u v ∧ u ∈ tightComp R v₀ ∧ v ∉ tightComp R v₀) :
    ∃ δ : ℝ, 0 < δ ∧
      let R' := shiftComp R (tightComp R v₀) δ
      R'.IsValid ∧ numTightComps R' < numTightComps R := by
  classical
  let C := tightComp R v₀
  let outArcs : Finset (G.Vertex × G.Vertex) :=
    Finset.univ.filter fun p ↦ ConstraintArc G p.1 p.2 ∧ p.1 ∈ C ∧ p.2 ∉ C
  have hne : outArcs.Nonempty := by
    obtain ⟨u, v, harc, hu, hv⟩ := hex
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, harc, hu, hv⟩⟩
  let slack : G.Vertex × G.Vertex → ℝ := fun p ↦ R.x p.2 - R.rightX p.1
  obtain ⟨⟨uS, vS⟩, huv_mem, huv_min⟩ := Finset.exists_min_image outArcs slack hne
  have huv_prop := (Finset.mem_filter.1 huv_mem).2
  let δ := slack (uS, vS)
  have hδ_pos : 0 < δ := by
    have hle := (isValid_iff_constraintArc R).1 hR uS vS huv_prop.1
    by_contra hcon
    have heq : R.rightX uS = R.x vS := by dsimp [δ, slack] at hcon; linarith
    have hreach : Relation.ReflTransGen (TightAdj R) v₀ vS :=
      ((mem_tightComp_iff R v₀ uS).1 huv_prop.2.1).tail (Or.inl ⟨huv_prop.1, heq⟩)
    exact huv_prop.2.2 ((mem_tightComp_iff R v₀ vS).2 hreach)
  let R' := shiftComp R C δ
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · rw [isValid_iff_constraintArc]
    intro a b harc
    have hbase := (isValid_iff_constraintArc R).1 hR a b harc
    rw [Representation.rightX_eq] at hbase ⊢
    dsimp [R', shiftComp]
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · dsimp [C] at ha hb; simp [ha, hb]; linarith
    · have hmin := huv_min (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, harc, ha, hb⟩)
      dsimp [slack] at hmin
      rw [Representation.rightX_eq, Representation.rightX_eq] at hmin
      dsimp [C] at ha hb
      simp only [ha, hb, ↓reduceIte]
      dsimp [δ, slack]; rw [Representation.rightX_eq]; linarith
    · dsimp [C] at ha hb; simp only [ha, hb, ↓reduceIte]; linarith
    · dsimp [C] at ha hb; simp only [ha, hb, ↓reduceIte]; linarith
  · refine numTightComps_shiftComp_lt R v₀ vS δ huv_prop.2.2 ?_
    have huv_tight' : TightAdj R' uS vS := by
      left; refine ⟨huv_prop.1, ?_⟩
      rw [Representation.rightX_eq]; dsimp [R', shiftComp, δ, slack]; rw [Representation.rightX_eq]
      have hu : uS ∈ tightComp R v₀ := huv_prop.2.1
      have hv : vS ∉ tightComp R v₀ := huv_prop.2.2
      simp only [C, hu, hv, ↓reduceIte]; ring
    have hreach_v₀_uS : Relation.ReflTransGen (TightAdj R') v₀ uS :=
      Relation.ReflTransGen.mono (fun _ _ hab ↦ tightAdj_shiftComp R v₀ δ hab) v₀ uS
        ((mem_tightComp_iff R v₀ uS).1 huv_prop.2.1)
    exact (tightComp_eq_of_mem R'
      ((mem_tightComp_iff R' v₀ vS).2 (hreach_v₀_uS.tail huv_tight'))).symm

private lemma tighten_left {G : LayeredGraph} {R : Representation G} (hR : R.IsValid)
    {v₀ : G.Vertex}
    (hex : ∃ u v : G.Vertex,
      ConstraintArc G u v ∧ u ∉ tightComp R v₀ ∧ v ∈ tightComp R v₀) :
    ∃ δ : ℝ, 0 < δ ∧
      let R' := shiftComp R (tightComp R v₀) (-δ)
      R'.IsValid ∧ numTightComps R' < numTightComps R := by
  classical
  let C := tightComp R v₀
  let inArcs : Finset (G.Vertex × G.Vertex) :=
    Finset.univ.filter fun p ↦ ConstraintArc G p.1 p.2 ∧ p.1 ∉ C ∧ p.2 ∈ C
  have hne : inArcs.Nonempty := by
    obtain ⟨u, v, harc, hu, hv⟩ := hex
    exact ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_univ _, harc, hu, hv⟩⟩
  let slack : G.Vertex × G.Vertex → ℝ := fun p ↦ R.x p.2 - R.rightX p.1
  obtain ⟨⟨uS, vS⟩, huv_mem, huv_min⟩ := Finset.exists_min_image inArcs slack hne
  have huv_prop := (Finset.mem_filter.1 huv_mem).2
  let δ := slack (uS, vS)
  have hδ_pos : 0 < δ := by
    have hle := (isValid_iff_constraintArc R).1 hR uS vS huv_prop.1
    by_contra hcon
    have heq : R.rightX uS = R.x vS := by dsimp [δ, slack] at hcon; linarith
    have hreach : Relation.ReflTransGen (TightAdj R) v₀ uS :=
      ((mem_tightComp_iff R v₀ vS).1 huv_prop.2.2).tail (Or.inr ⟨huv_prop.1, heq⟩)
    exact huv_prop.2.1 ((mem_tightComp_iff R v₀ uS).2 hreach)
  let R' := shiftComp R C (-δ)
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · rw [isValid_iff_constraintArc]
    intro a b harc
    have hbase := (isValid_iff_constraintArc R).1 hR a b harc
    rw [Representation.rightX_eq] at hbase ⊢
    dsimp [R', shiftComp]
    by_cases ha : a ∈ C <;> by_cases hb : b ∈ C
    · dsimp [C] at ha hb; simp [ha, hb]; linarith
    · dsimp [C] at ha hb; simp [ha, hb]; linarith
    · have hmin := huv_min (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, harc, ha, hb⟩)
      dsimp [slack] at hmin
      rw [Representation.rightX_eq, Representation.rightX_eq] at hmin
      dsimp [C] at ha hb
      simp only [ha, hb, ↓reduceIte]
      dsimp [δ, slack]; rw [Representation.rightX_eq]; linarith
    · dsimp [C] at ha hb; simp only [ha, hb, ↓reduceIte]; linarith
  · refine numTightComps_shiftComp_lt R v₀ uS (-δ) huv_prop.2.1 ?_
    have huv_tight' : TightAdj R' vS uS := by
      right; refine ⟨huv_prop.1, ?_⟩
      rw [Representation.rightX_eq]; dsimp [R', shiftComp, δ, slack]; rw [Representation.rightX_eq]
      have hu : uS ∉ tightComp R v₀ := huv_prop.2.1
      have hv : vS ∈ tightComp R v₀ := huv_prop.2.2
      simp only [C, hu, hv, ↓reduceIte]; ring
    have hreach_v₀_vS : Relation.ReflTransGen (TightAdj R') v₀ vS :=
      Relation.ReflTransGen.mono (fun _ _ hab ↦ tightAdj_shiftComp R v₀ (-δ) hab) v₀ vS
        ((mem_tightComp_iff R v₀ vS).1 huv_prop.2.2)
    exact (tightComp_eq_of_mem R'
      ((mem_tightComp_iff R' v₀ uS).2 (hreach_v₀_vS.tail huv_tight'))).symm

/-- **Gap-preserving compactification**: every valid representation `R` of `G` can be transformed
into a valid representation `R'` fitting inside `[0, G.totalWidth]` with
`R'.totalGapLength ≤ R.totalGapLength`. -/
theorem exists_valid_fitsInBox_le_totalGap {G : LayeredGraph} (R : Representation G)
    (hR : R.IsValid) :
    ∃ R' : Representation G,
      R'.IsValid ∧ R'.FitsInBox G.totalWidth ∧ R'.totalGapLength ≤ R.totalGapLength := by
  classical
  suffices ∀ (k : ℕ) (R : Representation G), numTightComps R = k → R.IsValid →
      ∃ R' : Representation G,
        R'.IsValid ∧ R'.FitsInBox G.totalWidth ∧ R'.totalGapLength ≤ R.totalGapLength by
    exact this (numTightComps R) R rfl hR
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro R hk hRv
    by_cases hcross : ∃ (v₀ u v : G.Vertex),
        ConstraintArc G u v ∧
        ((u ∈ tightComp R v₀ ∧ v ∉ tightComp R v₀) ∨
         (u ∉ tightComp R v₀ ∧ v ∈ tightComp R v₀))
    · obtain ⟨v₀, u, v, harc, hside⟩ := hcross
      let C := tightComp R v₀
      by_cases hpos : 0 < compGapCoeff C
      · have hin := exists_incoming_of_compGapCoeff_pos C hpos
        obtain ⟨δ, hδ, hR', hlt⟩ := tighten_left hRv hin
        have hgap : (shiftComp R C (-δ)).totalGapLength ≤ R.totalGapLength := by
          rw [totalGapLength_shiftComp]
          have hc : (0 : ℝ) < (compGapCoeff C : ℝ) := by exact_mod_cast hpos
          nlinarith
        obtain ⟨R'', hV'', hBox'', hGap''⟩ := ih (numTightComps (shiftComp R C (-δ)))
          (hk ▸ hlt) (shiftComp R C (-δ)) rfl hR'
        exact ⟨R'', hV'', hBox'', le_trans hGap'' hgap⟩
      · by_cases hneg : compGapCoeff C < 0
        · have hout := exists_outgoing_of_compGapCoeff_neg C hneg
          obtain ⟨δ, hδ, hR', hlt⟩ := tighten_right hRv hout
          have hgap : (shiftComp R C δ).totalGapLength ≤ R.totalGapLength := by
            rw [totalGapLength_shiftComp]
            have hc : (compGapCoeff C : ℝ) < 0 := by exact_mod_cast hneg
            nlinarith
          obtain ⟨R'', hV'', hBox'', hGap''⟩ := ih (numTightComps (shiftComp R C δ))
            (hk ▸ hlt) (shiftComp R C δ) rfl hR'
          exact ⟨R'', hV'', hBox'', le_trans hGap'' hgap⟩
        · have hzero : compGapCoeff C = 0 := by omega
          rcases hside with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · obtain ⟨δ, _, hR', hlt⟩ := tighten_right hRv ⟨u, v, harc, hu, hv⟩
            have hgap : (shiftComp R C δ).totalGapLength = R.totalGapLength := by
              rw [totalGapLength_shiftComp, hzero]; simp
            obtain ⟨R'', hV'', hBox'', hGap''⟩ := ih (numTightComps (shiftComp R C δ))
              (hk ▸ hlt) (shiftComp R C δ) rfl hR'
            exact ⟨R'', hV'', hBox'', by linarith⟩
          · obtain ⟨δ, _, hR', hlt⟩ := tighten_left hRv ⟨u, v, harc, hu, hv⟩
            have hgap : (shiftComp R C (-δ)).totalGapLength = R.totalGapLength := by
              rw [totalGapLength_shiftComp, hzero]; simp
            obtain ⟨R'', hV'', hBox'', hGap''⟩ := ih (numTightComps (shiftComp R C (-δ)))
              (hk ▸ hlt) (shiftComp R C (-δ)) rfl hR'
            exact ⟨R'', hV'', hBox'', by linarith⟩
    · have hsame_comp : ∀ u v, ConstraintArc G u v → tightComp R u = tightComp R v := by
        intro u v harc
        by_contra hne
        have hv_not : v ∉ tightComp R u := fun h ↦ hne (tightComp_eq_of_mem R h).symm
        exact hcross ⟨u, u, v, harc, Or.inl ⟨mem_tightComp_self R u, hv_not⟩⟩
      let compMin : G.Vertex → ℝ := fun v ↦
        ((tightComp R v).image R.x).min'
          ⟨R.x v, Finset.mem_image_of_mem _ (mem_tightComp_self R v)⟩
      have hcompMin_eq : ∀ u v, tightComp R u = tightComp R v → compMin u = compMin v := by
        intro u v heq; dsimp [compMin]; congr 1; rw [heq]
      let R' : Representation G := ⟨fun v ↦ R.x v - compMin v⟩
      refine ⟨R', ?_, ?_, ?_⟩
      · rw [isValid_iff_constraintArc]
        intro u v harc
        have hbase := (isValid_iff_constraintArc R).1 hRv u v harc
        have hcm := hcompMin_eq u v (hsame_comp u v harc)
        rw [Representation.rightX_eq] at hbase ⊢
        dsimp [R']
        linarith
      · rw [Representation.fitsInBox_iff]
        intro v
        have hle : compMin v ≤ R.x v :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (mem_tightComp_self R v))
        have hmem_min := Finset.min'_mem ((tightComp R v).image R.x)
          ⟨R.x v, Finset.mem_image_of_mem _ (mem_tightComp_self R v)⟩
        obtain ⟨u, hu_comp, hu_eq⟩ := Finset.mem_image.1 hmem_min
        have hreach : Relation.ReflTransGen (TightAdj R) u v :=
          tightReach_symm R ((mem_tightComp_iff R v u).1 hu_comp)
        have hspan := tightReach_span_le R hreach
        rw [Representation.rightX_eq] at hspan ⊢
        dsimp [R']
        constructor <;> linarith
      · rw [Representation.totalGapLength_eq, Representation.totalGapLength_eq]
        refine le_of_eq (Finset.sum_congr rfl fun e _ ↦ ?_)
        have hcm := hcompMin_eq (G.horizLeft e) (G.horizRight e)
          (hsame_comp _ _ (Or.inl ⟨e, rfl, rfl⟩))
        rw [Representation.gapWidth_eq, Representation.gapWidth_eq,
          Representation.rightX_eq, Representation.rightX_eq]
        dsimp [R']
        linarith

end Papers.arxiv_2108_10711
