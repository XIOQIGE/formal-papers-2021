module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "A Simple
   Algorithm for Graph Reconstruction", arXiv:2112.04549, https://arxiv.org/abs/2112.04549, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04549.Defs
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Connected 2-Regular Graphs (`cycleGraph n`)

Formalizes the `Δ = 2` special cases of Sections 3.3 and 5 of Mathieu and Zhou (`arXiv:2112.04549`):

* `connected_twoRegular_iso_cycleGraph`: every connected `2`-regular graph on `Fin n` (`n ≥ 3`) is
  isomorphic to `SimpleGraph.cycleGraph n` (`main.tex:664, 779`).
* `card_distinguishers_twoRegular_ge`: every pair `{v, w}` with `δ(v, w) ≥ 2` in a connected
  `2`-regular graph on `Fin n` has at least `n - 4` distinguishers (`main.tex:666`).
* `twoRegular_exists_noncommon_neighbor`: for `n ≥ 4`, every edge `(a, b)` has a vertex
  `c ∉ {a, b}` adjacent to `b` and not adjacent to `a` (`main.tex:780-783`).
-/

public section

open Finset

namespace Papers.arxiv_2112_04549

/-- Every connected `2`-regular graph `G` on `Fin n` (`n ≥ 3`) is isomorphic to
`SimpleGraph.cycleGraph n`. -/
theorem connected_twoRegular_iso_cycleGraph {n : ℕ} (hn : 3 ≤ n) (G : ConnectedRegularGraph n 2) :
    Nonempty (G.graph ≃g SimpleGraph.cycleGraph n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  have hreg : ∀ v : Fin n, G.graph.degree v = 2 := fun v ↦ G.isRegularOfDegree.degree_eq v
  let v₀ : Fin n := ⟨0, by omega⟩
  have hdeg0 : (G.graph.neighborFinset v₀).card = 2 := by
    rw [G.graph.card_neighborFinset_eq_degree, hreg v₀]
  obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by omega : 0 < (G.graph.neighborFinset v₀).card)
  have hadj01 : G.graph.Adj v₀ v₁ := (G.graph.mem_neighborFinset v₀ v₁).mp hv₁
  let nextVert (prev cur : Fin n) : Fin n :=
    if h : ((G.graph.neighborFinset cur).erase prev).Nonempty then h.choose else cur
  have hnext_spec : ∀ prev cur : Fin n, G.graph.Adj prev cur →
      G.graph.Adj cur (nextVert prev cur) ∧ nextVert prev cur ≠ prev := by
    intro prev cur hadj
    have hmem : prev ∈ G.graph.neighborFinset cur :=
      (G.graph.mem_neighborFinset cur prev).mpr hadj.symm
    have hcard : ((G.graph.neighborFinset cur).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, G.graph.card_neighborFinset_eq_degree, hreg cur]
    have hne : ((G.graph.neighborFinset cur).erase prev).Nonempty :=
      Finset.card_pos.mp (by omega)
    have hch := hne.choose_spec
    simp only [nextVert, dite_eq_left hne]
    exact ⟨(G.graph.mem_neighborFinset cur _).mp (Finset.mem_of_mem_erase hch),
      (Finset.mem_erase.mp hch).1⟩
  have hnext_uniq : ∀ prev cur w : Fin n, G.graph.Adj prev cur → G.graph.Adj cur w → w ≠ prev →
      w = nextVert prev cur := by
    intro prev cur w hadj hadjw hw
    have hmem : prev ∈ G.graph.neighborFinset cur :=
      (G.graph.mem_neighborFinset cur prev).mpr hadj.symm
    have hcard : ((G.graph.neighborFinset cur).erase prev).card = 1 := by
      rw [Finset.card_erase_of_mem hmem, G.graph.card_neighborFinset_eq_degree, hreg cur]
    have hw_mem : w ∈ (G.graph.neighborFinset cur).erase prev :=
      Finset.mem_erase.mpr ⟨hw, (G.graph.mem_neighborFinset cur w).mpr hadjw⟩
    have hn_spec := hnext_spec prev cur hadj
    have hn_mem : nextVert prev cur ∈ (G.graph.neighborFinset cur).erase prev :=
      Finset.mem_erase.mpr ⟨hn_spec.2, (G.graph.mem_neighborFinset cur _).mpr hn_spec.1⟩
    exact Finset.card_le_one.mp hcard.le w hw_mem (nextVert prev cur) hn_mem
  let step : Fin n × Fin n → Fin n × Fin n := fun p ↦ (p.2, nextVert p.1 p.2)
  let seq : ℕ → Fin n := fun k ↦ (step^[k] (v₀, v₁)).1
  have hseq_adj : ∀ k : ℕ, G.graph.Adj (seq k) (seq (k + 1)) := by
    have hpair : ∀ k : ℕ, G.graph.Adj (step^[k] (v₀, v₁)).1 (step^[k] (v₀, v₁)).2 := by
      intro k
      induction k with
      | zero => exact hadj01
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (hnext_spec _ _ ih).1
    intro k
    have hstep : seq (k + 1) = (step^[k] (v₀, v₁)).2 := by
      simp only [seq, Function.iterate_succ_apply', step]
    rw [hstep]
    exact hpair k
  have hseq_succ2 : ∀ k : ℕ, seq (k + 2) = nextVert (seq k) (seq (k + 1)) := by
    intro k
    simp only [seq, Function.iterate_succ_apply', step]
  have hseq_ne2 : ∀ k : ℕ, seq (k + 2) ≠ seq k := by
    intro k
    rw [hseq_succ2 k]
    exact (hnext_spec (seq k) (seq (k + 1)) (hseq_adj k)).2
  have hex_rep : ∃ L : ℕ, 1 ≤ L ∧ ∃ j < L, seq j = seq L := by
    have hnot_inj : ¬ Function.Injective seq := fun hinj ↦ by
      have := Finite.of_injective seq hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨j, by omega, i, hlt, hij⟩
    · exact ⟨i, by omega, j, hgt, hij.symm⟩
  set L := Nat.find hex_rep with hL_def
  have hL_spec : 1 ≤ L ∧ ∃ j < L, seq j = seq L := Nat.find_spec hex_rep
  have hL_min : ∀ m < L, ∀ i < m, seq i ≠ seq m := by
    intro m hm i hi heq
    exact Nat.find_min hex_rep hm ⟨by omega, i, hi, heq⟩
  obtain ⟨hL1, j₀, hj₀L, hj₀_eq⟩ := hL_spec
  have hj₀_zero : j₀ = 0 := by
    by_contra hjne
    have hj1 : 1 ≤ j₀ := by omega
    have hL3 : 3 ≤ L := by
      by_cases hL2 : L = 2
      · have hj1' : j₀ = 1 := by omega
        rw [hL2, hj1'] at hj₀_eq
        exact absurd hj₀_eq (hseq_adj 1).ne
      · omega
    have hadj_a : G.graph.Adj (seq j₀) (seq (j₀ - 1)) := by
      have := hseq_adj (j₀ - 1)
      rw [Nat.sub_add_cancel hj1] at this
      exact this.symm
    have hadj_b : G.graph.Adj (seq j₀) (seq (j₀ + 1)) := hseq_adj j₀
    have hadj_c : G.graph.Adj (seq j₀) (seq (L - 1)) := by
      rw [hj₀_eq]
      have := hseq_adj (L - 1)
      rw [Nat.sub_add_cancel hL1] at this
      exact this.symm
    have hne_ab : seq (j₀ - 1) ≠ seq (j₀ + 1) := by
      have := hseq_ne2 (j₀ - 1)
      have h1 : j₀ - 1 + 2 = j₀ + 1 := by omega
      rw [h1] at this
      exact this.symm
    have hne_ac : seq (j₀ - 1) ≠ seq (L - 1) := hL_min (L - 1) (by omega) (j₀ - 1) (by omega)
    have hj₀_lt : j₀ < L - 1 := by
      by_contra h
      have hjeq : j₀ = L - 1 := by omega
      rw [hjeq] at hj₀_eq
      have hadjL := hseq_adj (L - 1)
      rw [Nat.sub_add_cancel hL1] at hadjL
      exact hadjL.ne hj₀_eq
    have hne_bc : seq (j₀ + 1) ≠ seq (L - 1) := by
      by_cases hEq : j₀ + 1 = L - 1
      · intro h
        have hseq_eq : seq (L - 2) = seq L := by
          have h2 : j₀ = L - 2 := by omega
          rwa [← h2]
        have hne := hseq_ne2 (L - 2)
        have h3 : L - 2 + 2 = L := by omega
        rw [h3] at hne
        exact hne.symm hseq_eq
      · exact hL_min (L - 1) (by omega) (j₀ + 1) (by omega)
    have h3sub : ({seq (j₀ - 1), seq (j₀ + 1), seq (L - 1)} : Finset (Fin n)) ⊆
        G.graph.neighborFinset (seq j₀) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.graph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hadj_a
      · exact hadj_b
      · exact hadj_c
    have h3card : 3 ≤ (G.graph.neighborFinset (seq j₀)).card := by
      calc 3 = ({seq (j₀ - 1), seq (j₀ + 1), seq (L - 1)} : Finset (Fin n)).card := by
            rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
              Finset.card_pair hne_bc]
        _ ≤ (G.graph.neighborFinset (seq j₀)).card := Finset.card_le_card h3sub
    rw [G.graph.card_neighborFinset_eq_degree, hreg] at h3card
    omega
  subst hj₀_zero
  have hL3 : 3 ≤ L := by
    by_cases h1 : L = 1
    · rw [h1] at hj₀_eq; exact absurd hj₀_eq (hseq_adj 0).ne
    · by_cases h2 : L = 2
      · rw [h2] at hj₀_eq; exact absurd hj₀_eq.symm (hseq_ne2 0)
      · omega
  let Cyc : Finset (Fin n) := (Finset.range L).image seq
  have hCyc_closed : ∀ u ∈ Cyc, ∀ w : Fin n, G.graph.Adj u w → w ∈ Cyc := by
    intro u hu w hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hiL : i < L := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0
      have hadj1 : G.graph.Adj (seq 0) (seq 1) := hseq_adj 0
      have hadj2 : G.graph.Adj (seq 0) (seq (L - 1)) := by
        rw [hj₀_eq]
        have := hseq_adj (L - 1)
        rw [Nat.sub_add_cancel hL1] at this
        exact this.symm
      have hne12 : seq 1 ≠ seq (L - 1) := hL_min (L - 1) (by omega) 1 (by omega)
      have hpair : G.graph.neighborFinset (seq 0) = {seq 1, seq (L - 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [G.graph.mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact hadj1
          · exact hadj2
        · rw [G.graph.card_neighborFinset_eq_degree, hreg, Finset.card_pair hne12]
      have hw : w ∈ ({seq 1, seq (L - 1)} : Finset (Fin n)) := by
        rw [← hpair, G.graph.mem_neighborFinset]; exact hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
      · exact Finset.mem_image.mpr ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
    · have hi1 : 1 ≤ i := by omega
      have hadj_prev : G.graph.Adj (seq (i - 1)) (seq i) := by
        have := hseq_adj (i - 1)
        rwa [Nat.sub_add_cancel hi1] at this
      by_cases hw_prev : w = seq (i - 1)
      · rw [hw_prev]
        exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), rfl⟩
      · have hw_eq : w = seq (i + 1) := by
          have h := hnext_uniq (seq (i - 1)) (seq i) w hadj_prev hadj hw_prev
          have h2 := hseq_succ2 (i - 1)
          have ha : i - 1 + 1 = i := by omega
          have hb : i - 1 + 2 = i + 1 := by omega
          rw [ha, hb] at h2
          exact h.trans h2.symm
        rw [hw_eq]
        by_cases hlast : i + 1 = L
        · rw [hlast, ← hj₀_eq]
          exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
        · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hCyc_walk : ∀ {a b : Fin n}, G.graph.Walk a b → a ∈ Cyc → b ∈ Cyc := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hadj _ ih => intro hx; exact ih (hCyc_closed x hx y hadj)
  have hCyc_univ : ∀ w : Fin n, w ∈ Cyc := by
    intro w
    have h0 : seq 0 ∈ Cyc := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    obtain ⟨p⟩ := G.connected (seq 0) w
    exact hCyc_walk p h0
  have hCyc_card : Cyc.card = L := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      have hiL := Finset.mem_range.mp hi
      have hjL := Finset.mem_range.mp hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hL_min j hjL i hlt hij
      · exact hL_min i hiL j hgt hij.symm
  have hLn : L = n := by
    have huniv : Cyc = Finset.univ := Finset.eq_univ_of_forall hCyc_univ
    rw [← hCyc_card, huniv, Finset.card_univ, Fintype.card_fin]
  let f : Fin n → Fin n := fun i ↦ seq i.1
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hne' : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hL_min j.1 (by omega) i.1 hlt hij
    · exact hL_min i.1 (by omega) j.1 hgt hij.symm
  let e : Fin n ≃ Fin n :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
  have he_adj_succ : ∀ i : Fin n, G.graph.Adj (e i) (e (i + 1)) := by
    intro i
    change G.graph.Adj (seq i.1) (seq (i + 1).1)
    have h1 : (1 : Fin n).1 = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    by_cases hlast : i.1 + 1 < n
    · have hv : (i + 1).1 = i.1 + 1 := by
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt hlast]
      rw [hv]
      exact hseq_adj i.1
    · have hi : i.1 = n - 1 := by omega
      have hv : (i + 1).1 = 0 := by
        rw [Fin.val_add, h1, hi, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self]
      rw [hv, hj₀_eq, hLn]
      have h1' := hseq_adj (n - 1)
      have h2 : n - 1 + 1 = n := by omega
      rw [hi]
      rwa [h2] at h1'
  refine ⟨({ toEquiv := e, map_rel_iff' := ?_ } : SimpleGraph.cycleGraph n ≃g G.graph).symm⟩
  intro i j
  constructor
  · intro hadj
    have h1 : G.graph.Adj (e i) (e (i + 1)) := he_adj_succ i
    have h2 : G.graph.Adj (e i) (e (i - 1)) := by
      have := he_adj_succ (i - 1)
      simpa using this.symm
    have hne : e (i + 1) ≠ e (i - 1) := by
      intro h
      have hij : i + 1 = i - 1 := e.injective h
      have h1v : (1 : Fin n).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      have h2eq : (1 : Fin n) + 1 = 0 := by
        have hsub : (i + 1) - (i - 1) = 0 := sub_eq_zero.mpr hij
        have heq : (i + 1) - (i - 1) = (1 : Fin n) + 1 := by abel
        exact heq.symm.trans hsub
      have hval : ((1 : Fin n) + 1).1 = 2 := by
        rw [Fin.val_add, h1v]
        exact Nat.mod_eq_of_lt (by omega)
      have h0 : ((1 : Fin n) + 1).1 = 0 := by rw [h2eq]; rfl
      omega
    have hpair : G.graph.neighborFinset (e i) = {e (i + 1), e (i - 1)} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [G.graph.mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact h1
        · exact h2
      · rw [G.graph.card_neighborFinset_eq_degree, hreg, Finset.card_pair hne]
    have hj_mem : e j ∈ ({e (i + 1), e (i - 1)} : Finset (Fin n)) := by
      rw [← hpair, G.graph.mem_neighborFinset]; exact hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj_mem
    rcases hj_mem with h | h
    · have : j = i + 1 := e.injective h
      rw [this]
      exact TauCeti.cycleGraph_adj_add_one hn i
    · have : j = i - 1 := e.injective h
      rw [this]
      have := TauCeti.cycleGraph_adj_add_one hn (i - 1)
      simpa using this.symm
  · intro hcyc
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hcyc with rfl | rfl
    · exact he_adj_succ i
    · exact (he_adj_succ j).symm

/-- Distance formula on `SimpleGraph.cycleGraph n`: for `n ≥ 3` and `a b : Fin n`,
`dist a b = min (b - a).1 (a - b).1`. -/
private theorem dist_cycleGraph {n : ℕ} (hn : 3 ≤ n) (a b : Fin n) :
    (SimpleGraph.cycleGraph n).dist a b = min (b - a).1 (a - b).1 := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have hwalk_add : ∀ (x : Fin n) (k : ℕ),
      (SimpleGraph.cycleGraph n).edist x (x + Fin.ofNat n k) ≤ k := by
    intro x k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hadj := TauCeti.cycleGraph_adj_add_one hn (x + Fin.ofNat n k)
      have hsucc : x + Fin.ofNat n (k + 1) = (x + Fin.ofNat n k) + 1 := by
        apply Fin.ext
        simp only [Fin.val_add, Fin.val_ofNat, h1v]
        calc (x.1 + (k + 1) % n) % n
            = (x.1 + (k + 1)) % n := Nat.add_mod_mod _ _ _
          _ = (x.1 + k + 1) % n := by rw [Nat.add_assoc]
          _ = ((x.1 + k) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
          _ = ((x.1 + k % n) % n + 1) % n := by rw [Nat.add_mod_mod]
      calc (SimpleGraph.cycleGraph n).edist x (x + Fin.ofNat n (k + 1))
          = (SimpleGraph.cycleGraph n).edist x ((x + Fin.ofNat n k) + 1) := by rw [hsucc]
        _ ≤ (SimpleGraph.cycleGraph n).edist x (x + Fin.ofNat n k) + 1 := by
            rw [SimpleGraph.edist_comm (u := x),
              SimpleGraph.edist_comm (u := x) (v := x + Fin.ofNat n k)]
            exact hadj.symm.edist_le_edist_add_one x
        _ ≤ (k : ℕ∞) + 1 := add_le_add ih le_rfl
        _ = ((k + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  have hofNat_val : ∀ z : Fin n, Fin.ofNat n z.1 = z := fun z ↦
    Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt z.2])
  have hconn : (SimpleGraph.cycleGraph n).Connected := by
    have hpre : (SimpleGraph.cycleGraph n).Preconnected := fun x y ↦ by
      rw [← SimpleGraph.edist_ne_top_iff_reachable]
      have hle := hwalk_add x (y - x).1
      rw [hofNat_val, add_sub_cancel] at hle
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    exact ⟨hpre⟩
  have hle1 : (SimpleGraph.cycleGraph n).dist a b ≤ (b - a).1 := by
    have h := hwalk_add a (b - a).1
    rw [hofNat_val, add_sub_cancel, ← (hconn a b).coe_dist_eq_edist] at h
    exact_mod_cast h
  have hle2 : (SimpleGraph.cycleGraph n).dist a b ≤ (a - b).1 := by
    rw [SimpleGraph.dist_comm]
    have h := hwalk_add b (a - b).1
    rw [hofNat_val, add_sub_cancel, ← (hconn b a).coe_dist_eq_edist] at h
    exact_mod_cast h
  refine le_antisymm (le_min hle1 hle2) ?_
  obtain ⟨p, hp⟩ := (hconn a b).exists_walk_length_eq_dist
  rw [← hp]
  clear hle1 hle2 hp
  induction p with
  | nil => simp
  | @cons x y z hadj p' ih =>
    simp only [SimpleGraph.Walk.length_cons]
    have h1 : ∀ u v : Fin n, (SimpleGraph.cycleGraph n).Adj u v →
        ∀ w : Fin n, min (w - u).1 (u - w).1 ≤ min (w - v).1 (v - w).1 + 1 := by
      intro u v huv w
      have hstep : ∀ d : Fin n, min (d + 1).1 (-(d + 1)).1 ≤ min d.1 (-d).1 + 1 ∧
          min d.1 (-d).1 ≤ min (d + 1).1 (-(d + 1)).1 + 1 := by
        intro d
        have hd : d.1 < n := d.2
        have hneg : ∀ t : Fin n, (-t).1 = if t.1 = 0 then 0 else n - t.1 := by
          intro t
          by_cases ht : t.1 = 0
          · have : t = 0 := Fin.ext ht; simp [this]
          · rw [ite_eq_right ht, Fin.val_neg']
            have : 0 < t.1 := Nat.pos_of_ne_zero ht
            exact Nat.mod_eq_of_lt (by omega)
        have hadd : (d + 1).1 = if d.1 + 1 = n then 0 else d.1 + 1 := by
          have hval : (d + 1).1 = (d.1 + 1) % n := by rw [Fin.val_add, h1v]
          by_cases hdn : d.1 + 1 = n
          · rw [ite_eq_left hdn, hval, hdn, Nat.mod_self]
          · rw [ite_eq_right hdn, hval, Nat.mod_eq_of_lt (by omega)]
        rw [hneg d, hneg (d + 1), hadd]
        by_cases h0 : d.1 = 0
        · have h1n : (1 : ℕ) ≠ n := by omega
          simp [h0, h1n]
        · by_cases hdn : d.1 + 1 = n
          · simp [h0, hdn]; omega
          · simp [h0, hdn]; omega
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
      · have h := (hstep (w - (u + 1))).1
        have heq1 : (w - (u + 1)) + 1 = w - u := by abel
        have heq2 : -(w - u) = u - w := by abel
        have heq3 : -(w - (u + 1)) = (u + 1) - w := by abel
        rwa [heq1, heq2, heq3] at h
      · have h' := (hstep (w - (v + 1))).2
        have ha1 : (w - (v + 1)) + 1 = w - v := by abel
        have ha2 : -(w - (v + 1)) = (v + 1) - w := by abel
        have ha3 : -(w - v) = v - w := by abel
        rwa [ha1, ha2, ha3] at h'
    exact (h1 x y hadj z).trans (Nat.add_le_add_right ih 1)

/-- **Ring distinguisher bound (`main.tex:666`)**: in any connected `2`-regular graph `G` on `Fin n`
(`n ≥ 3`), every pair `{v, w}` with `δ(v, w) ≥ 2` has at least `n - 4` distinguishers. -/
theorem card_distinguishers_twoRegular_ge {n : ℕ} (hn : 3 ≤ n) (G : ConnectedRegularGraph n 2)
    {v w : Fin n} (hd : 2 ≤ G.graph.dist v w) :
    n - 4 ≤ (distinguishers G.graph v w).card := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨iso⟩ := connected_twoRegular_iso_cycleGraph hn G
  have hcard_iso : (distinguishers G.graph v w).card =
      (distinguishers (SimpleGraph.cycleGraph n) (iso v) (iso w)).card := by
    refine Finset.card_bij (fun u _ ↦ iso u) (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ iso.injective h)
      (fun u' hu' ↦ ?_)
    · rw [mem_distinguishers, distinguishes_iff] at hu ⊢
      simpa [SimpleGraph.Iso.edist_eq] using hu
    · refine ⟨iso.symm u', ?_, iso.apply_symm_apply u'⟩
      rw [mem_distinguishers, distinguishes_iff] at hu' ⊢
      have h1 : G.graph.edist (iso.symm u') v = (SimpleGraph.cycleGraph n).edist u' (iso v) := by
        simpa using (iso.edist_eq (iso.symm u') v).symm
      have h2 : G.graph.edist (iso.symm u') w = (SimpleGraph.cycleGraph n).edist u' (iso w) := by
        simpa using (iso.edist_eq (iso.symm u') w).symm
      rwa [h1, h2]
  rw [hcard_iso]
  have hconnC : (SimpleGraph.cycleGraph n).Connected := iso.connected_iff.mp G.connected
  have hd' : 2 ≤ (SimpleGraph.cycleGraph n).dist (iso v) (iso w) := by
    rw [iso.dist_eq v w]
    exact hd
  set a := iso v
  set b := iso w
  have hcompl_le4 : ((distinguishers (SimpleGraph.cycleGraph n) a b)ᶜ).card ≤ 4 := by
    suffices ∀ x y : Fin n, 2 ≤ (SimpleGraph.cycleGraph n).dist x y → (y - x).1 ≤ (x - y).1 →
        ((distinguishers (SimpleGraph.cycleGraph n) x y)ᶜ).card ≤ 4 by
      rcases le_total (b - a).1 (a - b).1 with hle | hle
      · exact this a b hd' hle
      · rw [distinguishers_comm]
        exact this b a (by rwa [SimpleGraph.dist_comm]) hle
    intro x y hxy hle_xy
    set d : ℕ := (y - x).1
    have hd_dist : (SimpleGraph.cycleGraph n).dist x y = d := by
      rw [dist_cycleGraph hn x y, min_eq_left hle_xy]
    have hd2 : 2 ≤ d := hd_dist ▸ hxy
    have h2d : 2 * d ≤ n := by
      have hne : (y - x).1 ≠ 0 := by omega
      have hneg : (x - y).1 = n - (y - x).1 := by
        have h1 : x - y = -(y - x) := by abel
        rw [h1, Fin.val_neg']
        have hpos : 0 < (y - x).1 := Nat.pos_of_ne_zero hne
        exact Nat.mod_eq_of_lt (by omega)
      omega
    let S_cand : Finset ℕ := {d / 2, (d + 1) / 2, (n + d) / 2, (n + d + 1) / 2}
    have hS_card : S_cand.card ≤ 4 := by
      calc S_cand.card
          ≤ ({(d + 1) / 2, (n + d) / 2, (n + d + 1) / 2} : Finset ℕ).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ ({(n + d) / 2, (n + d + 1) / 2} : Finset ℕ).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({(n + d + 1) / 2} : Finset ℕ).card + 1 + 1 + 1 :=
            Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ = 4 := by simp
    refine (Finset.card_le_card_of_injOn (fun u : Fin n ↦ (u - x).1) (fun u hu ↦ ?_)
      (fun u₁ _ u₂ _ h ↦ ?_)).trans hS_card
    · have hnd : ¬ Distinguishes (SimpleGraph.cycleGraph n) u x y := by
        simpa [mem_distinguishers] using hu
      rw [distinguishes_iff_dist_add_two_of_connected hconnC] at hnd
      push Not at hnd
      rw [dist_cycleGraph hn u x, dist_cycleGraph hn u y] at hnd
      set k : ℕ := (u - x).1
      have hk_lt : k < n := (u - x).2
      have hxu : (x - u).1 = if k = 0 then 0 else n - k := by
        have h1 : x - u = -(u - x) := by abel
        rw [h1]
        by_cases hk0 : k = 0
        · have : u - x = 0 := Fin.ext hk0; simp [this, hk0]
        · rw [ite_eq_right hk0, Fin.val_neg']
          have : 0 < k := Nat.pos_of_ne_zero hk0
          exact Nat.mod_eq_of_lt (by omega)
      have huy : (u - y).1 = if d ≤ k then k - d else k + n - d := by
        have h1 : u - y = (u - x) - (y - x) := by abel
        rw [h1, Fin.val_sub]
        split_ifs with hdk
        · have hsub : (n - d + k) = n + (k - d) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hsub : n - d + k = k + n - d := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
      have hyu : (y - u).1 = if k ≤ d then d - k else d + n - k := by
        have h1 : y - u = (y - x) - (u - x) := by abel
        rw [h1, Fin.val_sub]
        split_ifs with hkd
        · have hsub : n - k + d = n + (d - k) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have hsub : n - k + d = d + n - k := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)]
      rw [hxu, huy, hyu] at hnd
      change k ∈ S_cand
      simp only [S_cand, Finset.mem_insert, Finset.mem_singleton]
      split_ifs at hnd <;> omega
    · have hsub : u₁ - x = u₂ - x := Fin.ext h
      exact sub_left_injective hsub
  have htot := Finset.card_add_card_compl (distinguishers (SimpleGraph.cycleGraph n) a b)
  rw [Fintype.card_fin] at htot
  omega

/-- For `n ≥ 4`, every connected `2`-regular graph has the triangle-free edge-witness property
(`\label{lem:metric-dimension}`, `Δ = 2` case, `main.tex:778-783`). -/
theorem twoRegular_exists_noncommon_neighbor {n : ℕ} (hn : 4 ≤ n)
    (G : ConnectedRegularGraph n 2) {a b : Fin n} (hab : G.graph.Adj a b) :
    ∃ c : Fin n, c ≠ a ∧ c ≠ b ∧ G.graph.Adj b c ∧ ¬ G.graph.Adj a c := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨iso⟩ := connected_twoRegular_iso_cycleGraph (by omega) G
  have hadj_c : (SimpleGraph.cycleGraph n).Adj (iso a) (iso b) := iso.map_rel_iff.mpr hab
  have hstep : ∀ x y : Fin n, (SimpleGraph.cycleGraph n).Adj x y →
      ∃ z : Fin n, z ≠ x ∧ z ≠ y ∧ (SimpleGraph.cycleGraph n).Adj y z ∧
        ¬ (SimpleGraph.cycleGraph n).Adj x z := by
    intro x y hxy
    have h1v : (1 : Fin n).1 = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
    have hne_ofNat : ∀ k : ℕ, 0 < k → k < n → Fin.ofNat n k ≠ 0 := by
      intro k hk0 hkn h0
      have hv : (Fin.ofNat n k).1 = k := by rw [Fin.val_ofNat, Nat.mod_eq_of_lt hkn]
      have hv0 : (Fin.ofNat n k).1 = 0 := by rw [h0]; rfl
      omega
    have hadd_ofNat : ∀ (u : Fin n) (k : ℕ), u + Fin.ofNat n (k + 1) = u + Fin.ofNat n k + 1 := by
      intro u k
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_ofNat, h1v]
      calc (u.1 + (k + 1) % n) % n
          = (u.1 + (k + 1)) % n := Nat.add_mod_mod _ _ _
        _ = (u.1 + k + 1) % n := by rw [Nat.add_assoc]
        _ = ((u.1 + k) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
        _ = ((u.1 + k % n) % n + 1) % n := by rw [Nat.add_mod_mod]
    have h1_eq : (1 : Fin n) = Fin.ofNat n 1 := rfl
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hxy with rfl | rfl
    · refine ⟨x + Fin.ofNat n 2, ?_, ?_, ?_, ?_⟩
      · intro h
        exact hne_ofNat 2 (by omega) (by omega) (by simpa using congrArg (· - x) h)
      · intro h
        have h10 : (1 : Fin n) = 0 := by
          have := congrArg (· - (x + 1)) h
          rw [hadd_ofNat x 1] at this
          have hL : x + Fin.ofNat n 1 + 1 - (x + 1) = 1 := by rw [← h1_eq]; abel
          have hR : x + 1 - (x + 1) = 0 := sub_self _
          exact hL.symm.trans (this.trans hR)
        exact hne_ofNat 1 (by omega) (by omega) h10
      · rw [hadd_ofNat x 1, ← h1_eq]
        exact TauCeti.cycleGraph_adj_add_one (by omega) (x + 1)
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · have h10 : (1 : Fin n) = 0 := by
            have := congrArg (· - (x + 1)) h
            rw [hadd_ofNat x 1] at this
            have hL : x + Fin.ofNat n 1 + 1 - (x + 1) = 1 := by rw [← h1_eq]; abel
            have hR : x + 1 - (x + 1) = 0 := sub_self _
            exact hL.symm.trans (this.trans hR)
          exact hne_ofNat 1 (by omega) (by omega) h10
        · have h30 : Fin.ofNat n 3 = 0 := by
            have := congrArg (· - x) h
            rw [← hadd_ofNat x 2] at this
            simpa using this.symm
          exact hne_ofNat 3 (by omega) (by omega) h30
    · refine ⟨y - 1, ?_, ?_, ?_, ?_⟩
      · intro h
        have h20 : Fin.ofNat n 2 = 0 := by
          have := congrArg (· - (y - 1)) h
          have hR : y + 1 - (y - 1) = Fin.ofNat n 2 := by
            apply Fin.ext
            rw [show y + 1 - (y - 1) = (1 : Fin n) + 1 by abel, Fin.val_add, h1v,
              Fin.val_ofNat]
          rw [sub_self, hR] at this
          exact this.symm
        exact hne_ofNat 2 (by omega) (by omega) h20
      · intro h
        have h10 : (1 : Fin n) = 0 := by
          have := congrArg (fun t ↦ y - t) h
          have hL : y - (y - 1) = 1 := by abel
          have hR : y - y = 0 := sub_self _
          exact hL.symm.trans (this.trans hR)
        exact hne_ofNat 1 (by omega) (by omega) h10
      · have := TauCeti.cycleGraph_adj_add_one (by omega) (y - 1)
        simpa using this.symm
      · intro hadj
        rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
        · have h30 : Fin.ofNat n 3 = 0 := by
            have := congrArg (· - (y - 1)) h
            have hR : y + 1 + 1 - (y - 1) = Fin.ofNat n 3 := by
              rw [show y + 1 + 1 - (y - 1) = (1 : Fin n) + 1 + 1 by abel]
              apply Fin.ext
              simp only [Fin.val_add, Fin.val_ofNat, h1v]
              rw [Nat.mod_add_mod]
            rw [sub_self, hR] at this
            exact this.symm
          exact hne_ofNat 3 (by omega) (by omega) h30
        · have h10 : (1 : Fin n) = 0 := by
            have := congrArg (· - y) h
            have hL : y + 1 - y = 1 := by abel
            have hR : y - 1 + 1 - y = 0 := by abel
            exact hL.symm.trans (this.trans hR)
          exact hne_ofNat 1 (by omega) (by omega) h10
  obtain ⟨z, hza, hzb, hbz, hnaz⟩ := hstep (iso a) (iso b) hadj_c
  refine ⟨iso.symm z, fun h ↦ hza (by rw [← h, iso.apply_symm_apply]),
    fun h ↦ hzb (by rw [← h, iso.apply_symm_apply]), ?_, ?_⟩
  · exact iso.map_rel_iff.mp (by simpa using hbz)
  · intro h; exact hnaz (by simpa using iso.map_rel_iff.mpr h)

end Papers.arxiv_2112_04549
