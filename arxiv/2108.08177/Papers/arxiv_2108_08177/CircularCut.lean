module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.Embeddings
public import Papers.arxiv_2108_08177.Isoperimetric
public import PaperLib.Combinatorics.VertexSpan.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Data.Nat.Dist
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Circular Arcs, Antipodal Edge Cuts, and Congestion-Sum Identity

This module formalizes the canonical $2^{n-1}$-vertex circular arcs `circularArc n i`, the
antipodal two-edge cuts `circularCutEdges n i` on $C_{2^n}$, shortest-path crossing counts, and the
edge-congestion wirelength formula `\eqref{claim6}` from Section 1 of Qinghui Liu and Zhiyi Tang,
*A note on circular wirelength for hypercubes* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.circularArc`, `Papers.arxiv_2108_08177.circularCutEdges`:
  canonical $2^{n-1}$-vertex arc on `Fin (2 ^ n)` and its two-edge antipodal cut $S_i$.
* `Papers.arxiv_2108_08177.pairwiseDisjoint_circularCutEdges`,
  `Papers.arxiv_2108_08177.biUnion_circularCutEdges`: partition of $E(C_{2^n})$ into the
  $2^{n-1}$ antipodal edge cuts $S_i$.
* `Papers.arxiv_2108_08177.card_edges_inter_circularCutEdges`,
  `Papers.arxiv_2108_08177.edgeCongestion_circularCutEdges`,
  `Papers.arxiv_2108_08177.wirelength_eq_sum_edgeCongestion_circularCutEdges`,
  `Papers.arxiv_2108_08177.wirelength_eq_sum_hypercubeTheta_arc`: exact crossing count of
  shortest paths, congestion equality $EC_\eta(S_i) = \theta(n, \eta^{-1}(A_i))$, and the
  wirelength identity `\eqref{claim6}`.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 1
  (`\eqref{claim6}`, lines 126--145): `circularArc`, `circularCutEdges`,
  `edgeCongestion_circularCutEdges`, `wirelength_eq_sum_hypercubeTheta_arc`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph

/-- Canonical `2 ^ (n - 1)`-vertex arc `{i + d | d < 2 ^ (n - 1)}` on `Fin (2 ^ n)`. -/
def circularArc (n : ℕ) (i : Fin (2 ^ (n - 1))) : Finset (Fin (2 ^ n)) :=
  let hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  Finset.univ.image fun d : Fin (2 ^ (n - 1)) ↦ Fin.castLE hle i + Fin.castLE hle d

theorem circularArc_def (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    circularArc n i =
      Finset.univ.image (fun d : Fin (2 ^ (n - 1)) ↦
        Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)) i +
          Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)) d) := by rfl

@[simp, grind =]
theorem mem_circularArc_iff {n : ℕ} {i : Fin (2 ^ (n - 1))} {x : Fin (2 ^ n)} :
    x ∈ circularArc n i ↔
      (x - Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)) i).val <
        2 ^ (n - 1) := by
  let hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  rw [circularArc_def, mem_image]
  refine ⟨fun ⟨d, _, hd⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · have hsub : x - Fin.castLE hle i = Fin.castLE hle d := sub_eq_of_eq_add' hd.symm
    rw [hsub, Fin.val_castLE]
    exact d.isLt
  · refine ⟨⟨(x - Fin.castLE hle i).val, hlt⟩, mem_univ _, ?_⟩
    have hcast : Fin.castLE hle ⟨(x - Fin.castLE hle i).val, hlt⟩ = x - Fin.castLE hle i := by
      ext; rfl
    rw [hcast, add_sub_cancel]

@[simp]
theorem card_circularArc (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    (circularArc n i).card = 2 ^ (n - 1) := by
  let hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  rw [circularArc_def, Finset.card_image_of_injective _ fun d₁ d₂ h ↦
    Fin.castLE_injective hle (add_left_cancel h), Finset.card_univ, Fintype.card_fin]

/-- Two-edge antipodal cut `S_i` on `cycleGraph (2 ^ n)` induced by `circularArc n i`. -/
noncomputable def circularCutEdges (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    Finset (Sym2 (Fin (2 ^ n))) :=
  (cycleGraph (2 ^ n)).cutEdgeFinset (circularArc n i)

theorem circularCutEdges_def (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    circularCutEdges n i = (cycleGraph (2 ^ n)).cutEdgeFinset (circularArc n i) := by rfl

private lemma two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← Nat.sub_add_cancel hn, pow_succ']; simp

private lemma val_neg_one_two_pow {n : ℕ} (hn : 1 ≤ n) :
    ((-1 : Fin (2 ^ n))).val = 2 ^ n - 1 := by
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_eq_two_mul hn
  have h1lt : 1 < 2 ^ n := by have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega
  have h1val : (1 : Fin (2 ^ n)).val = 1 := Nat.mod_eq_of_lt h1lt
  have h1ne : (1 : Fin (2 ^ n)) ≠ 0 := Fin.ne_of_val_ne (by rw [h1val, Fin.val_zero]; omega)
  rw [Fin.val_neg, ite_eq_right_iff.mpr fun h ↦ absurd h h1ne, h1val]

private lemma fin_val_sub_of_le {N : ℕ} {a b : Fin N} (h : b ≤ a) :
    (a - b).val = a.val - b.val := by
  have ha := a.isLt
  have hb := Fin.le_def.mp h
  rw [Fin.val_sub]
  have : N - b.val + a.val = N + (a.val - b.val) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma cycleGraph_two_adj (y : Fin 2) : (cycleGraph 2).Adj (y - 1) y := by
  fin_cases y <;> decide

private lemma circularCutEdges_eq_pair {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1))) :
    let hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    let i₀ : Fin (2 ^ n) := Fin.castLE hle i
    let hlt : 2 ^ (n - 1) < 2 ^ n := by
      rw [two_pow_eq_two_mul hn]; exact lt_two_mul_self (by positivity)
    let k₀ : Fin (2 ^ n) := ⟨2 ^ (n - 1), hlt⟩
    circularCutEdges n i = {s(i₀ - 1, i₀), s(i₀ + k₀ - 1, i₀ + k₀)} := by
  intro hle i₀ hlt k₀
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_eq_two_mul hn
  have h1lt : 1 < 2 ^ n := by have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega
  have h1val : (1 : Fin (2 ^ n)).val = 1 := Nat.mod_eq_of_lt h1lt
  have hadj_step : ∀ x : Fin (2 ^ n), (cycleGraph (2 ^ n)).Adj (x - 1) x := by
    intro x
    by_cases hn1 : n = 1
    · subst hn1; exact cycleGraph_two_adj x
    · have h3 : 3 ≤ 2 ^ n := by
        have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      simpa [sub_add_cancel] using TauCeti.cycleGraph_adj_add_one h3 (x - 1)
  have hnot_sub : i₀ - 1 ∉ circularArc n i := by
    rw [mem_circularArc_iff]
    have hval : ((i₀ - 1) - i₀).val = 2 ^ n - 1 := by
      have : (i₀ - 1) - i₀ = (-1 : Fin (2 ^ n)) := by abel
      rw [this, val_neg_one_two_pow hn]
    rw [hval, h2pow]; omega
  have hi0_mem : i₀ ∈ circularArc n i := by
    rw [mem_circularArc_iff, sub_self]; simp
  have hkm1_mem : i₀ + k₀ - 1 ∈ circularArc n i := by
    rw [mem_circularArc_iff]
    have hsub : (i₀ + k₀ - 1) - i₀ = k₀ - 1 := by abel
    have hne0 : k₀ ≠ 0 := Fin.ne_of_val_ne (by dsimp [k₀]; positivity)
    rw [hsub, Fin.val_sub_one_of_ne_zero hne0]
    dsimp [k₀]; omega
  have hk_not : i₀ + k₀ ∉ circularArc n i := by
    rw [mem_circularArc_iff]
    have hsub : (i₀ + k₀) - i₀ = k₀ := by abel
    rw [hsub]; dsimp [k₀]; omega
  ext e
  rw [circularCutEdges_def]
  simp only [mem_insert, mem_singleton]
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
    rw [mk_mem_edgeBoundaryFinset] at hmem
    rcases hmem with ⟨hadj, hcross⟩
    have hstep : ∀ a b : Fin (2 ^ n), b = a + 1 → a ∈ circularArc n i → b ∉ circularArc n i →
        s(a, b) = s(i₀ - 1, i₀) ∨ s(a, b) = s(i₀ + k₀ - 1, i₀ + k₀) := fun a b hab ha hb ↦ by
      rw [mem_circularArc_iff] at ha hb
      change (a - i₀).val < 2 ^ (n - 1) at ha
      change ¬ (b - i₀).val < 2 ^ (n - 1) at hb
      have hb_lt := (b - i₀).isLt
      have hpos_half : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
      have hz : (b - i₀).val = ((a - i₀).val + 1) % 2 ^ n := by
        rw [hab, show a + 1 - i₀ = (a - i₀) + 1 by abel, Fin.val_add, h1val]
      have ha_eq : (a - i₀).val = 2 ^ (n - 1) - 1 := by
        have hlt' : (a - i₀).val + 1 < 2 ^ n := by omega
        rw [Nat.mod_eq_of_lt hlt'] at hz; omega
      have hbi : b - i₀ = k₀ := by
        ext; rw [hz, ha_eq, show 2 ^ (n - 1) - 1 + 1 = 2 ^ (n - 1) by omega, Nat.mod_eq_of_lt hlt]
      have hb_eq : b = i₀ + k₀ := eq_add_of_sub_eq' hbi
      have ha_eq' : a = i₀ + k₀ - 1 := by rw [← hb_eq, hab, add_sub_cancel_right]
      exact Or.inr (by rw [ha_eq', hb_eq])
    have hstep2 : ∀ a b : Fin (2 ^ n), b = a + 1 → a ∉ circularArc n i → b ∈ circularArc n i →
        s(a, b) = s(i₀ - 1, i₀) ∨ s(a, b) = s(i₀ + k₀ - 1, i₀ + k₀) := fun a b hab ha hb ↦ by
      rw [mem_circularArc_iff] at ha hb
      change ¬ (a - i₀).val < 2 ^ (n - 1) at ha
      change (b - i₀).val < 2 ^ (n - 1) at hb
      have ha_lt := (a - i₀).isLt
      have hz : (b - i₀).val = ((a - i₀).val + 1) % 2 ^ n := by
        rw [hab, show a + 1 - i₀ = (a - i₀) + 1 by abel, Fin.val_add, h1val]
      have hb0 : (b - i₀).val = 0 := by
        by_cases hlt' : (a - i₀).val + 1 < 2 ^ n
        · rw [Nat.mod_eq_of_lt hlt'] at hz; omega
        · have : (a - i₀).val + 1 = 2 ^ n := by omega
          rw [this, Nat.mod_self] at hz; exact hz
      have hbi : b = i₀ := sub_eq_zero.mp (Fin.ext hb0)
      have ha_eq' : a = i₀ - 1 := by rw [← hbi, hab, add_sub_cancel_right]
      exact Or.inl (by rw [ha_eq', hbi])
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hstep u (u + 1) rfl hu hv
      · exact hstep2 u (u + 1) rfl hu hv
    · rw [Sym2.eq_swap]
      rcases hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact hstep2 v (v + 1) rfl hv hu
      · exact hstep v (v + 1) rfl hv hu
  · rcases hmem with rfl | rfl <;> rw [mk_mem_edgeBoundaryFinset]
    · exact ⟨hadj_step i₀, Or.inr ⟨hnot_sub, hi0_mem⟩⟩
    · exact ⟨hadj_step (i₀ + k₀), Or.inl ⟨hkm1_mem, hk_not⟩⟩

theorem card_circularCutEdges_le {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1))) :
    (circularCutEdges n i).card ≤ 2 := by
  rw [circularCutEdges_eq_pair hn i]
  exact (card_insert_le _ _).trans (by simp)

private lemma cycleGraph_pair_inj {N : ℕ} [NeZero N] (hN : 3 ≤ N) {x y : Fin N}
    (h : s(x - 1, x) = s(y - 1, y)) : x = y := by
  rcases Sym2.eq_iff.mp h with ⟨_, hxy⟩ | ⟨h1, h2⟩
  · exact hxy
  · have htwo : (1 : Fin N) + 1 = 0 := by
      have hsub : x - 1 = y := h1
      rw [← hsub] at h2
      have := congrArg (fun z : Fin N ↦ x - z) h2
      rw [sub_self] at this
      have heq : x - (x - 1 - 1) = (1 : Fin N) + 1 := by
        rw [sub_sub, sub_sub_cancel]
      exact heq.symm.trans this.symm
    have h1val : (1 : Fin N).val = 1 := Nat.mod_eq_of_lt (show 1 < N from by omega)
    have hval := congrArg Fin.val htwo
    rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (show 1 + 1 < N from by omega)] at hval
    omega

theorem pairwiseDisjoint_circularCutEdges {n : ℕ} (hn : 1 ≤ n) :
    (↑(Finset.univ : Finset (Fin (2 ^ (n - 1)))) : Set (Fin (2 ^ (n - 1)))).PairwiseDisjoint
      (circularCutEdges n) := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  intro i _ j _ hij
  by_cases hn1 : n = 1
  · subst hn1
    have hi := i.isLt
    have hj := j.isLt
    have hpow : 2 ^ (1 - 1) = 1 := rfl
    exact absurd (Fin.ext (by omega)) hij
  · have hN4 : 4 ≤ 2 ^ n := by
      have : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e hei hej
    rw [circularCutEdges_eq_pair hn i] at hei
    rw [circularCutEdges_eq_pair hn j] at hej
    have hval_add : ∀ (x : Fin (2 ^ (n - 1))) (hle : 2 ^ (n - 1) ≤ 2 ^ n)
        (hlt : 2 ^ (n - 1) < 2 ^ n),
        (Fin.castLE hle x + (⟨2 ^ (n - 1), hlt⟩ : Fin (2 ^ n))).val = x.val + 2 ^ (n - 1) := by
      intro x hle hlt
      rw [Fin.val_add, Fin.val_castLE]
      dsimp only
      have h2pow := two_pow_eq_two_mul hn
      have hx := x.isLt
      exact Nat.mod_eq_of_lt (by omega)
    simp only [mem_insert, mem_singleton] at hei hej
    rcases hei with rfl | rfl <;> rcases hej with hej | hej
    · have h := congrArg Fin.val (cycleGraph_pair_inj (by omega) hej)
      simp only [Fin.val_castLE] at h
      exact hij (Fin.ext h)
    · have h := congrArg Fin.val (cycleGraph_pair_inj (by omega) hej)
      simp only [Fin.val_castLE, hval_add] at h
      have := i.isLt; omega
    · have h := congrArg Fin.val (cycleGraph_pair_inj (by omega) hej)
      simp only [Fin.val_castLE, hval_add] at h
      have := j.isLt; omega
    · have h := congrArg Fin.val (cycleGraph_pair_inj (by omega) hej)
      simp only [hval_add] at h
      exact hij (Fin.ext (by omega))

theorem biUnion_circularCutEdges {n : ℕ} (hn : 1 ≤ n) :
    Finset.univ.biUnion (circularCutEdges n) = (cycleGraph (2 ^ n)).edgeFinset := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have h2pow := two_pow_eq_two_mul hn
  have hN2 : 2 ≤ 2 ^ n := by have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega
  ext e
  rw [mem_biUnion, mem_edgeFinset]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun he ↦ ?_⟩
  · rw [circularCutEdges_def, mem_edgeBoundaryFinset, mem_edgeFinset] at hi
    exact hi.1
  · induction e using Sym2.ind with | _ u v =>
    rw [mem_edgeSet] at he
    have hadj : (cycleGraph (2 ^ n)).Adj u v := he
    have hex : ∃ x : Fin (2 ^ n), s(u, v) = s(x - 1, x) := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · exact ⟨u + 1, by rw [add_sub_cancel_right]⟩
      · exact ⟨v + 1, by rw [add_sub_cancel_right, Sym2.eq_swap]⟩
    obtain ⟨x, hx⟩ := hex
    by_cases hlt : x.val < 2 ^ (n - 1)
    · refine ⟨⟨x.val, hlt⟩, mem_univ _, ?_⟩
      rw [circularCutEdges_eq_pair hn ⟨x.val, hlt⟩, mem_insert, mem_singleton]
      left; exact hx
    · refine ⟨⟨x.val - 2 ^ (n - 1), by omega⟩, mem_univ _, ?_⟩
      rw [circularCutEdges_eq_pair hn ⟨x.val - 2 ^ (n - 1), by omega⟩, mem_insert, mem_singleton]
      right
      have hcast : Fin.castLE (Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1))
          ⟨x.val - 2 ^ (n - 1), by omega⟩ + ⟨2 ^ (n - 1), by omega⟩ = x := by
        ext; rw [Fin.val_add]; dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hcast]; exact hx

private lemma walk_split_at_edge {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (hp : p.edges.Nodup) {e : Sym2 V} (he : e ∈ p.edges) :
    ∃ (u v : V) (q₁ : G.Walk a u) (q₂ : G.Walk v b),
      e = s(u, v) ∧ e ∉ q₁.edges ∧ e ∉ q₂.edges ∧ p.length = q₁.length + 1 + q₂.length := by
  induction p with
  | nil => simp at he
  | @cons a w b hadj r ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hp
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | hr
    · exact ⟨a, w, Walk.nil, r, rfl, by simp, hp.1, by simp; omega⟩
    · obtain ⟨u, v, q₁, q₂, heq, hq₁, hq₂, hlen⟩ := ih hp.2 hr
      have hne : e ≠ s(a, w) := fun h ↦ hp.1 (h ▸ hr)
      exact ⟨u, v, Walk.cons hadj q₁, q₂, heq, by simp [hne, hq₁], hq₂, by simp [hlen]; omega⟩

private lemma nat_dist_sub_anchor_le_walk_length {n : ℕ} (hn : 1 ≤ n) (anchor : Fin (2 ^ n))
    {a b : Fin (2 ^ n)} (w : (cycleGraph (2 ^ n)).Walk a b)
    (havoid : s(anchor - 1, anchor) ∉ w.edges) :
    Nat.dist (a - anchor).val (b - anchor).val ≤ w.length := by
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  have h2pow := two_pow_eq_two_mul hn
  have h1lt : 1 < 2 ^ n := by have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; omega
  have h1val : (1 : Fin (2 ^ n)).val = 1 := Nat.mod_eq_of_lt h1lt
  induction w with
  | nil => simp
  | @cons x y b hadj r ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at havoid
    have ihr := ih havoid.2
    have hstep : Nat.dist (x - anchor).val (y - anchor).val = 1 := by
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · have hne : x ≠ anchor - 1 := fun h ↦ havoid.1 (by
          rw [h, show anchor - 1 + 1 = anchor by abel, Sym2.eq_swap])
        have hlt : (x - anchor).val + 1 < 2 ^ n := by
          by_contra hge
          have heq : (x - anchor).val = 2 ^ n - 1 := by omega
          have hx0 : (x - anchor) + 1 = 0 := by
            ext; rw [Fin.val_add, heq, h1val, Fin.val_zero]
            have : 2 ^ n - 1 + 1 = 2 ^ n := by omega
            rw [this, Nat.mod_self]
          exact hne (eq_sub_of_add_eq (by rw [← add_zero anchor, ← hx0]; abel))
        have hy : (x + 1 - anchor).val = (x - anchor).val + 1 := by
          rw [show x + 1 - anchor = (x - anchor) + 1 by abel, Fin.val_add, h1val,
            Nat.mod_eq_of_lt hlt]
        rw [hy, Nat.dist]; omega
      · have hne : y ≠ anchor - 1 := fun h ↦ havoid.1 (by
          rw [h, show anchor - 1 + 1 = anchor by abel, Sym2.eq_swap])
        have hlt : (y - anchor).val + 1 < 2 ^ n := by
          by_contra hge
          have heq : (y - anchor).val = 2 ^ n - 1 := by omega
          have hy0 : (y - anchor) + 1 = 0 := by
            ext; rw [Fin.val_add, heq, h1val, Fin.val_zero]
            have : 2 ^ n - 1 + 1 = 2 ^ n := by omega
            rw [this, Nat.mod_self]
          exact hne (eq_sub_of_add_eq (by rw [← add_zero anchor, ← hy0]; abel))
        have hy : (y + 1 - anchor).val = (y - anchor).val + 1 := by
          rw [show y + 1 - anchor = (y - anchor) + 1 by abel, Fin.val_add, h1val,
            Nat.mod_eq_of_lt hlt]
        rw [hy, Nat.dist]; omega
    have htri := Nat.dist.triangle_inequality (x - anchor).val (y - anchor).val (b - anchor).val
    rw [Walk.length_cons]; omega

private lemma length_ge_of_mem_anchor_edge {n : ℕ} (hn : 1 ≤ n) (anchor : Fin (2 ^ n))
    {a b : Fin (2 ^ n)} (p : (cycleGraph (2 ^ n)).Path a b)
    (ha : (a - anchor).val < 2 ^ (n - 1)) (hb : (b - anchor).val < 2 ^ (n - 1))
    (hedge : s(anchor - 1, anchor) ∈ p.1.edges) :
    2 ^ (n - 1) + 1 ≤ p.1.length := by
  have h2pow := two_pow_eq_two_mul hn
  obtain ⟨u, v, q₁, q₂, heq, hq₁, hq₂, hlen⟩ :=
    walk_split_at_edge p.1 p.isPath.isTrail.edges_nodup hedge
  have d1 := nat_dist_sub_anchor_le_walk_length hn anchor q₁ hq₁
  have d2 := nat_dist_sub_anchor_le_walk_length hn anchor q₂ hq₂
  have hlast : (anchor - 1 - anchor).val = 2 ^ n - 1 := by
    have : anchor - 1 - anchor = (-1 : Fin (2 ^ n)) := by abel
    rw [this, val_neg_one_two_pow hn]
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hlast] at d1; rw [Nat.dist] at d1; omega
  · rw [hlast] at d2; rw [Nat.dist] at d2; omega

private lemma dist_le_half_sub_one_of_same_side {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1)))
    {a b : Fin (2 ^ n)} (hsame : ¬ (a ∈ circularArc n i ↔ b ∉ circularArc n i)) :
    (cycleGraph (2 ^ n)).dist a b ≤ 2 ^ (n - 1) - 1 := by
  have h2pow := two_pow_eq_two_mul hn
  have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
  have hlt : 2 ^ (n - 1) < 2 ^ n := by rw [h2pow]; exact lt_two_mul_self (by positivity)
  let i₀ : Fin (2 ^ n) := Fin.castLE hle i
  let k₀ : Fin (2 ^ n) := ⟨2 ^ (n - 1), hlt⟩
  have hdist_arc : ∀ x y anchor : Fin (2 ^ n),
      (x - anchor).val < 2 ^ (n - 1) → (y - anchor).val < 2 ^ (n - 1) →
      (cycleGraph (2 ^ n)).dist x y ≤ 2 ^ (n - 1) - 1 := by
    intro x y anchor hx hy
    rw [dist_cycleGraph, cycleDist_def]
    have hxy : x - y = (x - anchor) - (y - anchor) := by abel
    have hyx : y - x = (y - anchor) - (x - anchor) := by abel
    rcases le_total (x - anchor) (y - anchor) with hxy_le | hyx_le
    · rw [hyx, fin_val_sub_of_le hxy_le]
      exact (Nat.min_le_left _ _).trans (by omega)
    · rw [hxy, fin_val_sub_of_le hyx_le]
      exact (Nat.min_le_right _ _).trans (by omega)
  by_cases ha : a ∈ circularArc n i
  · have hb : b ∈ circularArc n i := by tauto
    rw [mem_circularArc_iff] at ha hb
    exact hdist_arc a b i₀ ha hb
  · have hb : b ∉ circularArc n i := by tauto
    rw [mem_circularArc_iff] at ha hb
    change ¬ (a - i₀).val < 2 ^ (n - 1) at ha
    change ¬ (b - i₀).val < 2 ^ (n - 1) at hb
    have ha_le : k₀ ≤ a - i₀ := show k₀.val ≤ (a - i₀).val from by dsimp [k₀]; omega
    have hb_le : k₀ ≤ b - i₀ := show k₀.val ≤ (b - i₀).val from by dsimp [k₀]; omega
    have ha' : (a - (i₀ + k₀)).val < 2 ^ (n - 1) := by
      have hsub : a - (i₀ + k₀) = (a - i₀) - k₀ := by abel
      rw [hsub, fin_val_sub_of_le ha_le]
      have := (a - i₀).isLt
      dsimp [k₀]; omega
    have hb' : (b - (i₀ + k₀)).val < 2 ^ (n - 1) := by
      have hsub : b - (i₀ + k₀) = (b - i₀) - k₀ := by abel
      rw [hsub, fin_val_sub_of_le hb_le]
      have := (b - i₀).isLt
      dsimp [k₀]; omega
    exact hdist_arc a b (i₀ + k₀) ha' hb'

private lemma card_inter_cutEdgeFinset_mod_two {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (S : Finset W) {a b : W} (p : H.Walk a b)
    (hp : p.IsTrail) :
    (p.edges.toFinset ∩ H.cutEdgeFinset S).card % 2 =
      if (a ∈ S ↔ b ∉ S) then 1 else 0 := by
  induction p with
  | nil => simp
  | @cons a c b hadj q ih =>
    have hq : q.IsTrail := hp.of_cons
    have hnot : s(a, c) ∉ q.edges := (Walk.isTrail_cons hadj q).mp hp |>.2
    have hnot_fin : s(a, c) ∉ q.edges.toFinset := by simpa using hnot
    have hins : (Walk.cons hadj q).edges.toFinset = insert s(a, c) q.edges.toFinset := by
      ext e; simp
    rw [hins]
    have ih' := ih hq
    by_cases hbd : s(a, c) ∈ H.cutEdgeFinset S
    · rw [Finset.insert_inter_of_mem hbd,
        Finset.card_insert_of_notMem fun h ↦ hnot_fin (mem_inter.mp h).1]
      have hflip : ¬ (a ∈ S ↔ c ∈ S) := by
        obtain ⟨_, hcases⟩ := (H.mk_mem_edgeBoundaryFinset).mp hbd
        tauto
      by_cases haS : a ∈ S <;> by_cases hcS : c ∈ S <;> by_cases hbS : b ∈ S <;>
        simp_all <;> omega
    · rw [Finset.insert_inter_of_notMem hbd]
      have hsame : (a ∈ S ↔ c ∈ S) := by
        by_contra hne
        apply hbd
        exact (H.mk_mem_edgeBoundaryFinset).mpr ⟨hadj, by tauto⟩
      by_cases haS : a ∈ S <;> by_cases hcS : c ∈ S <;> by_cases hbS : b ∈ S <;>
        simp_all

/-- Every shortest path in `cycleGraph (2 ^ n)` crosses `circularCutEdges n i` once if its
endpoints lie on opposite sides of `circularArc n i`, and zero times if on the same side. -/
theorem card_edges_inter_circularCutEdges {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 ^ (n - 1)))
    {a b : Fin (2 ^ n)} (p : (cycleGraph (2 ^ n)).Path a b)
    (hp : p.1.length = (cycleGraph (2 ^ n)).dist a b) :
    (p.1.edges.toFinset ∩ circularCutEdges n i).card =
      if (a ∈ circularArc n i ↔ b ∉ circularArc n i) then 1 else 0 := by
  have hmod := card_inter_cutEdgeFinset_mod_two (circularArc n i) p.1 p.isPath.isTrail
  rw [← circularCutEdges_def] at hmod
  have hle2 : (p.1.edges.toFinset ∩ circularCutEdges n i).card ≤ 2 :=
    (Finset.card_le_card inter_subset_right).trans (card_circularCutEdges_le hn i)
  split_ifs with hopp
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hopp).elim] at hmod
    omega
  · rw [ite_eq_right_iff.mpr fun h ↦ (hopp h).elim] at hmod
    have hdist_le := dist_le_half_sub_one_of_same_side hn i hopp
    have h2pow := two_pow_eq_two_mul hn
    have hle : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le n 1)
    have hlt : 2 ^ (n - 1) < 2 ^ n := by rw [h2pow]; exact lt_two_mul_self (by positivity)
    let i₀ : Fin (2 ^ n) := Fin.castLE hle i
    let k₀ : Fin (2 ^ n) := ⟨2 ^ (n - 1), hlt⟩
    have hnot_one : ∀ e₀ ∈ circularCutEdges n i, e₀ ∉ p.1.edges.toFinset →
        (p.1.edges.toFinset ∩ circularCutEdges n i).card = 0 := by
      intro e₀ he₀ hnot
      have hsub : p.1.edges.toFinset ∩ circularCutEdges n i ⊆ (circularCutEdges n i).erase e₀ := by
        intro x hx; rw [mem_inter] at hx
        exact mem_erase.mpr ⟨fun hxeq ↦ hnot (hxeq ▸ hx.1), hx.2⟩
      have hcard_erase : ((circularCutEdges n i).erase e₀).card ≤ 1 := by
        rw [Finset.card_erase_of_mem he₀]
        have := card_circularCutEdges_le hn i; omega
      have hle1 : (p.1.edges.toFinset ∩ circularCutEdges n i).card ≤ 1 :=
        (Finset.card_le_card hsub).trans hcard_erase
      omega
    by_cases ha : a ∈ circularArc n i
    · have hb : b ∈ circularArc n i := by tauto
      rw [mem_circularArc_iff] at ha hb
      have he1_mem : s(i₀ - 1, i₀) ∈ circularCutEdges n i := by
        rw [circularCutEdges_eq_pair hn i]; exact mem_insert_self _ _
      refine hnot_one s(i₀ - 1, i₀) he1_mem fun hmem ↦ ?_
      have hge := length_ge_of_mem_anchor_edge hn i₀ p ha hb (by simpa using hmem)
      omega
    · have hb : b ∉ circularArc n i := by tauto
      rw [mem_circularArc_iff] at ha hb
      change ¬ (a - i₀).val < 2 ^ (n - 1) at ha
      change ¬ (b - i₀).val < 2 ^ (n - 1) at hb
      have ha_le : k₀ ≤ a - i₀ := show k₀.val ≤ (a - i₀).val from by dsimp [k₀]; omega
      have hb_le : k₀ ≤ b - i₀ := show k₀.val ≤ (b - i₀).val from by dsimp [k₀]; omega
      have ha' : (a - (i₀ + k₀)).val < 2 ^ (n - 1) := by
        have hsub : a - (i₀ + k₀) = (a - i₀) - k₀ := by abel
        rw [hsub, fin_val_sub_of_le ha_le]
        have := (a - i₀).isLt
        dsimp [k₀]; omega
      have hb' : (b - (i₀ + k₀)).val < 2 ^ (n - 1) := by
        have hsub : b - (i₀ + k₀) = (b - i₀) - k₀ := by abel
        rw [hsub, fin_val_sub_of_le hb_le]
        have := (b - i₀).isLt
        dsimp [k₀]; omega
      have he2_mem : s(i₀ + k₀ - 1, i₀ + k₀) ∈ circularCutEdges n i := by
        rw [circularCutEdges_eq_pair hn i, mem_insert, mem_singleton]; exact Or.inr rfl
      refine hnot_one s(i₀ + k₀ - 1, i₀ + k₀) he2_mem fun hmem ↦ ?_
      have hge := length_ge_of_mem_anchor_edge hn (i₀ + k₀) p ha' hb' (by simpa using hmem)
      omega

/-- Edge congestion of `circularCutEdges n i` equals the hypercube edge boundary of the arc
preimage `\eta^{-1}(circularArc n i)` (first equality of `\eqref{claim6}`). -/
theorem edgeCongestion_circularCutEdges {n : ℕ} (hn : 1 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) (i : Fin (2 ^ (n - 1))) :
    edgeCongestion η (circularCutEdges n i) =
      hypercubeTheta n (Finset.univ.filter fun x ↦ η.toEquiv x ∈ circularArc n i) := by
  rw [edgeCongestion_def, hypercubeTheta_def, (hypercubeGraph n).cutEdgeFinset_def]
  congr 1; ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [mem_filter, mem_edgeFinset, mem_edgeSet]
  refine and_congr_right fun hadj ↦ ?_
  rw [η.edgePathEdgeFinset_mk hadj]
  have hcard := card_edges_inter_circularCutEdges hn i (η.path hadj) (η.path_shortest hadj)
  have hnonempty : (circularCutEdges n i ∩ (η.path hadj).1.edges.toFinset).Nonempty ↔
      (η.toEquiv u ∈ circularArc n i ↔ η.toEquiv v ∉ circularArc n i) := by
    rw [inter_comm, Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero, hcard]
    by_cases h : (η.toEquiv u ∈ circularArc n i ↔ η.toEquiv v ∉ circularArc n i) <;> simp [h]
  rw [hnonempty]
  simp only [mem_univ, true_and, Sym2.mem_iff]
  constructor
  · intro h
    by_cases hu : η.toEquiv u ∈ circularArc n i
    · exact ⟨⟨u, hu, Or.inl rfl⟩, ⟨v, (h.mp hu), Or.inr rfl⟩⟩
    · have hv : η.toEquiv v ∈ circularArc n i := by tauto
      exact ⟨⟨v, hv, Or.inr rfl⟩, ⟨u, hu, Or.inl rfl⟩⟩
  · rintro ⟨⟨x, hxA, rfl | rfl⟩, ⟨y, hyA, rfl | rfl⟩⟩
    · exact absurd hxA hyA
    · tauto
    · tauto
    · exact absurd hxA hyA

/-- Wirelength equals the sum of edge congestions across the `2 ^ (n - 1)` antipodal cuts. -/
theorem wirelength_eq_sum_edgeCongestion_circularCutEdges {n : ℕ} (hn : 1 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :
    wirelength η = ∑ i : Fin (2 ^ (n - 1)), edgeCongestion η (circularCutEdges n i) := by
  rw [wirelength_eq_sum_card_edgePathEdgeFinset]
  have hpart : ∀ e ∈ (hypercubeGraph n).edgeFinset,
      (η.edgePathEdgeFinset e).card =
        ∑ i : Fin (2 ^ (n - 1)), (η.edgePathEdgeFinset e ∩ circularCutEdges n i).card := by
    intro e he
    have hsub : η.edgePathEdgeFinset e ⊆ (cycleGraph (2 ^ n)).edgeFinset :=
      η.edgePathEdgeFinset_subset_edgeFinset e
    rw [← biUnion_circularCutEdges hn] at hsub
    have hdecomp : η.edgePathEdgeFinset e =
        Finset.univ.biUnion fun i : Fin (2 ^ (n - 1)) ↦
          η.edgePathEdgeFinset e ∩ circularCutEdges n i := by
      rw [← Finset.inter_biUnion]; exact (inter_eq_left.mpr hsub).symm
    have hdisj :
        (↑(Finset.univ : Finset (Fin (2 ^ (n - 1)))) : Set (Fin (2 ^ (n - 1)))).PairwiseDisjoint
          (fun i ↦ η.edgePathEdgeFinset e ∩ circularCutEdges n i) := by
      intro i _ j _ hij
      exact (pairwiseDisjoint_circularCutEdges hn (mem_univ i) (mem_univ j) hij).mono
        inter_subset_right inter_subset_right
    conv_lhs => rw [hdecomp]
    exact Finset.card_biUnion hdisj
  rw [Finset.sum_congr rfl hpart, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [edgeCongestion_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have hadj : (hypercubeGraph n).Adj u v := ((hypercubeGraph n).mem_edgeFinset).mp he
  rw [η.edgePathEdgeFinset_mk hadj,
    card_edges_inter_circularCutEdges hn i (η.path hadj) (η.path_shortest hadj)]
  have hnonempty : (circularCutEdges n i ∩ (η.path hadj).1.edges.toFinset).Nonempty ↔
      (η.toEquiv u ∈ circularArc n i ↔ η.toEquiv v ∉ circularArc n i) := by
    rw [inter_comm, Finset.nonempty_iff_ne_empty, ne_eq, ← Finset.card_eq_zero,
      card_edges_inter_circularCutEdges hn i (η.path hadj) (η.path_shortest hadj)]
    by_cases h : (η.toEquiv u ∈ circularArc n i ↔ η.toEquiv v ∉ circularArc n i) <;> simp [h]
  simp only [hnonempty]

/-- Equation `\eqref{claim6}`: circular wirelength equals the sum of `hypercubeTheta` values of
the `2 ^ (n - 1)` arc preimages. -/
theorem wirelength_eq_sum_hypercubeTheta_arc {n : ℕ} (hn : 1 ≤ n)
    (η : GraphEmbedding (hypercubeGraph n) (cycleGraph (2 ^ n))) :
    wirelength η =
      ∑ i : Fin (2 ^ (n - 1)),
        hypercubeTheta n (Finset.univ.filter fun x ↦ η.toEquiv x ∈ circularArc n i) := by
  rw [wirelength_eq_sum_edgeCongestion_circularCutEdges hn η]
  exact Finset.sum_congr rfl fun i _ ↦ edgeCongestion_circularCutEdges hn η i

end Papers.arxiv_2108_08177
