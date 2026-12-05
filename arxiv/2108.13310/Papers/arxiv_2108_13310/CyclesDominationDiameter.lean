module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Hyperspaces and Function Graphs
in Digital Topology", arXiv:2108.13310 (submitted 2021-08-30, updated 2023-02-06),
https://arxiv.org/abs/2108.13310. Original paper copyright (c) 2021 Laurence Boxer, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Combinatorics.DigitalTopology.HyperspaceInvariants

/-!
# Cycles, Girth, Domination, and Diameter in Digital Hyperspaces

Formalizes Sections 8–10 of Laurence Boxer, *"Hyperspaces and Function Graphs in Digital
Topology"*, `arXiv:2108.13310` (updated 2023-02-06), on `SimpleGraph.DigitalImage` carriers and
their full and
connected digital hyperspaces `(2^X, \kappa')` (`SimpleGraph.hyperspaceGraph`) and
`K(X, \kappa')` (`SimpleGraph.connectedHyperspace`):
1. **Cycles, girth, and extended circumference (`Girth`)**: characterization of `3`-cycles and
   girth `3` in `K(X, \kappa')` by the existence of a non-isolated point in `(X, \kappa)`, the
   `6`-cycle and extended circumference lower bound `6` in `K(X, \kappa')` induced by a pair of
   distinct neighbors (instantiated on `[0, 2]_{\mathbb{Z}}`), and the Hamiltonian `15`-cycle
   showing that `(2^{[1, 4]_{\mathbb{Z}}}, c_1')` has extended circumference `15`.
2. **Dominating sets**: reflexive-adjacency characterization of dominating sets in `(X, \kappa)`
   and equivalence between `D` dominating `(X, \kappa)` and
   `{ A ∈ 2^X | (A ∩ D).Nonempty }` dominating `(2^X, \kappa')`.
3. **Shortest-path metric, center, radius, and diameter**: identifications of `SimpleGraph.dist`,
   `SimpleGraph.diam`, `SimpleGraph.eccent`, `SimpleGraph.center`, and `SimpleGraph.radius` on
   connected digital images with Boxer's `DigitalPath`-based definitions, together with the upper
   bounds on `diam(K(X, \kappa'))` in terms of `#X` and `radius(X, \kappa)` and the singleton
   boundary counterexample at `#X = 1`.

## Main declarations

- **Cycles and circumference**: `digitalImage_connectedHyperspace_hasThreeCycle_iff`,
  `digitalImage_egirth_connectedHyperspace_eq_three_iff`,
  `digitalImage_girth_connectedHyperspace_eq_three_iff`,
  `digitalImage_exists_six_cycle_connectedHyperspace`,
  `digitalImage_six_le_ecircumference_connectedHyperspace`,
  `digitalImage_six_le_toNat_ecircumference_connectedHyperspace`,
  `digitalImage_six_le_ecircumference_connectedHyperspace_of_not_adj`,
  `ecircumference_connectedHyperspace_intInterval_zero_two`,
  `ecircumference_hyperspace_intInterval_one_four`.
- **Dominating sets**: `digitalImage_isDominatingSet_iff_forall_exists_adjOrEq`,
  `digitalImage_isDominatingSet_hyperspace_iff`.
- **Shortest-path metric, center, radius, and diameter**:
  `digitalImage_dist_eq_sInf_digitalPath_length`, `digitalImage_diam_eq_sSup_dist`,
  `digitalImage_eccent_toNat_eq_sSup_dist`, `digitalImage_mem_center_iff`,
  `digitalImage_mem_center_iff_eccent_toNat_eq_sInf`,
  `digitalImage_radius_toNat_eq_eccent_of_mem_center`,
  `digitalImage_diam_connectedHyperspace_lt`, `digitalImage_diam_connectedHyperspace_lt_ncard`,
  `digitalImage_diam_connectedHyperspace_le`, `digitalImage_diam_connectedHyperspace_le_ncard`,
  `errata_not_diam_connectedHyperspace_lt_singleton_digitalImage`.

## Source correspondence

- `main.tex` (`arXiv:2108.13310`, updated 2023-02-06):
  - Section 8 (`\label{cycleSec}`):
    - Proposition 8.1 (`\label{cyclesIFF}`): `digitalImage_connectedHyperspace_hasThreeCycle_iff`,
      `digitalImage_egirth_connectedHyperspace_eq_three_iff`,
      `digitalImage_girth_connectedHyperspace_eq_three_iff`.
    - Example 8.2 (`\label{6cycle}`): `digitalImage_exists_six_cycle_connectedHyperspace`,
      `digitalImage_six_le_ecircumference_connectedHyperspace`,
      `digitalImage_six_le_toNat_ecircumference_connectedHyperspace`,
      `digitalImage_six_le_ecircumference_connectedHyperspace_of_not_adj`,
      `ecircumference_connectedHyperspace_intInterval_zero_two`.
    - Example 8.3: `ecircumference_hyperspace_intInterval_one_four`.
  - Section 9 (`\label{dominateSec}`):
    - Dominating set characterization: `digitalImage_isDominatingSet_iff_forall_exists_adjOrEq`.
    - Theorem 9.1: `digitalImage_isDominatingSet_hyperspace_iff`.
  - Section 10 (`\label{diamSec}`):
    - Definition 10.1 (`d_\ell`): `digitalImage_dist_eq_sInf_digitalPath_length`.
    - Definition 10.2 (`diam`): `digitalImage_diam_eq_sSup_dist`.
    - Definition 10.3 (`e(x)`, center, radius): `digitalImage_eccent_toNat_eq_sSup_dist`,
      `digitalImage_mem_center_iff`, `digitalImage_mem_center_iff_eccent_toNat_eq_sInf`,
      `digitalImage_radius_toNat_eq_eccent_of_mem_center`.
    - Theorem 10.4: `digitalImage_diam_connectedHyperspace_lt`,
      `digitalImage_diam_connectedHyperspace_lt_ncard`,
      `digitalImage_diam_connectedHyperspace_le`,
      `digitalImage_diam_connectedHyperspace_le_ncard`,
      `errata_not_diam_connectedHyperspace_lt_singleton_digitalImage`.

## Formalization notes

- Section 10, Theorem 10.4 (`main.tex`, lines 1571–1575 of
  `arXiv:2108.13310`, updated 2023-02-06; see `README.md ## Formalization Notes`): the strict
  inequality `diam(K(X, \kappa')) < 2(n + r - 1)` for a finite connected digital image `(X, \kappa)`
  of cardinality `n = #X` and radius `r` has a boundary statement discrepancy at `n = 1`. In the
  proof (lines 1613–1615), when `A_0 = X = A_1`, the path of length `0` from `A_0` to `A_1` has
  length strictly less than `2(n + r - 1)` only when `n + r > 1` (equivalently `n ≥ 2`). On the
  singleton digital image `X = [0, 0]_{\mathbb{Z}}` with `c_1`-adjacency (`n = 1`, `r = 0`),
  `K(X, c_1')` has a single vertex `{0}` and diameter `0 = 2(1 + 0 - 1)`, witnessed by
  `errata_not_diam_connectedHyperspace_lt_singleton_digitalImage`. Both sharp repairs are proved:
  the strict inequality holds for every finite connected digital image with at least two points
  (`digitalImage_diam_connectedHyperspace_lt`, `digitalImage_diam_connectedHyperspace_lt_ncard`),
  and the non-strict bound `diam(K(X, \kappa')) ≤ 2(n + r - 1)` holds for all finite connected
  digital images (`digitalImage_diam_connectedHyperspace_le`,
  `digitalImage_diam_connectedHyperspace_le_ncard`).
-/

public section

namespace Papers.arxiv_2108_13310

open SimpleGraph

/-! ### 1. Cycles, Girth, and Extended Circumference in Digital Hyperspaces -/

section CyclesAndCircumference

private lemma exists_adj_iff_exists_neighborSet_nonempty {V : Type*} (G : SimpleGraph V) :
    (∃ x y : V, G.Adj x y) ↔ ∃ x : V, (G.neighborSet x).Nonempty := by
  refine exists_congr fun x ↦ ?_
  simp only [Set.Nonempty, mem_neighborSet]

/-- For a digital image `X`, the connected digital hyperspace `X.adj.connectedHyperspace` contains
a `3`-cycle if and only if `X` has a non-isolated point (a point `x : X.carrier` with nonempty
open neighborhood `X.adj.neighborSet x`). -/
theorem digitalImage_connectedHyperspace_hasThreeCycle_iff {d : ℕ} (X : DigitalImage d) :
    (∃ (A : X.adj.connectedSubset) (c : X.adj.connectedHyperspace.Walk A A),
      c.IsCycle ∧ c.length = 3) ↔ ∃ x : X.carrier, (X.adj.neighborSet x).Nonempty :=
  (exists_isCycle_length_three_connectedHyperspace_iff X.adj).trans
    (exists_adj_iff_exists_neighborSet_nonempty X.adj)

/-- For a digital image `X`, the connected digital hyperspace `X.adj.connectedHyperspace` has
extended girth `3` if and only if `X` has a non-isolated point. -/
theorem digitalImage_egirth_connectedHyperspace_eq_three_iff {d : ℕ} (X : DigitalImage d) :
    X.adj.connectedHyperspace.egirth = 3 ↔ ∃ x : X.carrier, (X.adj.neighborSet x).Nonempty :=
  (egirth_connectedHyperspace_eq_three_iff X.adj).trans
    (exists_adj_iff_exists_neighborSet_nonempty X.adj)

/-- For a digital image `X`, the connected digital hyperspace `X.adj.connectedHyperspace` has
girth `3` if and only if `X` has a non-isolated point. -/
theorem digitalImage_girth_connectedHyperspace_eq_three_iff {d : ℕ} (X : DigitalImage d) :
    X.adj.connectedHyperspace.girth = 3 ↔ ∃ x : X.carrier, (X.adj.neighborSet x).Nonempty :=
  (girth_connectedHyperspace_eq_three_iff X.adj).trans
    (exists_adj_iff_exists_neighborSet_nonempty X.adj)

/-- If `x` in a digital image `X` has two distinct neighbors `u, v ∈ X.adj.neighborSet x`, then
`X.adj.connectedHyperspace` contains a `6`-cycle. -/
theorem digitalImage_exists_six_cycle_connectedHyperspace {d : ℕ} (X : DigitalImage d)
    {x u v : X.carrier} (hu : u ∈ X.adj.neighborSet x) (hv : v ∈ X.adj.neighborSet x)
    (huv : u ≠ v) :
    ∃ (A : X.adj.connectedSubset) (c : X.adj.connectedHyperspace.Walk A A),
      c.IsCycle ∧ c.length = 6 :=
  exists_isCycle_length_six_connectedHyperspace ((X.adj.mem_neighborSet x u).mp hu)
    ((X.adj.mem_neighborSet x v).mp hv) huv

/-- If `x` in a digital image `X` has two distinct neighbors `u, v ∈ X.adj.neighborSet x`, then
the extended circumference of `X.adj.connectedHyperspace` is at least `6`. -/
theorem digitalImage_six_le_ecircumference_connectedHyperspace {d : ℕ} (X : DigitalImage d)
    {x u v : X.carrier} (hu : u ∈ X.adj.neighborSet x) (hv : v ∈ X.adj.neighborSet x)
    (huv : u ≠ v) :
    (6 : ℕ∞) ≤ X.adj.connectedHyperspace.ecircumference :=
  six_le_ecircumference_connectedHyperspace ((X.adj.mem_neighborSet x u).mp hu)
    ((X.adj.mem_neighborSet x v).mp hv) huv

/-- On a digital image `X` with finite carrier, if `x` has two distinct neighbors
`u, v ∈ X.adj.neighborSet x`, then `6 ≤ X.adj.connectedHyperspace.ecircumference.toNat`. -/
theorem digitalImage_six_le_toNat_ecircumference_connectedHyperspace {d : ℕ} (X : DigitalImage d)
    [Finite X.carrier] {x u v : X.carrier} (hu : u ∈ X.adj.neighborSet x)
    (hv : v ∈ X.adj.neighborSet x) (huv : u ≠ v) :
    6 ≤ X.adj.connectedHyperspace.ecircumference.toNat :=
  six_le_toNat_ecircumference_connectedHyperspace ((X.adj.mem_neighborSet x u).mp hu)
    ((X.adj.mem_neighborSet x v).mp hv) huv

/-- If `x` in a digital image `X` has two distinct non-adjacent neighbors
`u, v ∈ X.adj.neighborSet x`, then `{u}` and `{v}` are non-adjacent in
`X.adj.connectedHyperspace` and `6 ≤ X.adj.connectedHyperspace.ecircumference`. -/
theorem digitalImage_six_le_ecircumference_connectedHyperspace_of_not_adj {d : ℕ}
    (X : DigitalImage d) {x u v : X.carrier} (hu : u ∈ X.adj.neighborSet x)
    (hv : v ∈ X.adj.neighborSet x) (huv : u ≠ v) (hnadj : ¬ X.adj.Adj u v) :
    ¬ X.adj.connectedHyperspace.Adj
        ⟨{u}, singleton_mem_connectedSubset X.adj u⟩
        ⟨{v}, singleton_mem_connectedSubset X.adj v⟩ ∧
      (6 : ℕ∞) ≤ X.adj.connectedHyperspace.ecircumference :=
  ⟨not_connectedHyperspace_adj_singletons_of_not_adj hnadj,
    digitalImage_six_le_ecircumference_connectedHyperspace X hu hv huv⟩

/-- Concrete instantiation on `[0, 2]_{\mathbb{Z}}`: the midpoint `1` has distinct non-adjacent
`c₁`-neighbors `0` and `2`, and the connected digital hyperspace has extended circumference `6`
(and `ℕ`-valued circumference `6`). -/
theorem ecircumference_connectedHyperspace_intInterval_zero_two :
    let X := intIntervalDigitalImage 0 2 (by decide)
    let u : X.carrier := ⟨fun _ ↦ 0, Combinatorics.Grid.mem_intInterval.mpr (by decide)⟩
    let x : X.carrier := ⟨fun _ ↦ 1, Combinatorics.Grid.mem_intInterval.mpr (by decide)⟩
    let v : X.carrier := ⟨fun _ ↦ 2, Combinatorics.Grid.mem_intInterval.mpr (by decide)⟩
    u ∈ X.adj.neighborSet x ∧
      v ∈ X.adj.neighborSet x ∧
      u ≠ v ∧
      ¬ X.adj.Adj u v ∧
      ¬ X.adj.connectedHyperspace.Adj
          ⟨{u}, singleton_mem_connectedSubset X.adj u⟩
          ⟨{v}, singleton_mem_connectedSubset X.adj v⟩ ∧
      X.adj.connectedHyperspace.ecircumference = 6 ∧
      X.adj.connectedHyperspace.ecircumference.toNat = 6 := by
  intro X u x v
  let e : X.adj ≃g pathGraph 3 := Combinatorics.Grid.intIntervalIsoPathGraph 0 2
  have hex : e x = 1 := Fin.ext rfl
  have heu : e u = 0 := Fin.ext rfl
  have hev : e v = 2 := Fin.ext rfl
  have hu : u ∈ X.adj.neighborSet x := by
    rw [mem_neighborSet, ← e.map_rel_iff, hex, heu]
    decide
  have hv : v ∈ X.adj.neighborSet x := by
    rw [mem_neighborSet, ← e.map_rel_iff, hex, hev]
    decide
  have huv : u ≠ v := fun h ↦ by
    have h0 := congrArg e h
    rw [heu, hev] at h0
    exact absurd h0 (by decide)
  have hnadj : ¬ X.adj.Adj u v := by
    rw [← e.map_rel_iff, heu, hev]
    decide
  have hnadjH := (digitalImage_six_le_ecircumference_connectedHyperspace_of_not_adj X
    hu hv huv hnadj).1
  have hecirc : X.adj.connectedHyperspace.ecircumference = 6 :=
    e.connectedHyperspace.ecircumference_eq.trans
      connectedHyperspace_invariants_pathGraph_three_witness.2.2.2.2.1
  exact ⟨hu, hv, huv, hnadj, hnadjH, hecirc, by rw [hecirc]; rfl⟩

private lemma path4_hyperspace_adj (A B : NonemptyFinset (Fin 4))
    (h : A.val ≠ B.val ∧
      (∀ a ∈ A.val, ∃ b ∈ B.val, (pathGraph 4).Adj a b ∨ a = b) ∧
      (∀ b ∈ B.val, ∃ a ∈ A.val, (pathGraph 4).Adj b a ∨ b = a)) :
    (pathGraph 4).hyperspaceGraph.Adj A B := by
  rw [hyperspaceGraph_adj, hyperspaceAdj_iff]
  refine ⟨fun hEq ↦ h.1 (congrArg NonemptyFinset.val hEq), ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, hab⟩ := h.2.1 a (NonemptyFinset.mem_val.mpr ha)
    exact ⟨b, NonemptyFinset.mem_val.mp hb, adjOrEq_iff.mpr hab⟩
  · intro b hb
    obtain ⟨a, ha, hba⟩ := h.2.2 b (NonemptyFinset.mem_val.mpr hb)
    exact ⟨a, NonemptyFinset.mem_val.mp ha, adjOrEq_iff.mpr hba⟩

private lemma cons_isCycle_of_nodup {V : Type*} {G : SimpleGraph V} {a b : V}
    (h : G.Adj a b) (u : G.Walk b a) (hu : u.support.Nodup) (hlen : 2 ≤ u.length) :
    (Walk.cons h u).IsCycle := by
  rw [Walk.isCycle_iff_isPath_tail_and_le_length]
  simp only [Walk.getVert_cons_succ, Walk.tail_cons, Walk.isPath_def, Walk.support_copy,
    Walk.length_cons]
  exact ⟨hu, Nat.succ_le_succ hlen⟩

private lemma pathGraph_four_hamiltonian_cycle :
    ∃ (A : NonemptyFinset (Fin 4)) (c : (pathGraph 4).hyperspaceGraph.Walk A A),
      c.IsCycle ∧ c.length = 15 ∧ ∀ B : NonemptyFinset (Fin 4), B ∈ c.support := by
  let B₀ : NonemptyFinset (Fin 4) := ⟨{0, 1}, by decide⟩
  let B₁ : NonemptyFinset (Fin 4) := ⟨{0, 1, 2}, by decide⟩
  let B₂ : NonemptyFinset (Fin 4) := ⟨{0, 2}, by decide⟩
  let B₃ : NonemptyFinset (Fin 4) := ⟨{0, 3}, by decide⟩
  let B₄ : NonemptyFinset (Fin 4) := ⟨{0, 2, 3}, by decide⟩
  let B₅ : NonemptyFinset (Fin 4) := ⟨{0, 1, 3}, by decide⟩
  let B₆ : NonemptyFinset (Fin 4) := ⟨{0, 1, 2, 3}, by decide⟩
  let B₇ : NonemptyFinset (Fin 4) := ⟨{1, 2, 3}, by decide⟩
  let B₈ : NonemptyFinset (Fin 4) := ⟨{1, 2}, by decide⟩
  let B₉ : NonemptyFinset (Fin 4) := ⟨{1, 3}, by decide⟩
  let B₁₀ : NonemptyFinset (Fin 4) := ⟨{2, 3}, by decide⟩
  let B₁₁ : NonemptyFinset (Fin 4) := ⟨{3}, by decide⟩
  let B₁₂ : NonemptyFinset (Fin 4) := ⟨{2}, by decide⟩
  let B₁₃ : NonemptyFinset (Fin 4) := ⟨{1}, by decide⟩
  let B₁₄ : NonemptyFinset (Fin 4) := ⟨{0}, by decide⟩
  let u : (pathGraph 4).hyperspaceGraph.Walk B₁ B₀ :=
    Walk.cons (path4_hyperspace_adj B₁ B₂ (by decide))
    (Walk.cons (path4_hyperspace_adj B₂ B₃ (by decide))
    (Walk.cons (path4_hyperspace_adj B₃ B₄ (by decide))
    (Walk.cons (path4_hyperspace_adj B₄ B₅ (by decide))
    (Walk.cons (path4_hyperspace_adj B₅ B₆ (by decide))
    (Walk.cons (path4_hyperspace_adj B₆ B₇ (by decide))
    (Walk.cons (path4_hyperspace_adj B₇ B₈ (by decide))
    (Walk.cons (path4_hyperspace_adj B₈ B₉ (by decide))
    (Walk.cons (path4_hyperspace_adj B₉ B₁₀ (by decide))
    (Walk.cons (path4_hyperspace_adj B₁₀ B₁₁ (by decide))
    (Walk.cons (path4_hyperspace_adj B₁₁ B₁₂ (by decide))
    (Walk.cons (path4_hyperspace_adj B₁₂ B₁₃ (by decide))
    (Walk.cons (path4_hyperspace_adj B₁₃ B₁₄ (by decide))
    (Walk.cons (path4_hyperspace_adj B₁₄ B₀ (by decide))
      Walk.nil)))))))))))))
  let c : (pathGraph 4).hyperspaceGraph.Walk B₀ B₀ :=
    Walk.cons (path4_hyperspace_adj B₀ B₁ (by decide)) u
  have hlen : c.length = 15 := rfl
  have hcyc : c.IsCycle :=
    cons_isCycle_of_nodup _ u (List.Nodup.of_map NonemptyFinset.val (by decide)) (by decide)
  have hcard : Fintype.card (NonemptyFinset (Fin 4)) = 15 := by
    rw [card_nonemptyFinset, Fintype.card_fin]
    decide
  have hmem : ∀ B : NonemptyFinset (Fin 4), B ∈ c.support := by
    have htail_len : c.support.tail.length = 15 := by
      rw [List.length_tail, c.length_support, hlen]
    have huniv : c.support.tail.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hcyc.support_nodup, htail_len, hcard]
    intro B
    have hBt : B ∈ c.support.tail := List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ B)
    exact List.mem_of_mem_tail hBt
  exact ⟨B₀, c, hcyc, hlen, hmem⟩

/-- On `X := intIntervalDigitalImage 1 4 (by decide)` (`[1, 4]_{\mathbb{Z}}` with `c₁`-adjacency),
the full digital hyperspace `(2^X, c₁')` has `15` vertices, contains a Hamiltonian `c₁'`-cycle of
length `15` visiting every nonempty subset of `[1, 4]_{\mathbb{Z}}`, and therefore has extended
circumference `15` (and `ℕ`-valued circumference `15`). -/
theorem ecircumference_hyperspace_intInterval_one_four :
    let X := intIntervalDigitalImage 1 4 (by decide)
    Nat.card (NonemptyFinset X.carrier) = 15 ∧
      (∃ (A : NonemptyFinset X.carrier) (c : X.adj.hyperspaceGraph.Walk A A),
        c.IsCycle ∧ c.length = 15 ∧ ∀ B : NonemptyFinset X.carrier, B ∈ c.support) ∧
      X.adj.hyperspaceGraph.ecircumference = 15 ∧
      X.adj.hyperspaceGraph.ecircumference.toNat = 15 := by
  intro X
  let e : (pathGraph 4).hyperspaceGraph ≃g X.adj.hyperspaceGraph :=
    (Combinatorics.Grid.intIntervalIsoPathGraph 1 4).symm.hyperspace
  have hcard : Nat.card (NonemptyFinset X.carrier) = 15 := by
    rw [Nat.card_congr e.symm.toEquiv, Nat.card_eq_fintype_card, card_nonemptyFinset,
      Fintype.card_fin]
    decide
  obtain ⟨A₀, c₀, hc₀, hlen₀, hmem₀⟩ := pathGraph_four_hamiltonian_cycle
  let c : X.adj.hyperspaceGraph.Walk (e A₀) (e A₀) := c₀.map e.toHom
  have hc : c.IsCycle := hc₀.map e.injective
  have hlen : c.length = 15 := (c₀.length_map e.toHom).trans hlen₀
  have hmem : ∀ B : NonemptyFinset X.carrier, B ∈ c.support := fun B ↦ by
    rw [Walk.support_map]
    exact List.mem_map.mpr ⟨e.symm B, hmem₀ (e.symm B), e.apply_symm_apply B⟩
  have hfin : Finite X.carrier := (Combinatorics.Grid.intInterval_finite 1 4).to_subtype
  have hle : X.adj.hyperspaceGraph.ecircumference ≤ 15 := by
    have hbound := ecircumference_le_natCard X.adj.hyperspaceGraph
    rwa [hcard, Nat.cast_ofNat] at hbound
  have hge : (15 : ℕ∞) ≤ X.adj.hyperspaceGraph.ecircumference := by
    have hlow := hc.length_le_ecircumference
    rwa [hlen, Nat.cast_ofNat] at hlow
  have hecirc : X.adj.hyperspaceGraph.ecircumference = 15 := le_antisymm hle hge
  exact ⟨hcard, ⟨e A₀, c, hc, hlen, hmem⟩, hecirc, by rw [hecirc]; rfl⟩

end CyclesAndCircumference

/-! ### 2. Dominating Sets in Digital Hyperspaces -/

section Domination

/-- A subset `D : Set X.carrier` dominates a digital image `X` if and only if for every point
`x : X.carrier` there exists `y ∈ D` satisfying `X.adj.AdjOrEq y x`. -/
theorem digitalImage_isDominatingSet_iff_forall_exists_adjOrEq {d : ℕ} (X : DigitalImage d)
    (D : Set X.carrier) :
    X.adj.IsDominatingSet D ↔ ∀ x : X.carrier, ∃ y ∈ D, X.adj.AdjOrEq y x :=
  isDominatingSet_iff_forall_exists_adjOrEq

/-- A subset `D : Set X.carrier` dominates a digital image `X` if and only if the family
`{ A : NonemptyFinset X.carrier | (A.toSet ∩ D).Nonempty }` dominates its full digital hyperspace
`X.adj.hyperspaceGraph`. -/
theorem digitalImage_isDominatingSet_hyperspace_iff {d : ℕ} (X : DigitalImage d)
    (D : Set X.carrier) :
    X.adj.IsDominatingSet D ↔
      X.adj.hyperspaceGraph.IsDominatingSet
        { A : NonemptyFinset X.carrier | (A.toSet ∩ D).Nonempty } :=
  hyperspaceGraph_isDominatingSet_iff

end Domination

/-! ### 3. Shortest-Path Metric, Center, Radius, and Hyperspace Diameter -/

section Diameter

/-- On a connected digital image `X`, the graph distance `X.adj.dist x y` equals the minimum step
length `m : ℕ` of a `DigitalPath X.adj m x y`. -/
theorem digitalImage_dist_eq_sInf_digitalPath_length {d : ℕ} (X : DigitalImage d)
    (hconn : X.adj.Connected) (x y : X.carrier) :
    X.adj.dist x y = sInf { m : ℕ | Nonempty (DigitalPath X.adj m x y) } := by
  obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y
  have hmem : w.length ∈ { m : ℕ | Nonempty (DigitalPath X.adj m x y) } := ⟨w.toDigitalPath⟩
  refine le_antisymm ?_ (hw ▸ Nat.sInf_le hmem)
  exact le_csInf ⟨w.length, hmem⟩ fun m ⟨p⟩ ↦ (dist_le p.toWalk).trans p.length_toWalk_le

/-- On a finite connected digital image `X`, `X.adj.diam` equals the supremum of pairwise graph
distances `X.adj.dist x y`. -/
theorem digitalImage_diam_eq_sSup_dist {d : ℕ} (X : DigitalImage d) [Finite X.carrier]
    (hconn : X.adj.Connected) :
    X.adj.diam = sSup { m : ℕ | ∃ x y : X.carrier, X.adj.dist x y = m } := by
  let S : Set ℕ := { m : ℕ | ∃ x y : X.carrier, X.adj.dist x y = m }
  have hediam : X.adj.ediam ≠ ⊤ := X.adj.connected_iff_ediam_ne_top.mp hconn
  obtain ⟨x₀, y₀, hxy₀⟩ := X.adj.exists_dist_eq_diam
  have hmem : X.adj.diam ∈ S := ⟨x₀, y₀, hxy₀⟩
  have hbdd : BddAbove S :=
    ⟨X.adj.diam, fun _ ⟨x, y, hxy⟩ ↦ hxy ▸ X.adj.dist_le_diam hediam⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨X.adj.diam, hmem⟩ fun _ ⟨x, y, hxy⟩ ↦ hxy ▸ X.adj.dist_le_diam hediam)

/-- On a finite connected digital image `X`, the `ℕ`-valued eccentricity `(X.adj.eccent x).toNat`
equals the maximum distance `sSup { m : ℕ | ∃ y : X.carrier, X.adj.dist x y = m }`. -/
theorem digitalImage_eccent_toNat_eq_sSup_dist {d : ℕ} (X : DigitalImage d) [Finite X.carrier]
    (hconn : X.adj.Connected) (x : X.carrier) :
    (X.adj.eccent x).toNat = sSup { m : ℕ | ∃ y : X.carrier, X.adj.dist x y = m } := by
  let S : Set ℕ := { m : ℕ | ∃ y : X.carrier, X.adj.dist x y = m }
  obtain ⟨y₀, hy₀⟩ := X.adj.exists_edist_eq_eccent_of_finite x
  have hcoe₀ : (X.adj.dist x y₀ : ℕ∞) = X.adj.eccent x :=
    ((hconn x y₀).coe_dist_eq_edist).trans hy₀
  have htoNat : (X.adj.eccent x).toNat = X.adj.dist x y₀ := by
    rw [← hcoe₀, ENat.toNat_natCast]
  have hle : ∀ y : X.carrier, X.adj.dist x y ≤ (X.adj.eccent x).toNat := fun y ↦ by
    rw [htoNat, ← Nat.cast_le (α := ℕ∞), (hconn x y).coe_dist_eq_edist, hcoe₀]
    exact X.adj.edist_le_eccent
  have hmem : (X.adj.eccent x).toNat ∈ S := ⟨y₀, htoNat.symm⟩
  have hbdd : BddAbove S := ⟨(X.adj.eccent x).toNat, fun _ ⟨y, hy⟩ ↦ hy ▸ hle y⟩
  exact le_antisymm (le_csSup hbdd hmem)
    (csSup_le ⟨(X.adj.eccent x).toNat, hmem⟩ fun _ ⟨y, hy⟩ ↦ hy ▸ hle y)

/-- A point `x₀ : X.carrier` belongs to `X.adj.center` if and only if its eccentricity is minimal
among all points of `X`. -/
theorem digitalImage_mem_center_iff {d : ℕ} (X : DigitalImage d) (x₀ : X.carrier) :
    x₀ ∈ X.adj.center ↔ ∀ x : X.carrier, X.adj.eccent x₀ ≤ X.adj.eccent x := by
  rw [X.adj.mem_center_iff x₀]
  exact ⟨fun h x ↦ h ▸ X.adj.radius_le_eccent,
    fun h ↦ le_antisymm (le_iInf h) X.adj.radius_le_eccent⟩

/-- On a finite connected digital image `X`, a point `x₀ : X.carrier` belongs to `X.adj.center`
if and only if `(X.adj.eccent x₀).toNat` attains the minimum of `(X.adj.eccent x).toNat` over
`x : X.carrier`. -/
theorem digitalImage_mem_center_iff_eccent_toNat_eq_sInf {d : ℕ} (X : DigitalImage d)
    [Finite X.carrier] (hconn : X.adj.Connected) (x₀ : X.carrier) :
    x₀ ∈ X.adj.center ↔
      (X.adj.eccent x₀).toNat = sInf { m : ℕ | ∃ x : X.carrier, (X.adj.eccent x).toNat = m } := by
  let S : Set ℕ := { m : ℕ | ∃ x : X.carrier, (X.adj.eccent x).toNat = m }
  have hediam : X.adj.ediam ≠ ⊤ := X.adj.connected_iff_ediam_ne_top.mp hconn
  have hecc_ne_top : ∀ x : X.carrier, X.adj.eccent x ≠ ⊤ := fun x ↦
    ne_top_of_le_ne_top hediam X.adj.eccent_le_ediam
  obtain ⟨u, hu⟩ := X.adj.exists_eccent_eq_radius
  have hsInf : sInf S = X.adj.radius.toNat := by
    have hmem : X.adj.radius.toNat ∈ S := ⟨u, congrArg ENat.toNat hu⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨X.adj.radius.toNat, hmem⟩ ?_)
    rintro _ ⟨x, rfl⟩
    exact ENat.toNat_le_toNat X.adj.radius_le_eccent (hecc_ne_top x)
  rw [hsInf, X.adj.mem_center_iff x₀]
  refine ⟨congrArg ENat.toNat, fun h ↦ ?_⟩
  have hrad_ne_top : X.adj.radius ≠ ⊤ := X.adj.radius_ne_top_iff.mpr hconn
  rw [← ENat.natCast_toNat_eq_self.mpr (hecc_ne_top x₀),
    ← ENat.natCast_toNat_eq_self.mpr hrad_ne_top, h]

/-- For any center point `x₀ ∈ X.adj.center` of a digital image `X`, the `ℕ`-valued radius
`X.adj.radius.toNat` equals `(X.adj.eccent x₀).toNat`. -/
theorem digitalImage_radius_toNat_eq_eccent_of_mem_center {d : ℕ} (X : DigitalImage d)
    {x₀ : X.carrier} (hx₀ : x₀ ∈ X.adj.center) :
    X.adj.radius.toNat = (X.adj.eccent x₀).toNat :=
  congrArg ENat.toNat ((X.adj.mem_center_iff x₀).mp hx₀).symm

/-- For a finite connected digital image `X` with at least two points (`[Nontrivial X.carrier]`),
the diameter of `X.adj.connectedHyperspace` is strictly less than
`2 * (Fintype.card X.carrier + X.adj.radius.toNat - 1)`. -/
theorem digitalImage_diam_connectedHyperspace_lt {d : ℕ} (X : DigitalImage d)
    [Fintype X.carrier] [Nontrivial X.carrier] (hconn : X.adj.Connected) :
    X.adj.connectedHyperspace.diam <
      2 * (Fintype.card X.carrier + X.adj.radius.toNat - 1) := by
  have hr : X.adj.radius = (X.adj.radius.toNat : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (X.adj.radius_ne_top_iff.mpr hconn)).symm
  exact diam_connectedHyperspace_lt hconn hr

/-- `Set.ncard` formulation of the strict connected-hyperspace diameter bound: for a connected
digital image `X` whose carrier `X.carrier` is finite and nontrivial (`X.carrier.Nontrivial`),
`X.adj.connectedHyperspace.diam < 2 * (X.carrier.ncard + X.adj.radius.toNat - 1)`. -/
theorem digitalImage_diam_connectedHyperspace_lt_ncard {d : ℕ} (X : DigitalImage d)
    (hfin : X.carrier.Finite) (hnt : X.carrier.Nontrivial) (hconn : X.adj.Connected) :
    X.adj.connectedHyperspace.diam <
      2 * (X.carrier.ncard + X.adj.radius.toNat - 1) := by
  obtain ⟨instFin⟩ := @nonempty_fintype X.carrier hfin.to_subtype
  have hcard : X.carrier.ncard = @Fintype.card X.carrier instFin := by
    rw [← Nat.card_coe_set_eq, @Nat.card_eq_fintype_card X.carrier instFin]
  rw [hcard]
  exact @digitalImage_diam_connectedHyperspace_lt d X instFin hnt.coe_sort hconn

/-- For every finite connected digital image `X` (including singleton digital images), the
diameter of `X.adj.connectedHyperspace` is at most
`2 * (Fintype.card X.carrier + X.adj.radius.toNat - 1)`. -/
theorem digitalImage_diam_connectedHyperspace_le {d : ℕ} (X : DigitalImage d)
    [Fintype X.carrier] (hconn : X.adj.Connected) :
    X.adj.connectedHyperspace.diam ≤
      2 * (Fintype.card X.carrier + X.adj.radius.toNat - 1) := by
  have hr : X.adj.radius = (X.adj.radius.toNat : ℕ∞) :=
    (ENat.natCast_toNat_eq_self.mpr (X.adj.radius_ne_top_iff.mpr hconn)).symm
  exact diam_connectedHyperspace_le hconn hr

/-- `Set.ncard` formulation of the non-strict connected-hyperspace diameter bound: for every
connected digital image `X` with finite carrier `X.carrier`,
`X.adj.connectedHyperspace.diam ≤ 2 * (X.carrier.ncard + X.adj.radius.toNat - 1)`. -/
theorem digitalImage_diam_connectedHyperspace_le_ncard {d : ℕ} (X : DigitalImage d)
    (hfin : X.carrier.Finite) (hconn : X.adj.Connected) :
    X.adj.connectedHyperspace.diam ≤
      2 * (X.carrier.ncard + X.adj.radius.toNat - 1) := by
  obtain ⟨instFin⟩ := @nonempty_fintype X.carrier hfin.to_subtype
  have hcard : X.carrier.ncard = @Fintype.card X.carrier instFin := by
    rw [← Nat.card_coe_set_eq, @Nat.card_eq_fintype_card X.carrier instFin]
  rw [hcard]
  exact @digitalImage_diam_connectedHyperspace_le d X instFin hconn

/-- Boundary counterexample at `#X = 1`: the singleton digital image
`X := intIntervalDigitalImage 0 0 (le_refl 0)` (`[0, 0]_{\mathbb{Z}}` with `c₁`-adjacency) is
finite and connected with `X.carrier.ncard = 1`, `X.adj.radius = 0`, and
`X.adj.connectedHyperspace.diam = 0`, so the strict inequality
`X.adj.connectedHyperspace.diam < 2 * (X.carrier.ncard + X.adj.radius.toNat - 1)` does not hold. -/
theorem errata_not_diam_connectedHyperspace_lt_singleton_digitalImage :
    let X := intIntervalDigitalImage 0 0 (le_refl 0)
    X.carrier.Finite ∧
      X.adj.Connected ∧
      X.carrier.ncard = 1 ∧
      X.adj.radius = 0 ∧
      X.adj.connectedHyperspace.diam = 0 ∧
      ¬ (X.adj.connectedHyperspace.diam <
          2 * (X.carrier.ncard + X.adj.radius.toNat - 1)) := by
  intro X
  have hfin : X.carrier.Finite := Combinatorics.Grid.intInterval_finite 0 0
  have hconn : X.adj.Connected := intIntervalDigitalImage_connected 0 0 (le_refl 0)
  let e : X.adj ≃g pathGraph 1 := Combinatorics.Grid.intIntervalIsoPathGraph 0 0
  have hcard : X.carrier.ncard = 1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.toEquiv, Nat.card_fin]
  have hsub : Subsingleton X.carrier := e.toEquiv.subsingleton
  have hrad : X.adj.radius = 0 := X.adj.radius_eq_zero_iff.mpr ⟨inferInstance, hsub⟩
  have hle := digitalImage_diam_connectedHyperspace_le_ncard X hfin hconn
  have hrhs : 2 * (X.carrier.ncard + X.adj.radius.toNat - 1) = 0 := by
    rw [hcard, hrad]
    rfl
  have hdiam : X.adj.connectedHyperspace.diam = 0 := Nat.eq_zero_of_le_zero (hrhs ▸ hle)
  exact ⟨hfin, hconn, hcard, hrad, hdiam, by rw [hdiam, hrhs]; exact lt_irrefl 0⟩

end Diameter

end Papers.arxiv_2108_13310
