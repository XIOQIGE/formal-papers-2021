module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T K Jahfar, A V Chithra, "Construction of
   equienergetic and Randic' equienergetic graphs", arXiv:2105.06819,
   https://arxiv.org/abs/2105.06819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06819.SubdivisionComparisons
public import Papers.arxiv_2105_06819.EquienergeticFamilies
public import Papers.arxiv_2105_06819.ReciprocalProperties
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Counterexamples to Compiled Source Discrepancies

Formalizes genuine-carrier, standard-Lean-axioms counterexamples to the compiled source
discrepancies in T K Jahfar and A V Chithra, *"Construction of equienergetic and Randić
equienergetic graphs"* (`arXiv:2105.06819v1`). Every counterexample satisfies all standing
assumptions of the paper: simple connected base graphs, `1 ≤ k` in Operation 3.1,
`t = n ∨ t + 1 = n` in Operation 3.2, `3 < m` for `F_1^m`, `3 ≤ m` for `F_2^m`, and `1 ≤ k`
for iterated line graphs `L^k`.

## Source correspondence

Corresponds to `subdivision_final.tex` (`arXiv:2105.06819v1`):
- Remark 3.1 (L1113–L1121) → `erratum_remark_3_1_counterexample`.
- Proposition 3.1 (L1134–L1136), Theorem 3.11 (L1411–L1413), Proposition 3.2 (L1426–L1431) &
  non-isomorphism convention (L104–L106) → `erratum_thm_3_11_counterexample_K2`,
  `erratum_thm_3_11_counterexample_K3`.
- Propositions 4.1 & 4.2 (L1993–L2004) → `erratum_prop_4_1_4_2_counterexample`.
- Proposition 4.3 (L2007–L2013) → `cubicStarTwoTriangles`, `petersenGraphFin10`,
  `erratum_prop_4_3_counterexample`.
- Proposition 4.4 (L2015–L2020) → `erratum_prop_4_4_counterexample`.
- Theorems 5.1 & 5.2 (L2029–L2031, L2065–L2070) → `erratum_thm_5_1_counterexample`,
  `erratum_thm_5_2_counterexample`.
-/

public section

open scoped Matrix Polynomial Kronecker SimpleGraph

namespace Papers.arxiv_2105_06819

/-! ### 1. Remark 3.1 and Theorem 3.11 Counterexamples -/

section SubdivisionErrata

private lemma card_edgeFinset_completeGraph_fin_two :
    (SimpleGraph.completeGraph (Fin 2)).edgeFinset.card = 1 := by decide

private lemma card_edgeFinset_completeGraph_fin_three :
    (SimpleGraph.completeGraph (Fin 3)).edgeFinset.card = 3 := by decide

/-- Counterexample showing that `S(G)_{(t+1)(n+1)}` and `S(G)_t^n` can have equal vertex counts
under all standing assumptions: on `K₃` (connected, `p = q = 3`) with `n = 1` and `t = 0`
(`t + 1 = n`, `(t + 1) * (n + 1) = 2 ≥ 1`), both graphs have order `9`. -/
theorem erratum_remark_3_1_counterexample :
    let G := SimpleGraph.completeGraph (Fin 3)
    let n := 1
    let t := 0
    G.Connected ∧ (t = n ∨ t + 1 = n) ∧ 1 ≤ (t + 1) * (n + 1) ∧
      Fintype.card (Fin 3 ⊕ (Fin ((t + 1) * (n + 1)) × G.edgeSet)) = 9 ∧
      Fintype.card ((Fin (n + 1) × Fin 3) ⊕ (Fin (t + 1) × G.edgeSet)) = 9 ∧
      Fintype.card (Fin 3 ⊕ (Fin ((t + 1) * (n + 1)) × G.edgeSet)) =
        Fintype.card ((Fin (n + 1) × Fin 3) ⊕ (Fin (t + 1) × G.edgeSet)) := by
  dsimp only
  have h1 : Fintype.card (Fin 3 ⊕ (Fin ((0 + 1) * (1 + 1)) ×
      (SimpleGraph.completeGraph (Fin 3)).edgeSet)) = 9 := by
    rw [card_verts_subdivisionEdgeBlowup, card_edgeFinset_completeGraph_fin_three]
    norm_num
  have h2 : Fintype.card ((Fin (1 + 1) × Fin 3) ⊕ (Fin (0 + 1) ×
      (SimpleGraph.completeGraph (Fin 3)).edgeSet)) = 9 := by
    rw [card_verts_subdivisionBipartiteBlowup, card_edgeFinset_completeGraph_fin_three]
    norm_num
  exact ⟨SimpleGraph.connected_top, Or.inr rfl, by omega, h1, h2, h1.trans h2.symm⟩

private def k2UniqueEdge : (SimpleGraph.completeGraph (Fin 2)).edgeSet :=
  ⟨s(0, 1), by simp⟩

private lemma k2_edgeSet_eq (e : (SimpleGraph.completeGraph (Fin 2)).edgeSet) :
    e = k2UniqueEdge := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeSet] using he
    ext
    fin_cases a <;> fin_cases b <;> simp_all [k2UniqueEdge, Sym2.eq_swap]

private lemma mem_k2_edge (v : Fin 2) (e : (SimpleGraph.completeGraph (Fin 2)).edgeSet) :
    v ∈ (e : Sym2 (Fin 2)) := by
  rw [k2_edgeSet_eq e]
  fin_cases v <;> simp [k2UniqueEdge]

private def isoSubdivisionK2 :
    subdivisionEdgeBlowup (SimpleGraph.completeGraph (Fin 2)) 4 ≃g
      subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 2)) 1 1 where
  toFun
    | .inl v => .inr (v, k2UniqueEdge)
    | .inr (j, _) => .inl (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)
  invFun
    | .inl (a, b) => .inr (⟨2 * a.val + b.val, by omega⟩, k2UniqueEdge)
    | .inr (v, _) => .inl v
  left_inv x := by
    rcases x with v | ⟨j, e⟩
    · rfl
    · simp only [Sum.inr.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, (k2_edgeSet_eq e).symm⟩
      dsimp only
      omega
  right_inv y := by
    rcases y with ⟨a, b⟩ | ⟨v, e⟩
    · simp only [Sum.inl.injEq, Prod.mk.injEq]
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> dsimp only <;> omega
    · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact (k2_edgeSet_eq e).symm
  map_rel_iff' {x y} := by
    rcases x with v | ⟨j, e⟩ <;> rcases y with w | ⟨j', e'⟩
    · simp
    · simp [mem_k2_edge]
    · simp [mem_k2_edge]
    · simp

/-- Counterexample on `K₂` showing that equal order of `S(G)_k` and `S(G)_t^n` does not imply
non-isomorphism (hence not Randić equienergeticity): for `n = 1`, `t = 1` (`t = n`), and `k = 4`,
`S(K₂)_4` and `S(K₂)_1^1` both have order `6` yet are isomorphic (`K_{2,4}`). -/
theorem erratum_thm_3_11_counterexample_K2 :
    let G := SimpleGraph.completeGraph (Fin 2)
    let n := 1
    let t := 1
    let k := 4
    G.Connected ∧ (t = n ∨ t + 1 = n) ∧ 1 ≤ k ∧
      Fintype.card (Fin 2 ⊕ (Fin k × G.edgeSet)) = 6 ∧
      Fintype.card ((Fin (n + 1) × Fin 2) ⊕ (Fin (t + 1) × G.edgeSet)) = 6 ∧
      Nonempty (subdivisionEdgeBlowup G k ≃g subdivisionBipartiteBlowup G n t) ∧
      ¬ AreRandicEquienergetic (subdivisionEdgeBlowup G k)
        (subdivisionBipartiteBlowup G n t) := by
  dsimp only
  have h1 : Fintype.card (Fin 2 ⊕ (Fin 4 × (SimpleGraph.completeGraph (Fin 2)).edgeSet)) = 6 := by
    rw [card_verts_subdivisionEdgeBlowup, card_edgeFinset_completeGraph_fin_two]
    norm_num
  have h2 : Fintype.card ((Fin (1 + 1) × Fin 2) ⊕
      (Fin (1 + 1) × (SimpleGraph.completeGraph (Fin 2)).edgeSet)) = 6 := by
    rw [card_verts_subdivisionBipartiteBlowup, card_edgeFinset_completeGraph_fin_two]
    norm_num
  refine ⟨SimpleGraph.connected_top, Or.inl rfl, by omega, h1, h2, ⟨isoSubdivisionK2⟩, ?_⟩
  rw [areRandicEquienergetic_iff]
  rintro ⟨_, hiso, _⟩
  exact hiso.false isoSubdivisionK2

private def k3OppEdge : Fin 3 → (SimpleGraph.completeGraph (Fin 3)).edgeSet
  | ⟨0, _⟩ => ⟨s(1, 2), by simp⟩
  | ⟨1, _⟩ => ⟨s(0, 2), by simp⟩
  | ⟨2, _⟩ => ⟨s(0, 1), by simp⟩

private def k3OppVert (e : (SimpleGraph.completeGraph (Fin 3)).edgeSet) : Fin 3 :=
  if (0 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 0
  else if (1 : Fin 3) ∉ (e : Sym2 (Fin 3)) then 1
  else 2

private lemma k3OppVert_k3OppEdge (v : Fin 3) : k3OppVert (k3OppEdge v) = v := by
  fin_cases v <;> decide

private lemma k3OppEdge_k3OppVert (e : (SimpleGraph.completeGraph (Fin 3)).edgeSet) :
    k3OppEdge (k3OppVert e) = e := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa [SimpleGraph.mem_edgeSet] using he
    ext
    fin_cases a <;> fin_cases b <;> simp_all [k3OppEdge, k3OppVert, Sym2.eq_swap] <;> tauto

private lemma mem_k3OppEdge_iff (v w : Fin 3) :
    w ∈ (k3OppEdge v : Sym2 (Fin 3)) ↔ w ≠ v := by
  fin_cases v <;> fin_cases w <;> decide

private lemma mem_k3_edge_iff_ne_k3OppVert (v : Fin 3)
    (e : (SimpleGraph.completeGraph (Fin 3)).edgeSet) :
    v ∈ (e : Sym2 (Fin 3)) ↔ v ≠ k3OppVert e := by
  have h := mem_k3OppEdge_iff (k3OppVert e) v
  rwa [k3OppEdge_k3OppVert e] at h

private def isoSubdivisionK3 :
    subdivisionEdgeBlowup (SimpleGraph.completeGraph (Fin 3)) 2 ≃g
      subdivisionBipartiteBlowup (SimpleGraph.completeGraph (Fin 3)) 1 0 where
  toFun
    | .inl v => .inr (0, k3OppEdge v)
    | .inr (j, e) => .inl (j, k3OppVert e)
  invFun
    | .inl (j, v) => .inr (j, k3OppEdge v)
    | .inr (_, e) => .inl (k3OppVert e)
  left_inv x := by
    rcases x with v | ⟨j, e⟩
    · simp [k3OppVert_k3OppEdge]
    · simp [k3OppEdge_k3OppVert]
  right_inv y := by
    rcases y with ⟨j, v⟩ | ⟨z, e⟩
    · simp [k3OppVert_k3OppEdge]
    · fin_cases z
      simp [k3OppEdge_k3OppVert]
  map_rel_iff' {x y} := by
    rcases x with v | ⟨j, e⟩ <;> rcases y with w | ⟨j', e'⟩
    · simp
    · simp only [Equiv.coe_fn_mk, subdivisionBipartiteBlowup_adj_inr_inl,
        subdivisionEdgeBlowup_adj_inl_inr, mem_k3_edge_iff_ne_k3OppVert, k3OppVert_k3OppEdge,
        ne_comm]
    · simp only [Equiv.coe_fn_mk, subdivisionBipartiteBlowup_adj_inl_inr,
        subdivisionEdgeBlowup_adj_inr_inl, mem_k3_edge_iff_ne_k3OppVert, k3OppVert_k3OppEdge,
        ne_comm]
    · simp

/-- Counterexample on `K₃` showing that equal order of `S(G)_k` and `S(G)_t^n` (even with `p = q`)
does not imply non-isomorphism: for `n = 1`, `t = 0` (`t + 1 = n`), and `k = 2`, `S(K₃)_2` and
`S(K₃)_0^1` both have order `9` yet are isomorphic, hence neither Randić equienergetic nor
non-isomorphic cospectral. -/
theorem erratum_thm_3_11_counterexample_K3 :
    let G := SimpleGraph.completeGraph (Fin 3)
    let n := 1
    let t := 0
    let k := 2
    G.Connected ∧ Fintype.card (Fin 3) = G.edgeFinset.card ∧ (t = n ∨ t + 1 = n) ∧ 1 ≤ k ∧
      Fintype.card (Fin 3 ⊕ (Fin k × G.edgeSet)) = 9 ∧
      Fintype.card ((Fin (n + 1) × Fin 3) ⊕ (Fin (t + 1) × G.edgeSet)) = 9 ∧
      Nonempty (subdivisionEdgeBlowup G k ≃g subdivisionBipartiteBlowup G n t) ∧
      ¬ AreRandicEquienergetic (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) ∧
      ¬ AreNonIsoCospectral (subdivisionEdgeBlowup G k) (subdivisionBipartiteBlowup G n t) ∧
      ¬ AreNonIsoRandicCospectral (subdivisionEdgeBlowup G k)
        (subdivisionBipartiteBlowup G n t) := by
  dsimp only
  have hpq : Fintype.card (Fin 3) = (SimpleGraph.completeGraph (Fin 3)).edgeFinset.card := by
    rw [Fintype.card_fin, card_edgeFinset_completeGraph_fin_three]
  have h1 : Fintype.card (Fin 3 ⊕ (Fin 2 × (SimpleGraph.completeGraph (Fin 3)).edgeSet)) = 9 := by
    rw [card_verts_subdivisionEdgeBlowup, card_edgeFinset_completeGraph_fin_three]
    norm_num
  have h2 : Fintype.card ((Fin (1 + 1) × Fin 3) ⊕
      (Fin (0 + 1) × (SimpleGraph.completeGraph (Fin 3)).edgeSet)) = 9 := by
    rw [card_verts_subdivisionBipartiteBlowup, card_edgeFinset_completeGraph_fin_three]
    norm_num
  refine ⟨SimpleGraph.connected_top, hpq, Or.inr rfl, by omega, h1, h2, ⟨isoSubdivisionK3⟩,
    ?_, ?_, ?_⟩
  · rw [areRandicEquienergetic_iff]
    rintro ⟨_, hiso, _⟩
    exact hiso.false isoSubdivisionK3
  · rw [areNonIsoCospectral_iff]
    rintro ⟨hiso, _⟩
    exact hiso.false isoSubdivisionK3
  · rw [areNonIsoRandicCospectral_iff]
    rintro ⟨hiso, _⟩
    exact hiso.false isoSubdivisionK3

end SubdivisionErrata

/-! ### 2. Propositions 4.1 and 4.2 Counterexample -/

section Prop4142Erratum

private lemma isBipartite_completeGraph_fin_two :
    (SimpleGraph.completeGraph (Fin 2)).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩

/-- Counterexample showing that `F_1^m(G)` and `F_2^m(G)` can be both adjacency cospectral and
Randić cospectral even when `G` is connected and nontrivial and `3 < m`: on `G = K₂` (bipartite)
and `m = 4`, `F_1^4(K₂)` and `F_2^4(K₂)` are both adjacency and Randić cospectral. -/
theorem erratum_prop_4_1_4_2_counterexample :
    let G := SimpleGraph.completeGraph (Fin 2)
    let m := 4
    G.Connected ∧ G.IsBipartite ∧ 3 < m ∧
      (shadowTwistOne m G).AreCospectral (shadowTwistTwo m G) ∧
      AreRandicCospectral (shadowTwistOne m G) (shadowTwistTwo m G) := by
  dsimp only
  have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hbip : (SimpleGraph.completeGraph (Fin 2)).IsBipartite := isBipartite_completeGraph_fin_two
  refine ⟨hconn, hbip, by omega, ?_, ?_⟩
  · exact (areCospectral_shadowTwistOne_shadowTwistTwo_iff (by omega) hconn).mpr (Or.inr hbip)
  · exact (areRandicCospectral_shadowTwistOne_shadowTwistTwo_iff (by omega) hconn).mpr
      (Or.inr hbip)

end Prop4142Erratum

/-! ### 3. Proposition 4.3 Counterexample at `k = 1` (`r₁ = 3`, `n = 10`) -/

section Prop43Erratum

/-- Connected `3`-regular integral graph on `10` vertices obtained by attaching the leaves of a
`K_{1,3}` star (`0` adjacent to `1, 2, 3`) to two disjoint triangles (`4-5-6` and `7-8-9`). Its
adjacency spectrum is `{3, 2, 1³, (-1)², (-2)³}` with energy `16` and Randić energy `16 / 3`. -/
def cubicStarTwoTriangles : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6), s(1, 7), s(2, 8), s(3, 9),
      s(4, 5), s(5, 6), s(4, 6), s(7, 8), s(8, 9), s(7, 9)} : Finset (Sym2 (Fin 10))) :
        Set (Sym2 (Fin 10)))

/-- Definitional expansion of `cubicStarTwoTriangles`. -/
theorem cubicStarTwoTriangles_def :
    cubicStarTwoTriangles = SimpleGraph.fromEdgeSet
      (({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6), s(1, 7), s(2, 8), s(3, 9),
        s(4, 5), s(5, 6), s(4, 6), s(7, 8), s(8, 9), s(7, 9)} : Finset (Sym2 (Fin 10))) :
          Set (Sym2 (Fin 10))) := by
  rfl

/-- Adjacency characterization of `cubicStarTwoTriangles`. -/
@[simp]
theorem cubicStarTwoTriangles_adj (u v : Fin 10) :
    cubicStarTwoTriangles.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(2, 5), s(3, 6), s(1, 7), s(2, 8),
        s(3, 9), s(4, 5), s(5, 6), s(4, 6), s(7, 8), s(8, 9), s(7, 9)} :
          Finset (Sym2 (Fin 10))) ∧ u ≠ v := by
  rw [cubicStarTwoTriangles_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Decidable adjacency instance for `cubicStarTwoTriangles`. -/
instance instDecidableRelCubicStarTwoTrianglesAdj :
    DecidableRel cubicStarTwoTriangles.Adj := fun u v ↦
  decidable_of_iff _ (cubicStarTwoTriangles_adj u v).symm

/-- The Petersen graph on `Fin 10` (outer `5`-cycle `0–4`, inner `5`-star `5–9`, and five spokes
`i — i + 5`). It is connected and `3`-regular with adjacency spectrum `{3, 1⁵, (-2)⁴}`, energy
`16`, and Randić energy `16 / 3`. -/
def petersenGraphFin10 : SimpleGraph (Fin 10) :=
  SimpleGraph.fromEdgeSet
    (({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
      s(5, 7), s(7, 9), s(9, 6), s(6, 8), s(8, 5),
      s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)} : Finset (Sym2 (Fin 10))) :
        Set (Sym2 (Fin 10)))

/-- Definitional expansion of `petersenGraphFin10`. -/
theorem petersenGraphFin10_def :
    petersenGraphFin10 = SimpleGraph.fromEdgeSet
      (({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
        s(5, 7), s(7, 9), s(9, 6), s(6, 8), s(8, 5),
        s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)} : Finset (Sym2 (Fin 10))) :
          Set (Sym2 (Fin 10))) := by
  rfl

/-- Adjacency characterization of `petersenGraphFin10`. -/
@[simp]
theorem petersenGraphFin10_adj (u v : Fin 10) :
    petersenGraphFin10.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
        s(5, 7), s(7, 9), s(9, 6), s(6, 8), s(8, 5),
        s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9)} :
          Finset (Sym2 (Fin 10))) ∧ u ≠ v := by
  rw [petersenGraphFin10_def, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]

/-- Decidable adjacency instance for `petersenGraphFin10`. -/
instance instDecidableRelPetersenGraphFin10Adj :
    DecidableRel petersenGraphFin10.Adj := fun u v ↦
  decidable_of_iff _ (petersenGraphFin10_adj u v).symm

private lemma connected_cubicStarTwoTriangles : cubicStarTwoTriangles.Connected := by
  have hreach0 : ∀ v : Fin 10, cubicStarTwoTriangles.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : cubicStarTwoTriangles.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private lemma connected_petersenGraphFin10 : petersenGraphFin10.Connected := by
  have hreach0 : ∀ v : Fin 10, petersenGraphFin10.Reachable 0 v := by
    intro v
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 5)).trans
        (SimpleGraph.Adj.reachable (by decide))
    · exact (SimpleGraph.Adj.reachable (by decide : petersenGraphFin10.Adj 0 4)).trans
        (SimpleGraph.Adj.reachable (by decide))
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

private lemma isRegularOfDegree_cubicStarTwoTriangles :
    cubicStarTwoTriangles.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

private lemma isRegularOfDegree_petersenGraphFin10 :
    petersenGraphFin10.IsRegularOfDegree 3 := by
  intro v; fin_cases v <;> decide

/-- If an integer matrix `A` admits an orthogonal integer eigenbasis `P` (`A * P = P * diag lam`,
`Pᵀ * P = diag d` with all `d i ≠ 0`), then the real characteristic polynomial of `A` factors as
`∏ i, (X - C (lam i))`. -/
private lemma charpoly_of_orth_int_eigenbasis {n : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℤ) (lam d : Fin n → ℤ)
    (hAP : A * P = P * Matrix.diagonal lam)
    (hPP : Pᵀ * P = Matrix.diagonal d)
    (hd : ∀ i, d i ≠ 0) :
    (A.map (Int.cast : ℤ → ℝ)).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i : ℝ)) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let AR : Matrix (Fin n) (Fin n) ℝ := A.map f
  let PR : Matrix (Fin n) (Fin n) ℝ := P.map f
  let lamR : Fin n → ℝ := fun i ↦ (lam i : ℝ)
  let dR : Fin n → ℝ := fun i ↦ (d i : ℝ)
  have hAPR : AR * PR = PR * Matrix.diagonal lamR := by
    calc AR * PR = (A * P).map f := by simp [AR, PR, Matrix.map_mul]
      _ = (P * Matrix.diagonal lam).map f := by rw [hAP]
      _ = PR * Matrix.diagonal lamR := by
        rw [Matrix.map_mul, Matrix.diagonal_map (map_zero f)]
        rfl
  have hPPR : PRᵀ * PR = Matrix.diagonal dR := by
    calc PRᵀ * PR = (Pᵀ * P).map f := by
          simp [PR, Matrix.map_mul, Matrix.transpose_map]
      _ = (Matrix.diagonal d).map f := by rw [hPP]
      _ = Matrix.diagonal dR := by
          rw [Matrix.diagonal_map (map_zero f)]
          rfl
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ (dR i)⁻¹) * PRᵀ
  have hQP : Q * PR = 1 := by
    rw [Matrix.mul_assoc, hPPR, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hdi : dR i ≠ 0 := by
        dsimp only [dR]
        exact_mod_cast hd i
      simp [inv_mul_cancel₀ hdi]
    · simp [hij]
  have hPQ : PR * Q = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin n))).mp hQP
  have hAR : AR = (PR * Matrix.diagonal lamR) * Q := by
    rw [← hAPR, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  change AR.charpoly = _
  rw [hAR, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
    Matrix.charpoly_diagonal]

private lemma adjMatrix_real_eq_map_int {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjMatrix ℝ = (G.adjMatrix ℤ).map (Int.cast : ℤ → ℝ) := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

private def cubicStarP : Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
               ![0, 0, 0, 0, 1, 1, 1, -1, -1, -1],
               ![3, 1, 1, 1, -1, -1, -1, -1, -1, -1],
               ![0, 2, -2, 0, 1, -1, 0, 1, -1, 0],
               ![0, 2, 2, -4, 1, 1, -2, 1, 1, -2],
               ![0, 0, 0, 0, 1, -1, 0, -1, 1, 0],
               ![0, 0, 0, 0, 1, 1, -2, -1, -1, 2],
               ![-6, 4, 4, 4, -1, -1, -1, -1, -1, -1],
               ![0, 1, -1, 0, -1, 1, 0, -1, 1, 0],
               ![0, 1, 1, -2, -1, -1, 2, -1, -1, 2]])ᵀ

private def cubicStarLam : Fin 10 → ℤ := ![3, 2, 1, 1, 1, -1, -1, -2, -2, -2]

private def cubicStarDiag : Fin 10 → ℤ := ![10, 6, 18, 12, 36, 4, 12, 90, 6, 18]

private def petersenP : Matrix (Fin 10) (Fin 10) ℤ :=
  (Matrix.of ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
               ![1, 0, -1, -1, 0, 1, 0, 0, 0, 0],
               ![-1, 4, 1, -3, -4, -1, 4, 0, 0, 0],
               ![-2, -2, 2, -1, -3, 3, -2, 5, 0, 0],
               ![-2, -2, -2, 1, -1, 1, 2, -1, 4, 0],
               ![-1, -1, -1, -1, 1, -1, 1, 1, -1, 3],
               ![2, -2, 1, 0, -1, -1, 1, 0, 0, 0],
               ![2, 2, -5, 4, -3, -3, -1, 4, 0, 0],
               ![1, 1, 1, -5, 2, -5, -4, 2, 7, 0],
               ![1, 1, 1, 1, -4, 1, -4, -4, 1, 6]])ᵀ

private def petersenLam : Fin 10 → ℤ := ![3, 1, 1, 1, 1, 1, -2, -2, -2, -2]

private def petersenDiag : Fin 10 → ℤ := ![10, 4, 60, 60, 36, 18, 12, 84, 126, 90]

private lemma charpoly_cubicStarTwoTriangles :
    (cubicStarTwoTriangles.adjMatrix ℝ).charpoly =
      ∏ i : Fin 10, (Polynomial.X - Polynomial.C (cubicStarLam i : ℝ)) := by
  rw [adjMatrix_real_eq_map_int]
  exact charpoly_of_orth_int_eigenbasis (cubicStarTwoTriangles.adjMatrix ℤ) cubicStarP
    cubicStarLam cubicStarDiag (by decide) (by decide) (by decide)

private lemma charpoly_petersenGraphFin10 :
    (petersenGraphFin10.adjMatrix ℝ).charpoly =
      ∏ i : Fin 10, (Polynomial.X - Polynomial.C (petersenLam i : ℝ)) := by
  rw [adjMatrix_real_eq_map_int]
  exact charpoly_of_orth_int_eigenbasis (petersenGraphFin10.adjMatrix ℤ) petersenP
    petersenLam petersenDiag (by decide) (by decide) (by decide)

private lemma roots_prod_fin_X_sub_C {n : ℕ} (lam : Fin n → ℝ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))).roots =
      Finset.univ.val.map lam := by
  have h : (∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) =
      ((Finset.univ.val.map lam).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h, Polynomial.roots_multiset_prod_X_sub_C]

private lemma energy_of_charpoly_prod {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (lam : Fin n → ℝ)
    (hcp : (G.adjMatrix ℝ).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (lam i))) :
    G.energy = ∑ i : Fin n, |lam i| := by
  rw [G.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hcp,
    roots_prod_fin_X_sub_C, Multiset.map_map]
  simp [Finset.sum]

private lemma energy_lineGraph_three_regular_of_charpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 3) (hcard : Fintype.card V = 10)
    (lam : Fin 10 → ℝ)
    (hcp : (G.adjMatrix ℝ).charpoly = ∏ i : Fin 10, (Polynomial.X - Polynomial.C (lam i))) :
    G.lineGraph.energy = 10 + ∑ i : Fin 10, |lam i + 1| := by
  have h2q := G.sum_degrees_eq_twice_card_edges
  simp only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul] at h2q
  have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := by
    rw [SimpleGraph.edgeFinset, Set.toFinset_card]
  have hq : Fintype.card G.edgeSet = 15 := by omega
  have hline : (G.lineGraph.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 5 *
        ∏ i : Fin 10, (Polynomial.X - Polynomial.C (lam i + 1)) := by
    rw [hreg.charpoly_lineGraph_of_two_le (by omega : 2 ≤ 3) ℝ, hq, hcard, hcp,
      Polynomial.prod_comp]
    have h5 : (15 : ℕ) - 10 = 5 := rfl
    rw [h5]
    congr 1
    · congr 1
      simp only [map_neg, map_ofNat]
      ring
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_add, map_one,
        map_natCast]
      norm_cast
      ring
  have hmon1 : ((Polynomial.X - Polynomial.C (-2 : ℝ)) ^ 5).Monic :=
    (Polynomial.monic_X_sub_C _).pow 5
  have hmon2 : (∏ i : Fin 10, (Polynomial.X - Polynomial.C (lam i + 1))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  rw [G.lineGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, hline,
    Matrix.sum_abs_roots_mul hmon1.ne_zero hmon2.ne_zero,
    Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.map_nsmul, Multiset.sum_nsmul,
    roots_prod_fin_X_sub_C, Multiset.map_map]
  simp only [Multiset.map_singleton, Multiset.sum_singleton, Function.comp_apply,
    nsmul_eq_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Finset.sum]
  norm_num

private lemma randicEnergy_iteratedLineGraph_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 2 ≤ r)
    (hreg : G.IsRegularOfDegree r) :
    randicEnergy (G.iteratedLineGraph 1) = G.lineGraph.energy / ((2 * r - 2 : ℕ) : ℝ) := by
  have hreg1 : (G.iteratedLineGraph 1).IsRegularOfDegree (2 * r - 2) := by
    simpa [SimpleGraph.iteratedLineDegree_succ, SimpleGraph.iteratedLineDegree_zero] using
      hreg.iteratedLineGraph 1
  have hiso : G.iteratedLineGraph 1 ≃g G.lineGraph :=
    (G.iteratedLineGraphSuccIso 0).trans (G.iteratedLineGraphZeroIso.lineGraph)
  rw [prop_2_3_randicEnergy_of_isRegularOfDegree (by omega : 1 ≤ 2 * r - 2) hreg1, hiso.energy_eq]

/-- Counterexample showing that iterated line graphs at `k = 1` do not preserve Randić
equienergeticity of regular non-cospectral graphs: `cubicStarTwoTriangles` and `petersenGraphFin10`
are connected `3`-regular Randić equienergetic non-cospectral graphs on `10` vertices (both with
Randić energy `16 / 3`), yet their first line graphs have distinct Randić energies `13 / 2` and `7`.
-/
theorem erratum_prop_4_3_counterexample :
    let G₁ := cubicStarTwoTriangles
    let G₂ := petersenGraphFin10
    G₁.Connected ∧ G₂.Connected ∧
      G₁.IsRegularOfDegree 3 ∧ G₂.IsRegularOfDegree 3 ∧ 3 ≤ (3 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧
      AreRandicEquienergetic G₁ G₂ ∧ ¬ G₁.AreCospectral G₂ ∧ ¬ AreRandicCospectral G₁ G₂ ∧
      randicEnergy (G₁.iteratedLineGraph 1) ≠ randicEnergy (G₂.iteratedLineGraph 1) ∧
      ¬ AreRandicEquienergetic (G₁.iteratedLineGraph 1) (G₂.iteratedLineGraph 1) := by
  dsimp only
  have hE1 : cubicStarTwoTriangles.energy = 16 := by
    rw [energy_of_charpoly_prod cubicStarTwoTriangles (fun i ↦ (cubicStarLam i : ℝ))
      charpoly_cubicStarTwoTriangles]
    norm_num [Fin.sum_univ_succ, cubicStarLam]
  have hE2 : petersenGraphFin10.energy = 16 := by
    rw [energy_of_charpoly_prod petersenGraphFin10 (fun i ↦ (petersenLam i : ℝ))
      charpoly_petersenGraphFin10]
    norm_num [Fin.sum_univ_succ, petersenLam]
  have hncos : ¬ cubicStarTwoTriangles.AreCospectral petersenGraphFin10 := by
    intro hcos
    rw [SimpleGraph.areCospectral_def, charpoly_cubicStarTwoTriangles,
      charpoly_petersenGraphFin10] at hcos
    have hev := congrArg (Polynomial.eval (2 : ℝ)) hcos
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at hev
    norm_num [Fin.prod_univ_succ, cubicStarLam, petersenLam] at hev
  have hnrcos : ¬ AreRandicCospectral cubicStarTwoTriangles petersenGraphFin10 := by
    rwa [areRandicCospectral_iff_areCospectral_of_isRegularOfDegree (by omega : 1 ≤ 3)
      isRegularOfDegree_cubicStarTwoTriangles isRegularOfDegree_petersenGraphFin10]
  have hRE_eq : randicEnergy cubicStarTwoTriangles = randicEnergy petersenGraphFin10 := by
    rw [prop_2_3_randicEnergy_of_isRegularOfDegree (by omega : 1 ≤ 3)
        isRegularOfDegree_cubicStarTwoTriangles,
      prop_2_3_randicEnergy_of_isRegularOfDegree (by omega : 1 ≤ 3)
        isRegularOfDegree_petersenGraphFin10, hE1, hE2]
  have hRE : AreRandicEquienergetic cubicStarTwoTriangles petersenGraphFin10 := by
    rw [areRandicEquienergetic_iff]
    exact ⟨rfl, ⟨fun φ ↦ hncos φ.areCospectral⟩, hRE_eq⟩
  have hLE1 : cubicStarTwoTriangles.lineGraph.energy = 26 := by
    rw [energy_lineGraph_three_regular_of_charpoly cubicStarTwoTriangles
      isRegularOfDegree_cubicStarTwoTriangles (Fintype.card_fin 10)
      (fun i ↦ (cubicStarLam i : ℝ)) charpoly_cubicStarTwoTriangles]
    norm_num [Fin.sum_univ_succ, cubicStarLam]
  have hLE2 : petersenGraphFin10.lineGraph.energy = 28 := by
    rw [energy_lineGraph_three_regular_of_charpoly petersenGraphFin10
      isRegularOfDegree_petersenGraphFin10 (Fintype.card_fin 10)
      (fun i ↦ (petersenLam i : ℝ)) charpoly_petersenGraphFin10]
    norm_num [Fin.sum_univ_succ, petersenLam]
  have hLRE_ne : randicEnergy (cubicStarTwoTriangles.iteratedLineGraph 1) ≠
      randicEnergy (petersenGraphFin10.iteratedLineGraph 1) := by
    rw [randicEnergy_iteratedLineGraph_one cubicStarTwoTriangles (by omega : 2 ≤ 3)
        isRegularOfDegree_cubicStarTwoTriangles,
      randicEnergy_iteratedLineGraph_one petersenGraphFin10 (by omega : 2 ≤ 3)
        isRegularOfDegree_petersenGraphFin10, hLE1, hLE2]
    norm_num
  have hnot_LRE : ¬ AreRandicEquienergetic (cubicStarTwoTriangles.iteratedLineGraph 1)
      (petersenGraphFin10.iteratedLineGraph 1) := by
    rw [areRandicEquienergetic_iff]
    rintro ⟨_, _, h⟩
    exact hLRE_ne h
  exact ⟨connected_cubicStarTwoTriangles, connected_petersenGraphFin10,
    isRegularOfDegree_cubicStarTwoTriangles, isRegularOfDegree_petersenGraphFin10,
    le_rfl, le_rfl, hRE, hncos, hnrcos, hLRE_ne, hnot_LRE⟩

end Prop43Erratum

/-! ### 4. Proposition 4.4 Counterexample (Bipartite Tensor Factor `K₂`) -/

section Prop44Erratum

private lemma charpoly_adjMatrix_completeGraph_fin_two :
    ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1 : ℝ)) := by
  have h := SimpleGraph.charpoly_adjMatrix_pathGraph_two ℝ
  have hiso : SimpleGraph.completeGraph (Fin 2) ≃g SimpleGraph.pathGraph 2 :=
    { toEquiv := Equiv.refl (Fin 2)
      map_rel_iff' := by
        intro a b
        fin_cases a <;> fin_cases b <;> decide }
  rw [hiso.charpoly_adjMatrix_eq ℝ, h]
  simp only [map_one, map_neg]
  ring

private lemma roots_charpoly_completeGraph_fin_two :
    ((SimpleGraph.completeGraph (Fin 2)).adjMatrix ℝ).charpoly.roots = {1, -1} := by
  rw [charpoly_adjMatrix_completeGraph_fin_two,
    Polynomial.roots_mul ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma isRegularOfDegree_completeGraph_fin_two :
    (SimpleGraph.completeGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro v; fin_cases v <;> decide

private lemma roots_charpoly_randicMatrix_completeGraph_fin_two :
    (randicMatrix (SimpleGraph.completeGraph (Fin 2))).charpoly.roots = {1, -1} := by
  rw [randicMatrix_eq_smul_adjMatrix_of_isRegularOfDegree (by omega : 1 ≤ 1)
    isRegularOfDegree_completeGraph_fin_two]
  simp only [Nat.cast_one, div_one, one_smul]
  exact roots_charpoly_completeGraph_fin_two

private lemma multiset_prod_one_neg_one (S : Multiset ℝ) :
    (({(1 : ℝ), -1} : Multiset ℝ) ×ˢ S).map (fun p : ℝ × ℝ ↦ p.1 * p.2) =
      S + S.map (- ·) := by
  rw [show ({(1 : ℝ), -1} : Multiset ℝ) = (1 : ℝ) ::ₘ (-1 : ℝ) ::ₘ 0 from rfl,
    Multiset.cons_product, Multiset.cons_product, Multiset.zero_product, Multiset.add_zero,
    Multiset.map_add, Multiset.map_map, Multiset.map_map]
  congr 1
  · simp
  · refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp

private lemma map_neg_map_neg (S : Multiset ℝ) : (S.map (- ·)).map (- ·) = S := by
  rw [Multiset.map_map]
  simp

private lemma not_isBipartite_completeGraph_fin_three' :
    ¬ (SimpleGraph.completeGraph (Fin 3)).IsBipartite := by
  rintro ⟨c⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide)
  have h02 : c 0 ≠ c 2 := c.valid (by decide)
  have h12 : c 1 ≠ c 2 := c.valid (by decide)
  omega

/-- Counterexample showing that tensoring with an arbitrary connected graph `H` does not preserve
non-cospectrality or Randić non-cospectrality: for `H = K₂`, `G₁ = F_1^4(K₃)`, and
`G₂ = F_2^4(K₃)`, the pair `(G₁, G₂)` is connected, Randić equienergetic, adjacency non-cospectral,
and Randić non-cospectral, yet `K₂ × G₁` and `K₂ × G₂` are both adjacency and Randić cospectral. -/
theorem erratum_prop_4_4_counterexample :
    let H := SimpleGraph.completeGraph (Fin 2)
    let G₁ := shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3))
    let G₂ := shadowTwistTwo 4 (SimpleGraph.completeGraph (Fin 3))
    H.Connected ∧ G₁.Connected ∧ G₂.Connected ∧
      AreRandicEquienergetic G₁ G₂ ∧ ¬ G₁.AreCospectral G₂ ∧ ¬ AreRandicCospectral G₁ G₂ ∧
      (H.tensorProd G₁).AreCospectral (H.tensorProd G₂) ∧
      AreRandicCospectral (H.tensorProd G₁) (H.tensorProd G₂) := by
  dsimp only
  have hK2 : (SimpleGraph.completeGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hK3 : (SimpleGraph.completeGraph (Fin 3)).Connected := SimpleGraph.connected_top
  have hG1_conn : (shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3))).Connected :=
    Connected.shadowTwistOne (by omega) hK3
  have hG2_conn : (shadowTwistTwo 4 (SimpleGraph.completeGraph (Fin 3))).Connected :=
    Connected.shadowTwistTwo hK3 (by omega)
  obtain ⟨hre, hncos, hnrcos⟩ :=
    prop_4_2_areRandicEquienergetic (m := 4) le_rfl hK3 not_isBipartite_completeGraph_fin_three'
  have hcos_prod :
      ((SimpleGraph.completeGraph (Fin 2)).tensorProd
        (shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3)))).AreCospectral
      ((SimpleGraph.completeGraph (Fin 2)).tensorProd
        (shadowTwistTwo 4 (SimpleGraph.completeGraph (Fin 3)))) := by
    rw [SimpleGraph.areCospectral_iff_spectrumMultiset_eq,
      SimpleGraph.spectrumMultiset_def, SimpleGraph.spectrumMultiset_def,
      adjMatrix_tensorProd, adjMatrix_tensorProd,
      (SimpleGraph.completeGraph (Fin 2)).isHermitian_adjMatrix_real.roots_charpoly_kronecker
        (shadowTwistOne 4 _).isHermitian_adjMatrix_real,
      (SimpleGraph.completeGraph (Fin 2)).isHermitian_adjMatrix_real.roots_charpoly_kronecker
        (shadowTwistTwo 4 _).isHermitian_adjMatrix_real,
      roots_charpoly_completeGraph_fin_two, multiset_prod_one_neg_one, multiset_prod_one_neg_one,
      ← SimpleGraph.spectrumMultiset_def, ← SimpleGraph.spectrumMultiset_def,
      spectrumMultiset_shadowTwistOne (by omega : 2 ≤ 4),
      spectrumMultiset_shadowTwistTwo (by omega : 2 ≤ 4)]
    have hαp : shadowTwistOneAlphaPos 4 = shadowTwistTwoAlphaPos 4 := by
      rw [shadowTwistOneAlphaPos_apply, shadowTwistTwoAlphaPos_apply]
    have hαn : shadowTwistOneAlphaNeg 4 = shadowTwistTwoAlphaNeg 4 := by
      rw [shadowTwistOneAlphaNeg_apply, shadowTwistTwoAlphaNeg_apply]
    rw [hαp, hαn]
    simp only [show (4 - 2) / 2 = 1 by decide, show 4 - 2 = 2 by decide,
      one_smul, Multiset.map_add, map_neg_map_neg, two_smul]
    abel
  have hrcos_prod :
      AreRandicCospectral
        ((SimpleGraph.completeGraph (Fin 2)).tensorProd
          (shadowTwistOne 4 (SimpleGraph.completeGraph (Fin 3))))
        ((SimpleGraph.completeGraph (Fin 2)).tensorProd
          (shadowTwistTwo 4 (SimpleGraph.completeGraph (Fin 3)))) := by
    rw [areRandicCospectral_iff_randicSpectrumMultiset_eq,
      randicSpectrumMultiset_def, randicSpectrumMultiset_def,
      randicMatrix_tensorProd, randicMatrix_tensorProd,
      (isHermitian_randicMatrix _).roots_charpoly_kronecker (isHermitian_randicMatrix _),
      (isHermitian_randicMatrix _).roots_charpoly_kronecker (isHermitian_randicMatrix _),
      roots_charpoly_randicMatrix_completeGraph_fin_two,
      multiset_prod_one_neg_one, multiset_prod_one_neg_one,
      ← randicSpectrumMultiset_def, ← randicSpectrumMultiset_def,
      randicSpectrumMultiset_shadowTwistOne (by omega : 2 ≤ 4),
      randicSpectrumMultiset_shadowTwistTwo (by omega : 2 ≤ 4)]
    simp only [Nat.cast_ofNat, show (4 - 2) / 2 = 1 by decide, show 4 - 2 = 2 by decide,
      one_smul, Multiset.map_add, Multiset.map_nsmul]
    have hmap_neg (S : Multiset ℝ) (c : ℝ) :
        (S.map (c * ·)).map (- ·) = S.map ((-c) * ·) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      simp only [Function.comp_apply]
      ring
    simp only [hmap_neg, two_smul]
    have hneg_mul : (-(1 / ((4 : ℝ) * ((4 : ℝ) - 1)))) = -1 / ((4 : ℝ) * ((4 : ℝ) - 1)) := by
      ring
    have hneg_m1 : (-(1 / ((4 : ℝ) - 1))) = -1 / ((4 : ℝ) - 1) := by ring
    have hneg_neg : -(-1 / ((4 : ℝ) - 1)) = 1 / ((4 : ℝ) - 1) := by ring
    simp_rw [hneg_mul, hneg_m1, hneg_neg]
    abel
  exact ⟨hK2, hG1_conn, hG2_conn, hre, hncos, hnrcos, hcos_prod, hrcos_prod⟩

end Prop44Erratum

/-! ### 5. Theorems 5.1 and 5.2 Counterexamples (Bipartite Base Graphs) -/

section Thm5152Errata

private lemma eigenvalueMultiplicity_symm_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) (r : ℝ) :
    G.eigenvalueMultiplicity r = G.eigenvalueMultiplicity (-r) := by
  rw [← G.count_spectrumMultiset_eq_eigenvalueMultiplicity,
    ← G.count_spectrumMultiset_eq_eigenvalueMultiplicity]
  have hc := Multiset.count_map_eq_count' Neg.neg G.spectrumMultiset neg_injective (-r)
  rw [neg_neg, hbip.spectrumMultiset_map_neg] at hc
  exact hc

private lemma hasPropSR_pathGraph_four : HasPropSR (SimpleGraph.pathGraph 4) := by
  classical
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let ψ : ℝ := (Real.sqrt 5 - 1) / 2
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφψ : φ * ψ = 1 := by
    dsimp only [φ, ψ]
    nlinarith [hsq5]
  have hφ_ne : φ ≠ 0 := by
    intro h; rw [h, zero_mul] at hφψ; norm_num at hφψ
  have hψ_ne : ψ ≠ 0 := by
    intro h; rw [h, mul_zero] at hφψ; norm_num at hφψ
  have hφ_inv : φ⁻¹ = ψ := inv_eq_of_mul_eq_one_right hφψ
  have hψ_inv : ψ⁻¹ = φ := inv_eq_of_mul_eq_one_left hφψ
  have hcp : ((SimpleGraph.pathGraph 4).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ) *
        (Polynomial.X - Polynomial.C (-φ)) * (Polynomial.X - Polynomial.C (-ψ)) := by
    rw [charpoly_adjMatrix_pathGraph_four]
    have hsum : φ + ψ = Real.sqrt 5 := by dsimp only [φ, ψ]; ring
    calc Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1
        = (Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 5) * Polynomial.X + 1) *
            (Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 5) * Polynomial.X + 1) := by
          have hc5 : Polynomial.C (Real.sqrt 5) ^ 2 = (5 : ℝ[X]) := by
            rw [← map_pow, hsq5, map_ofNat]
          ring_nf
          rw [hc5]
          ring
      _ = ((Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ)) *
            ((Polynomial.X - Polynomial.C (-φ)) * (Polynomial.X - Polynomial.C (-ψ))) := by
          have h1 : (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ) =
              Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 5) * Polynomial.X + 1 := by
            have hadd : Polynomial.C φ + Polynomial.C ψ = Polynomial.C (Real.sqrt 5) := by
              rw [← map_add, hsum]
            have hmul : Polynomial.C φ * Polynomial.C ψ = 1 := by
              rw [← map_mul, hφψ, map_one]
            calc (Polynomial.X - Polynomial.C φ) * (Polynomial.X - Polynomial.C ψ)
                = Polynomial.X ^ 2 - (Polynomial.C φ + Polynomial.C ψ) * Polynomial.X +
                    Polynomial.C φ * Polynomial.C ψ := by ring
              _ = Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 5) * Polynomial.X + 1 := by
                  rw [hadd, hmul]
          have h2 : (Polynomial.X - Polynomial.C (-φ)) * (Polynomial.X - Polynomial.C (-ψ)) =
              Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 5) * Polynomial.X + 1 := by
            have hadd : Polynomial.C φ + Polynomial.C ψ = Polynomial.C (Real.sqrt 5) := by
              rw [← map_add, hsum]
            have hmul : Polynomial.C φ * Polynomial.C ψ = 1 := by
              rw [← map_mul, hφψ, map_one]
            simp only [map_neg, sub_neg_eq_add]
            calc (Polynomial.X + Polynomial.C φ) * (Polynomial.X + Polynomial.C ψ)
                = Polynomial.X ^ 2 + (Polynomial.C φ + Polynomial.C ψ) * Polynomial.X +
                    Polynomial.C φ * Polynomial.C ψ := by ring
              _ = Polynomial.X ^ 2 + Polynomial.C (Real.sqrt 5) * Polynomial.X + 1 := by
                  rw [hadd, hmul]
          rw [h1, h2]
      _ = _ := by ring
  have hspec : (SimpleGraph.pathGraph 4).spectrumMultiset = {φ, ψ, -φ, -ψ} := by
    rw [SimpleGraph.spectrumMultiset_def, hcp]
    have hmon1 : (Polynomial.X - Polynomial.C φ).Monic := Polynomial.monic_X_sub_C φ
    have hmon2 : (Polynomial.X - Polynomial.C ψ).Monic := Polynomial.monic_X_sub_C ψ
    have hmon3 : (Polynomial.X - Polynomial.C (-φ)).Monic := Polynomial.monic_X_sub_C (-φ)
    have hmon4 : (Polynomial.X - Polynomial.C (-ψ)).Monic := Polynomial.monic_X_sub_C (-ψ)
    rw [Polynomial.roots_mul (((hmon1.mul hmon2).mul hmon3).mul hmon4).ne_zero,
      Polynomial.roots_mul ((hmon1.mul hmon2).mul hmon3).ne_zero,
      Polynomial.roots_mul (hmon1.mul hmon2).ne_zero,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    abel
  rw [hasPropSR_iff]
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [isNonsingular_iff_zero_notMem, hspec]
    simp [hφ_ne.symm, hψ_ne.symm, (neg_ne_zero.mpr hφ_ne).symm,
      (neg_ne_zero.mpr hψ_ne).symm]
  · rw [← (SimpleGraph.pathGraph 4).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (SimpleGraph.pathGraph 4).count_spectrumMultiset_eq_eigenvalueMultiplicity, hspec]
    have hinv_map : ({φ, ψ, -φ, -ψ} : Multiset ℝ).map Inv.inv = {φ, ψ, -φ, -ψ} := by
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        hφ_inv, hψ_inv, inv_neg]
      simp only [← Multiset.singleton_add]
      ac_rfl
    have hc := Multiset.count_map_eq_count' Inv.inv {φ, ψ, -φ, -ψ} inv_injective r⁻¹
    rw [inv_inv, hinv_map] at hc
    exact hc

/-- Counterexample showing that for a connected graph `G` satisfying `(SR)` and odd `m > 3`,
`F_1^m(G)` can still satisfy `(-SR)`: on `G = P₄` (bipartite, connected, satisfies `(SR)`) and
`m = 5`, `F_1^5(P₄)` satisfies `(-SR)`. -/
theorem erratum_thm_5_1_counterexample :
    let G := SimpleGraph.pathGraph 4
    let m := 5
    G.Connected ∧ HasPropSR G ∧ Odd m ∧ 3 < m ∧ HasPropNegSR (shadowTwistOne m G) := by
  dsimp only
  have hconn : (SimpleGraph.pathGraph 4).Connected := SimpleGraph.connected_pathGraph_add_one 3
  have hSR : HasPropSR (SimpleGraph.pathGraph 4) := hasPropSR_pathGraph_four
  have hodd : Odd (5 : ℕ) := by decide
  refine ⟨hconn, hSR, hodd, by omega, ?_⟩
  rw [thm_5_1_hasPropNegSR_iff hSR hodd (by omega)]
  exact eigenvalueMultiplicity_symm_of_isBipartite (SimpleGraph.isBipartite_pathGraph 4)

private lemma hasPropNegSR_completeGraph_fin_two :
    HasPropNegSR (SimpleGraph.completeGraph (Fin 2)) := by
  classical
  have hspec : (SimpleGraph.completeGraph (Fin 2)).spectrumMultiset = {1, -1} := by
    rw [SimpleGraph.spectrumMultiset_def, roots_charpoly_completeGraph_fin_two]
  rw [hasPropNegSR_iff]
  refine ⟨?_, fun r ↦ ?_⟩
  · rw [isNonsingular_iff_zero_notMem, hspec]
    norm_num
  · rw [← (SimpleGraph.completeGraph (Fin 2)).count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← (SimpleGraph.completeGraph (Fin 2)).count_spectrumMultiset_eq_eigenvalueMultiplicity, hspec]
    let f : ℝ → ℝ := fun x ↦ -x⁻¹
    have hmap : ({(1 : ℝ), -1} : Multiset ℝ).map f = {1, -1} := by
      simp only [f, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        inv_one, inv_neg, neg_neg]
      simp only [← Multiset.singleton_add]
      ac_rfl
    have hc := Multiset.count_map_eq_count' f {1, -1} (neg_injective.comp inv_injective) (-r⁻¹)
    rw [show f (-r⁻¹) = r by dsimp [f]; rw [inv_neg, inv_inv, neg_neg], hmap] at hc
    exact hc

/-- Counterexample showing that for a connected graph `G` satisfying `(-SR)` and odd `m > 3`,
`F_1^m(G)` can still satisfy `(SR)`: on `G = K₂` (bipartite, connected, satisfies `(-SR)`) and
`m = 5`, `F_1^5(K₂)` satisfies `(SR)`. -/
theorem erratum_thm_5_2_counterexample :
    let G := SimpleGraph.completeGraph (Fin 2)
    let m := 5
    G.Connected ∧ HasPropNegSR G ∧ Odd m ∧ 3 < m ∧ HasPropSR (shadowTwistOne m G) := by
  dsimp only
  have hconn : (SimpleGraph.completeGraph (Fin 2)).Connected := SimpleGraph.connected_top
  have hNegSR : HasPropNegSR (SimpleGraph.completeGraph (Fin 2)) :=
    hasPropNegSR_completeGraph_fin_two
  have hodd : Odd (5 : ℕ) := by decide
  refine ⟨hconn, hNegSR, hodd, by omega, ?_⟩
  rw [thm_5_2_hasPropSR_iff hNegSR hodd (by omega)]
  exact eigenvalueMultiplicity_symm_of_isBipartite isBipartite_completeGraph_fin_two

end Thm5152Errata

end Papers.arxiv_2105_06819
