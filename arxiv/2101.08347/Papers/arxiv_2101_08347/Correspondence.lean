module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Bodini, Matthieu Latapy,
   "Generalized Tilings with Height Functions", arXiv:2101.08347,
   https://arxiv.org/abs/2101.08347. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_08347.Defs
public import Mathlib.Logic.Relation

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Tilings with Height Functions: Tension Correspondence, Potentials, and Flips

Section 2 of Olivier Bodini and Matthieu Latapy, *"Generalized Tilings with Height Functions"*
(`arXiv:2101.08347`; Morfismos, Vol. 7, No. 1, 2003):

- `Polycell.tilingFlow`: integer flow `C_Q` associated to a tiling `Q`.
- `Polycell.ValidTension`: tensions equal to `1` on `∂P` and valued in `{1 - k, 1}` on `P.edges`.
- `Polycell.tilingEquivValidTension`: **Theorem 2.1** (`th:corres`, `potential1.tex:402-411`),
  bijection between tilings of a `k`-regular contractible polycell and valid tensions.
- `Polycell.potential` / `Polycell.heightFn`: potential (height function) `φ_Q` normalized at
  a distinguished boundary vertex `ν`, modulo-`k` congruence of all height functions, and
  tiling-independence of boundary heights for full polycells.
- `Polycell.IsLocalMaxVertex`, `Polycell.IsFlippableVertex`, `Polycell.flipTiling`: local maximal
  vertices and the flip operation decreasing `φ_Q(x)` by `k` (repaired edge formula matching
  `potential1.tex:459-461`; literal swap at `potential1.tex:444-450` is witnessed in
  `CounterexamplesGeneral.lean`).
- `Polycell.flipGraph`, `Polycell.undirectedFlipGraph`, `Polycell.flipPartialOrder`: directed
  and undirected flip-accessibility graphs `A_P`, `Ā_P` and the induced partial order.
-/

namespace Papers.arxiv_2101_08347

open Finset

public section

namespace Polycell

variable {V : Type*} [DecidableEq V] {D : Digraph V}

/-! ### Associated flow `C_Q` and valid tensions -/

/-- The integer flow `C_Q` associated to a tiling `Q` of a `k`-regular polycell `P`:
`1 - k` on tiling edges of `Q`, `1` on all other edges of `P`, and `0` outside `P.edges`
(`potential1.tex:325-331`). -/
def tilingFlow (P : Polycell D) (k : ℕ) (Q : P.Tiling) (u v : V) : ℤ :=
  if (u, v) ∈ Q.tilingEdges then 1 - (k : ℤ)
  else if (u, v) ∈ P.edges then 1
  else 0

/-- Definitional unfolding of `Polycell.tilingFlow`. -/
lemma tilingFlow_def (P : Polycell D) (k : ℕ) (Q : P.Tiling) (u v : V) :
    P.tilingFlow k Q u v =
      if (u, v) ∈ Q.tilingEdges then 1 - (k : ℤ)
      else if (u, v) ∈ P.edges then 1
      else 0 := by rfl

/-- On a tiling edge of `Q`, `C_Q` takes value `1 - k`. -/
@[simp] lemma tilingFlow_of_mem_tilingEdges (P : Polycell D) (k : ℕ) (Q : P.Tiling) {e : V × V}
    (he : e ∈ Q.tilingEdges) : P.tilingFlow k Q e.1 e.2 = 1 - (k : ℤ) := by
  rw [tilingFlow_def]; simp [he]

/-- On an edge of `P` that is not a tiling edge of `Q`, `C_Q` takes value `1`. -/
lemma tilingFlow_of_not_mem_tilingEdges (P : Polycell D) (k : ℕ) (Q : P.Tiling) {e : V × V}
    (heP : e ∈ P.edges) (heQ : e ∉ Q.tilingEdges) : P.tilingFlow k Q e.1 e.2 = 1 := by
  rw [tilingFlow_def]; simp [heP, heQ]

/-- On every boundary edge `e ∈ ∂P`, `C_Q(e) = 1` (`potential1.tex:339-340`). -/
@[simp] lemma tilingFlow_of_mem_boundary (P : Polycell D) (k : ℕ) (Q : P.Tiling) {e : V × V}
    (he : e ∈ P.boundary) : P.tilingFlow k Q e.1 e.2 = 1 := by
  have heQ : e ∉ Q.tilingEdges := fun h ↦
    ((P.mem_interiorEdges_iff).mp (Q.tilingEdges_subset_interiorEdges h)).2 he
  exact P.tilingFlow_of_not_mem_tilingEdges k Q (P.boundary_subset_edges he) heQ

/-- On every edge of `P`, `C_Q(e) ∈ {1 - k, 1}`. -/
lemma tilingFlow_mem_values (P : Polycell D) (k : ℕ) (Q : P.Tiling) {e : V × V}
    (he : e ∈ P.edges) : P.tilingFlow k Q e.1 e.2 = 1 - (k : ℤ) ∨ P.tilingFlow k Q e.1 e.2 = 1 := by
  by_cases hQ : e ∈ Q.tilingEdges
  · exact Or.inl (P.tilingFlow_of_mem_tilingEdges k Q hQ)
  · exact Or.inr (P.tilingFlow_of_not_mem_tilingEdges k Q he hQ)

/-- Outside `P.edges`, `C_Q` vanishes. -/
lemma tilingFlow_of_not_mem_edges (P : Polycell D) (k : ℕ) (Q : P.Tiling) {u v : V}
    (h : (u, v) ∉ P.edges) : P.tilingFlow k Q u v = 0 := by
  have hQ : (u, v) ∉ Q.tilingEdges := fun hmem ↦
    h ((P.mem_interiorEdges_iff).mp (Q.tilingEdges_subset_interiorEdges hmem)).1
  rw [tilingFlow_def]; simp [h, hQ]

/-- The flux of `C_Q` around any cell `c ∈ P` is `0` (`potential1.tex:336-338`). -/
theorem cellFlux_tilingFlow_eq_zero (P : Polycell D) {k : ℕ} (hk : P.IsKRegular k)
    (hu : P.UniqueTileEdge) (Q : P.Tiling) {c : DirectedCircuit D} (hc : c ∈ P.cells) :
    cellFlux (P.tilingFlow k Q) c = 0 := by
  obtain ⟨e₀, ⟨he₀c, he₀Q⟩, huniq⟩ := Q.existsUnique_tilingEdge_in_cell hu hc
  rw [cellFlux_def, ← Finset.add_sum_erase _ _ he₀c]
  rw [P.tilingFlow_of_mem_tilingEdges k Q he₀Q]
  have hrest : ∑ e ∈ c.edges.erase e₀, P.tilingFlow k Q e.1 e.2 =
      ∑ _e ∈ c.edges.erase e₀, (1 : ℤ) := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hec : e ∈ c.edges := mem_of_mem_erase he
    have hne : e ≠ e₀ := ne_of_mem_erase he
    have heP : e ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hc, hec⟩
    have henotQ : e ∉ Q.tilingEdges := fun hQ ↦ hne (huniq e ⟨hec, hQ⟩)
    exact P.tilingFlow_of_not_mem_tilingEdges k Q heP henotQ
  rw [hrest, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he₀c,
    c.card_edges, hk.cell_length hc]
  have hpos : 0 < k := by rw [← hk.cell_length hc]; exact c.length_pos
  omega

/-- For a `k`-regular contractible polycell, the flow `C_Q` of any tiling `Q` is a tension
(`potential1.tex:365-368`). -/
theorem tilingFlow_isTension (P : Polycell D) {k : ℕ} (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (Q : P.Tiling) :
    P.IsTension (P.tilingFlow k Q) :=
  hC.isTension_of_cellFlux_eq_zero (fun _ he ↦ P.tilingFlow_of_mem_boundary k Q he)
    (fun _ hc ↦ P.cellFlux_tilingFlow_eq_zero hk hu Q hc)

/-- A valid `k`-tension on a polycell `P`: a tension `C` equal to `1` on `∂P`, valued in
`{1 - k, 1}` on `P.edges`, and normalized to `0` outside `P.edges` (`potential1.tex:405-410`). -/
@[ext]
structure ValidTension (P : Polycell D) (k : ℕ) where
  /-- The underlying integer flow on pairs of vertices. -/
  toFun : V → V → ℤ
  /-- `toFun` is a tension on `P`. -/
  isTension : P.IsTension toFun
  /-- `toFun` equals `1` on every boundary edge of `P`. -/
  boundary_eq_one : ∀ e ∈ P.boundary, toFun e.1 e.2 = 1
  /-- `toFun` takes values in `{1 - k, 1}` on every edge of `P`. -/
  edge_values : ∀ e ∈ P.edges, toFun e.1 e.2 = 1 - (k : ℤ) ∨ toFun e.1 e.2 = 1
  /-- Normalization outside `P.edges`. -/
  outside_eq_zero : ∀ u v, (u, v) ∉ P.edges → toFun u v = 0

/-- Two valid tensions agreeing on `P.edges` are equal. -/
lemma ValidTension.ext_on_edges {P : Polycell D} {k : ℕ} {C₁ C₂ : P.ValidTension k}
    (h : ∀ e ∈ P.edges, C₁.toFun e.1 e.2 = C₂.toFun e.1 e.2) : C₁ = C₂ := by
  ext u v
  by_cases huv : (u, v) ∈ P.edges
  · exact h (u, v) huv
  · rw [C₁.outside_eq_zero u v huv, C₂.outside_eq_zero u v huv]

/-- **Theorem 2.1** (`th:corres`, `potential1.tex:402-411`): for a `k`-regular contractible
polycell `P`, there is a canonical bijection between tilings of `P` and valid tensions on `P`. -/
def tilingEquivValidTension (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) :
    P.Tiling ≃ P.ValidTension k where
  toFun Q :=
    { toFun := P.tilingFlow k Q
      isTension := P.tilingFlow_isTension hk hC hu Q
      boundary_eq_one := fun _ he ↦ P.tilingFlow_of_mem_boundary k Q he
      edge_values := fun _ he ↦ P.tilingFlow_mem_values k Q he
      outside_eq_zero := fun _ _ h ↦ P.tilingFlow_of_not_mem_edges k Q h }
  invFun C :=
    (P.tilingEquivValidEdgeSet hu).symm
      ⟨P.edges.filter fun e ↦ C.toFun e.1 e.2 = 1 - (k : ℤ), by
        refine ⟨?_, ?_⟩
        · intro e he
          obtain ⟨heP, heval⟩ := mem_filter.mp he
          refine (P.mem_interiorEdges_iff).mpr ⟨heP, fun heB ↦ ?_⟩
          obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp heP
          have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
          have h1 := C.boundary_eq_one e heB
          omega
        · intro c hc
          have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
          have hflux : cellFlux C.toFun c = 0 :=
            P.cellFlux_eq_zero_of_isTension hD C.isTension hc
          set S := P.edges.filter fun e ↦ C.toFun e.1 e.2 = 1 - (k : ℤ)
          have hdisj : Disjoint (c.edges ∩ S) (c.edges \ S) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
          have hunion : c.edges ∩ S ∪ c.edges \ S = c.edges := by
            ext x; simp only [mem_union, mem_inter, mem_sdiff]
            by_cases hx : x ∈ S <;> simp [hx]
          have hsplit : ∑ e ∈ c.edges, C.toFun e.1 e.2 =
              (∑ e ∈ c.edges ∩ S, C.toFun e.1 e.2) +
              (∑ e ∈ c.edges \ S, C.toFun e.1 e.2) := by
            rw [← Finset.sum_union hdisj, hunion]
          have hneg : ∑ e ∈ c.edges ∩ S, C.toFun e.1 e.2 =
              ((c.edges ∩ S).card : ℤ) * (1 - (k : ℤ)) := by
            calc ∑ e ∈ c.edges ∩ S, C.toFun e.1 e.2
                = ∑ _e ∈ c.edges ∩ S, (1 - (k : ℤ)) := by
                  refine Finset.sum_congr rfl fun e he ↦ ?_
                  exact (mem_filter.mp (mem_inter.mp he).2).2
              _ = ((c.edges ∩ S).card : ℤ) * (1 - (k : ℤ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          have hpos : ∑ e ∈ c.edges \ S, C.toFun e.1 e.2 = ((c.edges \ S).card : ℤ) := by
            calc ∑ e ∈ c.edges \ S, C.toFun e.1 e.2
                = ∑ _e ∈ c.edges \ S, (1 : ℤ) := by
                  refine Finset.sum_congr rfl fun e he ↦ ?_
                  have hec := (mem_sdiff.mp he).1
                  have henotS := (mem_sdiff.mp he).2
                  have heP : e ∈ P.edges := (P.mem_edges_iff).mpr ⟨c, hc, hec⟩
                  rcases C.edge_values e heP with hval | hval
                  · exact False.elim (henotS (mem_filter.mpr ⟨heP, hval⟩))
                  · exact hval
              _ = ((c.edges \ S).card : ℤ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          have hcard : (c.edges ∩ S).card + (c.edges \ S).card = k := by
            rw [Finset.card_inter_add_card_sdiff, c.card_edges, hk.cell_length hc]
          rw [cellFlux_def, hsplit, hneg, hpos] at hflux
          have hmul : (k : ℤ) * (1 - ((c.edges ∩ S).card : ℤ)) = 0 := by
            have hcardZ : ((c.edges ∩ S).card : ℤ) + ((c.edges \ S).card : ℤ) = k := by
              exact_mod_cast hcard
            linarith
          have hk0 : (k : ℤ) ≠ 0 := by omega
          have h1 : 1 - ((c.edges ∩ S).card : ℤ) = 0 := (mul_eq_zero.mp hmul).resolve_left hk0
          omega⟩
  left_inv Q := by
    apply (P.tilingEquivValidEdgeSet hu).injective
    rw [(P.tilingEquivValidEdgeSet hu).apply_symm_apply]
    apply Subtype.ext
    rw [P.tilingEquivValidEdgeSet_apply_val]
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨heP, hval⟩
      by_contra hnotQ
      have h1 := P.tilingFlow_of_not_mem_tilingEdges k Q heP hnotQ
      obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp heP
      have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
      omega
    · intro heQ
      have heP : e ∈ P.edges :=
        ((P.mem_interiorEdges_iff).mp (Q.tilingEdges_subset_interiorEdges heQ)).1
      exact ⟨heP, P.tilingFlow_of_mem_tilingEdges k Q heQ⟩
  right_inv C := by
    apply ValidTension.ext_on_edges
    intro e heP
    dsimp only
    generalize_proofs hvalid
    set S : P.ValidEdgeSet := ⟨P.edges.filter fun x ↦ C.toFun x.1 x.2 = 1 - (k : ℤ), hvalid⟩
    have hQ : ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges = S.1 := by
      have h := congrArg Subtype.val ((P.tilingEquivValidEdgeSet hu).apply_symm_apply S)
      rwa [P.tilingEquivValidEdgeSet_apply_val] at h
    by_cases hmem : C.toFun e.1 e.2 = 1 - (k : ℤ)
    · have heS : e ∈ S.1 := mem_filter.mpr ⟨heP, hmem⟩
      have heQ : e ∈ ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges := by rwa [hQ]
      rw [P.tilingFlow_of_mem_tilingEdges k _ heQ, hmem]
    · have hnotS : e ∉ S.1 := fun h ↦ hmem (mem_filter.mp h).2
      have hnotQ : e ∉ ((P.tilingEquivValidEdgeSet hu).symm S).tilingEdges := by rwa [hQ]
      rw [P.tilingFlow_of_not_mem_tilingEdges k _ heP hnotQ]
      rcases C.edge_values e heP with h | h
      · exact False.elim (hmem h)
      · exact h.symm

/-- Forward evaluation of `tilingEquivValidTension`. -/
@[simp] lemma tilingEquivValidTension_apply_toFun (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge) (Q : P.Tiling) :
    (P.tilingEquivValidTension hD hk hC hu Q).toFun = P.tilingFlow k Q := by
  rfl

/-- The tiling flow map `Q ↦ P.tilingFlow k Q` is injective on tilings. -/
theorem tilingFlow_injective (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) :
    Function.Injective (P.tilingFlow k) := by
  intro Q₁ Q₂ h
  apply (P.tilingEquivValidTension hD hk hC hu).injective
  ext u v
  simp only [tilingEquivValidTension_apply_toFun]
  exact congrFun (congrFun h u) v

/-! ### Potentials and height functions `φ_Q` -/

/-- The potential `φ` of a tension `C` on a connected polycell `P` normalized by `φ(ν) = 0` at a
distinguished boundary vertex `ν` (`potential1.tex:370-380`). -/
noncomputable def potential (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (C : V → V → ℤ) (v : P.vertices) : ℤ :=
  P.flux C (hconn.connected (P.boundaryToVertex ν) v).some

/-- For any tension `C` and any travel `p` from `ν` to `v`, `P.potential hconn ν C v` equals
the flux of `C` along `p`. -/
theorem potential_eq_flux (P : Polycell D) (hD : D.IsOriented) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {C : V → V → ℤ} (hT : P.IsTension C) {v : P.vertices}
    (p : P.undirectedGraph.Walk (P.boundaryToVertex ν) v) :
    P.potential hconn ν C v = P.flux C p := by
  let q := (hconn.connected (P.boundaryToVertex ν) v).some
  rw [isTension_def] at hT
  have hclosed : P.flux C (q.append p.reverse) = 0 := hT _ _
  rw [P.flux_append, P.flux_reverse hD] at hclosed
  change P.flux C q = P.flux C p
  omega

/-- The potential vanishes at the distinguished boundary vertex `ν` (`potential1.tex:375`). -/
@[simp] theorem potential_root (P : Polycell D) (hD : D.IsOriented) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {C : V → V → ℤ} (hT : P.IsTension C) :
    P.potential hconn ν C (P.boundaryToVertex ν) = 0 := by
  rw [P.potential_eq_flux hD hconn ν hT .nil, flux_nil]

/-- For any vertices `x, y` and any travel `p` from `x` to `y`,
`φ(y) - φ(x) = F_p(C)` (`potential1.tex:376-379`). -/
theorem potential_sub_eq_flux (P : Polycell D) (hD : D.IsOriented) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {C : V → V → ℤ} (hT : P.IsTension C) {x y : P.vertices}
    (p : P.undirectedGraph.Walk x y) :
    P.potential hconn ν C y - P.potential hconn ν C x = P.flux C p := by
  obtain ⟨q⟩ := hconn.connected (P.boundaryToVertex ν) x
  rw [P.potential_eq_flux hD hconn ν hT (q.append p), P.potential_eq_flux hD hconn ν hT q,
    P.flux_append]
  ring

/-- Along any directed edge `(u, v) ∈ P.edges`, `φ(v) - φ(u) = C(u, v)`. -/
theorem potential_edge (P : Polycell D) (hD : D.IsOriented) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {C : V → V → ℤ} (hT : P.IsTension C) {u v : P.vertices}
    (huv : (u.1, v.1) ∈ P.edges) :
    P.potential hconn ν C v - P.potential hconn ν C u = C u.1 v.1 := by
  have hsub : P.subDigraph.Adj u v := (P.subDigraph_adj u v).mpr huv
  have hne : u ≠ v := (P.subDigraph_isOriented hD).isLoopless.ne_of_adj hsub
  have hadj : P.undirectedGraph.Adj u v := ⟨hne, Or.inl hsub⟩
  rw [P.potential_sub_eq_flux hD hconn ν hT (.cons hadj .nil), flux_def, walkFlux_cons,
    walkFlux_nil, arcFlux_of_adj _ hsub, add_zero]

/-- If `C` is the gradient of a function `φ` with `φ(ν) = 0`, then `P.potential hconn ν C = φ`. -/
theorem potential_eq_of_gradient (P : Polycell D) (hD : D.IsOriented) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (C : V → V → ℤ) (φ : P.vertices → ℤ)
    (hroot : φ (P.boundaryToVertex ν) = 0)
    (hgrad : ∀ u v : P.vertices, (u.1, v.1) ∈ P.edges → C u.1 v.1 = φ v - φ u) :
    P.potential hconn ν C = φ := by
  have hT : P.IsTension C := P.isTension_of_potential hD C φ hgrad
  funext v
  obtain ⟨p⟩ := hconn.connected (P.boundaryToVertex ν) v
  rw [P.potential_eq_flux hD hconn ν hT p, flux_def,
    walkFlux_of_potential (P.subDigraph_isOriented hD) _ φ
      (fun a b hab ↦ hgrad a b ((P.subDigraph_adj a b).mp hab)) p, hroot, sub_zero]

/-- The height function `φ_Q` of a tiling `Q` (`potential1.tex:370-387`). -/
noncomputable def heightFn (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) : P.vertices → ℤ :=
  P.potential hconn ν (P.tilingFlow k Q)

/-- Definitional unfolding of `Polycell.heightFn`. -/
lemma heightFn_def (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) :
    P.heightFn hconn ν k Q = P.potential hconn ν (P.tilingFlow k Q) := by rfl

/-- The height function of a tiling vanishes at `ν`. -/
@[simp] theorem heightFn_root (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q : P.Tiling) :
    P.heightFn hconn ν k Q (P.boundaryToVertex ν) = 0 :=
  P.potential_root hD hconn ν (P.tilingFlow_isTension hk hC hu Q)

/-- Height difference along a directed edge of `P` equals `C_Q(u, v)`. -/
theorem heightFn_edge (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q : P.Tiling) {u v : P.vertices} (huv : (u.1, v.1) ∈ P.edges) :
    P.heightFn hconn ν k Q v - P.heightFn hconn ν k Q u = P.tilingFlow k Q u.1 v.1 :=
  P.potential_edge hD hconn ν (P.tilingFlow_isTension hk hC hu Q) huv

/-- Two tilings with the same height function are equal. -/
theorem heightFn_injective (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) :
    Function.Injective (P.heightFn hconn ν k) := by
  intro Q₁ Q₂ h
  apply P.tilingFlow_injective hD hk hC hu
  funext u v
  by_cases huv : (u, v) ∈ P.edges
  · let u' : P.vertices := ⟨u, P.fst_mem_vertices_of_mem_edges huv⟩
    let v' : P.vertices := ⟨v, P.snd_mem_vertices_of_mem_edges huv⟩
    rw [← P.heightFn_edge hD hk hC hu hconn ν Q₁ (u := u') (v := v') huv,
      ← P.heightFn_edge hD hk hC hu hconn ν Q₂ (u := u') (v := v') huv, h]
  · rw [P.tilingFlow_of_not_mem_edges k Q₁ huv, P.tilingFlow_of_not_mem_edges k Q₂ huv]

/-- For a full polycell, the boundary heights are independent of the tiling
(`potential1.tex:579-582`). -/
theorem heightFn_boundary_eq_of_isFull (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (hfull : P.IsFull) (ν : P.boundaryVertices)
    (Q₁ Q₂ : P.Tiling) (b : P.boundaryVertices) :
    P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
      P.heightFn hconn ν k Q₂ (P.boundaryToVertex b) := by
  obtain ⟨p⟩ := hfull.connected ν b
  let p' : P.undirectedGraph.Walk (P.boundaryToVertex ν) (P.boundaryToVertex b) :=
    (p.map P.boundaryGraphHom).copy (P.boundaryGraphHom_apply ν) (P.boundaryGraphHom_apply b)
  rw [heightFn_def, heightFn_def,
    P.potential_eq_flux hD hconn ν (P.tilingFlow_isTension hk hC hu Q₁) p',
    P.potential_eq_flux hD hconn ν (P.tilingFlow_isTension hk hC hu Q₂) p']
  have hcopy : ∀ C, P.flux C p' = P.boundaryFlux C p := fun C ↦ by
    dsimp [p']
    rw [flux_def, walkFlux_copy, ← flux_def, P.flux_map_boundaryGraphHom hD]
  rw [hcopy, hcopy]
  clear hcopy p'
  induction p with
  | nil => rw [boundaryFlux_def, boundaryFlux_def, walkFlux_nil, walkFlux_nil]
  | @cons x y z h q ih =>
    rw [boundaryFlux_def, boundaryFlux_def, walkFlux_cons, walkFlux_cons,
      ← boundaryFlux_def, ← boundaryFlux_def, ih]
    have hdisj : (x.1, y.1) ∈ P.boundary ∨ (y.1, x.1) ∈ P.boundary :=
      ((P.boundaryGraph_adj x y).mp h).2
    rcases hdisj with hxy | hyx
    · have hxy' : P.boundaryDigraph.Adj x y := (P.boundaryDigraph_adj x y).mpr hxy
      rw [arcFlux_of_adj _ hxy', arcFlux_of_adj _ hxy',
        P.tilingFlow_of_mem_boundary k Q₁ hxy, P.tilingFlow_of_mem_boundary k Q₂ hxy]
    · have hyx' : P.boundaryDigraph.Adj y x := (P.boundaryDigraph_adj y x).mpr hyx
      have hnxy' : ¬ P.boundaryDigraph.Adj x y := (P.boundaryDigraph_isOriented hD) hyx'
      rw [arcFlux_of_not_adj _ hnxy', arcFlux_of_not_adj _ hnxy',
        P.tilingFlow_of_mem_boundary k Q₁ hyx, P.tilingFlow_of_mem_boundary k Q₂ hyx]

/-- Any two height functions of tilings of `P` are congruent modulo `k` at every vertex. -/
theorem heightFn_sub_dvd_k (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q₁ Q₂ : P.Tiling) (v : P.vertices) :
    (k : ℤ) ∣ (P.heightFn hconn ν k Q₁ v - P.heightFn hconn ν k Q₂ v) := by
  obtain ⟨p⟩ := hconn.connected (P.boundaryToVertex ν) v
  rw [heightFn_def, heightFn_def,
    P.potential_eq_flux hD hconn ν (P.tilingFlow_isTension hk hC hu Q₁) p,
    P.potential_eq_flux hD hconn ν (P.tilingFlow_isTension hk hC hu Q₂) p]
  generalize P.boundaryToVertex ν = u at p
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [flux_def, flux_def, walkFlux_cons, walkFlux_cons, ← flux_def, ← flux_def]
    have hstep : (k : ℤ) ∣
        (arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₁ x.1 y.1) a b -
         arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₂ x.1 y.1) a b) := by
      have hdisj : (a.1, b.1) ∈ P.edges ∨ (b.1, a.1) ∈ P.edges :=
        ((P.undirectedGraph_adj a b).mp h).2
      rcases hdisj with hab | hba
      · have hab' : P.subDigraph.Adj a b := (P.subDigraph_adj a b).mpr hab
        rw [arcFlux_of_adj _ hab', arcFlux_of_adj _ hab']
        rcases P.tilingFlow_mem_values k Q₁ hab with h1 | h1 <;>
          rcases P.tilingFlow_mem_values k Q₂ hab with h2 | h2 <;>
          dsimp only at h1 h2 <;> rw [h1, h2]
        · exact ⟨0, by ring⟩
        · exact ⟨-1, by ring⟩
        · exact ⟨1, by ring⟩
        · exact ⟨0, by ring⟩
      · have hba' : P.subDigraph.Adj b a := (P.subDigraph_adj b a).mpr hba
        have hnab' : ¬ P.subDigraph.Adj a b := (P.subDigraph_isOriented hD) hba'
        rw [arcFlux_of_not_adj _ hnab', arcFlux_of_not_adj _ hnab']
        rcases P.tilingFlow_mem_values k Q₁ hba with h1 | h1 <;>
          rcases P.tilingFlow_mem_values k Q₂ hba with h2 | h2 <;>
          dsimp only at h1 h2 <;> rw [h1, h2]
        · exact ⟨0, by ring⟩
        · exact ⟨1, by ring⟩
        · exact ⟨-1, by ring⟩
        · exact ⟨0, by ring⟩
    have heq : (arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₁ x.1 y.1) a b +
        P.flux (P.tilingFlow k Q₁) q) -
        (arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₂ x.1 y.1) a b +
        P.flux (P.tilingFlow k Q₂) q) =
        (arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₁ x.1 y.1) a b -
         arcFlux P.subDigraph (fun x y ↦ P.tilingFlow k Q₂ x.1 y.1) a b) +
        (P.flux (P.tilingFlow k Q₁) q - P.flux (P.tilingFlow k Q₂) q) := by ring
    rw [heq]
    exact dvd_add hstep ih

/-- Adjacent vertices in `P.undirectedGraph` never have the same height. -/
theorem heightFn_ne_of_adj (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q : P.Tiling) {u v : P.vertices}
    (hadj : P.undirectedGraph.Adj u v) :
    P.heightFn hconn ν k Q u ≠ P.heightFn hconn ν k Q v := by
  rcases ((P.undirectedGraph_adj u v).mp hadj).2 with huv | hvu
  · obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp huv
    have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
    have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
    rcases P.tilingFlow_mem_values k Q huv with hval | hval <;> (dsimp only at hval; omega)
  · obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp hvu
    have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
    have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hvu
    rcases P.tilingFlow_mem_values k Q hvu with hval | hval <;> (dsimp only at hval; omega)

/-! ### Local maximal vertices and flips -/

/-- A vertex `x` is a local maximal vertex of a tiling `Q` if its height is strictly greater
than that of every neighbor in `P.undirectedGraph` (`potential1.tex:430-434, 497-499`). -/
def IsLocalMaxVertex (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) (x : P.vertices) : Prop :=
  ∀ y : P.vertices, P.undirectedGraph.Adj x y →
    P.heightFn hconn ν k Q y < P.heightFn hconn ν k Q x

/-- Definitional unfolding of `Polycell.IsLocalMaxVertex`. -/
lemma isLocalMaxVertex_def (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) (x : P.vertices) :
    P.IsLocalMaxVertex hconn ν k Q x =
      ∀ y : P.vertices, P.undirectedGraph.Adj x y →
        P.heightFn hconn ν k Q y < P.heightFn hconn ν k Q x := by rfl

/-- An interior (non-boundary) local maximal vertex around which a flip can be performed
(`potential1.tex:430-434`). -/
def IsFlippableVertex (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) (x : P.vertices) : Prop :=
  x.1 ∉ P.boundaryVertices ∧ P.IsLocalMaxVertex hconn ν k Q x

/-- Definitional unfolding of `Polycell.IsFlippableVertex`. -/
lemma isFlippableVertex_def (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) (x : P.vertices) :
    P.IsFlippableVertex hconn ν k Q x =
      (x.1 ∉ P.boundaryVertices ∧ P.IsLocalMaxVertex hconn ν k Q x) := by rfl

/-- Characterization of local maximal vertices in terms of incident edge values
(`potential1.tex:435-440`): outgoing edges have `C_Q = 1 - k` and incoming edges have `C_Q = 1`. -/
theorem isLocalMaxVertex_iff_edges (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices) :
    P.IsLocalMaxVertex hconn ν k Q x ↔
      (∀ y : P.vertices, (x.1, y.1) ∈ P.edges → P.tilingFlow k Q x.1 y.1 = 1 - (k : ℤ)) ∧
      (∀ w : P.vertices, (w.1, x.1) ∈ P.edges → P.tilingFlow k Q w.1 x.1 = 1) := by
  constructor
  · intro hmax
    refine ⟨fun y hxy ↦ ?_, fun w hwx ↦ ?_⟩
    · have hne : x ≠ y :=
        (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj x y).mpr hxy)
      have hadj : P.undirectedGraph.Adj x y := (P.undirectedGraph_adj x y).mpr ⟨hne, Or.inl hxy⟩
      have hlt := hmax y hadj
      have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hxy
      rcases P.tilingFlow_mem_values k Q hxy with hval | hval
      · exact hval
      · dsimp only at hval; omega
    · have hne : w ≠ x :=
        (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj w x).mpr hwx)
      have hadj : P.undirectedGraph.Adj x w :=
        (P.undirectedGraph_adj x w).mpr ⟨hne.symm, Or.inr hwx⟩
      have hlt := hmax w hadj
      have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hwx
      obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp hwx
      have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
      rcases P.tilingFlow_mem_values k Q hwx with hval | hval
      · dsimp only at hval; omega
      · exact hval
  · rintro ⟨hout, hin⟩ y hadj
    rcases ((P.undirectedGraph_adj x y).mp hadj).2 with hxy | hyx
    · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hxy
      have hval := hout y hxy
      obtain ⟨c, hc, _⟩ := (P.mem_edges_iff).mp hxy
      have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
      omega
    · have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q hyx
      have hval := hin y hyx
      omega

/-- Constructing a tiling from a candidate height function `φ : P.vertices → ℤ` whose edge
differences lie in `{1 - k, 1}`, equal `1` on `∂P`, and satisfy `φ(ν) = 0`. -/
noncomputable def tilingOfHeightFn (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (φ : P.vertices → ℤ)
    (hb : ∀ (u v : P.vertices), (u.1, v.1) ∈ P.boundary → φ v - φ u = 1)
    (hedge : ∀ (u v : P.vertices), (u.1, v.1) ∈ P.edges →
      φ v - φ u = 1 - (k : ℤ) ∨ φ v - φ u = 1) : P.Tiling :=
  let C : V → V → ℤ := fun u v ↦
    if huv : (u, v) ∈ P.edges then
      φ ⟨v, P.snd_mem_vertices_of_mem_edges huv⟩ - φ ⟨u, P.fst_mem_vertices_of_mem_edges huv⟩
    else 0
  let VT : P.ValidTension k :=
    { toFun := C
      isTension := P.isTension_of_potential hD C φ fun u v huv ↦ by
        simp only [C, huv, ↓reduceDIte]
      boundary_eq_one := fun e he ↦ by
        have heP : e ∈ P.edges := P.boundary_subset_edges he
        simp only [C, heP, ↓reduceDIte]
        exact hb ⟨e.1, P.fst_mem_vertices_of_mem_edges heP⟩
          ⟨e.2, P.snd_mem_vertices_of_mem_edges heP⟩ he
      edge_values := fun e he ↦ by
        simp only [C, he, ↓reduceDIte]
        exact hedge ⟨e.1, P.fst_mem_vertices_of_mem_edges he⟩
          ⟨e.2, P.snd_mem_vertices_of_mem_edges he⟩ he
      outside_eq_zero := fun u v h ↦ by simp only [C, h, ↓reduceDIte] }
  (P.tilingEquivValidTension hD hk hC hu).symm VT

/-- The height function of `tilingOfHeightFn` recovers `φ` whenever `φ(ν) = 0`. -/
theorem heightFn_tilingOfHeightFn (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (φ : P.vertices → ℤ)
    (hroot : φ (P.boundaryToVertex ν) = 0)
    (hb : ∀ (u v : P.vertices), (u.1, v.1) ∈ P.boundary → φ v - φ u = 1)
    (hedge : ∀ (u v : P.vertices), (u.1, v.1) ∈ P.edges →
      φ v - φ u = 1 - (k : ℤ) ∨ φ v - φ u = 1) :
    P.heightFn hconn ν k (P.tilingOfHeightFn hD hk hC hu φ hb hedge) = φ := by
  have hflow : ∀ u v : P.vertices, (u.1, v.1) ∈ P.edges →
      P.tilingFlow k (P.tilingOfHeightFn hD hk hC hu φ hb hedge) u.1 v.1 = φ v - φ u := by
    intro u v huv
    let C : V → V → ℤ := fun a b ↦
      if hab : (a, b) ∈ P.edges then
        φ ⟨b, P.snd_mem_vertices_of_mem_edges hab⟩ - φ ⟨a, P.fst_mem_vertices_of_mem_edges hab⟩
      else 0
    have heq := congrArg ValidTension.toFun
      ((P.tilingEquivValidTension hD hk hC hu).apply_symm_apply
        ⟨C, P.isTension_of_potential hD C φ (fun a b hab ↦ by simp only [C, hab, ↓reduceDIte]),
          fun e he ↦ by
            have heP : e ∈ P.edges := P.boundary_subset_edges he
            simp only [C, heP, ↓reduceDIte]
            exact hb ⟨e.1, P.fst_mem_vertices_of_mem_edges heP⟩
              ⟨e.2, P.snd_mem_vertices_of_mem_edges heP⟩ he,
          fun e he ↦ by
            simp only [C, he, ↓reduceDIte]
            exact hedge ⟨e.1, P.fst_mem_vertices_of_mem_edges he⟩
              ⟨e.2, P.snd_mem_vertices_of_mem_edges he⟩ he,
          fun a b h ↦ by simp only [C, h, ↓reduceDIte]⟩)
    have hval := congrFun (congrFun heq u.1) v.1
    rw [tilingEquivValidTension_apply_toFun] at hval
    change P.tilingFlow k (P.tilingOfHeightFn hD hk hC hu φ hb hedge) u.1 v.1 = C u.1 v.1 at hval
    rw [hval]
    simp only [C, huv, ↓reduceDIte]
  exact P.potential_eq_of_gradient hD hconn ν _ φ hroot hflow

/-- The tiling obtained from `Q` by a flip around an interior local maximal vertex `x`:
decreases `φ_Q(x)` by `k` while leaving all other vertex heights unchanged
(`potential1.tex:430-463`). -/
noncomputable def flipTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices)
    (hx : P.IsFlippableVertex hconn ν k Q x) : P.Tiling :=
  P.tilingOfHeightFn hD hk hC hu
    (fun v ↦ if v = x then P.heightFn hconn ν k Q v - (k : ℤ) else P.heightFn hconn ν k Q v)
    (by
      intro u v huv
      have hu_ne : u ≠ x := fun h ↦ hx.1 (h ▸ (P.mem_boundaryVertices_iff).mpr
        ⟨(u.1, v.1), huv, Or.inl rfl⟩)
      have hv_ne : v ≠ x := fun h ↦ hx.1 (h ▸ (P.mem_boundaryVertices_iff).mpr
        ⟨(u.1, v.1), huv, Or.inr rfl⟩)
      simp only [hu_ne, hv_ne, ↓reduceIte]
      rw [P.heightFn_edge hD hk hC hu hconn ν Q (P.boundary_subset_edges huv),
        P.tilingFlow_of_mem_boundary k Q huv])
    (by
      intro u v huv
      obtain ⟨hout, hin⟩ := (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q x).mp hx.2
      have hne : u ≠ v :=
        (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj u v).mpr huv)
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := hne.symm
        simp only [↓reduceIte, hvx]
        have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
        have hval := hout v huv
        right; omega
      · by_cases hvx : v = x
        · subst hvx
          simp only [↓reduceIte, hux]
          have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
          have hval := hin u huv
          left; omega
        · simp only [hux, hvx, ↓reduceIte]
          rw [P.heightFn_edge hD hk hC hu hconn ν Q huv]
          exact P.tilingFlow_mem_values k Q huv)

/-- Flipping around `x` decreases `φ_Q(x)` by `k` and leaves all other vertex heights fixed
(`potential1.tex:459-461`). -/
theorem heightFn_flipTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices)
    (hx : P.IsFlippableVertex hconn ν k Q x) (v : P.vertices) :
    P.heightFn hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x hx) v =
      if v = x then P.heightFn hconn ν k Q v - (k : ℤ) else P.heightFn hconn ν k Q v := by
  have hne : P.boundaryToVertex ν ≠ x := fun h ↦
    hx.1 (by rw [← h, P.boundaryToVertex_val]; exact ν.2)
  have hroot : (if P.boundaryToVertex ν = x then
      P.heightFn hconn ν k Q (P.boundaryToVertex ν) - (k : ℤ)
      else P.heightFn hconn ν k Q (P.boundaryToVertex ν)) = 0 := by
    simp [hne, P.heightFn_root hD hk hC hu hconn ν Q]
  exact congrFun (P.heightFn_tilingOfHeightFn hD hk hC hu hconn ν _ hroot _ _) v

/-- Repaired edge formula for a flip around `x` (`potential1.tex:459-461`): outgoing edges of `x`
become `1`, incoming edges of `x` become `1 - k`, and all other edges of `P` are unchanged. -/
theorem tilingFlow_flipTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices)
    (hx : P.IsFlippableVertex hconn ν k Q x) {u v : P.vertices} (huv : (u.1, v.1) ∈ P.edges) :
    P.tilingFlow k (P.flipTiling hD hk hC hu hconn ν Q x hx) u.1 v.1 =
      if u = x then 1
      else if v = x then 1 - (k : ℤ)
      else P.tilingFlow k Q u.1 v.1 := by
  rw [← P.heightFn_edge hD hk hC hu hconn ν _ huv,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x hx v,
    P.heightFn_flipTiling hD hk hC hu hconn ν Q x hx u]
  obtain ⟨hout, hin⟩ := (P.isLocalMaxVertex_iff_edges hD hk hC hu hconn ν Q x).mp hx.2
  have hne : u ≠ v :=
    (P.subDigraph_isOriented hD).isLoopless.ne_of_adj ((P.subDigraph_adj u v).mpr huv)
  have hdiff := P.heightFn_edge hD hk hC hu hconn ν Q huv
  by_cases hux : u = x
  · subst hux
    have hvx : v ≠ u := hne.symm
    have hval := hout v huv
    simp only [↓reduceIte, hvx]
    omega
  · by_cases hvx : v = x
    · subst hvx
      have hval := hin u huv
      simp only [↓reduceIte, hux]
      omega
    · simp only [hux, hvx, ↓reduceIte, hdiff]

/-- The sum of vertex heights of a tiling `Q`. -/
noncomputable def heightSum (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) : ℤ :=
  ∑ v : P.vertices, P.heightFn hconn ν k Q v

/-- Definitional unfolding of `Polycell.heightSum`. -/
lemma heightSum_def (P : Polycell D) (hconn : P.IsConnected) (ν : P.boundaryVertices)
    (k : ℕ) (Q : P.Tiling) :
    P.heightSum hconn ν k Q = ∑ v : P.vertices, P.heightFn hconn ν k Q v := by rfl

/-- A flip around `x` decreases `heightSum` by `k` (`potential1.tex:514`). -/
theorem heightSum_flipTiling (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) (Q : P.Tiling) (x : P.vertices)
    (hx : P.IsFlippableVertex hconn ν k Q x) :
    P.heightSum hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x hx) =
      P.heightSum hconn ν k Q - (k : ℤ) := by
  rw [heightSum_def, heightSum_def]
  have hfun : ∀ v : P.vertices,
      P.heightFn hconn ν k (P.flipTiling hD hk hC hu hconn ν Q x hx) v =
        P.heightFn hconn ν k Q v - if v = x then (k : ℤ) else 0 := by
    intro v
    rw [P.heightFn_flipTiling hD hk hC hu hconn ν Q x hx v]
    split_ifs <;> ring
  simp_rw [hfun]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ x (fun _ ↦ (k : ℤ))]
  simp

/-! ### Flip-accessibility graphs `A_P`, `Ā_P` and partial order -/

/-- The directed flip-accessibility graph `A_P` on the tilings of `P` (`potential1.tex:472-476`):
there is a directed edge `(Q, Q')` iff `Q'` is obtained from `Q` by a flip around some interior
local maximal vertex `x`. -/
def flipGraph (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) : Digraph P.Tiling where
  Adj Q Q' := ∃ (x : P.vertices) (hx : P.IsFlippableVertex hconn ν k Q x),
    Q' = P.flipTiling hD hk hC hu hconn ν Q x hx

/-- Adjacency in `P.flipGraph`. -/
@[simp] lemma flipGraph_adj (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q Q' : P.Tiling) :
    (P.flipGraph hD hk hC hu hconn ν).Adj Q Q' ↔
      ∃ (x : P.vertices) (hx : P.IsFlippableVertex hconn ν k Q x),
        Q' = P.flipTiling hD hk hC hu hconn ν Q x hx := by rfl

/-- The undirected flip-accessibility graph `Ā_P` (`potential1.tex:477-478`). -/
abbrev undirectedFlipGraph (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) : SimpleGraph P.Tiling :=
  (P.flipGraph hD hk hC hu hconn ν).toSimpleGraphInclusive

/-- Every directed edge of `A_P` strictly decreases `heightSum` by `k` (with `3 ≤ k`). -/
theorem heightSum_lt_of_flipGraph_adj (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Q' : P.Tiling}
    (hadj : (P.flipGraph hD hk hC hu hconn ν).Adj Q Q') :
    P.heightSum hconn ν k Q' < P.heightSum hconn ν k Q := by
  obtain ⟨x, hx, rfl⟩ := hadj
  rw [P.heightSum_flipTiling hD hk hC hu hconn ν Q x hx]
  obtain ⟨c, hc, _⟩ := (P.mem_vertices_iff).mp x.2
  have h3 : 3 ≤ k := by rw [← hk.cell_length hc]; exact c.three_le_length hD
  omega

/-- The directed flip-accessibility graph `A_P` is oriented (in particular loopless and
asymmetric). -/
theorem flipGraph_isOriented (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) :
    (P.flipGraph hD hk hC hu hconn ν).IsOriented := by
  intro Q₁ Q₂ h12 h21
  have hlt1 := P.heightSum_lt_of_flipGraph_adj hD hk hC hu hconn ν h12
  have hlt2 := P.heightSum_lt_of_flipGraph_adj hD hk hC hu hconn ν h21
  omega

/-- The flip reachability relation `Q ≤ Q'` (`Q'` is obtainable from `Q` by a sequence of
directed flips, `potential1.tex:202-203, 669-671`). -/
def flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q Q' : P.Tiling) : Prop :=
  Relation.ReflTransGen (P.flipGraph hD hk hC hu hconn ν).Adj Q Q'

/-- Definitional unfolding of `Polycell.flipLe`. -/
lemma flipLe_def (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) (Q Q' : P.Tiling) :
    P.flipLe hD hk hC hu hconn ν Q Q' =
      Relation.ReflTransGen (P.flipGraph hD hk hC hu hconn ν).Adj Q Q' := by rfl

/-- Directed flip reachability decreases vertex heights pointwise. -/
theorem heightFn_le_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {Q Q' : P.Tiling}
    (hle : P.flipLe hD hk hC hu hconn ν Q Q') (v : P.vertices) :
    P.heightFn hconn ν k Q' v ≤ P.heightFn hconn ν k Q v := by
  induction hle with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    rw [P.heightFn_flipTiling hD hk hC hu hconn ν _ x hx v]
    split_ifs <;> omega

/-- Directed flip reachability preserves heights on every boundary vertex. -/
theorem heightFn_boundary_eq_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q Q' : P.Tiling}
    (hle : P.flipLe hD hk hC hu hconn ν Q Q') (b : P.boundaryVertices) :
    P.heightFn hconn ν k Q' (P.boundaryToVertex b) =
      P.heightFn hconn ν k Q (P.boundaryToVertex b) := by
  induction hle with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨x, hx, rfl⟩ := hstep
    have hne : P.boundaryToVertex b ≠ x := fun h ↦
      hx.1 (by rw [← h, P.boundaryToVertex_val]; exact b.2)
    rw [P.heightFn_flipTiling hD hk hC hu hconn ν _ x hx]
    simp only [hne, ↓reduceIte, ih]

/-- Two tilings in the same connected component of `Ā_P` have identical boundary heights. -/
theorem heightFn_boundary_eq_of_reachable (P : Polycell D) {k : ℕ} (hD : D.IsOriented)
    (hk : P.IsKRegular k) (hC : P.IsContractible) (hu : P.UniqueTileEdge)
    (hconn : P.IsConnected) (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hreach : (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂)
    (b : P.boundaryVertices) :
    P.heightFn hconn ν k Q₁ (P.boundaryToVertex b) =
      P.heightFn hconn ν k Q₂ (P.boundaryToVertex b) := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => rfl
  | @cons a b' c hadj q ih =>
    rw [← ih]
    rcases hadj.2 with h1 | h2
    · exact (P.heightFn_boundary_eq_of_flipLe hD hk hC hu hconn ν
        (Relation.ReflTransGen.single h1) b).symm
    · exact P.heightFn_boundary_eq_of_flipLe hD hk hC hu hconn ν
        (Relation.ReflTransGen.single h2) b

/-- The flip reachability relation `flipLe` is antisymmetric (hence defines a partial order on
the tilings of `P`, `potential1.tex:200-203`). -/
theorem flipLe_antisymm (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (h12 : P.flipLe hD hk hC hu hconn ν Q₁ Q₂)
    (h21 : P.flipLe hD hk hC hu hconn ν Q₂ Q₁) : Q₁ = Q₂ := by
  apply P.heightFn_injective hD hk hC hu hconn ν
  funext v
  exact le_antisymm (P.heightFn_le_of_flipLe hD hk hC hu hconn ν h21 v)
    (P.heightFn_le_of_flipLe hD hk hC hu hconn ν h12 v)

/-- The partial order induced on `P.Tiling` by the directed flip-accessibility graph `A_P`
(`potential1.tex:200-203, 669-671`). -/
@[instance_reducible]
def flipPartialOrder (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) : PartialOrder P.Tiling where
  le := P.flipLe hD hk hC hu hconn ν
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm _ _ := P.flipLe_antisymm hD hk hC hu hconn ν

/-- Directed flip reachability implies undirected reachability in `Ā_P`. -/
theorem reachable_of_flipLe (P : Polycell D) {k : ℕ} (hD : D.IsOriented) (hk : P.IsKRegular k)
    (hC : P.IsContractible) (hu : P.UniqueTileEdge) (hconn : P.IsConnected)
    (ν : P.boundaryVertices) {Q₁ Q₂ : P.Tiling}
    (hle : P.flipLe hD hk hC hu hconn ν Q₁ Q₂) :
    (P.undirectedFlipGraph hD hk hC hu hconn ν).Reachable Q₁ Q₂ := by
  rw [flipLe_def] at hle
  induction hle with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail a b _ hadj ih =>
    have hne : a ≠ b :=
      (P.flipGraph_isOriented hD hk hC hu hconn ν).isLoopless.ne_of_adj hadj
    exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, Or.inl hadj⟩)

end Polycell

end

end Papers.arxiv_2101_08347
