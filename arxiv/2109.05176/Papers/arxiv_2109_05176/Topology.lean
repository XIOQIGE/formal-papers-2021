module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esam Nsour, Mohammad Fasha, "Implementing
   Parallel Quick Sort Algorithm on OTIS Hyper Hexa-Cell (OHHC) Interconnection Network",
   arXiv:2109.05176, https://arxiv.org/abs/2109.05176. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.InformationTheory.Hamming
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hyper Hexa-Cell (HHC) and OTIS Hyper Hexa-Cell (OHHC) Interconnection Topologies

Formalization of Sections 1.3–1.5, Table 1.1, and the diameter component of Section 4.5
(Theorem 6) of Esam Nsour and Mohammad Fasha, *"Implementing Parallel Quick Sort Algorithm on
OTIS Hyper Hexa-Cell (OHHC) Interconnection Network"* (`arXiv:2109.05176`, `paper.md:121-174`,
`360-365`).

## Main definitions

* `Papers.arxiv_2109_05176.qCube`: the $n$-dimensional binary hypercube graph $Q_n$ on
  `Fin n → Bool` with adjacency defined via Mathlib's `hammingDist x y = 1`.
* `Papers.arxiv_2109_05176.hhc1Graph`: the 1-dimensional Hyper Hexa-Cell graph on `Fin 6`
  consisting of two triangles `{0, 1, 2}` and `{3, 4, 5}` joined by facing edges `0–5`, `1–3`,
  `2–4` (matching Figure 1.1 and the inner-HHC links in Figure 3.1).
* `Papers.arxiv_2109_05176.hhcGraph`: the $d_h$-dimensional Hyper Hexa-Cell
  `qCube (dh - 1) □ hhc1Graph` using `Mathlib.Combinatorics.SimpleGraph.Prod`.
* `Papers.arxiv_2109_05176.otisGraph`: the Optical Transpose Interconnection System (OTIS)
  graph over an arbitrary factor graph `G`.
* `Papers.arxiv_2109_05176.ohhcGraph`, `fullOHHCGraph`, `halfOHHCGraph`: the general $G$-group,
  full ($G = P_{\mathrm{grp}}$), and half ($G = P_{\mathrm{grp}} / 2$) OHHC networks.
* `Papers.arxiv_2109_05176.bitsEquivFin`, `hhcVertexEquiv`: canonical binary/linear indexing of
  hypercube and HHC vertices matching Figures 3.2–3.3.

## Main results

* `hhc1GraphIsoBoxProd`: `hhc1Graph ≃g (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3))`.
* `diam_hhcGraph`: for $d_h \ge 1$, the diameter of the $d_h$-dimensional HHC is $d_h + 1$.
* `ediam_otisGraph`, `diam_otisGraph`: for any finite connected nontrivial graph `G`,
  `(otisGraph G).diam = 2 * G.diam + 1`.
* `diam_fullOHHCGraph`: for $d_h \ge 1$, `(fullOHHCGraph dh).diam = 2 * dh + 3`.
* `ediam_ohhcGraph_le`: for $d_h \ge 1$ and $G \le 6 \cdot 2^{d_h - 1}$,
  `(ohhcGraph dh G hG).ediam ≤ 2 * dh + 3`.
* `fullOHHC_processor_count`, `halfOHHC_processor_count`, `table_1_1_counts`: exact group and
  processor counts verifying all entries of Table 1.1 (`paper.md:148-158`).
-/

public section

namespace Papers.arxiv_2109_05176

open SimpleGraph

/-! ### Section 1.4: One-dimensional Hyper Hexa-Cell (HHC) -/

/-- Facing-node involution between the two triangles `{0, 1, 2}` and `{3, 4, 5}` of a
1-dimensional HHC: `0 ↔ 5`, `1 ↔ 3`, `2 ↔ 4` (matching Figures 1.1 and 3.1). -/
@[expose] def hhc1Opp : Fin 6 → Fin 6
  | 0 => 5
  | 1 => 3
  | 2 => 4
  | 3 => 1
  | 4 => 2
  | 5 => 0

/-- `hhc1Opp` is an involution on `Fin 6`. -/
@[simp] theorem hhc1Opp_hhc1Opp (v : Fin 6) : hhc1Opp (hhc1Opp v) = v := by
  fin_cases v <;> rfl

/-- No node in `Fin 6` is its own facing node under `hhc1Opp`. -/
theorem hhc1Opp_ne_self (v : Fin 6) : hhc1Opp v ≠ v := by
  fin_cases v <;> decide

/-- The 1-dimensional Hyper Hexa-Cell (HHC) interconnection graph (`paper.md:125-126`, Figure 1.1):
two fully connected triangles `{0, 1, 2}` and `{3, 4, 5}` with facing cross-edges `0–5`, `1–3`,
`2–4`. -/
@[expose] def hhc1Graph : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨
    (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v) ∨
    v = hhc1Opp u
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv, hne⟩ | rfl
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr (Or.inl ⟨hv, hu, hne.symm⟩)
    · exact Or.inr (Or.inr (hhc1Opp_hhc1Opp u).symm)⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ | heq
    · exact hne rfl
    · exact hne rfl
    · exact hhc1Opp_ne_self u heq.symm⟩

/-- Computable decidable adjacency for `hhc1Graph`. -/
instance instDecidableRelHhc1GraphAdj : DecidableRel hhc1Graph.Adj := fun u v ↦ by
  unfold hhc1Graph
  exact inferInstance

private def hhc1ToPrism : Fin 6 → Fin 2 × Fin 3
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (1, 0)

private def prismToHhc1 : Fin 2 × Fin 3 → Fin 6
  | (0, 0) => 0
  | (0, 1) => 1
  | (0, 2) => 2
  | (1, 0) => 5
  | (1, 1) => 3
  | (1, 2) => 4

/-- `hhc1Graph` is isomorphic to the triangular prism $K_2 \square K_3$. -/
def hhc1GraphIsoBoxProd :
    hhc1Graph ≃g (⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 3)) where
  toFun := hhc1ToPrism
  invFun := prismToHhc1
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, boxProd_adj, top_adj, hhc1Graph]
    fin_cases u <;> fin_cases v <;> decide

/-- `hhc1Graph` is connected. -/
theorem hhc1Graph_connected : hhc1Graph.Connected :=
  hhc1GraphIsoBoxProd.symm.connected_iff.mp (connected_top.boxProd connected_top)

/-- `hhc1Graph` is 3-regular. -/
theorem hhc1Graph_isRegularOfDegree : hhc1Graph.IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  fin_cases v
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 0 = {1, 2, 5} by
      ext x; fin_cases x <;> decide)).trans (by decide)
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 1 = {0, 2, 3} by
      ext x; fin_cases x <;> decide)).trans (by decide)
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 2 = {0, 1, 4} by
      ext x; fin_cases x <;> decide)).trans (by decide)
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 3 = {1, 4, 5} by
      ext x; fin_cases x <;> decide)).trans (by decide)
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 4 = {2, 3, 5} by
      ext x; fin_cases x <;> decide)).trans (by decide)
  · exact (congrArg Finset.card (show hhc1Graph.neighborFinset 5 = {0, 3, 4} by
      ext x; fin_cases x <;> decide)).trans (by decide)

/-- `hhc1Graph` has exactly 9 edges (two triangles plus three facing links). -/
theorem card_edgeFinset_hhc1Graph : hhc1Graph.edgeFinset.card = 9 := by
  have h := hhc1Graph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 6, hhc1Graph.degree v = 18 := by
    simp [show ∀ v, hhc1Graph.degree v = 3 from hhc1Graph_isRegularOfDegree]
  omega

/-- Helper: graph homomorphisms do not increase extended shortest-path distance. -/
theorem edist_hom_le {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) (u v : α) : H.edist (f u) (f v) ≤ G.edist u v := by
  rw [SimpleGraph.edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨w, rfl⟩
  exact (edist_le (w.map f)).trans_eq (by simp)

/-- Helper: graph isomorphisms preserve extended diameter. -/
theorem ediam_iso_eq {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β} (e : G ≃g H) :
    G.ediam = H.ediam := by
  apply le_antisymm
  · refine ediam_le_iff.mpr fun u v ↦ ?_
    have h1 : G.edist u v = H.edist (e u) (e v) := by
      apply le_antisymm
      · have hle := edist_hom_le e.symm.toHom (e u) (e v)
        change G.edist (e.symm (e u)) (e.symm (e v)) ≤ H.edist (e u) (e v) at hle
        rw [e.symm_apply_apply, e.symm_apply_apply] at hle
        exact hle
      · exact edist_hom_le e.toHom u v
    rw [h1]
    exact edist_le_ediam
  · refine ediam_le_iff.mpr fun u v ↦ ?_
    have h1 : H.edist u v = G.edist (e.symm u) (e.symm v) := by
      apply le_antisymm
      · have hle := edist_hom_le e.toHom (e.symm u) (e.symm v)
        change H.edist (e (e.symm u)) (e (e.symm v)) ≤ G.edist (e.symm u) (e.symm v) at hle
        rw [e.apply_symm_apply, e.apply_symm_apply] at hle
        exact hle
      · exact edist_hom_le e.symm.toHom u v
    rw [h1]
    exact edist_le_ediam

/-- The extended diameter of a Cartesian box product of finite connected graphs equals the sum of
their extended diameters. -/
theorem ediam_boxProd {α β : Type*} [Finite α] [Finite β]
    {G : SimpleGraph α} {H : SimpleGraph β} (hG : G.Connected) (hH : H.Connected) :
    (G □ H).ediam = G.ediam + H.ediam := by
  have := hG.nonempty
  have := hH.nonempty
  apply le_antisymm
  · refine ediam_le_iff.mpr fun x y ↦ ?_
    rw [edist_boxProd]
    exact add_le_add edist_le_ediam edist_le_ediam
  · obtain ⟨a₁, a₂, ha⟩ := exists_edist_eq_ediam_of_finite (G := G)
    obtain ⟨b₁, b₂, hb⟩ := exists_edist_eq_ediam_of_finite (G := H)
    calc
      G.ediam + H.ediam = G.edist a₁ a₂ + H.edist b₁ b₂ := by rw [ha, hb]
      _ = (G □ H).edist (a₁, b₁) (a₂, b₂) := (edist_boxProd (a₁, b₁) (a₂, b₂)).symm
      _ ≤ (G □ H).ediam := edist_le_ediam

/-- The extended diameter of the 1-dimensional HHC is `2`. -/
theorem ediam_hhc1Graph : hhc1Graph.ediam = 2 := by
  rw [ediam_iso_eq hhc1GraphIsoBoxProd, ediam_boxProd connected_top connected_top,
    ediam_top, ediam_top]
  rfl

/-- The diameter of the 1-dimensional HHC is `2`. -/
theorem diam_hhc1Graph : hhc1Graph.diam = 2 := by
  simp [SimpleGraph.diam, ediam_hhc1Graph]

/-! ### Binary Hypercube Graph $Q_n$ via Mathlib `hammingDist` -/

/-- The $n$-dimensional binary hypercube graph $Q_n$ on `Fin n → Bool`, where two bitstrings are
adjacent iff their Hamming distance is `1`. -/
@[expose] def qCube (n : ℕ) : SimpleGraph (Fin n → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h ↦ by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Computable decidable adjacency for `qCube n`. -/
instance instDecidableRelQCubeAdj (n : ℕ) : DecidableRel (qCube n).Adj := fun x y ↦ by
  unfold qCube
  exact inferInstance

/-- Flipping coordinate `i` yields a neighbor in `qCube n`. -/
theorem qCube_adj_update_not {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (qCube n).Adj x (Function.update x i (!x i)) := by
  change hammingDist x (Function.update x i (!x i)) = 1
  have hfilter : (Finset.univ.filter fun j ↦ x j ≠ Function.update x i (!x i) j) = {i} := by
    ext j
    by_cases hji : j = i
    · subst hji; cases hx : x j <;> simp [hx]
    · simp [hji]
  rw [hammingDist, hfilter, Finset.card_singleton]

/-- Two bitstrings are adjacent in `qCube n` iff one is obtained by flipping a single bit. -/
theorem qCube_adj_iff_exists_update_not {n : ℕ} {x y : Fin n → Bool} :
    (qCube n).Adj x y ↔ ∃ i : Fin n, y = Function.update x i (!x i) := by
  constructor
  · intro h
    change hammingDist x y = 1 at h
    rw [hammingDist, Finset.card_eq_one] at h
    obtain ⟨i, hi⟩ := h
    refine ⟨i, funext fun j ↦ ?_⟩
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k ↦ x k ≠ y k) := by rw [hi]; simp
      have hne : x j ≠ y j := (Finset.mem_filter.mp hmem).2
      cases hx : x j <;> cases hy : y j <;> simp_all
    · have hnotmem : j ∉ Finset.univ.filter (fun k ↦ x k ≠ y k) := by rw [hi]; simp [hji]
      have heq : x j = y j := by
        by_contra hne
        exact hnotmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      simp [hji, heq]
  · rintro ⟨i, rfl⟩
    exact qCube_adj_update_not x i

private theorem hammingDist_le_walk_length_qCube {n : ℕ} {x y : Fin n → Bool}
    (w : (qCube n).Walk x y) : hammingDist x y ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w' ih =>
    have h1 : hammingDist u v = 1 := hadj
    calc
      hammingDist u z ≤ hammingDist u v + hammingDist v z := hammingDist_triangle u v z
      _ ≤ 1 + w'.length := by omega
      _ = (Walk.cons hadj w').length := by simp [Nat.add_comm]

private theorem exists_walk_qCube_of_hammingDist {n : ℕ} :
    ∀ (k : ℕ) (x y : Fin n → Bool),
      hammingDist x y = k → ∃ w : (qCube n).Walk x y, w.length = k
  | 0, x, y, hk => by
    obtain rfl := hammingDist_eq_zero.mp hk
    exact ⟨.nil, rfl⟩
  | k + 1, x, y, hk => by
    have hpos : 0 < hammingDist x y := by omega
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hammingDist_pos.mp hpos)
    have hby : y i = !x i := by cases hx : x i <;> cases hy : y i <;> simp_all
    let z : Fin n → Bool := Function.update x i (!x i)
    have hadj : (qCube n).Adj x z := qCube_adj_update_not x i
    have hfilter : (Finset.univ.filter fun j ↦ z j ≠ y j) =
        (Finset.univ.filter fun j ↦ x j ≠ y j).erase i := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [z, hby]
      · simp [z, hji]
    have hi : i ∈ Finset.univ.filter fun j ↦ x j ≠ y j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
    have hcard := Finset.card_erase_add_one hi
    have hdist : hammingDist z y = k := by
      rw [hammingDist, hfilter]
      rw [hammingDist] at hk
      omega
    obtain ⟨w', hw'⟩ := exists_walk_qCube_of_hammingDist k z y hdist
    exact ⟨.cons hadj w', by simp [hw']⟩

/-- Every binary hypercube `qCube n` is connected. -/
theorem qCube_connected (n : ℕ) : (qCube n).Connected :=
  ⟨fun x y ↦ let ⟨w, _⟩ := exists_walk_qCube_of_hammingDist (hammingDist x y) x y rfl; ⟨w⟩⟩

/-- Extended shortest-path distance in `qCube n` equals `hammingDist`. -/
@[simp] theorem edist_qCube {n : ℕ} (x y : Fin n → Bool) :
    (qCube n).edist x y = hammingDist x y := by
  apply le_antisymm
  · obtain ⟨w, hw⟩ := exists_walk_qCube_of_hammingDist (hammingDist x y) x y rfl
    exact (edist_le w).trans_eq (by simp [hw])
  · rw [SimpleGraph.edist_eq_sInf]
    refine le_sInf ?_
    rintro _ ⟨w, rfl⟩
    exact Nat.cast_le.mpr (hammingDist_le_walk_length_qCube w)

/-- Every vertex in `qCube n` has degree `n`. -/
@[simp] theorem degree_qCube {n : ℕ} (x : Fin n → Bool) : (qCube n).degree x = n := by
  have hpart : (qCube n).neighborFinset x =
      Finset.univ.image (fun i : Fin n ↦ Function.update x i (!x i)) := by
    ext y
    simp only [mem_neighborFinset, qCube_adj_iff_exists_update_not, Finset.mem_image,
      Finset.mem_univ, true_and, eq_comm]
  rw [← card_neighborFinset_eq_degree, hpart, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne
    have hval := congrFun hij i
    simp only [Function.update_self, Function.update_of_ne hne] at hval
    cases hx : x i <;> simp_all

/-- The extended diameter of the $n$-dimensional hypercube graph `qCube n` is `n`. -/
theorem ediam_qCube (n : ℕ) : (qCube n).ediam = n := by
  apply le_antisymm
  · refine ediam_le_iff.mpr fun x y ↦ ?_
    rw [edist_qCube]
    have hle : hammingDist x y ≤ n :=
      (hammingDist_le_card_fintype (x := x) (y := y)).trans_eq (Fintype.card_fin n)
    exact_mod_cast hle
  · let x : Fin n → Bool := fun _ ↦ false
    let y : Fin n → Bool := fun _ ↦ true
    have hdist : hammingDist x y = n := by
      simp [hammingDist, x, y]
    calc
      (n : ℕ∞) = (qCube n).edist x y := by rw [edist_qCube, hdist]
      _ ≤ (qCube n).ediam := edist_le_ediam

/-! ### Section 1.4: $d_h$-dimensional Hyper Hexa-Cell (HHC) -/

/-- Vertex type of a $d_h$-dimensional Hyper Hexa-Cell: a `(dh - 1)`-bit hypercube coordinate
paired with an inner 1-D HHC vertex in `Fin 6`. -/
public abbrev HHCVertex (dh : ℕ) : Type := (Fin (dh - 1) → Bool) × Fin 6

/-- The $d_h$-dimensional Hyper Hexa-Cell graph (`paper.md:126`, Figure 1.2):
the Cartesian box product of the $(d_h - 1)$-dimensional hypercube `qCube (dh - 1)` with the
1-dimensional HHC `hhc1Graph`. -/
@[expose] def hhcGraph (dh : ℕ) : SimpleGraph (HHCVertex dh) :=
  qCube (dh - 1) □ hhc1Graph

/-- Computable decidable adjacency for `hhcGraph dh`. -/
instance instDecidableRelHhcGraphAdj (dh : ℕ) : DecidableRel (hhcGraph dh).Adj := fun x y ↦ by
  unfold hhcGraph boxProd
  exact inferInstance

/-- A $d_h$-dimensional HHC has exactly $6 \cdot 2^{d_h - 1}$ processors (`paper.md:144-158`). -/
theorem card_hhcVertex (dh : ℕ) : Fintype.card (HHCVertex dh) = 6 * 2 ^ (dh - 1) := by
  simp [HHCVertex, Fintype.card_prod, Fintype.card_pi, mul_comm]

/-- Every $d_h$-dimensional HHC graph is connected. -/
theorem hhcGraph_connected (dh : ℕ) : (hhcGraph dh).Connected :=
  (qCube_connected (dh - 1)).boxProd hhc1Graph_connected

/-- Every vertex of the $d_h$-dimensional HHC ($d_h \ge 1$) has degree $d_h + 2$. -/
theorem hhcGraph_isRegularOfDegree {dh : ℕ} (hdh : 1 ≤ dh) :
    (hhcGraph dh).IsRegularOfDegree (dh + 2) := by
  intro x
  unfold hhcGraph
  rw [degree_boxProd, degree_qCube, hhc1Graph_isRegularOfDegree x.2]
  omega

/-- For $d_h \ge 1$, the extended diameter of the $d_h$-dimensional HHC is $d_h + 1$. -/
theorem ediam_hhcGraph {dh : ℕ} (hdh : 1 ≤ dh) : (hhcGraph dh).ediam = ↑(dh + 1) := by
  unfold hhcGraph
  rw [ediam_boxProd (qCube_connected (dh - 1)) hhc1Graph_connected,
    ediam_qCube, ediam_hhc1Graph]
  have hcast : ((dh - 1 : ℕ) : ℕ∞) + (2 : ℕ∞) = ((dh - 1 + 2 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast]
  congr 1
  omega

/-- For $d_h \ge 1$, the diameter of the $d_h$-dimensional HHC is $d_h + 1$. -/
theorem diam_hhcGraph {dh : ℕ} (hdh : 1 ≤ dh) : (hhcGraph dh).diam = dh + 1 := by
  simp [SimpleGraph.diam, ediam_hhcGraph hdh]

/-! ### Canonical Binary and Linear Indexing of HHC Vertices -/

/-- Little-endian natural number value of a `k`-bit Boolean vector. -/
@[expose] def bitsToNat : {k : ℕ} → (Fin k → Bool) → ℕ
  | 0, _ => 0
  | k + 1, b =>
    bitsToNat (fun i : Fin k ↦ b i.castSucc) + if b (Fin.last k) then 2 ^ k else 0

/-- Bitwise representation of a natural number as a `k`-bit Boolean vector. -/
@[expose] def natToBits (k : ℕ) (n : ℕ) : Fin k → Bool :=
  fun i ↦ n.testBit i.val

/-- Upper bound `bitsToNat b < 2 ^ k` for any `k`-bit Boolean vector. -/
theorem bitsToNat_lt : ∀ (k : ℕ) (b : Fin k → Bool), bitsToNat b < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, b => by
    have ih := bitsToNat_lt k (fun i : Fin k ↦ b i.castSucc)
    simp only [bitsToNat]
    split_ifs <;> ring_nf <;> omega

private theorem testBit_add_two_pow_of_lt {a k j : ℕ} (ha : a < 2 ^ k) :
    (a + 2 ^ k).testBit j = if j = k then true else a.testBit j := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjk : j = k
  · subst hjk
    have hdiv : (a + 2 ^ j) / 2 ^ j = 1 := by
      rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ha]
    simp [hdiv]
  · simp only [hjk, ↓reduceIte]
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        have hk : k = j + (1 + (k - j - 1)) := by omega
        conv_lhs => rw [hk]
        rw [Nat.pow_add, Nat.pow_add, pow_one]
      have hdiv : (a + 2 ^ k) / 2 ^ j = a / 2 ^ j + 2 * 2 ^ (k - j - 1) := by
        rw [hpow, Nat.add_mul_div_left _ _ (by positivity)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hlt_sum : a + 2 ^ k < 2 ^ j := by
        have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hlt_a : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt hlt_sum, Nat.div_eq_of_lt hlt_a]

private theorem testBit_bitsToNat_aux :
    ∀ (k : ℕ) (b : Fin k → Bool) (j : ℕ),
      (bitsToNat b).testBit j = if h : j < k then b ⟨j, h⟩ else false
  | 0, _, j => by simp [bitsToNat]
  | k + 1, b, j => by
    have ih := testBit_bitsToNat_aux k (fun i : Fin k ↦ b i.castSucc) j
    have hlt := bitsToNat_lt k (fun i : Fin k ↦ b i.castSucc)
    simp only [bitsToNat]
    cases hlast : b (Fin.last k)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hj : j < k
      · have hj' : j < k + 1 := by omega
        simp [hj, hj']
      · by_cases hjeq : j = k
        · subst hjeq
          simp only [lt_self_iff_false, ↓reduceDIte, lt_add_iff_pos_right, zero_lt_one]
          exact hlast.symm
        · have hj' : ¬ j < k + 1 := by omega
          simp [hj, hj']
    · simp only [↓reduceIte, testBit_add_two_pow_of_lt hlt]
      by_cases hjeq : j = k
      · subst hjeq
        simp only [↓reduceIte, lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte]
        exact hlast.symm
      · simp only [hjeq, ↓reduceIte, ih]
        by_cases hj : j < k
        · have hj' : j < k + 1 := by omega
          simp [hj, hj']
        · have hj' : ¬ j < k + 1 := by omega
          simp [hj, hj']

/-- Reading back bit `i` of `bitsToNat b` recovers `b i`. -/
@[simp] theorem testBit_bitsToNat {k : ℕ} (b : Fin k → Bool) (i : Fin k) :
    (bitsToNat b).testBit i.val = b i := by
  rw [testBit_bitsToNat_aux]
  simp [i.isLt]

/-- Reconstructing `n < 2 ^ k` from its `k` bits recovers `n`. -/
theorem bitsToNat_natToBits {k n : ℕ} (hn : n < 2 ^ k) :
    bitsToNat (natToBits k n) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsToNat_aux]
  by_cases hj : j < k
  · simp [hj, natToBits]
  · simp only [hj, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega)
      (by omega)))).symm

/-- `bitsToNat` of the all-false vector is `0`. -/
@[simp] theorem bitsToNat_allFalse : ∀ (k : ℕ), bitsToNat (fun _ : Fin k ↦ false) = 0
  | 0 => rfl
  | k + 1 => by simp [bitsToNat, bitsToNat_allFalse k]

/-- `bitsToNat b = 0` iff every coordinate of `b` is `false`. -/
theorem bitsToNat_eq_zero_iff {k : ℕ} {b : Fin k → Bool} :
    bitsToNat b = 0 ↔ ∀ i, b i = false := by
  constructor
  · intro h i
    have ht := testBit_bitsToNat b i
    rw [h] at ht
    simpa using ht.symm
  · intro h
    have hfun : b = fun _ ↦ false := funext h
    rw [hfun, bitsToNat_allFalse]

/-- Clearing a `true` bit at coordinate `r` subtracts `2 ^ r.val` from `bitsToNat b`
(matching Figure 3.2, `paper.md:242`). -/
theorem bitsToNat_update_false {k : ℕ} (b : Fin k → Bool) {r : Fin k} (hr : b r = true) :
    bitsToNat (Function.update b r false) + 2 ^ r.val = bitsToNat b := by
  induction k with
  | zero => exact r.elim0
  | succ k ih =>
    simp only [bitsToNat]
    refine Fin.lastCases ?_ ?_ r hr
    · intro hlast
      have hupd : (fun i : Fin k ↦ Function.update b (Fin.last k) false i.castSucc) =
          (fun i : Fin k ↦ b i.castSucc) := by
        funext i
        exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
      rw [hupd]
      simp [hlast]
    · intro i hi
      have hlast : Function.update b i.castSucc false (Fin.last k) = b (Fin.last k) :=
        Function.update_of_ne (Fin.castSucc_ne_last i).symm _ _
      have hupd : (fun j : Fin k ↦ Function.update b i.castSucc false j.castSucc) =
          Function.update (fun j : Fin k ↦ b j.castSucc) i false := by
        funext j
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h ↦ hji (Fin.castSucc_injective k h)
          simp [hji, hne]
      have hrec := ih (fun j : Fin k ↦ b j.castSucc) hi
      rw [hlast, hupd]
      simp only [Fin.val_castSucc]
      omega

/-- Canonical equivalence `(Fin k → Bool) ≃ Fin (2 ^ k)` via little-endian binary encoding. -/
@[expose] def bitsEquivFin (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun b := ⟨bitsToNat b, bitsToNat_lt k b⟩
  invFun n := natToBits k n.val
  left_inv b := by
    funext i
    exact testBit_bitsToNat b i
  right_inv n := Fin.ext (bitsToNat_natToBits n.isLt)

/-- Evaluation of `bitsEquivFin` at a bit vector. -/
@[simp] theorem bitsEquivFin_val {k : ℕ} (b : Fin k → Bool) :
    (bitsEquivFin k b).val = bitsToNat b := rfl

/-- Evaluation of `(bitsEquivFin k).symm` at a `Fin (2 ^ k)` index. -/
@[simp] theorem bitsEquivFin_symm_apply {k : ℕ} (n : Fin (2 ^ k)) :
    (bitsEquivFin k).symm n = natToBits k n.val := rfl

/-- Canonical linear indexing `HHCVertex dh ≃ Fin (6 * 2 ^ (dh - 1))` matching Figure 3.3
(`HHCGroupId = idx / 6`, `HHCNodeId = idx % 6`, `paper.md:255-258`). -/
@[expose] def hhcVertexEquiv (dh : ℕ) : HHCVertex dh ≃ Fin (6 * 2 ^ (dh - 1)) where
  toFun v := ⟨6 * (bitsEquivFin (dh - 1) v.1).val + v.2.val, by
    have h1 := (bitsEquivFin (dh - 1) v.1).isLt
    have h2 := v.2.isLt
    omega⟩
  invFun n :=
    ((bitsEquivFin (dh - 1)).symm ⟨n.val / 6, by omega⟩, ⟨n.val % 6, Nat.mod_lt _ (by omega)⟩)
  left_inv v := by
    rcases v with ⟨hc, u⟩
    apply Prod.ext
    · have hu := u.isLt
      have hdiv : (6 * bitsToNat hc + u.val) / 6 = bitsToNat hc := by omega
      change natToBits (dh - 1) ((6 * bitsToNat hc + u.val) / 6) = hc
      rw [hdiv]
      funext i
      exact testBit_bitsToNat hc i
    · apply Fin.ext
      have hu := u.isLt
      change (6 * bitsToNat hc + u.val) % 6 = u.val
      omega
  right_inv n := by
    apply Fin.ext
    change 6 * bitsToNat (natToBits (dh - 1) (n.val / 6)) + n.val % 6 = n.val
    rw [bitsToNat_natToBits (by omega : n.val / 6 < 2 ^ (dh - 1))]
    omega

/-- The linear index of `(hc, u)` is `6 * bitsToNat hc + u.val`. -/
@[simp] theorem hhcVertexEquiv_val (dh : ℕ) (v : HHCVertex dh) :
    (hhcVertexEquiv dh v).val = 6 * bitsToNat v.1 + v.2.val := rfl

/-- The linear index of the head node `(allFalse, 0)` is `0`. -/
theorem hhcVertexEquiv_zero (dh : ℕ) :
    (hhcVertexEquiv dh (fun _ ↦ false, 0)).val = 0 := by
  simp [hhcVertexEquiv_val]

/-- The inverse of `hhcVertexEquiv` at `0` is the head node `(allFalse, 0)`. -/
theorem hhcVertexEquiv_symm_zero (dh : ℕ) :
    (hhcVertexEquiv dh).symm ⟨0, by positivity⟩ = (fun _ ↦ false, 0) := by
  apply (hhcVertexEquiv dh).injective
  apply Fin.ext
  simp

/-! ### Section 1.5: General OTIS Graph and Exact Diameter Theorem -/

/-- The Optical Transpose Interconnection System (OTIS) graph over a factor graph `G`:
vertices are pairs `(g, p)` of group index `g` and intra-group processor index `p`, with
electronic edges `(g, p) ~ (g, p')` whenever `G.Adj p p'` and optical transpose edges
`(g, p) ~ (p, g)` whenever `g ≠ p` (`paper.md:130-145`). -/
@[expose] def otisGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × V) where
  Adj u v := (u.1 = v.1 ∧ G.Adj u.2 v.2) ∨ (u.1 ≠ u.2 ∧ v = (u.2, u.1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hg, hp⟩ | ⟨hne, rfl⟩
    · exact Or.inl ⟨hg.symm, hp.symm⟩
    · exact Or.inr ⟨hne.symm, rfl⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hp⟩ | ⟨hne, heq⟩
    · exact G.loopless.irrefl u.2 hp
    · exact hne (congrArg Prod.fst heq)⟩

/-- Embedding of the factor graph `G` into group `g` of `otisGraph G` via electronic links. -/
def otisElectronicHom {V : Type*} (G : SimpleGraph V) (g : V) : G →g otisGraph G where
  toFun p := (g, p)
  map_rel' h := Or.inl ⟨rfl, h⟩

/-- Optical adjacency between `(g₁, g₂)` and `(g₂, g₁)` for distinct groups `g₁ ≠ g₂`. -/
theorem otisGraph_adj_optical {V : Type*} (G : SimpleGraph V) {g₁ g₂ : V} (hne : g₁ ≠ g₂) :
    (otisGraph G).Adj (g₁, g₂) (g₂, g₁) :=
  Or.inr ⟨hne, rfl⟩

/-- Electronic adjacency within a single OTIS group. -/
theorem otisGraph_adj_electronic {V : Type*} {G : SimpleGraph V} (g : V) {p q : V}
    (h : G.Adj p q) : (otisGraph G).Adj (g, p) (g, q) :=
  Or.inl ⟨rfl, h⟩

/-- Intra-group distance in `otisGraph G` is at most the distance in `G`. -/
theorem edist_otisGraph_same_group_le {V : Type*} (G : SimpleGraph V) (g p q : V) :
    (otisGraph G).edist (g, p) (g, q) ≤ G.edist p q :=
  edist_hom_le (otisElectronicHom G g) p q

/-- Every OTIS graph over a connected factor graph `G` is connected. -/
theorem otisGraph_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected) :
    (otisGraph G).Connected := by
  have := hG.nonempty
  refine ⟨fun u v ↦ ?_⟩
  by_cases hg : u.1 = v.1
  · obtain ⟨w⟩ := hG u.2 v.2
    have hmap : (otisGraph G).Reachable (u.1, u.2) (u.1, v.2) :=
      ⟨w.map (otisElectronicHom G u.1)⟩
    have hv : (u.1, v.2) = v := Prod.ext hg rfl
    exact hv ▸ hmap
  · obtain ⟨w₁⟩ := hG u.2 v.1
    obtain ⟨w₂⟩ := hG u.1 v.2
    have hr₁ : (otisGraph G).Reachable u (u.1, v.1) := ⟨w₁.map (otisElectronicHom G u.1)⟩
    have hr₂ : (otisGraph G).Reachable (u.1, v.1) (v.1, u.1) :=
      (otisGraph_adj_optical G hg).reachable
    have hr₃ : (otisGraph G).Reachable (v.1, u.1) v := ⟨w₂.map (otisElectronicHom G v.1)⟩
    exact hr₁.trans (hr₂.trans hr₃)

private def otisWalkCounts {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V × V}, (otisGraph G).Walk u v → ℕ × ℕ
  | _, _, .nil => (0, 0)
  | u, _, .cons (v := x) _ w =>
    let p := otisWalkCounts w
    if u.1 = x.1 then (p.1 + 1, p.2) else (p.1, p.2 + 1)

private theorem otisWalkCounts_sum {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V × V} (w : (otisGraph G).Walk u v),
      (otisWalkCounts w).1 + (otisWalkCounts w).2 = w.length
  | _, _, .nil => rfl
  | u, _, .cons (v := x) _ w => by
    have ih := otisWalkCounts_sum w
    unfold otisWalkCounts
    split_ifs <;> simp only [Walk.length_cons] <;> omega

private theorem otisWalkCounts_opt_pos {V : Type*} [DecidableEq V] {G : SimpleGraph V} :
    ∀ {u v : V × V} (w : (otisGraph G).Walk u v), u.1 ≠ v.1 → 1 ≤ (otisWalkCounts w).2
  | _, _, .nil, hne => (hne rfl).elim
  | u, v, .cons (v := x) _ w, hne => by
    unfold otisWalkCounts
    split_ifs with heq
    · have hx : x.1 ≠ v.1 := by rw [← heq]; exact hne
      exact otisWalkCounts_opt_pos w hx
    · dsimp only
      omega

private theorem otisWalkCounts_potential {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) :
    ∀ {u v : V × V} (w : (otisGraph G).Walk u v),
      G.dist r v.1 + G.dist r v.2 ≤ G.dist r u.1 + G.dist r u.2 + (otisWalkCounts w).1
  | _, _, .nil => by simp [otisWalkCounts]
  | u, v, .cons (v := x) h w => by
    have ih := otisWalkCounts_potential hG r w
    unfold otisWalkCounts
    split_ifs with heq
    · rcases h with ⟨_, hadj⟩ | ⟨hne, rfl⟩
      · have hed : G.edist r x.2 ≤ G.edist r u.2 + 1 := by
          calc
            G.edist r x.2 ≤ G.edist r u.2 + G.edist u.2 x.2 := SimpleGraph.edist_triangle
            _ ≤ G.edist r u.2 + 1 := by
              gcongr
              exact edist_le (Walk.cons hadj Walk.nil)
        have hne1 : G.edist r x.2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG r x.2)
        have hne2 : G.edist r u.2 ≠ ⊤ := edist_ne_top_iff_reachable.mpr (hG r u.2)
        have hstep : G.dist r x.2 ≤ G.dist r u.2 + 1 := by
          rw [SimpleGraph.dist, SimpleGraph.dist]
          have hcast : ((G.edist r x.2).toNat : ℕ∞) ≤ (((G.edist r u.2).toNat + 1 : ℕ) : ℕ∞) := by
            rw [ENat.natCast_toNat hne1, Nat.cast_add, ENat.natCast_toNat hne2, Nat.cast_one]
            exact hed
          exact Nat.cast_le.mp hcast
        rw [← heq] at ih
        dsimp only
        omega
      · exact (hne heq).elim
    · rcases h with ⟨hg, _⟩ | ⟨_, rfl⟩
      · exact (heq hg).elim
      · simp only [add_comm (G.dist r u.2) (G.dist r u.1)] at ih
        dsimp only
        omega

/-- **Exact OTIS diameter theorem**: for any finite connected nontrivial graph `G`,
`(otisGraph G).ediam = 2 * G.ediam + 1`. -/
theorem ediam_otisGraph {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (otisGraph G).ediam = 2 * G.ediam + 1 := by
  classical
  have := hG.nonempty
  apply le_antisymm
  · refine ediam_le_iff.mpr fun u v ↦ ?_
    by_cases hg : u.1 = v.1
    · have hu : u = (u.1, u.2) := rfl
      have hv : v = (u.1, v.2) := Prod.ext hg.symm rfl
      rw [hu, hv]
      calc
        (otisGraph G).edist (u.1, u.2) (u.1, v.2) ≤ G.edist u.2 v.2 :=
          edist_otisGraph_same_group_le G u.1 u.2 v.2
        _ ≤ G.ediam := edist_le_ediam
        _ ≤ 2 * G.ediam + 1 := by
          rw [two_mul]
          exact le_add_right le_self_add
    · calc
        (otisGraph G).edist u v
            ≤ (otisGraph G).edist u (u.1, v.1) + (otisGraph G).edist (u.1, v.1) v :=
          SimpleGraph.edist_triangle
        _ ≤ (otisGraph G).edist u (u.1, v.1) +
            ((otisGraph G).edist (u.1, v.1) (v.1, u.1) +
              (otisGraph G).edist (v.1, u.1) v) := by
          gcongr
          exact SimpleGraph.edist_triangle
        _ ≤ G.edist u.2 v.1 + (1 + G.edist u.1 v.2) := by
          gcongr
          · exact edist_otisGraph_same_group_le G u.1 u.2 v.1
          · exact edist_le (Walk.cons (otisGraph_adj_optical G hg) Walk.nil)
          · exact edist_otisGraph_same_group_le G v.1 u.1 v.2
        _ ≤ G.ediam + (1 + G.ediam) := by
          gcongr <;> exact edist_le_ediam
        _ = 2 * G.ediam + 1 := by rw [two_mul]; ac_rfl
  · obtain ⟨g₁, g₂, hmax⟩ := exists_edist_eq_ediam_of_finite (G := G)
    have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
    have hne_zero : G.ediam ≠ 0 := ediam_ne_zero
    have hgne : g₁ ≠ g₂ := by
      rintro rfl
      rw [SimpleGraph.edist_self] at hmax
      exact hne_zero hmax.symm
    have hdist_cast : (G.dist g₁ g₂ : ℕ∞) = G.ediam := by
      have hed_ne : G.edist g₁ g₂ ≠ ⊤ := hmax.symm ▸ hne_top
      rw [← hmax, SimpleGraph.dist, ENat.natCast_toNat hed_ne]
    calc
      2 * G.ediam + 1 = ((2 * G.dist g₁ g₂ + 1 : ℕ) : ℕ∞) := by
        rw [← hdist_cast]
        norm_cast
      _ ≤ (otisGraph G).edist (g₁, g₁) (g₂, g₂) := by
        rw [SimpleGraph.edist_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨w, rfl⟩
        have hpot := otisWalkCounts_potential hG g₁ w
        have hopt := otisWalkCounts_opt_pos w hgne
        have hsum := otisWalkCounts_sum w
        simp only [SimpleGraph.dist_self] at hpot
        exact Nat.cast_le.mpr (by omega : 2 * G.dist g₁ g₂ + 1 ≤ w.length)
      _ ≤ (otisGraph G).ediam := edist_le_ediam

/-- Natural-number diameter of `otisGraph G`: `(otisGraph G).diam = 2 * G.diam + 1`. -/
theorem diam_otisGraph {V : Type*} [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) : (otisGraph G).diam = 2 * G.diam + 1 := by
  have := hG.nonempty
  have hne_top : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have hcast : (G.diam : ℕ∞) = G.ediam := by
    rw [SimpleGraph.diam, ENat.natCast_toNat hne_top]
  have hed : (otisGraph G).ediam = ((2 * G.diam + 1 : ℕ) : ℕ∞) := by
    rw [ediam_otisGraph hG, ← hcast]
    norm_cast
  simp [SimpleGraph.diam, hed]

/-! ### Section 1.5 & Table 1.1: Full, Half, and General $G$-Group OHHC Networks -/

/-- The full OTIS Hyper Hexa-Cell network ($G = P_{\mathrm{grp}} = 6 \cdot 2^{d_h - 1}$,
`paper.md:144-158`, Figure 1.3). -/
@[expose] def fullOHHCGraph (dh : ℕ) : SimpleGraph (HHCVertex dh × HHCVertex dh) :=
  otisGraph (hhcGraph dh)

/-- General $G$-group OTIS Hyper Hexa-Cell network (`G ≤ 6 * 2 ^ (dh - 1)`), covering both
full OHHC ($G = 6 \cdot 2^{d_h - 1}$) and half OHHC ($G = 3 \cdot 2^{d_h - 1}$). -/
@[expose] def ohhcGraph (dh G : ℕ) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    SimpleGraph (Fin G × HHCVertex dh) where
  Adj u v :=
    (u.1 = v.1 ∧ (hhcGraph dh).Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧
      u.2 = (hhcVertexEquiv dh).symm ⟨v.1.val, lt_of_lt_of_le v.1.isLt hG⟩ ∧
      v.2 = (hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩)
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hg, hp⟩ | ⟨hne, hu, hv⟩
    · exact Or.inl ⟨hg.symm, hp.symm⟩
    · exact Or.inr ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hp⟩ | ⟨hne, _, _⟩
    · exact (hhcGraph dh).loopless.irrefl u.2 hp
    · exact hne rfl⟩

/-- The half OTIS Hyper Hexa-Cell network ($G = P_{\mathrm{grp}} / 2 = 3 \cdot 2^{d_h - 1}$,
`paper.md:144-158`, Figure 1.4). -/
@[expose] def halfOHHCGraph (dh : ℕ) :
    SimpleGraph (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) :=
  ohhcGraph dh (3 * 2 ^ (dh - 1)) (by omega)

/-- Electronic-link graph homomorphism embedding `hhcGraph dh` into group `g` of `ohhcGraph`. -/
def ohhcElectronicHom {dh G : ℕ} (hG : G ≤ 6 * 2 ^ (dh - 1)) (g : Fin G) :
    hhcGraph dh →g ohhcGraph dh G hG where
  toFun p := (g, p)
  map_rel' h := Or.inl ⟨rfl, h⟩

/-- Optical link in `ohhcGraph` between distinct groups `g₁ ≠ g₂`. -/
theorem ohhcGraph_adj_optical {dh G : ℕ} (hG : G ≤ 6 * 2 ^ (dh - 1)) {g₁ g₂ : Fin G}
    (hne : g₁ ≠ g₂) :
    (ohhcGraph dh G hG).Adj
      (g₁, (hhcVertexEquiv dh).symm ⟨g₂.val, lt_of_lt_of_le g₂.isLt hG⟩)
      (g₂, (hhcVertexEquiv dh).symm ⟨g₁.val, lt_of_lt_of_le g₁.isLt hG⟩) :=
  Or.inr ⟨hne, rfl, rfl⟩

/-- `fullOHHCGraph dh` is isomorphic to `ohhcGraph dh (6 * 2 ^ (dh - 1)) le_rfl`. -/
def fullOHHCGraphIsoOhhcGraph (dh : ℕ) :
    fullOHHCGraph dh ≃g ohhcGraph dh (6 * 2 ^ (dh - 1)) le_rfl where
  toFun u := (hhcVertexEquiv dh u.1, u.2)
  invFun v := ((hhcVertexEquiv dh).symm v.1, v.2)
  left_inv u := Prod.ext ((hhcVertexEquiv dh).symm_apply_apply u.1) rfl
  right_inv v := Prod.ext ((hhcVertexEquiv dh).apply_symm_apply v.1) rfl
  map_rel_iff' {u v} := by
    have heta : ∀ x : HHCVertex dh,
        (hhcVertexEquiv dh).symm ⟨(hhcVertexEquiv dh x).val, (hhcVertexEquiv dh x).isLt⟩ = x :=
      fun x ↦ by
        rw [Fin.eta]
        exact (hhcVertexEquiv dh).symm_apply_apply x
    simp only [Equiv.coe_fn_mk, fullOHHCGraph, otisGraph, ohhcGraph, Equiv.apply_eq_iff_eq]
    constructor
    · rintro (⟨hg, hp⟩ | ⟨hne, hu, hv⟩)
      · exact Or.inl ⟨hg, hp⟩
      · rw [heta v.1] at hu
        rw [heta u.1] at hv
        refine Or.inr ⟨fun heq ↦ hne (by rw [heq, hu]), Prod.ext hu.symm hv⟩
    · rintro (⟨hg, hp⟩ | ⟨hne, heq⟩)
      · exact Or.inl ⟨hg, hp⟩
      · have hv1 : v.1 = u.2 := congrArg Prod.fst heq
        have hv2 : v.2 = u.1 := congrArg Prod.snd heq
        refine Or.inr ⟨fun heq' ↦ hne (by rw [← hv1]; exact (hhcVertexEquiv dh).injective heq'),
          ?_, ?_⟩
        · rw [heta v.1, hv1]
        · rw [heta u.1, hv2]

/-- Every $G$-group OHHC network with $1 \le G \le 6 \cdot 2^{d_h - 1}$ is connected. -/
theorem ohhcGraph_connected {dh G : ℕ} (hG_pos : 1 ≤ G) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (ohhcGraph dh G hG).Connected := by
  have : Nonempty (Fin G) := ⟨⟨0, hG_pos⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases hg : u.1 = v.1
  · obtain ⟨w⟩ := hhcGraph_connected dh u.2 v.2
    have hr : (ohhcGraph dh G hG).Reachable (u.1, u.2) (u.1, v.2) :=
      ⟨w.map (ohhcElectronicHom hG u.1)⟩
    have hv : (u.1, v.2) = v := Prod.ext hg rfl
    exact hv ▸ hr
  · let p_v : HHCVertex dh := (hhcVertexEquiv dh).symm ⟨v.1.val, lt_of_lt_of_le v.1.isLt hG⟩
    let p_u : HHCVertex dh := (hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩
    obtain ⟨w₁⟩ := hhcGraph_connected dh u.2 p_v
    obtain ⟨w₂⟩ := hhcGraph_connected dh p_u v.2
    have hr₁ : (ohhcGraph dh G hG).Reachable u (u.1, p_v) := ⟨w₁.map (ohhcElectronicHom hG u.1)⟩
    have hr₂ : (ohhcGraph dh G hG).Reachable (u.1, p_v) (v.1, p_u) :=
      (ohhcGraph_adj_optical hG hg).reachable
    have hr₃ : (ohhcGraph dh G hG).Reachable (v.1, p_u) v := ⟨w₂.map (ohhcElectronicHom hG v.1)⟩
    exact hr₁.trans (hr₂.trans hr₃)

/-- Every full OHHC network is connected. -/
theorem fullOHHCGraph_connected (dh : ℕ) : (fullOHHCGraph dh).Connected :=
  otisGraph_connected (hhcGraph_connected dh)

/-- **Exact full OHHC diameter** (`paper.md:364`): for $d_h \ge 1$,
`(fullOHHCGraph dh).ediam = 2 * dh + 3`. -/
theorem ediam_fullOHHCGraph {dh : ℕ} (hdh : 1 ≤ dh) :
    (fullOHHCGraph dh).ediam = ↑(2 * dh + 3) := by
  unfold fullOHHCGraph
  rw [ediam_otisGraph (hhcGraph_connected dh), ediam_hhcGraph hdh]
  have hcast : 2 * ((dh + 1 : ℕ) : ℕ∞) + 1 = ((2 * (dh + 1) + 1 : ℕ) : ℕ∞) := by norm_cast
  rw [hcast]
  congr 1

/-- **Exact full OHHC diameter** in `ℕ` (`paper.md:364`): for $d_h \ge 1$,
`(fullOHHCGraph dh).diam = 2 * dh + 3`. -/
theorem diam_fullOHHCGraph {dh : ℕ} (hdh : 1 ≤ dh) :
    (fullOHHCGraph dh).diam = 2 * dh + 3 := by
  simp [SimpleGraph.diam, ediam_fullOHHCGraph hdh]

/-- **OTIS 1-optical-hop diameter upper bound** for any $G$-group OHHC (including half OHHC):
for $d_h \ge 1$ and $G \le 6 \cdot 2^{d_h - 1}$, every pair of nodes is at distance at most
$2 d_h + 3$. -/
theorem ediam_ohhcGraph_le {dh G : ℕ} (hdh : 1 ≤ dh) (hG : G ≤ 6 * 2 ^ (dh - 1)) :
    (ohhcGraph dh G hG).ediam ≤ ↑(2 * dh + 3) := by
  refine ediam_le_iff.mpr fun u v ↦ ?_
  have hdiam : (hhcGraph dh).ediam = ↑(dh + 1) := ediam_hhcGraph hdh
  by_cases hg : u.1 = v.1
  · have hu : u = (u.1, u.2) := rfl
    have hv : v = (u.1, v.2) := Prod.ext hg.symm rfl
    rw [hu, hv]
    calc
      (ohhcGraph dh G hG).edist (u.1, u.2) (u.1, v.2) ≤ (hhcGraph dh).edist u.2 v.2 :=
        edist_hom_le (ohhcElectronicHom hG u.1) u.2 v.2
      _ ≤ (hhcGraph dh).ediam := edist_le_ediam
      _ = ↑(dh + 1) := hdiam
      _ ≤ ↑(2 * dh + 3) := by exact_mod_cast (show dh + 1 ≤ 2 * dh + 3 by omega)
  · let p_v : HHCVertex dh := (hhcVertexEquiv dh).symm ⟨v.1.val, lt_of_lt_of_le v.1.isLt hG⟩
    let p_u : HHCVertex dh := (hhcVertexEquiv dh).symm ⟨u.1.val, lt_of_lt_of_le u.1.isLt hG⟩
    calc
      (ohhcGraph dh G hG).edist u v
          ≤ (ohhcGraph dh G hG).edist u (u.1, p_v) +
            (ohhcGraph dh G hG).edist (u.1, p_v) v := SimpleGraph.edist_triangle
      _ ≤ (ohhcGraph dh G hG).edist u (u.1, p_v) +
          ((ohhcGraph dh G hG).edist (u.1, p_v) (v.1, p_u) +
            (ohhcGraph dh G hG).edist (v.1, p_u) v) := by
        gcongr
        exact SimpleGraph.edist_triangle
      _ ≤ (hhcGraph dh).edist u.2 p_v + (1 + (hhcGraph dh).edist p_u v.2) := by
        gcongr
        · exact edist_hom_le (ohhcElectronicHom hG u.1) u.2 p_v
        · exact edist_le (Walk.cons (ohhcGraph_adj_optical hG hg) Walk.nil)
        · exact edist_hom_le (ohhcElectronicHom hG v.1) p_u v.2
      _ ≤ ↑(dh + 1) + (1 + ↑(dh + 1)) := by
        gcongr <;> exact hdiam ▸ edist_le_ediam
      _ = ↑(2 * dh + 3) := by
        have hcast : ((dh + 1 : ℕ) : ℕ∞) + (1 + ((dh + 1 : ℕ) : ℕ∞)) =
            (((dh + 1) + (1 + (dh + 1)) : ℕ) : ℕ∞) := by norm_cast
        rw [hcast]
        congr 1
        omega

/-- Processor count in a general $G$-group $d_h$-dimensional OHHC network. -/
theorem card_ohhc_vertices (dh G : ℕ) :
    Fintype.card (Fin G × HHCVertex dh) = G * (6 * 2 ^ (dh - 1)) := by
  rw [Fintype.card_prod, Fintype.card_fin, card_hhcVertex]

/-- **Full OHHC processor count** ($G = P_{\mathrm{grp}} = 6 \cdot 2^{d_h - 1}$,
`paper.md:144-158`): total processors equal $36 \cdot 4^{d_h - 1}$. -/
theorem fullOHHC_processor_count (dh : ℕ) :
    Fintype.card (HHCVertex dh × HHCVertex dh) = 36 * 4 ^ (dh - 1) := by
  rw [Fintype.card_prod, card_hhcVertex]
  have h4 : (4 : ℕ) ^ (dh - 1) = 2 ^ (dh - 1) * 2 ^ (dh - 1) := by
    rw [← mul_pow]; rfl
  rw [h4]
  ring

/-- **Half OHHC processor count** ($G = P_{\mathrm{grp}} / 2 = 3 \cdot 2^{d_h - 1}$,
`paper.md:144-158`): total processors equal $18 \cdot 4^{d_h - 1}$. -/
theorem halfOHHC_processor_count (dh : ℕ) :
    Fintype.card (Fin (3 * 2 ^ (dh - 1)) × HHCVertex dh) = 18 * 4 ^ (dh - 1) := by
  rw [card_ohhc_vertices]
  have h4 : (4 : ℕ) ^ (dh - 1) = 2 ^ (dh - 1) * 2 ^ (dh - 1) := by
    rw [← mul_pow]; rfl
  rw [h4]
  ring

/-- **Table 1.1 verification** (`paper.md:148-158`): exact group and processor counts for
dimensions 1 through 4 in both full ($G = P$) and half ($G = P / 2$) OHHC architectures. -/
theorem table_1_1_counts :
    (Fintype.card (HHCVertex 1) = 6 ∧
      Fintype.card (HHCVertex 1 × HHCVertex 1) = 36 ∧
      3 * 2 ^ (1 - 1) = 3 ∧
      Fintype.card (Fin (3 * 2 ^ (1 - 1)) × HHCVertex 1) = 18) ∧
    (Fintype.card (HHCVertex 2) = 12 ∧
      Fintype.card (HHCVertex 2 × HHCVertex 2) = 144 ∧
      3 * 2 ^ (2 - 1) = 6 ∧
      Fintype.card (Fin (3 * 2 ^ (2 - 1)) × HHCVertex 2) = 72) ∧
    (Fintype.card (HHCVertex 3) = 24 ∧
      Fintype.card (HHCVertex 3 × HHCVertex 3) = 576 ∧
      3 * 2 ^ (3 - 1) = 12 ∧
      Fintype.card (Fin (3 * 2 ^ (3 - 1)) × HHCVertex 3) = 288) ∧
    (Fintype.card (HHCVertex 4) = 48 ∧
      Fintype.card (HHCVertex 4 × HHCVertex 4) = 2304 ∧
      3 * 2 ^ (4 - 1) = 24 ∧
      Fintype.card (Fin (3 * 2 ^ (4 - 1)) × HHCVertex 4) = 1152) := by
  simp only [card_hhcVertex, fullOHHC_processor_count, halfOHHC_processor_count]
  norm_num

end Papers.arxiv_2109_05176
