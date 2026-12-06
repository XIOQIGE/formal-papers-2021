module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2103_13632.MixedGraphs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cactus Theorem and Cartesian Products of Mixed Graphs

This module formalizes the second half of Section 3 (`main.tex:433-451`) of Monu Kadyan and
Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency matrices of mixed graphs*
(`arXiv:2103.13632`), establishing:

- **Theorem 3.4** (`main.tex:435-441`): if a mixed graph $G^\phi$ is negative or imaginary, then
  every connected component of its underlying graph $G$ is a cactus graph.
- **Cartesian product of mixed graphs** (`main.tex:443-451`): definition of $G^\phi \square
  D^\gamma$, its Kronecker-sum Hermitian adjacency matrix identity
  $H(G^\phi \square D^\gamma) = I_{|V(G)|} \otimes H(D^\gamma) + H(G^\phi) \otimes I_{|V(D)|}$,
  and preservation of switching equivalence under Cartesian products.

## Main declarations

- `Papers.arxiv_2103_13632.MixedGraph.connectedComponent_isCactus_of_isNegative_or_isImaginary`:
  every connected component of the underlying graph of a negative or imaginary mixed graph is a
  cactus graph.
- `Papers.arxiv_2103_13632.not_exists_isNegative_or_isImaginary_completeGraph_four`: negative
  witness confirming that $K_4$ admits neither a negative nor an imaginary mixed graph.
- `Papers.arxiv_2103_13632.MixedGraph.boxProd`: Cartesian product $G^\phi \square D^\gamma$ of
  two mixed graphs.
- `Papers.arxiv_2103_13632.MixedGraph.hermitianMatrix_boxProd`: Kronecker-sum identity for
  $H(G^\phi \square D^\gamma)$.
- `Papers.arxiv_2103_13632.MixedGraph.IsSwitchingEquiv.boxProd`: Cartesian products preserve
  switching equivalence of mixed graphs.
- `Papers.arxiv_2103_13632.c3NegativeMixed`,
  `Papers.arxiv_2103_13632.c3NegativeMixed_isNegative`,
  `Papers.arxiv_2103_13632.c3ImaginaryMixed`,
  `Papers.arxiv_2103_13632.c3ImaginaryMixed_isImaginary`,
  `Papers.arxiv_2103_13632.cactus_witness_cycleGraph_three`: non-tree positive witnesses for
  Theorem 3.4 on `cycleGraph 3`.
- `Papers.arxiv_2103_13632.bowtieTwoTriangles`,
  `Papers.arxiv_2103_13632.isMaximalForest_bowtieTwoTriangles_pathGraph`,
  `Papers.arxiv_2103_13632.card_switchingClasses_bowtieTwoTriangles`: positive intended-domain
  two-private-edge witness (`Nat.card (SwitchingClasses bowtieTwoTriangles) = 16`).

## Source correspondence

- Theorem 3.4 (`main.tex:435-441`):
  `MixedGraph.connectedComponent_isCactus_of_isNegative_or_isImaginary`,
  `c3NegativeMixed_isNegative`, `c3ImaginaryMixed_isImaginary`, `cactus_witness_cycleGraph_three`,
  `not_exists_isNegative_or_isImaginary_completeGraph_four`.
- Cartesian product & Kronecker identity (`main.tex:443`):
  `MixedGraph.boxProd`, `MixedGraph.hermitianMatrix_boxProd`.
- Cartesian product switching theorem (`main.tex:445-451`):
  `MixedGraph.IsSwitchingEquiv.boxProd`.
- Theorem 3.3 positive witness (`main.tex:421-430`):
  `bowtieTwoTriangles`, `isMaximalForest_bowtieTwoTriangles_pathGraph`,
  `card_switchingClasses_bowtieTwoTriangles`.
-/

public section

namespace Papers.arxiv_2103_13632

open SimpleGraph

open Complex Matrix

section CactusTheorem

private lemma complex_ne_of_im_ne {a b : ℂ} (h : a.im ≠ b.im) : a ≠ b :=
  fun hab ↦ h (congrArg Complex.im hab)

private lemma circle_star_mul_self (z : Circle) : star (z : ℂ) * (z : ℂ) = 1 := by
  have hinv : star (z : ℂ) = ((z⁻¹ : Circle) : ℂ) := (Circle.coe_inv_eq_conj z).symm
  rw [hinv, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]

private lemma walk_map_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hφ : Function.Injective φ) {u v : V} :
    Function.Injective (SimpleGraph.Walk.map (u := u) (v := v) φ) := by
  intro p q hpq
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons _ _ => simp at hpq
  | @cons a b c hab p' ih =>
    cases q with
    | nil => simp at hpq
    | @cons _ b' _ hab' q' =>
      have hsnd : b = b' := hφ (by
        have h := congrArg SimpleGraph.Walk.snd hpq
        simpa using h)
      subst hsnd
      simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons.injEq] at hpq
      congr 1
      exact ih (eq_of_heq hpq.2)

private lemma internallyDisjoint_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) (hφ : Function.Injective φ) {x y : V} {p q : G.Walk x y}
    (hpq : p.InternallyDisjoint q) :
    (p.map φ).InternallyDisjoint (q.map φ) := by
  rw [SimpleGraph.Walk.internallyDisjoint_def] at hpq ⊢
  intro w hwp hwq
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hwp hwq
  obtain ⟨v₁, hv₁, rfl⟩ := hwp
  obtain ⟨v₂, hv₂, hv12⟩ := hwq
  have hv := hφ hv12.symm
  subst hv
  rcases hpq v₁ hv₁ hv₂ with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma iso_cycleGraph_of_isCycle_toSubgraph_eq_top {W : Type*} {H : SimpleGraph W}
    {u : W} (c : H.Walk u u) (hc : c.IsCycle) (htop : c.toSubgraph = ⊤) :
    3 ≤ c.length ∧ Nonempty (H ≃g cycleGraph c.length) := by
  let n := c.length
  have hn3 : 3 ≤ n := hc.three_le_length
  have hn0 : 0 < n := by omega
  have hneZero : NeZero n := ⟨by omega⟩
  let f : Fin n → W := fun i ↦ c.getVert i.1
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (hc.getVert_injOn' (show i.1 ≤ c.length - 1 by omega)
      (show j.1 ≤ c.length - 1 by omega) hij)
  have hf_surj : Function.Surjective f := by
    intro w
    have hw : w ∈ c.support := c.mem_verts_toSubgraph.mp (by rw [htop]; trivial)
    obtain ⟨i, hwi, hi⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact ⟨⟨i, hlt⟩, hwi⟩
    · refine ⟨⟨0, hn0⟩, ?_⟩
      simpa [f, c.getVert_length] using hwi
  have hf_succ : ∀ i : Fin n, f (i + 1) = c.getVert (i.1 + 1) := by
    intro i
    dsimp [f]
    have hmod : (i + 1 : Fin n).1 = (i.1 + 1) % n := by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]
    rw [hmod]
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt]
    · have heq : i.1 + 1 = n := by omega
      rw [heq, Nat.mod_self, SimpleGraph.Walk.getVert_zero, c.getVert_length]
  have hf_adj : ∀ i j : Fin n, H.Adj (f i) (f j) ↔ (cycleGraph n).Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hsub : c.toSubgraph.Adj (f i) (f j) := by
        rw [htop]
        exact hadj
      obtain ⟨k, hk_eq, hk_lt⟩ := (c.toSubgraph_adj_iff).mp hsub
      let k₀ : Fin n := ⟨k, hk_lt⟩
      have hk_sym : s(f k₀, f (k₀ + 1)) = s(f i, f j) := by
        simpa [f, hf_succ k₀] using hk_eq
      rcases Sym2.eq_iff.mp hk_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hki : k₀ = i := hf_inj h1
        have hk1j : k₀ + 1 = j := hf_inj h2
        rw [← hk1j, hki]
        exact TauCeti.cycleGraph_adj_add_one hn3 i
      · have hkj : k₀ = j := hf_inj h1
        have hk1i : k₀ + 1 = i := hf_inj h2
        rw [← hk1i, hkj]
        exact (TauCeti.cycleGraph_adj_add_one hn3 j).symm
    · intro hadj
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
      · rw [hf_succ i]
        exact c.adj_getVert_succ i.isLt
      · rw [hf_succ j]
        exact (c.adj_getVert_succ j.isLt).symm
  let e : cycleGraph n ≃g H :=
    { toEquiv := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
      map_rel_iff' := fun {i j} ↦ hf_adj i j }
  exact ⟨hn3, ⟨e.symm⟩⟩

private lemma exists_cycle_of_earStart_isCycle {W : Type*} {H : SimpleGraph W}
    {S : H.Subgraph} (s : H.EarStart S) (hs : s.IsCycle) :
    ∃ (u : W) (c : H.Walk u u), c.IsCycle ∧ S = c.toSubgraph := by
  cases s with
  | vertex v => exact ((SimpleGraph.EarStart.isCycle_vertex v).mp hs).elim
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

private lemma unpack_open_ear_over_cycle {W : Type*} {H : SimpleGraph W} {u₀ : W}
    {c : H.Walk u₀ u₀} {S : H.Subgraph} (hS : S = c.toSubgraph)
    (e : H.Ear S) (he : e.kind = .«open») :
    ∃ (x y : W) (R : H.Walk x y), R.IsPath ∧ x ∈ c.support ∧ y ∈ c.support ∧ x ≠ y ∧
      (∀ w ∈ R.support, w ≠ x → w ≠ y → w ∉ c.support) ∧
      (∀ ed ∈ R.edges, ed ∉ c.edges) := by
  subst hS
  cases e with
  | @«open» x y R hR hx hy hxy hint hedge =>
    refine ⟨x, y, R, hR, ?_, ?_, hxy, fun w hw hwx hwy hwmem ↦ ?_, fun ed hed hmem ↦ ?_⟩
    · exact c.mem_verts_toSubgraph.mp hx
    · exact c.mem_verts_toSubgraph.mp hy
    · exact hint w hw hwx hwy (c.mem_verts_toSubgraph.mpr hwmem)
    · exact hedge ed hed ((SimpleGraph.Walk.mem_edges_toSubgraph c).mpr hmem)
  | closed =>
    rw [SimpleGraph.Ear.kind_closed] at he
    exact SimpleGraph.EarKind.noConfusion he

private lemma exists_three_internallyDisjoint_paths_of_isVertexConnected_two_of_not_iso_cycleGraph
    {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H.IsVertexConnected 2)
    (hnot : ¬ ∃ i, 3 ≤ i ∧ Nonempty (H ≃g cycleGraph i)) :
    ∃ (x y : W) (P Q R : H.Walk x y),
      x ≠ y ∧ P.IsPath ∧ Q.IsPath ∧ R.IsPath ∧
      P.InternallyDisjoint Q ∧ Q.InternallyDisjoint R ∧ P.InternallyDisjoint R ∧
      P ≠ Q ∧ Q ≠ R ∧ P ≠ R := by
  classical
  obtain ⟨d, hd⟩ := SimpleGraph.isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hH
  obtain ⟨u₀, c, hc, hinit⟩ := exists_cycle_of_earStart_isCycle d.start hd.start_isCycle
  by_cases hlen : d.length = 0
  · have hlast : (Fin.last d.length : Fin (d.length + 1)) = 0 := Fin.ext hlen
    have htop : c.toSubgraph = ⊤ := by
      calc
        c.toSubgraph = d.subgraphAfter 0 := hinit.symm
        _ = d.subgraphAfter (Fin.last d.length) := by rw [hlast]
        _ = ⊤ := d.subgraphAfter_last
    exact (hnot ⟨c.length, iso_cycleGraph_of_isCycle_toSubgraph_eq_top c hc htop⟩).elim
  · have hpos : 0 < d.length := Nat.pos_of_ne_zero hlen
    let i₀ : Fin d.length := ⟨0, hpos⟩
    have hi₀_eq : d.subgraphAfter i₀.castSucc = c.toSubgraph := by
      change d.subgraphAfter 0 = c.toSubgraph
      exact hinit
    obtain ⟨x, y, R, hR, hx, hy, hxy, hint, hedge⟩ :=
      unpack_open_ear_over_cycle hi₀_eq (d.earAt i₀) (hd.earAt_kind_eq_open i₀)
    let c' := c.rotate x hx
    have hc' : c'.IsCycle := hc.rotate hx
    have hy' : y ∈ c'.support := (c.mem_support_rotate_iff x hx).mpr hy
    let P : H.Walk x y := c'.takeUntil y hy'
    let Q : H.Walk x y := (c'.dropUntil y hy').reverse
    have hP : P.IsPath := hc'.isPath_takeUntil hy'
    have hP_not_nil : ¬ P.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
    have hQ : Q.IsPath :=
      (SimpleGraph.Walk.IsCycle.isPath_of_append_right hP_not_nil
        ((c'.take_spec hy').symm ▸ hc')).reverse
    have hPQ : P.InternallyDisjoint Q := hc'.takeUntil_internallyDisjoint_dropUntil_reverse hy'
    have hP_sub : ∀ w ∈ P.support, w ∈ c.support := fun w hw ↦ by
      rw [← c.mem_support_rotate_iff x hx]
      change w ∈ c'.support
      rw [← c'.take_spec hy']
      exact (SimpleGraph.Walk.mem_support_append_iff P _).mpr (Or.inl hw)
    have hQ_sub : ∀ w ∈ Q.support, w ∈ c.support := fun w hw ↦ by
      rw [← c.mem_support_rotate_iff x hx]
      change w ∈ c'.support
      rw [← c'.take_spec hy']
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hw
      exact (SimpleGraph.Walk.mem_support_append_iff P _).mpr (Or.inr hw)
    have hPR : P.InternallyDisjoint R := by
      rw [SimpleGraph.Walk.internallyDisjoint_def]
      intro w hwP hwR
      by_contra hne
      push Not at hne
      exact hint w hwR hne.1 hne.2 (hP_sub w hwP)
    have hQR : Q.InternallyDisjoint R := by
      rw [SimpleGraph.Walk.internallyDisjoint_def]
      intro w hwQ hwR
      by_contra hne
      push Not at hne
      exact hint w hwR hne.1 hne.2 (hQ_sub w hwQ)
    have hPQ_ne : P ≠ Q := by
      intro heq
      have hne_edges : P.edges ≠ [] := by
        intro hnil
        have hlen0 : P.length = 0 := by
          rw [← P.length_edges, hnil]; rfl
        exact hP_not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)
      obtain ⟨ed, hed⟩ := List.exists_mem_of_ne_nil P.edges hne_edges
      have hed' : ed ∈ Q.edges := heq ▸ hed
      have hedQ : ed ∈ (c'.dropUntil y hy').edges := by
        rw [← List.mem_reverse, ← SimpleGraph.Walk.edges_reverse]
        exact hed'
      exact hc'.isTrail.disjoint_edges_takeUntil_dropUntil hy' hed hedQ
    have hR_not_nil : ¬ R.Nil := SimpleGraph.Walk.not_nil_of_ne hxy
    have hR_ne_edges : R.edges ≠ [] := by
      intro hnil
      have hlen0 : R.length = 0 := by rw [← R.length_edges, hnil]; rfl
      exact hR_not_nil (SimpleGraph.Walk.length_eq_zero_iff.mp hlen0)
    obtain ⟨edR, hedR⟩ := List.exists_mem_of_ne_nil R.edges hR_ne_edges
    have hedR_not_c' : edR ∉ c'.edges := by
      rw [(c.rotate_edges x hx).mem_iff]
      exact hedge edR hedR
    have hP_edges_sub : P.edges ⊆ c'.edges := fun ed hed ↦ by
      rw [← c'.take_spec hy', SimpleGraph.Walk.edges_append, List.mem_append]
      exact Or.inl hed
    have hQ_edges_sub : Q.edges ⊆ c'.edges := fun ed hed ↦ by
      rw [← c'.take_spec hy', SimpleGraph.Walk.edges_append, List.mem_append]
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hed
      exact Or.inr hed
    have hPR_ne : P ≠ R := fun heq ↦ hedR_not_c' (hP_edges_sub (heq.symm ▸ hedR))
    have hQR_ne : Q ≠ R := fun heq ↦ hedR_not_c' (hQ_edges_sub (heq.symm ▸ hedR))
    exact ⟨x, y, P, Q, R, hxy, hP, hQ, hR, hPQ, hQR, hPR, hPQ_ne, hQR_ne, hPR_ne⟩

private lemma not_isNegative_or_isImaginary_of_three_paths {V : Type*} {G : SimpleGraph V}
    (M : MixedGraph G) {x y : V} {P Q R : G.Walk x y}
    (hP : P.IsPath) (hQ : Q.IsPath) (hR : R.IsPath)
    (hPQ : P.InternallyDisjoint Q) (hQR : Q.InternallyDisjoint R) (hPR : P.InternallyDisjoint R)
    (hPQ_ne : P ≠ Q) (hQR_ne : Q ≠ R) (hPR_ne : P ≠ R)
    (hM : M.IsNegative ∨ M.IsImaginary) : False := by
  have hC1 : (P.append R.reverse).IsCycle := hPR.isCycle_append_reverse hP hR hPR_ne
  have hC2 : (R.append Q.reverse).IsCycle := hQR.symm.isCycle_append_reverse hR hQ hQR_ne.symm
  have hC3 : (P.append Q.reverse).IsCycle := hPQ.isCycle_append_reverse hP hQ hPQ_ne
  have hHerm := M.hermitianMatrix_isHermitian
  have hmulR : star (walkGain M.hermitianMatrix R) * walkGain M.hermitianMatrix R = 1 := by
    obtain ⟨g, hg⟩ := walkGain_mem_subgroup M.hermitianMatrix_inHermitianGainSet
      (R.mapLe M.matrixGraph_hermitianMatrix.ge)
    rw [walkGain_mapLe] at hg
    rw [← hg]
    exact circle_star_mul_self g.1
  have hprod :
      walkGain M.hermitianMatrix (P.append R.reverse) *
          walkGain M.hermitianMatrix (R.append Q.reverse) =
        walkGain M.hermitianMatrix (P.append Q.reverse) := by
    rw [walkGain_append, walkGain_append, walkGain_append,
      walkGain_reverse hHerm R, walkGain_reverse hHerm Q]
    calc
      walkGain M.hermitianMatrix P * star (walkGain M.hermitianMatrix R) *
          (walkGain M.hermitianMatrix R * star (walkGain M.hermitianMatrix Q))
        = walkGain M.hermitianMatrix P *
            (star (walkGain M.hermitianMatrix R) * walkGain M.hermitianMatrix R) *
            star (walkGain M.hermitianMatrix Q) := by ring
      _ = walkGain M.hermitianMatrix P * star (walkGain M.hermitianMatrix Q) := by
          rw [hmulR, mul_one]
  rcases hM with hneg | himag
  · have h1 := hneg x _ hC1
    have h2 := hneg x _ hC2
    have h3 := hneg x _ hC3
    rw [h1, h2, h3] at hprod
    norm_num at hprod
  · have h1 := himag x _ hC1
    have h2 := himag x _ hC2
    have h3 := himag x _ hC3
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
    all_goals
      rw [h1, h2, h3] at hprod
      simp only [Complex.I_mul_I, neg_mul, mul_neg, neg_neg] at hprod
      exact complex_ne_of_im_ne (by norm_num) hprod

/-- **Cactus theorem for negative and imaginary mixed graphs**:
if `M : MixedGraph G` on a finite simple graph `G` is negative or imaginary, then every connected
component of `G` is a cactus graph. -/
theorem MixedGraph.connectedComponent_isCactus_of_isNegative_or_isImaginary {V : Type*} [Finite V]
    {G : SimpleGraph V} (M : MixedGraph G) (hM : M.IsNegative ∨ M.IsImaginary)
    (K : G.ConnectedComponent) :
    K.toSimpleGraph.IsCactus := by
  rw [SimpleGraph.isCactus_iff]
  refine ⟨K.connected_toSimpleGraph, fun B hB ↦ ?_⟩
  by_cases hsub : B.Subsingleton
  · exact Or.inl hsub
  · by_cases hcard2 : B.ncard = 2
    · exact Or.inr (Or.inl ((SimpleGraph.isEdgeBlock_iff).mpr ⟨hB, hcard2⟩))
    · by_cases hcyc : K.toSimpleGraph.IsCycleBlock B
      · exact Or.inr (Or.inr hcyc)
      · exfalso
        obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsub
        have hfin : B.Finite := Set.toFinite B
        have h2le : 2 ≤ B.ncard := by
          classical
          exact (Set.ncard_pair hab) ▸ Set.ncard_le_ncard (Set.pair_subset ha hb) hfin
        have h3le : 3 ≤ B.ncard := by omega
        have h3enc : 3 ≤ B.encard := by
          rw [← hfin.cast_ncard_eq]
          exact_mod_cast h3le
        have h2conn : (K.toSimpleGraph.induce B).IsVertexConnected 2 :=
          hB.isVertexConnected_two h3enc
        have hnot_iso : ¬ ∃ i, 3 ≤ i ∧ Nonempty ((K.toSimpleGraph.induce B) ≃g cycleGraph i) := by
          rintro ⟨i, hi, he⟩
          exact hcyc ((SimpleGraph.isCycleBlock_iff).mpr ⟨hB, i, hi, he⟩)
        obtain ⟨x, y, P, Q, R, hxy, hP, hQ, hR, hPQ, hQR, hPR, hPQ_ne, hQR_ne, hPR_ne⟩ :=
          exists_three_internallyDisjoint_paths_of_isVertexConnected_two_of_not_iso_cycleGraph
            h2conn hnot_iso
        let φ : K.toSimpleGraph.induce B →g G :=
          K.toSimpleGraph_hom.comp (SimpleGraph.Embedding.induce B).toHom
        have hφ_inj : Function.Injective φ :=
          Subtype.val_injective.comp Subtype.val_injective
        exact not_isNegative_or_isImaginary_of_three_paths M
          (hP.map hφ_inj) (hQ.map hφ_inj) (hR.map hφ_inj)
          (internallyDisjoint_map φ hφ_inj hPQ)
          (internallyDisjoint_map φ hφ_inj hQR)
          (internallyDisjoint_map φ hφ_inj hPR)
          (fun heq ↦ hPQ_ne (walk_map_injective φ hφ_inj heq))
          (fun heq ↦ hQR_ne (walk_map_injective φ hφ_inj heq))
          (fun heq ↦ hPR_ne (walk_map_injective φ hφ_inj heq))
          hM

/-- Negative witness for the cactus theorem: `K_4` admits neither a negative nor an imaginary mixed
graph, because it is connected and not a cactus graph. -/
theorem not_exists_isNegative_or_isImaginary_completeGraph_four :
    ¬ ∃ M : MixedGraph (completeGraph (Fin 4)), M.IsNegative ∨ M.IsImaginary := by
  rintro ⟨M, hM⟩
  let K : (completeGraph (Fin 4)).ConnectedComponent :=
    (completeGraph (Fin 4)).connectedComponentMk 0
  have hcac : K.toSimpleGraph.IsCactus :=
    M.connectedComponent_isCactus_of_isNegative_or_isImaginary hM K
  have hmem : ∀ x : Fin 4, x ∈ K := fun x ↦ by
    change (completeGraph (Fin 4)).connectedComponentMk x =
      (completeGraph (Fin 4)).connectedComponentMk 0
    exact ConnectedComponent.sound (connected_top x 0)
  let e : K.toSimpleGraph ≃g completeGraph (Fin 4) :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, hmem x⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by simp [ConnectedComponent.toSimpleGraph] }
  exact not_isCactus_completeGraph_four ((e.isCactus_iff).mpr hcac)

end CactusTheorem

section CartesianProduct

variable {V W : Type*} {G : SimpleGraph V} {D : SimpleGraph W}

namespace MixedGraph

/-- The Cartesian product $G^\phi \square D^\gamma$ of two mixed graphs `M : MixedGraph G` and
`N : MixedGraph D`, with underlying simple graph `G □ D`. -/
@[expose] def boxProd (M : MixedGraph G) (N : MixedGraph D) : MixedGraph (G □ D) where
  edgeSet := {p | (p.1.1 = p.2.1 ∧ N.rel p.1.2 p.2.2) ∨ (M.rel p.1.1 p.2.1 ∧ p.1.2 = p.2.2)}
  underlying_iff' x y := by
    rw [SimpleGraph.boxProd_adj, ← M.underlying_iff x.1 y.1, ← N.underlying_iff x.2 y.2]
    constructor
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩))
      · exact Or.inr ⟨Or.inl h2, h1⟩
      · exact Or.inl ⟨Or.inl h1, h2⟩
      · exact Or.inr ⟨Or.inr h2, h1.symm⟩
      · exact Or.inl ⟨Or.inr h1, h2.symm⟩
    · rintro (⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩)
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2.symm⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2.symm, h1⟩)

theorem boxProd_def (M : MixedGraph G) (N : MixedGraph D) (x y : V × W) :
    (M.boxProd N).rel x y ↔
      (x.1 = y.1 ∧ N.rel x.2 y.2) ∨ (M.rel x.1 y.1 ∧ x.2 = y.2) := by rfl

@[simp, grind =]
theorem boxProd_rel (M : MixedGraph G) (N : MixedGraph D) (x y : V × W) :
    (M.boxProd N).rel x y ↔
      (x.1 = y.1 ∧ N.rel x.2 y.2) ∨ (M.rel x.1 y.1 ∧ x.2 = y.2) := by rfl

/-- Characterization of undirected edges in the Cartesian product `M.boxProd N`. -/
theorem boxProd_isUndirectedEdge_iff (M : MixedGraph G) (N : MixedGraph D) (x y : V × W) :
    (M.boxProd N).IsUndirectedEdge x y ↔
      (x.1 = y.1 ∧ N.IsUndirectedEdge x.2 y.2) ∨ (M.IsUndirectedEdge x.1 y.1 ∧ x.2 = y.2) := by
  simp only [isUndirectedEdge_iff, boxProd_rel]
  constructor
  · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), (⟨h3, h4⟩ | ⟨h3, h4⟩)⟩
    · exact Or.inl ⟨h1, h2, h4⟩
    · exact absurd h1 (M.ne_of_rel h3).symm
    · exact absurd h2 (N.ne_of_rel h4).symm
    · exact Or.inr ⟨⟨h1, h3⟩, h2⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨h1.symm, h3⟩⟩
    · exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h3.symm⟩⟩

/-- Characterization of directed edges in the Cartesian product `M.boxProd N`. -/
theorem boxProd_isDirectedEdge_iff (M : MixedGraph G) (N : MixedGraph D) (x y : V × W) :
    (M.boxProd N).IsDirectedEdge x y ↔
      (x.1 = y.1 ∧ N.IsDirectedEdge x.2 y.2) ∨ (M.IsDirectedEdge x.1 y.1 ∧ x.2 = y.2) := by
  simp only [isDirectedEdge_iff, boxProd_rel]
  constructor
  · rintro ⟨(⟨h1, h2⟩ | ⟨h1, h2⟩), hnot⟩
    · exact Or.inl ⟨h1, h2, fun h ↦ hnot (Or.inl ⟨h1.symm, h⟩)⟩
    · exact Or.inr ⟨⟨h1, fun h ↦ hnot (Or.inr ⟨h, h2.symm⟩)⟩, h2⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨Or.inl ⟨h1, h2⟩, ?_⟩
      rintro (⟨_, h⟩ | ⟨hm, _⟩)
      · exact h3 h
      · exact (M.ne_of_rel hm) h1.symm
    · refine ⟨Or.inr ⟨h1, h3⟩, ?_⟩
      rintro (⟨_, hn⟩ | ⟨hm, _⟩)
      · exact (N.ne_of_rel hn) h3.symm
      · exact h2 hm

/-- **Kronecker product identity for Cartesian products of mixed graphs**:
$H(G^\phi \square D^\gamma) = I_{|V|} \otimes H(D^\gamma) + H(G^\phi) \otimes I_{|W|}$. -/
theorem hermitianMatrix_boxProd [DecidableEq V] [DecidableEq W]
    (M : MixedGraph G) (N : MixedGraph D) :
    (M.boxProd N).hermitianMatrix =
      Matrix.kroneckerMap (· * ·) (1 : Matrix V V ℂ) N.hermitianMatrix +
        Matrix.kroneckerMap (· * ·) M.hermitianMatrix (1 : Matrix W W ℂ) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu; subst hv
    have hnadj : ¬ (G □ D).Adj (u₁, v₁) (u₁, v₁) := (G □ D).loopless.irrefl (u₁, v₁)
    rw [hermitianMatrix_apply_of_not_adj hnadj, N.hermitianMatrix_diag, M.hermitianMatrix_diag]
    simp
  · subst hu
    simp only [↓reduceIte, hv, one_mul, mul_zero, add_zero]
    by_cases h1 : N.rel v₁ v₂ <;> by_cases h2 : N.rel v₂ v₁
    · have hr1 : (M.boxProd N).rel (u₁, v₁) (u₁, v₂) := Or.inl ⟨rfl, h1⟩
      have hr2 : (M.boxProd N).rel (u₁, v₂) (u₁, v₁) := Or.inl ⟨rfl, h2⟩
      rw [hermitianMatrix_apply_of_both hr1 hr2, hermitianMatrix_apply_of_both h1 h2]
    · have hnot : ¬ (M.boxProd N).rel (u₁, v₂) (u₁, v₁) := by
        rintro (⟨_, h⟩ | ⟨hm, _⟩)
        · exact h2 h
        · exact M.loopless u₁ hm
      have hr1 : (M.boxProd N).rel (u₁, v₁) (u₁, v₂) := Or.inl ⟨rfl, h1⟩
      rw [hermitianMatrix_apply_of_fwd hr1 hnot, hermitianMatrix_apply_of_fwd h1 h2]
    · have hnot : ¬ (M.boxProd N).rel (u₁, v₁) (u₁, v₂) := by
        rintro (⟨_, h⟩ | ⟨hm, _⟩)
        · exact h1 h
        · exact M.loopless u₁ hm
      rw [hermitianMatrix_apply_of_bwd hnot (Or.inl ⟨rfl, h2⟩),
        hermitianMatrix_apply_of_bwd h1 h2]
    · have hnD : ¬ D.Adj v₁ v₂ := by rw [← N.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      have hnG : ¬ (G □ D).Adj (u₁, v₁) (u₁, v₂) := by
        rw [SimpleGraph.boxProd_adj]
        rintro (⟨hG, _⟩ | ⟨hD, _⟩)
        · exact G.loopless.irrefl u₁ hG
        · exact hnD hD
      rw [hermitianMatrix_apply_of_not_adj hnG, hermitianMatrix_apply_of_not_adj hnD]
  · subst hv
    simp only [hu, ↓reduceIte, zero_mul, mul_one, zero_add]
    by_cases h1 : M.rel u₁ u₂ <;> by_cases h2 : M.rel u₂ u₁
    · have hr1 : (M.boxProd N).rel (u₁, v₁) (u₂, v₁) := Or.inr ⟨h1, rfl⟩
      have hr2 : (M.boxProd N).rel (u₂, v₁) (u₁, v₁) := Or.inr ⟨h2, rfl⟩
      rw [hermitianMatrix_apply_of_both hr1 hr2, hermitianMatrix_apply_of_both h1 h2]
    · have hnot : ¬ (M.boxProd N).rel (u₂, v₁) (u₁, v₁) := by
        rintro (⟨_, hn⟩ | ⟨hm, _⟩)
        · exact N.loopless v₁ hn
        · exact h2 hm
      have hr1 : (M.boxProd N).rel (u₁, v₁) (u₂, v₁) := Or.inr ⟨h1, rfl⟩
      rw [hermitianMatrix_apply_of_fwd hr1 hnot, hermitianMatrix_apply_of_fwd h1 h2]
    · have hnot : ¬ (M.boxProd N).rel (u₁, v₁) (u₂, v₁) := by
        rintro (⟨_, hn⟩ | ⟨hm, _⟩)
        · exact N.loopless v₁ hn
        · exact h1 hm
      rw [hermitianMatrix_apply_of_bwd hnot (Or.inr ⟨h2, rfl⟩),
        hermitianMatrix_apply_of_bwd h1 h2]
    · have hnG : ¬ G.Adj u₁ u₂ := by rw [← M.underlying_iff]; exact not_or.mpr ⟨h1, h2⟩
      have hnGD : ¬ (G □ D).Adj (u₁, v₁) (u₂, v₁) := by
        rw [SimpleGraph.boxProd_adj]
        rintro (⟨hG, _⟩ | ⟨hD, _⟩)
        · exact hnG hG
        · exact D.loopless.irrefl v₁ hD
      rw [hermitianMatrix_apply_of_not_adj hnGD, hermitianMatrix_apply_of_not_adj hnG]
  · have hnGD : ¬ (G □ D).Adj (u₁, v₁) (u₂, v₂) := by
      rw [SimpleGraph.boxProd_adj]
      rintro (⟨_, hv'⟩ | ⟨_, hu'⟩)
      · exact hv hv'
      · exact hu hu'
    rw [hermitianMatrix_apply_of_not_adj hnGD]
    simp [hu, hv]

/-- Cartesian product preserves switching equivalence of mixed graphs. -/
theorem IsSwitchingEquiv.boxProd [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {M₁ M₂ : MixedGraph G} {N₁ N₂ : MixedGraph D}
    (hM : M₁.IsSwitchingEquiv M₂) (hN : N₁.IsSwitchingEquiv N₂) :
    (M₁.boxProd N₁).IsSwitchingEquiv (M₂.boxProd N₂) := by
  rw [MixedGraph.isSwitchingEquiv_iff, isSwitchingEquiv_iff_entrywise] at hM hN ⊢
  obtain ⟨θ₁, hθ₁⟩ := hM
  obtain ⟨θ₂, hθ₂⟩ := hN
  refine ⟨fun x ↦ θ₁ x.1 * θ₂ x.2, fun ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ↦ ?_⟩
  rw [hermitianMatrix_boxProd M₁ N₁, hermitianMatrix_boxProd M₂ N₂]
  simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Subgroup.coe_mul,
    Circle.coe_mul, star_mul']
  have hL :
      (star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ)) *
          ((if u₁ = u₂ then (1 : ℂ) else 0) * N₁.hermitianMatrix v₁ v₂) *
          (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ)) =
        (if u₁ = u₂ then (1 : ℂ) else 0) * N₂.hermitianMatrix v₁ v₂ := by
    by_cases hu : u₁ = u₂
    · subst hu
      simp only [↓reduceIte, one_mul]
      calc
        star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ) * N₁.hermitianMatrix v₁ v₂ *
            (((θ₁ u₁ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ))
          = (star ((θ₁ u₁ : Circle) : ℂ) * ((θ₁ u₁ : Circle) : ℂ)) *
              (star ((θ₂ v₁ : Circle) : ℂ) * N₁.hermitianMatrix v₁ v₂ *
                ((θ₂ v₂ : Circle) : ℂ)) := by ring
        _ = N₂.hermitianMatrix v₁ v₂ := by
            rw [circle_star_mul_self (θ₁ u₁).1, one_mul, hθ₂ v₁ v₂]
    · simp [hu]
  have hR :
      (star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ)) *
          (M₁.hermitianMatrix u₁ u₂ * (if v₁ = v₂ then (1 : ℂ) else 0)) *
          (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ)) =
        M₂.hermitianMatrix u₁ u₂ * (if v₁ = v₂ then (1 : ℂ) else 0) := by
    by_cases hv : v₁ = v₂
    · subst hv
      simp only [↓reduceIte, mul_one]
      calc
        star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ) * M₁.hermitianMatrix u₁ u₂ *
            (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₁ : Circle) : ℂ))
          = (star ((θ₂ v₁ : Circle) : ℂ) * ((θ₂ v₁ : Circle) : ℂ)) *
              (star ((θ₁ u₁ : Circle) : ℂ) * M₁.hermitianMatrix u₁ u₂ *
                ((θ₁ u₂ : Circle) : ℂ)) := by ring
        _ = M₂.hermitianMatrix u₁ u₂ := by
            rw [circle_star_mul_self (θ₂ v₁).1, one_mul, hθ₁ u₁ u₂]
    · simp [hv]
  calc
    (star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ)) *
        ((if u₁ = u₂ then (1 : ℂ) else 0) * N₁.hermitianMatrix v₁ v₂ +
          M₁.hermitianMatrix u₁ u₂ * (if v₁ = v₂ then (1 : ℂ) else 0)) *
        (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ))
      = (star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ)) *
          ((if u₁ = u₂ then (1 : ℂ) else 0) * N₁.hermitianMatrix v₁ v₂) *
          (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ)) +
        (star ((θ₁ u₁ : Circle) : ℂ) * star ((θ₂ v₁ : Circle) : ℂ)) *
          (M₁.hermitianMatrix u₁ u₂ * (if v₁ = v₂ then (1 : ℂ) else 0)) *
          (((θ₁ u₂ : Circle) : ℂ) * ((θ₂ v₂ : Circle) : ℂ)) := by ring
    _ = (if u₁ = u₂ then (1 : ℂ) else 0) * N₂.hermitianMatrix v₁ v₂ +
          M₂.hermitianMatrix u₁ u₂ * (if v₁ = v₂ then (1 : ℂ) else 0) := by rw [hL, hR]

end MixedGraph

end CartesianProduct

section PositiveWitnesses

/-- A negative mixed triangle on `cycleGraph 3`: edges `0 → 1` and `1 → 2` are directed, and
`{2, 0}` is undirected, giving every cycle gain `-1`. -/
@[expose] def c3NegativeMixed : MixedGraph (cycleGraph 3) where
  edgeSet := {p | (cycleGraph 3).Adj p.1 p.2 ∧ ¬ ((p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 1))}
  underlying_iff' u v := by
    rw [cycleGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

theorem c3NegativeMixed_def :
    c3NegativeMixed =
      { edgeSet := {p | (cycleGraph 3).Adj p.1 p.2 ∧ ¬ ((p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 1))}
        underlying_iff' := c3NegativeMixed.underlying_iff' } :=
  rfl

theorem c3NegativeMixed_rel (u v : Fin 3) :
    c3NegativeMixed.rel u v ↔ (cycleGraph 3).Adj u v ∧ ¬ ((u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1)) :=
  Iff.rfl

/-- An imaginary mixed triangle on `cycleGraph 3`: edge `0 → 1` is directed and edges `{1, 2}`
and `{2, 0}` are undirected, giving cycles gain `i` or `-i`. -/
@[expose] def c3ImaginaryMixed : MixedGraph (cycleGraph 3) where
  edgeSet := {p | (cycleGraph 3).Adj p.1 p.2 ∧ ¬ (p.1 = 1 ∧ p.2 = 0)}
  underlying_iff' u v := by
    rw [cycleGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

theorem c3ImaginaryMixed_def :
    c3ImaginaryMixed =
      { edgeSet := {p | (cycleGraph 3).Adj p.1 p.2 ∧ ¬ (p.1 = 1 ∧ p.2 = 0)}
        underlying_iff' := c3ImaginaryMixed.underlying_iff' } :=
  rfl

theorem c3ImaginaryMixed_rel (u v : Fin 3) :
    c3ImaginaryMixed.rel u v ↔ (cycleGraph 3).Adj u v ∧ ¬ (u = 1 ∧ v = 0) :=
  Iff.rfl

private lemma cycleGraph_three_isCycle_length_three {u : Fin 3}
    {c : (cycleGraph 3).Walk u u} (hc : c.IsCycle) : c.length = 3 := by
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hle : c.support.tail.length ≤ Fintype.card (Fin 3) :=
    hc.support_nodup.length_le_card
  have hlen : c.support.tail.length = c.length := by
    have hsup := c.length_support
    rw [List.length_tail, hsup]
    omega
  simp only [Fintype.card_fin] at hle
  omega

private lemma c3NegativeMixed_01 : c3NegativeMixed.hermitianMatrix 0 1 = Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_fwd
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ (by intro h; exact h.2 (Or.inl ⟨rfl, rfl⟩))

private lemma c3NegativeMixed_10 : c3NegativeMixed.hermitianMatrix 1 0 = -Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_bwd
    (by intro h; exact h.2 (Or.inl ⟨rfl, rfl⟩)) ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3NegativeMixed_12 : c3NegativeMixed.hermitianMatrix 1 2 = Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_fwd
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ (by intro h; exact h.2 (Or.inr ⟨rfl, rfl⟩))

private lemma c3NegativeMixed_21 : c3NegativeMixed.hermitianMatrix 2 1 = -Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_bwd
    (by intro h; exact h.2 (Or.inr ⟨rfl, rfl⟩)) ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3NegativeMixed_02 : c3NegativeMixed.hermitianMatrix 0 2 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3NegativeMixed_20 : c3NegativeMixed.hermitianMatrix 2 0 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma walkGain_three_c3NegativeMixed {u v₁ v₂ : Fin 3}
    (h01 : (cycleGraph 3).Adj u v₁) (h12 : (cycleGraph 3).Adj v₁ v₂)
    (h20 : (cycleGraph 3).Adj v₂ u) :
    c3NegativeMixed.hermitianMatrix u v₁ *
      (c3NegativeMixed.hermitianMatrix v₁ v₂ * c3NegativeMixed.hermitianMatrix v₂ u) = -1 := by
  rw [cycleGraph_adj] at h01 h12 h20
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂
  all_goals first
    | exact absurd h01 (by decide)
    | exact absurd h12 (by decide)
    | exact absurd h20 (by decide)
    | simp [c3NegativeMixed_01, c3NegativeMixed_10, c3NegativeMixed_12,
        c3NegativeMixed_21, c3NegativeMixed_02, c3NegativeMixed_20]

/-- `c3NegativeMixed` is a negative mixed graph on `cycleGraph 3`. -/
theorem c3NegativeMixed_isNegative : c3NegativeMixed.IsNegative := by
  intro u c hc
  have hlen := cycleGraph_three_isCycle_length_three hc
  rcases c with _ | ⟨h01, _ | ⟨h12, _ | ⟨h20, q⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases q with
    | cons _ _ => simp at hlen
    | nil =>
      rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one]
      exact walkGain_three_c3NegativeMixed h01 h12 h20

private lemma c3ImaginaryMixed_01 : c3ImaginaryMixed.hermitianMatrix 0 1 = Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_fwd
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ (by intro h; exact h.2 ⟨rfl, rfl⟩)

private lemma c3ImaginaryMixed_10 : c3ImaginaryMixed.hermitianMatrix 1 0 = -Complex.I :=
  MixedGraph.hermitianMatrix_apply_of_bwd
    (by intro h; exact h.2 ⟨rfl, rfl⟩) ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3ImaginaryMixed_12 : c3ImaginaryMixed.hermitianMatrix 1 2 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3ImaginaryMixed_21 : c3ImaginaryMixed.hermitianMatrix 2 1 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3ImaginaryMixed_02 : c3ImaginaryMixed.hermitianMatrix 0 2 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma c3ImaginaryMixed_20 : c3ImaginaryMixed.hermitianMatrix 2 0 = 1 :=
  MixedGraph.hermitianMatrix_apply_of_both
    ⟨by rw [cycleGraph_adj]; decide, by decide⟩ ⟨by rw [cycleGraph_adj]; decide, by decide⟩

private lemma walkGain_three_c3ImaginaryMixed {u v₁ v₂ : Fin 3}
    (h01 : (cycleGraph 3).Adj u v₁) (h12 : (cycleGraph 3).Adj v₁ v₂)
    (h20 : (cycleGraph 3).Adj v₂ u) :
    c3ImaginaryMixed.hermitianMatrix u v₁ *
      (c3ImaginaryMixed.hermitianMatrix v₁ v₂ * c3ImaginaryMixed.hermitianMatrix v₂ u) =
        Complex.I ∨
      c3ImaginaryMixed.hermitianMatrix u v₁ *
        (c3ImaginaryMixed.hermitianMatrix v₁ v₂ * c3ImaginaryMixed.hermitianMatrix v₂ u) =
          -Complex.I := by
  rw [cycleGraph_adj] at h01 h12 h20
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂
  all_goals first
    | exact absurd h01 (by decide)
    | exact absurd h12 (by decide)
    | exact absurd h20 (by decide)
    | simp [c3ImaginaryMixed_01, c3ImaginaryMixed_10, c3ImaginaryMixed_12,
        c3ImaginaryMixed_21, c3ImaginaryMixed_02, c3ImaginaryMixed_20]

/-- `c3ImaginaryMixed` is an imaginary mixed graph on `cycleGraph 3`. -/
theorem c3ImaginaryMixed_isImaginary : c3ImaginaryMixed.IsImaginary := by
  intro u c hc
  have hlen := cycleGraph_three_isCycle_length_three hc
  rcases c with _ | ⟨h01, _ | ⟨h12, _ | ⟨h20, q⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · cases q with
    | cons _ _ => simp at hlen
    | nil =>
      rw [walkGain_cons, walkGain_cons, walkGain_cons, walkGain_nil, mul_one]
      exact walkGain_three_c3ImaginaryMixed h01 h12 h20

/-- Positive non-tree witness for Theorem 3.4: `cycleGraph 3` is connected and not
acyclic, admits both a negative mixed graph `c3NegativeMixed` and an imaginary mixed graph
`c3ImaginaryMixed`, and its component is a cactus graph. -/
theorem cactus_witness_cycleGraph_three :
    (cycleGraph 3).Connected ∧
      ¬ (cycleGraph 3).IsAcyclic ∧
      c3NegativeMixed.IsNegative ∧
      c3ImaginaryMixed.IsImaginary ∧
      ((cycleGraph 3).connectedComponentMk 0).toSimpleGraph.IsCactus := by
  have h01 : (cycleGraph 3).Adj 0 1 := by rw [cycleGraph_adj]; decide
  have h12 : (cycleGraph 3).Adj 1 2 := by rw [cycleGraph_adj]; decide
  have h20 : (cycleGraph 3).Adj 2 0 := by rw [cycleGraph_adj]; decide
  let c0 : (cycleGraph 3).Walk 0 0 := Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))
  have hc0 : c0.IsCycle := by
    rw [Walk.cons_isCycle_iff, Walk.isPath_def]
    refine ⟨by simp, by simp⟩
  have hnotAcyc : ¬ (cycleGraph 3).IsAcyclic := fun h ↦ h c0 hc0
  exact ⟨connected_cycleGraph_three, hnotAcyc, c3NegativeMixed_isNegative,
    c3ImaginaryMixed_isImaginary,
    c3NegativeMixed.connectedComponent_isCactus_of_isNegative_or_isImaginary
      (Or.inl c3NegativeMixed_isNegative) ((cycleGraph 3).connectedComponentMk 0)⟩

/-- The bowtie graph on `Fin 5` formed by `pathGraph 5` together with chord edges `{0, 2}` and
`{2, 4}`, yielding two triangles sharing vertex `2`. -/
def bowtieTwoTriangles : SimpleGraph (Fin 5) where
  Adj u v :=
    (pathGraph 5).Adj u v ∨
      (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)
  symm := ⟨fun u v h ↦ by
    rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact (pathGraph 5).loopless.irrefl u h
    all_goals exact absurd h (by decide)⟩

theorem bowtieTwoTriangles_adj_iff (u v : Fin 5) :
    bowtieTwoTriangles.Adj u v ↔
      (pathGraph 5).Adj u v ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) :=
  Iff.rfl

private local instance instDecidableRelBowtieTwoTrianglesAdj :
    DecidableRel bowtieTwoTriangles.Adj := fun u v ↦
  inferInstanceAs (Decidable ((pathGraph 5).Adj u v ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2)))

/-- `pathGraph 5` is a maximal forest of `bowtieTwoTriangles`. -/
theorem isMaximalForest_bowtieTwoTriangles_pathGraph :
    IsMaximalForest bowtieTwoTriangles (pathGraph 5) := by
  have hle : pathGraph 5 ≤ bowtieTwoTriangles := fun _ _ h ↦ Or.inl h
  have hconn : (pathGraph 5).Connected := connected_pathGraph.mpr (by decide)
  refine ⟨hle, isAcyclic_pathGraph 5, ?_⟩
  ext u v
  exact ⟨fun h ↦ h.mono hle, fun _ ↦ hconn u v⟩

private lemma uniqueForestPath_bowtie_02
    (hreach : bowtieTwoTriangles.Reachable 0 2) :
    uniqueForestPath isMaximalForest_bowtieTwoTriangles_pathGraph hreach =
      Walk.cons (by decide : (pathGraph 5).Adj 0 1)
        (Walk.cons (by decide : (pathGraph 5).Adj 1 2) Walk.nil) := by
  refine (uniqueForestPath_unique isMaximalForest_bowtieTwoTriangles_pathGraph hreach ?_).symm
  rw [Walk.isPath_def]
  decide

private lemma uniqueForestPath_bowtie_20
    (hreach : bowtieTwoTriangles.Reachable 2 0) :
    uniqueForestPath isMaximalForest_bowtieTwoTriangles_pathGraph hreach =
      Walk.cons (by decide : (pathGraph 5).Adj 2 1)
        (Walk.cons (by decide : (pathGraph 5).Adj 1 0) Walk.nil) := by
  refine (uniqueForestPath_unique isMaximalForest_bowtieTwoTriangles_pathGraph hreach ?_).symm
  rw [Walk.isPath_def]
  decide

private lemma uniqueForestPath_bowtie_24
    (hreach : bowtieTwoTriangles.Reachable 2 4) :
    uniqueForestPath isMaximalForest_bowtieTwoTriangles_pathGraph hreach =
      Walk.cons (by decide : (pathGraph 5).Adj 2 3)
        (Walk.cons (by decide : (pathGraph 5).Adj 3 4) Walk.nil) := by
  refine (uniqueForestPath_unique isMaximalForest_bowtieTwoTriangles_pathGraph hreach ?_).symm
  rw [Walk.isPath_def]
  decide

private lemma uniqueForestPath_bowtie_42
    (hreach : bowtieTwoTriangles.Reachable 4 2) :
    uniqueForestPath isMaximalForest_bowtieTwoTriangles_pathGraph hreach =
      Walk.cons (by decide : (pathGraph 5).Adj 4 3)
        (Walk.cons (by decide : (pathGraph 5).Adj 3 2) Walk.nil) := by
  refine (uniqueForestPath_unique isMaximalForest_bowtieTwoTriangles_pathGraph hreach ?_).symm
  rw [Walk.isPath_def]
  decide

private lemma bowtieTwoTriangles_chord_cases {u v : Fin 5}
    (huv : bowtieTwoTriangles.Adj u v) (hnf : ¬ (pathGraph 5).Adj u v) :
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) := by
  rw [bowtieTwoTriangles_adj_iff] at huv
  exact huv.resolve_left hnf

private lemma mem_edges_fundamentalCycle_bowtie_02 {u v : Fin 5}
    (huv : bowtieTwoTriangles.Adj u v) (hnf : ¬ (pathGraph 5).Adj u v)
    (hs : s(u, v) = s((0 : Fin 5), 2)) (e : Sym2 (Fin 5)) :
    e ∈ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph huv hnf).edges ↔
      e = s(0, 2) ∨ e = s(0, 1) ∨ e = s(1, 2) := by
  rw [mem_edges_fundamentalCycleOfForest_iff]
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [uniqueForestPath_bowtie_02]
    simp
  · rw [uniqueForestPath_bowtie_20, Sym2.eq_swap]
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    have h10 : s((1 : Fin 5), 0) = s(0, 1) := Sym2.eq_swap
    have h21 : s((2 : Fin 5), 1) = s(1, 2) := Sym2.eq_swap
    rw [h10, h21]
    tauto

private lemma mem_edges_fundamentalCycle_bowtie_24 {u v : Fin 5}
    (huv : bowtieTwoTriangles.Adj u v) (hnf : ¬ (pathGraph 5).Adj u v)
    (hs : s(u, v) = s((2 : Fin 5), 4)) (e : Sym2 (Fin 5)) :
    e ∈ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph huv hnf).edges ↔
      e = s(2, 4) ∨ e = s(2, 3) ∨ e = s(3, 4) := by
  rw [mem_edges_fundamentalCycleOfForest_iff]
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [uniqueForestPath_bowtie_24]
    simp
  · rw [uniqueForestPath_bowtie_42, Sym2.eq_swap]
    simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    have h32 : s((3 : Fin 5), 2) = s(2, 3) := Sym2.eq_swap
    have h43 : s((4 : Fin 5), 3) = s(3, 4) := Sym2.eq_swap
    rw [h32, h43]
    tauto

/-- Positive intended-domain witness for `card_switchingClasses_eq_four_pow_of_two_private_edges`:
each fundamental cycle of `bowtieTwoTriangles` relative to `pathGraph 5` has two private edges,
yielding `Nat.card (SwitchingClasses bowtieTwoTriangles) = 16`. -/
theorem card_switchingClasses_bowtieTwoTriangles :
    Nat.card (SwitchingClasses bowtieTwoTriangles) = 16 := by
  have hpriv : ∀ u v (huv : bowtieTwoTriangles.Adj u v) (hnf : ¬ (pathGraph 5).Adj u v),
      ∃ e₁ e₂ : Sym2 (Fin 5), e₁ ≠ e₂ ∧
        e₁ ∈ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph
          huv hnf).edges ∧
        e₂ ∈ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph
          huv hnf).edges ∧
        ∀ u' v' (huv' : bowtieTwoTriangles.Adj u' v') (hnf' : ¬ (pathGraph 5).Adj u' v'),
          s(u', v') ≠ s(u, v) →
            e₁ ∉ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph
              huv' hnf').edges ∧
            e₂ ∉ (fundamentalCycleOfForest isMaximalForest_bowtieTwoTriangles_pathGraph
              huv' hnf').edges := by
    intro u v huv hnf
    have hch : s(u, v) = s((0 : Fin 5), 2) ∨ s(u, v) = s(2, 4) := by
      rcases bowtieTwoTriangles_chord_cases huv hnf with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inl Sym2.eq_swap
      · exact Or.inr rfl
      · exact Or.inr Sym2.eq_swap
    rcases hch with hs | hs
    · refine ⟨s(0, 1), s(1, 2), by decide,
        (mem_edges_fundamentalCycle_bowtie_02 huv hnf hs _).mpr (Or.inr (Or.inl rfl)),
        (mem_edges_fundamentalCycle_bowtie_02 huv hnf hs _).mpr (Or.inr (Or.inr rfl)),
        fun u' v' huv' hnf' hne ↦ ?_⟩
      have hs' : s(u', v') = s((2 : Fin 5), 4) := by
        rcases bowtieTwoTriangles_chord_cases huv' hnf' with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd (by simp [hs]) hne
        · exact absurd (by rw [hs, Sym2.eq_swap]) hne
        · rfl
        · exact Sym2.eq_swap
      rw [mem_edges_fundamentalCycle_bowtie_24 huv' hnf' hs',
        mem_edges_fundamentalCycle_bowtie_24 huv' hnf' hs']
      decide
    · refine ⟨s(2, 3), s(3, 4), by decide,
        (mem_edges_fundamentalCycle_bowtie_24 huv hnf hs _).mpr (Or.inr (Or.inl rfl)),
        (mem_edges_fundamentalCycle_bowtie_24 huv hnf hs _).mpr (Or.inr (Or.inr rfl)),
        fun u' v' huv' hnf' hne ↦ ?_⟩
      have hs' : s(u', v') = s((0 : Fin 5), 2) := by
        rcases bowtieTwoTriangles_chord_cases huv' hnf' with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
        · exact absurd (by simp [hs]) hne
        · exact absurd (by rw [hs, Sym2.eq_swap]) hne
      rw [mem_edges_fundamentalCycle_bowtie_02 huv' hnf' hs',
        mem_edges_fundamentalCycle_bowtie_02 huv' hnf' hs']
      decide
  have hdiff : bowtieTwoTriangles.edgeFinset \ (pathGraph 5).edgeFinset =
      {s((0 : Fin 5), 2), s(2, 4)} := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton]
      fin_cases a <;> fin_cases b <;> decide
  have hcyc : bowtieTwoTriangles.cyclomaticNumber = 2 := by
    rw [← card_sdiff_edgeFinset_of_isMaximalForest isMaximalForest_bowtieTwoTriangles_pathGraph,
      hdiff, Finset.card_pair (by decide)]
  rw [card_switchingClasses_eq_four_pow_of_two_private_edges
    isMaximalForest_bowtieTwoTriangles_pathGraph hpriv, hcyc]
  norm_num

end PositiveWitnesses

attribute [nolint defsWithUnderscore] MixedGraph.boxProd bowtieTwoTriangles c3ImaginaryMixed
  c3NegativeMixed

end Papers.arxiv_2103_13632
