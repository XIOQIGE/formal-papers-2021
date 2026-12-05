module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FractionalMetric

/-!
# Basic Metric Coordinate Vectors, Twin Observations, and Non-Uniqueness Witnesses

This module formalizes the foundational definitions, twin observations, $\{0, 1\}$-restriction
bridges, and non-isomorphic coordinate-sharing graph witnesses from Sections 1 and 2 of Eunjeong
Yi, *On the edge dimension and fractional edge dimension of graphs* (`arXiv:2103.07375`).

## Main declarations

* `Papers.«arxiv-2103.07375».vertexCode`, `Papers.«arxiv-2103.07375».edgeCode`: ordered distance
  coordinate vectors $\mathrm{code}_U(x)$ and $\mathrm{code}_U(e)$ with respect to an ordered list
  $U$ of vertices, together with injectivity characterizations of vertex and edge resolving sets.
* `Papers.«arxiv-2103.07375».sInf_zero_one_isResolvingFun_eq_metricDim`,
  `Papers.«arxiv-2103.07375».sInf_zero_one_isEdgeResolvingFun_eq_edgeMetricDim`: restriction of
  resolving and edge resolving functions to $\{0, 1\}$ recovers $\dim(G)$ and $\mathrm{edim}(G)$.
* `Papers.«arxiv-2103.07375».isClique_or_isIndepSet_twinClass`: every twin equivalence class
  induces either a clique or an independent set.
* `Papers.«arxiv-2103.07375».obs_twin_a`, `Papers.«arxiv-2103.07375».obs_twin_b`,
  `Papers.«arxiv-2103.07375».obs_twin_c`, `Papers.«arxiv-2103.07375».obs_twin_d`, plus the $K_2$
  order-bound sharpness counterexamples `obs_twin_b_counterexample_k2`,
  `obs_twin_d_counterexample_k2`, and non-vacuity witness `obs_twin_k2_hypotheses_nonvacuous`.
* `Papers.«arxiv-2103.07375».obs_frac_a`, `Papers.«arxiv-2103.07375».obs_frac_b`: integral upper
  bounds $\dim_f(G) \le \dim(G)$ and $\mathrm{edim}_f(G) \le \mathrm{edim}(G)$.
* `Papers.«arxiv-2103.07375».two_le_edgeMetricDim_of_forall_two_le_degree`: every nonempty finite
  graph of minimum degree at least $2$ has edge metric dimension at least $2$.
* `Papers.«arxiv-2103.07375».fig1aG1`, `Papers.«arxiv-2103.07375».fig1aG2`,
  `Papers.«arxiv-2103.07375».exists_noniso_same_vertexCode`: two non-isomorphic connected graphs on
  the same $6$-vertex set sharing a common minimum resolving set and identical vertex metric
  coordinate sets.
* `Papers.«arxiv-2103.07375».fig1bH1`, `Papers.«arxiv-2103.07375».fig1bH2`,
  `Papers.«arxiv-2103.07375».exists_noniso_same_edgeCode`: two non-isomorphic connected graphs on
  the same $6$-vertex set sharing a common minimum edge resolving set and identical edge metric
  coordinate sets.

## Source correspondence

* Section 1 (`main.tex:133-140`, `arXiv:2103.07375`): `vertexCode`, `edgeCode`,
  `sInf_zero_one_isResolvingFun_eq_metricDim`, `sInf_zero_one_isEdgeResolvingFun_eq_edgeMetricDim`.
* Section 2 (`main.tex:150-169`, `\label{obs_twin}`, `\label{obs_frac}`):
  `isClique_or_isIndepSet_twinClass`, `obs_twin_a`, `obs_twin_b`, `obs_twin_c`, `obs_twin_d`,
  `obs_frac_a`, `obs_frac_b`.
* Section 2, Figure 1 (`main.tex:173-257`, `\label{fig_unique}`):
  `fig1aG1`, `fig1aG2`, `exists_noniso_same_vertexCode`, `fig1bH1`, `fig1bH2`,
  `exists_noniso_same_edgeCode`.

## Formalization notes

In `main.tex:153-161` (`\label{obs_twin}`), parts (b) and (d) omit the hypothesis $|V(G)| \ge 3$
that appears immediately afterward in `\label{obs_frac}` (`main.tex:163`). On the connected graph
$K_2$ of order $2$, the two vertices are distinct twins, yet $K_2$ has only one edge, so the empty
set is an edge resolving set and the zero function is an edge resolving function; see
`obs_twin_b_counterexample_k2` and `obs_twin_d_counterexample_k2`. Adding $3 \le |V(G)|$ restores
both statements (`obs_twin_b`, `obs_twin_d`), and every downstream invocation in `main.tex`
satisfies $3 \le |V(G)|$.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

/-! ### 1. Distance Coordinate Vectors and $\{0, 1\}$ Restriction Bridges -/

section CoordinatesAndBridges

variable {V : Type*}

/-- The distance coordinate vector $(d_G(x, u_1), \dots, d_G(x, u_k))$ of a vertex $x$ with respect
to an ordered list $U = [u_1, \dots, u_k]$ of vertices in $G$. -/
noncomputable def vertexCode (G : SimpleGraph V) (U : List V) (x : V) : List ℕ :=
  U.map fun u ↦ G.dist x u

/-- Definitional expansion of `vertexCode`. -/
theorem vertexCode_def (G : SimpleGraph V) (U : List V) (x : V) :
    vertexCode G U x = U.map fun u ↦ G.dist x u := by rfl

@[simp]
theorem length_vertexCode (G : SimpleGraph V) (U : List V) (x : V) :
    (vertexCode G U x).length = U.length := by
  rw [vertexCode_def, List.length_map]

@[simp]
theorem vertexCode_nil (G : SimpleGraph V) (x : V) : vertexCode G [] x = [] := by rfl

@[simp]
theorem vertexCode_cons (G : SimpleGraph V) (u : V) (U : List V) (x : V) :
    vertexCode G (u :: U) x = G.dist x u :: vertexCode G U x := by rfl

/-- On a connected graph $G$, the vertices of a list $U$ form a resolving set if and only if
`vertexCode G U` is injective on $V$. -/
theorem Connected.isMetricGenerator_setOf_mem_iff_injective_vertexCode {G : SimpleGraph V}
    (hconn : G.Connected) (U : List V) :
    G.IsMetricGenerator {u : V | u ∈ U} ↔ Function.Injective (vertexCode G U) := by
  rw [hconn.isMetricGenerator_iff_dist]
  refine ⟨fun h x y hxy ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · by_contra hne
    obtain ⟨u, huU, hdist⟩ := h hne
    rw [vertexCode_def, vertexCode_def, List.map_eq_map_iff] at hxy
    have hu := hxy u huU
    rw [G.dist_comm (u := x) (v := u), G.dist_comm (u := y) (v := u)] at hu
    exact hdist hu
  · by_contra hnot
    push Not at hnot
    refine hxy (hinj ?_)
    rw [vertexCode_def, vertexCode_def, List.map_eq_map_iff]
    intro u hu
    rw [G.dist_comm (u := x) (v := u), G.dist_comm (u := y) (v := u)]
    exact hnot u hu

/-- The edge distance coordinate vector $(d_G(e, u_1), \dots, d_G(e, u_k))$ of an unordered vertex
pair $e$ with respect to an ordered list $U = [u_1, \dots, u_k]$ of vertices in $G$. -/
noncomputable def edgeCode (G : SimpleGraph V) (U : List V) (e : Sym2 V) : List ℕ :=
  U.map fun u ↦ G.edgeDist u e

/-- Definitional expansion of `edgeCode`. -/
theorem edgeCode_def (G : SimpleGraph V) (U : List V) (e : Sym2 V) :
    edgeCode G U e = U.map fun u ↦ G.edgeDist u e := by rfl

@[simp]
theorem length_edgeCode (G : SimpleGraph V) (U : List V) (e : Sym2 V) :
    (edgeCode G U e).length = U.length := by
  rw [edgeCode_def, List.length_map]

@[simp]
theorem edgeCode_nil (G : SimpleGraph V) (e : Sym2 V) : edgeCode G [] e = [] := by rfl

@[simp]
theorem edgeCode_cons (G : SimpleGraph V) (u : V) (U : List V) (e : Sym2 V) :
    edgeCode G (u :: U) e = G.edgeDist u e :: edgeCode G U e := by rfl

/-- On a connected graph $G$, the vertices of a list $U$ form an edge resolving set if and only if
`e ↦ edgeCode G U e.1` is injective on `G.edgeSet`. -/
theorem Connected.isEdgeMetricGenerator_setOf_mem_iff_injective_edgeCode {G : SimpleGraph V}
    (hconn : G.Connected) (U : List V) :
    G.IsEdgeMetricGenerator {u : V | u ∈ U} ↔
      Function.Injective (fun e : G.edgeSet ↦ edgeCode G U e.1) := by
  rw [hconn.isEdgeMetricGenerator_iff_dist]
  refine ⟨fun h e₁ e₂ hcode ↦ ?_, fun hinj e₁ e₂ hne ↦ ?_⟩
  · by_contra hne
    obtain ⟨u, huU, hdist⟩ := h hne
    change edgeCode G U e₁.1 = edgeCode G U e₂.1 at hcode
    rw [edgeCode_def, edgeCode_def, List.map_eq_map_iff] at hcode
    exact hdist (hcode u huU)
  · by_contra hnot
    push Not at hnot
    refine hne (hinj ?_)
    change edgeCode G U e₁.1 = edgeCode G U e₂.1
    rw [edgeCode_def, edgeCode_def, List.map_eq_map_iff]
    exact hnot

/-- Restricting the codomain of resolving functions to $\{0, 1\}$ recovers the integral metric
dimension $\dim(G)$. -/
theorem sInf_zero_one_isResolvingFun_eq_metricDim [Fintype V] (G : SimpleGraph V) :
    sInf {w : ℝ | ∃ g : V → ℝ, (∀ v, g v = 0 ∨ g v = 1) ∧ G.IsResolvingFun g ∧ ∑ v, g v = w} =
      (G.metricDim : ℝ) := by
  classical
  obtain ⟨S₀, hcard₀, hS₀⟩ := G.exists_finset_card_eq_metricDim
  let g₀ : V → ℝ := fun v ↦ if v ∈ S₀ then 1 else 0
  have hg₀_01 : ∀ v, g₀ v = 0 ∨ g₀ v = 1 := fun v ↦ by
    dsimp [g₀]; split_ifs with hv <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hg₀_res : G.IsResolvingFun g₀ := by
    simpa [g₀] using (G.isResolvingFun_indicator_iff S₀).mpr hS₀
  have hg₀_sum : ∑ v : V, g₀ v = (G.metricDim : ℝ) := by simp [g₀, hcard₀]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨g, -, hg, rfl⟩; exact hg.sum_nonneg⟩
      ⟨g₀, hg₀_01, hg₀_res, hg₀_sum⟩
  · refine le_csInf ⟨(G.metricDim : ℝ), g₀, hg₀_01, hg₀_res, hg₀_sum⟩ ?_
    rintro _ ⟨g, h01, hg, rfl⟩
    let S : Finset V := Finset.univ.filter fun v ↦ g v = 1
    have hg_ind : g = fun v ↦ if v ∈ S then (1 : ℝ) else 0 := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h01 v with hv0 | hv1
      · simp [hv0]
      · simp [hv1]
    have hgen : G.IsMetricGenerator (S : Set V) := by
      rw [← G.isResolvingFun_indicator_iff S]
      simpa [← hg_ind] using hg
    have hle : G.metricDim ≤ S.card := G.metricDim_le_of_isMetricGenerator hgen
    have hsum : ∑ v : V, g v = (S.card : ℝ) := by rw [hg_ind]; simp
    rw [hsum]
    exact_mod_cast hle

/-- Restricting the codomain of edge resolving functions to $\{0, 1\}$ recovers the integral edge
metric dimension $\mathrm{edim}(G)$. -/
theorem sInf_zero_one_isEdgeResolvingFun_eq_edgeMetricDim [Fintype V] (G : SimpleGraph V) :
    sInf {w : ℝ | ∃ g : V → ℝ, (∀ v, g v = 0 ∨ g v = 1) ∧ G.IsEdgeResolvingFun g ∧ ∑ v, g v = w} =
      (G.edgeMetricDim : ℝ) := by
  classical
  obtain ⟨S₀, hcard₀, hS₀⟩ := G.exists_finset_card_eq_edgeMetricDim
  let g₀ : V → ℝ := fun v ↦ if v ∈ S₀ then 1 else 0
  have hg₀_01 : ∀ v, g₀ v = 0 ∨ g₀ v = 1 := fun v ↦ by
    dsimp [g₀]; split_ifs with hv <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hg₀_res : G.IsEdgeResolvingFun g₀ := by
    simpa [g₀] using (G.isEdgeResolvingFun_indicator_iff S₀).mpr hS₀
  have hg₀_sum : ∑ v : V, g₀ v = (G.edgeMetricDim : ℝ) := by simp [g₀, hcard₀]
  apply le_antisymm
  · exact csInf_le ⟨0, by rintro _ ⟨g, -, hg, rfl⟩; exact hg.sum_nonneg⟩
      ⟨g₀, hg₀_01, hg₀_res, hg₀_sum⟩
  · refine le_csInf ⟨(G.edgeMetricDim : ℝ), g₀, hg₀_01, hg₀_res, hg₀_sum⟩ ?_
    rintro _ ⟨g, h01, hg, rfl⟩
    let S : Finset V := Finset.univ.filter fun v ↦ g v = 1
    have hg_ind : g = fun v ↦ if v ∈ S then (1 : ℝ) else 0 := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h01 v with hv0 | hv1
      · simp [hv0]
      · simp [hv1]
    have hgen : G.IsEdgeMetricGenerator (S : Set V) := by
      rw [← G.isEdgeResolvingFun_indicator_iff S]
      simpa [← hg_ind] using hg
    have hle : G.edgeMetricDim ≤ S.card := G.edgeMetricDim_le_of_isEdgeMetricGenerator hgen
    have hsum : ∑ v : V, g v = (S.card : ℝ) := by rw [hg_ind]; simp
    rw [hsum]
    exact_mod_cast hle

/-- Certified geodesic distance-table evaluator for finite simple graphs: if $D(v, v) = 0$, every
$u \ne v$ has a neighbor $w$ of $u$ with $D(u, v) = D(w, v) + 1$, and $D$ is $1$-Lipschitz along
every edge, then $G$ is connected (for nonempty $V$) and $d_G(u, v) = D(u, v)$ for all $u, v$. -/
theorem connected_and_dist_eq_of_step [Nonempty V] (G : SimpleGraph V) (D : V → V → ℕ)
    (hdiag : ∀ v : V, D v v = 0)
    (hstep : ∀ u v : V, u ≠ v → ∃ w : V, G.Adj u w ∧ D u v = D w v + 1)
    (hlip : ∀ u w v : V, G.Adj u w → D u v ≤ D w v + 1) :
    G.Connected ∧ ∀ u v : V, G.dist u v = D u v := by
  have hwalk : ∀ k : ℕ, ∀ u v : V, D u v = k → ∃ p : G.Walk u v, p.length = k := by
    intro k
    induction k with
    | zero =>
      intro u v h0
      by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil, rfl⟩
      · obtain ⟨w, _, hEq⟩ := hstep u v huv; omega
    | succ k ih =>
      intro u v hk
      have huv : u ≠ v := fun h ↦ by subst h; rw [hdiag] at hk; omega
      obtain ⟨w, huw, hEq⟩ := hstep u v huv
      obtain ⟨p, hp⟩ := ih w v (by omega)
      exact ⟨Walk.cons huw p, by simp [hp]⟩
  have hconn : G.Connected :=
    { preconnected := fun u v ↦ let ⟨p, _⟩ := hwalk (D u v) u v rfl; p.reachable
      nonempty := ‹Nonempty V› }
  refine ⟨hconn, fun u v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hwalk (D u v) u v rfl
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    rw [← hp]
    clear hp
    induction p with
    | nil => simp [hdiag]
    | cons hadj q ih =>
      calc D _ _ ≤ D _ _ + 1 := hlip _ _ _ hadj
        _ ≤ q.length + 1 := Nat.add_le_add_right ih 1

end CoordinatesAndBridges

/-! ### 2. Twin Equivalence Classes and General Twin / Fractional Observations -/

section TwinAndFractionalObservations

variable {V : Type*}

/-- Every equivalence class of `SimpleGraph.twinSetoid` induces either a clique or an independent
set in $G$. -/
theorem isClique_or_isIndepSet_twinClass (G : SimpleGraph V) (u : V) :
    G.IsClique {w : V | G.twinSetoid.r u w} ∨ G.IsIndepSet {w : V | G.twinSetoid.r u w} := by
  classical
  have adj_transfer : ∀ {p q r : V}, G.twinSetoid.r p q → r ≠ p → r ≠ q →
      (G.Adj p r ↔ G.Adj q r) := by
    intro p q r hpq hrp hrq
    rcases (G.twinSetoid_iff p q).mp hpq with rfl | htw
    · exact Iff.rfl
    · exact ((G.isTwin_iff_forall_adj_of_ne p q).mp htw).2 r hrp hrq
  by_cases hex : ∃ a ∈ {w : V | G.twinSetoid.r u w}, ∃ b ∈ {w : V | G.twinSetoid.r u w},
      a ≠ b ∧ G.Adj a b
  · left
    obtain ⟨a, ha, b, hb, hab, hadj⟩ := hex
    intro x hx y hy hxy
    have hax : G.twinSetoid.r a x := G.twinSetoid.trans (G.twinSetoid.symm ha) hx
    have hby : G.twinSetoid.r b y := G.twinSetoid.trans (G.twinSetoid.symm hb) hy
    have hbx : G.twinSetoid.r b x := G.twinSetoid.trans (G.twinSetoid.symm hb) hx
    have hadj_ay : G.Adj a y ∨ a = y := by
      by_cases hay : a = y
      · exact Or.inr hay
      · exact Or.inl (((adj_transfer hby hab hay).mp hadj.symm).symm)
    rcases hadj_ay with hadj_ay | rfl
    · exact (adj_transfer hax hadj_ay.ne.symm hxy.symm).mp hadj_ay
    · exact (adj_transfer hbx hab hxy.symm).mp hadj.symm
  · right
    push Not at hex
    intro x hx y hy hxy
    exact hex x hx y hy hxy

/-- Distinct members $x, y$ of the same twin equivalence class intersect every vertex resolving
set $R$ of $G$. -/
theorem obs_twin_a {G : SimpleGraph V} {x y : V} (ht : G.IsTwin x y) {R : Set V}
    (hR : G.IsMetricGenerator R) : (R ∩ {x, y}).Nonempty :=
  hR.inter_pair_nonempty_of_isTwin ht

/-- Non-vacuity witness for the standing assumptions of the $K_2$ twin counterexample: $K_2$ is a
finite connected simple graph possessing distinct twins. -/
theorem obs_twin_k2_hypotheses_nonvacuous :
    (completeGraph (Fin 2)).Connected ∧ (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 :=
  ⟨connected_top, isTwin_completeGraph_fin_two_zero_one⟩

/-- Counterexample on $K_2$ showing that $|V(G)| \ge 3$ is required for the edge-resolving-set twin
intersection property: $K_2$ is connected and $0, 1$ are distinct twins, yet $\emptyset$ is an edge
resolving set of $K_2$ with $\emptyset \cap \{0, 1\} = \emptyset$. -/
theorem obs_twin_b_counterexample_k2 :
    (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 ∧
      ∃ S : Set (Fin 2), (completeGraph (Fin 2)).IsEdgeMetricGenerator S ∧
        ¬ (S ∩ {(0 : Fin 2), 1}).Nonempty := by
  refine ⟨connected_top, isTwin_completeGraph_fin_two_zero_one, ∅, ?_, by simp⟩
  intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
  exfalso
  apply hne
  apply Subtype.ext
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      have hs : ∀ u v : Fin 2, u ≠ v → s(u, v) = s(0, 1) := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | rfl | exact Sym2.eq_swap
      exact (hs a b (by simpa using he₁)).trans (hs c d (by simpa using he₂)).symm

/-- Repaired edge-resolving-set twin property: in any finite connected graph $G$ of order at least
$3$, distinct twins $x, y$ intersect every edge resolving set $S$ of $G$. -/
theorem obs_twin_b [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (ht : G.IsTwin x y) {S : Set V}
    (hS : G.IsEdgeMetricGenerator S) : (S ∩ {x, y}).Nonempty := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp (by omega : 2 < Fintype.card V)
  exact hconn.inter_pair_nonempty_of_isEdgeMetricGenerator_of_isTwin ⟨a, b, c, hab, hbc, hac⟩ hS ht

/-- For distinct twins $x, y$ of a finite graph $G$ and any resolving function $g$ of $G$,
$g(x) + g(y) \ge 1$. -/
theorem obs_twin_c [Fintype V] {G : SimpleGraph V} {x y : V} (ht : G.IsTwin x y) {g : V → ℝ}
    (hg : G.IsResolvingFun g) : 1 ≤ g x + g y :=
  hg.one_le_add_of_isTwin ht

/-- Counterexample on $K_2$ showing that $|V(G)| \ge 3$ is required for the edge-resolving-function
twin inequality: $K_2$ is connected and $0, 1$ are distinct twins, yet $h \equiv 0$ is an edge
resolving function of $K_2$ with $h(0) + h(1) < 1$. -/
theorem obs_twin_d_counterexample_k2 :
    (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 2)).IsTwin (0 : Fin 2) 1 ∧
      ∃ h : Fin 2 → ℝ, (completeGraph (Fin 2)).IsEdgeResolvingFun h ∧ ¬ (1 ≤ h 0 + h 1) := by
  obtain ⟨hconn, htw, hz, hlt⟩ := not_one_le_add_isEdgeResolvingFun_completeGraph_fin_two
  exact ⟨hconn, htw, fun _ ↦ 0, hz, not_le.mpr hlt⟩

/-- Repaired edge-resolving-function twin inequality: in any finite connected graph $G$ of order at
least $3$, every edge resolving function $h$ satisfies $h(x) + h(y) \ge 1$ on distinct twins
$x, y$. -/
theorem obs_twin_d [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) {x y : V} (ht : G.IsTwin x y) {h : V → ℝ}
    (hh : G.IsEdgeResolvingFun h) : 1 ≤ h x + h y :=
  hconn.one_le_add_of_isEdgeResolvingFun_of_isTwin hcard hh ht

/-- For any finite graph $G$, $\dim_f(G) \le \dim(G)$. -/
theorem obs_frac_a [Fintype V] (G : SimpleGraph V) :
    G.fractionalMetricDim ≤ (G.metricDim : ℝ) :=
  G.fractionalMetricDim_le_metricDim

/-- For any finite graph $G$, $\mathrm{edim}_f(G) \le \mathrm{edim}(G)$. -/
theorem obs_frac_b [Fintype V] (G : SimpleGraph V) :
    G.fractionalEdgeMetricDim ≤ (G.edgeMetricDim : ℝ) :=
  G.fractionalEdgeMetricDim_le_edgeMetricDim

/-- In any nonempty finite graph $G$ in which every vertex has degree at least $2$, no singleton
can be an edge resolving set, so $2 \le \mathrm{edim}(G)$. -/
theorem two_le_edgeMetricDim_of_forall_two_le_degree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) : 2 ≤ G.edgeMetricDim := by
  classical
  obtain ⟨S, hcard, hS⟩ := G.exists_finset_card_eq_edgeMetricDim
  rw [← hcard]
  by_contra hlt
  have hle1 : S.card ≤ 1 := by omega
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h2 : 2 ≤ (G.neighborFinset v₀).card := by
      simpa [G.card_neighborFinset_eq_degree] using hdeg v₀
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v₀).card)
    rw [mem_neighborFinset] at ha hb
    let e₁ : G.edgeSet := ⟨s(v₀, a), ha⟩
    let e₂ : G.edgeSet := ⟨s(v₀, b), hb⟩
    have hne : e₁ ≠ e₂ := fun heq ↦ by
      have ha2 : a ∈ s(v₀, b) := by
        have hm : a ∈ e₁.1 := Sym2.mem_mk_right v₀ a
        rwa [heq] at hm
      rcases Sym2.mem_iff.mp ha2 with rfl | rfl
      · exact ha.ne rfl
      · exact hab rfl
    obtain ⟨w, hwS, -⟩ := hS hne
    simp [hemp] at hwS
  · obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have h2 : 2 ≤ (G.neighborFinset v₀).card := by
      simpa [G.card_neighborFinset_eq_degree] using hdeg v₀
    obtain ⟨a, ha, b, hb, hab⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset v₀).card)
    rw [mem_neighborFinset] at ha hb
    let e₁ : G.edgeSet := ⟨s(v₀, a), ha⟩
    let e₂ : G.edgeSet := ⟨s(v₀, b), hb⟩
    have hne : e₁ ≠ e₂ := fun heq ↦ by
      have ha2 : a ∈ s(v₀, b) := by
        have hm : a ∈ e₁.1 := Sym2.mem_mk_right v₀ a
        rwa [heq] at hm
      rcases Sym2.mem_iff.mp ha2 with rfl | rfl
      · exact ha.ne rfl
      · exact hab rfl
    obtain ⟨w, hwS, hw_diff⟩ := hS hne
    have rfl_w : w = v₀ := by simpa using hwS
    subst rfl_w
    have hd1 : G.edgeEDist w e₁.1 = 0 := (G.edgeEDist_eq_zero_iff).mpr (Sym2.mem_mk_left w a)
    have hd2 : G.edgeEDist w e₂.1 = 0 := (G.edgeEDist_eq_zero_iff).mpr (Sym2.mem_mk_left w b)
    exact hw_diff (hd1.trans hd2.symm)

end TwinAndFractionalObservations

/-! ### 3. Non-Isomorphic Graphs Sharing Metric and Edge Metric Coordinates -/

section NonUniquenessWitnesses

/-- Sebő–Tannier's tree $G_1$ on `Fin 6` (`0-1-2`, `3-4-5`, and bridge `1-4`). -/
@[expose] def fig1aG1 : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 3 && v == 4) || (u == 4 && v == 3) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) ||
     (u == 1 && v == 4) || (u == 4 && v == 1)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig1aG1`. -/
instance instDecidableRelFig1aG1Adj : DecidableRel fig1aG1.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Sebő–Tannier's unicyclic graph $G_2$ on `Fin 6` (adding edge `2-5` to `fig1aG1`). -/
@[expose] def fig1aG2 : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 3 && v == 4) || (u == 4 && v == 3) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) ||
     (u == 1 && v == 4) || (u == 4 && v == 1) ||
     (u == 2 && v == 5) || (u == 5 && v == 2)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig1aG2`. -/
instance instDecidableRelFig1aG2Adj : DecidableRel fig1aG2.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Yi's graph $H_1$ on `Fin 6` ($6$-cycle `0-1-2-3-4-5-0` together with chord `1-5`). -/
@[expose] def fig1bH1 : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 2 && v == 3) || (u == 3 && v == 2) ||
     (u == 3 && v == 4) || (u == 4 && v == 3) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) ||
     (u == 5 && v == 0) || (u == 0 && v == 5) ||
     (u == 1 && v == 5) || (u == 5 && v == 1)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig1bH1`. -/
instance instDecidableRelFig1bH1Adj : DecidableRel fig1bH1.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

/-- Yi's graph $H_2$ on `Fin 6` ($6$-cycle `0-1-2-3-4-5-0` together with antipodal chord `1-4`). -/
@[expose] def fig1bH2 : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u == 0 && v == 1) || (u == 1 && v == 0) ||
     (u == 1 && v == 2) || (u == 2 && v == 1) ||
     (u == 2 && v == 3) || (u == 3 && v == 2) ||
     (u == 3 && v == 4) || (u == 4 && v == 3) ||
     (u == 4 && v == 5) || (u == 5 && v == 4) ||
     (u == 5 && v == 0) || (u == 0 && v == 5) ||
     (u == 1 && v == 4) || (u == 4 && v == 1)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig1bH2`. -/
instance instDecidableRelFig1bH2Adj : DecidableRel fig1bH2.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private def fig1aG1Dist : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 2, 3]
  | 1 => ![1, 0, 1, 2, 1, 2]
  | 2 => ![2, 1, 0, 3, 2, 3]
  | 3 => ![3, 2, 3, 0, 1, 2]
  | 4 => ![2, 1, 2, 1, 0, 1]
  | 5 => ![3, 2, 3, 2, 1, 0]

private lemma fig1aG1_connected_and_dist :
    fig1aG1.Connected ∧ ∀ u v : Fin 6, fig1aG1.dist u v = fig1aG1Dist u v :=
  connected_and_dist_eq_of_step fig1aG1 fig1aG1Dist (by decide) (by decide)
    (fun u ↦ by fin_cases u <;> decide)

private def fig1aG2Dist : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 2, 3]
  | 1 => ![1, 0, 1, 2, 1, 2]
  | 2 => ![2, 1, 0, 3, 2, 1]
  | 3 => ![3, 2, 3, 0, 1, 2]
  | 4 => ![2, 1, 2, 1, 0, 1]
  | 5 => ![3, 2, 1, 2, 1, 0]

private lemma fig1aG2_connected_and_dist :
    fig1aG2.Connected ∧ ∀ u v : Fin 6, fig1aG2.dist u v = fig1aG2Dist u v :=
  connected_and_dist_eq_of_step fig1aG2 fig1aG2Dist (by decide) (by decide)
    (fun u ↦ by fin_cases u <;> decide)

/-- Sebő and Tannier's non-uniqueness witness: `fig1aG1` and `fig1aG2` are connected non-isomorphic
graphs on `Fin 6` having a common minimum resolving set `{0, 3}` (`metricDim = 2`) and identical
vertex distance coordinate vectors. -/
theorem exists_noniso_same_vertexCode :
    fig1aG1.Connected ∧ fig1aG2.Connected ∧ IsEmpty (fig1aG1 ≃g fig1aG2) ∧
      fig1aG1.IsMetricBasis ({0, 3} : Set (Fin 6)) ∧
      fig1aG2.IsMetricBasis ({0, 3} : Set (Fin 6)) ∧
      (∀ v : Fin 6, vertexCode fig1aG1 [0, 3] v = vertexCode fig1aG2 [0, 3] v) := by
  obtain ⟨hconn1, hdist1⟩ := fig1aG1_connected_and_dist
  obtain ⟨hconn2, hdist2⟩ := fig1aG2_connected_and_dist
  have hcode_eq : ∀ v : Fin 6, vertexCode fig1aG1 [0, 3] v = vertexCode fig1aG2 [0, 3] v := by
    intro v
    rw [vertexCode_def, vertexCode_def]
    simp only [List.map_cons, List.map_nil, hdist1, hdist2]
    fin_cases v <;> decide
  have hinj1 : Function.Injective (vertexCode fig1aG1 [0, 3]) := by
    intro x y hxy
    rw [vertexCode_def, vertexCode_def] at hxy
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true, hdist1] at hxy
    revert x y
    decide
  have hgen1 : fig1aG1.IsMetricGenerator ({0, 3} : Set (Fin 6)) := by
    have hset : ({u : Fin 6 | u ∈ ([0, 3] : List (Fin 6))} : Set (Fin 6)) = {0, 3} := by
      ext u; simp
    rw [← hset, Connected.isMetricGenerator_setOf_mem_iff_injective_vertexCode hconn1]
    exact hinj1
  have hgen2 : fig1aG2.IsMetricGenerator ({0, 3} : Set (Fin 6)) := by
    have hset : ({u : Fin 6 | u ∈ ([0, 3] : List (Fin 6))} : Set (Fin 6)) = {0, 3} := by
      ext u; simp
    rw [← hset, Connected.isMetricGenerator_setOf_mem_iff_injective_vertexCode hconn2]
    intro x y hxy
    exact hinj1 (by rw [hcode_eq x, hcode_eq y, hxy])
  have hnoniso : IsEmpty (fig1aG1 ≃g fig1aG2) := ⟨fun f ↦ by
    have hsum1 : ∑ v : Fin 6, fig1aG1.degree v = 10 := by decide
    have hsum2 : ∑ v : Fin 6, fig1aG2.degree v = 12 := by decide
    have heq : ∑ v : Fin 6, fig1aG1.degree v = ∑ w : Fin 6, fig1aG2.degree w :=
      Fintype.sum_equiv f.toEquiv _ _ fun v ↦ (f.degree_eq v).symm
    omega⟩
  have hno1 : ∀ u : Fin 6, ∃ x y : Fin 6, x ≠ y ∧ fig1aG1Dist u x = fig1aG1Dist u y := by decide
  have hno2 : ∀ u : Fin 6, ∃ x y : Fin 6, x ≠ y ∧ fig1aG2Dist u x = fig1aG2Dist u y := by decide
  have hdim1 : fig1aG1.metricDim = 2 := by
    apply le_antisymm
    · simpa using fig1aG1.metricDim_le_of_isMetricGenerator (S := ({0, 3} : Finset (Fin 6)))
        (by simpa using hgen1)
    · obtain ⟨S, hcard, hS⟩ := fig1aG1.exists_finset_card_eq_metricDim
      rw [← hcard]
      by_contra hlt
      have hpos : 1 ≤ S.card := hcard ▸ fig1aG1.one_le_metricDim_of_nontrivial
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      obtain ⟨x, y, hxy, heq⟩ := hno1 u
      obtain ⟨z, hz, hne⟩ := (hconn1.isMetricGenerator_iff_dist _).mp hS hxy
      have rfl_z : z = u := by simpa using hz
      exact hne (by rw [rfl_z, hdist1, hdist1, heq])
  have hdim2 : fig1aG2.metricDim = 2 := by
    apply le_antisymm
    · simpa using fig1aG2.metricDim_le_of_isMetricGenerator (S := ({0, 3} : Finset (Fin 6)))
        (by simpa using hgen2)
    · obtain ⟨S, hcard, hS⟩ := fig1aG2.exists_finset_card_eq_metricDim
      rw [← hcard]
      by_contra hlt
      have hpos : 1 ≤ S.card := hcard ▸ fig1aG2.one_le_metricDim_of_nontrivial
      obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      obtain ⟨x, y, hxy, heq⟩ := hno2 u
      obtain ⟨z, hz, hne⟩ := (hconn2.isMetricGenerator_iff_dist _).mp hS hxy
      have rfl_z : z = u := by simpa using hz
      exact hne (by rw [rfl_z, hdist2, hdist2, heq])
  have hncard : ({(0 : Fin 6), 3} : Set (Fin 6)).ncard = 2 := Set.ncard_pair (by decide)
  have hfin : ({(0 : Fin 6), 3} : Set (Fin 6)).Finite := Set.toFinite _
  exact ⟨hconn1, hconn2, hnoniso, ⟨hfin, hgen1, hncard.trans hdim1.symm⟩,
    ⟨hfin, hgen2, hncard.trans hdim2.symm⟩, hcode_eq⟩

private def fig1bH1Dist : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 2, 1]
  | 1 => ![1, 0, 1, 2, 2, 1]
  | 2 => ![2, 1, 0, 1, 2, 2]
  | 3 => ![3, 2, 1, 0, 1, 2]
  | 4 => ![2, 2, 2, 1, 0, 1]
  | 5 => ![1, 1, 2, 2, 1, 0]

private lemma fig1bH1_connected_and_dist :
    fig1bH1.Connected ∧ ∀ u v : Fin 6, fig1bH1.dist u v = fig1bH1Dist u v :=
  connected_and_dist_eq_of_step fig1bH1 fig1bH1Dist (by decide) (by decide)
    (fun u ↦ by fin_cases u <;> decide)

private def fig1bH2Dist : Fin 6 → Fin 6 → ℕ
  | 0 => ![0, 1, 2, 3, 2, 1]
  | 1 => ![1, 0, 1, 2, 1, 2]
  | 2 => ![2, 1, 0, 1, 2, 3]
  | 3 => ![3, 2, 1, 0, 1, 2]
  | 4 => ![2, 1, 2, 1, 0, 1]
  | 5 => ![1, 2, 3, 2, 1, 0]

private lemma fig1bH2_connected_and_dist :
    fig1bH2.Connected ∧ ∀ u v : Fin 6, fig1bH2.dist u v = fig1bH2Dist u v :=
  connected_and_dist_eq_of_step fig1bH2 fig1bH2Dist (by decide) (by decide)
    (fun u ↦ by fin_cases u <;> decide)

private def fig1bH1PairCode (a b : Fin 6) : List ℕ :=
  [min (fig1bH1Dist 0 a) (fig1bH1Dist 0 b), min (fig1bH1Dist 2 a) (fig1bH1Dist 2 b)]

private def fig1bH2PairCode (a b : Fin 6) : List ℕ :=
  [min (fig1bH2Dist 0 a) (fig1bH2Dist 0 b), min (fig1bH2Dist 2 a) (fig1bH2Dist 2 b)]

/-- Yi's edge-coordinate non-uniqueness theorem: `fig1bH1` and `fig1bH2` are connected
non-isomorphic graphs on `Fin 6` having a common minimum edge resolving set `{0, 2}`
(`edgeMetricDim = 2`) and identical sets of edge distance coordinate vectors
`{[0, 1], [0, 2], [1, 1], [1, 0], [2, 0], [2, 1], [1, 2]}`. -/
theorem exists_noniso_same_edgeCode :
    fig1bH1.Connected ∧ fig1bH2.Connected ∧ IsEmpty (fig1bH1 ≃g fig1bH2) ∧
      fig1bH1.IsEdgeMetricBasis ({0, 2} : Set (Fin 6)) ∧
      fig1bH2.IsEdgeMetricBasis ({0, 2} : Set (Fin 6)) ∧
      Set.range (fun e : fig1bH1.edgeSet ↦ edgeCode fig1bH1 [0, 2] e.1) =
        Set.range (fun e : fig1bH2.edgeSet ↦ edgeCode fig1bH2 [0, 2] e.1) := by
  obtain ⟨hconn1, hdist1⟩ := fig1bH1_connected_and_dist
  obtain ⟨hconn2, hdist2⟩ := fig1bH2_connected_and_dist
  have hnoniso : IsEmpty (fig1bH1 ≃g fig1bH2) := ⟨fun f ↦ by
    have h01 : fig1bH1.Adj 0 1 := by decide
    have h15 : fig1bH1.Adj 1 5 := by decide
    have h05 : fig1bH1.Adj 0 5 := by decide
    have hno_tri : ∀ a b : Fin 6, fig1bH2.Adj a b →
        ∀ c : Fin 6, fig1bH2.Adj b c → ¬ fig1bH2.Adj a c := by
      intro a b hab c hbc
      revert hab hbc
      fin_cases a <;> revert b c <;> decide
    exact hno_tri (f 0) (f 1) (f.map_rel_iff.mpr h01) (f 5) (f.map_rel_iff.mpr h15)
      (f.map_rel_iff.mpr h05)⟩
  have hpc1 : ∀ a b : Fin 6, edgeCode fig1bH1 [0, 2] s(a, b) = fig1bH1PairCode a b := by
    intro a b
    simp [edgeCode_def, SimpleGraph.edgeDist_def, hdist1, fig1bH1PairCode]
  have hpc2 : ∀ a b : Fin 6, edgeCode fig1bH2 [0, 2] s(a, b) = fig1bH2PairCode a b := by
    intro a b
    simp [edgeCode_def, SimpleGraph.edgeDist_def, hdist2, fig1bH2PairCode]
  have hinj_pair1 : ∀ a b : Fin 6, fig1bH1.Adj a b → ∀ c d : Fin 6, fig1bH1.Adj c d →
      fig1bH1PairCode a b = fig1bH1PairCode c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b hab c d hcd heq
    revert hab hcd heq
    fin_cases a <;> fin_cases b <;> revert c d <;> decide
  have hinj_pair2 : ∀ a b : Fin 6, fig1bH2.Adj a b → ∀ c d : Fin 6, fig1bH2.Adj c d →
      fig1bH2PairCode a b = fig1bH2PairCode c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b hab c d hcd heq
    revert hab hcd heq
    fin_cases a <;> fin_cases b <;> revert c d <;> decide
  have hinj1 : Function.Injective (fun e : fig1bH1.edgeSet ↦ edgeCode fig1bH1 [0, 2] e.1) := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        change edgeCode fig1bH1 [0, 2] s(a, b) = edgeCode fig1bH1 [0, 2] s(c, d) at heq
        rw [hpc1, hpc1] at heq
        rcases hinj_pair1 a b he₁ c d he₂ heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
  have hinj2 : Function.Injective (fun e : fig1bH2.edgeSet ↦ edgeCode fig1bH2 [0, 2] e.1) := by
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        change edgeCode fig1bH2 [0, 2] s(a, b) = edgeCode fig1bH2 [0, 2] s(c, d) at heq
        rw [hpc2, hpc2] at heq
        rcases hinj_pair2 a b he₁ c d he₂ heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact Sym2.eq_swap
  have h1_to_2 : ∀ a b : Fin 6, fig1bH1.Adj a b →
      ∃ c d : Fin 6, fig1bH2.Adj c d ∧ fig1bH1PairCode a b = fig1bH2PairCode c d := by decide
  have h2_to_1 : ∀ c d : Fin 6, fig1bH2.Adj c d →
      ∃ a b : Fin 6, fig1bH1.Adj a b ∧ fig1bH2PairCode c d = fig1bH1PairCode a b := by decide
  have hrange_eq : Set.range (fun e : fig1bH1.edgeSet ↦ edgeCode fig1bH1 [0, 2] e.1) =
      Set.range (fun e : fig1bH2.edgeSet ↦ edgeCode fig1bH2 [0, 2] e.1) := by
    ext v
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with
      | _ a b =>
        obtain ⟨c, d, hcd, heq⟩ := h1_to_2 a b he
        refine ⟨⟨s(c, d), hcd⟩, ?_⟩
        change edgeCode _ _ s(c, d) = edgeCode _ _ s(a, b)
        rw [hpc1, hpc2, heq]
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.ind with
      | _ c d =>
        obtain ⟨a, b, hab, heq⟩ := h2_to_1 c d he
        refine ⟨⟨s(a, b), hab⟩, ?_⟩
        change edgeCode _ _ s(a, b) = edgeCode _ _ s(c, d)
        rw [hpc1, hpc2, heq]
  have hgen1 : fig1bH1.IsEdgeMetricGenerator ({0, 2} : Set (Fin 6)) := by
    have hset : ({u : Fin 6 | u ∈ ([0, 2] : List (Fin 6))} : Set (Fin 6)) = {0, 2} := by
      ext u; simp
    rw [← hset, Connected.isEdgeMetricGenerator_setOf_mem_iff_injective_edgeCode hconn1]
    exact hinj1
  have hgen2 : fig1bH2.IsEdgeMetricGenerator ({0, 2} : Set (Fin 6)) := by
    have hset : ({u : Fin 6 | u ∈ ([0, 2] : List (Fin 6))} : Set (Fin 6)) = {0, 2} := by
      ext u; simp
    rw [← hset, Connected.isEdgeMetricGenerator_setOf_mem_iff_injective_edgeCode hconn2]
    exact hinj2
  have hdeg1 : ∀ v : Fin 6, 2 ≤ fig1bH1.degree v := by decide
  have hdeg2 : ∀ v : Fin 6, 2 ≤ fig1bH2.degree v := by decide
  have hedim1 : fig1bH1.edgeMetricDim = 2 := by
    apply le_antisymm
    · simpa using fig1bH1.edgeMetricDim_le_of_isEdgeMetricGenerator
        (S := ({0, 2} : Finset (Fin 6))) (by simpa using hgen1)
    · exact two_le_edgeMetricDim_of_forall_two_le_degree hdeg1
  have hedim2 : fig1bH2.edgeMetricDim = 2 := by
    apply le_antisymm
    · simpa using fig1bH2.edgeMetricDim_le_of_isEdgeMetricGenerator
        (S := ({0, 2} : Finset (Fin 6))) (by simpa using hgen2)
    · exact two_le_edgeMetricDim_of_forall_two_le_degree hdeg2
  have hncard : ({(0 : Fin 6), 2} : Set (Fin 6)).ncard = 2 := Set.ncard_pair (by decide)
  have hfin : ({(0 : Fin 6), 2} : Set (Fin 6)).Finite := Set.toFinite _
  exact ⟨hconn1, hconn2, hnoniso, ⟨hfin, hgen1, hncard.trans hedim1.symm⟩,
    ⟨hfin, hgen2, hncard.trans hedim2.symm⟩, hrange_eq⟩

end NonUniquenessWitnesses

end Papers.arxiv_2103_07375
