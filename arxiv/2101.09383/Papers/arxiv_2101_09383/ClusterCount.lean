module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.LatticeShift
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Topology.Instances.ENat
public import Papers.arxiv_2101_09383.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Lightning Model: Infinite Strong Cluster Count, Box Limits, Ergodicity, and Sensitivity

Formalization of the definition and measurability of the number of infinite strongly connected
clusters $N_\omega$ via triple finite-box limits, spatial translation ergodicity yielding almost
sure constancy of $N_\omega$, and the finite-modification example creating an infinite strong
cluster from none in James T. Campbell, Alexandra Deane, and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`).

## Main declarations

- **Infinite strong cluster count**: `numInfStrongClusters`, `numInfStrongClusters_def`,
  `numInfStrongClusters_eq_zero_iff`, `numInfStrongClusters_eq_one_iff`,
  `numInfStrongClusters_all_true`.
- **Finite-box induced digraphs and triple-limit measurability**: `boxDigraph`, `boxDigraph_def`,
  `boxDigraph_adj`, `boxCrossingClusters`, `boxCrossingClusters_def`, `fullCrossingClusters`,
  `fullCrossingClusters_def`, `infClustersMeetingBox`, `infClustersMeetingBox_def`,
  `eventually_boxCrossingClusters_eq`, `tendsto_boxCrossingClusters_atTop_r`,
  `tendsto_boxCrossingClusters_coe_atTop_r`, `antitone_fullCrossingClusters_right`,
  `eventually_fullCrossingClusters_eq`, `tendsto_fullCrossingClusters_atTop_n`,
  `tendsto_fullCrossingClusters_coe_atTop_n`, `monotone_infClustersMeetingBox`,
  `tendsto_infClustersMeetingBox_atTop`, `tendsto_limUnder_boxCrossingClusters_atTop_n`,
  `tendsto_limUnder_limUnder_boxCrossingClusters_atTop_m`,
  `numInfStrongClusters_eq_triple_limUnder`, `measurable_boxCrossingClusters`,
  `measurable_fullCrossingClusters`, `measurable_infClustersMeetingBox`,
  `measurable_numInfStrongClusters`, `allInfClustersMeetBoxEvent`,
  `measurableSet_allInfClustersMeetBoxEvent`, `monotone_allInfClustersMeetBoxEvent`,
  `inter_allInfClustersMeetBoxEvent_eq`, `measurableSet_inter_allInfClustersMeetBoxEvent`,
  `monotone_inter_allInfClustersMeetBoxEvent`, `iUnion_inter_allInfClustersMeetBoxEvent`,
  `tendsto_lightningMeasure_inter_allInfClustersMeetBoxEvent`.
- **Lattice translation ergodicity**: `edgeShift`, `edgeShift_def`, `edgeShift_apply`,
  `measurable_edgeShift`, `edgeMap_latticeShift`, `numInfStrongClusters_edgeShift`,
  `isErgodicLatticeShift_vertexMeasure`,
  `lightningMeasure_eq_zero_or_one_of_edgeShift_invariant`, `exists_numInfStrongClusters_ae_eq`.
- **Single-edge creation of an infinite strong cluster**: `sourceSinkConfig`,
  `sourceSinkConfig_def`, `numInfStrongClusters_sourceSinkConfig`, `sourceSinkUpEdge`,
  `sourceSinkPlusOneConfig`, `sourceSinkPlusOneConfig_def`,
  `sourceSinkConfig_sourceSinkUpEdge`, `numInfStrongClusters_sourceSinkPlusOneConfig`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex`:
  - Section 4 (``): Definition of $N_\omega$ (`numInfStrongClusters`), finite-box
    restriction $\omega|_{B_r}$ (`boxDigraph`), crossing count $C(m, n, r)(\omega)$
    (`boxCrossingClusters`), triple-limit convergence and measurability
    (`tendsto_boxCrossingClusters_atTop_r`, `tendsto_fullCrossingClusters_atTop_n`,
    `tendsto_infClustersMeetingBox_atTop`, `numInfStrongClusters_eq_triple_limUnder`,
    `measurable_numInfStrongClusters`), box-hitting event `allInfClustersMeetBoxEvent`
    (`inter_allInfClustersMeetBoxEvent_eq`, `iUnion_inter_allInfClustersMeetBoxEvent`), and almost
    sure constancy by ergodicity (`isErgodicLatticeShift_vertexMeasure`,
    `exists_numInfStrongClusters_ae_eq`).
  - Section 5 (``, ``): `sourceSinkConfig`,
    `numInfStrongClusters_sourceSinkConfig`, `sourceSinkUpEdge`, `sourceSinkPlusOneConfig`,
    `numInfStrongClusters_sourceSinkPlusOneConfig`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Relation Combinatorics.Grid
open scoped ENNReal

namespace Papers.arxiv_2101_09383

/-! ### Number of Infinite Strongly Connected Clusters -/

section NumInfStrongClusters

/-- Number of infinite strongly connected clusters $N_\omega \in \mathbb{N} \cup \{\infty\}$ of
an edge configuration $\omega \in \mathbb{E}$. -/
noncomputable def numInfStrongClusters (ω : EdgeConfig) : ℕ∞ :=
  {C : (toDigraph ω).SCC | C.carrier.Infinite}.encard

/-- Definitional unfolding of `numInfStrongClusters`. -/
lemma numInfStrongClusters_def (ω : EdgeConfig) :
    numInfStrongClusters ω = {C : (toDigraph ω).SCC | C.carrier.Infinite}.encard := rfl

private lemma scc_carrier_infinite_iff (ω : EdgeConfig) (a : Vertex) :
    ((toDigraph ω).toSCC a).carrier.Infinite ↔ (strongCluster ω a).Infinite := by
  rw [strongCluster_eq_scc_carrier]

/-- There are zero infinite strong clusters iff every vertex has a finite strong cluster. -/
@[simp]
theorem numInfStrongClusters_eq_zero_iff (ω : EdgeConfig) :
    numInfStrongClusters ω = 0 ↔ ∀ a : Vertex, (strongCluster ω a).Finite := by
  rw [numInfStrongClusters_def, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h a
    have hnot : ¬((toDigraph ω).toSCC a).carrier.Infinite := h ((toDigraph ω).toSCC a)
    rwa [scc_carrier_infinite_iff, Set.not_infinite] at hnot
  · intro h C hC
    obtain ⟨a, ha⟩ := C.carrier_nonempty
    have ha' : (toDigraph ω).toSCC a = C := (Digraph.SCC.mem_carrier).mp ha
    exact (by rwa [← scc_carrier_infinite_iff, ha'] : (strongCluster ω a).Infinite) (h a)

/-- There is a unique infinite strong cluster iff some vertex has an infinite strong cluster and
any two vertices with infinite strong clusters are bidirectionally connected. -/
theorem numInfStrongClusters_eq_one_iff (ω : EdgeConfig) :
    numInfStrongClusters ω = 1 ↔ (∃ a : Vertex, (strongCluster ω a).Infinite) ∧
      ∀ a b : Vertex, (strongCluster ω a).Infinite → (strongCluster ω b).Infinite →
        BiConnected ω a b := by
  rw [numInfStrongClusters_def, Set.encard_eq_one]
  constructor
  · rintro ⟨C, hC⟩
    have hCmem : C ∈ {C' : (toDigraph ω).SCC | C'.carrier.Infinite} := by rw [hC]; rfl
    obtain ⟨a, ha⟩ := C.carrier_nonempty
    have ha_scc : (toDigraph ω).toSCC a = C := (Digraph.SCC.mem_carrier).mp ha
    refine ⟨⟨a, (scc_carrier_infinite_iff ω a).mp (ha_scc ▸ hCmem)⟩, fun x y hx hy ↦ ?_⟩
    have h_eq : ∀ z, (strongCluster ω z).Infinite → (toDigraph ω).toSCC z = C := fun z hz ↦ by
      have hm : (toDigraph ω).toSCC z ∈ {C' : (toDigraph ω).SCC | C'.carrier.Infinite} := by
        simpa only [Set.mem_ofPred_eq, scc_carrier_infinite_iff] using hz
      rwa [hC] at hm
    have hy_mem : y ∈ strongCluster ω x := by
      rw [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier, h_eq x hx, h_eq y hy]
    exact (mem_strongCluster ω x y).mp hy_mem
  · rintro ⟨⟨a, ha⟩, hall⟩
    refine ⟨(toDigraph ω).toSCC a, ?_⟩
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hC
      obtain ⟨b, hb⟩ := C.carrier_nonempty
      have hb_scc : (toDigraph ω).toSCC b = C := (Digraph.SCC.mem_carrier).mp hb
      have hb_inf : (strongCluster ω b).Infinite := by
        rw [← scc_carrier_infinite_iff, hb_scc]; exact hC
      have hb_mem : b ∈ ((toDigraph ω).toSCC a).carrier := by
        rw [← strongCluster_eq_scc_carrier]
        exact (mem_strongCluster ω a b).mpr (hall a b ha hb_inf)
      exact hb_scc.symm.trans ((Digraph.SCC.mem_carrier).mp hb_mem)
    · rintro rfl; rwa [scc_carrier_infinite_iff]

private lemma reaches_of_baseGraph_walk {ω : EdgeConfig} (hω : ω = fun _ ↦ true) :
    ∀ {a b : Vertex}, baseGraph.Walk a b → Reaches ω a b
  | _, _, .nil => reaches_refl ω _
  | _, _, .cons hadj w =>
    (reaches_of_adj ⟨hadj, by simp [hω]⟩).trans (reaches_of_baseGraph_walk hω w)

/-- When every directed edge is open, there is a unique infinite strong cluster. -/
theorem numInfStrongClusters_all_true : numInfStrongClusters (fun _ ↦ true) = 1 := by
  have hall : ∀ a b : Vertex, BiConnected (fun _ ↦ true) a b := fun a b ↦ by
    obtain ⟨w⟩ := baseGraph_connected a b
    exact ⟨reaches_of_baseGraph_walk rfl w, reaches_of_baseGraph_walk rfl w.reverse⟩
  have hinf : (Set.univ : Set Vertex).Infinite := Set.infinite_univ_iff.mpr
    (Infinite.of_injective (fun n : ℤ ↦ (fun _ : Fin 2 ↦ n : Vertex)) fun _ _ h ↦ congr_fun h 0)
  have h0 : (strongCluster (fun _ : DirEdge ↦ true) 0).Infinite := by
    have hfull : strongCluster (fun _ : DirEdge ↦ true) 0 = Set.univ := by
      ext b; simp only [mem_strongCluster, Set.mem_univ, iff_true]; exact hall 0 b
    rwa [hfull]
  exact (numInfStrongClusters_eq_one_iff _).mpr ⟨⟨0, h0⟩, fun a b _ _ ↦ hall a b⟩

end NumInfStrongClusters

/-! ### Finite-Box Induced Digraphs, Crossing Cluster Counts, and Triple Limits -/

section BoxLimitsAndMeasurability

/-- Induced subdigraph $\omega|_{B_r}$ on the finite box $B_r = \{x \in \mathbb{Z}^2 :
\max(|x_0|, |x_1|) \le r\}$. -/
def boxDigraph (r : ℕ) (ω : EdgeConfig) :
    Digraph (Combinatorics.Grid.intLInfBall (0 : Vertex) r) :=
  (toDigraph ω).induce (Combinatorics.Grid.intLInfBall (0 : Vertex) r : Set Vertex)

/-- Definitional unfolding of `boxDigraph`. -/
lemma boxDigraph_def (r : ℕ) (ω : EdgeConfig) : boxDigraph r ω =
    (toDigraph ω).induce (Combinatorics.Grid.intLInfBall (0 : Vertex) r : Set Vertex) := rfl

/-- Adjacency characterization in `boxDigraph r ω`. -/
@[simp, grind =]
theorem boxDigraph_adj (r : ℕ) (ω : EdgeConfig)
    (u v : Combinatorics.Grid.intLInfBall (0 : Vertex) r) :
    (boxDigraph r ω).Adj u v ↔ (toDigraph ω).Adj u.1 v.1 := by
  rw [boxDigraph_def, Digraph.induce_adj]

/-- Number $C(m, n, r)(\omega)$ of strongly connected components of $\omega|_{B_r}$ whose vertex
sets in $\mathbb{Z}^2$ intersect both $B_m$ and $B_n^c$. -/
noncomputable def boxCrossingClusters (m n r : ℕ) (ω : EdgeConfig) : ℕ :=
  {C : (boxDigraph r ω).SCC | ((Subtype.val '' C.carrier) ∩
    (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
    ((Subtype.val '' C.carrier) ∩
      (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.ncard

/-- Definitional unfolding of `boxCrossingClusters`. -/
lemma boxCrossingClusters_def (m n r : ℕ) (ω : EdgeConfig) : boxCrossingClusters m n r ω =
    {C : (boxDigraph r ω).SCC | ((Subtype.val '' C.carrier) ∩
      (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
      ((Subtype.val '' C.carrier) ∩
        (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.ncard := rfl

/-- Number of strongly connected components of `toDigraph ω` meeting both $B_m$ and $B_n^c$. -/
noncomputable def fullCrossingClusters (m n : ℕ) (ω : EdgeConfig) : ℕ :=
  {C : (toDigraph ω).SCC |
    (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
    (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.ncard

/-- Definitional unfolding of `fullCrossingClusters`. -/
lemma fullCrossingClusters_def (m n : ℕ) (ω : EdgeConfig) : fullCrossingClusters m n ω =
    {C : (toDigraph ω).SCC |
      (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
      (C.carrier ∩
        (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.ncard := rfl

/-- Number of infinite strongly connected components of `toDigraph ω` that intersect $B_m$. -/
noncomputable def infClustersMeetingBox (m : ℕ) (ω : EdgeConfig) : ℕ :=
  {C : (toDigraph ω).SCC | C.carrier.Infinite ∧
    (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}.ncard

/-- Definitional unfolding of `infClustersMeetingBox`. -/
lemma infClustersMeetingBox_def (m : ℕ) (ω : EdgeConfig) : infClustersMeetingBox m ω =
    {C : (toDigraph ω).SCC | C.carrier.Infinite ∧
      (C.carrier ∩
        (Combinatorics.Grid.intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}.ncard := rfl

private lemma finite_scc_meeting_box (m : ℕ) (ω : EdgeConfig) : {C : (toDigraph ω).SCC |
    (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}.Finite :=
  ((intLInfBall (0 : Vertex) m).finite_toSet.image (toDigraph ω).toSCC).subset
    fun _ ⟨v, hvC, hvm⟩ ↦ ⟨v, hvm, (Digraph.SCC.mem_carrier).mp hvC⟩

private lemma finite_fullCrossingClustersSet (m n : ℕ) (ω : EdgeConfig) :
    {C : (toDigraph ω).SCC | (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
      (C.carrier ∩ (intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.Finite :=
  (finite_scc_meeting_box m ω).subset fun _ h ↦ h.1

private lemma finite_infClustersMeetingBoxSet (m : ℕ) (ω : EdgeConfig) :
    {C : (toDigraph ω).SCC | C.carrier.Infinite ∧
      (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}.Finite :=
  (finite_scc_meeting_box m ω).subset fun _ h ↦ h.2

private lemma reaches_of_box_reaches {r : ℕ} {ω : EdgeConfig} {x y : intLInfBall (0 : Vertex) r}
    (h : ReflTransGen (boxDigraph r ω).Adj x y) : Reaches ω x.1 y.1 := by
  induction h with
  | refl => exact reaches_refl ω x.1
  | tail _ hbc ih => exact ih.trans (reaches_of_adj ((boxDigraph_adj r ω _ _).mp hbc))

private lemma exists_radius_reaches_box {ω : EdgeConfig} {u v : Vertex} (h : Reaches ω u v) :
    ∃ R : ℕ, ∀ r ≥ R, ∃ (hu : u ∈ intLInfBall (0 : Vertex) r) (hv : v ∈ intLInfBall (0 : Vertex) r),
      ReflTransGen (boxDigraph r ω).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [reaches_def] at h
  induction h with
  | refl =>
    refine ⟨intLInfNorm u, fun r hr ↦ ?_⟩
    have hu : u ∈ intLInfBall (0 : Vertex) r := by
      simpa [mem_intLInfBall, intLInfDist_zero_left] using hr
    exact ⟨hu, hu, .refl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨R₁, hR₁⟩ := ih; refine ⟨max R₁ (intLInfNorm c), fun r hr ↦ ?_⟩
    obtain ⟨hu, hb, hp⟩ := hR₁ r ((le_max_left R₁ _).trans hr)
    have hc : c ∈ intLInfBall (0 : Vertex) r := by
      simpa [mem_intLInfBall, intLInfDist_zero_left] using (le_max_right R₁ _).trans hr
    exact ⟨hu, hc, hp.tail ((boxDigraph_adj r ω ⟨b, hb⟩ ⟨c, hc⟩).mpr hbc)⟩

private lemma exists_radius_biConnected_box {ω : EdgeConfig} {u v : Vertex}
    (h : BiConnected ω u v) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (hu : u ∈ intLInfBall (0 : Vertex) r) (hv : v ∈ intLInfBall (0 : Vertex) r),
      ReflTransGen (boxDigraph r ω).Adj ⟨u, hu⟩ ⟨v, hv⟩ ∧
        ReflTransGen (boxDigraph r ω).Adj ⟨v, hv⟩ ⟨u, hu⟩ := by
  obtain ⟨R₁, hR₁⟩ := exists_radius_reaches_box h.1
  obtain ⟨R₂, hR₂⟩ := exists_radius_reaches_box h.2
  refine ⟨max R₁ R₂, fun r hr hu hv ↦ ?_⟩
  obtain ⟨_, _, h1⟩ := hR₁ r ((le_max_left R₁ R₂).trans hr)
  obtain ⟨_, _, h2⟩ := hR₂ r ((le_max_right R₁ R₂).trans hr)
  exact ⟨h1, h2⟩

private lemma exists_walk_of_reaches {ω : EdgeConfig} {u v : Vertex} (h : Reaches ω u v) :
    ∃ w : baseGraph.Walk u v, ∀ z ∈ w.support, Reaches ω u z ∧ Reaches ω z v := by
  rw [reaches_def] at h
  induction h with
  | refl =>
    refine ⟨SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
    obtain rfl : z = u := by simpa using hz
    exact ⟨reaches_refl ω z, reaches_refl ω z⟩
  | @tail b c hab hbc ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w.concat ((toDigraph_adj ω b c).mp hbc).1, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hzw | hzc
    · exact ⟨(hw z hzw).1, reaches_trans (hw z hzw).2 (reaches_of_adj hbc)⟩
    · rw [hzc]; exact ⟨reaches_trans hab (reaches_of_adj hbc), reaches_refl ω c⟩

private lemma mem_support_cast {G₁ G₂ : SimpleGraph Vertex} (h : G₁ = G₂) {u v z : Vertex}
    (w : G₁.Walk u v) (hz : z ∈ (h ▸ w).support) : z ∈ w.support := by subst h; exact hz

private lemma exists_sphere_biConnected_of_biConnected {ω : EdgeConfig} {n : ℕ} {u v : Vertex}
    (hu : u ∈ intLInfBall (0 : Vertex) n) (hv : v ∉ intLInfBall (0 : Vertex) n)
    (hbi : BiConnected ω u v) :
    ∃ w ∈ intLInfBall (0 : Vertex) (n + 1), w ∉ intLInfBall (0 : Vertex) n ∧ BiConnected ω u w := by
  obtain ⟨w0, hw0⟩ := exists_walk_of_reaches hbi.1
  have hbase : baseGraph = SimpleGraph.intLatticeGraph 2 := baseGraph_def
  obtain ⟨_, b, _, _, hb_supp, _, _, hb_sph⟩ :=
    SimpleGraph.exists_mem_intLInfSphere_adj_of_walk (hbase ▸ w0) hu hv
  obtain ⟨hub, hbv⟩ := hw0 b (mem_support_cast hbase w0 hb_supp)
  have hb_dist : intLInfDist (0 : Vertex) b = n + 1 := mem_intLInfSphere.mp hb_sph
  exact ⟨b, by rw [mem_intLInfBall, hb_dist], by rw [mem_intLInfBall, hb_dist]; omega,
    hub, reaches_trans hbv hbi.2⟩

private lemma eventually_boxCrossingClusters_eq_all (m n : ℕ) (ω : EdgeConfig) :
    ∀ᶠ r in Filter.atTop, boxCrossingClusters m n r ω = fullCrossingClusters m n ω := by
  classical
  let K : ℕ := max m (n + 1)
  let BK : Finset Vertex := intLInfBall (0 : Vertex) K
  let rad : Vertex × Vertex → ℕ := fun p ↦
    if h : BiConnected ω p.1 p.2 then (exists_radius_biConnected_box h).choose else 0
  let R0 : ℕ := max K ((BK ×ˢ BK).sup rad)
  rw [Filter.eventually_atTop]
  refine ⟨R0, fun r hr ↦ ?_⟩
  have hK_le_r : K ≤ r := (le_max_left K _).trans hr
  have hstab : ∀ {u v : Vertex}, u ∈ BK → v ∈ BK →
      ∀ (hur : u ∈ intLInfBall (0 : Vertex) r) (hvr : v ∈ intLInfBall (0 : Vertex) r),
      BiConnected ω u v → (boxDigraph r ω).toSCC ⟨u, hur⟩ = (boxDigraph r ω).toSCC ⟨v, hvr⟩ := by
    intro u v huK hvK hur hvr hbi
    have hrad : rad (u, v) ≤ r :=
      (Finset.le_sup (Finset.mem_product.mpr ⟨huK, hvK⟩)).trans ((le_max_right K _).trans hr)
    rw [show rad (u, v) = (exists_radius_biConnected_box hbi).choose from dite_eq_left hbi] at hrad
    obtain ⟨h1, h2⟩ := (exists_radius_biConnected_box hbi).choose_spec r hrad hur hvr
    exact Digraph.toSCC_eq_iff.mpr ⟨h1, h2⟩
  let Φ : (boxDigraph r ω).SCC → (toDigraph ω).SCC := fun C ↦
    (toDigraph ω).toSCC C.carrier_nonempty.some.1
  have hΦ_eq : ∀ {C : (boxDigraph r ω).SCC} {x : intLInfBall (0 : Vertex) r},
      x ∈ C.carrier → Φ C = (toDigraph ω).toSCC x.1 := fun {C x} hx ↦ by
    have hscc : (boxDigraph r ω).toSCC C.carrier_nonempty.some = (boxDigraph r ω).toSCC x := by
      rw [Digraph.SCC.mem_carrier.mp C.carrier_nonempty.some_mem, Digraph.SCC.mem_carrier.mp hx]
    obtain ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp hscc
    exact Digraph.toSCC_eq_iff.mpr ⟨reaches_of_box_reaches h1, reaches_of_box_reaches h2⟩
  have hΦ_sub : ∀ C : (boxDigraph r ω).SCC, Subtype.val '' C.carrier ⊆ (Φ C).carrier := by
    rintro C _ ⟨x, hx, rfl⟩; rw [Digraph.SCC.mem_carrier, hΦ_eq hx]
  let Ar : Set (boxDigraph r ω).SCC :=
    {C | ((Subtype.val '' C.carrier) ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
      ((Subtype.val '' C.carrier) ∩ (intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}
  let Ainf : Set (toDigraph ω).SCC :=
    {C | (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty ∧
      (C.carrier ∩ (intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}
  have himg_eq : Φ '' Ar = Ainf := by
    ext D; constructor
    · rintro ⟨C, ⟨⟨u, ⟨x, hx, rfl⟩, hum⟩, ⟨v, ⟨y, hy, rfl⟩, hvn⟩⟩, rfl⟩
      exact ⟨⟨x.1, hΦ_sub C ⟨x, hx, rfl⟩, hum⟩, ⟨y.1, hΦ_sub C ⟨y, hy, rfl⟩, hvn⟩⟩
    · rintro ⟨⟨u, huD, hum⟩, ⟨v, hvD, hvn⟩⟩
      have huK : u ∈ BK := Finset.mem_coe.mp (intLInfBall_mono 0 (le_max_left m (n + 1)) hum)
      have hur : u ∈ intLInfBall (0 : Vertex) r := intLInfBall_mono 0 hK_le_r huK
      have hbi_uv : BiConnected ω u v := (mem_strongCluster ω u v).mp (by
        rw [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier,
          Digraph.SCC.mem_carrier.mp huD, Digraph.SCC.mem_carrier.mp hvD])
      let C : (boxDigraph r ω).SCC := (boxDigraph r ω).toSCC ⟨u, hur⟩
      have huC : u ∈ Subtype.val '' C.carrier :=
        ⟨⟨u, hur⟩, Digraph.SCC.mem_carrier_self (boxDigraph r ω) ⟨u, hur⟩, rfl⟩
      have hDC : Φ C = D := by
        rw [hΦ_eq (Digraph.SCC.mem_carrier_self (boxDigraph r ω) ⟨u, hur⟩)]
        exact Digraph.SCC.mem_carrier.mp huD
      refine ⟨C, ⟨⟨u, huC, hum⟩, ?_⟩, hDC⟩
      by_cases hun : u ∈ intLInfBall (0 : Vertex) n
      · obtain ⟨w, hw_ball, hw_not, hbi_uw⟩ :=
          exists_sphere_biConnected_of_biConnected hun hvn hbi_uv
        have hwK : w ∈ BK := intLInfBall_mono 0 (le_max_right m (n + 1)) hw_ball
        have hwr : w ∈ intLInfBall (0 : Vertex) r := intLInfBall_mono 0 hK_le_r hwK
        have hscc_uw := (hstab huK hwK hur hwr hbi_uw).symm
        exact ⟨w, ⟨⟨w, hwr⟩, Digraph.SCC.mem_carrier.mpr hscc_uw, rfl⟩, hw_not⟩
      · exact ⟨u, huC, hun⟩
  have hinj : Set.InjOn Φ Ar := fun C₁ hC₁ C₂ hC₂ hΦeq ↦ by
    obtain ⟨u₁, ⟨x₁, hx₁, rfl⟩, hu₁m⟩ := hC₁.1
    obtain ⟨u₂, ⟨x₂, hx₂, rfl⟩, hu₂m⟩ := hC₂.1
    have hu₁K : x₁.1 ∈ BK := Finset.mem_coe.mp (intLInfBall_mono 0 (le_max_left m (n + 1)) hu₁m)
    have hu₂K : x₂.1 ∈ BK := Finset.mem_coe.mp (intLInfBall_mono 0 (le_max_left m (n + 1)) hu₂m)
    have hbi : BiConnected ω x₁.1 x₂.1 := (mem_strongCluster ω x₁.1 x₂.1).mp (by
      rw [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier, ← hΦ_eq hx₁, ← hΦ_eq hx₂, hΦeq])
    have hscc_box := hstab hu₁K hu₂K x₁.2 x₂.2 hbi
    rw [← Digraph.SCC.mem_carrier.mp hx₁, ← Digraph.SCC.mem_carrier.mp hx₂, hscc_box]
  have hAr_fin : Ar.Finite := Set.toFinite Ar
  change Ar.ncard = Ainf.ncard
  rw [← himg_eq, hinj.ncard_image]

/-- For `m < n` and any $\omega \in \mathbb{E}$, `boxCrossingClusters m n r ω` eventually equals
`fullCrossingClusters m n ω` as `r → ∞`. -/
theorem eventually_boxCrossingClusters_eq {m n : ℕ} (_hmn : m < n) (ω : EdgeConfig) :
    ∀ᶠ r in Filter.atTop, boxCrossingClusters m n r ω = fullCrossingClusters m n ω :=
  eventually_boxCrossingClusters_eq_all m n ω

/-- For `m < n` and any $\omega \in \mathbb{E}$, `boxCrossingClusters m n r ω` converges in
$\mathbb{N}$ to `fullCrossingClusters m n ω` as `r → ∞`. -/
theorem tendsto_boxCrossingClusters_atTop_r {m n : ℕ} (hmn : m < n) (ω : EdgeConfig) :
    Filter.Tendsto (fun r ↦ boxCrossingClusters m n r ω) Filter.atTop
      (nhds (fullCrossingClusters m n ω)) := by
  obtain ⟨r0, hr0⟩ := Filter.eventually_atTop.mp (eventually_boxCrossingClusters_eq hmn ω)
  exact tendsto_atTop_of_eventually_const hr0

/-- For `m < n` and any $\omega \in \mathbb{E}$, `(boxCrossingClusters m n r ω : ℕ∞)` converges
in $\mathbb{N}_\infty$ to `(fullCrossingClusters m n ω : ℕ∞)` as `r → ∞`. -/
theorem tendsto_boxCrossingClusters_coe_atTop_r {m n : ℕ} (hmn : m < n) (ω : EdgeConfig) :
    Filter.Tendsto (fun r ↦ (boxCrossingClusters m n r ω : ℕ∞)) Filter.atTop
      (nhds (fullCrossingClusters m n ω : ℕ∞)) :=
  (continuous_of_discreteTopology.tendsto (fullCrossingClusters m n ω)).comp
    (tendsto_boxCrossingClusters_atTop_r hmn ω)

/-- For fixed $m$ and $\omega$, $n \mapsto \mathrm{fullCrossingClusters}\;m\;n\;\omega$ is
non-increasing. -/
theorem antitone_fullCrossingClusters_right (m : ℕ) (ω : EdgeConfig) :
    Antitone (fun n ↦ fullCrossingClusters m n ω) := by
  intro n₁ n₂ hn
  dsimp only
  rw [fullCrossingClusters_def, fullCrossingClusters_def]
  refine Set.ncard_le_ncard (fun C hC ↦ ⟨hC.1, ?_⟩) (finite_fullCrossingClustersSet m n₁ ω)
  obtain ⟨v, hvC, hvn2⟩ := hC.2
  exact ⟨v, hvC, fun hvn1 ↦ hvn2 (intLInfBall_mono 0 hn hvn1)⟩

/-- For fixed $m$ and $\omega$, `fullCrossingClusters m n ω` eventually equals
`infClustersMeetingBox m ω` as `n → ∞`. -/
theorem eventually_fullCrossingClusters_eq (m : ℕ) (ω : EdgeConfig) :
    ∀ᶠ n in Filter.atTop, fullCrossingClusters m n ω = infClustersMeetingBox m ω := by
  classical
  let Mm := {C : (toDigraph ω).SCC |
    (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}
  have hMm_fin : Mm.Finite := finite_scc_meeting_box m ω
  let N_scc : (toDigraph ω).SCC → ℕ := fun C ↦
    if h : C.carrier.Finite then h.toFinset.sup intLInfNorm + 1 else 0
  let N0 : ℕ := hMm_fin.toFinset.sup N_scc
  rw [Filter.eventually_atTop]
  refine ⟨N0, fun n hn ↦ ?_⟩
  rw [fullCrossingClusters_def, infClustersMeetingBox_def]
  congr 1
  ext C
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hCm, v, hvC, hvn⟩; refine ⟨?_, hCm⟩; intro hCfin
    have hle : N_scc C ≤ N0 := Finset.le_sup (hMm_fin.mem_toFinset.mpr hCm)
    have hlt : intLInfNorm v < N_scc C := by
      have hsup : intLInfNorm v ≤ hCfin.toFinset.sup intLInfNorm :=
        Finset.le_sup (hCfin.mem_toFinset.mpr hvC)
      dsimp only [N_scc]; rw [dite_eq_left hCfin]; omega
    exact hvn (by rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left]; omega)
  · rintro ⟨hCinf, hCm⟩; refine ⟨hCm, ?_⟩
    by_contra hnot; rw [Set.not_nonempty_iff_eq_empty] at hnot
    exact hCinf ((intLInfBall (0 : Vertex) n).finite_toSet.subset fun x hx ↦ by
      by_contra hnx; exact hnot.subset ⟨hx, hnx⟩)

/-- For fixed $m$ and $\omega$, `fullCrossingClusters m n ω` converges in $\mathbb{N}$ to
`infClustersMeetingBox m ω` as `n → ∞`. -/
theorem tendsto_fullCrossingClusters_atTop_n (m : ℕ) (ω : EdgeConfig) :
    Filter.Tendsto (fun n ↦ fullCrossingClusters m n ω) Filter.atTop
      (nhds (infClustersMeetingBox m ω)) := by
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (eventually_fullCrossingClusters_eq m ω)
  exact tendsto_atTop_of_eventually_const hn0

/-- For fixed $m$ and $\omega$, `(fullCrossingClusters m n ω : ℕ∞)` converges in
$\mathbb{N}_\infty$ to `(infClustersMeetingBox m ω : ℕ∞)` as `n → ∞`. -/
theorem tendsto_fullCrossingClusters_coe_atTop_n (m : ℕ) (ω : EdgeConfig) :
    Filter.Tendsto (fun n ↦ (fullCrossingClusters m n ω : ℕ∞)) Filter.atTop
      (nhds (infClustersMeetingBox m ω : ℕ∞)) :=
  (continuous_of_discreteTopology.tendsto (infClustersMeetingBox m ω)).comp
    (tendsto_fullCrossingClusters_atTop_n m ω)

/-- For fixed $\omega$, $m \mapsto \mathrm{infClustersMeetingBox}\;m\;\omega$ is non-decreasing. -/
theorem monotone_infClustersMeetingBox (ω : EdgeConfig) :
    Monotone (fun m ↦ infClustersMeetingBox m ω) := by
  intro m₁ m₂ hm
  dsimp only
  rw [infClustersMeetingBox_def, infClustersMeetingBox_def]
  refine Set.ncard_le_ncard (fun C hC ↦ ⟨hC.1, ?_⟩) (finite_infClustersMeetingBoxSet m₂ ω)
  obtain ⟨v, hvC, hvm1⟩ := hC.2
  exact ⟨v, hvC, intLInfBall_mono 0 hm hvm1⟩

private lemma exists_box_meeting_scc {ω : EdgeConfig} (C : (toDigraph ω).SCC) :
    ∃ m : ℕ, (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty := by
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  exact ⟨intLInfNorm v, v, hv, by rw [Finset.mem_coe, mem_intLInfBall, intLInfDist_zero_left]⟩

/-- For every $\omega \in \mathbb{E}$, `(infClustersMeetingBox m ω : ℕ∞)` converges in
$\mathbb{N}_\infty$ to `numInfStrongClusters ω` as `m → ∞`. -/
theorem tendsto_infClustersMeetingBox_atTop (ω : EdgeConfig) :
    Filter.Tendsto (fun m ↦ (infClustersMeetingBox m ω : ℕ∞)) Filter.atTop
      (nhds (numInfStrongClusters ω)) := by
  classical
  let InfSet : Set (toDigraph ω).SCC := {C | C.carrier.Infinite}
  let Sm (m : ℕ) : Set (toDigraph ω).SCC :=
    {C | C.carrier.Infinite ∧ (C.carrier ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty}
  have hcast (m : ℕ) : (infClustersMeetingBox m ω : ℕ∞) = (Sm m).encard := by
    rw [infClustersMeetingBox_def, (finite_infClustersMeetingBoxSet m ω).cast_ncard_eq]
  simp_rw [hcast]
  rcases InfSet.finite_or_infinite with hfin | hinf
  · let M0 : ℕ := hfin.toFinset.sup fun C ↦ (exists_box_meeting_scc C).choose
    refine tendsto_atTop_of_eventually_const (i₀ := M0) fun m hm ↦ ?_
    rw [numInfStrongClusters_def]
    congr 1
    refine Set.Subset.antisymm (fun _ h ↦ h.1) fun C hC ↦ ⟨hC, ?_⟩
    have hmC : (exists_box_meeting_scc C).choose ≤ m :=
      (Finset.le_sup (f := fun C ↦ (exists_box_meeting_scc C).choose)
        (hfin.mem_toFinset.mpr hC)).trans hm
    obtain ⟨v, hvC, hvm⟩ := (exists_box_meeting_scc C).choose_spec
    exact ⟨v, hvC, intLInfBall_mono 0 hmC hvm⟩
  · rw [show numInfStrongClusters ω = ⊤ from hinf.encard_eq, ENat.tendsto_nhds_top_iff_natCast_lt]
    intro k
    obtain ⟨T, hTsub, hTcard⟩ := hinf.exists_subset_card_eq (k + 1)
    let M0 : ℕ := T.sup fun C ↦ (exists_box_meeting_scc C).choose
    rw [Filter.eventually_atTop]
    refine ⟨M0, fun m hm ↦ ?_⟩
    have hT_Sm : (T : Set (toDigraph ω).SCC) ⊆ Sm m := fun C hC ↦ by
      have hmC : (exists_box_meeting_scc C).choose ≤ m :=
        (Finset.le_sup (f := fun C ↦ (exists_box_meeting_scc C).choose) hC).trans hm
      obtain ⟨v, hvC, hvm⟩ := (exists_box_meeting_scc C).choose_spec
      exact ⟨hTsub hC, v, hvC, intLInfBall_mono 0 hmC hvm⟩
    have hle : ((k + 1 : ℕ) : ℕ∞) ≤ (Sm m).encard := by
      rw [← hTcard, ← Set.encard_coe_eq_coe_finsetCard T]
      exact Set.encard_le_encard hT_Sm
    exact lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self k)) hle

/-- For fixed $m$ and $\omega$, the inner limit
`limUnder atTop (fun r ↦ (boxCrossingClusters m n r ω : ℕ∞))` converges to
`(infClustersMeetingBox m ω : ℕ∞)` as `n → ∞`. -/
theorem tendsto_limUnder_boxCrossingClusters_atTop_n (m : ℕ) (ω : EdgeConfig) :
    Filter.Tendsto
      (fun n ↦ Filter.limUnder Filter.atTop (fun r ↦ (boxCrossingClusters m n r ω : ℕ∞)))
      Filter.atTop (nhds (infClustersMeetingBox m ω : ℕ∞)) := by
  refine (tendsto_fullCrossingClusters_coe_atTop_n m ω).congr' ?_
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  exact ⟨m + 1, fun n hn ↦
    ((tendsto_boxCrossingClusters_coe_atTop_r (Nat.lt_of_succ_le hn) ω).limUnder_eq).symm⟩

/-- For every $\omega \in \mathbb{E}$, the two-stage limit in $n$ and $r$ converges to
`numInfStrongClusters ω` as $m \to \infty$. -/
theorem tendsto_limUnder_limUnder_boxCrossingClusters_atTop_m (ω : EdgeConfig) :
    Filter.Tendsto
      (fun m ↦ Filter.limUnder Filter.atTop
        (fun n ↦ Filter.limUnder Filter.atTop (fun r ↦ (boxCrossingClusters m n r ω : ℕ∞))))
      Filter.atTop (nhds (numInfStrongClusters ω)) :=
  (tendsto_infClustersMeetingBox_atTop ω).congr fun m ↦
    ((tendsto_limUnder_boxCrossingClusters_atTop_n m ω).limUnder_eq).symm

/-- Triple-limit formula for $N_\omega$:
$N_\omega = \lim_{m \to \infty} \lim_{n \to \infty} \lim_{r \to \infty} C(m, n, r)(\omega)$. -/
theorem numInfStrongClusters_eq_triple_limUnder (ω : EdgeConfig) :
    numInfStrongClusters ω =
      Filter.limUnder Filter.atTop
        (fun m ↦ Filter.limUnder Filter.atTop
          (fun n ↦ Filter.limUnder Filter.atTop (fun r ↦ (boxCrossingClusters m n r ω : ℕ∞)))) :=
  (tendsto_limUnder_limUnder_boxCrossingClusters_atTop_m ω).limUnder_eq.symm

private lemma measurable_nat_of_depends_on_finset (S : Finset DirEdge) (f : EdgeConfig → ℕ)
    (hf : ∀ ω₁ ω₂ : EdgeConfig, (∀ e ∈ S, ω₁ e = ω₂ e) → f ω₁ = f ω₂) : Measurable f := by
  classical
  intro A _
  have heq : f ⁻¹' A =
      ⋃ (c : S → Bool) (_ : f (fun e ↦ if h : e ∈ S then c ⟨e, h⟩ else false) ∈ A),
        ⋂ e : S, (fun ω : EdgeConfig ↦ ω e.1) ⁻¹' {c e} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · intro hω; refine ⟨fun e ↦ ω e.1, ?_, fun _ ↦ rfl⟩
      rwa [hf _ ω (fun e he ↦ by dsimp only; exact dite_eq_left he)]
    · rintro ⟨c, hc, hωc⟩
      rwa [hf ω (fun e' ↦ if h : e' ∈ S then c ⟨e', h⟩ else false)
        (fun e he ↦ by rw [dite_eq_left he]; exact hωc ⟨e, he⟩)]
  rw [heq]; exact .iUnion fun _ ↦ .iUnion fun _ ↦
    .iInter fun e ↦ (measurableSet_singleton _).preimage (measurable_pi_apply e.1)

/-- For fixed $m, n, r$, `boxCrossingClusters m n r : EdgeConfig → ℕ` is measurable since it depends
only on the finitely many edges inside $B_r$. -/
theorem measurable_boxCrossingClusters (m n r : ℕ) : Measurable (boxCrossingClusters m n r) := by
  let B := intLInfBall (0 : Vertex) r
  let S : Finset DirEdge := (B ×ˢ B).subtype fun e ↦ baseGraph.Adj e.1 e.2
  refine measurable_nat_of_depends_on_finset S (boxCrossingClusters m n r) fun ω₁ ω₂ h ↦ ?_
  have hdig : boxDigraph r ω₁ = boxDigraph r ω₂ := by
    ext u v; simp only [boxDigraph_adj, toDigraph_adj]
    refine exists_congr fun hadj ↦ ?_
    rw [h _ (by simp only [S, Finset.mem_subtype, Finset.mem_product]; exact ⟨u.2, v.2⟩)]
  let count : Digraph (intLInfBall (0 : Vertex) r) → ℕ := fun D ↦
    {C : D.SCC | ((Subtype.val '' C.carrier) ∩ (intLInfBall (0 : Vertex) m : Set Vertex)).Nonempty
      ∧ ((Subtype.val '' C.carrier) ∩ (intLInfBall (0 : Vertex) n : Set Vertex)ᶜ).Nonempty}.ncard
  change count (boxDigraph r ω₁) = count (boxDigraph r ω₂)
  rw [hdig]

private lemma measurable_nat_of_eventually_eq {f : ℕ → EdgeConfig → ℕ} {g : EdgeConfig → ℕ}
    (hf : ∀ i, Measurable (f i)) (heq : ∀ ω, ∀ᶠ i in Filter.atTop, f i ω = g ω) :
    Measurable g := by
  intro A _
  have hpre : g ⁻¹' A = ⋃ R : ℕ, ⋂ (i : ℕ) (_ : R ≤ i), (f i) ⁻¹' A := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hω; obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (heq ω)
      exact ⟨R, fun i hi ↦ by rwa [hR i hi]⟩
    · rintro ⟨R₁, hR₁⟩; obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp (heq ω)
      have h1 := hR₁ (max R₁ R₂) (le_max_left R₁ R₂)
      rwa [← hR₂ (max R₁ R₂) (le_max_right R₁ R₂)]
  rw [hpre]; exact .iUnion fun _ ↦ .iInter fun i ↦ .iInter fun _ ↦ hf i trivial

/-- For fixed $m, n$, `fullCrossingClusters m n : EdgeConfig → ℕ` is measurable. -/
theorem measurable_fullCrossingClusters (m n : ℕ) : Measurable (fullCrossingClusters m n) :=
  measurable_nat_of_eventually_eq (fun r ↦ measurable_boxCrossingClusters m n r)
    (eventually_boxCrossingClusters_eq_all m n)

/-- For fixed $m$, `infClustersMeetingBox m : EdgeConfig → ℕ` is measurable. -/
theorem measurable_infClustersMeetingBox (m : ℕ) : Measurable (infClustersMeetingBox m) :=
  measurable_nat_of_eventually_eq (fun n ↦ measurable_fullCrossingClusters m n)
    (eventually_fullCrossingClusters_eq m)

/-- The infinite-cluster count `numInfStrongClusters : EdgeConfig → ℕ∞` is measurable. -/
theorem measurable_numInfStrongClusters : Measurable numInfStrongClusters := by
  refine ENat.measurable_iff.mpr fun k ↦ ?_
  have hpre : numInfStrongClusters ⁻¹' {(k : ℕ∞)} =
      ⋃ M : ℕ, ⋂ (m : ℕ) (_ : M ≤ m), (infClustersMeetingBox m) ⁻¹' {k} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hω; have ht := tendsto_infClustersMeetingBox_atTop ω; rw [hω] at ht
      exact Filter.eventually_atTop.mp (by
        simpa [eq_comm] using ht.eventually ((ENat.mem_nhds_natCast_iff k).mpr rfl))
    · rintro ⟨M, hM⟩
      exact tendsto_nhds_unique (tendsto_infClustersMeetingBox_atTop ω)
        (tendsto_atTop_of_eventually_const (i₀ := M) fun m hm ↦ congrArg Nat.cast (hM m hm))
  rw [hpre]; exact .iUnion fun _ ↦ .iInter fun m ↦ .iInter fun _ ↦
    (measurable_infClustersMeetingBox m) (measurableSet_singleton k)

/-- Event that every infinite strongly connected cluster of $\omega$ intersects the box $B_n$. -/
def allInfClustersMeetBoxEvent (n : ℕ) : Set EdgeConfig :=
  {ω | ∀ C : (toDigraph ω).SCC, C.carrier.Infinite →
    (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)).Nonempty}

/-- Definitional unfolding of `allInfClustersMeetBoxEvent`. -/
lemma allInfClustersMeetBoxEvent_def (n : ℕ) : allInfClustersMeetBoxEvent n =
    {ω | ∀ C : (toDigraph ω).SCC, C.carrier.Infinite →
      (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)).Nonempty} := rfl

/-- Membership characterization for `allInfClustersMeetBoxEvent`. -/
@[simp, grind =]
theorem mem_allInfClustersMeetBoxEvent (n : ℕ) (ω : EdgeConfig) :
    ω ∈ allInfClustersMeetBoxEvent n ↔ ∀ C : (toDigraph ω).SCC, C.carrier.Infinite →
      (C.carrier ∩ (Combinatorics.Grid.intLInfBall (0 : Vertex) n : Set Vertex)).Nonempty :=
  Iff.rfl

/-- `allInfClustersMeetBoxEvent n` is measurable for every $n \in \mathbb{N}$. -/
theorem measurableSet_allInfClustersMeetBoxEvent (n : ℕ) :
    MeasurableSet (allInfClustersMeetBoxEvent n) := by
  have heq : allInfClustersMeetBoxEvent n = ⋂ a : Vertex, (strongPercEvent a)ᶜ ∪
      ⋃ b ∈ intLInfBall (0 : Vertex) n, {ω : EdgeConfig | BiConnected ω a b} := by
    ext ω; simp only [mem_allInfClustersMeetBoxEvent, Set.mem_iInter, Set.mem_union,
      Set.mem_compl_iff, mem_strongPercEvent, Set.mem_iUnion, Set.mem_ofPred_eq,
      imp_iff_not_or.symm]
    constructor
    · intro h a ha
      obtain ⟨b, hbC, hbn⟩ := h ((toDigraph ω).toSCC a) ((scc_carrier_infinite_iff ω a).mpr ha)
      rw [← strongCluster_eq_scc_carrier] at hbC
      exact ⟨b, hbn, (mem_strongCluster ω a b).mp hbC⟩
    · intro h C hC; obtain ⟨a, ha⟩ := C.carrier_nonempty
      have ha_scc : (toDigraph ω).toSCC a = C := (Digraph.SCC.mem_carrier).mp ha
      obtain ⟨b, hbn, hbi⟩ := h a (by rw [← scc_carrier_infinite_iff, ha_scc]; exact hC)
      refine ⟨b, ?_, hbn⟩
      rw [← ha_scc, ← strongCluster_eq_scc_carrier]; exact (mem_strongCluster ω a b).mpr hbi
  rw [heq]; exact .iInter fun a ↦ (measurableSet_strongPercEvent a).compl.union
    (.biUnion (intLInfBall (0 : Vertex) n).countable_toSet fun b _ ↦ measurableSet_biConnected a b)

/-- `allInfClustersMeetBoxEvent n` is monotone in $n$. -/
theorem monotone_allInfClustersMeetBoxEvent : Monotone allInfClustersMeetBoxEvent :=
  fun _ _ hn _ hω C hC ↦ let ⟨v, hvC, hvn1⟩ := hω C hC; ⟨v, hvC, intLInfBall_mono 0 hn hvn1⟩

/-- For finite $k \in \mathbb{N}$, having exactly $k$ infinite strong clusters all of which meet
$B_n$ coincides with `{ω | numInfStrongClusters ω = (k : ℕ∞) ∧ infClustersMeetingBox n ω = k}`. -/
theorem inter_allInfClustersMeetBoxEvent_eq (k n : ℕ) :
    {ω | numInfStrongClusters ω = (k : ℕ∞) ∧ infClustersMeetingBox n ω = k} =
      {ω | numInfStrongClusters ω = (k : ℕ∞)} ∩ allInfClustersMeetBoxEvent n := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_allInfClustersMeetBoxEvent]
  constructor
  · rintro ⟨hk, hmeet⟩; refine ⟨hk, fun C hC ↦ ?_⟩
    let I : Set (toDigraph ω).SCC := {C' | C'.carrier.Infinite}
    let In : Set (toDigraph ω).SCC :=
      {C' | C'.carrier.Infinite ∧ (C'.carrier ∩ (intLInfBall (0 : Vertex) n : Set Vertex)).Nonempty}
    have hI_fin : I.Finite := Set.finite_of_encard_eq_coe hk
    have hI_ncard : I.ncard = k := Nat.cast_injective ((hI_fin.cast_ncard_eq).trans hk)
    have hIn_ncard : In.ncard = k := hmeet
    have heq_set : In = I := Set.eq_of_subset_of_ncard_le (fun _ h ↦ h.1) (by omega) hI_fin
    exact (heq_set ▸ hC : C ∈ In).2
  · rintro ⟨hk, hall⟩; refine ⟨hk, ?_⟩; rw [infClustersMeetingBox_def]
    have heq_set : {C : (toDigraph ω).SCC | C.carrier.Infinite ∧
        (C.carrier ∩ (intLInfBall (0 : Vertex) n : Set Vertex)).Nonempty} =
        {C : (toDigraph ω).SCC | C.carrier.Infinite} := by
      ext C; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall C h⟩⟩
    rw [heq_set]
    exact Nat.cast_injective
      (((Set.finite_of_encard_eq_coe hk).cast_ncard_eq).trans hk)

/-- For every $k, n \in \mathbb{N}$, the event `{ω | numInfStrongClusters ω = k} ∩
allInfClustersMeetBoxEvent n` is measurable. -/
theorem measurableSet_inter_allInfClustersMeetBoxEvent (k n : ℕ) :
    MeasurableSet ({ω | numInfStrongClusters ω = (k : ℕ∞)} ∩ allInfClustersMeetBoxEvent n) :=
  (measurable_numInfStrongClusters (measurableSet_singleton (k : ℕ∞))).inter
    (measurableSet_allInfClustersMeetBoxEvent n)

/-- For every $k \in \mathbb{N}$, $n \mapsto \{ \omega \mid N_\omega = k \} \cap
\mathrm{allInfClustersMeetBoxEvent}\;n$ is monotone. -/
theorem monotone_inter_allInfClustersMeetBoxEvent (k : ℕ) :
    Monotone fun n ↦ {ω | numInfStrongClusters ω = (k : ℕ∞)} ∩ allInfClustersMeetBoxEvent n :=
  fun _ _ hnm ↦ Set.inter_subset_inter_right _ (monotone_allInfClustersMeetBoxEvent hnm)

/-- For every finite $k \in \mathbb{N}$, the increasing union over $n \in \mathbb{N}$ of the events
`{ω | numInfStrongClusters ω = k} ∩ allInfClustersMeetBoxEvent n` equals
`{ω | numInfStrongClusters ω = k}`. -/
theorem iUnion_inter_allInfClustersMeetBoxEvent (k : ℕ) :
    (⋃ n : ℕ, {ω | numInfStrongClusters ω = (k : ℕ∞)} ∩ allInfClustersMeetBoxEvent n) =
      {ω | numInfStrongClusters ω = (k : ℕ∞)} := by
  classical
  ext ω; simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
    mem_allInfClustersMeetBoxEvent]
  constructor
  · rintro ⟨_, hk, _⟩; exact hk
  · intro hk
    have hfin : {C : (toDigraph ω).SCC | C.carrier.Infinite}.Finite :=
      Set.finite_of_encard_eq_coe hk
    let n := hfin.toFinset.sup fun C ↦ (exists_box_meeting_scc C).choose
    refine ⟨n, hk, fun C hC ↦ ?_⟩
    have hnC : (exists_box_meeting_scc C).choose ≤ n :=
      Finset.le_sup (f := fun C ↦ (exists_box_meeting_scc C).choose) (hfin.mem_toFinset.mpr hC)
    obtain ⟨v, hvC, hvm⟩ := (exists_box_meeting_scc C).choose_spec
    exact ⟨v, hvC, intLInfBall_mono 0 hnC hvm⟩

/-- Continuity of `lightningMeasure ε` along the increasing sequence
`{ω | numInfStrongClusters ω = k} ∩ allInfClustersMeetBoxEvent n` as $n \to \infty$. -/
theorem tendsto_lightningMeasure_inter_allInfClustersMeetBoxEvent (ε : ℝ) (k : ℕ) :
    Filter.Tendsto (fun n ↦ lightningMeasure ε
      ({ω | numInfStrongClusters ω = (k : ℕ∞)} ∩ allInfClustersMeetBoxEvent n))
      Filter.atTop (nhds (lightningMeasure ε {ω | numInfStrongClusters ω = (k : ℕ∞)})) := by
  have ht := tendsto_measure_iUnion_atTop (μ := lightningMeasure ε)
    (monotone_inter_allInfClustersMeetBoxEvent k)
  rwa [iUnion_inter_allInfClustersMeetBoxEvent k] at ht

end BoxLimitsAndMeasurability

/-! ### Lattice Translation Ergodicity and Almost Sure Constancy of $N_\omega$ -/

section Ergodicity

/-- Spatial lattice translation by $h \in \mathbb{Z}^2$ on edge configurations $\mathbb{E}$,
shifting each directed edge $(a, b) \mapsto (a + h, b + h)$. -/
def edgeShift (h : Vertex) (ω : EdgeConfig) : EdgeConfig :=
  fun e ↦ ω ⟨(e.1.1 + h, e.1.2 + h), by
    rw [baseGraph_adj]
    simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using (baseGraph_adj e.1.1 e.1.2).mp e.2⟩

/-- Definitional unfolding of `edgeShift`. -/
lemma edgeShift_def (h : Vertex) (ω : EdgeConfig) : edgeShift h ω =
    fun e ↦ ω ⟨(e.1.1 + h, e.1.2 + h), by
      rw [baseGraph_adj]
      simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using
        (baseGraph_adj e.1.1 e.1.2).mp e.2⟩ := rfl

/-- Evaluation of `edgeShift h ω` on a directed edge. -/
@[simp, grind =]
theorem edgeShift_apply (h : Vertex) (ω : EdgeConfig) {a b : Vertex} (hab : baseGraph.Adj a b)
    (hab' : baseGraph.Adj (a + h) (b + h)) :
    edgeShift h ω ⟨(a, b), hab⟩ = ω ⟨(a + h, b + h), hab'⟩ := rfl

/-- Spatial lattice shift on `EdgeConfig` is measurable. -/
theorem measurable_edgeShift (h : Vertex) : Measurable (edgeShift h) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _

private lemma baseGraph_adj_add_right {a b : Vertex} (h : Vertex) (hab : baseGraph.Adj a b) :
    baseGraph.Adj (a + h) (b + h) := by
  rw [baseGraph_adj] at hab ⊢; simpa only [Pi.add_apply, add_sub_add_right_eq_sub] using hab

/-- `edgeMap ε` intertwines `ProbabilityTheory.latticeShift` on vertex configurations with
`edgeShift` on edge configurations. -/
theorem edgeMap_latticeShift (ε : ℝ) (h : Vertex) (φ : VertexConfig) :
    edgeMap ε (ProbabilityTheory.latticeShift h φ) = edgeShift h (edgeMap ε φ) := by
  ext ⟨⟨a, b⟩, hab⟩; refine Bool.eq_iff_iff.mpr ?_
  rw [edgeMap_apply_eq_true, edgeShift_apply h (edgeMap ε φ) hab (baseGraph_adj_add_right h hab),
    edgeMap_apply_eq_true]
  simp only [ProbabilityTheory.latticeShift_apply]

private lemma reaches_edgeShift_iff (h : Vertex) (ω : EdgeConfig) (a b : Vertex) :
    Reaches (edgeShift h ω) a b ↔ Reaches ω (a + h) (b + h) := by
  constructor
  · intro hr; rw [reaches_def] at hr
    induction hr with
    | refl => exact reaches_refl ω (a + h)
    | @tail c d _ hcd ih =>
      obtain ⟨hadj, hω⟩ := (toDigraph_adj (edgeShift h ω) c d).mp hcd
      have hadj' := baseGraph_adj_add_right h hadj
      rw [edgeShift_apply h ω hadj hadj'] at hω
      exact ih.trans (reaches_of_adj ((toDigraph_adj ω (c + h) (d + h)).mpr ⟨hadj', hω⟩))
  · intro hr; rw [reaches_def] at hr
    suffices ∀ x : Vertex, ReflTransGen (toDigraph ω).Adj (a + h) x →
        Reaches (edgeShift h ω) a (x - h) by
      simpa only [add_sub_cancel_right] using this (b + h) hr
    intro x hx
    induction hx with
    | refl => simpa only [add_sub_cancel_right] using reaches_refl (edgeShift h ω) a
    | @tail c d _ hcd ih =>
      obtain ⟨hadj, hω⟩ := (toDigraph_adj ω c d).mp hcd
      have hadj' : baseGraph.Adj (c - h) (d - h) := by
        rw [baseGraph_adj] at hadj ⊢; simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using hadj
      have hω' : edgeShift h ω ⟨(c - h, d - h), hadj'⟩ = true := by
        rw [edgeShift_apply h ω hadj' (by simpa only [sub_add_cancel] using hadj)]
        simpa only [sub_add_cancel] using hω
      exact ih.trans (reaches_of_adj ((toDigraph_adj (edgeShift h ω) _ _).mpr ⟨hadj', hω'⟩))

private lemma biConnected_edgeShift_iff (h : Vertex) (ω : EdgeConfig) (a b : Vertex) :
    BiConnected (edgeShift h ω) a b ↔ BiConnected ω (a + h) (b + h) :=
  and_congr (reaches_edgeShift_iff h ω a b) (reaches_edgeShift_iff h ω b a)

/-- Spatial lattice translation preserves the number of infinite strongly connected clusters. -/
theorem numInfStrongClusters_edgeShift (h : Vertex) (ω : EdgeConfig) :
    numInfStrongClusters (edgeShift h ω) = numInfStrongClusters ω := by
  classical
  let toFun : (toDigraph (edgeShift h ω)).SCC → (toDigraph ω).SCC := fun C ↦
    (toDigraph ω).toSCC (C.carrier_nonempty.some + h)
  let invFun : (toDigraph ω).SCC → (toDigraph (edgeShift h ω)).SCC := fun D ↦
    (toDigraph (edgeShift h ω)).toSCC (D.carrier_nonempty.some - h)
  have hto_eq : ∀ a : Vertex, toFun ((toDigraph (edgeShift h ω)).toSCC a) =
      (toDigraph ω).toSCC (a + h) := fun a ↦ by
    let x := ((toDigraph (edgeShift h ω)).toSCC a).carrier_nonempty.some
    have hx : x ∈ ((toDigraph (edgeShift h ω)).toSCC a).carrier :=
      ((toDigraph (edgeShift h ω)).toSCC a).carrier_nonempty.some_mem
    rw [← strongCluster_eq_scc_carrier, mem_strongCluster, biConnected_edgeShift_iff] at hx
    have hx' : x + h ∈ strongCluster ω (a + h) := (mem_strongCluster ω (a + h) (x + h)).mpr hx
    rwa [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier] at hx'
  have hinv_eq : ∀ b : Vertex, invFun ((toDigraph ω).toSCC b) =
      (toDigraph (edgeShift h ω)).toSCC (b - h) := fun b ↦ by
    let y := ((toDigraph ω).toSCC b).carrier_nonempty.some
    have hy : y ∈ ((toDigraph ω).toSCC b).carrier :=
      ((toDigraph ω).toSCC b).carrier_nonempty.some_mem
    rw [← strongCluster_eq_scc_carrier, mem_strongCluster] at hy
    have hy' : BiConnected (edgeShift h ω) (b - h) (y - h) := by
      rw [biConnected_edgeShift_iff, sub_add_cancel, sub_add_cancel]; exact hy
    have hy'' : y - h ∈ strongCluster (edgeShift h ω) (b - h) :=
      (mem_strongCluster (edgeShift h ω) (b - h) (y - h)).mpr hy'
    rwa [strongCluster_eq_scc_carrier, Digraph.SCC.mem_carrier] at hy''
  let eSCC : (toDigraph (edgeShift h ω)).SCC ≃ (toDigraph ω).SCC :=
    { toFun := toFun, invFun := invFun
      left_inv := fun C ↦ by
        obtain ⟨a, ha⟩ := (toDigraph (edgeShift h ω)).toSCC_surjective C
        rw [← ha, hto_eq, hinv_eq, add_sub_cancel_right]
      right_inv := fun D ↦ by
        obtain ⟨b, hb⟩ := (toDigraph ω).toSCC_surjective D
        rw [← hb, hinv_eq, hto_eq, sub_add_cancel] }
  have hcarrier_eq : ∀ C : (toDigraph (edgeShift h ω)).SCC,
      (eSCC C).carrier = (fun x : Vertex ↦ x + h) '' C.carrier := fun C ↦ by
    obtain ⟨a, ha⟩ := (toDigraph (edgeShift h ω)).toSCC_surjective C; subst ha
    ext y; simp only [eSCC, Equiv.coe_fn_mk, hto_eq, Set.mem_image]
    constructor
    · intro hy; refine ⟨y - h, ?_, sub_add_cancel y h⟩
      rw [← strongCluster_eq_scc_carrier, mem_strongCluster, biConnected_edgeShift_iff,
        sub_add_cancel]
      rwa [← strongCluster_eq_scc_carrier, mem_strongCluster] at hy
    · rintro ⟨x, hx, rfl⟩; rw [← strongCluster_eq_scc_carrier, mem_strongCluster] at hx ⊢
      exact (biConnected_edgeShift_iff h ω a x).mp hx
  have hinf_iff : ∀ C : (toDigraph (edgeShift h ω)).SCC,
      C.carrier.Infinite ↔ (eSCC C).carrier.Infinite := fun C ↦ by
    rw [hcarrier_eq C]; exact (Set.infinite_image_iff (add_left_injective h).injOn).symm
  rw [numInfStrongClusters_def, numInfStrongClusters_def]
  exact Set.encard_congr
    { toFun := fun C ↦ ⟨eSCC C.1, (hinf_iff C.1).mp C.2⟩
      invFun := fun D ↦ ⟨eSCC.symm D.1, (hinf_iff (eSCC.symm D.1)).mpr
        (by rw [eSCC.apply_symm_apply D.1]; exact D.2)⟩
      left_inv := fun C ↦ Subtype.ext (eSCC.symm_apply_apply C.1)
      right_inv := fun D ↦ Subtype.ext (eSCC.apply_symm_apply D.1) }

/-- The vertex potential product measure `vertexMeasure` is ergodic under $\mathbb{Z}^2$ lattice
translations. -/
theorem isErgodicLatticeShift_vertexMeasure :
    ProbabilityTheory.IsErgodicLatticeShift 2 vertexMeasure := by
  rw [vertexMeasure_def]
  refine ⟨inferInstance, measurePreserving_latticeShift_infinitePi unitLebesgue, fun s hs hinv ↦ ?_⟩
  let ν₀ : Measure (Vertex → Unit) := Measure.dirac (fun _ ↦ ())
  have hEq : (ν₀.prod (Measure.infinitePi fun _ : Vertex ↦ unitLebesgue)) (Set.univ ×ˢ s) =
      (Measure.infinitePi fun _ : Vertex ↦ unitLebesgue) s := by
    rw [Measure.prod_prod, measure_univ, one_mul]
  rw [← hEq]
  exact prod_infinitePi_ergodic_zero_one (isErgodicLatticeShift_dirac_const 2 ()) unitLebesgue
    (MeasurableSet.univ.prod hs) fun h ↦ by
      ext ⟨_, g⟩; simpa [prodLatticeShift_apply] using congrArg (fun S ↦ g ∈ S) (hinv h)

/-- Every measurable `edgeShift`-invariant event on `EdgeConfig` has `lightningMeasure ε` equal to
`0` or `1`. -/
theorem lightningMeasure_eq_zero_or_one_of_edgeShift_invariant (ε : ℝ) {A : Set EdgeConfig}
    (hA : MeasurableSet A) (hinv : ∀ h : Vertex, edgeShift h ⁻¹' A = A) :
    lightningMeasure ε A = 0 ∨ lightningMeasure ε A = 1 := by
  let s : Set VertexConfig := edgeMap ε ⁻¹' A
  have hs : MeasurableSet s := measurable_edgeMap ε hA
  have hs_inv : ∀ h : Vertex, ProbabilityTheory.latticeShift h ⁻¹' s = s := fun h ↦ by
    ext φ; simpa only [s, Set.mem_preimage, edgeMap_latticeShift] using
      (congrArg (fun S ↦ edgeMap ε φ ∈ S) (hinv h)).to_iff
  rw [lightningMeasure_def, Measure.map_apply (measurable_edgeMap ε) hA]
  exact isErgodicLatticeShift_vertexMeasure.measure_eq_zero_or_one hs hs_inv

/-- By spatial translation ergodicity, `numInfStrongClusters` is almost surely constant under
`lightningMeasure ε` for every $\epsilon \in \mathbb{R}$. -/
theorem exists_numInfStrongClusters_ae_eq (ε : ℝ) :
    ∃ k : ℕ∞, ∀ᵐ ω ∂lightningMeasure ε, numInfStrongClusters ω = k := by
  let E : ℕ∞ → Set EdgeConfig := fun k ↦ {ω | numInfStrongClusters ω = k}
  have hE_m : ∀ k : ℕ∞, MeasurableSet (E k) :=
    fun k ↦ measurable_numInfStrongClusters (measurableSet_singleton k)
  have hE_01 : ∀ k : ℕ∞, lightningMeasure ε (E k) = 0 ∨ lightningMeasure ε (E k) = 1 := fun k ↦
    lightningMeasure_eq_zero_or_one_of_edgeShift_invariant ε (hE_m k) fun h ↦ by
      ext ω; simp [E, numInfStrongClusters_edgeShift]
  obtain ⟨k, hk0⟩ : ∃ k : ℕ∞, lightningMeasure ε (E k) ≠ 0 := by
    by_contra hnot; push Not at hnot
    have h0 := measure_iUnion_null hnot
    rw [show (⋃ k : ℕ∞, E k) = Set.univ from by ext ω; simp [E], measure_univ] at h0
    exact one_ne_zero h0
  refine ⟨k, ?_⟩
  rw [ae_iff]
  have hcompl := measure_compl (hE_m k) (measure_ne_top (lightningMeasure ε) (E k))
  rw [(hE_01 k).resolve_left hk0, measure_univ, tsub_self] at hcompl
  simpa only [E, Set.compl_ofPred] using hcompl

end Ergodicity

/-! ### Section 5, Example 5.1 (``): Source-Sink Configuration -/

section SourceSinkExample

/-- Deterministic edge configuration on $\mathbb{Z}^2$ with horizontal source on $y = 2$,
horizontal sink on $y = 1$, and downward vertical bridges $(x, 2) \to (x, 1)$ whenever $4 \mid x$.
It has no infinite strong cluster, yet adding the single upward edge $(0, 1) \to (0, 2)$ creates
an infinite strong cluster covering $\{y = 1\} \cup \{y = 2\}$. -/
def sourceSinkConfig : EdgeConfig := fun e ↦
  let u := e.1.1; let v := e.1.2
  decide (
    (u 1 = 2 ∧ v 1 = 2 ∧ ((0 ≤ u 0 ∧ v 0 = u 0 + 1) ∨ (u 0 ≤ 0 ∧ v 0 = u 0 - 1))) ∨
    (u 1 = 1 ∧ v 1 = 1 ∧ ((0 ≤ v 0 ∧ u 0 = v 0 + 1) ∨ (v 0 ≤ 0 ∧ u 0 = v 0 - 1))) ∨
    (u 1 = 2 ∧ v 1 = 1 ∧ v 0 = u 0 ∧ 4 ∣ u 0))

/-- Definitional unfolding of `sourceSinkConfig`. -/
lemma sourceSinkConfig_def : sourceSinkConfig = fun e ↦ let u := e.1.1; let v := e.1.2
    decide ((u 1 = 2 ∧ v 1 = 2 ∧ ((0 ≤ u 0 ∧ v 0 = u 0 + 1) ∨ (u 0 ≤ 0 ∧ v 0 = u 0 - 1))) ∨
      (u 1 = 1 ∧ v 1 = 1 ∧ ((0 ≤ v 0 ∧ u 0 = v 0 + 1) ∨ (v 0 ≤ 0 ∧ u 0 = v 0 - 1))) ∨
      (u 1 = 2 ∧ v 1 = 1 ∧ v 0 = u 0 ∧ 4 ∣ u 0)) := rfl

private lemma baseGraph_adj_of_sourceSinkPred {u v : Vertex}
    (h : (u 1 = 2 ∧ v 1 = 2 ∧ ((0 ≤ u 0 ∧ v 0 = u 0 + 1) ∨ (u 0 ≤ 0 ∧ v 0 = u 0 - 1))) ∨
      (u 1 = 1 ∧ v 1 = 1 ∧ ((0 ≤ v 0 ∧ u 0 = v 0 + 1) ∨ (v 0 ≤ 0 ∧ u 0 = v 0 - 1))) ∨
      (u 1 = 2 ∧ v 1 = 1 ∧ v 0 = u 0 ∧ 4 ∣ u 0)) :
    baseGraph.Adj u v := by
  rw [baseGraph_adj, Fin.sum_univ_two]
  rcases h with ⟨h1, h2, h0⟩ | ⟨h1, h2, h0⟩ | ⟨h1, h2, h0, _⟩
  · rcases h0 with ⟨_, h0'⟩ | ⟨_, h0'⟩ <;> simp only [h1, h2, h0'] <;> norm_num
  · rcases h0 with ⟨_, h0'⟩ | ⟨_, h0'⟩ <;> simp only [h1, h2, h0'] <;> norm_num
  · simp only [h1, h2, h0]; norm_num

private lemma sourceSinkConfig_adj_iff (u v : Vertex) :
    (toDigraph sourceSinkConfig).Adj u v ↔
      (u 1 = 2 ∧ v 1 = 2 ∧ ((0 ≤ u 0 ∧ v 0 = u 0 + 1) ∨ (u 0 ≤ 0 ∧ v 0 = u 0 - 1))) ∨
      (u 1 = 1 ∧ v 1 = 1 ∧ ((0 ≤ v 0 ∧ u 0 = v 0 + 1) ∨ (v 0 ≤ 0 ∧ u 0 = v 0 - 1))) ∨
      (u 1 = 2 ∧ v 1 = 1 ∧ v 0 = u 0 ∧ 4 ∣ u 0) := by
  rw [toDigraph_adj]
  constructor
  · rintro ⟨_, hω⟩; simpa [sourceSinkConfig_def] using hω
  · intro h; refine ⟨baseGraph_adj_of_sourceSinkPred h, ?_⟩; simpa [sourceSinkConfig_def] using h

private def sourceSinkRank (v : Vertex) : ℤ :=
  if v 1 = 2 then -(v 0).natAbs else (v 0).natAbs

private lemma sourceSink_reaches_rank {a b : Vertex} (h : Reaches sourceSinkConfig a b) :
    b 1 ≤ a 1 ∧ (a 1 = b 1 → a = b ∨ sourceSinkRank b < sourceSinkRank a) := by
  rw [reaches_def] at h
  induction h with
  | refl => exact ⟨le_rfl, fun _ ↦ Or.inl rfl⟩
  | @tail c d _ hcd ih =>
    have hadj := (sourceSinkConfig_adj_iff c d).mp hcd
    have hcd_le : d 1 ≤ c 1 := by
      rcases hadj with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega
    refine ⟨hcd_le.trans ih.1, fun had ↦ Or.inr ?_⟩
    have hac : a 1 = c 1 := by omega
    have hrank_cd : sourceSinkRank d < sourceSinkRank c := by
      rcases hadj with ⟨h1, h2, h0⟩ | ⟨h1, h2, h0⟩ | ⟨h1, h2, _⟩
      · simp only [sourceSinkRank, h1, h2, ↓reduceIte]; rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp only [sourceSinkRank, h1, h2]; rcases h0 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · omega
    rcases ih.2 hac with rfl | hrank_ac
    · exact hrank_cd
    · exact hrank_cd.trans hrank_ac

/-- The deterministic source-sink configuration `sourceSinkConfig` has no infinite strongly
connected clusters. -/
theorem numInfStrongClusters_sourceSinkConfig : numInfStrongClusters sourceSinkConfig = 0 := by
  rw [numInfStrongClusters_eq_zero_iff]
  refine fun a ↦ (Set.finite_singleton a).subset fun b hb ↦ ?_
  rw [mem_strongCluster, biConnected_iff] at hb
  have h1 := sourceSink_reaches_rank hb.1; have h2 := sourceSink_reaches_rank hb.2
  have heq1 : a 1 = b 1 := le_antisymm h2.1 h1.1
  rcases h1.2 heq1 with rfl | hr1
  · rfl
  · rcases h2.2 heq1.symm with hba | hr2
    · exact hba
    · exact False.elim (lt_asymm hr1 hr2)

/-- The upward edge `(0, 1) → (0, 2)` toggled to create an infinite strong cluster from
`sourceSinkConfig`. -/
def sourceSinkUpEdge : DirEdge := ⟨(![0, 1], ![0, 2]), by decide⟩

/-- Edge configuration obtained from `sourceSinkConfig` by opening only `sourceSinkUpEdge`. -/
noncomputable def sourceSinkPlusOneConfig : EdgeConfig :=
  ProbabilityTheory.setCoord sourceSinkConfig sourceSinkUpEdge true

/-- Definitional unfolding of `sourceSinkPlusOneConfig`. -/
lemma sourceSinkPlusOneConfig_def :
    sourceSinkPlusOneConfig = ProbabilityTheory.setCoord sourceSinkConfig sourceSinkUpEdge true :=
  rfl

/-- `sourceSinkUpEdge` is closed in `sourceSinkConfig`. -/
theorem sourceSinkConfig_sourceSinkUpEdge : sourceSinkConfig sourceSinkUpEdge = false := by
  decide

private lemma vertex_eq_vec2 (v : Vertex) : v = ![v 0, v 1] := by
  ext i; fin_cases i <;> rfl

private lemma sourceSinkPlusOne_adj_of_sourceSink {u v : Vertex}
    (h : (toDigraph sourceSinkConfig).Adj u v) :
    (toDigraph sourceSinkPlusOneConfig).Adj u v :=
  toDigraph_mono (ProbabilityTheory.le_setCoord_true sourceSinkConfig sourceSinkUpEdge) h

private lemma sourceSinkPlusOne_top_right (k : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    Reaches sourceSinkPlusOneConfig ![x, 2] ![x + k, 2] := by
  induction k with
  | zero => simpa using reaches_refl sourceSinkPlusOneConfig ![x, 2]
  | succ k ih =>
    refine ih.trans (reaches_of_adj (sourceSinkPlusOne_adj_of_sourceSink
      ((sourceSinkConfig_adj_iff _ _).mpr
        (Or.inl ⟨rfl, rfl, Or.inl ⟨by simp; omega, by simp; ring⟩⟩))))

private lemma sourceSinkPlusOne_top_left (k : ℕ) (x : ℤ) (hx : x ≤ 0) :
    Reaches sourceSinkPlusOneConfig ![x, 2] ![x - k, 2] := by
  induction k with
  | zero => simpa using reaches_refl sourceSinkPlusOneConfig ![x, 2]
  | succ k ih =>
    refine ih.trans (reaches_of_adj (sourceSinkPlusOne_adj_of_sourceSink
      ((sourceSinkConfig_adj_iff _ _).mpr
        (Or.inl ⟨rfl, rfl, Or.inr ⟨by simp; omega, by simp; ring⟩⟩))))

private lemma sourceSinkPlusOne_bot_left (k : ℕ) (x : ℤ) (hx : 0 ≤ x) :
    Reaches sourceSinkPlusOneConfig ![x + k, 1] ![x, 1] := by
  induction k with
  | zero => simpa using reaches_refl sourceSinkPlusOneConfig ![x, 1]
  | succ k ih =>
    refine (reaches_of_adj (sourceSinkPlusOne_adj_of_sourceSink
      ((sourceSinkConfig_adj_iff _ _).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨by simp; omega, by simp; ring⟩⟩))))).trans ih

private lemma sourceSinkPlusOne_bot_right (k : ℕ) (x : ℤ) (hx : x ≤ 0) :
    Reaches sourceSinkPlusOneConfig ![x - k, 1] ![x, 1] := by
  induction k with
  | zero => simpa using reaches_refl sourceSinkPlusOneConfig ![x, 1]
  | succ k ih =>
    refine (reaches_of_adj (sourceSinkPlusOne_adj_of_sourceSink
      ((sourceSinkConfig_adj_iff _ _).mpr
        (Or.inr (Or.inl ⟨rfl, rfl, Or.inr ⟨by simp; omega, by simp; ring⟩⟩))))).trans ih

private lemma sourceSinkPlusOne_drop_four (x : ℤ) :
    (toDigraph sourceSinkPlusOneConfig).Adj ![4 * x, 2] ![4 * x, 1] :=
  sourceSinkPlusOne_adj_of_sourceSink ((sourceSinkConfig_adj_iff _ _).mpr
    (Or.inr (Or.inr ⟨rfl, rfl, rfl, dvd_mul_right 4 x⟩)))

private lemma sourceSinkPlusOne_up_zero :
    (toDigraph sourceSinkPlusOneConfig).Adj ![0, 1] ![0, 2] := by
  rw [toDigraph_adj]
  exact ⟨sourceSinkUpEdge.2, by
    rw [sourceSinkPlusOneConfig_def]
    exact ProbabilityTheory.setCoord_same sourceSinkConfig sourceSinkUpEdge true⟩

private lemma sourceSinkPlusOne_biConnected_origin_top (v : Vertex) (hv : v 1 = 1 ∨ v 1 = 2) :
    BiConnected sourceSinkPlusOneConfig ![0, 2] v := by
  rw [vertex_eq_vec2 v]; generalize hv0 : v 0 = x
  have hto_top : ∀ y : ℤ, Reaches sourceSinkPlusOneConfig ![0, 2] ![y, 2] := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · simpa only [show (0 : ℤ) + (y.natAbs : ℤ) = y by omega] using
        sourceSinkPlusOne_top_right y.natAbs 0 le_rfl
    · simpa only [show (0 : ℤ) - (y.natAbs : ℤ) = y by omega] using
        sourceSinkPlusOne_top_left y.natAbs 0 le_rfl
  have hbot_to_zero : ∀ y : ℤ, Reaches sourceSinkPlusOneConfig ![y, 1] ![0, 1] := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · simpa only [show (0 : ℤ) + (y.natAbs : ℤ) = y by omega] using
        sourceSinkPlusOne_bot_left y.natAbs 0 le_rfl
    · simpa only [show (0 : ℤ) - (y.natAbs : ℤ) = y by omega] using
        sourceSinkPlusOne_bot_right y.natAbs 0 le_rfl
  have htop_to_bot : ∀ y : ℤ, Reaches sourceSinkPlusOneConfig ![y, 2] ![0, 1] := fun y ↦ by
    rcases le_total 0 y with hy | hy
    · have h1 : Reaches sourceSinkPlusOneConfig ![y, 2] ![4 * y, 2] := by
        simpa only [show y + ((3 * y.natAbs : ℕ) : ℤ) = 4 * y by omega] using
          sourceSinkPlusOne_top_right (3 * y.natAbs) y hy
      exact h1.trans ((reaches_of_adj (sourceSinkPlusOne_drop_four y)).trans (hbot_to_zero (4 * y)))
    · have h1 : Reaches sourceSinkPlusOneConfig ![y, 2] ![4 * y, 2] := by
        simpa only [show y - ((3 * y.natAbs : ℕ) : ℤ) = 4 * y by omega] using
          sourceSinkPlusOne_top_left (3 * y.natAbs) y hy
      exact h1.trans ((reaches_of_adj (sourceSinkPlusOne_drop_four y)).trans (hbot_to_zero (4 * y)))
  rcases hv with hv1 | hv2
  · rw [hv1, biConnected_iff]; constructor
    · refine reaches_trans (hto_top (4 * x)) (reaches_trans
        (reaches_of_adj (sourceSinkPlusOne_drop_four x)) ?_)
      rcases le_total 0 x with hx | hx
      · simpa only [show x + ((3 * x.natAbs : ℕ) : ℤ) = 4 * x by omega] using
          sourceSinkPlusOne_bot_left (3 * x.natAbs) x hx
      · simpa only [show x - ((3 * x.natAbs : ℕ) : ℤ) = 4 * x by omega] using
          sourceSinkPlusOne_bot_right (3 * x.natAbs) x hx
    · exact (hbot_to_zero x).trans (reaches_of_adj sourceSinkPlusOne_up_zero)
  · rw [hv2]
    exact ⟨hto_top x, (htop_to_bot x).trans (reaches_of_adj sourceSinkPlusOne_up_zero)⟩

private lemma sourceSinkPlusOne_reaches_of_not_lines {a b : Vertex}
    (ha : a 1 ≠ 1 ∧ a 1 ≠ 2) (h : Reaches sourceSinkPlusOneConfig a b) : b = a := by
  rw [reaches_def] at h
  induction h with
  | refl => rfl
  | @tail c d _ hcd ih =>
    subst ih; exfalso
    obtain ⟨hadj, hω⟩ := (toDigraph_adj sourceSinkPlusOneConfig c d).mp hcd
    by_cases heq : (⟨(c, d), hadj⟩ : DirEdge) = sourceSinkUpEdge
    · exact ha.1 (by simpa [sourceSinkUpEdge] using congr_arg (fun e : DirEdge ↦ e.1.1 1) heq)
    · rw [sourceSinkPlusOneConfig_def, ProbabilityTheory.setCoord_of_ne _ _ heq] at hω
      rcases (sourceSinkConfig_adj_iff c d).mp ((toDigraph_adj _ _ _).mpr ⟨hadj, hω⟩) with
        ⟨hc2, _⟩ | ⟨hc1, _⟩ | ⟨hc2, _⟩
      · exact ha.2 hc2
      · exact ha.1 hc1
      · exact ha.2 hc2

/-- Adding the single edge `sourceSinkUpEdge` (`(0, 1) → (0, 2)`) to `sourceSinkConfig` creates a
unique infinite strongly connected cluster. -/
theorem numInfStrongClusters_sourceSinkPlusOneConfig :
    numInfStrongClusters sourceSinkPlusOneConfig = 1 := by
  refine (numInfStrongClusters_eq_one_iff sourceSinkPlusOneConfig).mpr ⟨⟨![0, 2], ?_⟩, ?_⟩
  · refine (Set.infinite_range_of_injective (f := fun n : ℕ ↦ ![(n : ℤ), 2]) fun m n h ↦ by
      simpa using congr_fun h 0).mono ?_
    rintro _ ⟨n, rfl⟩
    exact (mem_strongCluster _ _ _).mpr
      (sourceSinkPlusOne_biConnected_origin_top ![(n : ℤ), 2] (Or.inr rfl))
  · intro a b ha hb
    have hline : ∀ v, (strongCluster sourceSinkPlusOneConfig v).Infinite → v 1 = 1 ∨ v 1 = 2 := by
      intro v hv; by_contra hnot; push Not at hnot
      exact hv ((Set.finite_singleton v).subset fun c hc ↦
        sourceSinkPlusOne_reaches_of_not_lines hnot ((mem_strongCluster _ _ _).mp hc).1)
    exact biConnected_trans
      (biConnected_symm (sourceSinkPlusOne_biConnected_origin_top a (hline a ha)))
      (sourceSinkPlusOne_biConnected_origin_top b (hline b hb))

end SourceSinkExample

end Papers.arxiv_2101_09383
