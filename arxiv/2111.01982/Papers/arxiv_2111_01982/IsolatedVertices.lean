module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Lanchier, Axel La Salle, "First and
   second moments of the size distribution of bond percolation clusters on regular graphs",
   arXiv:2111.01982, https://arxiv.org/abs/2111.01982. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_01982.Model
public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Isolated-Vertex Moment Bounds for Bond Percolation on Regular Graphs

This module formalizes Section 4 of Nicolas Lanchier and Axel La Salle,
*"First and second moments of the size distribution of bond percolation clusters on regular
graphs"* (`arXiv:2111.01982`), establishing universal upper bounds on the first and second moments
of the open bond cluster size $S = \mathrm{card}(\mathscr{C}_x)$ on a finite connected
$D$-regular graph $G = (V, E)$ with $N = |V|$ vertices and edge-openness probability $p \in [0, 1]$
(with $q = 1 - p$), which are sharp when $p$ is close to $1$.

## Main declarations

- `Papers.arxiv_2111_01982.allIncidentClosed`: the event $B_y$ that every edge incident to $y$
  is closed (`false`), with `allIncidentClosed_def`, `mem_allIncidentClosed`, and
  `measurableSet_allIncidentClosed`.
- `Papers.arxiv_2111_01982.bondMeasure_real_allIncidentClosed` and
  `Papers.arxiv_2111_01982.bondMeasure_real_union_allIncidentClosed_ge`: exact probability
  $\mathbb{P}(B_y) = q^D$ and inclusion–exclusion lower bound
  $\mathbb{P}(B_y \cup B_z) \ge 2q^D - q^{2D - 1}$ for distinct vertices $y \ne z$.
- `Papers.arxiv_2111_01982.allIncidentClosed_subset_compl_bondConnEvent`,
  `Papers.arxiv_2111_01982.bondMeasure_real_compl_bondConnEvent_ge`, and
  `Papers.arxiv_2111_01982.bondMeasure_real_inter_bondConnEvent_le`: disconnection inclusions
  $B_y \subseteq \{x \not\leftrightarrow y\}$ for $y \ne x$ and two-point and three-point
  connectivity upper bounds.
- `Papers.arxiv_2111_01982.integral_clusterSize_pow_eq_sum`,
  `Papers.arxiv_2111_01982.integral_clusterSize_eq_sum_bondTwoPoint`, and
  `Papers.arxiv_2111_01982.integral_clusterSize_sq_eq_sum_inter`: moment expansions of
  $\mathbb{E}[S^k]$ ($k \ge 1$, $k = 1$, and $k = 2$) into connectivity probabilities.
- `Papers.arxiv_2111_01982.isolated_vertices_moment_bounds_at`,
  `Papers.arxiv_2111_01982.isolated_vertices_moment_bounds`, and
  `Papers.arxiv_2111_01982.isolated_vertices_moment_bounds_zpow`: per-vertex and uniform-vertex
  first- and second-moment upper bounds for bond percolation clusters.

## Source correspondence

- `lanchier_lasalle.tex`:
  - Moment expansion `\eqref{eq:plarge-1}`: `integral_clusterSize_pow_eq_sum`,
    `integral_clusterSize_eq_sum_bondTwoPoint`, `integral_clusterSize_sq_eq_sum_inter`.
  - Isolated-vertex event $B_y$ and probability bounds `\eqref{eq:plarge-2}`: `allIncidentClosed`,
    `bondMeasure_real_allIncidentClosed`, `bondMeasure_real_union_allIncidentClosed_ge`.
  - Disconnection inclusion and bounds `\eqref{eq:plarge-4}`:
    `allIncidentClosed_subset_compl_bondConnEvent`, `bondMeasure_real_compl_bondConnEvent_ge`,
    `bondMeasure_real_inter_bondConnEvent_le`.
  - Theorem 2: `isolated_vertices_moment_bounds_at`,
    `isolated_vertices_moment_bounds`, `isolated_vertices_moment_bounds_zpow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

open MeasureTheory ProbabilityTheory SimpleGraph

/-! ### 1. Isolated-vertex events and probability bounds -/

section IsolatedVertexEvents

/-- Event $B_y$ that all edges of $G$ incident to vertex $y$ are closed (`false`) under $\omega$. -/
def allIncidentClosed {V : Type*} (G : SimpleGraph V) (y : V) : Set (G.edgeSet → Bool) :=
  {ω | ∀ e ∈ G.incidenceSet y, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = false}

/-- Definitional expansion of `allIncidentClosed`. -/
theorem allIncidentClosed_def {V : Type*} (G : SimpleGraph V) (y : V) :
    allIncidentClosed G y =
      {ω | ∀ e ∈ G.incidenceSet y, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = false} := rfl

/-- Membership characterization of `allIncidentClosed G y`. -/
@[simp, grind =]
theorem mem_allIncidentClosed {V : Type*} (G : SimpleGraph V) (y : V) (ω : G.edgeSet → Bool) :
    ω ∈ allIncidentClosed G y ↔
      ∀ e ∈ G.incidenceSet y, ∃ he : e ∈ G.edgeSet, ω ⟨e, he⟩ = false := Iff.rfl

/-- For any vertex $y$ with countable incidence set, the event `allIncidentClosed G y` is
measurable. -/
theorem measurableSet_allIncidentClosed {V : Type*} (G : SimpleGraph V) (y : V)
    [Countable (G.incidenceSet y)] :
    MeasurableSet (allIncidentClosed G y) := by
  have heq : allIncidentClosed G y =
      ⋂ e : G.incidenceSet y,
        {ω : G.edgeSet → Bool | ω ⟨e.1, G.incidenceSet_subset y e.2⟩ = false} := by
    ext ω
    simp only [mem_allIncidentClosed, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
    exact ⟨fun h e he ↦
      let ⟨_, hω⟩ := h e he
      hω,
      fun h e he ↦ ⟨G.incidenceSet_subset y he, h e he⟩⟩
  rw [heq]
  exact MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton false).preimage (measurable_pi_apply _)

private lemma bondMeasure_real_forall_false {V : Type*} (G : SimpleGraph V) (p : unitInterval)
    (S : Set G.edgeSet) [Fintype S] :
    (G.bondMeasure p).real {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = false} =
      (1 - (p : ℝ)) ^ Fintype.card S := by
  have hpre : {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = false} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ false} : Set (S → Bool)) := by
    ext ω
    simp [Set.domRestrict, funext_iff]
  have hm : Measurable (S.domRestrict : (G.edgeSet → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  rw [hpre, G.bondMeasure_def, ProbabilityTheory.bernoulliHomMeasure_def,
    ← map_measureReal_apply hm (measurableSet_singleton _),
    ProbabilityTheory.map_domRestrict_bernoulliProdMeasure,
    ProbabilityTheory.bernoulliProdMeasure_real_singleton]
  simp

/-- On a finite $D$-regular graph, the event `allIncidentClosed G y` has probability
$(1 - p)^D$. -/
theorem bondMeasure_real_allIncidentClosed {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (p : unitInterval) (y : V) :
    (G.bondMeasure p).real (allIncidentClosed G y) = (1 - (p : ℝ)) ^ D := by
  let S : Set G.edgeSet := {e : G.edgeSet | (e : Sym2 V) ∈ G.incidenceSet y}
  let eEquiv : S ≃ G.incidenceSet y :=
    { toFun := fun e ↦ ⟨e.1.1, e.2⟩
      invFun := fun e ↦ ⟨⟨e.1, G.incidenceSet_subset y e.2⟩, e.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype S := Fintype.ofEquiv (G.incidenceSet y) eEquiv.symm
  have hset : allIncidentClosed G y = {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = false} := by
    ext ω
    simp only [mem_allIncidentClosed, Set.mem_ofPred_eq, S, Subtype.forall]
    exact ⟨fun h e _ he ↦
      let ⟨_, hω⟩ := h e he
      hω,
      fun h e he ↦ ⟨G.incidenceSet_subset y he, h e (G.incidenceSet_subset y he) he⟩⟩
  rw [hset, bondMeasure_real_forall_false G p S, Fintype.card_congr eEquiv,
    G.card_incidenceSet_eq_degree y, hreg.degree_eq y]

/-- On a finite $D$-regular graph with $D \ge 1$, the union of `allIncidentClosed G y` and
`allIncidentClosed G z` for distinct vertices $y \ne z$ has probability at least
$2(1 - p)^D - (1 - p)^{2D - 1}$. -/
theorem bondMeasure_real_union_allIncidentClosed_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (p : unitInterval)
    {y z : V} (hyz : y ≠ z) :
    (G.bondMeasure p).real (allIncidentClosed G y ∪ allIncidentClosed G z) ≥
      2 * (1 - (p : ℝ)) ^ D - (1 - (p : ℝ)) ^ (2 * D - 1) := by
  classical
  let S : Set G.edgeSet :=
    {e : G.edgeSet | (e : Sym2 V) ∈ G.incidenceSet y ∪ G.incidenceSet z}
  let I : Finset (Sym2 V) := G.incidenceFinset y ∪ G.incidenceFinset z
  have hmemI : ∀ {e : Sym2 V}, e ∈ I ↔ e ∈ G.incidenceSet y ∪ G.incidenceSet z := by
    intro e
    simp [I]
  let eEquiv : S ≃ I :=
    { toFun := fun e ↦ ⟨e.1.1, hmemI.mpr e.2⟩
      invFun := fun e ↦
        ⟨⟨e.1, Set.union_subset (G.incidenceSet_subset y) (G.incidenceSet_subset z)
          (hmemI.mp e.2)⟩, hmemI.mp e.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let _ : Fintype S := Fintype.ofEquiv I eEquiv.symm
  have hinter_set : allIncidentClosed G y ∩ allIncidentClosed G z =
      {ω : G.edgeSet → Bool | ∀ e ∈ S, ω e = false} := by
    ext ω
    simp only [Set.mem_inter_iff, mem_allIncidentClosed, Set.mem_ofPred_eq, Set.mem_union, S,
      Subtype.forall]
    refine ⟨fun ⟨hy, hz⟩ e _ he ↦ ?_, fun h ↦ ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩⟩
    · rcases he with he | he
      · exact (hy e he).choose_spec
      · exact (hz e he).choose_spec
    · exact ⟨G.incidenceSet_subset y he,
        h e (G.incidenceSet_subset y he) (Or.inl he)⟩
    · exact ⟨G.incidenceSet_subset z he,
        h e (G.incidenceSet_subset z he) (Or.inr he)⟩
  have hcard_inter : (G.incidenceFinset y ∩ G.incidenceFinset z).card ≤ 1 := by
    have hsub : G.incidenceFinset y ∩ G.incidenceFinset z ⊆ {s(y, z)} := by
      intro e he
      rw [Finset.mem_inter, G.mem_incidenceFinset, G.mem_incidenceFinset] at he
      exact Finset.mem_singleton.mpr (G.incidenceSet_inter_incidenceSet_subset hyz he)
    exact (Finset.card_le_card hsub).trans (Finset.card_singleton s(y, z)).le
  have hcard_union : 2 * D - 1 ≤ Fintype.card S := by
    rw [Fintype.card_congr eEquiv, Fintype.card_coe]
    have hsum := Finset.card_union_add_card_inter (G.incidenceFinset y) (G.incidenceFinset z)
    rw [G.card_incidenceFinset_eq_degree y, G.card_incidenceFinset_eq_degree z,
      hreg.degree_eq y, hreg.degree_eq z] at hsum
    change I.card + (G.incidenceFinset y ∩ G.incidenceFinset z).card = D + D at hsum
    omega
  have hinter_le : (G.bondMeasure p).real (allIncidentClosed G y ∩ allIncidentClosed G z) ≤
      (1 - (p : ℝ)) ^ (2 * D - 1) := by
    rw [hinter_set, bondMeasure_real_forall_false G p S]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1) hcard_union
  have hunion_add := congrArg ENNReal.toReal
    (measure_union_add_inter (μ := G.bondMeasure p) (allIncidentClosed G y)
      (measurableSet_allIncidentClosed G z))
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hunion_add
  change (G.bondMeasure p).real (allIncidentClosed G y ∪ allIncidentClosed G z) +
      (G.bondMeasure p).real (allIncidentClosed G y ∩ allIncidentClosed G z) =
    (G.bondMeasure p).real (allIncidentClosed G y) +
      (G.bondMeasure p).real (allIncidentClosed G z) at hunion_add
  rw [bondMeasure_real_allIncidentClosed G D hreg p y,
    bondMeasure_real_allIncidentClosed G D hreg p z] at hunion_add
  linarith

end IsolatedVertexEvents

/-! ### 2. Disconnection inclusions and two-point and three-point upper bounds -/

section DisconnectionBounds

/-- If $y \ne x$ and all edges incident to $y$ are closed, then $x$ and $y$ cannot be connected
by an open path in $G$. -/
theorem allIncidentClosed_subset_compl_bondConnEvent {V : Type*} (G : SimpleGraph V)
    {x y : V} (hxy : y ≠ x) :
    allIncidentClosed G y ⊆ (G.bondConnEvent x y)ᶜ := by
  intro ω hω hconn
  obtain ⟨w⟩ := (G.mem_bondConnEvent x y ω).mp hconn
  cases w.reverse with
  | nil => exact hxy rfl
  | cons hadj _ =>
    obtain ⟨hG, hopen⟩ := (G.bondOpenGraph_adj ω y _).mp hadj
    obtain ⟨_, hclosed⟩ := hω _ (G.mk'_mem_incidenceSet_left_iff.mpr hG)
    exact Bool.false_ne_true (hclosed.symm.trans hopen)

/-- On a finite $D$-regular graph, for any $y \ne x$, the two-point bond connection probability
satisfies $1 - (1 - p)^D \ge \mathbb{P}(x \leftrightarrow y)$. -/
theorem bondMeasure_real_compl_bondConnEvent_ge {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (p : unitInterval)
    {x y : V} (hxy : y ≠ x) :
    1 - (1 - (p : ℝ)) ^ D ≥ (G.bondMeasure p).real (G.bondConnEvent x y) := by
  have hmono : (G.bondMeasure p).real (allIncidentClosed G y) ≤
      (G.bondMeasure p).real (G.bondConnEvent x y)ᶜ :=
    measureReal_mono (allIncidentClosed_subset_compl_bondConnEvent G hxy)
  have hcompl : (G.bondMeasure p).real (G.bondConnEvent x y)ᶜ =
      1 - (G.bondMeasure p).real (G.bondConnEvent x y) := by
    rw [measureReal_compl (G.measurableSet_bondConnEvent x y), measureReal_def, measure_univ,
      ENNReal.toReal_one]
  rw [bondMeasure_real_allIncidentClosed G D hreg p y, hcompl] at hmono
  linarith

/-- On a finite $D$-regular graph with $D \ge 1$, for pairwise distinct $x, y, z$,
$\mathbb{P}(x \leftrightarrow y \text{ and } x \leftrightarrow z) \le
1 - 2(1 - p)^D + (1 - p)^{2D - 1}$. -/
theorem bondMeasure_real_inter_bondConnEvent_le {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (p : unitInterval)
    {x y z : V} (hxy : y ≠ x) (hxz : z ≠ x) (hyz : y ≠ z) :
    (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z) ≤
      1 - 2 * (1 - (p : ℝ)) ^ D + (1 - (p : ℝ)) ^ (2 * D - 1) := by
  have hsub : allIncidentClosed G y ∪ allIncidentClosed G z ⊆
      (G.bondConnEvent x y ∩ G.bondConnEvent x z)ᶜ := by
    rw [Set.compl_inter]
    exact Set.union_subset_union
      (allIncidentClosed_subset_compl_bondConnEvent G hxy)
      (allIncidentClosed_subset_compl_bondConnEvent G hxz)
  have hmono : (G.bondMeasure p).real (allIncidentClosed G y ∪ allIncidentClosed G z) ≤
      (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z)ᶜ :=
    measureReal_mono hsub
  have hunion := bondMeasure_real_union_allIncidentClosed_ge G D hreg hD p hyz
  have hcompl : (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z)ᶜ =
      1 - (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z) := by
    rw [measureReal_compl ((G.measurableSet_bondConnEvent x y).inter
      (G.measurableSet_bondConnEvent x z)), measureReal_def, measure_univ, ENNReal.toReal_one]
  rw [hcompl] at hmono
  linarith

end DisconnectionBounds

/-! ### 3. Moment expansion and isolated-vertex moment bounds (Theorem 2) -/

section MomentBounds

private lemma prod_indicator_one_eq_iInter {α ι : Type*} [Fintype ι] (A : ι → Set α) (ω : α) :
    (∏ i : ι, (A i).indicator (fun _ ↦ (1 : ℝ)) ω) =
      (⋂ i : ι, A i).indicator (fun _ ↦ (1 : ℝ)) ω := by
  by_cases h : ∀ i : ι, ω ∈ A i
  · have hi : ω ∈ ⋂ i : ι, A i := Set.mem_iInter.mpr h
    simp [Set.indicator_of_mem, h, hi]
  · obtain ⟨i₀, hi₀⟩ := not_forall.mp h
    have hi : ω ∉ ⋂ i : ι, A i := fun hm ↦ hi₀ (Set.mem_iInter.mp hm i₀)
    rw [Set.indicator_of_notMem hi]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)

private lemma integrable_and_integral_finset_sum_real {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero α ℝ μ, integral_zero α ℝ⟩
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x from
      funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha, ← hs_eq]
    exact ⟨ha_int.add hs_int, integral_add ha_int hs_int⟩

/-- General $k$-th moment expansion of `clusterSize G ω x` into $k$-point bond connectivity
probabilities under `G.bondMeasure p`. -/
theorem integral_clusterSize_pow_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : unitInterval) (x : V) (k : ℕ) :
    ∫ ω, (clusterSize G ω x : ℝ) ^ k ∂(G.bondMeasure p) =
      ∑ y : Fin k → V, (G.bondMeasure p).real (⋂ i : Fin k, G.bondConnEvent x (y i)) := by
  classical
  have hpt : ∀ ω : G.edgeSet → Bool, (clusterSize G ω x : ℝ) ^ k =
      ∑ y : Fin k → V,
        (⋂ i : Fin k, G.bondConnEvent x (y i)).indicator (fun _ ↦ (1 : ℝ)) ω := by
    intro ω
    rw [clusterSize_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    have hsum : (∑ y : V, ((if y ∈ G.bondCluster ω x then 1 else 0 : ℕ) : ℝ)) =
        ∑ y : V, (G.bondConnEvent x y).indicator (fun _ ↦ (1 : ℝ)) ω := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y ∈ G.bondCluster ω x
      · have hy' : ω ∈ G.bondConnEvent x y := (G.mem_bondConnEvent x y ω).mpr
          ((G.mem_bondCluster ω x y).mp hy)
        simp only [hy, ↓reduceIte, Nat.cast_one, Set.indicator_of_mem hy']
      · have hy' : ω ∉ G.bondConnEvent x y := fun h ↦
          hy ((G.mem_bondCluster ω x y).mpr ((G.mem_bondConnEvent x y ω).mp h))
        simp only [hy, ↓reduceIte, Nat.cast_zero, Set.indicator_of_notMem hy']
    rw [hsum, Finset.sum_pow']
    simp_rw [Fintype.piFinset_univ, prod_indicator_one_eq_iInter]
  simp_rw [hpt]
  rw [(integrable_and_integral_finset_sum_real Finset.univ _ fun y _ ↦
    (integrable_const (1 : ℝ)).indicator
      (MeasurableSet.iInter fun i ↦ G.measurableSet_bondConnEvent x (y i))).2]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change ∫ ω, (⋂ i : Fin k, G.bondConnEvent x (y i)).indicator 1 ω ∂(G.bondMeasure p) = _
  rw [integral_indicator_one (MeasurableSet.iInter fun i ↦ G.measurableSet_bondConnEvent x (y i)),
    measureReal_def]

/-- First moment identity for `clusterSize G ω x` under `G.bondMeasure p`:
$\mathbb{E}[S] = \sum_{y \in V} \mathbb{P}(x \leftrightarrow y)$. -/
theorem integral_clusterSize_eq_sum_bondTwoPoint {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : unitInterval) (x : V) :
    ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) = ∑ y : V, G.bondTwoPoint p x y := by
  simpa only [pow_one] using
    (integral_clusterSize_pow_eq_sum G p x 1).trans
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) V) _ _ fun y ↦ by
        have hinter : (⋂ i : Fin 1, G.bondConnEvent x (y i)) = G.bondConnEvent x (y 0) := by
          ext ω
          simp
        simp [G.bondTwoPoint_def, hinter])

/-- Second moment identity for `clusterSize G ω x` under `G.bondMeasure p`:
$\mathbb{E}[S^2] = \sum_{y \in V} \sum_{z \in V}
\mathbb{P}(x \leftrightarrow y \text{ and } x \leftrightarrow z)$. -/
theorem integral_clusterSize_sq_eq_sum_inter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : unitInterval) (x : V) :
    ∫ ω, (clusterSize G ω x : ℝ) ^ 2 ∂(G.bondMeasure p) =
      ∑ y : V, ∑ z : V, (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z) := by
  rw [integral_clusterSize_pow_eq_sum G p x 2]
  have hinter : ∀ y : Fin 2 → V,
      (G.bondMeasure p).real (⋂ i : Fin 2, G.bondConnEvent x (y i)) =
        (G.bondMeasure p).real (G.bondConnEvent x (y 0) ∩ G.bondConnEvent x (y 1)) := by
    intro y
    congr 1
    ext ω
    simp [Fin.forall_fin_two]
  simp_rw [hinter]
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (finTwoArrowEquiv V).symm _
    (fun y ↦ (G.bondMeasure p).real (G.bondConnEvent x (y 0) ∩ G.bondConnEvent x (y 1)))
    fun ⟨y, z⟩ ↦ by simp).symm

/-- Per-vertex first- and second-moment upper bounds for the bond percolation cluster size at
vertex $x$ on a finite connected $D$-regular graph. -/
theorem isolated_vertices_moment_bounds_at {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (hconn : G.Connected)
    (p : unitInterval) (x : V) :
    let N : ℝ := Fintype.card V
    let q : ℝ := 1 - (p : ℝ)
    ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) ≤ N - (N - 1) * q ^ D ∧
      ∫ ω, (clusterSize G ω x : ℝ) ^ 2 ∂(G.bondMeasure p) ≤
        N ^ 2 - (N - 1) * (2 * N - 1) * q ^ D + (N - 1) * (N - 2) * q ^ (2 * D - 1) := by
  intro N q
  have h1 : ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) ≤ N - (N - 1) * q ^ D := by
    classical
    rw [integral_clusterSize_eq_sum_bondTwoPoint,
      ← Finset.add_sum_erase Finset.univ (G.bondTwoPoint p x) (Finset.mem_univ x),
      G.bondTwoPoint_self]
    have hle : ∑ y ∈ Finset.univ.erase x, G.bondTwoPoint p x y ≤
        ∑ _y ∈ Finset.univ.erase x, (1 - q ^ D) :=
      Finset.sum_le_sum fun y hy ↦
        bondMeasure_real_compl_bondConnEvent_ge G D hreg p (Finset.ne_of_mem_erase hy)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos_iff.mpr hconn.nonempty), Nat.cast_one] at hle
    linarith
  have h2 : ∫ ω, (clusterSize G ω x : ℝ) ^ 2 ∂(G.bondMeasure p) ≤
      N ^ 2 - (N - 1) * (2 * N - 1) * q ^ D + (N - 1) * (N - 2) * q ^ (2 * D - 1) := by
    classical
    by_cases hN : 2 ≤ Fintype.card V
    · have hD : 1 ≤ D := exists_pos_degree_of_connected G D hreg hconn hN
      let g : V → V → ℝ := fun y z ↦
        (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z)
      have hgx : ∀ w : V, g x w = G.bondTwoPoint p x w := fun w ↦ by
        simp [g, G.bondTwoPoint_def, show G.bondConnEvent x x = Set.univ from
          Set.ext fun _ ↦ by simp]
      have hgyx : ∀ w : V, g w x = G.bondTwoPoint p x w := fun w ↦ by
        simp [g, G.bondTwoPoint_def, show G.bondConnEvent x x = Set.univ from
          Set.ext fun _ ↦ by simp]
      have hgyy : ∀ w : V, g w w = G.bondTwoPoint p x w := fun w ↦ by
        simp [g, G.bondTwoPoint_def]
      rw [integral_clusterSize_sq_eq_sum_inter]
      change ∑ y : V, ∑ z : V, g y z ≤ _
      rw [← Finset.add_sum_erase Finset.univ (fun y ↦ ∑ z : V, g y z) (Finset.mem_univ x),
        ← Finset.add_sum_erase Finset.univ (g x) (Finset.mem_univ x), hgx x,
        G.bondTwoPoint_self]
      have hrow1 : ∑ z ∈ Finset.univ.erase x, g x z ≤ (N - 1) * (1 - q ^ D) := by
        have hs : ∑ z ∈ Finset.univ.erase x, g x z ≤
            ∑ _z ∈ Finset.univ.erase x, (1 - q ^ D) := by
          refine Finset.sum_le_sum fun z hz ↦ ?_
          rw [hgx z]
          exact bondMeasure_real_compl_bondConnEvent_ge G D hreg p (Finset.ne_of_mem_erase hz)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hs
        exact hs
      have hrest : ∑ y ∈ Finset.univ.erase x, ∑ z : V, g y z ≤
          (N - 1) * ((1 - q ^ D) + (1 - q ^ D) +
            (N - 2) * (1 - 2 * q ^ D + q ^ (2 * D - 1))) := by
        have hs1 : ∑ y ∈ Finset.univ.erase x, ∑ z : V, g y z ≤
            ∑ _y ∈ Finset.univ.erase x, ((1 - q ^ D) + (1 - q ^ D) +
              (N - 2) * (1 - 2 * q ^ D + q ^ (2 * D - 1))) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_
          have hyx : y ≠ x := Finset.ne_of_mem_erase hy
          rw [← Finset.add_sum_erase Finset.univ (g y) (Finset.mem_univ x),
            ← Finset.add_sum_erase (Finset.univ.erase x) (g y) hy, hgyx y, hgyy y]
          have hy1 : G.bondTwoPoint p x y ≤ 1 - q ^ D :=
            bondMeasure_real_compl_bondConnEvent_ge G D hreg p hyx
          have hyz : ∑ z ∈ (Finset.univ.erase x).erase y, g y z ≤
              (N - 2) * (1 - 2 * q ^ D + q ^ (2 * D - 1)) := by
            have hs2 : ∑ z ∈ (Finset.univ.erase x).erase y, g y z ≤
                ∑ _z ∈ (Finset.univ.erase x).erase y,
                  (1 - 2 * q ^ D + q ^ (2 * D - 1)) := by
              refine Finset.sum_le_sum fun z hz ↦ ?_
              have hzy : z ≠ y := Finset.ne_of_mem_erase hz
              have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
              exact bondMeasure_real_inter_bondConnEvent_le G D hreg hD p hyx hzx hzy.symm
            rw [Finset.sum_const, Finset.card_erase_of_mem hy,
              Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul,
              show Fintype.card V - 1 - 1 = Fintype.card V - 2 from rfl,
              Nat.cast_sub hN, Nat.cast_ofNat] at hs2
            exact hs2
          linarith
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at hs1
        exact hs1
      have halg : 1 + (N - 1) * (1 - q ^ D) +
          (N - 1) * ((1 - q ^ D) + (1 - q ^ D) +
            (N - 2) * (1 - 2 * q ^ D + q ^ (2 * D - 1))) =
          N ^ 2 - (N - 1) * (2 * N - 1) * q ^ D + (N - 1) * (N - 2) * q ^ (2 * D - 1) := by
        ring
      linarith
    · have hN1 : Fintype.card V = 1 := by
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
        omega
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      rw [integral_clusterSize_sq_eq_sum_inter]
      have hsum : ∑ y : V, ∑ z : V,
          (G.bondMeasure p).real (G.bondConnEvent x y ∩ G.bondConnEvent x z) = 1 := by
        simp [Subsingleton.elim _ x, show G.bondConnEvent x x = Set.univ from
          Set.ext fun _ ↦ by simp, hN1]
      simp [N, hsum, hN1]
  exact ⟨h1, h2⟩

/-- First- and second-moment upper bounds for the bond percolation cluster size on a finite
connected $D$-regular graph with uniformly chosen initial vertex. -/
theorem isolated_vertices_moment_bounds {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)
    (hreg : G.IsRegularOfDegree D) (hconn : G.Connected) (p : unitInterval) :
    let N : ℝ := Fintype.card V
    let q : ℝ := 1 - (p : ℝ)
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤
        N - (N - 1) * q ^ D ∧
      ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2 ∂(percolationModelMeasure G p) ≤
        N ^ 2 - (N - 1) * (2 * N - 1) * q ^ D + (N - 1) * (N - 2) * q ^ (2 * D - 1) := by
  intro N q
  let _ : Nonempty V := hconn.nonempty
  refine ⟨integral_clusterSize_le_of_forall G p fun x ↦
    (isolated_vertices_moment_bounds_at G D hreg hconn p x).1,
    integral_clusterSize_pow_le_of_forall G p 2 fun x ↦
      (isolated_vertices_moment_bounds_at G D hreg hconn p x).2⟩

/-- Integer-exponent (`zpow`) form of the first- and second-moment upper bounds for the bond
percolation cluster size on a finite connected $D$-regular graph with uniformly chosen initial
vertex. -/
theorem isolated_vertices_moment_bounds_zpow {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ)
    (hreg : G.IsRegularOfDegree D) (hconn : G.Connected) (p : unitInterval) :
    let N : ℝ := Fintype.card V
    let q : ℝ := 1 - (p : ℝ)
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤
        N - (N - 1) * q ^ D ∧
      ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2 ∂(percolationModelMeasure G p) ≤
        N ^ 2 - (N - 1) * (2 * N - 1) * q ^ D + (N - 1) * (N - 2) * q ^ (2 * (D : ℤ) - 1) := by
  intro N q
  obtain ⟨h1, h2⟩ := isolated_vertices_moment_bounds G D hreg hconn p
  refine ⟨h1, ?_⟩
  by_cases hD : 1 ≤ D
  · have hexp : ((2 * D - 1 : ℕ) : ℤ) = 2 * (D : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← hexp, zpow_natCast]
    exact h2
  · have hN : ¬ 2 ≤ Fintype.card V := fun hge ↦
      by have := exists_pos_degree_of_connected G D hreg hconn hge; omega
    have hN1 : Fintype.card V = 1 := by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
      omega
    have hcard1 : (Fintype.card V : ℝ) = 1 := by simp [hN1]
    have h2' : ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2
        ∂(percolationModelMeasure G p) ≤ 1 := by
      simpa [hcard1] using h2
    change ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ 2
        ∂(percolationModelMeasure G p) ≤
      (Fintype.card V : ℝ) ^ 2 -
        ((Fintype.card V : ℝ) - 1) * (2 * (Fintype.card V : ℝ) - 1) * q ^ D +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * q ^ (2 * (D : ℤ) - 1)
    rw [hcard1]
    linarith

end MomentBounds

end Papers.arxiv_2111_01982
