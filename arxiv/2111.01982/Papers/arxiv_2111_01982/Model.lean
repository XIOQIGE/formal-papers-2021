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

public import PaperLib.Probability.Percolation.GraphPercolation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Uniform

import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Bond Percolation Model on Finite Regular Graphs

Formalizes the probabilistic model of bond percolation on finite connected regular graphs from
Section 2 of Nicolas Lanchier and Axel La Salle, *"First and second moments of the size
distribution of bond percolation clusters on regular graphs"* (`arXiv:2111.01982`).

Given a finite graph $G$ on vertex set $V$ and edge-openness parameter $p \in [0, 1]$, a starting
vertex $x \in V$ is chosen uniformly at random and edges are independently declared open with
probability $p$ via `SimpleGraph.bondMeasure`. The random variable of interest is the cluster size
$S = \mathrm{card}(\mathscr{C}_x)$, the number of vertices reachable from $x$ along open edges.

## Main declarations

- `Papers.arxiv_2111_01982.clusterSize`: cluster size $\mathrm{card}(\mathscr{C}_x)$ of the open
  bond cluster starting at $x$, together with `clusterSize_def`, `clusterSize_eq_card_filter`,
  `clusterSize_pos`, `clusterSize_le_card`, `clusterSize_mono`, `clusterSize_false`,
  `clusterSize_true_of_connected`, `measurable_clusterSize`, `integrable_clusterSize_pow`, and
  `integrable_clusterSize`.
- `Papers.arxiv_2111_01982.uniformVertexMeasure`: uniform probability measure on a nonempty finite
  vertex set $V$, with `uniformVertexMeasure_def`, `instIsProbabilityMeasureUniformVertexMeasure`,
  and `integral_uniformVertexMeasure`.
- `Papers.arxiv_2111_01982.percolationModelMeasure`: product probability measure on
  $V \times (G.\mathrm{edgeSet} \to \mathrm{Bool})$, with `percolationModelMeasure_def`,
  `instIsProbabilityMeasurePercolationModelMeasure`, `measurable_clusterSize_prod`,
  `integrable_clusterSize_pow_percolationModelMeasure`,
  `integrable_clusterSize_percolationModelMeasure`,
  `integral_clusterSize_pow_percolationModelMeasure`,
  `integral_clusterSize_percolationModelMeasure`,
  `integral_clusterSize_pow_le_of_forall`, and `integral_clusterSize_le_of_forall`.
- `Papers.arxiv_2111_01982.exists_pos_degree_of_connected`: any connected $D$-regular graph on
  at least $2$ vertices satisfies $1 \le D$.

## Source correspondence

- `lanchier_lasalle.tex`:
  `clusterSize`, `uniformVertexMeasure`, `percolationModelMeasure`,
  `integral_clusterSize_pow_percolationModelMeasure`, `integral_clusterSize_pow_le_of_forall`,
  `exists_pos_degree_of_connected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_01982

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal

/-! ### Cluster size and basic bounds, measurability, and integrability -/

section ClusterSize

/-- Number of vertices $S = \mathrm{card}(\mathscr{C}_x)$ in the open bond cluster of $G$
starting at vertex $x$ under edge configuration $\omega$. -/
noncomputable def clusterSize {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) : ℕ :=
  (G.bondCluster ω x).ncard

/-- Definitional expansion of `clusterSize`. -/
theorem clusterSize_def {V : Type*} (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) :
    clusterSize G ω x = (G.bondCluster ω x).ncard := rfl

/-- Characterization of `clusterSize G ω x` as the cardinality of the filtered `Finset` of
vertices in `G.bondCluster ω x`. -/
theorem clusterSize_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) :
    clusterSize G ω x =
      @Finset.card V
        (@Finset.filter V (· ∈ G.bondCluster ω x) (Classical.decPred _) Finset.univ) := by
  classical
  rw [clusterSize_def, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp

/-- Every open bond cluster contains its starting vertex, so `1 ≤ clusterSize G ω x`. -/
theorem clusterSize_pos {V : Type*} [Finite V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) : 1 ≤ clusterSize G ω x := by
  rw [clusterSize_def, Nat.succ_le_iff, Set.ncard_pos]
  exact ⟨x, G.self_mem_bondCluster ω x⟩

/-- The size of any open bond cluster is bounded above by `Fintype.card V`. -/
theorem clusterSize_le_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : G.edgeSet → Bool) (x : V) : clusterSize G ω x ≤ Fintype.card V := by
  rw [clusterSize_def, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card (G.bondCluster ω x)

/-- Open bond cluster size is monotone with respect to the pointwise order on edge
configurations. -/
theorem clusterSize_mono {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    Monotone (fun ω : G.edgeSet → Bool ↦ clusterSize G ω x) :=
  fun _ _ hle ↦ Set.ncard_le_ncard (G.bondCluster_mono x hle)

/-- When all edges are closed (`false`), every open bond cluster has size $1$. -/
@[simp]
theorem clusterSize_false {V : Type*} (G : SimpleGraph V) (x : V) :
    clusterSize G (fun _ ↦ false) x = 1 := by
  rw [clusterSize_def, show G.bondCluster (fun _ ↦ false) x = {x} from
    Set.ext fun y ↦ by simp [G.mem_bondCluster, G.bondOpenGraph_false, eq_comm]]
  exact Set.ncard_singleton x

/-- When $G$ is connected and all edges are open (`true`), every open bond cluster has size
`Fintype.card V`. -/
theorem clusterSize_true_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (x : V) :
    clusterSize G (fun _ ↦ true) x = Fintype.card V := by
  rw [clusterSize_def, show G.bondCluster (fun _ ↦ true) x = Set.univ from
    Set.ext fun y ↦ by simp [G.mem_bondCluster, G.bondOpenGraph_true, hconn x y],
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- For each fixed vertex $x$, the cluster size
$\omega \mapsto \mathrm{card}(\mathscr{C}_x(\omega))$ is measurable on edge configurations. -/
@[fun_prop]
theorem measurable_clusterSize {V : Type*} [Finite V] (G : SimpleGraph V) (x : V) :
    Measurable (fun ω : G.edgeSet → Bool ↦ clusterSize G ω x) := by
  classical
  let _ := Fintype.ofFinite V
  have h_eq : (fun ω : G.edgeSet → Bool ↦ clusterSize G ω x) =
      fun ω ↦ ∑ y : V, if ω ∈ G.bondConnEvent x y then 1 else 0 := by
    ext ω
    rw [clusterSize_eq_card_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [G.mem_bondCluster, G.mem_bondConnEvent]
  rw [h_eq]
  exact Finset.measurable_sum Finset.univ fun y _ ↦
    Measurable.ite (G.measurableSet_bondConnEvent x y) measurable_const measurable_const

/-- For each fixed vertex $x$ and exponent $k$,
$\omega \mapsto (\mathrm{card}(\mathscr{C}_x(\omega)))^k$ is integrable with respect to
`G.bondMeasure p`. -/
theorem integrable_clusterSize_pow {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (x : V) (k : ℕ) :
    Integrable (fun ω : G.edgeSet → Bool ↦ (clusterSize G ω x : ℝ) ^ k) (G.bondMeasure p) := by
  let _ := Fintype.ofFinite V
  refine Integrable.of_bound
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ k)).comp
      (measurable_clusterSize G x)).aestronglyMeasurable
    ((Fintype.card V : ℝ) ^ k) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (clusterSize_le_card G ω x)) k

/-- For each fixed vertex $x$, $\omega \mapsto \mathrm{card}(\mathscr{C}_x(\omega))$ is integrable
with respect to `G.bondMeasure p`. -/
theorem integrable_clusterSize {V : Type*} [Finite V] (G : SimpleGraph V)
    (p : unitInterval) (x : V) :
    Integrable (fun ω : G.edgeSet → Bool ↦ (clusterSize G ω x : ℝ)) (G.bondMeasure p) := by
  simpa only [pow_one] using integrable_clusterSize_pow G p x 1

end ClusterSize

/-! ### Uniform vertex measure and joint percolation model measure -/

section PercolationMeasure

/-- Uniform probability measure on a finite vertex set $V$. -/
noncomputable def uniformVertexMeasure (V : Type*) [Fintype V]
    [MeasurableSpace V] : Measure V :=
  Measure.uniformOfFinset (Finset.univ : Finset V)

/-- Definitional expansion of `uniformVertexMeasure`. -/
theorem uniformVertexMeasure_def (V : Type*) [Fintype V]
    [MeasurableSpace V] :
    uniformVertexMeasure V = Measure.uniformOfFinset (Finset.univ : Finset V) := rfl

/-- Singleton mass under `uniformVertexMeasure V`. -/
@[simp]
theorem uniformVertexMeasure_apply_singleton {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (x : V) :
    uniformVertexMeasure V {x} = (Fintype.card V : ℝ≥0∞)⁻¹ := by
  rw [uniformVertexMeasure_def]
  exact Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ x)

/-- Real singleton mass under `uniformVertexMeasure V`. -/
@[simp]
theorem uniformVertexMeasure_real_apply_singleton {V : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (x : V) :
    (uniformVertexMeasure V).real {x} = (Fintype.card V : ℝ)⁻¹ := by
  rw [measureReal_def, uniformVertexMeasure_apply_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Every `uniformVertexMeasure V` on a nonempty finite vertex set is a probability measure. -/
instance instIsProbabilityMeasureUniformVertexMeasure (V : Type*) [Fintype V] [Nonempty V]
    [MeasurableSpace V] : IsProbabilityMeasure (uniformVertexMeasure V) := by
  rw [uniformVertexMeasure_def]
  infer_instance

/-- Integration against `uniformVertexMeasure V` equals the normalized sum over all vertices. -/
theorem integral_uniformVertexMeasure {V E : Type*} [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : V → E) :
    ∫ x, f x ∂(uniformVertexMeasure V) = (Fintype.card V : ℝ)⁻¹ • ∑ x : V, f x := by
  rw [uniformVertexMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.coe_univ]
  exact TauCeti.Probability.integral_uniformOn_univ f

/-- Joint probability measure of the bond percolation model on $G$ with parameter $p$,
sampling a starting vertex uniformly from $V$ and independent open/closed edge states from
`G.bondMeasure p`. -/
noncomputable def percolationModelMeasure {V : Type*} [Fintype V]
    [MeasurableSpace V] (G : SimpleGraph V) (p : unitInterval) :
    Measure (V × (G.edgeSet → Bool)) :=
  (uniformVertexMeasure V).prod (G.bondMeasure p)

/-- Definitional expansion of `percolationModelMeasure`. -/
theorem percolationModelMeasure_def {V : Type*} [Fintype V]
    [MeasurableSpace V] (G : SimpleGraph V) (p : unitInterval) :
    percolationModelMeasure G p = (uniformVertexMeasure V).prod (G.bondMeasure p) := rfl

/-- The joint bond percolation model measure is a probability measure. -/
instance instIsProbabilityMeasurePercolationModelMeasure {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] (G : SimpleGraph V) (p : unitInterval) :
    IsProbabilityMeasure (percolationModelMeasure G p) := by
  rw [percolationModelMeasure_def]
  infer_instance

/-- Joint measurability of $(x, \omega) \mapsto \mathrm{card}(\mathscr{C}_x(\omega))$ on
$V \times (G.\mathrm{edgeSet} \to \mathrm{Bool})$. -/
@[fun_prop]
theorem measurable_clusterSize_prod {V : Type*} [Finite V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V) :
    Measurable (fun z : V × (G.edgeSet → Bool) ↦ clusterSize G z.2 z.1) :=
  measurable_from_prod_countable_right fun x ↦ measurable_clusterSize G x

/-- Integrability of $(x, \omega) \mapsto (\mathrm{card}(\mathscr{C}_x(\omega)))^k$ under the
joint percolation model measure `percolationModelMeasure G p`. -/
theorem integrable_clusterSize_pow_percolationModelMeasure {V : Type*} [Fintype V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) (k : ℕ) :
    Integrable (fun z : V × (G.edgeSet → Bool) ↦ (clusterSize G z.2 z.1 : ℝ) ^ k)
      (percolationModelMeasure G p) := by
  refine Integrable.of_bound
    ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ) ^ k)).comp
      (measurable_clusterSize_prod G)).aestronglyMeasurable
    ((Fintype.card V : ℝ) ^ k) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (clusterSize_le_card G z.2 z.1)) k

/-- Integrability of $(x, \omega) \mapsto \mathrm{card}(\mathscr{C}_x(\omega))$ under the
joint percolation model measure `percolationModelMeasure G p`. -/
theorem integrable_clusterSize_percolationModelMeasure {V : Type*} [Fintype V]
    [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) :
    Integrable (fun z : V × (G.edgeSet → Bool) ↦ (clusterSize G z.2 z.1 : ℝ))
      (percolationModelMeasure G p) := by
  simpa only [pow_one] using integrable_clusterSize_pow_percolationModelMeasure G p 1

/-- Fubini identity expressing the $k$-th moment of the cluster size under
`percolationModelMeasure G p` as the vertex average of the $k$-th moments under
`G.bondMeasure p`. -/
theorem integral_clusterSize_pow_percolationModelMeasure {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) (k : ℕ) :
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ k ∂(percolationModelMeasure G p) =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ x : V, ∫ ω, (clusterSize G ω x : ℝ) ^ k ∂(G.bondMeasure p) := by
  have hint := integrable_clusterSize_pow_percolationModelMeasure G p k
  rw [percolationModelMeasure_def] at hint ⊢
  rw [integral_prod _ hint, integral_uniformVertexMeasure, smul_eq_mul]

/-- Fubini identity expressing the expected cluster size under `percolationModelMeasure G p`
as the vertex average of the expected cluster sizes under `G.bondMeasure p`. -/
theorem integral_clusterSize_percolationModelMeasure {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) :
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ x : V, ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) := by
  simpa only [pow_one] using integral_clusterSize_pow_percolationModelMeasure G p 1

/-- If the $k$-th moment of `clusterSize G ω x` under `G.bondMeasure p` is bounded above by $B$
for every starting vertex $x \in V$, then the $k$-th moment under
`percolationModelMeasure G p` is also bounded above by $B$. -/
theorem integral_clusterSize_pow_le_of_forall {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) (k : ℕ) {B : ℝ}
    (hB : ∀ x : V, ∫ ω, (clusterSize G ω x : ℝ) ^ k ∂(G.bondMeasure p) ≤ B) :
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ^ k ∂(percolationModelMeasure G p) ≤ B := by
  rw [integral_clusterSize_pow_percolationModelMeasure]
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card V : ℝ)⁻¹ *
        ∑ x : V, ∫ ω, (clusterSize G ω x : ℝ) ^ k ∂(G.bondMeasure p)
      ≤ (Fintype.card V : ℝ)⁻¹ * ∑ _x : V, B := by
        gcongr with x
        exact hB x
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hpos.ne']

/-- If the expected cluster size under `G.bondMeasure p` is bounded above by $B$ for every
starting vertex $x \in V$, then the expected cluster size under `percolationModelMeasure G p`
is also bounded above by $B$. -/
theorem integral_clusterSize_le_of_forall {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (G : SimpleGraph V)
    (p : unitInterval) {B : ℝ}
    (hB : ∀ x : V, ∫ ω, (clusterSize G ω x : ℝ) ∂(G.bondMeasure p) ≤ B) :
    ∫ z, (clusterSize G z.2 z.1 : ℝ) ∂(percolationModelMeasure G p) ≤ B := by
  simpa only [pow_one] using
    integral_clusterSize_pow_le_of_forall G p 1 fun x ↦ by simpa only [pow_one] using hB x

end PercolationMeasure

/-! ### Standing graph regularity and connectivity properties -/

section RegularConnected

/-- Every connected $D$-regular graph on $N \ge 2$ vertices has degree $D \ge 1$. -/
theorem exists_pos_degree_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    [G.LocallyFinite] (D : ℕ) (hreg : G.IsRegularOfDegree D) (hconn : G.Connected)
    (hN : 2 ≤ Fintype.card V) : 1 ≤ D := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hN
  obtain ⟨u⟩ := hconn.nonempty
  rw [← hreg.degree_eq u, Nat.succ_le_iff, G.degree_pos_iff_exists_adj]
  exact hconn.preconnected.exists_adj_of_nontrivial u

end RegularConnected

end Papers.arxiv_2111_01982
