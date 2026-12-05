module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khí-Uí Soo, Bakhadyr Khoussainov, Simone
   Linz, "Quasi-Isometric Graph Simplifications", arXiv:2111.13238,
   https://arxiv.org/abs/2111.13238. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Preliminaries, Graph Metric Spaces, and Quasi-Isometries

This module formalizes Section 2 of Khí-Uí Soo, Bakhadyr Khoussainov, and Simone Linz,
*Quasi-Isometric Graph Simplifications* (`arXiv:2111.13238`), on top of `Mathlib`'s
`SimpleGraph`, `SimpleGraph.dist`, `SimpleGraph.eccent`, `SimpleGraph.radius`,
`SimpleGraph.diam`, `SimpleGraph.center`, `MetricSpace`, and `Isometry`.

## Main definitions

- `GraphMetric`, `metricSpaceOfConnected`: the shortest-path metric space on a connected graph.
- `IsEccWit`: eccentricity-witnesses of a vertex (Definition 2.1).
- `eSetDist`, `setDist`, `vertSetDist`: vertex-to-set and set-to-set graph distances.
- `distanceSum`, `graphMedian`: unweighted distance-sum and median (Definition 2.4).
- `IsQuasiIsometricInequality`, `IsCoarselyDense`, `IsQuasiIsometry`, `IsGraphQuasiIsometry`,
  `AreQuasiIsometric`: `(A, B, C)`-quasi-isometries (Definition 2.6).

## Main results

- `abs_eccent_sub_eccent_le_dist`: `|ecc(v₁) - ecc(v₂)| ≤ d(v₁, v₂)` (Proposition 2.2).
- `isQuasiIsometry_one_zero_zero_iff`, `isCoarselyDense_zero_iff_surjective`,
  `isQuasiIsometry_zero_iff_surjective`, `IsQuasiIsometry.injective_of_add_zero`:
  characterizations of `(1, 0, 0)`-, `(A, B, 0)`-, and `(A, 0, C)`-quasi-isometries
  (Proposition 2.7), together with counterexamples
  `counterexample_prop_q_iso_isometry`, `counterexample_prop_q_iso_surjective_fixed`, and
  `counterexample_prop_q_iso_surjective_real` documenting the sharpened converses.
- `areQuasiIsometric_refl`, `areQuasiIsometric_symm`, `areQuasiIsometric_trans`: quasi-isometry
  forms an equivalence relation on metric spaces.
- `isGraphQuasiIsometry_to_singleton`: every finite connected graph is `(1, diam(G), 0)`-
  quasi-isometric to the singleton graph `pathGraph 1`.
-/

public section

namespace Papers.arxiv_2111_13238

/-! ### Section 2.1: Graph Distances, Eccentricity, Set Distance, and Medians -/

section GraphMetricSpace

variable {V : Type*}

/-- Type wrapper equipping the vertex set of a simple graph `G` with its shortest-path metric. -/
@[ext]
structure GraphMetric (G : SimpleGraph V) where
  /-- Wraps a vertex `v : V` in `GraphMetric G`. -/
  ofVert ::
  /-- Extracts the underlying vertex in `V`. -/
  toVert : V

/-- Unwrapping `GraphMetric.ofVert v` recovers `v`. -/
@[simp]
lemma GraphMetric.toVert_ofVert {G : SimpleGraph V} (v : V) :
    (GraphMetric.ofVert (G := G) v).toVert = v := rfl

/-- Re-wrapping `x.toVert` recovers `x`. -/
@[simp]
lemma GraphMetric.ofVert_toVert {G : SimpleGraph V} (x : GraphMetric G) :
    GraphMetric.ofVert x.toVert = x := rfl

/-- Every connected simple graph is a metric space under its shortest-path distance
(Section 2.1). -/
@[instance_reducible, expose]
noncomputable def metricSpaceOfConnected {G : SimpleGraph V} (hG : G.Connected) :
    MetricSpace (GraphMetric G) where
  dist x y := (G.dist x.toVert y.toVert : ℝ)
  dist_self x := by simp
  dist_comm x y := by simp [SimpleGraph.dist_comm]
  dist_triangle x y z := by exact_mod_cast hG.dist_triangle (u := x.toVert) (v := y.toVert)
  eq_of_dist_eq_zero h := by
    apply GraphMetric.ext
    exact hG.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h)

/-- Distance in `metricSpaceOfConnected hG` equals the real cast of `G.dist`. -/
lemma dist_metricSpaceOfConnected {G : SimpleGraph V} (hG : G.Connected)
    (x y : GraphMetric G) :
    @Dist.dist (GraphMetric G) (metricSpaceOfConnected hG).toDist x y =
      (G.dist x.toVert y.toVert : ℝ) := rfl

end GraphMetricSpace

section EccentricityAndSetDist

variable {V : Type*} {G : SimpleGraph V}

/-- On a finite connected graph, every vertex has finite eccentricity (`G.eccent v ≠ ⊤`). -/
theorem eccent_ne_top_of_connected [Finite V] (hG : G.Connected) (v : V) :
    G.eccent v ≠ ⊤ := by
  obtain ⟨w, hw⟩ := G.exists_edist_eq_eccent_of_finite v
  rw [← hw, SimpleGraph.edist_ne_top_iff_reachable]
  exact hG v w

/-- On a finite connected graph, `G.eccent v` is the cast of `(G.eccent v).toNat`. -/
private theorem coe_toNat_eccent_of_connected [Finite V] (hG : G.Connected) (v : V) :
    ((G.eccent v).toNat : ℕ∞) = G.eccent v :=
  ENat.natCast_toNat (eccent_ne_top_of_connected hG v)

/-- On a finite connected graph, `G.radius` is finite (`G.radius ≠ ⊤`). -/
theorem radius_ne_top_of_connected [Finite V] (hG : G.Connected) :
    G.radius ≠ ⊤ := by
  have : Nonempty V := hG.nonempty
  exact G.radius_ne_top_iff.mpr hG

/-- On a finite connected graph, `G.radius` is the cast of `G.radius.toNat`. -/
private theorem coe_toNat_radius_of_connected [Finite V] (hG : G.Connected) :
    (G.radius.toNat : ℕ∞) = G.radius :=
  ENat.natCast_toNat (radius_ne_top_of_connected hG)

/-- On a finite connected graph, `G.dist v w ≤ (G.eccent v).toNat` for every vertex `w`. -/
theorem dist_le_toNat_eccent_of_connected [Finite V] (hG : G.Connected) (v w : V) :
    G.dist v w ≤ (G.eccent v).toNat := by
  have hle : (G.dist v w : ℕ∞) ≤ ((G.eccent v).toNat : ℕ∞) := by
    rw [coe_toNat_eccent_of_connected hG v, (hG v w).coe_dist_eq_edist]
    exact G.edist_le_eccent
  exact Nat.cast_le.mp hle

/-- On a finite connected graph, `G.radius.toNat ≤ (G.eccent v).toNat` for every vertex `v`. -/
theorem toNat_radius_le_toNat_eccent_of_connected [Finite V] (hG : G.Connected) (v : V) :
    G.radius.toNat ≤ (G.eccent v).toNat := by
  have hle : (G.radius.toNat : ℕ∞) ≤ ((G.eccent v).toNat : ℕ∞) := by
    rw [coe_toNat_radius_of_connected hG, coe_toNat_eccent_of_connected hG v]
    exact G.radius_le_eccent
  exact Nat.cast_le.mp hle

/-- On a finite connected graph, `v ∈ G.center` iff `(G.eccent v).toNat = G.radius.toNat`. -/
theorem mem_center_iff_toNat_eccent_eq [Finite V] (hG : G.Connected) (v : V) :
    v ∈ G.center ↔ (G.eccent v).toNat = G.radius.toNat := by
  rw [SimpleGraph.mem_center_iff]
  constructor
  · intro h
    exact congrArg ENat.toNat h
  · intro h
    rw [← coe_toNat_eccent_of_connected hG v, ← coe_toNat_radius_of_connected hG, h]

/-- A vertex `x` is an *eccentricity-witness* (`ecc-wit`) of `v` in `G` if
`G.edist v x = G.eccent v` (Definition 2.1). -/
def IsEccWit (G : SimpleGraph V) (v x : V) : Prop :=
  G.edist v x = G.eccent v

/-- Characterization of `IsEccWit` in terms of `G.dist` on finite connected graphs. -/
theorem isEccWit_iff_dist_eq_toNat_eccent [Finite V] (hG : G.Connected) {v x : V} :
    IsEccWit G v x ↔ G.dist v x = (G.eccent v).toNat := by
  unfold IsEccWit
  constructor
  · intro h
    rw [← (hG v x).coe_dist_eq_edist, ← coe_toNat_eccent_of_connected hG v] at h
    exact Nat.cast_injective h
  · intro h
    rw [← (hG v x).coe_dist_eq_edist, ← coe_toNat_eccent_of_connected hG v, h]

/-- Every vertex of a finite graph admits an eccentricity-witness. -/
theorem exists_isEccWit [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ x : V, IsEccWit G v x :=
  G.exists_edist_eq_eccent_of_finite v

/-- **Proposition 2.2**: in any finite connected graph `G`,
`|ecc(v₁) - ecc(v₂)| ≤ d(v₁, v₂)` (stated in `ℤ`). -/
theorem abs_eccent_sub_eccent_le_dist [Finite V] (hG : G.Connected) (v₁ v₂ : V) :
    |((G.eccent v₁).toNat : ℤ) - ((G.eccent v₂).toNat : ℤ)| ≤ (G.dist v₁ v₂ : ℤ) := by
  have hle :
      ∀ a b : V, ((G.eccent a).toNat : ℤ) - ((G.eccent b).toNat : ℤ) ≤ (G.dist a b : ℤ) := by
    intro a b
    obtain ⟨a', ha'⟩ := exists_isEccWit G a
    have hda' : G.dist a a' = (G.eccent a).toNat :=
      (isEccWit_iff_dist_eq_toNat_eccent hG).mp ha'
    have hdb' : G.dist b a' ≤ (G.eccent b).toNat :=
      dist_le_toNat_eccent_of_connected hG b a'
    have htri : G.dist a a' ≤ G.dist a b + G.dist b a' := hG.dist_triangle
    omega
  rw [abs_le]
  refine ⟨?_, hle v₁ v₂⟩
  have h2 := hle v₂ v₁
  rw [SimpleGraph.dist_comm] at h2
  omega

/-- **Proposition 2.2** (`\label{prop:ecc-diff}`, real-valued form). -/
theorem abs_eccent_sub_eccent_le_dist_real [Finite V] (hG : G.Connected) (v₁ v₂ : V) :
    |((G.eccent v₁).toNat : ℝ) - ((G.eccent v₂).toNat : ℝ)| ≤ (G.dist v₁ v₂ : ℝ) := by
  exact_mod_cast abs_eccent_sub_eccent_le_dist hG v₁ v₂

/-- Extended shortest-path distance between two vertex subsets `S₁, S₂ ⊆ V`:
`⨅ v₁ ∈ S₁, ⨅ v₂ ∈ S₂, G.edist v₁ v₂`. -/
noncomputable def eSetDist (G : SimpleGraph V) (S₁ S₂ : Set V) : ℕ∞ :=
  ⨅ v₁ ∈ S₁, ⨅ v₂ ∈ S₂, G.edist v₁ v₂

/-- Natural-number shortest-path distance between two vertex subsets `S₁, S₂ ⊆ V`
(Section 2, `d(S₁, S₂) = min { d(v₁, v₂) | v₁ ∈ S₁, v₂ ∈ S₂ }`). -/
noncomputable def setDist (G : SimpleGraph V) (S₁ S₂ : Set V) : ℕ :=
  (eSetDist G S₁ S₂).toNat

/-- Shortest-path distance between a vertex `v` and a vertex subset `S ⊆ V`
(Section 2, `d(v, S) = min { d(v, x) | x ∈ S }`). -/
noncomputable def vertSetDist (G : SimpleGraph V) (v : V) (S : Set V) : ℕ :=
  setDist G {v} S

/-- `eSetDist G S₁ S₂` is at most `G.edist v₁ v₂` for any `v₁ ∈ S₁` and `v₂ ∈ S₂`. -/
theorem eSetDist_le_edist {S₁ S₂ : Set V} {v₁ v₂ : V} (h₁ : v₁ ∈ S₁) (h₂ : v₂ ∈ S₂) :
    eSetDist G S₁ S₂ ≤ G.edist v₁ v₂ :=
  iInf₂_le_of_le v₁ h₁ (iInf₂_le v₂ h₂)

/-- `eSetDist G S₁ S₂` is symmetric in `S₁` and `S₂`. -/
theorem eSetDist_comm (G : SimpleGraph V) (S₁ S₂ : Set V) :
    eSetDist G S₁ S₂ = eSetDist G S₂ S₁ := by
  apply le_antisymm
  · refine le_iInf fun v₂ ↦ le_iInf fun h₂ ↦ le_iInf fun v₁ ↦ le_iInf fun h₁ ↦ ?_
    rw [G.edist_comm]
    exact eSetDist_le_edist h₁ h₂
  · refine le_iInf fun v₁ ↦ le_iInf fun h₁ ↦ le_iInf fun v₂ ↦ le_iInf fun h₂ ↦ ?_
    rw [G.edist_comm]
    exact eSetDist_le_edist h₂ h₁

/-- `setDist G S₁ S₂` is symmetric in `S₁` and `S₂`. -/
theorem setDist_comm (G : SimpleGraph V) (S₁ S₂ : Set V) :
    setDist G S₁ S₂ = setDist G S₂ S₁ :=
  congrArg ENat.toNat (eSetDist_comm G S₁ S₂)

/-- On a connected graph with nonempty subsets `S₁, S₂`, `eSetDist G S₁ S₂ ≠ ⊤`. -/
theorem eSetDist_ne_top_of_connected (hG : G.Connected) {S₁ S₂ : Set V}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    eSetDist G S₁ S₂ ≠ ⊤ := by
  obtain ⟨v₁, hv₁⟩ := h₁
  obtain ⟨v₂, hv₂⟩ := h₂
  have hle : eSetDist G S₁ S₂ ≤ G.edist v₁ v₂ := eSetDist_le_edist hv₁ hv₂
  have hne : G.edist v₁ v₂ ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr (hG v₁ v₂)
  exact ne_top_of_le_ne_top hne hle

/-- On a connected graph, for nonempty `S₁, S₂`, `setDist G S₁ S₂ ≤ G.dist v₁ v₂` whenever
`v₁ ∈ S₁` and `v₂ ∈ S₂`. -/
theorem setDist_le_dist_of_connected (hG : G.Connected) {S₁ S₂ : Set V}
    {v₁ v₂ : V} (hv₁ : v₁ ∈ S₁) (hv₂ : v₂ ∈ S₂) :
    setDist G S₁ S₂ ≤ G.dist v₁ v₂ := by
  have hle : ((setDist G S₁ S₂ : ℕ) : ℕ∞) ≤ (G.dist v₁ v₂ : ℕ∞) := by
    rw [setDist, ENat.natCast_toNat (eSetDist_ne_top_of_connected hG ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩),
      (hG v₁ v₂).coe_dist_eq_edist]
    exact eSetDist_le_edist hv₁ hv₂
  exact Nat.cast_le.mp hle

/-- On a connected graph, for nonempty `S₁, S₂`, the infimum `setDist G S₁ S₂` is attained by a
pair `v₁ ∈ S₁`, `v₂ ∈ S₂`. -/
theorem exists_dist_eq_setDist_of_connected (hG : G.Connected) {S₁ S₂ : Set V}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    ∃ v₁ ∈ S₁, ∃ v₂ ∈ S₂, G.dist v₁ v₂ = setDist G S₁ S₂ := by
  let f : (S₁ × S₂) → ℕ∞ := fun p ↦ G.edist p.1.1 p.2.1
  have : Nonempty (S₁ × S₂) := ⟨(⟨h₁.choose, h₁.choose_spec⟩, ⟨h₂.choose, h₂.choose_spec⟩)⟩
  obtain ⟨⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩, hmin⟩ := ENat.exists_eq_iInf f
  have heq : ⨅ p : S₁ × S₂, f p = eSetDist G S₁ S₂ := by
    apply le_antisymm
    · refine le_iInf fun a ↦ le_iInf fun ha ↦ le_iInf fun b ↦ le_iInf fun hb ↦ ?_
      exact iInf_le f (⟨a, ha⟩, ⟨b, hb⟩)
    · refine le_iInf fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_
      exact eSetDist_le_edist ha hb
  refine ⟨v₁, hv₁, v₂, hv₂, ?_⟩
  have h_edist : G.edist v₁ v₂ = eSetDist G S₁ S₂ := by
    simpa [f, heq] using hmin
  have hne := eSetDist_ne_top_of_connected hG h₁ h₂
  rw [← (hG v₁ v₂).coe_dist_eq_edist, ← ENat.natCast_toNat hne] at h_edist
  exact Nat.cast_injective h_edist

/-- On a connected graph, `setDist G S₁ S₂ = 0` iff `S₁` and `S₂` intersect (for nonempty
`S₁, S₂`). -/
theorem setDist_eq_zero_iff_nonempty_inter (hG : G.Connected) {S₁ S₂ : Set V}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) :
    setDist G S₁ S₂ = 0 ↔ (S₁ ∩ S₂).Nonempty := by
  constructor
  · intro h0
    obtain ⟨v₁, hv₁, v₂, hv₂, hdist⟩ := exists_dist_eq_setDist_of_connected hG h₁ h₂
    rw [h0] at hdist
    have heq : v₁ = v₂ := hG.dist_eq_zero_iff.mp hdist
    exact ⟨v₁, hv₁, heq ▸ hv₂⟩
  · rintro ⟨v, hv₁, hv₂⟩
    have hle := setDist_le_dist_of_connected hG hv₁ hv₂
    simpa using hle

/-- On a connected graph with nonempty `S`, `vertSetDist G v S ≤ G.dist v x` for `x ∈ S`. -/
theorem vertSetDist_le_dist_of_connected (hG : G.Connected) {S : Set V} {v x : V} (hx : x ∈ S) :
    vertSetDist G v S ≤ G.dist v x :=
  setDist_le_dist_of_connected hG (Set.mem_singleton v) hx

/-- On a connected graph with nonempty `S`, `vertSetDist G v S` is attained by some `x ∈ S`. -/
theorem exists_dist_eq_vertSetDist_of_connected (hG : G.Connected) {S : Set V}
    (hS : S.Nonempty) (v : V) :
    ∃ x ∈ S, G.dist v x = vertSetDist G v S := by
  obtain ⟨u, hu, x, hx, hdist⟩ :=
    exists_dist_eq_setDist_of_connected hG (Set.singleton_nonempty v) hS
  rw [Set.mem_singleton_iff] at hu
  exact ⟨x, hx, hu ▸ hdist⟩

/-- On a connected graph, for nonempty `S₁, S₂`, `setDist G S₁ S₂ ≤ vertSetDist G v S₁` for every
`v ∈ S₂`. -/
theorem setDist_le_vertSetDist_of_connected (hG : G.Connected) {S₁ S₂ : Set V}
    (h₁ : S₁.Nonempty) {v : V} (hv : v ∈ S₂) :
    setDist G S₁ S₂ ≤ vertSetDist G v S₁ := by
  obtain ⟨x, hx, hdist⟩ := exists_dist_eq_vertSetDist_of_connected hG h₁ v
  rw [← hdist, SimpleGraph.dist_comm]
  exact setDist_le_dist_of_connected hG hx hv

/-- Distance-sum `ds(v) = ∑ x, d(v, x)` of a vertex `v` in a finite graph `G` (Definition 2.4). -/
noncomputable def distanceSum [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  ∑ x : V, G.dist v x

/-- Formula for `distanceSum`. -/
theorem distanceSum_eq_sum [Fintype V] (G : SimpleGraph V) (v : V) :
    distanceSum G v = ∑ x : V, G.dist v x := by
  rfl

/-- The unweighted median of a finite graph `G`: the set of vertices minimizing `distanceSum`
(Definition 2.4). -/
def graphMedian [Fintype V] (G : SimpleGraph V) : Set V :=
  {v : V | ∀ u : V, distanceSum G v ≤ distanceSum G u}

/-- Membership characterization for `graphMedian`. -/
theorem mem_graphMedian_iff [Fintype V] (G : SimpleGraph V) {v : V} :
    v ∈ graphMedian G ↔ ∀ u : V, distanceSum G v ≤ distanceSum G u := by
  rfl

/-- Every finite nonempty graph has a nonempty median. -/
theorem graphMedian_nonempty [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (graphMedian G).Nonempty := by
  obtain ⟨v, -, hmin⟩ := Finset.exists_min_image Finset.univ (distanceSum G) Finset.univ_nonempty
  exact ⟨v, fun u ↦ hmin u (Finset.mem_univ u)⟩

end EccentricityAndSetDist

/-! ### Section 2.2: Quasi-Isometries on Metric Spaces and Graphs -/

section QuasiIsometry

variable {M₁ M₂ M₃ : Type*} [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃]

/-- Property (Q1) of Definition 2.6: the quasi-isometric inequality with
integer stretch factor `A ≥ 1` and additive distortion `B : ℕ`. -/
def IsQuasiIsometricInequality (A B : ℕ) (f : M₁ → M₂) : Prop :=
  1 ≤ A ∧ ∀ x y : M₁,
    (1 / (A : ℝ)) * dist x y - (B : ℝ) ≤ dist (f x) (f y) ∧
    dist (f x) (f y) ≤ (A : ℝ) * dist x y + (B : ℝ)

omit [MetricSpace M₁] in
/-- Property (Q2) of Definition 2.6: `C`-density of the image of `f`. -/
def IsCoarselyDense (C : ℕ) (f : M₁ → M₂) : Prop :=
  ∀ y : M₂, ∃ x : M₁, dist y (f x) ≤ (C : ℝ)

/-- An `(A, B, C)`-quasi-isometry between metric spaces (Definition 2.6). -/
def IsQuasiIsometry (A B C : ℕ) (f : M₁ → M₂) : Prop :=
  IsQuasiIsometricInequality A B f ∧ IsCoarselyDense C f

/-- Graph-level `(A, B, C)`-quasi-isometry between two simple graphs `G` and `H`. -/
def IsGraphQuasiIsometry {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (A B C : ℕ) (f : V → W) : Prop :=
  (1 ≤ A ∧ ∀ x y : V,
    (1 / (A : ℝ)) * (G.dist x y : ℝ) - (B : ℝ) ≤ (H.dist (f x) (f y) : ℝ) ∧
    (H.dist (f x) (f y) : ℝ) ≤ (A : ℝ) * (G.dist x y : ℝ) + (B : ℝ)) ∧
  ∀ y : W, ∃ x : V, (H.dist y (f x) : ℝ) ≤ (C : ℝ)

/-- Unfolding characterization of `IsGraphQuasiIsometry`. -/
theorem isGraphQuasiIsometry_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (A B C : ℕ) (f : V → W) :
    IsGraphQuasiIsometry G H A B C f ↔
      (1 ≤ A ∧ ∀ x y : V,
        (1 / (A : ℝ)) * (G.dist x y : ℝ) - (B : ℝ) ≤ (H.dist (f x) (f y) : ℝ) ∧
        (H.dist (f x) (f y) : ℝ) ≤ (A : ℝ) * (G.dist x y : ℝ) + (B : ℝ)) ∧
      ∀ y : W, ∃ x : V, (H.dist y (f x) : ℝ) ≤ (C : ℝ) :=
  Iff.rfl

/-- `IsGraphQuasiIsometry` agrees verbatim with `IsQuasiIsometry` on the induced shortest-path
metric spaces `GraphMetric G` and `GraphMetric H`. -/
theorem isGraphQuasiIsometry_iff_isQuasiIsometry {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (A B C : ℕ) (f : V → W) :
    IsGraphQuasiIsometry G H A B C f ↔
      @IsQuasiIsometry (GraphMetric G) (GraphMetric H)
        (metricSpaceOfConnected hG) (metricSpaceOfConnected hH)
        A B C (fun x ↦ GraphMetric.ofVert (f x.toVert)) := by
  let _ : MetricSpace (GraphMetric G) := metricSpaceOfConnected hG
  let _ : MetricSpace (GraphMetric H) := metricSpaceOfConnected hH
  constructor
  · rintro ⟨⟨hA, hq1⟩, hq2⟩
    refine ⟨⟨hA, fun x y ↦ hq1 x.toVert y.toVert⟩, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hq2 y.toVert
    exact ⟨GraphMetric.ofVert x, hx⟩
  · rintro ⟨⟨hA, hq1⟩, hq2⟩
    refine ⟨⟨hA, fun x y ↦ hq1 (GraphMetric.ofVert x) (GraphMetric.ofVert y)⟩, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hq2 (GraphMetric.ofVert y)
    exact ⟨x.toVert, hx⟩

omit [MetricSpace M₁] in
/-- **Proposition 2.7(2)**: `C = 0` in the density property (Q2) is
equivalent to surjectivity of `f`. -/
theorem isCoarselyDense_zero_iff_surjective (f : M₁ → M₂) :
    IsCoarselyDense 0 f ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h y
    have h0 : dist y (f x) = 0 := le_antisymm (by simpa using hx) dist_nonneg
    exact ⟨x, (dist_eq_zero.mp h0).symm⟩
  · intro h y
    obtain ⟨x, rfl⟩ := h y
    exact ⟨x, by simp⟩

/-- **Proposition 2.7(2)** (`\label{prop:q-iso}`, sharpened): `f` is an `(A, B, 0)`-quasi-isometry
if and only if `f` satisfies the `(A, B)` quasi-isometric inequality (Q1) and is surjective. -/
theorem isQuasiIsometry_zero_iff_surjective (A B : ℕ) (f : M₁ → M₂) :
    IsQuasiIsometry A B 0 f ↔ IsQuasiIsometricInequality A B f ∧ Function.Surjective f := by
  unfold IsQuasiIsometry
  rw [isCoarselyDense_zero_iff_surjective]

/-- **Proposition 2.7(1)** (`\label{prop:q-iso}`, sharpened): `f` is a `(1, 0, 0)`-quasi-isometry
if and only if `f` is a surjective isometry. -/
theorem isQuasiIsometry_one_zero_zero_iff (f : M₁ → M₂) :
    IsQuasiIsometry 1 0 0 f ↔ Isometry f ∧ Function.Surjective f := by
  rw [isQuasiIsometry_zero_iff_surjective, isometry_iff_dist_eq]
  constructor
  · rintro ⟨⟨-, hq1⟩, hsurj⟩
    refine ⟨fun x y ↦ ?_, hsurj⟩
    have ⟨hlo, hhi⟩ := hq1 x y
    simp only [Nat.cast_one, div_one, one_mul, Nat.cast_zero, sub_zero, add_zero] at hlo hhi
    exact le_antisymm hhi hlo
  · rintro ⟨hiso, hsurj⟩
    refine ⟨⟨le_rfl, fun x y ↦ ?_⟩, hsurj⟩
    simp [hiso x y]

/-- **Proposition 2.7(3)**: every `(A, 0, C)`-quasi-isometry is injective.
-/
theorem IsQuasiIsometry.injective_of_add_zero {A C : ℕ} {f : M₁ → M₂}
    (hf : IsQuasiIsometry A 0 C f) :
    Function.Injective f := by
  intro x y hxy
  by_contra hne
  have hpos : 0 < dist x y := dist_pos.mpr hne
  have hA : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hf.1.1)
  have hlo := (hf.1.2 x y).1
  rw [hxy, dist_self, Nat.cast_zero, sub_zero] at hlo
  have hmul : (0 : ℝ) < (1 / (A : ℝ)) * dist x y := by positivity
  linarith

/-- Counterexample showing that the literal converse of Proposition 2.7(1)
requires surjectivity: the inclusion `0 ↦ 0` from `pathGraph 1` into `pathGraph 2` is an isometry
but not a `(1, 0, 0)`-quasi-isometry. -/
theorem counterexample_prop_q_iso_isometry :
    let h1 : (SimpleGraph.pathGraph 1).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    let h2 : (SimpleGraph.pathGraph 2).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    let _ : MetricSpace (GraphMetric (SimpleGraph.pathGraph 1)) := metricSpaceOfConnected h1
    let _ : MetricSpace (GraphMetric (SimpleGraph.pathGraph 2)) := metricSpaceOfConnected h2
    let f : GraphMetric (SimpleGraph.pathGraph 1) → GraphMetric (SimpleGraph.pathGraph 2) :=
      fun _ ↦ GraphMetric.ofVert (0 : Fin 2)
    Isometry f ∧ ¬ IsQuasiIsometry 1 0 0 f := by
  intro h1 h2 _ _ f
  constructor
  · rw [isometry_iff_dist_eq]
    intro x y
    have hxy : x = y := GraphMetric.ext (Subsingleton.elim x.toVert y.toVert)
    subst hxy
    simp
  · intro hf
    have hsurj : Function.Surjective f := (isQuasiIsometry_one_zero_zero_iff f).mp hf |>.2
    obtain ⟨x, hx⟩ := hsurj (GraphMetric.ofVert (1 : Fin 2))
    have h01 : (0 : Fin 2) = 1 := congrArg GraphMetric.toVert hx
    exact absurd h01 (by decide)

/-- Counterexample showing that the literal converse of Proposition 2.7(2)
for fixed `(A, B)` requires (Q1): the constant map from `pathGraph 3` to `pathGraph 1` is
surjective yet not a `(1, 0, 0)`-quasi-isometry. -/
theorem counterexample_prop_q_iso_surjective_fixed :
    let h3 : (SimpleGraph.pathGraph 3).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    let h1 : (SimpleGraph.pathGraph 1).Connected :=
      SimpleGraph.connected_pathGraph.mpr (by omega)
    let _ : MetricSpace (GraphMetric (SimpleGraph.pathGraph 3)) := metricSpaceOfConnected h3
    let _ : MetricSpace (GraphMetric (SimpleGraph.pathGraph 1)) := metricSpaceOfConnected h1
    let f : GraphMetric (SimpleGraph.pathGraph 3) → GraphMetric (SimpleGraph.pathGraph 1) :=
      fun _ ↦ GraphMetric.ofVert (0 : Fin 1)
    Function.Surjective f ∧ ¬ IsQuasiIsometry 1 0 0 f := by
  intro h3 h1 _ _ f
  refine ⟨fun y ↦ ⟨GraphMetric.ofVert (0 : Fin 3), GraphMetric.ext (Subsingleton.elim _ _)⟩, ?_⟩
  intro hf
  have hinj : Function.Injective f := hf.injective_of_add_zero
  have h01 : GraphMetric.ofVert (G := SimpleGraph.pathGraph 3) (0 : Fin 3) =
      GraphMetric.ofVert (G := SimpleGraph.pathGraph 3) (1 : Fin 3) := hinj rfl
  have hfin : (0 : Fin 3) = 1 := congrArg GraphMetric.toVert h01
  exact absurd hfin (by decide)

/-- Counterexample showing that even existentially over all `(A, B)`, surjectivity alone does not
imply `(A, B, 0)`-quasi-isometry on general metric spaces: `x ↦ x ^ 3` on `ℝ` is surjective but not
an `(A, B, 0)`-quasi-isometry for any `A, B : ℕ`. -/
theorem counterexample_prop_q_iso_surjective_real :
    Function.Surjective (fun x : ℝ ↦ x ^ 3) ∧
      ∀ A B : ℕ, ¬ IsQuasiIsometry A B 0 (fun x : ℝ ↦ x ^ 3) := by
  constructor
  · intro y
    by_cases hy : 0 ≤ y
    · refine ⟨y ^ ((1 : ℝ) / 3), ?_⟩
      dsimp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    · have hyn : 0 ≤ -y := by linarith
      refine ⟨-((-y) ^ ((1 : ℝ) / 3)), ?_⟩
      dsimp only
      have hcube : ((-y) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = -y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hyn]
        norm_num
      have hneg :
          (-((-y) ^ ((1 : ℝ) / 3))) ^ (3 : ℕ) = -(((-y) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ)) := by
        ring
      rw [hneg, hcube, neg_neg]
  · intro A B hf
    let x : ℝ := (A + B + 2 : ℕ)
    have hhi := (hf.1.2 x 0).2
    dsimp only at hhi
    have hx_pos : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have hdist_x : dist x 0 = x := by simp [abs_of_nonneg hx_pos]
    have hdist_fx : dist (x ^ 3) ((0 : ℝ) ^ 3) = x ^ 3 := by simp [abs_of_nonneg hx_pos]
    rw [hdist_x, hdist_fx] at hhi
    have hx_eq : x = (A : ℝ) + (B : ℝ) + 2 := by
      dsimp only [x]
      push_cast
      ring
    have hA_nn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
    have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hx_ge_two : (2 : ℝ) ≤ x := by linarith
    have hx2 : 2 * x ≤ x ^ 2 := by nlinarith
    have hx3 : x ^ 2 < x ^ 3 := by nlinarith
    nlinarith

end QuasiIsometry

/-- Two metric spaces are *quasi-isometric* if there exist integer constants `A, B, C` and an
`(A, B, C)`-quasi-isometry between them (Section 2.2, lines 293–295). -/
def AreQuasiIsometric (M₁ M₂ : Type*) [MetricSpace M₁] [MetricSpace M₂] : Prop :=
  ∃ (A B C : ℕ) (f : M₁ → M₂), IsQuasiIsometry A B C f

/-- Reflexivity of `AreQuasiIsometric`: `id` is a `(1, 0, 0)`-quasi-isometry. -/
theorem areQuasiIsometric_refl (M : Type*) [MetricSpace M] : AreQuasiIsometric M M :=
  ⟨1, 0, 0, id, (isQuasiIsometry_one_zero_zero_iff id).mpr ⟨isometry_id, Function.surjective_id⟩⟩

section QuasiIsometryEquiv

variable {M₁ M₂ M₃ : Type*} [MetricSpace M₁] [MetricSpace M₂] [MetricSpace M₃]

/-- Composition of an `(A₁, B₁, C₁)`-quasi-isometry and an `(A₂, B₂, C₂)`-quasi-isometry is an
`(A₁ * A₂, A₂ * B₁ + B₂, A₂ * C₁ + B₂ + C₂)`-quasi-isometry. -/
theorem IsQuasiIsometry.comp {A₁ B₁ C₁ A₂ B₂ C₂ : ℕ} {f : M₁ → M₂} {g : M₂ → M₃}
    (hf : IsQuasiIsometry A₁ B₁ C₁ f) (hg : IsQuasiIsometry A₂ B₂ C₂ g) :
    IsQuasiIsometry (A₁ * A₂) (A₂ * B₁ + B₂) (A₂ * C₁ + B₂ + C₂) (g ∘ f) := by
  have hA1_pos : (0 : ℝ) < (A₁ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hf.1.1
  have hA2_pos : (0 : ℝ) < (A₂ : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hg.1.1
  have hA2_ge1 : (1 : ℝ) ≤ (A₂ : ℝ) := by exact_mod_cast hg.1.1
  refine ⟨⟨Nat.mul_pos hf.1.1 hg.1.1, fun x y ↦ ?_⟩, fun z ↦ ?_⟩
  · have ⟨hf_lo, hf_hi⟩ := hf.1.2 x y
    have ⟨hg_lo, hg_hi⟩ := hg.1.2 (f x) (f y)
    dsimp only [Function.comp_apply]
    constructor
    · have h1 : (1 / (A₂ : ℝ)) * ((1 / (A₁ : ℝ)) * dist x y - (B₁ : ℝ)) - (B₂ : ℝ) ≤
          dist (g (f x)) (g (f y)) := by
        have hmul := mul_le_mul_of_nonneg_left hf_lo (by positivity : (0 : ℝ) ≤ 1 / (A₂ : ℝ))
        linarith
      have hB1_le : (B₁ : ℝ) / (A₂ : ℝ) ≤ (A₂ : ℝ) * (B₁ : ℝ) := by
        have hB1_nn : (0 : ℝ) ≤ (B₁ : ℝ) := Nat.cast_nonneg B₁
        have hdiv : (B₁ : ℝ) / (A₂ : ℝ) ≤ (B₁ : ℝ) := div_le_self hB1_nn hA2_ge1
        have hmul : (B₁ : ℝ) ≤ (A₂ : ℝ) * (B₁ : ℝ) := le_mul_of_one_le_left hB1_nn hA2_ge1
        linarith
      have hmul_eq : (1 / ((A₁ * A₂ : ℕ) : ℝ)) * dist x y =
          (1 / (A₂ : ℝ)) * ((1 / (A₁ : ℝ)) * dist x y) := by
        push_cast
        field_simp
      push_cast at hmul_eq ⊢
      rw [hmul_eq]
      have hring : (1 / (A₂ : ℝ)) * ((1 / (A₁ : ℝ)) * dist x y - (B₁ : ℝ)) =
          (1 / (A₂ : ℝ)) * ((1 / (A₁ : ℝ)) * dist x y) - (B₁ : ℝ) / (A₂ : ℝ) := by ring
      linarith
    · have hmul := mul_le_mul_of_nonneg_left hf_hi (by positivity : (0 : ℝ) ≤ (A₂ : ℝ))
      push_cast
      nlinarith
  · obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    refine ⟨x, ?_⟩
    dsimp only [Function.comp_apply]
    have htri : dist z (g (f x)) ≤ dist z (g y) + dist (g y) (g (f x)) := dist_triangle _ _ _
    have hhi := (hg.1.2 y (f x)).2
    have hmul := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ (A₂ : ℝ))
    push_cast
    linarith

/-- Transitivity of `AreQuasiIsometric`. -/
theorem areQuasiIsometric_trans (h₁₂ : AreQuasiIsometric M₁ M₂)
    (h₂₃ : AreQuasiIsometric M₂ M₃) :
    AreQuasiIsometric M₁ M₃ := by
  obtain ⟨A₁, B₁, C₁, f, hf⟩ := h₁₂
  obtain ⟨A₂, B₂, C₂, g, hg⟩ := h₂₃
  exact ⟨_, _, _, g ∘ f, hf.comp hg⟩

/-- Symmetry of `AreQuasiIsometric` (Section 2.2, line 295). -/
theorem areQuasiIsometric_symm (h₁₂ : AreQuasiIsometric M₁ M₂) :
    AreQuasiIsometric M₂ M₁ := by
  classical
  obtain ⟨A, B, C, f, hf⟩ := h₁₂
  let g : M₂ → M₁ := fun y ↦ Classical.choose (hf.2 y)
  have hg_dist : ∀ y : M₂, dist y (f (g y)) ≤ (C : ℝ) := fun y ↦ Classical.choose_spec (hf.2 y)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hf.1.1
  have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hf.1.1
  refine ⟨A, A * (B + 2 * C), A * (B + C), g, ⟨hf.1.1, fun y₁ y₂ ↦ ?_⟩, fun x ↦ ?_⟩
  · have ⟨hlo, hhi⟩ := hf.1.2 (g y₁) (g y₂)
    have ht1 : dist (f (g y₁)) (f (g y₂)) ≤ dist y₁ y₂ + 2 * (C : ℝ) := by
      have h1 := dist_triangle (f (g y₁)) y₁ (f (g y₂))
      have h2 := dist_triangle y₁ y₂ (f (g y₂))
      rw [dist_comm (f (g y₁)) y₁] at h1
      linarith [hg_dist y₁, hg_dist y₂]
    have ht2 : dist y₁ y₂ ≤ dist (f (g y₁)) (f (g y₂)) + 2 * (C : ℝ) := by
      have h1 := dist_triangle y₁ (f (g y₁)) y₂
      have h2 := dist_triangle (f (g y₁)) (f (g y₂)) y₂
      rw [dist_comm (f (g y₂)) y₂] at h2
      linarith [hg_dist y₁, hg_dist y₂]
    constructor
    · have h1 : dist y₁ y₂ - 2 * (C : ℝ) - (B : ℝ) ≤ (A : ℝ) * dist (g y₁) (g y₂) := by linarith
      have h2 : (1 / (A : ℝ)) * (dist y₁ y₂ - 2 * (C : ℝ) - (B : ℝ)) ≤ dist (g y₁) (g y₂) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (A : ℝ))
        have hsimp : (1 / (A : ℝ)) * ((A : ℝ) * dist (g y₁) (g y₂)) = dist (g y₁) (g y₂) := by
          field_simp
        linarith
      have hBC_nn : (0 : ℝ) ≤ (B : ℝ) + 2 * (C : ℝ) := by positivity
      have hdiv : ((B : ℝ) + 2 * (C : ℝ)) / (A : ℝ) ≤ (A : ℝ) * ((B : ℝ) + 2 * (C : ℝ)) := by
        have hd : ((B : ℝ) + 2 * (C : ℝ)) / (A : ℝ) ≤ (B : ℝ) + 2 * (C : ℝ) :=
          div_le_self hBC_nn hA_ge1
        have hm : (B : ℝ) + 2 * (C : ℝ) ≤ (A : ℝ) * ((B : ℝ) + 2 * (C : ℝ)) :=
          le_mul_of_one_le_left hBC_nn hA_ge1
        linarith
      push_cast
      have hring : (1 / (A : ℝ)) * (dist y₁ y₂ - 2 * (C : ℝ) - (B : ℝ)) =
          (1 / (A : ℝ)) * dist y₁ y₂ - ((B : ℝ) + 2 * (C : ℝ)) / (A : ℝ) := by ring
      linarith
    · have h1 : (1 / (A : ℝ)) * dist (g y₁) (g y₂) ≤ dist y₁ y₂ + 2 * (C : ℝ) + (B : ℝ) := by
        linarith
      have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
      have hsimp : (A : ℝ) * ((1 / (A : ℝ)) * dist (g y₁) (g y₂)) = dist (g y₁) (g y₂) := by
        field_simp
      push_cast
      linarith
  · refine ⟨f x, ?_⟩
    have hlo := (hf.1.2 x (g (f x))).1
    have hC := hg_dist (f x)
    have h1 : (1 / (A : ℝ)) * dist x (g (f x)) ≤ (B : ℝ) + (C : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left h1 (le_of_lt hA_pos)
    have hsimp : (A : ℝ) * ((1 / (A : ℝ)) * dist x (g (f x))) = dist x (g (f x)) := by
      field_simp
    push_cast
    linarith

/-- Every finite connected graph `G` is `(1, G.diam, 0)`-quasi-isometric to the singleton graph
`pathGraph 1` via the constant map (Section 2.2, lines 297–299). -/
theorem isGraphQuasiIsometry_to_singleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) :
    IsGraphQuasiIsometry G (SimpleGraph.pathGraph 1) 1 G.diam 0 (fun _ ↦ (0 : Fin 1)) := by
  have : Nonempty V := hG.nonempty
  have hdiam_ne : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  refine ⟨⟨le_rfl, fun x y ↦ ?_⟩, fun y ↦ ⟨hG.nonempty.some, ?_⟩⟩
  · have hle : (G.dist x y : ℝ) ≤ (G.diam : ℝ) := by
      exact_mod_cast G.dist_le_diam hdiam_ne (u := x) (v := y)
    have hnn : (0 : ℝ) ≤ (G.dist x y : ℝ) := Nat.cast_nonneg _
    have hdnn : (0 : ℝ) ≤ (G.diam : ℝ) := Nat.cast_nonneg _
    simp only [SimpleGraph.dist_self, Nat.cast_zero, Nat.cast_one, div_one, one_mul]
    constructor <;> linarith
  · have hy : y = 0 := Subsingleton.elim y 0
    subst hy
    simp

end QuasiIsometryEquiv

end Papers.arxiv_2111_13238
