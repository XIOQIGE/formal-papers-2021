module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Inkulu, A. Singh, "Vertex Fault-Tolerant
   Spanners for Weighted Points in Polygonal Domains", arXiv:2103.05931,
   https://arxiv.org/abs/2103.05931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import PaperLib.Topology.JordanCurve.Enclosure
public import TauCeti.Geometry.Polygon.Simple
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Vertex Fault-Tolerant Spanners for Weighted Points

This module defines the fundamental metric, graph-spanner, pair-decomposition, and geometric
carriers used throughout the formalization of R. Inkulu and A. Singh, *"Vertex Fault-Tolerant
Spanners for Weighted Points in Polygonal Domains"* (`arXiv:2103.05931`):

1. **Weighted metric and vertex fault-tolerant spanners (`weightedPointDist`,
   `graphWeightedDist`, `IsWeightedTSpanner`, `IsVFTSWP`)**: the additively weighted point metric
   `d_w(p, q) = w(p) + d(p, q) + w(q)` (`p ≠ q`), `0` (`p = q`), and `(k, t, w)`-VFTSWP on
   `SimpleGraph` via `graphWeightedDist`.
2. **1D semi-separated pair decompositions (`IsSSPD`, `sspdWeight`, `includeEdgesUsingSSPD`)**:
   indexed `s`-SSPD of finite real point configurations and Algorithm 2 (`algo:addedgessspd`).
3. **Geometric domains and geodesic distance (`SimplePolygonDomain`, `PolygonalDomain`,
   `TriangulatedConvexPolygon`, `PolyhedralTerrain`, `geodesicDist`, `IsGeodesicProjection`)**:
   genuine `TauCeti.SimplePolygon`, `TauCeti.filledHull`, `TauCeti.jordanInside`,
   `EuclideanSpace ℝ (Fin 3)`, and `TauCeti.intrinsicEDist` carriers.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2103_05931

/-! ### 1. Weighted Point Metric and Vertex Fault-Tolerant Spanners -/

section WeightedSpanners

variable {V : Type*}

/-- The additively weighted distance function `d_w(p, q)` associated with a base distance
`d : V → V → ℝ` and vertex weight function `w : V → ℝ`: equals `w p + d p q + w q` for `p ≠ q`,
and `0` for `p = q` (`main.tex`, §1 Terminology). -/
noncomputable def weightedPointDist (d : V → V → ℝ) (w : V → ℝ) (p q : V) : ℝ := by
  classical exact if p = q then 0 else w p + d p q + w q

/-- Self-distance under `weightedPointDist` is zero. -/
@[simp]
theorem weightedPointDist_self (d : V → V → ℝ) (w : V → ℝ) (p : V) :
    weightedPointDist d w p p = 0 := by
  classical simp [weightedPointDist]

/-- Value of `weightedPointDist` on distinct points. -/
theorem weightedPointDist_of_ne {d : V → V → ℝ} {w : V → ℝ} {p q : V} (hpq : p ≠ q) :
    weightedPointDist d w p q = w p + d p q + w q := by
  classical simp [weightedPointDist, hpq]

/-- Symmetry of `weightedPointDist` when the base distance is symmetric. -/
theorem weightedPointDist_symm {d : V → V → ℝ} (hsym : ∀ x y, d x y = d y x) (w : V → ℝ)
    (p q : V) : weightedPointDist d w p q = weightedPointDist d w q p := by
  classical
  by_cases h : p = q
  · subst h; simp
  · rw [weightedPointDist_of_ne h, weightedPointDist_of_ne (Ne.symm h), hsym p q]
    ring

/-- Nonnegativity of `weightedPointDist` for nonnegative base distances and vertex weights. -/
theorem weightedPointDist_nonneg {d : V → V → ℝ} {w : V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hw : ∀ x, 0 ≤ w x) (p q : V) :
    0 ≤ weightedPointDist d w p q := by
  classical
  by_cases h : p = q
  · subst h; simp
  · rw [weightedPointDist_of_ne h]
    linarith [hd p q, hw p, hw q]

/-- The base distance is bounded above by `weightedPointDist` when vertex weights are
nonnegative and `d p p = 0`. -/
theorem base_le_weightedPointDist {d : V → V → ℝ} {w : V → ℝ}
    (hd0 : ∀ x, d x x = 0) (hw : ∀ x, 0 ≤ w x) (p q : V) :
    d p q ≤ weightedPointDist d w p q := by
  by_cases h : p = q
  · subst h; rw [weightedPointDist_self, hd0 p]
  · rw [weightedPointDist_of_ne h]; linarith [hw p, hw q]

/-- Triangle inequality for `weightedPointDist` whenever `d` satisfies the triangle inequality,
`d x x = 0`, and vertex weights are nonnegative. -/
theorem weightedPointDist_triangle {d : V → V → ℝ} {w : V → ℝ}
    (hd0 : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hw : ∀ x, 0 ≤ w x) (p r q : V) :
    weightedPointDist d w p q ≤ weightedPointDist d w p r + weightedPointDist d w r q := by
  by_cases hpq : p = q
  · subst hpq
    rw [weightedPointDist_self]
    have h1 : 0 ≤ d p r + d r p := by linarith [htri p r p, hd0 p]
    by_cases hpr : p = r
    · subst hpr; simp
    · rw [weightedPointDist_of_ne hpr, weightedPointDist_of_ne (Ne.symm hpr)]
      linarith [hw p, hw r]
  · by_cases hpr : p = r
    · subst hpr; simp
    · by_cases hrq : r = q
      · subst hrq; simp
      · rw [weightedPointDist_of_ne hpq, weightedPointDist_of_ne hpr, weightedPointDist_of_ne hrq]
        linarith [htri p r q, hw r]

/-- Total weight of a walk `γ` in a simple graph `G` under symmetric edge weight function
`edgeW : V → V → ℝ`. -/
def walkWeight {G : SimpleGraph V} (edgeW : V → V → ℝ) :
    ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ rest => edgeW u v + walkWeight edgeW rest

/-- The empty walk has weight `0`. -/
@[simp]
theorem walkWeight_nil {G : SimpleGraph V} (edgeW : V → V → ℝ) (u : V) :
    walkWeight edgeW (SimpleGraph.Walk.nil (G := G) (u := u)) = 0 := by rfl

/-- Weight of a `cons` walk. -/
@[simp]
theorem walkWeight_cons {G : SimpleGraph V} (edgeW : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (rest : G.Walk v z) :
    walkWeight edgeW (SimpleGraph.Walk.cons h rest) = edgeW u v + walkWeight edgeW rest := by rfl

/-- Concatenation is additive for `walkWeight`. -/
@[simp]
theorem walkWeight_append {G : SimpleGraph V} (edgeW : V → V → ℝ) {u v z : V}
    (γ₁ : G.Walk u v) (γ₂ : G.Walk v z) :
    walkWeight edgeW (γ₁.append γ₂) = walkWeight edgeW γ₁ + walkWeight edgeW γ₂ := by
  induction γ₁ with
  | nil => simp [walkWeight]
  | cons _ _ ih => simp [walkWeight, ih, add_assoc]

/-- `walkWeight` is preserved under `SimpleGraph.Walk.mapLe`. -/
theorem walkWeight_mapLe {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (edgeW : V → V → ℝ)
    {u v : V} (γ : G₁.Walk u v) :
    walkWeight edgeW (γ.mapLe hle) = walkWeight edgeW γ := by
  induction γ with
  | nil => rfl
  | cons _ _ ih => simp [SimpleGraph.Walk.mapLe, walkWeight, ih]

/-- Shortest-path distance `d_G(u, v)` in an edge-weighted simple graph `G` with edge weights
`edgeW : V → V → ℝ`: infimum of `walkWeight edgeW γ` over all walks `γ : G.Walk u v`
(`main.tex`, §1 line 80 & line 187). -/
noncomputable def graphWeightedDist (G : SimpleGraph V) (edgeW : V → V → ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ γ : G.Walk u v, walkWeight edgeW γ = r}

/-- Nonnegativity of `walkWeight` when all edge weights are nonnegative. -/
theorem walkWeight_nonneg {G : SimpleGraph V} {edgeW : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ edgeW x y) {u v : V} (γ : G.Walk u v) :
    0 ≤ walkWeight edgeW γ := by
  induction γ with
  | nil => exact le_rfl
  | cons hadj _ ih => exact add_nonneg (hw hadj) ih

/-- Every walk gives an upper bound on `graphWeightedDist` when edge weights are nonnegative. -/
theorem graphWeightedDist_le_walkWeight {G : SimpleGraph V} {edgeW : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ edgeW x y) {u v : V} (γ : G.Walk u v) :
    graphWeightedDist G edgeW u v ≤ walkWeight edgeW γ := by
  apply csInf_le
  · exact ⟨0, fun _ ⟨γ', hγ'⟩ ↦ hγ' ▸ walkWeight_nonneg hw γ'⟩
  · exact ⟨γ, rfl⟩

/-- Lower bound on `graphWeightedDist` from a uniform lower bound over all walks. -/
theorem le_graphWeightedDist {G : SimpleGraph V} {edgeW : V → V → ℝ} {u v : V} {r : ℝ}
    (hreach : G.Reachable u v) (h : ∀ γ : G.Walk u v, r ≤ walkWeight edgeW γ) :
    r ≤ graphWeightedDist G edgeW u v := by
  obtain ⟨γ₀⟩ := hreach
  exact le_csInf ⟨walkWeight edgeW γ₀, γ₀, rfl⟩ fun _ ⟨γ, hγ⟩ ↦ hγ ▸ h γ

/-- Triangle inequality for `graphWeightedDist` when edge weights are nonnegative. -/
theorem graphWeightedDist_triangle {G : SimpleGraph V} {edgeW : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ edgeW x y) {u v z : V}
    (huv : G.Reachable u v) (hvz : G.Reachable v z) :
    graphWeightedDist G edgeW u z ≤
      graphWeightedDist G edgeW u v + graphWeightedDist G edgeW v z := by
  have h1 : ∀ γ₁ : G.Walk u v,
      graphWeightedDist G edgeW u z - walkWeight edgeW γ₁ ≤ graphWeightedDist G edgeW v z := by
    intro γ₁
    refine le_graphWeightedDist hvz fun γ₂ ↦ ?_
    have hle := graphWeightedDist_le_walkWeight hw (γ₁.append γ₂)
    rw [walkWeight_append] at hle
    linarith
  have h2 : graphWeightedDist G edgeW u z - graphWeightedDist G edgeW v z ≤
      graphWeightedDist G edgeW u v := by
    refine le_graphWeightedDist huv fun γ₁ ↦ ?_
    linarith [h1 γ₁]
  linarith

/-- Symmetry of `graphWeightedDist` when the edge weights are symmetric. -/
theorem graphWeightedDist_comm {G : SimpleGraph V} {edgeW : V → V → ℝ}
    (hsym : ∀ a b, edgeW a b = edgeW b a) (u v : V) :
    graphWeightedDist G edgeW u v = graphWeightedDist G edgeW v u := by
  have hrev : ∀ {a b : V} (γ : G.Walk a b), walkWeight edgeW γ.reverse = walkWeight edgeW γ := by
    intro a b γ
    induction γ with
    | nil => rfl
    | @cons a b c hadj rest ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, ih]
      simp [hsym a b, add_comm]
  unfold graphWeightedDist
  congr 1
  ext r
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨γ.reverse, hrev γ⟩
  · rintro ⟨γ, rfl⟩; exact ⟨γ.reverse, hrev γ⟩

/-- Lower bound: the weighted length of any walk in `G` with edge weights `weightedPointDist d w`
is at least `weightedPointDist d w p q`. -/
theorem weightedPointDist_le_walkWeight {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ}
    (hd0 : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    (hw : ∀ x, 0 ≤ w x) {p q : V} (γ : G.Walk p q) :
    weightedPointDist d w p q ≤ walkWeight (weightedPointDist d w) γ := by
  induction γ with
  | nil => simp [walkWeight]
  | @cons u v z _ rest ih =>
    simp only [walkWeight]
    exact (weightedPointDist_triangle hd0 htri hw u v z).trans (by linarith)

/-- A graph `G` on vertex set `V` is a **weighted `t`-spanner** for `(d, w)` if every pair
`p, q : V` is connected in `G` and satisfies `d_w(p, q) ≤ d_G(p, q) ≤ t · d_w(p, q)` where edges
of `G` carry weight `d_w` (`main.tex`, §1 Terminology). -/
def IsWeightedTSpanner (G : SimpleGraph V) (d : V → V → ℝ) (w : V → ℝ) (t : ℝ) : Prop :=
  ∀ p q : V, G.Reachable p q ∧
    weightedPointDist d w p q ≤ graphWeightedDist G (weightedPointDist d w) p q ∧
    graphWeightedDist G (weightedPointDist d w) p q ≤ t * weightedPointDist d w p q

/-- Characterization of `IsWeightedTSpanner`. -/
theorem isWeightedTSpanner_iff {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ} {t : ℝ} :
    IsWeightedTSpanner G d w t ↔
      ∀ p q : V, G.Reachable p q ∧
        weightedPointDist d w p q ≤ graphWeightedDist G (weightedPointDist d w) p q ∧
        graphWeightedDist G (weightedPointDist d w) p q ≤ t * weightedPointDist d w p q :=
  Iff.rfl

/-- Sufficient condition for `IsWeightedTSpanner`: if `d` is a nonnegative pseudometric and `w ≥ 0`,
one only needs reachability and the upper stretch bound on distinct pairs `p ≠ q`. -/
theorem isWeightedTSpanner_of_upper {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ} {t : ℝ}
    (hd0 : ∀ x, d x x = 0) (hd : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hw : ∀ x, 0 ≤ w x)
    (hup : ∀ p q : V, p ≠ q → G.Reachable p q ∧
      graphWeightedDist G (weightedPointDist d w) p q ≤ t * weightedPointDist d w p q) :
    IsWeightedTSpanner G d w t := by
  intro p q
  by_cases hpq : p = q
  · subst hpq
    have hzero : graphWeightedDist G (weightedPointDist d w) p p = 0 := by
      have hle : graphWeightedDist G (weightedPointDist d w) p p ≤ 0 := by
        simpa [walkWeight] using
          graphWeightedDist_le_walkWeight
            (hw := fun _ _ _ ↦ weightedPointDist_nonneg hd hw _ _)
            (SimpleGraph.Walk.nil (G := G) (u := p))
      have hge : 0 ≤ graphWeightedDist G (weightedPointDist d w) p p := by
        unfold graphWeightedDist
        exact Real.sInf_nonneg fun _ ⟨γ, hγ⟩ ↦ hγ ▸
          walkWeight_nonneg (fun _ _ _ ↦ weightedPointDist_nonneg hd hw _ _) γ
      linarith
    refine ⟨SimpleGraph.Reachable.refl p, ?_, ?_⟩ <;> simp [hzero]
  · obtain ⟨hreach, hub⟩ := hup p q hpq
    refine ⟨hreach, ?_, hub⟩
    unfold graphWeightedDist
    obtain ⟨γ₀⟩ := hreach
    refine le_csInf ⟨walkWeight (weightedPointDist d w) γ₀, γ₀, rfl⟩ ?_
    rintro _ ⟨γ, rfl⟩
    exact weightedPointDist_le_walkWeight hd0 htri hw γ

/-- A graph `G` on `V` is a **`(k, t, w)`-vertex fault-tolerant spanner for weighted points**
(`(k, t, w)`-VFTSWP) if for every fault set `F : Finset V` with `F.card ≤ k`, the induced graph
`G.induce (F : Set V)ᶜ` is a weighted `t`-spanner for the restricted metric on `(F : Set V)ᶜ`
(`main.tex`, §1 Terminology). -/
def IsVFTSWP (G : SimpleGraph V) (d : V → V → ℝ) (w : V → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∀ F : Finset V, F.card ≤ k →
    IsWeightedTSpanner (G.induce (F : Set V)ᶜ)
      (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1) t

/-- Characterization of `IsVFTSWP`. -/
theorem isVFTSWP_iff {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ} {k : ℕ} {t : ℝ} :
    IsVFTSWP G d w k t ↔
      ∀ F : Finset V, F.card ≤ k →
        IsWeightedTSpanner (G.induce (F : Set V)ᶜ)
          (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1) t :=
  Iff.rfl

/-- Increasing the stretch factor preserves `IsVFTSWP`. -/
theorem IsVFTSWP.mono_stretch {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ}
    {k : ℕ} {t₁ t₂ : ℝ} (hd : ∀ x y, 0 ≤ d x y) (hw : ∀ x, 0 ≤ w x)
    (h : IsVFTSWP G d w k t₁) (ht : t₁ ≤ t₂) : IsVFTSWP G d w k t₂ := by
  intro F hF p q
  obtain ⟨hr, hlo, hhi⟩ := h F hF p q
  refine ⟨hr, hlo, hhi.trans ?_⟩
  exact mul_le_mul_of_nonneg_right ht
    (weightedPointDist_nonneg (fun x y ↦ hd x.1 y.1) (fun x ↦ hw x.1) p q)

/-- Adding edges to a `(k, t, w)`-VFTSWP preserves the `(k, t, w)`-VFTSWP property. -/
theorem IsVFTSWP.mono_graph {G₁ G₂ : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ}
    {k : ℕ} {t : ℝ} (hd0 : ∀ x, d x x = 0) (hd : ∀ x y, 0 ≤ d x y)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hw : ∀ x, 0 ≤ w x)
    (h : IsVFTSWP G₁ d w k t) (hle : G₁ ≤ G₂) : IsVFTSWP G₂ d w k t := by
  intro F hF
  apply isWeightedTSpanner_of_upper (G := G₂.induce (F : Set V)ᶜ)
    (d := fun x y : ↥(F : Set V)ᶜ ↦ d x.1 y.1) (w := fun x : ↥(F : Set V)ᶜ ↦ w x.1)
    (fun x ↦ hd0 x.1) (fun x y ↦ hd x.1 y.1)
    (fun x y z ↦ htri x.1 y.1 z.1) (fun x ↦ hw x.1)
  intro p q _
  obtain ⟨hr₁, -, hhi₁⟩ := h F hF p q
  have hind : G₁.induce (F : Set V)ᶜ ≤ G₂.induce (F : Set V)ᶜ := fun _ _ hadj ↦ hle hadj
  have hr₂ : (G₂.induce (F : Set V)ᶜ).Reachable p q := by
    obtain ⟨γ⟩ := hr₁
    exact ⟨γ.mapLe hind⟩
  refine ⟨hr₂, ?_⟩
  have hanti : graphWeightedDist (G₂.induce (F : Set V)ᶜ)
      (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) p q ≤
      graphWeightedDist (G₁.induce (F : Set V)ᶜ)
        (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) p q := by
    let ew := weightedPointDist (fun x y : ↥(F : Set V)ᶜ ↦ d x.1 y.1) (fun x ↦ w x.1)
    unfold graphWeightedDist
    obtain ⟨γ₀⟩ := hr₁
    refine le_csInf ⟨walkWeight ew γ₀, γ₀, rfl⟩ ?_
    rintro _ ⟨γ, rfl⟩
    have hmem : walkWeight ew (γ.mapLe hind) ∈
        {r : ℝ | ∃ γ' : (G₂.induce (F : Set V)ᶜ).Walk p q, walkWeight ew γ' = r} :=
      ⟨γ.mapLe hind, rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ γ' : (G₂.induce (F : Set V)ᶜ).Walk p q, walkWeight ew γ' = r} :=
      ⟨0, fun _ ⟨γ', hγ'⟩ ↦ hγ' ▸ walkWeight_nonneg
        (fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ hd a.1 b.1) (fun a ↦ hw a.1) x y) γ'⟩
    exact (csInf_le hbdd hmem).trans_eq (walkWeight_mapLe hind ew γ)
  exact hanti.trans hhi₁

/-- A 2-hop bound in `G.induce (F : Set V)ᶜ`: if `c ∉ F` and both `G.Adj p c` and `G.Adj c q`,
then `d_{G \ F}(p, q) ≤ d_w(p, c) + d_w(c, q)`. -/
theorem weightedDist_induce_le_two_hop {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hw : ∀ x, 0 ≤ w x) {F : Finset V}
    {p c q : ↥(F : Set V)ᶜ} (hpc : G.Adj p.1 c.1) (hcq : G.Adj c.1 q.1) :
    (G.induce (F : Set V)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set V)ᶜ)
        (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) p q ≤
      weightedPointDist d w p.1 c.1 + weightedPointDist d w c.1 q.1 := by
  let γ : (G.induce (F : Set V)ᶜ).Walk p q := .cons hpc (.cons hcq .nil)
  refine ⟨⟨γ⟩, ?_⟩
  have hle := graphWeightedDist_le_walkWeight
    (hw := fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ hd a.1 b.1) (fun a ↦ hw a.1) x y) γ
  have hw_eq : walkWeight (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) γ =
      weightedPointDist d w p.1 c.1 + weightedPointDist d w c.1 q.1 := by
    have hpc_ne' : p.1 ≠ c.1 := G.ne_of_adj hpc
    have hcq_ne' : c.1 ≠ q.1 := G.ne_of_adj hcq
    have hpc_ne : p ≠ c := fun h ↦ hpc_ne' (congrArg Subtype.val h)
    have hcq_ne : c ≠ q := fun h ↦ hcq_ne' (congrArg Subtype.val h)
    simp only [γ, walkWeight, add_zero,
      weightedPointDist_of_ne hpc_ne, weightedPointDist_of_ne hcq_ne,
      weightedPointDist_of_ne hpc_ne', weightedPointDist_of_ne hcq_ne']
  exact hle.trans_eq hw_eq

/-- A 1-hop bound in `G.induce (F : Set V)ᶜ`: if `G.Adj p.1 q.1`, then `p` and `q` are reachable
and `d_{G \ F}(p, q) ≤ d_w(p, q)`. -/
theorem weightedDist_induce_le_one_hop {G : SimpleGraph V} {d : V → V → ℝ} {w : V → ℝ}
    (hd : ∀ x y, 0 ≤ d x y) (hw : ∀ x, 0 ≤ w x) {F : Finset V}
    {p q : ↥(F : Set V)ᶜ} (hpq : G.Adj p.1 q.1) :
    (G.induce (F : Set V)ᶜ).Reachable p q ∧
      graphWeightedDist (G.induce (F : Set V)ᶜ)
        (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) p q ≤
      weightedPointDist d w p.1 q.1 := by
  let γ : (G.induce (F : Set V)ᶜ).Walk p q := .cons hpq .nil
  refine ⟨⟨γ⟩, ?_⟩
  have hle := graphWeightedDist_le_walkWeight
    (hw := fun x y _ ↦ weightedPointDist_nonneg (fun a b ↦ hd a.1 b.1) (fun a ↦ hw a.1) x y) γ
  have hne' : p.1 ≠ q.1 := G.ne_of_adj hpq
  have hne : p ≠ q := fun h ↦ hne' (congrArg Subtype.val h)
  have hw_eq : walkWeight (weightedPointDist (fun x y ↦ d x.1 y.1) (fun x ↦ w x.1)) γ =
      weightedPointDist d w p.1 q.1 := by
    simp only [γ, walkWeight, add_zero,
      weightedPointDist_of_ne hne, weightedPointDist_of_ne hne']
  exact hle.trans_eq hw_eq

end WeightedSpanners

/-! ### 2. 1D Semi-Separated Pair Decompositions and Algorithm 2 -/

section SSPD

variable {ι : Type*}

/-- Minimum enclosing interval radius of a nonempty finite set of real numbers `f '' A`:
`(max - min) / 2`, and `0` when `A` is empty. -/
noncomputable def realRadius (f : ι → ℝ) (A : Finset ι) : ℝ :=
  if h : A.Nonempty then (A.sup' h f - A.inf' h f) / 2 else 0

/-- Distance between the minimum enclosing intervals of two nonempty finite sets of real numbers
`f '' A` and `f '' B`, and `0` if either set is empty. -/
noncomputable def realIntervalDist (f : ι → ℝ) (A B : Finset ι) : ℝ :=
  if h : A.Nonempty ∧ B.Nonempty then
    max 0 (max (B.inf' h.2 f - A.sup' h.1 f) (A.inf' h.1 f - B.sup' h.2 f))
  else 0

/-- `realRadius` of a nonempty finite set. -/
theorem realRadius_of_nonempty (f : ι → ℝ) {A : Finset ι} (h : A.Nonempty) :
    realRadius f A = (A.sup' h f - A.inf' h f) / 2 := by
  simp only [realRadius, h, ↓reduceDIte]

/-- `realRadius` of the empty finset is `0`. -/
@[simp]
theorem realRadius_empty (f : ι → ℝ) : realRadius f ∅ = 0 := by
  simp [realRadius]

/-- `realRadius` is invariant under constant shifts of `f`. -/
theorem realRadius_sub_const (f : ι → ℝ) (c : ℝ) (A : Finset ι) :
    realRadius (fun x ↦ f x - c) A = realRadius f A := by
  unfold realRadius
  split_ifs with hne
  · have hsup : A.sup' hne (fun x ↦ f x - c) = A.sup' hne f - c := by
      apply le_antisymm
      · exact Finset.sup'_le hne _ fun a ha ↦ sub_le_sub_right (Finset.le_sup' f ha) c
      · rw [sub_le_iff_le_add]
        refine Finset.sup'_le hne f fun a ha ↦ ?_
        have := Finset.le_sup' (fun x ↦ f x - c) ha; linarith
    have hinf : A.inf' hne (fun x ↦ f x - c) = A.inf' hne f - c := by
      apply le_antisymm
      · rw [le_sub_iff_add_le]
        refine Finset.le_inf' hne f fun a ha ↦ ?_
        have := Finset.inf'_le (fun x ↦ f x - c) ha; linarith
      · exact Finset.le_inf' hne _ fun a ha ↦ sub_le_sub_right (Finset.inf'_le f ha) c
    rw [hsup, hinf]; ring
  · rfl

/-- `realIntervalDist` of two nonempty finite sets. -/
theorem realIntervalDist_of_nonempty (f : ι → ℝ) {A B : Finset ι}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    realIntervalDist f A B =
      max 0 (max (B.inf' hB f - A.sup' hA f) (A.inf' hA f - B.sup' hB f)) := by
  unfold realIntervalDist
  split_ifs with h
  · rfl
  · exact absurd ⟨hA, hB⟩ h

/-- `realIntervalDist` is always nonnegative. -/
theorem realIntervalDist_nonneg (f : ι → ℝ) (A B : Finset ι) :
    0 ≤ realIntervalDist f A B := by
  unfold realIntervalDist
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

/-- `realIntervalDist` is symmetric. -/
theorem realIntervalDist_comm (f : ι → ℝ) (A B : Finset ι) :
    realIntervalDist f A B = realIntervalDist f B A := by
  by_cases hA : A.Nonempty <;> by_cases hB : B.Nonempty
  · rw [realIntervalDist_of_nonempty f hA hB, realIntervalDist_of_nonempty f hB hA]
    congr 1
    exact max_comm _ _
  · have h1 : ¬ (A.Nonempty ∧ B.Nonempty) := fun h ↦ hB h.2
    have h2 : ¬ (B.Nonempty ∧ A.Nonempty) := fun h ↦ hB h.1
    simp only [realIntervalDist, h1, h2, ↓reduceDIte]
  · have h1 : ¬ (A.Nonempty ∧ B.Nonempty) := fun h ↦ hA h.1
    have h2 : ¬ (B.Nonempty ∧ A.Nonempty) := fun h ↦ hA h.2
    simp only [realIntervalDist, h1, h2, ↓reduceDIte]
  · have h1 : ¬ (A.Nonempty ∧ B.Nonempty) := fun h ↦ hA h.1
    have h2 : ¬ (B.Nonempty ∧ A.Nonempty) := fun h ↦ hB h.1
    simp only [realIntervalDist, h1, h2, ↓reduceDIte]

/-- `realIntervalDist` is invariant under constant shifts of `f`. -/
theorem realIntervalDist_sub_const (f : ι → ℝ) (c : ℝ) (A B : Finset ι) :
    realIntervalDist (fun x ↦ f x - c) A B = realIntervalDist f A B := by
  unfold realIntervalDist
  split_ifs with hne
  · have hsup : ∀ (S : Finset ι) (hS : S.Nonempty),
        S.sup' hS (fun x ↦ f x - c) = S.sup' hS f - c := by
      intro S hS
      apply le_antisymm
      · exact Finset.sup'_le hS _ fun a ha ↦ sub_le_sub_right (Finset.le_sup' f ha) c
      · rw [sub_le_iff_le_add]
        refine Finset.sup'_le hS f fun a ha ↦ ?_
        have := Finset.le_sup' (fun x ↦ f x - c) ha; linarith
    have hinf : ∀ (S : Finset ι) (hS : S.Nonempty),
        S.inf' hS (fun x ↦ f x - c) = S.inf' hS f - c := by
      intro S hS
      apply le_antisymm
      · rw [le_sub_iff_add_le]
        refine Finset.le_inf' hS f fun a ha ↦ ?_
        have := Finset.inf'_le (fun x ↦ f x - c) ha; linarith
      · exact Finset.le_inf' hS _ fun a ha ↦ sub_le_sub_right (Finset.inf'_le f ha) c
    rw [hinf B hne.2, hsup A hne.1, hinf A hne.1, hsup B hne.2]
    congr 1; congr 1 <;> ring
  · rfl

/-- `realRadius` is always nonnegative. -/
theorem realRadius_nonneg (f : ι → ℝ) (A : Finset ι) : 0 ≤ realRadius f A := by
  unfold realRadius
  split_ifs with h
  · have hle : A.inf' h f ≤ A.sup' h f := by
      obtain ⟨a, ha⟩ := h
      exact (Finset.inf'_le f ha).trans (Finset.le_sup' f ha)
    linarith
  · exact le_rfl

/-- Distance between any two points of `A` is at most `2 * realRadius f A`. -/
theorem abs_sub_le_two_mul_realRadius {f : ι → ℝ} {A : Finset ι} {a₁ a₂ : ι}
    (h₁ : a₁ ∈ A) (h₂ : a₂ ∈ A) :
    |f a₁ - f a₂| ≤ 2 * realRadius f A := by
  have hne : A.Nonempty := ⟨a₁, h₁⟩
  simp only [realRadius, hne, ↓reduceDIte]
  have hle1 : f a₁ ≤ A.sup' hne f := Finset.le_sup' f h₁
  have hge1 : A.inf' hne f ≤ f a₁ := Finset.inf'_le f h₁
  have hle2 : f a₂ ≤ A.sup' hne f := Finset.le_sup' f h₂
  have hge2 : A.inf' hne f ≤ f a₂ := Finset.inf'_le f h₂
  rw [abs_le]
  constructor <;> linarith

/-- `realIntervalDist f A B` is bounded above by `|f a - f b|` for any `a ∈ A`, `b ∈ B`. -/
theorem realIntervalDist_le_abs_sub {f : ι → ℝ} {A B : Finset ι} {a b : ι}
    (ha : a ∈ A) (hb : b ∈ B) :
    realIntervalDist f A B ≤ |f a - f b| := by
  have hA : A.Nonempty := ⟨a, ha⟩
  have hB : B.Nonempty := ⟨b, hb⟩
  have hAB : A.Nonempty ∧ B.Nonempty := ⟨hA, hB⟩
  simp only [realIntervalDist, hAB]
  refine max_le (abs_nonneg (f a - f b)) (max_le ?_ ?_)
  · have h1 : B.inf' hB f ≤ f b := Finset.inf'_le f hb
    have h2 : f a ≤ A.sup' hA f := Finset.le_sup' f ha
    have h3 : f b - f a ≤ |f a - f b| := by rw [abs_sub_comm]; exact le_abs_self _
    linarith
  · have h1 : A.inf' hA f ≤ f a := Finset.inf'_le f ha
    have h2 : f b ≤ B.sup' hB f := Finset.le_sup' f hb
    have h3 : f a - f b ≤ |f a - f b| := le_abs_self _
    linarith

/-- An **`s`-semi-separated pair decomposition (`s`-SSPD)** of an indexed finite real point set
`f : ι → ℝ` on domain `P : Finset ι`: a list `𝒮` of pairs `(A, B)` of nonempty subsets of `P`
such that every pair of distinct points `p, q ∈ P` is separated by some `(A, B) ∈ 𝒮` and every
pair satisfies `realRadius f A ≤ realRadius f B` and
`s * realRadius f A ≤ realIntervalDist f A B` (`main.tex`, §1 Our results, lines 175–178). -/
structure IsSSPD (f : ι → ℝ) (P : Finset ι) (s : ℝ) (𝒮 : List (Finset ι × Finset ι)) : Prop where
  /-- Every left subset is nonempty and contained in `P`. -/
  left_subset : ∀ pair ∈ 𝒮, pair.1.Nonempty ∧ pair.1 ⊆ P
  /-- Every right subset is nonempty and contained in `P`. -/
  right_subset : ∀ pair ∈ 𝒮, pair.2.Nonempty ∧ pair.2 ⊆ P
  /-- Without loss of generality `radius(A) ≤ radius(B)` in every pair `(A, B)`. -/
  radius_le : ∀ pair ∈ 𝒮, realRadius f pair.1 ≤ realRadius f pair.2
  /-- Semi-separation condition: `d(A, B) ≥ s · min(radius(A), radius(B)) = s · radius(A)`. -/
  semi_sep : ∀ pair ∈ 𝒮, s * realRadius f pair.1 ≤ realIntervalDist f pair.1 pair.2
  /-- Pair coverage: every two distinct points of `P` are separated by some pair in `𝒮`. -/
  covers : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    ∃ pair ∈ 𝒮, (p ∈ pair.1 ∧ q ∈ pair.2) ∨ (q ∈ pair.1 ∧ p ∈ pair.2)

/-- The **weight** of a pair decomposition `𝒮`: `∑_{(A, B) ∈ 𝒮} (|A| + |B|)`
(`main.tex`, §1 line 176). -/
def sspdWeight (𝒮 : List (Finset ι × Finset ι)) : ℕ :=
  (𝒮.map fun pair ↦ pair.1.card + pair.2.card).sum

/-- Weight of the empty SSPD list is `0`. -/
@[simp]
theorem sspdWeight_nil : sspdWeight ([] : List (Finset ι × Finset ι)) = 0 := by rfl

/-- Weight of a cons SSPD list. -/
@[simp]
theorem sspdWeight_cons (pair : Finset ι × Finset ι) (𝒮 : List (Finset ι × Finset ι)) :
    sspdWeight (pair :: 𝒮) = pair.1.card + pair.2.card + sspdWeight 𝒮 := by rfl

/-- Weight is additive over list concatenation. -/
@[simp]
theorem sspdWeight_append (𝒮₁ 𝒮₂ : List (Finset ι × Finset ι)) :
    sspdWeight (𝒮₁ ++ 𝒮₂) = sspdWeight 𝒮₁ + sspdWeight 𝒮₂ := by
  simp [sspdWeight, List.map_append, List.sum_append]

/-- For any pair `(A, B)` in an `s`-SSPD with `s > 0`, any `a₁, a₂ ∈ A` and `b ∈ B` satisfy
`|f a₁ - f a₂| ≤ (2 / s) * |f a₁ - f b|` (`main.tex`, lines 374–378 & 580–584). -/
theorem IsSSPD.diam_le_two_div_s {f : ι → ℝ} {P : Finset ι} {s : ℝ}
    {𝒮 : List (Finset ι × Finset ι)} (hS : IsSSPD f P s 𝒮) (hs : 0 < s)
    {pair : Finset ι × Finset ι} (hpair : pair ∈ 𝒮) {a₁ a₂ b : ι}
    (ha₁ : a₁ ∈ pair.1) (ha₂ : a₂ ∈ pair.1) (hb : b ∈ pair.2) :
    |f a₁ - f a₂| ≤ (2 / s) * |f a₁ - f b| := by
  have h1 := abs_sub_le_two_mul_realRadius (f := f) ha₁ ha₂
  have h2 := hS.semi_sep pair hpair
  have h3 := realIntervalDist_le_abs_sub (f := f) ha₁ hb
  have h4 : s * realRadius f pair.1 ≤ |f a₁ - f b| := h2.trans h3
  have h5 : realRadius f pair.1 ≤ |f a₁ - f b| / s := (le_div_iff₀ hs).mpr (by linarith)
  calc |f a₁ - f a₂| ≤ 2 * realRadius f pair.1 := h1
    _ ≤ 2 * (|f a₁ - f b| / s) := by linarith
    _ = (2 / s) * |f a₁ - f b| := by ring

/-- Select up to `m` minimum-weight elements of a finite set `A` with respect to `w' : ι → ℝ`,
breaking ties arbitrarily via a fixed linear well-ordering on `ι`. -/
noncomputable def selectMinWeighted (w' : ι → ℝ) (A : Finset ι) (m : ℕ) : Finset ι := by
  classical
  exact if h : A.card ≤ m then A
  else
    have hex : ∃ B : Finset ι, B ⊆ A ∧ B.card = m ∧ ∀ x ∈ B, ∀ y ∈ A \ B, w' x ≤ w' y := by
      have hm : m ≤ A.card := le_of_not_ge h
      -- Sort `A.toList` by `w'` using a total preorder; take first `m` elements.
      let L : List ι := A.toList.mergeSort (fun x y ↦ decide (w' x ≤ w' y))
      have hperm : L.Perm A.toList := List.mergeSort_perm A.toList _
      have hnodup : L.Nodup := hperm.nodup_iff.mpr A.nodup_toList
      have hlen : L.length = A.card := hperm.length_eq.trans A.length_toList
      have hsorted : L.Pairwise (fun x y ↦ w' x ≤ w' y) := by
        have hpw := List.pairwise_mergeSort (l := A.toList)
          (le := fun x y ↦ decide (w' x ≤ w' y))
          (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
          (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        exact hpw.imp (by intro a b h; simpa using h)
      refine ⟨(L.take m).toFinset, ?_, ?_, ?_⟩
      · intro x hx
        rw [List.mem_toFinset] at hx
        exact (Finset.mem_toList).mp (hperm.subset (List.mem_of_mem_take hx))
      · rw [List.toFinset_card_of_nodup (hnodup.sublist (List.take_sublist m L)),
          List.length_take, hlen, min_eq_left hm]
      · intro x hx y hy
        rw [List.mem_toFinset] at hx
        rw [Finset.mem_sdiff, List.mem_toFinset] at hy
        have hyL : y ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hy.1)
        have hdrop : y ∈ L.drop m := by
          have hcat : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
          rw [hcat, List.mem_append] at hyL
          exact hyL.resolve_left hy.2
        have hcat : L = L.take m ++ L.drop m := (List.take_append_drop m L).symm
        rw [hcat, List.pairwise_append] at hsorted
        exact hsorted.2.2 x hx y hdrop
    hex.choose

/-- Subset property of `selectMinWeighted`. -/
theorem selectMinWeighted_subset (w' : ι → ℝ) (A : Finset ι) (m : ℕ) :
    selectMinWeighted w' A m ⊆ A := by
  classical
  unfold selectMinWeighted
  split_ifs with h
  · exact Finset.Subset.refl A
  · exact (Exists.choose_spec (p := fun B ↦ B ⊆ A ∧ B.card = m ∧
      ∀ x ∈ B, ∀ y ∈ A \ B, w' x ≤ w' y) _).1

/-- Cardinality of `selectMinWeighted`: equals `min A.card m`. -/
theorem card_selectMinWeighted (w' : ι → ℝ) (A : Finset ι) (m : ℕ) :
    (selectMinWeighted w' A m).card = min A.card m := by
  classical
  unfold selectMinWeighted
  split_ifs with h
  · exact (min_eq_left h).symm
  · have hm : m ≤ A.card := le_of_not_ge h
    rw [min_eq_right hm]
    exact (Exists.choose_spec (p := fun B ↦ B ⊆ A ∧ B.card = m ∧
      ∀ x ∈ B, ∀ y ∈ A \ B, w' x ≤ w' y) _).2.1

/-- Optimality of `selectMinWeighted`: every selected element has weight `≤` every unselected
element of `A`. -/
theorem selectMinWeighted_le {w' : ι → ℝ} {A : Finset ι} {m : ℕ}
    {x y : ι} (hx : x ∈ selectMinWeighted w' A m) (hyA : y ∈ A)
    (hy : y ∉ selectMinWeighted w' A m) : w' x ≤ w' y := by
  classical
  unfold selectMinWeighted at hx hy
  split_ifs at hx hy with h
  · exact absurd hyA hy
  · exact (Exists.choose_spec (p := fun B ↦ B ⊆ A ∧ B.card = m ∧
      ∀ a ∈ B, ∀ b ∈ A \ B, w' a ≤ w' b) _).2.2 x hx y (Finset.mem_sdiff.mpr ⟨hyA, hy⟩)

/-- **Algorithm 2 (`IncludeEdgesUsingSSPD`, `main.tex` lines 269–301)**: given a pair `(A, B)` of
subsets of `ι`, a fault parameter `k`, and restricted weights `w' : ι → ℝ`, produces the graph on
`ι` connecting every `p ∈ A` to every `q ∈ B` when `|A| < k + 1`, and connecting every
`p ∈ A ∪ B` to every `q ∈ A'` (the `k + 1` minimum `w'`-weighted elements of `A`) when
`|A| ≥ k + 1`. -/
noncomputable def pairEdgesSSPD (k : ℕ) (w' : ι → ℝ) (pair : Finset ι × Finset ι) :
    SimpleGraph ι :=
  let A := pair.1
  let B := pair.2
  if A.card < k + 1 then
    SimpleGraph.fromRel (fun p q ↦ p ∈ A ∧ q ∈ B)
  else
    let A' := selectMinWeighted w' A (k + 1)
    SimpleGraph.fromRel (fun p q ↦ (p ∈ A ∨ p ∈ B) ∧ q ∈ A')

/-- **Algorithm 2 (`IncludeEdgesUsingSSPD`)** over an entire SSPD list `𝒮`: union of
`pairEdgesSSPD k w' pair` across all `pair ∈ 𝒮`. -/
noncomputable def includeEdgesUsingSSPD (k : ℕ) (w' : ι → ℝ)
    (𝒮 : List (Finset ι × Finset ι)) : SimpleGraph ι :=
  𝒮.foldr (fun pair G ↦ pairEdgesSSPD k w' pair ⊔ G) ⊥

/-- When `pair.1.card < k + 1`, `pairEdgesSSPD` connects every vertex in `pair.1` to every vertex
in `pair.2`. -/
theorem pairEdgesSSPD_of_lt {k : ℕ} {w' : ι → ℝ} {pair : Finset ι × Finset ι}
    (h : pair.1.card < k + 1) :
    pairEdgesSSPD k w' pair = SimpleGraph.fromRel (fun p q ↦ p ∈ pair.1 ∧ q ∈ pair.2) := by
  simp only [pairEdgesSSPD, h, ↓reduceIte]

/-- When `k + 1 ≤ pair.1.card`, `pairEdgesSSPD` connects every vertex in `pair.1 ∪ pair.2` to the
`k + 1` minimum `w'`-weighted vertices of `pair.1`. -/
theorem pairEdgesSSPD_of_ge {k : ℕ} {w' : ι → ℝ} {pair : Finset ι × Finset ι}
    (h : k + 1 ≤ pair.1.card) :
    pairEdgesSSPD k w' pair =
      SimpleGraph.fromRel
        (fun p q ↦ (p ∈ pair.1 ∨ p ∈ pair.2) ∧ q ∈ selectMinWeighted w' pair.1 (k + 1)) := by
  have hnot : ¬ pair.1.card < k + 1 := not_lt.mpr h
  simp only [pairEdgesSSPD, hnot, ↓reduceIte]

/-- `includeEdgesUsingSSPD` on the empty list is the empty graph `⊥`. -/
@[simp]
theorem includeEdgesUsingSSPD_nil (k : ℕ) (w' : ι → ℝ) :
    includeEdgesUsingSSPD k w' [] = ⊥ := by rfl

/-- `includeEdgesUsingSSPD` on a cons list is the union with `pairEdgesSSPD`. -/
@[simp]
theorem includeEdgesUsingSSPD_cons (k : ℕ) (w' : ι → ℝ) (pair : Finset ι × Finset ι)
    (𝒮 : List (Finset ι × Finset ι)) :
    includeEdgesUsingSSPD k w' (pair :: 𝒮) =
      pairEdgesSSPD k w' pair ⊔ includeEdgesUsingSSPD k w' 𝒮 := by rfl

/-- When `A.card ≤ m`, `selectMinWeighted w' A m = A`. -/
theorem selectMinWeighted_of_card_le {w' : ι → ℝ} {A : Finset ι} {m : ℕ} (h : A.card ≤ m) :
    selectMinWeighted w' A m = A := by
  classical
  simp only [selectMinWeighted, h, ↓reduceDIte]

end SSPD

/-! ### 3. Genuine Geometric Carriers: Polygons, Domains, and Polyhedral Terrains -/

section GeometricCarriers

/-- A **simple polygon domain** in the plane `ℂ` (`≅ ℝ²`): a `TauCeti.SimplePolygon ℝ ℂ` with
its canonical closed region `TauCeti.filledHull (poly.toPolygon.boundary ℝ)` (`main.tex`, §1–2). -/
structure SimplePolygonDomain where
  /-- The underlying simple polygon in `ℂ`. -/
  poly : TauCeti.SimplePolygon ℝ ℂ

namespace SimplePolygonDomain

/-- The polygonal boundary `∂𝒫` of a simple polygon domain. -/
noncomputable def boundary (P : SimplePolygonDomain) : Set ℂ :=
  P.poly.toPolygon.boundary ℝ

/-- Equation for `SimplePolygonDomain.boundary` in terms of `Polygon.boundary`. -/
theorem boundary_eq_polygon_boundary (P : SimplePolygonDomain) :
    P.boundary = P.poly.toPolygon.boundary ℝ := by rfl

/-- The closed region (free space) `𝒫 = filledHull (∂𝒫)` of a simple polygon domain. -/
noncomputable def region (P : SimplePolygonDomain) : Set ℂ :=
  TauCeti.filledHull P.boundary

/-- Equation for `SimplePolygonDomain.region` as `TauCeti.filledHull`. -/
theorem region_eq_filledHull (P : SimplePolygonDomain) :
    P.region = TauCeti.filledHull P.boundary := by rfl

/-- The open interior `jordanInside (∂𝒫)` of a simple polygon domain. -/
noncomputable def interior (P : SimplePolygonDomain) : Set ℂ :=
  TauCeti.jordanInside P.boundary

/-- Equation for `SimplePolygonDomain.interior` as `TauCeti.jordanInside`. -/
theorem interior_eq_jordanInside (P : SimplePolygonDomain) :
    P.interior = TauCeti.jordanInside P.boundary := by rfl

/-- The boundary of a simple polygon domain is a Jordan curve. -/
theorem isJordanCurve_boundary (P : SimplePolygonDomain) :
    TauCeti.IsJordanCurve P.boundary :=
  P.poly.isSimple.isJordanCurve_boundary

/-- The closed region of a simple polygon domain is compact. -/
theorem isCompact_region (P : SimplePolygonDomain) : IsCompact P.region :=
  P.isJordanCurve_boundary.isCompact_filledHull

/-- The intrinsic geodesic distance `d_π(p, q)` inside a subset `D ⊆ X` of a metric space,
defined directly from `TauCeti.intrinsicEDist` on the subtype `↥D`. -/
noncomputable def subspaceGeodesicDist {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (p q : ↥D) : ℝ :=
  (TauCeti.intrinsicEDist p q).toReal

/-- Geodesic distance inside a simple polygon domain. -/
noncomputable def geodesicDist (P : SimplePolygonDomain) (p q : ↥P.region) : ℝ :=
  subspaceGeodesicDist P.region p q

end SimplePolygonDomain

/-- Intrinsic geodesic distance `d_π(p, q)` on any subset `D` of a metric space `X`, given by
`(TauCeti.intrinsicEDist p q).toReal` on `↥D`. -/
noncomputable def geodesicDist {X : Type*} [PseudoMetricSpace X] (D : Set X) (p q : ↥D) : ℝ :=
  (TauCeti.intrinsicEDist p q).toReal

/-- Formula for `geodesicDist` in terms of `TauCeti.intrinsicEDist`. -/
theorem geodesicDist_eq_toReal {X : Type*} [PseudoMetricSpace X] (D : Set X) (p q : ↥D) :
    geodesicDist D p q = (TauCeti.intrinsicEDist p q).toReal := by rfl

/-- Equation relating `SimplePolygonDomain.geodesicDist` to `geodesicDist`. -/
theorem SimplePolygonDomain.geodesicDist_eq (P : SimplePolygonDomain) (p q : ↥P.region) :
    P.geodesicDist p q = Papers.arxiv_2103_05931.geodesicDist P.region p q := by rfl

/-- `geodesicDist` is always nonnegative. -/
theorem geodesicDist_nonneg {X : Type*} [PseudoMetricSpace X] (D : Set X) (p q : ↥D) :
    0 ≤ geodesicDist D p q :=
  ENNReal.toReal_nonneg

/-- `geodesicDist` is zero on identical points. -/
@[simp]
theorem geodesicDist_self {X : Type*} [PseudoMetricSpace X] (D : Set X) (p : ↥D) :
    geodesicDist D p p = 0 := by
  simp [geodesicDist]

/-- `geodesicDist` is symmetric. -/
theorem geodesicDist_comm {X : Type*} [PseudoMetricSpace X] (D : Set X) (p q : ↥D) :
    geodesicDist D p q = geodesicDist D q p := by
  simp only [geodesicDist, TauCeti.intrinsicEDist_comm]

/-- Ambient distance is bounded above by `geodesicDist` whenever `intrinsicEDist p q ≠ ⊤`. -/
theorem dist_le_geodesicDist {X : Type*} [PseudoMetricSpace X] {D : Set X} {p q : ↥D}
    (hfin : TauCeti.intrinsicEDist p q ≠ ⊤) :
    dist p.1 q.1 ≤ geodesicDist D p q := by
  have h1 : edist p q ≤ TauCeti.intrinsicEDist p q := TauCeti.edist_le_intrinsicEDist p q
  have h2 := ENNReal.toReal_mono hfin h1
  have hed : (edist p q).toReal = dist p.1 q.1 := by
    rw [← dist_edist]
    rfl
  rwa [hed] at h2

/-- Triangle inequality for `geodesicDist` when intermediate intrinsic distances are finite. -/
theorem geodesicDist_triangle {X : Type*} [PseudoMetricSpace X] {D : Set X} {p r q : ↥D}
    (hpr : TauCeti.intrinsicEDist p r ≠ ⊤) (hrq : TauCeti.intrinsicEDist r q ≠ ⊤) :
    geodesicDist D p q ≤ geodesicDist D p r + geodesicDist D r q := by
  have htri := TauCeti.intrinsicEDist_triangle p r q
  have hfin : TauCeti.intrinsicEDist p r + TauCeti.intrinsicEDist r q ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hpr, hrq⟩
  calc geodesicDist D p q
      ≤ (TauCeti.intrinsicEDist p r + TauCeti.intrinsicEDist r q).toReal :=
        ENNReal.toReal_mono hfin htri
    _ = geodesicDist D p r + geodesicDist D r q :=
        ENNReal.toReal_add hpr hrq

/-- A point `pL ∈ L` is a **geodesic projection** of `p ∈ D` onto a subset `L ⊆ D` if `pL`
minimizes `geodesicDist D p r` over all `r ∈ L` (`main.tex`, §1 Terminology, lines 191–194). -/
def IsGeodesicProjection {X : Type*} [PseudoMetricSpace X] (D : Set X) (L : Set ↥D)
    (p pL : ↥D) : Prop :=
  pL ∈ L ∧ ∀ r ∈ L, geodesicDist D p pL ≤ geodesicDist D p r

/-- Characterization of `IsGeodesicProjection`. -/
theorem isGeodesicProjection_iff {X : Type*} [PseudoMetricSpace X] {D : Set X} {L : Set ↥D}
    {p pL : ↥D} :
    IsGeodesicProjection D L p pL ↔ pL ∈ L ∧ ∀ r ∈ L, geodesicDist D p pL ≤ geodesicDist D p r := by
  rfl

/-- A **polygonal domain** `𝒫` with `h` disjoint simple polygonal holes (obstacles) strictly
enclosed in an outer simple polygon (`main.tex`, §1 line 118 & §3 line 439). -/
structure PolygonalDomain where
  /-- The outer simple polygon bounding the domain. -/
  outer : SimplePolygonDomain
  /-- The number `h` of polygonal holes (obstacles). -/
  numHoles : ℕ
  /-- The `h` simple polygonal holes. -/
  holes : Fin numHoles → SimplePolygonDomain
  /-- Every hole is strictly enclosed inside the outer simple polygon. -/
  holes_strictlyEnclosed :
    ∀ i : Fin numHoles, TauCeti.JordanStrictlyEncloses (holes i).boundary outer.boundary
  /-- Distinct holes have disjoint closed regions. -/
  holes_disjoint :
    ∀ i j : Fin numHoles, i ≠ j → Disjoint (holes i).region (holes j).region

namespace PolygonalDomain

/-- The **free space** `𝒟` of a polygonal domain: the closure of the outer simple polygon
excluding the open interiors of all holes (`main.tex`, §1 line 120). -/
noncomputable def freeSpace (P : PolygonalDomain) : Set ℂ :=
  P.outer.region \ ⋃ i : Fin P.numHoles, (P.holes i).interior

/-- Equation for `PolygonalDomain.freeSpace` as outer region minus open hole interiors. -/
theorem freeSpace_eq_sdiff (P : PolygonalDomain) :
    P.freeSpace = P.outer.region \ ⋃ i : Fin P.numHoles, (P.holes i).interior := by rfl

/-- The boundary `∂𝒫` of a polygonal domain: union of the outer boundary and all hole boundaries
(`main.tex`, §3 line 441). -/
noncomputable def boundary (P : PolygonalDomain) : Set ℂ :=
  P.outer.boundary ∪ ⋃ i : Fin P.numHoles, (P.holes i).boundary

/-- Equation for `PolygonalDomain.boundary` as the union of outer and hole boundaries. -/
theorem boundary_eq_union (P : PolygonalDomain) :
    P.boundary = P.outer.boundary ∪ ⋃ i : Fin P.numHoles, (P.holes i).boundary := by rfl

/-- The free space of a polygonal domain is compact. -/
theorem isCompact_freeSpace (P : PolygonalDomain) : IsCompact P.freeSpace := by
  have hopen : IsOpen (⋃ i : Fin P.numHoles, (P.holes i).interior) :=
    isOpen_iUnion fun i ↦ (P.holes i).isJordanCurve_boundary.isOpen_jordanInside
  exact P.outer.isCompact_region.diff hopen

end PolygonalDomain

/-- A **triangulated convex polygonal region** `D ⊆ ℂ`: a simple polygon whose closed region
`D = filledHull (∂D)` is convex, equipped with a finite simplicial triangulation into
nondegenerate affine triangles (`main.tex`, §1 line 130 & §4 line 703). -/
structure TriangulatedConvexPolygon where
  /-- Outer simple polygon bounding the convex domain `D`. -/
  outer : SimplePolygonDomain
  /-- The closed region `D` is convex. -/
  convex_domain : Convex ℝ outer.region
  /-- Number of triangular faces. -/
  numFaces : ℕ
  /-- At least one triangular face. -/
  numFaces_pos : 0 < numFaces
  /-- The triangular faces of the triangulation. -/
  faces : Fin numFaces → Affine.Triangle ℝ ℂ
  /-- Distinct faces have distinct vertex sets. -/
  faces_injective : Function.Injective (fun i ↦ Set.range (faces i).points)
  /-- The closed triangles cover the domain `D`. -/
  cover : outer.region = ⋃ i : Fin numFaces, convexHull ℝ (Set.range (faces i).points)
  /-- Simplicial compatibility: any two faces meet in the convex hull of their shared vertices. -/
  inter_eq : ∀ i j : Fin numFaces,
    convexHull ℝ (Set.range (faces i).points) ∩ convexHull ℝ (Set.range (faces j).points) =
      convexHull ℝ (Set.range (faces i).points ∩ Set.range (faces j).points)

namespace TriangulatedConvexPolygon

/-- The closed triangular face `i` in `ℂ`. -/
noncomputable def faceSet (D : TriangulatedConvexPolygon) (i : Fin D.numFaces) : Set ℂ :=
  convexHull ℝ (Set.range (D.faces i).points)

/-- Equation for `TriangulatedConvexPolygon.faceSet` as the convex hull of face vertices. -/
theorem faceSet_eq_convexHull (D : TriangulatedConvexPolygon) (i : Fin D.numFaces) :
    D.faceSet i = convexHull ℝ (Set.range (D.faces i).points) := by rfl

/-- Every triangular face is a subset of the convex domain `D.outer.region`. -/
theorem faceSet_subset (D : TriangulatedConvexPolygon) (i : Fin D.numFaces) :
    D.faceSet i ⊆ D.outer.region := by
  rw [D.cover]
  exact Set.subset_iUnion (fun j ↦ convexHull ℝ (Set.range (D.faces j).points)) i

end TriangulatedConvexPolygon

/-- Canonical lift `(z, h) ↦ (z.re, z.im, h) ∈ ℝ³` (`EuclideanSpace ℝ (Fin 3)`). -/
noncomputable def liftToR3 (z : ℂ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![z.re, z.im, h]

/-- Canonical projection `(x, y, z) ↦ x + y i ∈ ℂ` from `EuclideanSpace ℝ (Fin 3)` to `ℂ`. -/
noncomputable def projFromR3 (p : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨p 0, p 1⟩

@[simp]
theorem liftToR3_apply_zero (z : ℂ) (h : ℝ) : liftToR3 z h 0 = z.re := by simp [liftToR3]

@[simp]
theorem liftToR3_apply_one (z : ℂ) (h : ℝ) : liftToR3 z h 1 = z.im := by simp [liftToR3]

@[simp]
theorem liftToR3_apply_two (z : ℂ) (h : ℝ) : liftToR3 z h 2 = h := by simp [liftToR3]

@[simp]
theorem projFromR3_re (p : EuclideanSpace ℝ (Fin 3)) : (projFromR3 p).re = p 0 := by rfl

@[simp]
theorem projFromR3_im (p : EuclideanSpace ℝ (Fin 3)) : (projFromR3 p).im = p 1 := by rfl

/-- Projecting `liftToR3 z h` recovers `z`. -/
@[simp]
theorem projFromR3_liftToR3 (z : ℂ) (h : ℝ) : projFromR3 (liftToR3 z h) = z := by
  apply Complex.ext <;> simp [projFromR3, liftToR3]

/-- Lifting the projection and third coordinate recovers any point of `ℝ³`. -/
@[simp]
theorem liftToR3_projFromR3 (p : EuclideanSpace ℝ (Fin 3)) :
    liftToR3 (projFromR3 p) (p 2) = p := by
  ext i
  fin_cases i <;> simp [liftToR3, projFromR3]

/-- A **triangulated polyhedral terrain** `𝒯 ⊆ ℝ³`: the graph of a continuous piecewise-linear
height function `height : D → ℝ` affine on each triangle of a triangulated convex polygonal
region `D ⊆ ℂ` (`main.tex`, §1 line 130 & §4 line 703). -/
structure PolyhedralTerrain where
  /-- The triangulated convex polygonal base domain `D ⊆ ℂ`. -/
  base : TriangulatedConvexPolygon
  /-- The piecewise-affine height function `f : ℂ → ℝ`. -/
  height : ℂ → ℝ
  /-- `height` is affine on every triangular face of `base`. -/
  affineOn_faces : ∀ i : Fin base.numFaces,
    ∃ (L : ℂ →ₗ[ℝ] ℝ) (c : ℝ), ∀ z ∈ base.faceSet i, height z = L z + c

namespace PolyhedralTerrain

/-- The lifting map `z ↦ (z.re, z.im, height z) ∈ ℝ³` from the base domain to the terrain. -/
noncomputable def lift (T : PolyhedralTerrain) (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  liftToR3 z (T.height z)

/-- Equation for `PolyhedralTerrain.lift`. -/
theorem lift_eq_liftToR3 (T : PolyhedralTerrain) (z : ℂ) :
    T.lift z = liftToR3 z (T.height z) := by rfl

/-- The terrain surface `𝒯 ⊆ ℝ³` as the graph of `T.height` over `T.base.outer.region`. -/
noncomputable def surface (T : PolyhedralTerrain) : Set (EuclideanSpace ℝ (Fin 3)) :=
  T.lift '' T.base.outer.region

/-- Equation for `PolyhedralTerrain.surface`. -/
theorem surface_eq_image (T : PolyhedralTerrain) :
    T.surface = T.lift '' T.base.outer.region := by rfl

/-- The terrain boundary `∂𝒯 ⊆ 𝒯` over `∂D`. -/
noncomputable def boundary (T : PolyhedralTerrain) : Set (EuclideanSpace ℝ (Fin 3)) :=
  T.lift '' T.base.outer.boundary

/-- Equation for `PolyhedralTerrain.boundary`. -/
theorem boundary_eq_image (T : PolyhedralTerrain) :
    T.boundary = T.lift '' T.base.outer.boundary := by rfl

/-- Geodesic distance `d_π` on a polyhedral terrain. -/
noncomputable def geodesicDist (T : PolyhedralTerrain) (p q : ↥T.surface) : ℝ :=
  Papers.arxiv_2103_05931.geodesicDist T.surface p q

/-- Equation for `PolyhedralTerrain.geodesicDist`. -/
theorem geodesicDist_eq (T : PolyhedralTerrain) (p q : ↥T.surface) :
    T.geodesicDist p q = Papers.arxiv_2103_05931.geodesicDist T.surface p q := by rfl

end PolyhedralTerrain

end GeometricCarriers

end Papers.arxiv_2103_05931
