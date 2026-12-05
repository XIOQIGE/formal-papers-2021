module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Prabhu, V. Manimozhi, M. Arulperumjothi,
   Sandi Klavžar, "Twin Vertices in Fault-Tolerant Metric Sets and Fault-Tolerant Metric
   Dimension of Multistage Interconnection Networks", arXiv:2106.14285,
   https://arxiv.org/abs/2106.14285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric

/-!
# Circumcoronene Graphs and Boundary Metric Resolvability

This module formalizes the $n$-th circumcoronene graph $H_n$ in barycentric integer coordinates
$(x, y, z) \in \mathbb{Z}^3$ satisfying $1 - n \le x, y, z \le n$ and $x + y + z \in \{1, 2\}$,
together with its order, shortest-path metric, boundary degree characterization, and metric,
edge-metric, mixed-metric, and fault-tolerant resolvability by the set of outer degree-2 vertices.

## Main declarations

* `Papers.arxiv_2106_14285.CircumcoroneneVertex`,
  `Papers.arxiv_2106_14285.card_circumcoroneneVertex`: the vertex type of $H_n$ and its
  cardinality $6n^2$.
* `Papers.arxiv_2106_14285.circumcoroneneGraph`,
  `Papers.arxiv_2106_14285.circumcoroneneGraph_adj`: the simple graph $H_n$ with $\ell^1$ unit
  step adjacency.
* `Papers.arxiv_2106_14285.exists_walk_circumcoroneneGraph`,
  `Papers.arxiv_2106_14285.connected_circumcoroneneGraph`,
  `Papers.arxiv_2106_14285.dist_circumcoroneneGraph`: geodesic walks, connectedness for $n \ge 1$,
  and the exact $\ell^1$ shortest-path distance formula.
* `Papers.arxiv_2106_14285.IsOuterCorner`,
  `Papers.arxiv_2106_14285.card_filter_isOuterCorner`,
  `Papers.arxiv_2106_14285.degree_circumcoroneneGraph`,
  `Papers.arxiv_2106_14285.two_le_degree_circumcoroneneGraph`: the $6n$ outer degree-2 vertices
  and exact vertex degrees.
* `Papers.arxiv_2106_14285.outerCornerSet`,
  `Papers.arxiv_2106_14285.isMetricGenerator_outerCornerSet`,
  `Papers.arxiv_2106_14285.isEdgeMetricGenerator_outerCornerSet`,
  `Papers.arxiv_2106_14285.exists_dist_ne_edgeDist_outerCornerSet`,
  `Papers.arxiv_2106_14285.isMixedMetricGenerator_outerCornerSet`,
  `Papers.arxiv_2106_14285.isFaultTolerantMetricGenerator_outerCornerSet`,
  `Papers.arxiv_2106_14285.isFaultTolerantEdgeMetricGenerator_outerCornerSet`: metric,
  edge-metric, vertex-vs-edge, mixed-metric, and fault-tolerant resolvability of $H_n$ by
  `outerCornerSet n`.
-/

public section

namespace Papers.arxiv_2106_14285

/-! ### 1. Vertices of the Circumcoronene Graph -/

/-- A vertex of the $n$-th circumcoronene graph $H_n$, represented in integer coordinates
$(x, y, z) \in [1 - n, n]^3$ with $x + y + z \in \{1, 2\}$. -/
@[ext]
structure CircumcoroneneVertex (n : ℕ) where
  /-- First barycentric integer coordinate. -/
  x : ℤ
  /-- Second barycentric integer coordinate. -/
  y : ℤ
  /-- Third barycentric integer coordinate. -/
  z : ℤ
  hx_lower : 1 - (n : ℤ) ≤ x
  hx_upper : x ≤ n
  hy_lower : 1 - (n : ℤ) ≤ y
  hy_upper : y ≤ n
  hz_lower : 1 - (n : ℤ) ≤ z
  hz_upper : z ≤ n
  hsum : x + y + z = 1 ∨ x + y + z = 2
  deriving DecidableEq

/-- Cyclic coordinate permutation $(x, y, z) \mapsto (y, z, x)$ on $H_n$. -/
def cycleVertex {n : ℕ} (p : CircumcoroneneVertex n) : CircumcoroneneVertex n where
  x := p.y
  y := p.z
  z := p.x
  hx_lower := p.hy_lower
  hx_upper := p.hy_upper
  hy_lower := p.hz_lower
  hy_upper := p.hz_upper
  hz_lower := p.hx_lower
  hz_upper := p.hx_upper
  hsum := by have := p.hsum; omega

/-- Central inversion involution $(x, y, z) \mapsto (1 - x, 1 - y, 1 - z)$ on $H_n$. -/
def dualVertex {n : ℕ} (p : CircumcoroneneVertex n) : CircumcoroneneVertex n where
  x := 1 - p.x
  y := 1 - p.y
  z := 1 - p.z
  hx_lower := by have := p.hx_upper; omega
  hx_upper := by have := p.hx_lower; omega
  hy_lower := by have := p.hy_upper; omega
  hy_upper := by have := p.hy_lower; omega
  hz_lower := by have := p.hz_upper; omega
  hz_upper := by have := p.hz_lower; omega
  hsum := by have := p.hsum; omega

/-- Fundamental $n^2$-vertex sector $\{p \in V(H_n) \mid 1 \le p_x,\, p_y \le 0,\, p_z \le 0\}$. -/
abbrev Sector0 (n : ℕ) : Type :=
  {p : CircumcoroneneVertex n // 1 ≤ p.x ∧ p.y ≤ 0 ∧ p.z ≤ 0}

/-- Equivalence between `Sector0 n` and `Fin n × Fin n`. -/
def sector0EquivFinProd (n : ℕ) : Sector0 n ≃ Fin n × Fin n where
  toFun p :=
    if p.1.x + p.1.y + p.1.z = 1 then
      (⟨(p.1.x - 1).toNat, by have := p.1.hx_upper; have := p.2; omega⟩,
       ⟨(-p.1.y).toNat, by have := p.1.hy_lower; have := p.2; omega⟩)
    else
      (⟨(-p.1.y).toNat, by have := p.1.hy_lower; have := p.2; omega⟩,
       ⟨(p.1.x - 1).toNat, by have := p.1.hx_upper; have := p.2; omega⟩)
  invFun ab :=
    if hba : ab.2.1 ≤ ab.1.1 then
      ⟨{ x := (ab.1.1 : ℤ) + 1
         y := -(ab.2.1 : ℤ)
         z := (ab.2.1 : ℤ) - (ab.1.1 : ℤ)
         hx_lower := by omega
         hx_upper := by have := ab.1.isLt; omega
         hy_lower := by have := ab.2.isLt; omega
         hy_upper := by omega
         hz_lower := by have := ab.1.isLt; omega
         hz_upper := by omega
         hsum := Or.inl (by omega) }, by dsimp; omega⟩
    else
      ⟨{ x := (ab.2.1 : ℤ) + 1
         y := -(ab.1.1 : ℤ)
         z := (ab.1.1 : ℤ) - (ab.2.1 : ℤ) + 1
         hx_lower := by omega
         hx_upper := by have := ab.2.isLt; omega
         hy_lower := by have := ab.1.isLt; omega
         hy_upper := by omega
         hz_lower := by have := ab.2.isLt; omega
         hz_upper := by omega
         hsum := Or.inr (by omega) }, by dsimp; omega⟩
  left_inv p := by
    obtain ⟨p, hx1, hy0, hz0⟩ := p
    by_cases h1 : p.x + p.y + p.z = 1
    · simp only [h1, ↓reduceIte]
      have hle : (-p.y).toNat ≤ (p.x - 1).toNat := by omega
      simp only [hle, ↓reduceDIte]
      ext <;> dsimp <;> omega
    · simp only [h1, ↓reduceIte]
      have hp2 : p.x + p.y + p.z = 2 := by have := p.hsum; omega
      have hgt : ¬ ((p.x - 1).toNat ≤ (-p.y).toNat) := by omega
      simp only [hgt, ↓reduceDIte]
      ext <;> dsimp <;> omega
  right_inv ab := by
    rcases ab with ⟨a, b⟩
    by_cases hba : b.1 ≤ a.1
    · simp only [hba, ↓reduceDIte]
      have h1 : ((a.1 : ℤ) + 1) + (-(b.1 : ℤ)) + ((b.1 : ℤ) - (a.1 : ℤ)) = 1 := by omega
      simp only [h1, ↓reduceIte]
      ext <;> dsimp <;> omega
    · simp only [hba, ↓reduceDIte]
      have h2 : ((b.1 : ℤ) + 1) + (-(a.1 : ℤ)) + ((a.1 : ℤ) - (b.1 : ℤ) + 1) ≠ 1 := by omega
      simp only [h2, ↓reduceIte]
      ext <;> dsimp <;> omega

/-- Six-sector decomposition `CircumcoroneneVertex n ≃ Fin 6 × Sector0 n`. -/
def vertexEquivFin6ProdSector0 (n : ℕ) :
    CircumcoroneneVertex n ≃ Fin 6 × Sector0 n where
  toFun p :=
    if hx : 1 ≤ p.x then
      if hy : 1 ≤ p.y then
        if hz : 1 ≤ p.z then
          False.elim (by have := p.hsum; omega)
        else
          ⟨5, ⟨cycleVertex (cycleVertex (dualVertex p)),
            by simp [cycleVertex, dualVertex]; omega⟩⟩
      else
        if hz : 1 ≤ p.z then
          ⟨4, ⟨cycleVertex (dualVertex p),
            by simp [cycleVertex, dualVertex]; omega⟩⟩
        else
          ⟨0, ⟨p, by omega⟩⟩
    else
      if hy : 1 ≤ p.y then
        if hz : 1 ≤ p.z then
          ⟨3, ⟨dualVertex p, by simp [dualVertex]; omega⟩⟩
        else
          ⟨1, ⟨cycleVertex p, by simp [cycleVertex]; omega⟩⟩
      else
        if hz : 1 ≤ p.z then
          ⟨2, ⟨cycleVertex (cycleVertex p), by simp [cycleVertex]; omega⟩⟩
        else
          False.elim (by have := p.hsum; omega)
  invFun
    | ⟨⟨0, _⟩, q⟩ => q.1
    | ⟨⟨1, _⟩, q⟩ => cycleVertex (cycleVertex q.1)
    | ⟨⟨2, _⟩, q⟩ => cycleVertex q.1
    | ⟨⟨3, _⟩, q⟩ => dualVertex q.1
    | ⟨⟨4, _⟩, q⟩ => dualVertex (cycleVertex (cycleVertex q.1))
    | ⟨⟨5, _⟩, q⟩ => dualVertex (cycleVertex q.1)
  left_inv p := by
    by_cases hx : 1 ≤ p.x <;> by_cases hy : 1 ≤ p.y <;> by_cases hz : 1 ≤ p.z
    · have := p.hsum; omega
    · simp only [hx, hy, hz, ↓reduceDIte]
      ext <;> simp [cycleVertex, dualVertex]
    · simp only [hx, hy, hz, ↓reduceDIte]
      ext <;> simp [cycleVertex, dualVertex]
    · simp only [hx, hy, hz, ↓reduceDIte]
    · simp only [hx, hy, hz, ↓reduceDIte]
      ext <;> simp [dualVertex]
    · simp only [hx, hy, hz, ↓reduceDIte]
      ext <;> simp [cycleVertex]
    · simp only [hx, hy, hz, ↓reduceDIte]
      ext <;> simp [cycleVertex]
    · have := p.hsum; omega
  right_inv
    | ⟨⟨0, _⟩, q⟩ => by
      have hq := q.2
      have hx : 1 ≤ q.1.x := hq.1
      have hy : ¬ (1 ≤ q.1.y) := by omega
      have hz : ¬ (1 ≤ q.1.z) := by omega
      simp [hx, hy, hz]
    | ⟨⟨1, _⟩, q⟩ => by
      have hq := q.2
      have h1 : ¬ (1 ≤ (cycleVertex (cycleVertex q.1)).x) := by simp [cycleVertex]; omega
      have h2 : 1 ≤ (cycleVertex (cycleVertex q.1)).y := by simp [cycleVertex]; omega
      have h3 : ¬ (1 ≤ (cycleVertex (cycleVertex q.1)).z) := by simp [cycleVertex]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      ext <;> simp [cycleVertex]
    | ⟨⟨2, _⟩, q⟩ => by
      have hq := q.2
      have h1 : ¬ (1 ≤ (cycleVertex q.1).x) := by simp [cycleVertex]; omega
      have h2 : ¬ (1 ≤ (cycleVertex q.1).y) := by simp [cycleVertex]; omega
      have h3 : 1 ≤ (cycleVertex q.1).z := by simp [cycleVertex]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      ext <;> simp [cycleVertex]
    | ⟨⟨3, _⟩, q⟩ => by
      have hq := q.2
      have h1 : ¬ (1 ≤ (dualVertex q.1).x) := by simp [dualVertex]; omega
      have h2 : 1 ≤ (dualVertex q.1).y := by simp [dualVertex]; omega
      have h3 : 1 ≤ (dualVertex q.1).z := by simp [dualVertex]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      ext <;> simp [dualVertex]
    | ⟨⟨4, _⟩, q⟩ => by
      have hq := q.2
      have h1 : 1 ≤ (dualVertex (cycleVertex (cycleVertex q.1))).x := by
        simp [cycleVertex, dualVertex]; omega
      have h2 : ¬ (1 ≤ (dualVertex (cycleVertex (cycleVertex q.1))).y) := by
        simp [cycleVertex, dualVertex]; omega
      have h3 : 1 ≤ (dualVertex (cycleVertex (cycleVertex q.1))).z := by
        simp [cycleVertex, dualVertex]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      ext <;> simp [cycleVertex, dualVertex]
    | ⟨⟨5, _⟩, q⟩ => by
      have hq := q.2
      have h1 : 1 ≤ (dualVertex (cycleVertex q.1)).x := by
        simp [cycleVertex, dualVertex]; omega
      have h2 : 1 ≤ (dualVertex (cycleVertex q.1)).y := by
        simp [cycleVertex, dualVertex]; omega
      have h3 : ¬ (1 ≤ (dualVertex (cycleVertex q.1)).z) := by
        simp [cycleVertex, dualVertex]; omega
      simp only [h1, h2, h3, ↓reduceDIte]
      ext <;> simp [cycleVertex, dualVertex]
    | ⟨⟨k + 6, hk⟩, _⟩ => by omega

/-- Equivalence `CircumcoroneneVertex n ≃ Fin 6 × Fin n × Fin n`. -/
def circumcoroneneVertexEquiv (n : ℕ) :
    CircumcoroneneVertex n ≃ Fin 6 × Fin n × Fin n :=
  (vertexEquivFin6ProdSector0 n).trans
    (Equiv.prodCongr (Equiv.refl (Fin 6)) (sector0EquivFinProd n))

instance (n : ℕ) : Fintype (CircumcoroneneVertex n) :=
  Fintype.ofEquiv (Fin 6 × Fin n × Fin n) (circumcoroneneVertexEquiv n).symm

/-- The $n$-th circumcoronene graph $H_n$ has $6n^2$ vertices. -/
theorem card_circumcoroneneVertex (n : ℕ) :
    Fintype.card (CircumcoroneneVertex n) = 6 * n ^ 2 := by
  rw [Fintype.card_congr (circumcoroneneVertexEquiv n)]
  simp [Nat.pow_two]

/-! ### 2. Adjacency, Geodesic Walks, Connectedness, and Distance -/

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [show a - b = -(b - a) by omega, Int.natAbs_neg]

/-- The $n$-th circumcoronene graph $H_n$: two vertices are adjacent iff their $\ell^1$ coordinate
difference is $1$. -/
@[expose]
def circumcoroneneGraph (n : ℕ) : SimpleGraph (CircumcoroneneVertex n) where
  Adj p q := (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs = 1
  symm := ⟨fun p q h ↦ by
    rw [natAbs_sub_comm q.x p.x, natAbs_sub_comm q.y p.y, natAbs_sub_comm q.z p.z]
    exact h⟩
  loopless := ⟨fun p h ↦ by simp at h⟩

/-- Adjacency characterization in `circumcoroneneGraph`. -/
@[simp, grind =]
theorem circumcoroneneGraph_adj {n : ℕ} (p q : CircumcoroneneVertex n) :
    (circumcoroneneGraph n).Adj p q ↔
      (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs = 1 :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (circumcoroneneGraph n).Adj :=
  fun p q ↦ decidable_of_iff
    ((p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs = 1)
    (circumcoroneneGraph_adj p q).symm

private def l1Dist {n : ℕ} (p q : CircumcoroneneVertex n) : ℕ :=
  (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs

private theorem exists_walk_of_l1Dist {n : ℕ} :
    ∀ k : ℕ, ∀ p q : CircumcoroneneVertex n,
      l1Dist p q = k → ∃ w : (circumcoroneneGraph n).Walk p q, w.length = k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p q hk
    rcases k with _ | m
    · have hpq : p = q := by
        ext <;> simp only [l1Dist] at hk <;> omega
      subst hpq
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    · rcases p.hsum with hp1 | hp2
      · have hlt : p.x < q.x ∨ p.y < q.y ∨ p.z < q.z := by
          have hq := q.hsum
          simp only [l1Dist] at hk
          omega
        rcases hlt with hx | hy | hz
        · let r : CircumcoroneneVertex n :=
            { x := p.x + 1, y := p.y, z := p.z
              hx_lower := by have := p.hx_lower; omega
              hx_upper := by have := q.hx_upper; omega
              hy_lower := p.hy_lower, hy_upper := p.hy_upper
              hz_lower := p.hz_lower, hz_upper := p.hz_upper
              hsum := Or.inr (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
        · let r : CircumcoroneneVertex n :=
            { x := p.x, y := p.y + 1, z := p.z
              hx_lower := p.hx_lower, hx_upper := p.hx_upper
              hy_lower := by have := p.hy_lower; omega
              hy_upper := by have := q.hy_upper; omega
              hz_lower := p.hz_lower, hz_upper := p.hz_upper
              hsum := Or.inr (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
        · let r : CircumcoroneneVertex n :=
            { x := p.x, y := p.y, z := p.z + 1
              hx_lower := p.hx_lower, hx_upper := p.hx_upper
              hy_lower := p.hy_lower, hy_upper := p.hy_upper
              hz_lower := by have := p.hz_lower; omega
              hz_upper := by have := q.hz_upper; omega
              hsum := Or.inr (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
      · have hgt : q.x < p.x ∨ q.y < p.y ∨ q.z < p.z := by
          have hq := q.hsum
          simp only [l1Dist] at hk
          omega
        rcases hgt with hx | hy | hz
        · let r : CircumcoroneneVertex n :=
            { x := p.x - 1, y := p.y, z := p.z
              hx_lower := by have := q.hx_lower; omega
              hx_upper := by have := p.hx_upper; omega
              hy_lower := p.hy_lower, hy_upper := p.hy_upper
              hz_lower := p.hz_lower, hz_upper := p.hz_upper
              hsum := Or.inl (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
        · let r : CircumcoroneneVertex n :=
            { x := p.x, y := p.y - 1, z := p.z
              hx_lower := p.hx_lower, hx_upper := p.hx_upper
              hy_lower := by have := q.hy_lower; omega
              hy_upper := by have := p.hy_upper; omega
              hz_lower := p.hz_lower, hz_upper := p.hz_upper
              hsum := Or.inl (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩
        · let r : CircumcoroneneVertex n :=
            { x := p.x, y := p.y, z := p.z - 1
              hx_lower := p.hx_lower, hx_upper := p.hx_upper
              hy_lower := p.hy_lower, hy_upper := p.hy_upper
              hz_lower := by have := q.hz_lower; omega
              hz_upper := by have := p.hz_upper; omega
              hsum := Or.inl (by omega) }
          have hadj : (circumcoroneneGraph n).Adj p r := by
            simp [circumcoroneneGraph_adj, r]
          have hrq : l1Dist r q = m := by
            simp only [l1Dist, r] at hk ⊢; omega
          obtain ⟨w, hw⟩ := ih m (Nat.lt_succ_self m) r q hrq
          exact ⟨SimpleGraph.Walk.cons hadj w, by simp [hw]⟩

/-- Every pair of vertices `p` and `q` in $H_n$ is joined by a walk of length
$|p_x - q_x| + |p_y - q_y| + |p_z - q_z|$. -/
theorem exists_walk_circumcoroneneGraph {n : ℕ} (p q : CircumcoroneneVertex n) :
    ∃ w : (circumcoroneneGraph n).Walk p q,
      w.length = (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs :=
  exists_walk_of_l1Dist (l1Dist p q) p q rfl

/-- The circumcoronene graph $H_n$ is connected for all $n \ge 1$. -/
theorem connected_circumcoroneneGraph {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).Connected := by
  have : Nonempty (CircumcoroneneVertex n) :=
    ⟨{ x := 1, y := 0, z := 0
       hx_lower := by omega, hx_upper := by omega
       hy_lower := by omega, hy_upper := by omega
       hz_lower := by omega, hz_upper := by omega
       hsum := Or.inl rfl }⟩
  exact SimpleGraph.Connected.mk
    (fun p q ↦ ⟨(exists_walk_circumcoroneneGraph p q).choose⟩)

private theorem l1Dist_le_walk_length {n : ℕ} {p q : CircumcoroneneVertex n}
    (w : (circumcoroneneGraph n).Walk p q) : l1Dist p q ≤ w.length := by
  induction w with
  | nil => simp [l1Dist]
  | @cons u v w' hadj _ ih =>
    have hadj' : l1Dist u v = 1 := by simpa [l1Dist] using hadj
    simp only [l1Dist, SimpleGraph.Walk.length_cons] at hadj' ih ⊢
    omega

/-- Shortest-path distance in $H_n$ equals the $\ell^1$ coordinate distance. -/
theorem dist_circumcoroneneGraph {n : ℕ} (p q : CircumcoroneneVertex n) :
    (circumcoroneneGraph n).dist p q =
      (p.x - q.x).natAbs + (p.y - q.y).natAbs + (p.z - q.z).natAbs := by
  obtain ⟨w, hw⟩ := exists_walk_circumcoroneneGraph p q
  have hle : (circumcoroneneGraph n).dist p q ≤ l1Dist p q := by
    simpa [l1Dist, ← hw] using SimpleGraph.dist_le w
  have hreach : (circumcoroneneGraph n).Reachable p q := ⟨w⟩
  obtain ⟨wmin, hwmin⟩ := hreach.exists_walk_length_eq_dist
  have hge : l1Dist p q ≤ (circumcoroneneGraph n).dist p q :=
    hwmin ▸ l1Dist_le_walk_length wmin
  exact le_antisymm hle hge

/-! ### 3. Outer Degree-2 Vertices and Exact Vertex Degrees -/

/-- Predicate identifying the outer degree-2 boundary vertices of $H_n$: vertices with
$x + y + z = 1$ having some coordinate equal to $n$, or $x + y + z = 2$ having some coordinate
equal to $1 - n$. -/
@[expose]
def IsOuterCorner {n : ℕ} (p : CircumcoroneneVertex n) : Prop :=
  (p.x + p.y + p.z = 1 ∧ (p.x = n ∨ p.y = n ∨ p.z = n)) ∨
    (p.x + p.y + p.z = 2 ∧
      (p.x = 1 - (n : ℤ) ∨ p.y = 1 - (n : ℤ) ∨ p.z = 1 - (n : ℤ)))

/-- Definitional expansion of `IsOuterCorner`. -/
theorem isOuterCorner_def {n : ℕ} (p : CircumcoroneneVertex n) :
    IsOuterCorner p ↔
      (p.x + p.y + p.z = 1 ∧ (p.x = n ∨ p.y = n ∨ p.z = n)) ∨
        (p.x + p.y + p.z = 2 ∧
          (p.x = 1 - (n : ℤ) ∨ p.y = 1 - (n : ℤ) ∨ p.z = 1 - (n : ℤ))) :=
  Iff.rfl

/-- Unfolding equivalence for `IsOuterCorner`. -/
@[grind =]
theorem isOuterCorner_iff {n : ℕ} (p : CircumcoroneneVertex n) :
    IsOuterCorner p ↔
      (p.x + p.y + p.z = 1 ∧ (p.x = n ∨ p.y = n ∨ p.z = n)) ∨
        (p.x + p.y + p.z = 2 ∧
          (p.x = 1 - (n : ℤ) ∨ p.y = 1 - (n : ℤ) ∨ p.z = 1 - (n : ℤ))) :=
  Iff.rfl

instance {n : ℕ} : DecidablePred (@IsOuterCorner n) :=
  fun p ↦ inferInstanceAs
    (Decidable ((p.x + p.y + p.z = 1 ∧ (p.x = n ∨ p.y = n ∨ p.z = n)) ∨
      (p.x + p.y + p.z = 2 ∧
        (p.x = 1 - (n : ℤ) ∨ p.y = 1 - (n : ℤ) ∨ p.z = 1 - (n : ℤ)))))

private abbrev OuterSeg0 (n : ℕ) : Type :=
  {p : CircumcoroneneVertex n // p.x + p.y + p.z = 1 ∧ p.x = n}

private def outerSeg0EquivFin {n : ℕ} (hn : 1 ≤ n) : OuterSeg0 n ≃ Fin n where
  toFun p :=
    ⟨(-p.1.y).toNat, by have := p.1.hy_lower; have := p.1.hz_lower; have := p.2; omega⟩
  invFun k :=
    ⟨{ x := n
       y := -(k : ℤ)
       z := 1 - n + (k : ℤ)
       hx_lower := by omega
       hx_upper := le_rfl
       hy_lower := by have := k.isLt; omega
       hy_upper := by omega
       hz_lower := by omega
       hz_upper := by have := k.isLt; omega
       hsum := Or.inl (by omega) }, ⟨by dsimp; omega, rfl⟩⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    have hy : p.y ≤ 0 := by have := p.hz_lower; omega
    have hy0 : 0 ≤ -p.y := by omega
    ext <;> dsimp <;> omega
  right_inv k := by
    ext
    dsimp
    omega

private def outerCornerEquivFin6ProdSeg0 {n : ℕ} (hn : 1 ≤ n) :
    {p : CircumcoroneneVertex n // IsOuterCorner p} ≃ Fin 6 × OuterSeg0 n where
  toFun p :=
    if hsum : p.1.x + p.1.y + p.1.z = 1 then
      if hx : p.1.x = n then
        ⟨0, ⟨p.1, hsum, hx⟩⟩
      else if hy : p.1.y = n then
        ⟨1, ⟨cycleVertex p.1, by simp [cycleVertex]; omega, hy⟩⟩
      else
        ⟨2, ⟨cycleVertex (cycleVertex p.1),
          by simp [cycleVertex]; have := p.2; rw [isOuterCorner_def] at this; omega⟩⟩
    else
      if hx : p.1.x = 1 - (n : ℤ) then
        ⟨3, ⟨dualVertex p.1,
          by simp [dualVertex]; have := p.1.hsum; omega,
          by simp [dualVertex]; omega⟩⟩
      else if hy : p.1.y = 1 - (n : ℤ) then
        ⟨4, ⟨cycleVertex (dualVertex p.1),
          by simp [cycleVertex, dualVertex]; have := p.1.hsum; omega,
          by simp [cycleVertex, dualVertex]; omega⟩⟩
      else
        ⟨5, ⟨cycleVertex (cycleVertex (dualVertex p.1)),
          by simp [cycleVertex, dualVertex]; have := p.1.hsum; omega,
          by simp [cycleVertex, dualVertex]
             have := p.2; rw [isOuterCorner_def] at this; omega⟩⟩
  invFun
    | ⟨⟨0, _⟩, q⟩ => ⟨q.1, Or.inl ⟨q.2.1, Or.inl q.2.2⟩⟩
    | ⟨⟨1, _⟩, q⟩ =>
      ⟨cycleVertex (cycleVertex q.1),
       Or.inl ⟨by simp [cycleVertex]; omega,
         Or.inr (Or.inl (by simpa [cycleVertex] using q.2.2))⟩⟩
    | ⟨⟨2, _⟩, q⟩ =>
      ⟨cycleVertex q.1,
       Or.inl ⟨by simp [cycleVertex]; omega,
         Or.inr (Or.inr (by simpa [cycleVertex] using q.2.2))⟩⟩
    | ⟨⟨3, _⟩, q⟩ =>
      ⟨dualVertex q.1,
       Or.inr ⟨by simp [dualVertex]; omega,
         Or.inl (by simp [dualVertex]; omega)⟩⟩
    | ⟨⟨4, _⟩, q⟩ =>
      ⟨dualVertex (cycleVertex (cycleVertex q.1)),
       Or.inr ⟨by simp [cycleVertex, dualVertex]; omega,
         Or.inr (Or.inl (by simp [cycleVertex, dualVertex]; omega))⟩⟩
    | ⟨⟨5, _⟩, q⟩ =>
      ⟨dualVertex (cycleVertex q.1),
       Or.inr ⟨by simp [cycleVertex, dualVertex]; omega,
         Or.inr (Or.inr (by simp [cycleVertex, dualVertex]; omega))⟩⟩
  left_inv p := by
    obtain ⟨p, hp⟩ := p
    by_cases hsum : p.x + p.y + p.z = 1
    · simp only [hsum, ↓reduceDIte]
      by_cases hx : p.x = n
      · simp [hx]
      · simp only [hx, ↓reduceDIte]
        by_cases hy : p.y = n
        · simp only [hy, ↓reduceDIte]
          ext <;> simp [cycleVertex]
        · simp only [hy, ↓reduceDIte]
          ext <;> simp [cycleVertex]
    · simp only [hsum, ↓reduceDIte]
      by_cases hx : p.x = 1 - (n : ℤ)
      · simp only [hx, ↓reduceDIte]
        ext <;> simp [dualVertex]
      · simp only [hx, ↓reduceDIte]
        by_cases hy : p.y = 1 - (n : ℤ)
        · simp only [hy, ↓reduceDIte]
          ext <;> simp [cycleVertex, dualVertex]
        · simp only [hy, ↓reduceDIte]
          ext <;> simp [cycleVertex, dualVertex]
  right_inv
    | ⟨⟨0, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      dsimp only
      split_ifs
      rfl
    | ⟨⟨1, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      have := q.hy_lower
      have := q.hz_lower
      dsimp only [cycleVertex]
      split_ifs <;> first | omega | (ext <;> dsimp)
    | ⟨⟨2, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      have := q.hy_lower
      have := q.hz_lower
      dsimp only [cycleVertex]
      split_ifs <;> first | omega | (ext <;> dsimp)
    | ⟨⟨3, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      have := q.hy_lower
      have := q.hz_lower
      dsimp only [dualVertex]
      split_ifs <;> first | omega | (ext <;> dsimp <;> omega)
    | ⟨⟨4, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      have := q.hy_lower
      have := q.hz_lower
      dsimp only [cycleVertex, dualVertex]
      split_ifs <;> first | omega | (ext <;> dsimp <;> omega)
    | ⟨⟨5, _⟩, ⟨q, hqsum, hqx⟩⟩ => by
      have := q.hy_lower
      have := q.hz_lower
      dsimp only [cycleVertex, dualVertex]
      split_ifs <;> first | omega | (ext <;> dsimp <;> omega)
    | ⟨⟨k + 6, hk⟩, _⟩ => by omega

/-- There are $6n$ outer degree-2 vertices in $H_n$ for all $n \ge 1$. -/
theorem card_filter_isOuterCorner {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (@IsOuterCorner n)).card = 6 * n := by
  rw [← Fintype.card_subtype]
  have e : {p : CircumcoroneneVertex n // IsOuterCorner p} ≃ Fin 6 × Fin n :=
    (outerCornerEquivFin6ProdSeg0 hn).trans
      (Equiv.prodCongr (Equiv.refl (Fin 6)) (outerSeg0EquivFin hn))
  rw [Fintype.card_congr e]
  simp

private def canStep {n : ℕ} (p : CircumcoroneneVertex n) (i : Fin 3) : Prop :=
  if p.x + p.y + p.z = 1 then
    if i.1 = 0 then p.x < n else if i.1 = 1 then p.y < n else p.z < n
  else
    if i.1 = 0 then 1 - (n : ℤ) < p.x
    else if i.1 = 1 then 1 - (n : ℤ) < p.y
    else 1 - (n : ℤ) < p.z

private instance {n : ℕ} (p : CircumcoroneneVertex n) : DecidablePred (canStep p) :=
  fun i ↦ inferInstanceAs (Decidable (if p.x + p.y + p.z = 1 then
    if i.1 = 0 then p.x < n else if i.1 = 1 then p.y < n else p.z < n
  else
    if i.1 = 0 then 1 - (n : ℤ) < p.x
    else if i.1 = 1 then 1 - (n : ℤ) < p.y
    else 1 - (n : ℤ) < p.z))

private def neighborEquiv {n : ℕ} (p : CircumcoroneneVertex n) :
    (circumcoroneneGraph n).neighborSet p ≃ {i : Fin 3 // canStep p i} where
  toFun q :=
    if hx : p.x ≠ q.1.x then
      ⟨0, by
        have hadj := q.2
        have hq := q.1.hsum
        have hp := p.hsum
        have hxl := q.1.hx_lower
        have hxu := q.1.hx_upper
        rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj] at hadj
        dsimp [canStep]
        split_ifs <;> omega⟩
    else if hy : p.y ≠ q.1.y then
      ⟨1, by
        have hadj := q.2
        have hq := q.1.hsum
        have hp := p.hsum
        have hyl := q.1.hy_lower
        have hyu := q.1.hy_upper
        rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj] at hadj
        dsimp [canStep]
        split_ifs <;> omega⟩
    else
      ⟨2, by
        have hadj := q.2
        have hq := q.1.hsum
        have hp := p.hsum
        have hzl := q.1.hz_lower
        have hzu := q.1.hz_upper
        rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj] at hadj
        dsimp [canStep]
        split_ifs <;> omega⟩
  invFun
    | ⟨⟨0, _⟩, hi⟩ =>
      if hsum : p.x + p.y + p.z = 1 then
        ⟨{ x := p.x + 1, y := p.y, z := p.z
           hx_lower := by have := p.hx_lower; omega
           hx_upper := by dsimp [canStep] at hi; split_ifs at hi; omega
           hy_lower := p.hy_lower, hy_upper := p.hy_upper
           hz_lower := p.hz_lower, hz_upper := p.hz_upper
           hsum := Or.inr (by omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
      else
        ⟨{ x := p.x - 1, y := p.y, z := p.z
           hx_lower := by dsimp [canStep] at hi; split_ifs at hi; omega
           hx_upper := by have := p.hx_upper; omega
           hy_lower := p.hy_lower, hy_upper := p.hy_upper
           hz_lower := p.hz_lower, hz_upper := p.hz_upper
           hsum := Or.inl (by have := p.hsum; omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
    | ⟨⟨1, _⟩, hi⟩ =>
      if hsum : p.x + p.y + p.z = 1 then
        ⟨{ x := p.x, y := p.y + 1, z := p.z
           hx_lower := p.hx_lower, hx_upper := p.hx_upper
           hy_lower := by have := p.hy_lower; omega
           hy_upper := by dsimp [canStep] at hi; split_ifs at hi; omega
           hz_lower := p.hz_lower, hz_upper := p.hz_upper
           hsum := Or.inr (by omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
      else
        ⟨{ x := p.x, y := p.y - 1, z := p.z
           hx_lower := p.hx_lower, hx_upper := p.hx_upper
           hy_lower := by dsimp [canStep] at hi; split_ifs at hi; omega
           hy_upper := by have := p.hy_upper; omega
           hz_lower := p.hz_lower, hz_upper := p.hz_upper
           hsum := Or.inl (by have := p.hsum; omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
    | ⟨⟨2, _⟩, hi⟩ =>
      if hsum : p.x + p.y + p.z = 1 then
        ⟨{ x := p.x, y := p.y, z := p.z + 1
           hx_lower := p.hx_lower, hx_upper := p.hx_upper
           hy_lower := p.hy_lower, hy_upper := p.hy_upper
           hz_lower := by have := p.hz_lower; omega
           hz_upper := by dsimp [canStep] at hi; split_ifs at hi; omega
           hsum := Or.inr (by omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
      else
        ⟨{ x := p.x, y := p.y, z := p.z - 1
           hx_lower := p.hx_lower, hx_upper := p.hx_upper
           hy_lower := p.hy_lower, hy_upper := p.hy_upper
           hz_lower := by dsimp [canStep] at hi; split_ifs at hi; omega
           hz_upper := by have := p.hz_upper; omega
           hsum := Or.inl (by have := p.hsum; omega) },
         by rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj]; dsimp; omega⟩
    | ⟨⟨k + 3, hk⟩, _⟩ => False.elim (by omega)
  left_inv q := by
    obtain ⟨q, hadj⟩ := q
    rw [SimpleGraph.mem_neighborSet, circumcoroneneGraph_adj] at hadj
    have hp := p.hsum
    have hq := q.hsum
    dsimp only
    split_ifs <;> ext <;> dsimp <;> omega
  right_inv
    | ⟨⟨0, _⟩, hi⟩ => by
      dsimp only
      split_ifs <;> dsimp only <;> split_ifs <;> first | omega | rfl
    | ⟨⟨1, _⟩, hi⟩ => by
      dsimp only
      split_ifs <;> dsimp only <;> split_ifs <;> first | omega | rfl
    | ⟨⟨2, _⟩, hi⟩ => by
      dsimp only
      split_ifs <;> dsimp only <;> split_ifs <;> first | omega | rfl
    | ⟨⟨k + 3, hk⟩, _⟩ => by omega

/-- Every vertex of $H_n$ ($n \ge 1$) has degree $2$ if it is an outer corner, and degree $3$
otherwise. -/
theorem degree_circumcoroneneGraph {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    (circumcoroneneGraph n).degree p = if IsOuterCorner p then 2 else 3 := by
  rw [← (circumcoroneneGraph n).card_neighborSet_eq_degree,
    Fintype.card_congr (neighborEquiv p), Fintype.card_subtype, Finset.card_filter,
    Fin.sum_univ_three]
  have h1 := p.hx_lower
  have h2 := p.hx_upper
  have h3 := p.hy_lower
  have h4 := p.hy_upper
  have h5 := p.hz_lower
  have h6 := p.hz_upper
  have hsum := p.hsum
  simp only [canStep, isOuterCorner_def]
  split_ifs <;> omega

/-- Every vertex of $H_n$ ($n \ge 1$) has degree at least $2$. -/
theorem two_le_degree_circumcoroneneGraph {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    2 ≤ (circumcoroneneGraph n).degree p := by
  rw [degree_circumcoroneneGraph hn p]
  split_ifs <;> omega

/-! ### 4. Extreme Boundary Corners and Resolvability -/

/-- Extreme boundary corner $A_x^+ = (n, 0, 1 - n)$ of $H_n$. -/
@[expose]
def cornerAxPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := n
  y := 0
  z := 1 - n
  hx_lower := by omega
  hx_upper := le_rfl
  hy_lower := by omega
  hy_upper := by omega
  hz_lower := le_rfl
  hz_upper := by omega
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $A_x^- = (n, 1 - n, 0)$ of $H_n$. -/
@[expose]
def cornerAxNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := n
  y := 1 - n
  z := 0
  hx_lower := by omega
  hx_upper := le_rfl
  hy_lower := le_rfl
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := by omega
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $A_y^+ = (0, n, 1 - n)$ of $H_n$. -/
@[expose]
def cornerAyPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 0
  y := n
  z := 1 - n
  hx_lower := by omega
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := le_rfl
  hz_lower := le_rfl
  hz_upper := by omega
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $A_y^- = (1 - n, n, 0)$ of $H_n$. -/
@[expose]
def cornerAyNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1 - n
  y := n
  z := 0
  hx_lower := le_rfl
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := le_rfl
  hz_lower := by omega
  hz_upper := by omega
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $A_z^+ = (0, 1 - n, n)$ of $H_n$. -/
@[expose]
def cornerAzPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 0
  y := 1 - n
  z := n
  hx_lower := by omega
  hx_upper := by omega
  hy_lower := le_rfl
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := le_rfl
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $A_z^- = (1 - n, 0, n)$ of $H_n$. -/
@[expose]
def cornerAzNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1 - n
  y := 0
  z := n
  hx_lower := le_rfl
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := le_rfl
  hsum := Or.inl (by omega)

/-- Extreme boundary corner $B_x^+ = (1 - n, n, 1)$ of $H_n$. -/
@[expose]
def cornerBxPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1 - n
  y := n
  z := 1
  hx_lower := le_rfl
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := le_rfl
  hz_lower := by omega
  hz_upper := by omega
  hsum := Or.inr (by omega)

/-- Extreme boundary corner $B_x^- = (1 - n, 1, n)$ of $H_n$. -/
@[expose]
def cornerBxNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1 - n
  y := 1
  z := n
  hx_lower := le_rfl
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := le_rfl
  hsum := Or.inr (by omega)

/-- Extreme boundary corner $B_y^+ = (n, 1 - n, 1)$ of $H_n$. -/
@[expose]
def cornerByPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := n
  y := 1 - n
  z := 1
  hx_lower := by omega
  hx_upper := le_rfl
  hy_lower := le_rfl
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := by omega
  hsum := Or.inr (by omega)

/-- Extreme boundary corner $B_y^- = (1, 1 - n, n)$ of $H_n$. -/
@[expose]
def cornerByNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1
  y := 1 - n
  z := n
  hx_lower := by omega
  hx_upper := by omega
  hy_lower := le_rfl
  hy_upper := by omega
  hz_lower := by omega
  hz_upper := le_rfl
  hsum := Or.inr (by omega)

/-- Extreme boundary corner $B_z^+ = (n, 1, 1 - n)$ of $H_n$. -/
@[expose]
def cornerBzPos {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := n
  y := 1
  z := 1 - n
  hx_lower := by omega
  hx_upper := le_rfl
  hy_lower := by omega
  hy_upper := by omega
  hz_lower := le_rfl
  hz_upper := by omega
  hsum := Or.inr (by omega)

/-- Extreme boundary corner $B_z^- = (1, n, 1 - n)$ of $H_n$. -/
@[expose]
def cornerBzNeg {n : ℕ} (hn : 1 ≤ n) : CircumcoroneneVertex n where
  x := 1
  y := n
  z := 1 - n
  hx_lower := by omega
  hx_upper := by omega
  hy_lower := by omega
  hy_upper := le_rfl
  hz_lower := le_rfl
  hz_upper := by omega
  hsum := Or.inr (by omega)

/-- `cornerAxPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAxPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAxPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAxPos]; omega

/-- `cornerAxNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAxNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAxNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAxNeg]; omega

/-- `cornerAyPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAyPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAyPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAyPos]; omega

/-- `cornerAyNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAyNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAyNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAyNeg]; omega

/-- `cornerAzPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAzPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAzPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAzPos]; omega

/-- `cornerAzNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerAzNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerAzNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerAzNeg]; omega

/-- `cornerBxPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerBxPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerBxPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerBxPos]; omega

/-- `cornerBxNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerBxNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerBxNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerBxNeg]; omega

/-- `cornerByPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerByPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerByPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerByPos]; omega

/-- `cornerByNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerByNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerByNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerByNeg]; omega

/-- `cornerBzPos` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerBzPos {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerBzPos hn) := by
  rw [isOuterCorner_def]; dsimp [cornerBzPos]; omega

/-- `cornerBzNeg` is an outer corner of $H_n$. -/
theorem isOuterCorner_cornerBzNeg {n : ℕ} (hn : 1 ≤ n) : IsOuterCorner (cornerBzNeg hn) := by
  rw [isOuterCorner_def]; dsimp [cornerBzNeg]; omega

/-- The set of outer degree-2 vertices of $H_n$. -/
@[expose]
def outerCornerSet (n : ℕ) : Set (CircumcoroneneVertex n) :=
  {p : CircumcoroneneVertex n | IsOuterCorner p}

/-- Definitional expansion of `outerCornerSet`. -/
theorem outerCornerSet_def (n : ℕ) :
    outerCornerSet n = {p : CircumcoroneneVertex n | IsOuterCorner p} :=
  rfl

/-- Membership characterization for `outerCornerSet`. -/
@[simp, grind =]
theorem mem_outerCornerSet {n : ℕ} (p : CircumcoroneneVertex n) :
    p ∈ outerCornerSet n ↔ IsOuterCorner p :=
  Iff.rfl

private lemma natAbs_sub_eq_of_le {a b : ℤ} (h : a ≤ b) :
    ((a - b).natAbs : ℤ) = b - a := by
  have h1 : a - b ≤ 0 := by omega
  rw [Int.ofNat_natAbs_of_nonpos h1, neg_sub]

private lemma natAbs_sub_eq_of_ge {a b : ℤ} (h : b ≤ a) :
    ((a - b).natAbs : ℤ) = a - b :=
  Int.ofNat_natAbs_of_nonneg (by omega)

private lemma dist_cornerAxPos_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAxPos hn) p : ℤ) =
      2 * n - 1 - p.x + p.z + ((-p.y).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAxPos, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_ge p.hx_upper, natAbs_sub_eq_of_le p.hz_lower]
  omega

private lemma dist_cornerAzNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAzNeg hn) p : ℤ) =
      2 * n - 1 + p.x - p.z + ((-p.y).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAzNeg, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_le p.hx_lower, natAbs_sub_eq_of_ge p.hz_upper]
  omega

private lemma dist_cornerAxNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAxNeg hn) p : ℤ) =
      2 * n - 1 - p.x + p.y + ((-p.z).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAxNeg, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_ge p.hx_upper, natAbs_sub_eq_of_le p.hy_lower]
  omega

private lemma dist_cornerAyNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAyNeg hn) p : ℤ) =
      2 * n - 1 + p.x - p.y + ((-p.z).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAyNeg, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_le p.hx_lower, natAbs_sub_eq_of_ge p.hy_upper]
  omega

private lemma dist_cornerAyPos_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAyPos hn) p : ℤ) =
      2 * n - 1 - p.y + p.z + ((-p.x).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAyPos, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_ge p.hy_upper, natAbs_sub_eq_of_le p.hz_lower]
  omega

private lemma dist_cornerAzPos_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerAzPos hn) p : ℤ) =
      2 * n - 1 + p.y - p.z + ((-p.x).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerAzPos, Nat.cast_add, zero_sub]
  rw [natAbs_sub_eq_of_le p.hy_lower, natAbs_sub_eq_of_ge p.hz_upper]
  omega

private lemma dist_cornerBxNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerBxNeg hn) p : ℤ) =
      2 * n - 1 + p.x - p.z + ((1 - p.y).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerBxNeg, Nat.cast_add]
  rw [natAbs_sub_eq_of_le p.hx_lower, natAbs_sub_eq_of_ge p.hz_upper]
  omega

private lemma dist_cornerByNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerByNeg hn) p : ℤ) =
      2 * n - 1 + p.y - p.z + ((1 - p.x).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerByNeg, Nat.cast_add]
  rw [natAbs_sub_eq_of_le p.hy_lower, natAbs_sub_eq_of_ge p.hz_upper]
  omega

private lemma dist_cornerBzNeg_eq {n : ℕ} (hn : 1 ≤ n) (p : CircumcoroneneVertex n) :
    ((circumcoroneneGraph n).dist (cornerBzNeg hn) p : ℤ) =
      2 * n - 1 - p.y + p.z + ((1 - p.x).natAbs : ℤ) := by
  rw [dist_circumcoroneneGraph]
  simp only [cornerBzNeg, Nat.cast_add]
  rw [natAbs_sub_eq_of_ge p.hy_upper, natAbs_sub_eq_of_le p.hz_lower]
  omega

private lemma isMetricGenerator_A_corners {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsMetricGenerator
      ({cornerAxPos hn, cornerAxNeg hn, cornerAyNeg hn, cornerAzNeg hn} :
        Set (CircumcoroneneVertex n)) := by
  rw [(connected_circumcoroneneGraph hn).isMetricGenerator_iff_dist]
  intro p q hpq
  by_contra hnot
  push Not at hnot
  have h1 : ((circumcoroneneGraph n).dist (cornerAxPos hn) p : ℤ) =
      ((circumcoroneneGraph n).dist (cornerAxPos hn) q : ℤ) :=
    congrArg Nat.cast (hnot _ (by simp))
  have h2 : ((circumcoroneneGraph n).dist (cornerAzNeg hn) p : ℤ) =
      ((circumcoroneneGraph n).dist (cornerAzNeg hn) q : ℤ) :=
    congrArg Nat.cast (hnot _ (by simp))
  have h3 : ((circumcoroneneGraph n).dist (cornerAxNeg hn) p : ℤ) =
      ((circumcoroneneGraph n).dist (cornerAxNeg hn) q : ℤ) :=
    congrArg Nat.cast (hnot _ (by simp))
  have h4 : ((circumcoroneneGraph n).dist (cornerAyNeg hn) p : ℤ) =
      ((circumcoroneneGraph n).dist (cornerAyNeg hn) q : ℤ) :=
    congrArg Nat.cast (hnot _ (by simp))
  rw [dist_cornerAxPos_eq, dist_cornerAxPos_eq] at h1
  rw [dist_cornerAzNeg_eq, dist_cornerAzNeg_eq] at h2
  rw [dist_cornerAxNeg_eq, dist_cornerAxNeg_eq] at h3
  rw [dist_cornerAyNeg_eq, dist_cornerAyNeg_eq] at h4
  have hxz : p.x - p.z = q.x - q.z := by omega
  have hxy : p.x - p.y = q.x - q.y := by omega
  have hp := p.hsum
  have hq := q.hsum
  apply hpq
  ext <;> omega

/-- The set of outer degree-2 vertices is a metric generator of $H_n$ for all $n \ge 1$. -/
theorem isMetricGenerator_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsMetricGenerator (outerCornerSet n) := by
  refine (isMetricGenerator_A_corners hn).mono ?_
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact isOuterCorner_cornerAxPos hn
  · exact isOuterCorner_cornerAxNeg hn
  · exact isOuterCorner_cornerAyNeg hn
  · exact isOuterCorner_cornerAzNeg hn

private inductive EdgeDir
  | x | y | z
  deriving DecidableEq

private lemma exists_edge_repr {n : ℕ} (e : (circumcoroneneGraph n).edgeSet) :
    ∃ (u w : CircumcoroneneVertex n) (d : EdgeDir),
      e.1 = s(u, w) ∧ u.x + u.y + u.z = 1 ∧
        ((d = .x ∧ w.x = u.x + 1 ∧ w.y = u.y ∧ w.z = u.z) ∨
         (d = .y ∧ w.x = u.x ∧ w.y = u.y + 1 ∧ w.z = u.z) ∨
         (d = .z ∧ w.x = u.x ∧ w.y = u.y ∧ w.z = u.z + 1)) := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, circumcoroneneGraph_adj] at hs
    have ha := a.hsum
    have hb := b.hsum
    rcases ha with ha1 | ha2
    · have hb2 : b.x + b.y + b.z = 2 := by omega
      by_cases hx : b.x = a.x + 1
      · exact ⟨a, b, .x, rfl, ha1, Or.inl ⟨rfl, hx, by omega, by omega⟩⟩
      · by_cases hy : b.y = a.y + 1
        · exact ⟨a, b, .y, rfl, ha1, Or.inr (Or.inl ⟨rfl, by omega, hy, by omega⟩)⟩
        · exact ⟨a, b, .z, rfl, ha1, Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)⟩
    · have hb1 : b.x + b.y + b.z = 1 := by omega
      by_cases hx : a.x = b.x + 1
      · exact ⟨b, a, .x, Sym2.eq_swap, hb1, Or.inl ⟨rfl, hx, by omega, by omega⟩⟩
      · by_cases hy : a.y = b.y + 1
        · exact ⟨b, a, .y, Sym2.eq_swap, hb1, Or.inr (Or.inl ⟨rfl, by omega, hy, by omega⟩)⟩
        · exact ⟨b, a, .z, Sym2.eq_swap, hb1,
            Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩)⟩

private lemma int_cast_min (a b : ℕ) : ((min a b : ℕ) : ℤ) = min (a : ℤ) (b : ℤ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

private lemma edge_A_diffs {n : ℕ} (hn : 1 ≤ n) (e : (circumcoroneneGraph n).edgeSet) :
    ∃ (u w : CircumcoroneneVertex n) (d : EdgeDir),
      e.1 = s(u, w) ∧ u.x + u.y + u.z = 1 ∧
      ((d = .x ∧ w.x = u.x + 1 ∧ w.y = u.y ∧ w.z = u.z) ∨
       (d = .y ∧ w.x = u.x ∧ w.y = u.y + 1 ∧ w.z = u.z) ∨
       (d = .z ∧ w.x = u.x ∧ w.y = u.y ∧ w.z = u.z + 1)) ∧
      ((circumcoroneneGraph n).edgeDist (cornerAzNeg hn) e.1 : ℤ) -
        ((circumcoroneneGraph n).edgeDist (cornerAxPos hn) e.1 : ℤ) =
          (match d with
          | .x => 2 * (u.x - u.z) + 1
          | .y => 2 * (u.x - u.z)
          | .z => 2 * (u.x - u.z) - 1) ∧
      ((circumcoroneneGraph n).edgeDist (cornerAyNeg hn) e.1 : ℤ) -
        ((circumcoroneneGraph n).edgeDist (cornerAxNeg hn) e.1 : ℤ) =
          (match d with
          | .x => 2 * (u.x - u.y) + 1
          | .y => 2 * (u.x - u.y) - 1
          | .z => 2 * (u.x - u.y)) ∧
      ((circumcoroneneGraph n).edgeDist (cornerAzPos hn) e.1 : ℤ) -
        ((circumcoroneneGraph n).edgeDist (cornerAyPos hn) e.1 : ℤ) =
          (match d with
          | .x => 2 * (u.y - u.z)
          | .y => 2 * (u.y - u.z) + 1
          | .z => 2 * (u.y - u.z) - 1) := by
  obtain ⟨u, w, d, he, hsum, hstep⟩ := exists_edge_repr e
  refine ⟨u, w, d, he, hsum, hstep, ?_⟩
  rw [he]
  simp only [SimpleGraph.edgeDist_mk, int_cast_min,
    dist_cornerAxPos_eq, dist_cornerAzNeg_eq,
    dist_cornerAxNeg_eq, dist_cornerAyNeg_eq,
    dist_cornerAyPos_eq, dist_cornerAzPos_eq]
  rcases hstep with ⟨rfl, hx, hy, hz⟩ | ⟨rfl, hx, hy, hz⟩ | ⟨rfl, hx, hy, hz⟩ <;>
    simp only [hx, hy, hz] <;>
    refine ⟨by omega, by omega, by omega⟩

private lemma isEdgeMetricGenerator_A_corners {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsEdgeMetricGenerator
      ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
        cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} :
        Set (CircumcoroneneVertex n)) := by
  rw [(connected_circumcoroneneGraph hn).isEdgeMetricGenerator_iff_dist]
  intro e₁ e₂ he
  by_contra hnot
  push Not at hnot
  obtain ⟨u₁, w₁, d₁, he₁, hs₁, hstep₁, hxz₁, hxy₁, hyz₁⟩ := edge_A_diffs hn e₁
  obtain ⟨u₂, w₂, d₂, he₂, hs₂, hstep₂, hxz₂, hxy₂, hyz₂⟩ := edge_A_diffs hn e₂
  have exz : ((circumcoroneneGraph n).edgeDist (cornerAzNeg hn) e₁.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAxPos hn) e₁.1 : ℤ) =
      ((circumcoroneneGraph n).edgeDist (cornerAzNeg hn) e₂.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAxPos hn) e₂.1 : ℤ) := by
    rw [hnot _ (by simp), hnot _ (by simp)]
  have exy : ((circumcoroneneGraph n).edgeDist (cornerAyNeg hn) e₁.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAxNeg hn) e₁.1 : ℤ) =
      ((circumcoroneneGraph n).edgeDist (cornerAyNeg hn) e₂.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAxNeg hn) e₂.1 : ℤ) := by
    rw [hnot _ (by simp), hnot _ (by simp)]
  have eyz : ((circumcoroneneGraph n).edgeDist (cornerAzPos hn) e₁.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAyPos hn) e₁.1 : ℤ) =
      ((circumcoroneneGraph n).edgeDist (cornerAzPos hn) e₂.1 : ℤ) -
      ((circumcoroneneGraph n).edgeDist (cornerAyPos hn) e₂.1 : ℤ) := by
    rw [hnot _ (by simp), hnot _ (by simp)]
  rw [hxz₁, hxz₂] at exz
  rw [hxy₁, hxy₂] at exy
  rw [hyz₁, hyz₂] at eyz
  rcases d₁ <;> rcases d₂ <;> simp only at exz exy eyz <;> try omega
  · have hu : u₁ = u₂ := by ext <;> omega
    rcases hstep₁ with ⟨_, h1⟩ | ⟨hca, _⟩ | ⟨hca, _⟩ <;> try cases hca
    rcases hstep₂ with ⟨_, h2⟩ | ⟨hcb, _⟩ | ⟨hcb, _⟩ <;> try cases hcb
    have hw : w₁ = w₂ := by ext <;> omega
    exact he (Subtype.ext (he₁.trans (by rw [hu, hw, ← he₂])))
  · have hu : u₁ = u₂ := by ext <;> omega
    rcases hstep₁ with ⟨hca, _⟩ | ⟨_, h1⟩ | ⟨hca, _⟩ <;> try cases hca
    rcases hstep₂ with ⟨hcb, _⟩ | ⟨_, h2⟩ | ⟨hcb, _⟩ <;> try cases hcb
    have hw : w₁ = w₂ := by ext <;> omega
    exact he (Subtype.ext (he₁.trans (by rw [hu, hw, ← he₂])))
  · have hu : u₁ = u₂ := by ext <;> omega
    rcases hstep₁ with ⟨hca, _⟩ | ⟨hca, _⟩ | ⟨_, h1⟩ <;> try cases hca
    rcases hstep₂ with ⟨hcb, _⟩ | ⟨hcb, _⟩ | ⟨_, h2⟩ <;> try cases hcb
    have hw : w₁ = w₂ := by ext <;> omega
    exact he (Subtype.ext (he₁.trans (by rw [hu, hw, ← he₂])))

/-- The set of outer degree-2 vertices is an edge metric generator of $H_n$ for all $n \ge 1$. -/
theorem isEdgeMetricGenerator_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsEdgeMetricGenerator (outerCornerSet n) := by
  refine (isEdgeMetricGenerator_A_corners hn).mono ?_
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isOuterCorner_cornerAxPos hn
  · exact isOuterCorner_cornerAxNeg hn
  · exact isOuterCorner_cornerAyPos hn
  · exact isOuterCorner_cornerAyNeg hn
  · exact isOuterCorner_cornerAzPos hn
  · exact isOuterCorner_cornerAzNeg hn

private lemma abs_pair_mod_two (c : ℤ) :
    ((((-c).natAbs : ℤ) + ((1 - c).natAbs : ℤ)) % 2) = 1 := by
  rcases le_or_gt c 0 with hc | hc
  · have h1 : ((-c).natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonneg (by omega)
    have h2 : ((1 - c).natAbs : ℤ) = 1 - c := Int.ofNat_natAbs_of_nonneg (by omega)
    omega
  · have h1 : ((-c).natAbs : ℤ) = c := by
      rw [Int.natAbs_neg]
      exact Int.ofNat_natAbs_of_nonneg (by omega)
    have h2 : ((1 - c).natAbs : ℤ) = c - 1 := by
      rw [Int.ofNat_natAbs_of_nonpos (by omega)]
      omega
    omega

private lemma dist_pair_mod_two_x {n : ℕ} (hn : 1 ≤ n) (v : CircumcoroneneVertex n) :
    (((circumcoroneneGraph n).dist (cornerAxPos hn) v : ℤ) +
      ((circumcoroneneGraph n).dist (cornerBxNeg hn) v : ℤ)) % 2 = 1 := by
  rw [dist_cornerAxPos_eq, dist_cornerBxNeg_eq]
  have hp := abs_pair_mod_two v.y
  omega

private lemma dist_pair_mod_two_y {n : ℕ} (hn : 1 ≤ n) (v : CircumcoroneneVertex n) :
    (((circumcoroneneGraph n).dist (cornerAyPos hn) v : ℤ) +
      ((circumcoroneneGraph n).dist (cornerByNeg hn) v : ℤ)) % 2 = 1 := by
  rw [dist_cornerAyPos_eq, dist_cornerByNeg_eq]
  have hp := abs_pair_mod_two v.x
  omega

private lemma dist_pair_mod_two_z {n : ℕ} (hn : 1 ≤ n) (v : CircumcoroneneVertex n) :
    (((circumcoroneneGraph n).dist (cornerAzPos hn) v : ℤ) +
      ((circumcoroneneGraph n).dist (cornerBzNeg hn) v : ℤ)) % 2 = 1 := by
  rw [dist_cornerAzPos_eq, dist_cornerBzNeg_eq]
  have hp := abs_pair_mod_two v.x
  omega

/-- Every vertex $u$ and edge $e$ of $H_n$ ($n \ge 1$) have distinct distances to some outer
degree-2 vertex. -/
theorem exists_dist_ne_edgeDist_outerCornerSet {n : ℕ} (hn : 1 ≤ n)
    (u : CircumcoroneneVertex n) (e : (circumcoroneneGraph n).edgeSet) :
    ∃ v ∈ outerCornerSet n,
      (circumcoroneneGraph n).dist v u ≠ (circumcoroneneGraph n).edgeDist v e.1 := by
  obtain ⟨a, b, d, he, _, hstep⟩ := exists_edge_repr e
  rcases hstep with ⟨rfl, hx, hy, hz⟩ | ⟨rfl, hx, hy, hz⟩ | ⟨rfl, hx, hy, hz⟩
  · have hv := dist_pair_mod_two_x hn u
    have hev : (((circumcoroneneGraph n).edgeDist (cornerAxPos hn) e.1 : ℤ) +
        ((circumcoroneneGraph n).edgeDist (cornerBxNeg hn) e.1 : ℤ)) % 2 = 0 := by
      rw [he]
      simp only [SimpleGraph.edgeDist_mk, int_cast_min,
        dist_cornerAxPos_eq, dist_cornerBxNeg_eq, hx, hy, hz]
      have hp := abs_pair_mod_two a.y
      omega
    by_cases h1 : (circumcoroneneGraph n).dist (cornerAxPos hn) u =
        (circumcoroneneGraph n).edgeDist (cornerAxPos hn) e.1
    · refine ⟨cornerBxNeg hn, isOuterCorner_cornerBxNeg hn, fun h2 ↦ ?_⟩
      omega
    · exact ⟨cornerAxPos hn, isOuterCorner_cornerAxPos hn, h1⟩
  · have hv := dist_pair_mod_two_y hn u
    have hev : (((circumcoroneneGraph n).edgeDist (cornerAyPos hn) e.1 : ℤ) +
        ((circumcoroneneGraph n).edgeDist (cornerByNeg hn) e.1 : ℤ)) % 2 = 0 := by
      rw [he]
      simp only [SimpleGraph.edgeDist_mk, int_cast_min,
        dist_cornerAyPos_eq, dist_cornerByNeg_eq, hx, hy, hz]
      have hp := abs_pair_mod_two a.x
      omega
    by_cases h1 : (circumcoroneneGraph n).dist (cornerAyPos hn) u =
        (circumcoroneneGraph n).edgeDist (cornerAyPos hn) e.1
    · refine ⟨cornerByNeg hn, isOuterCorner_cornerByNeg hn, fun h2 ↦ ?_⟩
      omega
    · exact ⟨cornerAyPos hn, isOuterCorner_cornerAyPos hn, h1⟩
  · have hv := dist_pair_mod_two_z hn u
    have hev : (((circumcoroneneGraph n).edgeDist (cornerAzPos hn) e.1 : ℤ) +
        ((circumcoroneneGraph n).edgeDist (cornerBzNeg hn) e.1 : ℤ)) % 2 = 0 := by
      rw [he]
      simp only [SimpleGraph.edgeDist_mk, int_cast_min,
        dist_cornerAzPos_eq, dist_cornerBzNeg_eq, hx, hy, hz]
      have hp := abs_pair_mod_two a.x
      omega
    by_cases h1 : (circumcoroneneGraph n).dist (cornerAzPos hn) u =
        (circumcoroneneGraph n).edgeDist (cornerAzPos hn) e.1
    · refine ⟨cornerBzNeg hn, isOuterCorner_cornerBzNeg hn, fun h2 ↦ ?_⟩
      omega
    · exact ⟨cornerAzPos hn, isOuterCorner_cornerAzPos hn, h1⟩

/-- The set of outer degree-2 vertices is a mixed metric generator of $H_n$ for all $n \ge 1$. -/
theorem isMixedMetricGenerator_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsMixedMetricGenerator (outerCornerSet n) := by
  rw [(connected_circumcoroneneGraph hn).isMixedMetricGenerator_iff_dist]
  rintro (u | e₁) (w | e₂) hne
  · have huv : u ≠ w := fun h ↦ hne (h ▸ rfl)
    exact ((connected_circumcoroneneGraph hn).isMetricGenerator_iff_dist _).mp
      (isMetricGenerator_outerCornerSet hn) huv
  · obtain ⟨v, hv, hdiff⟩ := exists_dist_ne_edgeDist_outerCornerSet hn u e₂
    exact ⟨v, hv, by simpa using hdiff⟩
  · obtain ⟨v, hv, hdiff⟩ := exists_dist_ne_edgeDist_outerCornerSet hn w e₁
    exact ⟨v, hv, by simpa using hdiff.symm⟩
  · have hee : e₁ ≠ e₂ := fun h ↦ hne (h ▸ rfl)
    exact ((connected_circumcoroneneGraph hn).isEdgeMetricGenerator_iff_dist _).mp
      (isEdgeMetricGenerator_outerCornerSet hn) hee

private def dualIso (n : ℕ) : circumcoroneneGraph n ≃g circumcoroneneGraph n where
  toFun := dualVertex
  invFun := dualVertex
  left_inv p := by ext <;> simp [dualVertex]
  right_inv p := by ext <;> simp [dualVertex]
  map_rel_iff' {p q} := by
    rw [circumcoroneneGraph_adj, circumcoroneneGraph_adj]
    dsimp [dualVertex]
    have hx : ((1 - p.x) - (1 - q.x)).natAbs = (p.x - q.x).natAbs := by
      rw [show (1 - p.x) - (1 - q.x) = q.x - p.x by omega, natAbs_sub_comm]
    have hy : ((1 - p.y) - (1 - q.y)).natAbs = (p.y - q.y).natAbs := by
      rw [show (1 - p.y) - (1 - q.y) = q.y - p.y by omega, natAbs_sub_comm]
    have hz : ((1 - p.z) - (1 - q.z)).natAbs = (p.z - q.z).natAbs := by
      rw [show (1 - p.z) - (1 - q.z) = q.z - p.z by omega, natAbs_sub_comm]
    rw [hx, hy, hz]

private lemma A_corners_subset_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
      cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} :
      Set (CircumcoroneneVertex n)) ⊆ outerCornerSet n := by
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isOuterCorner_cornerAxPos hn
  · exact isOuterCorner_cornerAxNeg hn
  · exact isOuterCorner_cornerAyPos hn
  · exact isOuterCorner_cornerAyNeg hn
  · exact isOuterCorner_cornerAzPos hn
  · exact isOuterCorner_cornerAzNeg hn

private lemma dual_A_corners_subset_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (dualIso n) '' ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
      cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} :
      Set (CircumcoroneneVertex n)) ⊆ outerCornerSet n := by
  rintro v ⟨u, hu, rfl⟩
  have hu' := A_corners_subset_outerCornerSet hn hu
  change dualVertex u ∈ outerCornerSet n
  rw [mem_outerCornerSet, isOuterCorner_def] at hu' ⊢
  dsimp [dualVertex]
  omega

private lemma A_corners_sum_one {n : ℕ} (hn : 1 ≤ n) {u : CircumcoroneneVertex n}
    (hu : u ∈ ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
      cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} : Set (CircumcoroneneVertex n))) :
    u.x + u.y + u.z = 1 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [cornerAxPos, cornerAxNeg, cornerAyPos, cornerAyNeg, cornerAzPos, cornerAzNeg]

private lemma A_corners_subset_sdiff {n : ℕ} (hn : 1 ≤ n) {v : CircumcoroneneVertex n}
    (hv1 : v.x + v.y + v.z ≠ 1) :
    ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
      cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} :
      Set (CircumcoroneneVertex n)) ⊆ outerCornerSet n \ {v} := by
  intro w hw
  refine ⟨A_corners_subset_outerCornerSet hn hw, fun hwv ↦ ?_⟩
  subst hwv
  exact hv1 (A_corners_sum_one hn hw)

private lemma dual_A_corners_subset_sdiff {n : ℕ} (hn : 1 ≤ n) {v : CircumcoroneneVertex n}
    (hv1 : v.x + v.y + v.z = 1) :
    (dualIso n) '' ({cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
      cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn} :
      Set (CircumcoroneneVertex n)) ⊆ outerCornerSet n \ {v} := by
  rintro w ⟨u, hu, rfl⟩
  refine ⟨dual_A_corners_subset_outerCornerSet hn ⟨u, hu, rfl⟩, fun hwv ↦ ?_⟩
  have husum := A_corners_sum_one hn hu
  have hwsum : (dualVertex u).x + (dualVertex u).y + (dualVertex u).z = 2 := by
    dsimp [dualVertex]
    omega
  change dualVertex u = v at hwv
  rw [hwv] at hwsum
  omega

/-- The set of outer degree-2 vertices is a fault-tolerant metric generator of $H_n$ for all
$n \ge 1$. -/
theorem isFaultTolerantMetricGenerator_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsFaultTolerantMetricGenerator (outerCornerSet n) := by
  refine ⟨isMetricGenerator_outerCornerSet hn, fun v _ ↦ ?_⟩
  let A : Set (CircumcoroneneVertex n) :=
    {cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
     cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn}
  have hA : (circumcoroneneGraph n).IsMetricGenerator A :=
    (isMetricGenerator_A_corners hn).mono (fun x hx ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto)
  have hB : (circumcoroneneGraph n).IsMetricGenerator ((dualIso n) '' A) :=
    (dualIso n).isMetricGenerator_iff.mpr hA
  by_cases hv1 : v.x + v.y + v.z = 1
  · exact hB.mono (dual_A_corners_subset_sdiff hn hv1)
  · exact hA.mono (A_corners_subset_sdiff hn hv1)

/-- The set of outer degree-2 vertices is a fault-tolerant edge metric generator of $H_n$ for
all $n \ge 1$. -/
theorem isFaultTolerantEdgeMetricGenerator_outerCornerSet {n : ℕ} (hn : 1 ≤ n) :
    (circumcoroneneGraph n).IsFaultTolerantEdgeMetricGenerator (outerCornerSet n) := by
  refine ⟨isEdgeMetricGenerator_outerCornerSet hn, fun v _ ↦ ?_⟩
  let A : Set (CircumcoroneneVertex n) :=
    {cornerAxPos hn, cornerAxNeg hn, cornerAyPos hn,
     cornerAyNeg hn, cornerAzPos hn, cornerAzNeg hn}
  have hA : (circumcoroneneGraph n).IsEdgeMetricGenerator A := isEdgeMetricGenerator_A_corners hn
  have hB : (circumcoroneneGraph n).IsEdgeMetricGenerator ((dualIso n) '' A) :=
    (dualIso n).isEdgeMetricGenerator_iff.mpr hA
  by_cases hv1 : v.x + v.y + v.z = 1
  · exact hB.mono (dual_A_corners_subset_sdiff hn hv1)
  · exact hA.mono (A_corners_subset_sdiff hn hv1)

end Papers.arxiv_2106_14285
