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

public import Papers.arxiv_2106_14285.Circumcoronene

/-!
# Metric and Fault-Tolerant Metric Dimension of Silicate Networks

This module formalizes the $n$-th silicate network $SL(n)$ constructed from the circumcoronene
graph $H_n$ by subdividing every edge with a shared oxygen vertex, appending a pendant oxygen
vertex at each of the $6n$ outer degree-$2$ corners of $H_n$, and turning each vertex of $H_n$
together with its incident oxygen vertices into a tetrahedron ($K_4$). Under standard Lean axioms,
we prove connectedness, exact shortest-path distances from pendant oxygen vertices, metric
resolvability by the $6n$ pendant oxygen vertices, complete twin classification, and exact
formulas $\beta(SL(n)) = 6n$ and $\beta'(SL(n)) = 12n$ for all $n \ge 2$.

## Main declarations

* `Papers.arxiv_2106_14285.SilicateVertex`,
  `Papers.arxiv_2106_14285.InTetrahedron`,
  `Papers.arxiv_2106_14285.silicateGraph`,
  `Papers.arxiv_2106_14285.silicateGraph_adj`,
  `Papers.arxiv_2106_14285.card_silicateVertex`: vertex partition, tetrahedron incidence,
  adjacency characterization, and vertex count $15n^2 + 3n$ of $SL(n)$.
* `Papers.arxiv_2106_14285.connected_silicateGraph`,
  `Papers.arxiv_2106_14285.dist_pendantO_si`,
  `Papers.arxiv_2106_14285.dist_pendantO_pendantO_of_ne`,
  `Papers.arxiv_2106_14285.dist_pendantO_sharedO`: connectedness and exact shortest-path
  distances from pendant oxygen vertices for $n \ge 1$.
* `Papers.arxiv_2106_14285.silicateOuterSet`,
  `Papers.arxiv_2106_14285.isMetricGenerator_silicateOuterSet`: boundary metric generator of
  $SL(n)$ consisting of the $6n$ pendant oxygen vertices.
* `Papers.arxiv_2106_14285.isTrueTwin_si_pendantO`,
  `Papers.arxiv_2106_14285.exists_outerCorner_of_isTwin`,
  `Papers.arxiv_2106_14285.ncard_twinSets_silicateGraph`,
  `Papers.arxiv_2106_14285.ncard_eq_two_of_mem_twinSets_silicateGraph`: complete twin
  classification of $SL(n)$ into $6n$ true-twin pairs for $n \ge 1$.
* `Papers.arxiv_2106_14285.silicateGraph_metricDim`,
  `Papers.arxiv_2106_14285.silicateGraph_faultTolerantMetricDim`,
  `Papers.arxiv_2106_14285.silicateGraph_two_witness`: exact metric dimension $\beta(SL(n)) = 6n$,
  exact fault-tolerant metric dimension $\beta'(SL(n)) = 12n$ for $n \ge 2$, and concrete witness
  on $SL(2)$.

## Source correspondence

* Source `BBN-revised.tex` (``):
  * Construction of $SL(n)$ from $H_n$: `SilicateVertex`, `InTetrahedron`, `silicateGraph`,
    `silicateGraph_adj`, `card_silicateVertex`, `connected_silicateGraph`.
  * Shortest-path distances from pendant oxygen vertices: `dist_pendantO_si`,
    `dist_pendantO_pendantO_of_ne`, `dist_pendantO_sharedO`.
  * Metric dimension $\beta(SL(n)) = 6n$: `silicateOuterSet`, `isMetricGenerator_silicateOuterSet`,
    `silicateGraph_metricDim`.
  * Twin classification and fault-tolerant metric dimension $\beta'(SL(n)) = 12n$:
    `isTrueTwin_si_pendantO`, `exists_outerCorner_of_isTwin`, `ncard_twinSets_silicateGraph`,
    `ncard_eq_two_of_mem_twinSets_silicateGraph`, `silicateGraph_faultTolerantMetricDim`.
  * Concrete non-vacuity witness on $SL(2)$: `silicateGraph_two_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_14285

/-! ### 1. Vertices, Tetrahedron Incidence, and Silicate Graph Definition -/

section SilicateGraph

/-- A vertex of the $n$-th silicate network $SL(n)$, partitioned into silicon vertices (`si`),
shared oxygen vertices subdividing edges of $H_n$ (`sharedO`), and pendant oxygen vertices
attached to outer degree-2 vertices of $H_n$ (`pendantO`). -/
inductive SilicateVertex (n : ℕ) where
  /-- Silicon vertex corresponding to a vertex of $H_n$. -/
  | si (v : CircumcoroneneVertex n)
  /-- Shared oxygen vertex subdividing an edge of $H_n$. -/
  | sharedO (e : (circumcoroneneGraph n).edgeSet)
  /-- Pendant oxygen vertex attached to an outer degree-2 vertex of $H_n$. -/
  | pendantO (v : {p : CircumcoroneneVertex n // IsOuterCorner p})
  deriving DecidableEq

/-- Equivalence between `SilicateVertex n` and the disjoint sum of silicon, shared oxygen,
and pendant oxygen vertices. -/
def silicateVertexEquiv (n : ℕ) :
    SilicateVertex n ≃
      CircumcoroneneVertex n ⊕ (circumcoroneneGraph n).edgeSet ⊕
        {p : CircumcoroneneVertex n // IsOuterCorner p} where
  toFun
    | .si v => Sum.inl v
    | .sharedO e => Sum.inr (Sum.inl e)
    | .pendantO v => Sum.inr (Sum.inr v)
  invFun
    | Sum.inl v => .si v
    | Sum.inr (Sum.inl e) => .sharedO e
    | Sum.inr (Sum.inr v) => .pendantO v
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl

instance (n : ℕ) : Fintype (SilicateVertex n) :=
  Fintype.ofEquiv _ (silicateVertexEquiv n).symm

/-- Predicate expressing that `x : SilicateVertex n` belongs to the silicon-centered tetrahedron
($K_4$) associated with vertex `v : CircumcoroneneVertex n` of $H_n$. -/
def InTetrahedron {n : ℕ} (v : CircumcoroneneVertex n) : SilicateVertex n → Prop
  | .si u => u = v
  | .sharedO e => v ∈ e.1
  | .pendantO u => u.1 = v

/-- Evaluation of `InTetrahedron` on a silicon vertex. -/
@[simp, grind =]
theorem inTetrahedron_si {n : ℕ} (v u : CircumcoroneneVertex n) :
    InTetrahedron v (.si u) ↔ u = v :=
  Iff.rfl

/-- Evaluation of `InTetrahedron` on a shared oxygen vertex. -/
@[simp, grind =]
theorem inTetrahedron_sharedO {n : ℕ} (v : CircumcoroneneVertex n)
    (e : (circumcoroneneGraph n).edgeSet) :
    InTetrahedron v (.sharedO e) ↔ v ∈ e.1 :=
  Iff.rfl

/-- Evaluation of `InTetrahedron` on a pendant oxygen vertex. -/
@[simp, grind =]
theorem inTetrahedron_pendantO {n : ℕ} (v : CircumcoroneneVertex n)
    (u : {p : CircumcoroneneVertex n // IsOuterCorner p}) :
    InTetrahedron v (.pendantO u) ↔ u.1 = v :=
  Iff.rfl

instance {n : ℕ} (v : CircumcoroneneVertex n) : DecidablePred (InTetrahedron v)
  | .si u => inferInstanceAs (Decidable (u = v))
  | .sharedO e => inferInstanceAs (Decidable (v ∈ e.1))
  | .pendantO u => inferInstanceAs (Decidable (u.1 = v))

/-- The $n$-th silicate network $SL(n)$: two distinct vertices are adjacent iff they belong to
a common silicon-centered tetrahedron. -/
def silicateGraph (n : ℕ) : SimpleGraph (SilicateVertex n) where
  Adj x y := x ≠ y ∧ ∃ v : CircumcoroneneVertex n, InTetrahedron v x ∧ InTetrahedron v y
  symm := ⟨@fun _ _ ⟨hne, v, hx, hy⟩ ↦ ⟨hne.symm, v, hy, hx⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `silicateGraph`. -/
theorem silicateGraph_def (n : ℕ) :
    silicateGraph n =
      { Adj := fun x y ↦
          x ≠ y ∧ ∃ v : CircumcoroneneVertex n, InTetrahedron v x ∧ InTetrahedron v y
        symm := ⟨@fun _ _ ⟨hne, v, hx, hy⟩ ↦ ⟨hne.symm, v, hy, hx⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  rfl

/-- Adjacency characterization in `silicateGraph n`. -/
@[simp]
theorem silicateGraph_adj (n : ℕ) (x y : SilicateVertex n) :
    (silicateGraph n).Adj x y ↔
      x ≠ y ∧ ∃ v : CircumcoroneneVertex n, InTetrahedron v x ∧ InTetrahedron v y :=
  Iff.rfl

instance (n : ℕ) : DecidableRel (silicateGraph n).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ ∃ v : CircumcoroneneVertex n, InTetrahedron v x ∧ InTetrahedron v y))

private lemma card_edgeSet_circumcoroneneGraph {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (circumcoroneneGraph n).edgeSet = 9 * n ^ 2 - 3 * n := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (circumcoroneneGraph n)
  rw [← Set.toFinset_card (circumcoroneneGraph n).edgeSet]
  change ∑ v, (circumcoroneneGraph n).degree v =
    2 * (circumcoroneneGraph n).edgeSet.toFinset.card at hsum
  have hdeg : ∑ p : CircumcoroneneVertex n, (circumcoroneneGraph n).degree p =
      (Finset.univ.filter (@IsOuterCorner n)).card * 2 +
        (Finset.univ.filter (fun p : CircumcoroneneVertex n ↦ ¬ IsOuterCorner p)).card * 3 := by
    rw [Finset.sum_congr rfl fun p _ ↦ degree_circumcoroneneGraph hn p, Finset.sum_ite,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hpart := Finset.card_filter_add_card_filter_not
    (@IsOuterCorner n) (s := (Finset.univ : Finset (CircumcoroneneVertex n)))
  rw [Finset.card_univ, card_circumcoroneneVertex n, card_filter_isOuterCorner hn] at hpart
  rw [card_filter_isOuterCorner hn] at hdeg
  omega

/-- For `1 ≤ n`, the silicate network $SL(n)$ has $15n^2 + 3n$ vertices. -/
theorem card_silicateVertex {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (SilicateVertex n) = 15 * n ^ 2 + 3 * n := by
  rw [Fintype.card_congr (silicateVertexEquiv n)]
  simp only [Fintype.card_sum, card_circumcoroneneVertex n, card_edgeSet_circumcoroneneGraph hn,
    Fintype.card_subtype, card_filter_isOuterCorner hn]
  have hle : 3 * n ≤ 9 * n ^ 2 := by
    have hnn : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    omega
  omega

end SilicateGraph

/-! ### 2. Connectedness and Exact Shortest-Path Distances -/

section ConnectedAndDist

private lemma exists_inTetrahedron {n : ℕ} (z : SilicateVertex n) :
    ∃ v : CircumcoroneneVertex n, InTetrahedron v z := by
  rcases z with v | e | v
  · exact ⟨v, rfl⟩
  · rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ a b => exact ⟨a, by simp⟩
  · exact ⟨v.1, rfl⟩

private lemma exists_walk_of_inTetrahedron {n : ℕ} {x u : CircumcoroneneVertex n}
    (q : (circumcoroneneGraph n).Walk x u) :
    ∀ {z₁ z₂ : SilicateVertex n}, InTetrahedron x z₁ → InTetrahedron u z₂ →
      ∃ w : (silicateGraph n).Walk z₁ z₂, w.length ≤ q.length + 1 := by
  induction q with
  | nil =>
    intro z₁ z₂ hz₁ hz₂
    by_cases h : z₁ = z₂
    · subst h; exact ⟨.nil, by simp⟩
    · have hadj : (silicateGraph n).Adj z₁ z₂ := ⟨h, _, hz₁, hz₂⟩
      exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
  | @cons a b c hadj q' ih =>
    intro z₁ z₂ hz₁ hz₂
    let e : (circumcoroneneGraph n).edgeSet := ⟨s(a, b), hadj⟩
    have hae : InTetrahedron a (.sharedO e) := by simp [e]
    have hbe : InTetrahedron b (.sharedO e) := by simp [e]
    by_cases h : z₁ = .sharedO e
    · subst h
      obtain ⟨w, hw⟩ := ih hbe hz₂
      exact ⟨w, by simp only [SimpleGraph.Walk.length_cons]; omega⟩
    · obtain ⟨w, hw⟩ := ih hbe hz₂
      have hadj' : (silicateGraph n).Adj z₁ (.sharedO e) := ⟨h, a, hz₁, hae⟩
      exact ⟨SimpleGraph.Walk.cons hadj' w, by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- For `1 ≤ n`, the silicate network `silicateGraph n` is connected. -/
theorem connected_silicateGraph {n : ℕ} (hn : 1 ≤ n) : (silicateGraph n).Connected := by
  have : Nonempty (SilicateVertex n) := ⟨SilicateVertex.si (cornerAxPos hn)⟩
  refine SimpleGraph.Connected.mk (fun z₁ z₂ ↦ ?_)
  obtain ⟨x₁, hx₁⟩ := exists_inTetrahedron z₁
  obtain ⟨x₂, hx₂⟩ := exists_inTetrahedron z₂
  obtain ⟨q, -⟩ := exists_walk_circumcoroneneGraph x₁ x₂
  obtain ⟨w, -⟩ := exists_walk_of_inTetrahedron q hx₁ hx₂
  exact ⟨w⟩

private noncomputable def phi {n : ℕ} (v₀ : CircumcoroneneVertex n) : SilicateVertex n → ℕ
  | .si u => (circumcoroneneGraph n).dist v₀ u
  | .pendantO u => (circumcoroneneGraph n).dist v₀ u.1
  | .sharedO e => (circumcoroneneGraph n).edgeDist v₀ e.1

private lemma phi_le_dist_of_inTetrahedron {n : ℕ} {v₀ w : CircumcoroneneVertex n}
    {y : SilicateVertex n} (hy : InTetrahedron w y) :
    phi v₀ y ≤ (circumcoroneneGraph n).dist v₀ w := by
  rcases y with u | e | u
  · rw [inTetrahedron_si] at hy
    subst hy
    exact le_rfl
  · rcases e with ⟨s, _⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [phi, SimpleGraph.edgeDist_mk]
      rw [inTetrahedron_sharedO] at hy
      rcases Sym2.mem_iff.mp hy with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  · rw [inTetrahedron_pendantO] at hy
    subst hy
    exact le_rfl

private lemma dist_le_phi_add_one_of_inTetrahedron {n : ℕ} {v₀ w : CircumcoroneneVertex n}
    {x : SilicateVertex n} (hx : InTetrahedron w x) :
    (circumcoroneneGraph n).dist v₀ w ≤ phi v₀ x + 1 := by
  rcases x with u | e | u
  · rw [inTetrahedron_si] at hx
    subst hx
    exact Nat.le_succ _
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      simp only [phi, SimpleGraph.edgeDist_mk]
      rw [inTetrahedron_sharedO] at hx
      have hadj : (circumcoroneneGraph n).Adj a b := by simpa using hs
      have hdiff := hadj.diff_dist_adj (u := v₀)
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;> omega
  · rw [inTetrahedron_pendantO] at hx
    subst hx
    exact Nat.le_succ _

private lemma phi_adj_le {n : ℕ} (v₀ : CircumcoroneneVertex n) {x y : SilicateVertex n}
    (hadj : (silicateGraph n).Adj x y) :
    phi v₀ y ≤ phi v₀ x + 1 := by
  obtain ⟨_, w, hwx, hwy⟩ := hadj
  exact (phi_le_dist_of_inTetrahedron hwy).trans (dist_le_phi_add_one_of_inTetrahedron hwx)

private lemma phi_walk_le {n : ℕ} (v₀ : CircumcoroneneVertex n) {x y : SilicateVertex n}
    (w : (silicateGraph n).Walk x y) :
    phi v₀ y ≤ phi v₀ x + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := phi_adj_le v₀ hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma phi_eq_zero_of_adj_pendantO {n : ℕ}
    {v : {p : CircumcoroneneVertex n // IsOuterCorner p}} {x : SilicateVertex n}
    (hadj : (silicateGraph n).Adj (.pendantO v) x) :
    phi v.1 x = 0 := by
  obtain ⟨_, w, hwv, hwx⟩ := hadj
  rw [inTetrahedron_pendantO] at hwv
  rw [← hwv] at hwx
  have hle := phi_le_dist_of_inTetrahedron (v₀ := v.1) hwx
  rw [SimpleGraph.dist_self] at hle
  omega

private lemma phi_add_one_le_dist {n : ℕ} (hn : 1 ≤ n)
    (v : {p : CircumcoroneneVertex n // IsOuterCorner p}) (y : SilicateVertex n)
    (hne : y ≠ .pendantO v) :
    phi v.1 y + 1 ≤ (silicateGraph n).dist (.pendantO v) y := by
  obtain ⟨w, hw⟩ := (connected_silicateGraph hn (.pendantO v) y).exists_walk_length_eq_dist
  rw [← hw]
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ x _ hadj w' =>
    have h0 := phi_eq_zero_of_adj_pendantO hadj
    have hle := phi_walk_le v.1 w'
    simp only [SimpleGraph.Walk.length_cons]
    omega

/-- Shortest-path distance in `silicateGraph n` from a pendant oxygen vertex `.pendantO v` to a
silicon vertex `.si u` equals `(circumcoroneneGraph n).dist v.1 u + 1`. -/
theorem dist_pendantO_si {n : ℕ} (hn : 1 ≤ n)
    (v : {p : CircumcoroneneVertex n // IsOuterCorner p}) (u : CircumcoroneneVertex n) :
    (silicateGraph n).dist (.pendantO v) (.si u) = (circumcoroneneGraph n).dist v.1 u + 1 := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (connected_circumcoroneneGraph hn v.1 u).exists_walk_length_eq_dist
    obtain ⟨w, hw⟩ := exists_walk_of_inTetrahedron q
      (z₁ := .pendantO v) (z₂ := .si u) rfl rfl
    exact (SimpleGraph.dist_le w).trans (hq ▸ hw)
  · exact phi_add_one_le_dist hn v (.si u) (fun h ↦ nomatch h)

/-- Shortest-path distance in `silicateGraph n` between two distinct pendant oxygen vertices
`.pendantO v` and `.pendantO u` equals `(circumcoroneneGraph n).dist v.1 u.1 + 1`. -/
theorem dist_pendantO_pendantO_of_ne {n : ℕ} (hn : 1 ≤ n)
    {v u : {p : CircumcoroneneVertex n // IsOuterCorner p}} (hne : v ≠ u) :
    (silicateGraph n).dist (.pendantO v) (.pendantO u) =
      (circumcoroneneGraph n).dist v.1 u.1 + 1 := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := (connected_circumcoroneneGraph hn v.1 u.1).exists_walk_length_eq_dist
    obtain ⟨w, hw⟩ := exists_walk_of_inTetrahedron q
      (z₁ := .pendantO v) (z₂ := .pendantO u) rfl rfl
    exact (SimpleGraph.dist_le w).trans (hq ▸ hw)
  · exact phi_add_one_le_dist hn v (.pendantO u) (fun h ↦ hne (SilicateVertex.pendantO.inj h).symm)

/-- Shortest-path distance in `silicateGraph n` from a pendant oxygen vertex `.pendantO v` to a
shared oxygen vertex `.sharedO e` equals `(circumcoroneneGraph n).edgeDist v.1 e.1 + 1`. -/
theorem dist_pendantO_sharedO {n : ℕ} (hn : 1 ≤ n)
    (v : {p : CircumcoroneneVertex n // IsOuterCorner p})
    (e : (circumcoroneneGraph n).edgeSet) :
    (silicateGraph n).dist (.pendantO v) (.sharedO e) =
      (circumcoroneneGraph n).edgeDist v.1 e.1 + 1 := by
  apply le_antisymm
  · rcases e with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.edgeDist_mk]
      rcases le_total ((circumcoroneneGraph n).dist v.1 a)
          ((circumcoroneneGraph n).dist v.1 b) with hle | hle
      · rw [min_eq_left hle]
        obtain ⟨q, hq⟩ := (connected_circumcoroneneGraph hn v.1 a).exists_walk_length_eq_dist
        obtain ⟨w, hw⟩ := exists_walk_of_inTetrahedron q
          (z₁ := .pendantO v) (z₂ := .sharedO ⟨s(a, b), hs⟩) rfl (by simp)
        exact (SimpleGraph.dist_le w).trans (hq ▸ hw)
      · rw [min_eq_right hle]
        obtain ⟨q, hq⟩ := (connected_circumcoroneneGraph hn v.1 b).exists_walk_length_eq_dist
        obtain ⟨w, hw⟩ := exists_walk_of_inTetrahedron q
          (z₁ := .pendantO v) (z₂ := .sharedO ⟨s(a, b), hs⟩) rfl (by simp)
        exact (SimpleGraph.dist_le w).trans (hq ▸ hw)
  · exact phi_add_one_le_dist hn v (.sharedO e) (fun h ↦ nomatch h)

end ConnectedAndDist

/-! ### 3. Boundary Resolving Set of Silicate Networks -/

section MetricGenerator

/-- The boundary set `silicateOuterSet n` of `silicateGraph n`, consisting of all pendant oxygen
vertices. -/
def silicateOuterSet (n : ℕ) : Set (SilicateVertex n) :=
  Set.range SilicateVertex.pendantO

/-- Definitional expansion of `silicateOuterSet`. -/
theorem silicateOuterSet_def (n : ℕ) :
    silicateOuterSet n = Set.range SilicateVertex.pendantO :=
  rfl

/-- Membership characterization for `silicateOuterSet`. -/
@[simp, grind =]
theorem mem_silicateOuterSet (n : ℕ) (x : SilicateVertex n) :
    x ∈ silicateOuterSet n ↔ ∃ v, SilicateVertex.pendantO v = x :=
  Iff.rfl

private lemma ncard_silicateOuterSet {n : ℕ} (hn : 1 ≤ n) :
    (silicateOuterSet n).ncard = 6 * n := by
  have hinj : Function.Injective (SilicateVertex.pendantO (n := n)) :=
    fun _ _ h ↦ SilicateVertex.pendantO.inj h
  rw [silicateOuterSet_def, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact card_filter_isOuterCorner hn

/-- For `1 ≤ n`, the set `silicateOuterSet n` of pendant oxygen vertices is a metric generator
of `silicateGraph n`. -/
theorem isMetricGenerator_silicateOuterSet {n : ℕ} (hn : 1 ≤ n) :
    (silicateGraph n).IsMetricGenerator (silicateOuterSet n) := by
  rw [(connected_silicateGraph hn).isMetricGenerator_iff_dist]
  have hM := ((connected_circumcoroneneGraph hn).isMetricGenerator_iff_dist _).mp
    (isMetricGenerator_outerCornerSet hn)
  have hE := ((connected_circumcoroneneGraph hn).isEdgeMetricGenerator_iff_dist _).mp
    (isEdgeMetricGenerator_outerCornerSet hn)
  intro x y hxy
  rcases x with u₁ | e₁ | v₁ <;> rcases y with u₂ | e₂ | v₂
  · obtain ⟨v, hv, hdiff⟩ := hM (fun h ↦ hxy (congrArg SilicateVertex.si h))
    refine ⟨.pendantO ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
    rw [dist_pendantO_si hn, dist_pendantO_si hn]
    dsimp only
    omega
  · obtain ⟨v, hv, hdiff⟩ := exists_dist_ne_edgeDist_outerCornerSet hn u₁ e₂
    refine ⟨.pendantO ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
    rw [dist_pendantO_si hn, dist_pendantO_sharedO hn]
    dsimp only
    omega
  · refine ⟨.pendantO v₂, ⟨v₂, rfl⟩, ?_⟩
    rw [SimpleGraph.dist_self]
    exact ((connected_silicateGraph hn).pos_dist_of_ne hxy.symm).ne.symm
  · obtain ⟨v, hv, hdiff⟩ := exists_dist_ne_edgeDist_outerCornerSet hn u₂ e₁
    refine ⟨.pendantO ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
    rw [dist_pendantO_sharedO hn, dist_pendantO_si hn]
    dsimp only
    omega
  · obtain ⟨v, hv, hdiff⟩ := hE (fun h ↦ hxy (congrArg SilicateVertex.sharedO h))
    refine ⟨.pendantO ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_⟩
    rw [dist_pendantO_sharedO hn, dist_pendantO_sharedO hn]
    dsimp only
    omega
  · refine ⟨.pendantO v₂, ⟨v₂, rfl⟩, ?_⟩
    rw [SimpleGraph.dist_self]
    exact ((connected_silicateGraph hn).pos_dist_of_ne hxy.symm).ne.symm
  · refine ⟨.pendantO v₁, ⟨v₁, rfl⟩, ?_⟩
    rw [SimpleGraph.dist_self]
    exact ((connected_silicateGraph hn).pos_dist_of_ne hxy).ne
  · refine ⟨.pendantO v₁, ⟨v₁, rfl⟩, ?_⟩
    rw [SimpleGraph.dist_self]
    exact ((connected_silicateGraph hn).pos_dist_of_ne hxy).ne
  · refine ⟨.pendantO v₁, ⟨v₁, rfl⟩, ?_⟩
    rw [SimpleGraph.dist_self]
    exact ((connected_silicateGraph hn).pos_dist_of_ne hxy).ne

end MetricGenerator

/-! ### 4. Complete Twin Classification of Silicate Networks -/

section TwinClassification

/-- For every outer degree-2 corner `v` of $H_n$, the silicon vertex `.si v.1` and pendant
oxygen vertex `.pendantO v` are true twins in `silicateGraph n`. -/
theorem isTrueTwin_si_pendantO {n : ℕ}
    (v : {p : CircumcoroneneVertex n // IsOuterCorner p}) :
    (silicateGraph n).IsTrueTwin (.si v.1) (.pendantO v) := by
  refine ⟨(fun h ↦ nomatch h), Set.ext fun w ↦ ?_⟩
  rw [SimpleGraph.mem_closedNeighborSet, SimpleGraph.mem_closedNeighborSet]
  by_cases h1 : w = .si v.1
  · subst h1
    simp only [true_or, true_iff]
    exact Or.inr ⟨(fun h ↦ nomatch h), v.1, rfl, rfl⟩
  · by_cases h2 : w = .pendantO v
    · subst h2
      simp only [true_or, iff_true]
      exact Or.inr ⟨(fun h ↦ nomatch h), v.1, rfl, rfl⟩
    · simp only [h1, h2, false_or, silicateGraph_adj, inTetrahedron_si, inTetrahedron_pendantO]
      exact and_congr
        ((iff_true_intro (Ne.symm h1)).trans (iff_true_intro (Ne.symm h2)).symm) Iff.rfl

private lemma exists_adj_ne_of_two_le_degree {n : ℕ} (hn : 1 ≤ n)
    (u z : CircumcoroneneVertex n) :
    ∃ w : CircumcoroneneVertex n, (circumcoroneneGraph n).Adj u w ∧ w ≠ z := by
  have hdeg : 2 ≤ ((circumcoroneneGraph n).neighborFinset u).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact two_le_degree_circumcoroneneGraph hn u
  by_contra hnot
  push Not at hnot
  have hsub : (circumcoroneneGraph n).neighborFinset u ⊆ {z} := fun w hw ↦
    Finset.mem_singleton.mpr (hnot w ((SimpleGraph.mem_neighborFinset _ _ _).mp hw))
  have hcard := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton z)
  omega

private lemma not_isTwin_of_centers_ne {n : ℕ} (hn : 1 ≤ n) {x y : SilicateVertex n}
    {u₁ u₂ : CircumcoroneneVertex n} (hne : u₁ ≠ u₂)
    (hx : ∀ w, InTetrahedron w x ↔ u₁ = w)
    (hy : ∀ w, InTetrahedron w y ↔ u₂ = w) :
    ¬ (silicateGraph n).IsTwin x y := by
  intro ht
  obtain ⟨w, hadj, hw2⟩ := exists_adj_ne_of_two_le_degree hn u₁ u₂
  let e : (circumcoroneneGraph n).edgeSet := ⟨s(u₁, w), hadj⟩
  have hzx : SilicateVertex.sharedO e ≠ x := by
    rintro rfl
    exact hadj.ne ((hx w).mp (by simp [e]))
  have hzy : SilicateVertex.sharedO e ≠ y := by
    rintro rfl
    exact hw2 ((hy w).mp (by simp [e])).symm
  have hadj_x : (silicateGraph n).Adj x (.sharedO e) :=
    ⟨hzx.symm, u₁, (hx u₁).mpr rfl, by simp [e]⟩
  have hadj_y : (silicateGraph n).Adj y (.sharedO e) :=
    ((SimpleGraph.isTwin_iff_forall_adj_of_ne _ x y).mp ht).2 (.sharedO e) hzx hzy |>.mp hadj_x
  obtain ⟨_, z, hzy', hze⟩ := hadj_y
  rw [hy z] at hzy'
  subst hzy'
  simp only [inTetrahedron_sharedO, e, Sym2.mem_iff] at hze
  rcases hze with h1 | h2
  · exact hne h1.symm
  · exact hw2 h2.symm

private lemma not_isTwin_sharedO_of_unique {n : ℕ} (e : (circumcoroneneGraph n).edgeSet)
    {y : SilicateVertex n} {u₀ : CircumcoroneneVertex n}
    (hy : ∀ w, InTetrahedron w y ↔ u₀ = w) :
    ¬ (silicateGraph n).IsTwin (.sharedO e) y := by
  intro ht
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    have hadj : (circumcoroneneGraph n).Adj a b := by simpa using hs
    have hab : a ≠ b := hadj.ne
    obtain ⟨c, hce, hcu⟩ : ∃ c : CircumcoroneneVertex n, c ∈ s(a, b) ∧ c ≠ u₀ := by
      by_cases hau : a = u₀
      · exact ⟨b, by simp, hau ▸ hab.symm⟩
      · exact ⟨a, by simp, hau⟩
    have hzx : SilicateVertex.si c ≠ .sharedO ⟨s(a, b), hs⟩ := fun h ↦ nomatch h
    have hzy : SilicateVertex.si c ≠ y := by
      rintro rfl
      exact hcu ((hy c).mp (by simp)).symm
    have hadj_x : (silicateGraph n).Adj (.sharedO ⟨s(a, b), hs⟩) (.si c) :=
      ⟨hzx.symm, c, by simp [hce], by simp⟩
    have hadj_y : (silicateGraph n).Adj y (.si c) :=
      ((SimpleGraph.isTwin_iff_forall_adj_of_ne _ (.sharedO ⟨s(a, b), hs⟩) y).mp ht).2
        (.si c) hzx hzy |>.mp hadj_x
    obtain ⟨_, z, hzy', hzc⟩ := hadj_y
    rw [inTetrahedron_si] at hzc
    rw [← hzc] at hzy'
    exact hcu ((hy c).mp hzy').symm

private lemma not_isTwin_sharedO_sharedO {n : ℕ}
    {e₁ e₂ : (circumcoroneneGraph n).edgeSet} (hne : e₁ ≠ e₂) :
    ¬ (silicateGraph n).IsTwin (.sharedO e₁) (.sharedO e₂) := by
  intro ht
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.ind with
  | _ a b =>
    induction s₂ using Sym2.ind with
    | _ c d =>
      have hadj : (circumcoroneneGraph n).Adj a b := by simpa using hs₁
      have hab : a ≠ b := hadj.ne
      obtain ⟨w, hw1, hw2⟩ : ∃ w : CircumcoroneneVertex n, w ∈ s(a, b) ∧ w ∉ s(c, d) := by
        by_contra hnot
        push Not at hnot
        have ha := Sym2.mem_iff.mp (hnot a (by simp))
        have hb := Sym2.mem_iff.mp (hnot b (by simp))
        apply hne
        apply Subtype.ext
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
      have hzx : SilicateVertex.si w ≠ SilicateVertex.sharedO ⟨s(a, b), hs₁⟩ :=
        fun h ↦ nomatch h
      have hzy : SilicateVertex.si w ≠ SilicateVertex.sharedO ⟨s(c, d), hs₂⟩ :=
        fun h ↦ nomatch h
      have hadj_x : (silicateGraph n).Adj (.sharedO ⟨s(a, b), hs₁⟩) (.si w) :=
        ⟨hzx.symm, w, by simp [hw1], by simp⟩
      have hadj_y : (silicateGraph n).Adj (.sharedO ⟨s(c, d), hs₂⟩) (.si w) :=
        ((SimpleGraph.isTwin_iff_forall_adj_of_ne _
          (SilicateVertex.sharedO ⟨s(a, b), hs₁⟩)
          (SilicateVertex.sharedO ⟨s(c, d), hs₂⟩)).mp ht).2
          (SilicateVertex.si w) hzx hzy |>.mp hadj_x
      obtain ⟨_, z, hzw1, hzw2⟩ := hadj_y
      rw [inTetrahedron_si] at hzw2
      rw [← hzw2] at hzw1
      exact hw2 hzw1

/-- Complete twin characterization in `silicateGraph n` for `1 ≤ n`: any two twin vertices are
the silicon vertex and pendant oxygen vertex of a common outer degree-2 corner of $H_n$. -/
theorem exists_outerCorner_of_isTwin {n : ℕ} (hn : 1 ≤ n) {x y : SilicateVertex n}
    (ht : (silicateGraph n).IsTwin x y) :
    ∃ v : {p : CircumcoroneneVertex n // IsOuterCorner p},
      (x = .si v.1 ∧ y = .pendantO v) ∨ (x = .pendantO v ∧ y = .si v.1) := by
  have hne : x ≠ y := ht.ne
  rcases x with u₁ | e₁ | v₁ <;> rcases y with u₂ | e₂ | v₂
  · exact absurd ht (not_isTwin_of_centers_ne hn (fun h ↦ hne (congrArg SilicateVertex.si h))
      (fun w ↦ inTetrahedron_si w u₁) (fun w ↦ inTetrahedron_si w u₂))
  · exact absurd ht.symm (not_isTwin_sharedO_of_unique e₂ (fun w ↦ inTetrahedron_si w u₁))
  · by_cases huv : u₁ = v₂.1
    · refine ⟨⟨u₁, huv ▸ v₂.2⟩, Or.inl ⟨rfl, ?_⟩⟩
      congr 1
      exact Subtype.ext huv.symm
    · exact absurd ht (not_isTwin_of_centers_ne hn huv
        (fun w ↦ inTetrahedron_si w u₁) (fun w ↦ inTetrahedron_pendantO w v₂))
  · exact absurd ht (not_isTwin_sharedO_of_unique e₁ (fun w ↦ inTetrahedron_si w u₂))
  · exact absurd ht (not_isTwin_sharedO_sharedO (fun h ↦ hne (congrArg SilicateVertex.sharedO h)))
  · exact absurd ht (not_isTwin_sharedO_of_unique e₁ (fun w ↦ inTetrahedron_pendantO w v₂))
  · by_cases huv : u₂ = v₁.1
    · refine ⟨⟨u₂, huv ▸ v₁.2⟩, Or.inr ⟨?_, rfl⟩⟩
      congr 1
      exact Subtype.ext huv.symm
    · exact absurd ht (not_isTwin_of_centers_ne hn (Ne.symm huv)
        (fun w ↦ inTetrahedron_pendantO w v₁) (fun w ↦ inTetrahedron_si w u₂))
  · exact absurd ht.symm (not_isTwin_sharedO_of_unique e₂ (fun w ↦ inTetrahedron_pendantO w v₁))
  · exact absurd ht (not_isTwin_of_centers_ne hn
      (fun h ↦ hne (congrArg SilicateVertex.pendantO (Subtype.ext h)))
      (fun w ↦ inTetrahedron_pendantO w v₁) (fun w ↦ inTetrahedron_pendantO w v₂))

private lemma twinClass_pendantO_eq {n : ℕ} (hn : 1 ≤ n)
    (v : {p : CircumcoroneneVertex n // IsOuterCorner p}) :
    {w : SilicateVertex n | (silicateGraph n).twinSetoid.r (.pendantO v) w} =
      {.si v.1, .pendantO v} := by
  ext w
  simp only [SimpleGraph.twinSetoid_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ht)
    · exact Or.inr rfl
    · obtain ⟨u, ⟨h1, _⟩ | ⟨h1, rfl⟩⟩ := exists_outerCorner_of_isTwin hn ht
      · exact absurd h1 (fun h ↦ nomatch h)
      · obtain rfl : v = u := SilicateVertex.pendantO.inj h1
        exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inr (isTrueTwin_si_pendantO v).symm)
    · exact Or.inl rfl

private lemma twinSets_silicateGraph {n : ℕ} (hn : 1 ≤ n) :
    (silicateGraph n).twinSets =
      Set.range (fun v : {p : CircumcoroneneVertex n // IsOuterCorner p} ↦
        ({.si v.1, .pendantO v} : Set (SilicateVertex n))) := by
  ext C
  simp only [SimpleGraph.mem_twinSets, SimpleGraph.isTwinSet_def, SimpleGraph.isTwinVertex_def,
    Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨y, ht⟩, rfl⟩
    obtain ⟨v, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := exists_outerCorner_of_isTwin hn ht
    · refine ⟨v, ?_⟩
      rw [← twinClass_pendantO_eq hn v]
      ext w
      simp only [Set.mem_ofPred_eq]
      have hr : (silicateGraph n).twinSetoid.r (.pendantO v) (.si v.1) :=
        Or.inr (Or.inr (isTrueTwin_si_pendantO v).symm)
      have hr' : (silicateGraph n).twinSetoid.r (.si v.1) (.pendantO v) :=
        Or.inr (Or.inr (isTrueTwin_si_pendantO v))
      exact ⟨fun h ↦ (silicateGraph n).twinSetoid.iseqv.trans hr' h,
        fun h ↦ (silicateGraph n).twinSetoid.iseqv.trans hr h⟩
    · exact ⟨v, (twinClass_pendantO_eq hn v).symm⟩
  · rintro ⟨v, rfl⟩
    exact ⟨.pendantO v, ⟨.si v.1, Or.inr (isTrueTwin_si_pendantO v).symm⟩,
      (twinClass_pendantO_eq hn v).symm⟩

private lemma pair_si_pendantO_injective (n : ℕ) :
    Function.Injective (fun v : {p : CircumcoroneneVertex n // IsOuterCorner p} ↦
      ({.si v.1, .pendantO v} : Set (SilicateVertex n))) := by
  intro v₁ v₂ heq
  dsimp only at heq
  have hmem : SilicateVertex.pendantO v₁ ∈ ({.si v₂.1, .pendantO v₂} : Set (SilicateVertex n)) := by
    rw [← heq]
    simp
  rcases Set.mem_insert_iff.mp hmem with h1 | h2
  · exact absurd h1 (fun h ↦ nomatch h)
  · exact SilicateVertex.pendantO.inj (Set.mem_singleton_iff.mp h2)

/-- For `1 ≤ n`, `silicateGraph n` has `6 * n` twin sets. -/
theorem ncard_twinSets_silicateGraph {n : ℕ} (hn : 1 ≤ n) :
    (silicateGraph n).twinSets.ncard = 6 * n := by
  rw [twinSets_silicateGraph hn, Set.ncard_range_of_injective (pair_si_pendantO_injective n),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_filter_isOuterCorner hn

/-- For `1 ≤ n`, every twin set of `silicateGraph n` has cardinality `2`. -/
theorem ncard_eq_two_of_mem_twinSets_silicateGraph {n : ℕ} (hn : 1 ≤ n)
    {C : Set (SilicateVertex n)} (hC : C ∈ (silicateGraph n).twinSets) :
    C.ncard = 2 := by
  rw [twinSets_silicateGraph hn, Set.mem_range] at hC
  obtain ⟨v, rfl⟩ := hC
  exact Set.ncard_pair (fun h ↦ nomatch h)

private lemma twinVertices_silicateGraph {n : ℕ} (hn : 1 ≤ n) :
    (silicateGraph n).twinVertices =
      Set.range (fun v : {p : CircumcoroneneVertex n // IsOuterCorner p} ↦
        SilicateVertex.si v.1) ∪
      Set.range (SilicateVertex.pendantO (n := n)) := by
  ext x
  simp only [SimpleGraph.mem_twinVertices, SimpleGraph.isTwinVertex_def, Set.mem_union,
    Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ht⟩
    obtain ⟨v, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := exists_outerCorner_of_isTwin hn ht
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨v, rfl⟩
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨.pendantO v, Or.inr (isTrueTwin_si_pendantO v)⟩
    · exact ⟨.si v.1, Or.inr (isTrueTwin_si_pendantO v).symm⟩

private lemma ncard_twinVertices_silicateGraph {n : ℕ} (hn : 1 ≤ n) :
    (silicateGraph n).twinVertices.ncard = 12 * n := by
  rw [twinVertices_silicateGraph hn]
  have hdisj : Disjoint
      (Set.range (fun v : {p : CircumcoroneneVertex n // IsOuterCorner p} ↦
        SilicateVertex.si v.1))
      (Set.range (SilicateVertex.pendantO (n := n))) := by
    rw [Set.disjoint_left]
    rintro x ⟨v₁, rfl⟩ ⟨v₂, h⟩
    exact nomatch h
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  have hinj1 : Function.Injective
      (fun v : {p : CircumcoroneneVertex n // IsOuterCorner p} ↦ SilicateVertex.si v.1) :=
    fun _ _ h ↦ Subtype.ext (SilicateVertex.si.inj h)
  have hinj2 : Function.Injective (SilicateVertex.pendantO (n := n)) :=
    fun _ _ h ↦ SilicateVertex.pendantO.inj h
  rw [Set.ncard_range_of_injective hinj1, Set.ncard_range_of_injective hinj2,
    Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter_isOuterCorner hn]
  omega

end TwinClassification

/-! ### 5. Metric Dimension, Fault-Tolerant Metric Dimension, and Concrete Witness -/

section Dimensions

/-- For `2 ≤ n`, the metric dimension of `silicateGraph n` equals `6 * n`. -/
theorem silicateGraph_metricDim {n : ℕ} (hn : 2 ≤ n) :
    (silicateGraph n).metricDim = 6 * n := by
  have hn1 : 1 ≤ n := by omega
  apply le_antisymm
  · let S : Finset (SilicateVertex n) := (Set.toFinite (silicateOuterSet n)).toFinset
    have hcoe : (S : Set (SilicateVertex n)) = silicateOuterSet n :=
      Set.Finite.coe_toFinset _
    have hgen : (silicateGraph n).IsMetricGenerator (S : Set (SilicateVertex n)) := by
      rw [hcoe]
      exact isMetricGenerator_silicateOuterSet hn1
    have hle := SimpleGraph.metricDim_le_of_isMetricGenerator hgen
    have hcard : S.card = 6 * n := by
      rw [← Set.ncard_coe_finset S, hcoe, ncard_silicateOuterSet hn1]
    exact hle.trans_eq hcard
  · have hsub := SimpleGraph.ncard_twinVertices_sub_ncard_twinSets_le_metricDim (silicateGraph n)
    rw [ncard_twinVertices_silicateGraph hn1, ncard_twinSets_silicateGraph hn1] at hsub
    omega

/-- For `2 ≤ n`, the fault-tolerant metric dimension of `silicateGraph n` equals `12 * n`. -/
theorem silicateGraph_faultTolerantMetricDim {n : ℕ} (hn : 2 ≤ n) :
    (silicateGraph n).faultTolerantMetricDim = 12 * n := by
  have hn1 : 1 ≤ n := by omega
  have htw := SimpleGraph.faultTolerantMetricDim_eq_two_mul_of_forall_ncard_eq_two
    (fun _ hC ↦ ncard_eq_two_of_mem_twinSets_silicateGraph hn1 hC)
    ((silicateGraph_metricDim hn).trans (ncard_twinSets_silicateGraph hn1).symm)
  rw [htw, ncard_twinSets_silicateGraph hn1]
  omega

/-- Concrete non-vacuity witness on `silicateGraph 2` ($SL(2)$), realizing connectedness,
vertex count `66`, metric dimension `12`, and fault-tolerant metric dimension `24`. -/
theorem silicateGraph_two_witness :
    (silicateGraph 2).Connected ∧
      Fintype.card (SilicateVertex 2) = 66 ∧
      (silicateGraph 2).metricDim = 12 ∧
      (silicateGraph 2).faultTolerantMetricDim = 24 :=
  ⟨connected_silicateGraph (by decide),
    (card_silicateVertex (by decide : 1 ≤ 2)).trans (by decide),
    (silicateGraph_metricDim (by decide : 2 ≤ 2)).trans (by decide),
    (silicateGraph_faultTolerantMetricDim (by decide : 2 ≤ 2)).trans (by decide)⟩

end Dimensions

end Papers.arxiv_2106_14285
