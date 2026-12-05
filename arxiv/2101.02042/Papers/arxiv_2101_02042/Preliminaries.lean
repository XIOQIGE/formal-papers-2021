module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Gabriella Szőke, "Topological full
   groups of line-like minimal group actions are amenable", arXiv:2101.02042,
   https://arxiv.org/abs/2101.02042. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure
public import PaperLib.GroupTheory.Amenable.ExtensiveAmenability
public import PaperLib.GroupTheory.Amenable.InnerAmenable
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz
public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import PaperLib.Probability.RandomWalk.InfiniteGraphRecurrence
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.GroupTheory.Finiteness

/-!
# Preliminaries for Topological Full Groups of Line-Like Minimal Actions

Formalization of Section 2 (`Preliminaries`) and the opening of Section 3.1 of Szőke,
*"Topological full groups of line-like minimal group actions are amenable"*
(`arXiv:2101.02042v1`), under standard Lean axioms:

- **Schreier graphs, balls, neighborhoods, and word lengths** (§2.2): connectivity of orbit
  Schreier graphs (`schreierOrbitConnected`), graph neighborhoods (`graphNbhd`) built from
  `SimpleGraph.graphBall`, group subset neighborhoods (`setSmulPoint`, `setSmulSet`), and the
  coincidence between Schreier graph balls/neighborhoods and symmetric-unit word-power
  neighborhoods (`graphBall_leftSchreier_eq_symmUnit_pow`, `graphBall_leftSchreier_eq_pow_of_symm`).
- **Quasi-isometry and generating-set invariance** (§2.1, §3.1): `IntQuasiIsometry` matching
  Definition 3.1, equivalence with `Metric.IsQuasiIsometry`
  (`isQuasiIsometry_iff_intQuasiIsometry`, `intQuasiIsometry_iff_isQuasiIsometric`), and
  quasi-isometry across finite symmetric generating sets
  (`isQuasiIsometry_leftSchreier_of_finite_symm_gen`).
- **Extensive amenability, recurrence transfer, cocycles, and orbit restriction** (§2.3, §3.1):
  orbit-recurrence criterion (`piecewise_isExtensivelyAmenable_of_recurrent_orbits`),
  bounded-step Dirichlet-potential transfer from a global recurrent Schreier graph
  (`isExtensivelyAmenable_piecewiseSubgroup_of_isRecurrentGraph`), cocycle kernel criterion
  (`hasFoelnerSets_of_cocycle_amenable_kernel`, `amenable_of_cocycle_amenable_kernel`), and
  injective orbit restriction `epsOrbitHom` of the topological full group.
-/

public section

noncomputable section

open Set Function Filter
open scoped Pointwise

namespace Papers.arxiv_2101_02042

/-! ### 1. Schreier Graphs, Balls, Neighborhoods, and Word Length -/

section GraphBalls

variable {V : Type*} (Γ : SimpleGraph V)

/-- If $\Gamma$ is connected and $\mathrm{dist}_\Gamma(x, y) \le n$, there is a walk from $x$
to $y$ of length at most $n$. -/
theorem exists_walk_of_dist_le {Γ : SimpleGraph V} (hconn : Γ.Connected) {x y : V} {n : ℕ}
    (hdist : Γ.dist x y ≤ n) : ∃ w : Γ.Walk x y, w.length ≤ n :=
  let ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist x y; ⟨w, hw ▸ hdist⟩

/-- Symmetry of combinatorial graph-ball membership (`SimpleGraph.graphBall`). -/
theorem mem_graphBall_comm {Γ : SimpleGraph V} {v w : V} {r : ℕ} :
    w ∈ Γ.graphBall v r ↔ v ∈ Γ.graphBall w r :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩,
   fun ⟨p, hp⟩ ↦ ⟨p.reverse, by simpa using hp⟩⟩

/-- In a connected simple graph, combinatorial ball membership coincides with the graph-distance
bound $\mathrm{dist}(v, w) \le r$. -/
theorem mem_graphBall_iff_dist_le_of_connected {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {v w : V} {r : ℕ} : w ∈ Γ.graphBall v r ↔ Γ.dist v w ≤ r :=
  ⟨fun ⟨p, hp⟩ ↦ (SimpleGraph.dist_le p).trans hp, exists_walk_of_dist_le hconn⟩

/-- The $n$-neighborhood $\Gamma_n(W) = \bigcup_{p \in W} B_n(p)$ of a vertex subset $W \subseteq V$
in a simple graph $\Gamma$, defined combinatorially via walks of length at most $n$. -/
def graphNbhd (n : ℕ) (W : Set V) : Set V := ⋃ p ∈ W, Γ.graphBall p n

/-- Definitional unfolding of `graphNbhd`. -/
theorem graphNbhd_def (n : ℕ) (W : Set V) :
    graphNbhd Γ n W = ⋃ p ∈ W, Γ.graphBall p n := by rfl

/-- Membership characterization for `graphNbhd`. -/
@[simp, grind =]
theorem mem_graphNbhd_iff {Γ : SimpleGraph V} {n : ℕ} {W : Set V} {q : V} :
    q ∈ graphNbhd Γ n W ↔ ∃ p ∈ W, q ∈ Γ.graphBall p n := by
  simp [graphNbhd]

/-- In a connected simple graph, membership in `graphNbhd Γ n W` coincides with
$\exists p \in W,\, \mathrm{dist}(p, q) \le n$. -/
theorem mem_graphNbhd_iff_dist_le_of_connected {Γ : SimpleGraph V} (hconn : Γ.Connected)
    {n : ℕ} {W : Set V} {q : V} :
    q ∈ graphNbhd Γ n W ↔ ∃ p ∈ W, Γ.dist p q ≤ n := by
  simp only [mem_graphNbhd_iff, mem_graphBall_iff_dist_le_of_connected hconn]

/-- Expressing `graphNbhd Γ n W` as the union of `Γ.graphBall p n` over `p ∈ W`. -/
theorem graphNbhd_eq_biUnion_graphBall (n : ℕ) (W : Set V) :
    graphNbhd Γ n W = ⋃ p ∈ W, Γ.graphBall p n := by rfl

/-- Every set is contained in its $n$-neighborhood. -/
theorem subset_graphNbhd (n : ℕ) (W : Set V) : W ⊆ graphNbhd Γ n W :=
  fun p hp ↦ mem_graphNbhd_iff.mpr ⟨p, hp, SimpleGraph.self_mem_graphBall Γ p n⟩

/-- In a locally finite simple graph, the $n$-neighborhood of a finite set is finite. -/
theorem finite_graphNbhd {Γ : SimpleGraph V} [Γ.LocallyFinite]
    (n : ℕ) {W : Set V} (hW : W.Finite) : (graphNbhd Γ n W).Finite := by
  rw [graphNbhd_eq_biUnion_graphBall]
  exact hW.biUnion fun p _ ↦ SimpleGraph.finite_graphBall Γ p n

end GraphBalls

section SmulAndSchreier

/-- For any generating set $S \subseteq G$ (`Subgroup.closure S = ⊤`), the left Schreier graph
of $G$ on any orbit `MulAction.orbit G x₀` is connected. -/
theorem schreierOrbitConnected {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (x₀ : X) :
    (SimpleGraph.leftSchreier G (X := MulAction.orbit G x₀) S).Connected := by
  have _ : Nonempty (MulAction.orbit G x₀) := ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
  exact SimpleGraph.connected_leftSchreier G hGen

/-- The $D$-neighborhood $D \cdot p = \{d \cdot p \mid d \in D\}$ of a point $p \in V$ under a
monoid action $G \curvearrowright V$. -/
def setSmulPoint {G V : Type*} [Monoid G] [MulAction G V] (D : Set G) (p : V) : Set V :=
  (· • p) '' D

/-- Definitional unfolding of `setSmulPoint`. -/
theorem setSmulPoint_def {G V : Type*} [Monoid G] [MulAction G V] (D : Set G) (p : V) :
    setSmulPoint D p = (· • p) '' D := by rfl

/-- Membership characterization for `setSmulPoint`. -/
@[simp, grind =]
theorem mem_setSmulPoint_iff {G V : Type*} [Monoid G] [MulAction G V] {D : Set G} {p q : V} :
    q ∈ setSmulPoint D p ↔ ∃ d ∈ D, d • p = q := by rfl

/-- The $D$-neighborhood $D \cdot W = \bigcup_{q \in W} D \cdot q$ of a subset $W \subseteq V$
under a monoid action $G \curvearrowright V$. -/
def setSmulSet {G V : Type*} [Monoid G] [MulAction G V] (D : Set G) (W : Set V) : Set V :=
  ⋃ q ∈ W, (· • q) '' D

/-- Definitional unfolding of `setSmulSet`. -/
theorem setSmulSet_def {G V : Type*} [Monoid G] [MulAction G V] (D : Set G) (W : Set V) :
    setSmulSet D W = ⋃ q ∈ W, (· • q) '' D := by rfl

/-- Membership characterization for `setSmulSet`. -/
@[simp, grind =]
theorem mem_setSmulSet_iff {G V : Type*} [Monoid G] [MulAction G V]
    {D : Set G} {W : Set V} {r : V} :
    r ∈ setSmulSet D W ↔ ∃ q ∈ W, ∃ d ∈ D, d • q = r := by simp [setSmulSet_def]

/-- Expressing `setSmulSet D W` as the union of `setSmulPoint D q` over `q ∈ W`. -/
theorem setSmulSet_eq_biUnion_setSmulPoint {G V : Type*} [Monoid G] [MulAction G V]
    (D : Set G) (W : Set V) : setSmulSet D W = ⋃ q ∈ W, setSmulPoint D q := by rfl

/-- Inserting the identity element into $S$ does not change the simple left Schreier graph. -/
theorem leftSchreier_insert_one {G X : Type*} [Group G] [MulAction G X] (S : Set G) :
    SimpleGraph.leftSchreier G (X := X) (insert 1 S) = SimpleGraph.leftSchreier G S := by
  ext x y
  simp only [SimpleGraph.leftSchreier_adj, Set.mem_insert_iff]
  refine and_congr_right fun hne ↦ ⟨?_, fun ⟨s, hs, h⟩ ↦ ⟨s, Or.inr hs, h⟩⟩
  rintro ⟨s, rfl | hs, h | h⟩
  · exact absurd (by simpa using h.symm) hne
  · exact absurd (by simpa using h) hne
  · exact ⟨s, hs, Or.inl h⟩
  · exact ⟨s, hs, Or.inr h⟩

private lemma exists_walk_smul_le_of_isWordOver {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} {w : List G} {g : G} (hw : Monoid.IsWordOver (Group.symmUnit S) w g) (x : X) :
    ∃ p : (SimpleGraph.leftSchreier G (X := X) S).Walk x (g • x), p.length ≤ w.length := by
  induction w generalizing g with
  | nil =>
    have hg : g = 1 := hw.2.symm
    subst hg; rw [one_smul]; exact ⟨SimpleGraph.Walk.nil, by simp⟩
  | cons s w' ih =>
    have hs : s ∈ Group.symmUnit S := hw.1 s List.mem_cons_self
    obtain ⟨p', hp'⟩ := ih ⟨fun a ha ↦ hw.1 a (List.mem_cons_of_mem s ha), rfl⟩
    rw [← hw.2, List.prod_cons, mul_smul]
    by_cases heq : w'.prod • x = s • (w'.prod • x)
    · rw [← heq]; exact ⟨p', hp'.trans (Nat.le_succ _)⟩
    · have hadj : (SimpleGraph.leftSchreier G (X := X) S).Adj
          (w'.prod • x) (s • (w'.prod • x)) := by
        rw [SimpleGraph.leftSchreier_adj]
        refine ⟨heq, ?_⟩
        rcases Group.mem_symmUnit_iff.mp hs with hsS | hsInv | rfl
        · exact ⟨s, hsS, Or.inl rfl⟩
        · exact ⟨s⁻¹, hsInv, Or.inr (inv_smul_smul s _).symm⟩
        · exact absurd (one_smul G (w'.prod • x)).symm heq
      exact ⟨p'.concat hadj, by simpa using Nat.succ_le_succ hp'⟩

/-- In the left Schreier graph $\mathrm{Sch}(G, X, S)$ of a generating set $S$, the graph
distance between $x$ and $g \cdot x$ is bounded by the group word length $|g|_S$. -/
theorem dist_smul_le_wordLength {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    (hGen : Subgroup.closure S = ⊤) (x : X) (g : G) :
    (SimpleGraph.leftSchreier G (X := X) S).dist x (g • x) ≤ Group.wordLength S g := by
  obtain ⟨w, hw, hlen⟩ :=
    Monoid.mem_pow_iff_exists_isWordOver.mp (Group.mem_symmUnit_pow_wordLength hGen g)
  obtain ⟨p, hp⟩ := exists_walk_smul_le_of_isWordOver (X := X) hw x
  exact (SimpleGraph.dist_le p).trans (hp.trans_eq hlen)

private lemma exists_mem_symmUnit_pow_of_walk {G X : Type*} [Group G] [MulAction G X] {S : Set G}
    {p q : X} (w : (SimpleGraph.leftSchreier G (X := X) S).Walk p q) :
    ∃ g ∈ Group.symmUnit S ^ w.length, g • p = q := by
  induction w with
  | nil => exact ⟨1, by simp, one_smul G _⟩
  | @cons x y z hadj w' ih =>
    obtain ⟨g', hg', hgz⟩ := ih
    rw [SimpleGraph.leftSchreier_adj] at hadj
    obtain ⟨_, s, hsS, rfl | hx⟩ := hadj
    · refine ⟨g' * s, ?_, by rw [mul_smul, hgz]⟩
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      exact Set.mul_mem_mul hg' (Group.subset_symmUnit S hsS)
    · refine ⟨g' * s⁻¹, ?_, by rw [mul_smul, hx, inv_smul_smul, hgz]⟩
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      exact Set.mul_mem_mul hg' (Group.inv_mem_symmUnit_of_mem (Group.subset_symmUnit S hsS))

/-- In the left Schreier graph of a transitive action with generating set $S$, the $n$-ball
around $p$ equals `setSmulPoint (Group.symmUnit S ^ n) p`. -/
theorem graphBall_leftSchreier_eq_symmUnit_pow {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] {S : Set G} (hGen : Subgroup.closure S = ⊤) (n : ℕ) (p : X) :
    (SimpleGraph.leftSchreier G (X := X) S).graphBall p n =
      setSmulPoint (Group.symmUnit S ^ n) p := by
  have _ : Nonempty X := ⟨p⟩
  have hconn := SimpleGraph.connected_leftSchreier G (X := X) hGen
  ext q
  simp only [mem_graphBall_iff_dist_le_of_connected hconn, mem_setSmulPoint_iff]
  constructor
  · intro hq
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist p q
    obtain ⟨g, hg, hgp⟩ := exists_mem_symmUnit_pow_of_walk w
    exact ⟨g, Group.symmUnit_pow_mono (hw ▸ hq) hg, hgp⟩
  · rintro ⟨g, hg, rfl⟩
    exact (dist_smul_le_wordLength hGen p g).trans (Group.wordLength_le_of_mem_symmUnit_pow hg)

private lemma symmUnit_eq_self {G : Type*} [Group G] {S : Set G}
    (hSymm : S⁻¹ = S) (hOne : (1 : G) ∈ S) : Group.symmUnit S = S := by
  ext g
  simp only [Group.mem_symmUnit_iff]
  refine ⟨?_, Or.inl⟩
  rintro (hg | hginv | rfl)
  · exact hg
  · rw [← inv_inv g]; exact hSymm ▸ Set.inv_mem_inv.mpr hginv
  · exact hOne

/-- When $S$ is symmetric ($S^{-1} = S$), contains $1$, and generates $G$, the $n$-ball around $p$
in the left Schreier graph equals $S^n \cdot p$. Both $S^{-1} = S$ and $1 \in S$ are necessary
because `SimpleGraph.leftSchreier` symmetrizes edges automatically. -/
theorem graphBall_leftSchreier_eq_pow_of_symm {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] {S : Set G} (hSymm : S⁻¹ = S) (hOne : (1 : G) ∈ S)
    (hGen : Subgroup.closure S = ⊤) (n : ℕ) (p : X) :
    (SimpleGraph.leftSchreier G (X := X) S).graphBall p n = setSmulPoint (S ^ n) p := by
  rw [graphBall_leftSchreier_eq_symmUnit_pow hGen n p, symmUnit_eq_self hSymm hOne]

/-- In the left Schreier graph of a transitive action with generating set $S$, the
$n$-neighborhood of $W$ equals `setSmulSet (Group.symmUnit S ^ n) W`. -/
theorem graphNbhd_leftSchreier_eq_symmUnit_pow {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] {S : Set G} (hGen : Subgroup.closure S = ⊤)
    (n : ℕ) (W : Set X) :
    graphNbhd (SimpleGraph.leftSchreier G (X := X) S) n W =
      setSmulSet (Group.symmUnit S ^ n) W := by
  rw [graphNbhd_eq_biUnion_graphBall, setSmulSet_eq_biUnion_setSmulPoint]
  exact Set.iUnion₂_congr fun p _ ↦ graphBall_leftSchreier_eq_symmUnit_pow hGen n p

/-- When $S$ is symmetric ($S^{-1} = S$), contains $1$, and generates $G$, the $n$-neighborhood of
$W$ in the left Schreier graph equals $S^n \cdot W$. -/
theorem graphNbhd_leftSchreier_eq_pow_of_symm {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] {S : Set G} (hSymm : S⁻¹ = S) (hOne : (1 : G) ∈ S)
    (hGen : Subgroup.closure S = ⊤) (n : ℕ) (W : Set X) :
    graphNbhd (SimpleGraph.leftSchreier G (X := X) S) n W = setSmulSet (S ^ n) W := by
  rw [graphNbhd_leftSchreier_eq_symmUnit_pow hGen n W, symmUnit_eq_self hSymm hOne]

end SmulAndSchreier

/-! ### 2. Quasi-Isometries and Generating-Set Invariance -/

section QuasiIsometrySection

section IntQI

variable {X : Type*} {Γ : SimpleGraph X} {α β γ : ℝ} {f : X → ℤ}

/-- Definition 3.1 (`def:qi`) of a quasi-isometry $f : X \to \mathbb{Z}$ from a simple graph
$\Gamma$ to $\mathbb{Z}$ with constants $\alpha \ge 1$ and $\beta, \gamma \ge 0$. -/
def IntQuasiIsometry (Γ : SimpleGraph X) (α β γ : ℝ) (f : X → ℤ) : Prop :=
  1 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
    (∀ x y : X,
      α⁻¹ * (Γ.dist x y : ℝ) - β ≤ |(f x : ℝ) - f y| ∧
        |(f x : ℝ) - f y| ≤ α * (Γ.dist x y : ℝ) + β) ∧
    ∀ n : ℤ, ∃ x : X, |(f x : ℝ) - n| ≤ γ

/-- Definitional unfolding of `IntQuasiIsometry`. -/
theorem intQuasiIsometry_def (Γ : SimpleGraph X) (α β γ : ℝ) (f : X → ℤ) :
    IntQuasiIsometry Γ α β γ f =
      (1 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        (∀ x y : X,
          α⁻¹ * (Γ.dist x y : ℝ) - β ≤ |(f x : ℝ) - f y| ∧
            |(f x : ℝ) - f y| ≤ α * (Γ.dist x y : ℝ) + β) ∧
        ∀ n : ℤ, ∃ x : X, |(f x : ℝ) - n| ≤ γ) := by rfl

/-- Logical characterization of `IntQuasiIsometry`. -/
@[simp, grind =]
theorem intQuasiIsometry_iff :
    IntQuasiIsometry Γ α β γ f ↔
      1 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
        (∀ x y : X,
          α⁻¹ * (Γ.dist x y : ℝ) - β ≤ |(f x : ℝ) - f y| ∧
            |(f x : ℝ) - f y| ≤ α * (Γ.dist x y : ℝ) + β) ∧
        ∀ n : ℤ, ∃ x : X, |(f x : ℝ) - n| ≤ γ := by rfl

/-- Multiplicative constant bound $1 \le \alpha$ for `IntQuasiIsometry`. -/
theorem IntQuasiIsometry.one_le (hf : IntQuasiIsometry Γ α β γ f) : 1 ≤ α := hf.1

/-- Nonnegativity $0 \le \beta$ for `IntQuasiIsometry`. -/
theorem IntQuasiIsometry.nonneg_beta (hf : IntQuasiIsometry Γ α β γ f) : 0 ≤ β := hf.2.1

/-- Nonnegativity $0 \le \gamma$ for `IntQuasiIsometry`. -/
theorem IntQuasiIsometry.nonneg_gamma (hf : IntQuasiIsometry Γ α β γ f) : 0 ≤ γ := hf.2.2.1

/-- Coarse lower bound $\alpha^{-1}\,\mathrm{dist}(x, y) - \beta \le |f(x) - f(y)|$ for
`IntQuasiIsometry`. -/
theorem IntQuasiIsometry.le_abs_sub (hf : IntQuasiIsometry Γ α β γ f) (x y : X) :
    α⁻¹ * (Γ.dist x y : ℝ) - β ≤ |(f x : ℝ) - f y| := (hf.2.2.2.1 x y).1

/-- Coarse upper bound $|f(x) - f(y)| \le \alpha\,\mathrm{dist}(x, y) + \beta$ for
`IntQuasiIsometry`. -/
theorem IntQuasiIsometry.abs_sub_le (hf : IntQuasiIsometry Γ α β γ f) (x y : X) :
    |(f x : ℝ) - f y| ≤ α * (Γ.dist x y : ℝ) + β := (hf.2.2.2.1 x y).2

/-- Quasi-density in $\mathbb{Z}$ for `IntQuasiIsometry`. -/
theorem IntQuasiIsometry.quasiDense (hf : IntQuasiIsometry Γ α β γ f) (n : ℤ) :
    ∃ x : X, |(f x : ℝ) - n| ≤ γ := hf.2.2.2.2 n

/-- Every `IntQuasiIsometry Γ α β γ f` induces a `Metric.IsQuasiIsometry α (max β γ)` on
`Γ.WithGraphDist → ℤ`. -/
theorem IntQuasiIsometry.to_isQuasiIsometry (hf : IntQuasiIsometry Γ α β γ f)
    [Fact Γ.Connected] :
    Metric.IsQuasiIsometry α (max β γ) (fun x : Γ.WithGraphDist ↦ f x.toVert) := by
  refine Metric.isQuasiIsometry_iff.mpr
    ⟨Metric.isQuasiIsometricEmbedding_iff.mpr ⟨hf.one_le, le_max_of_le_left hf.nonneg_beta,
      fun x y ↦ ?_⟩, fun n ↦ ?_⟩
  · simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, Int.dist_eq]
    have h1 := hf.le_abs_sub x.toVert y.toVert
    have h2 := hf.abs_sub_le x.toVert y.toVert
    exact ⟨by linarith [le_max_left β γ], by linarith [le_max_left β γ]⟩
  · obtain ⟨x, hx⟩ := hf.quasiDense n
    exact ⟨SimpleGraph.WithGraphDist.ofVert x,
      by simpa [Int.dist_eq] using hx.trans (le_max_right β γ)⟩

/-- Direct conversion from `IntQuasiIsometry` to `Metric.IsQuasiIsometric Γ.WithGraphDist ℤ`. -/
theorem IntQuasiIsometry.isQuasiIsometric (hf : IntQuasiIsometry Γ α β γ f) [Fact Γ.Connected] :
    Metric.IsQuasiIsometric Γ.WithGraphDist ℤ := hf.to_isQuasiIsometry.isQuasiIsometric

end IntQI

/-- Characterization of `Metric.IsQuasiIsometry L C` on `Γ.WithGraphDist → ℤ` in terms of
`IntQuasiIsometry`. -/
theorem isQuasiIsometry_iff_intQuasiIsometry {X : Type*} (Γ : SimpleGraph X) [Fact Γ.Connected]
    {L C : ℝ} {f : X → ℤ} :
    Metric.IsQuasiIsometry L C (fun x : Γ.WithGraphDist ↦ f x.toVert) ↔
      IntQuasiIsometry Γ L C C f := by
  simp only [Metric.isQuasiIsometry_iff, Metric.isQuasiIsometricEmbedding_iff,
    SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, Int.dist_eq, intQuasiIsometry_iff]
  constructor
  · rintro ⟨⟨hL, hC, hdist⟩, hsurj⟩
    refine ⟨hL, hC, hC, fun x y ↦ hdist (.ofVert x) (.ofVert y), fun n ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj n; exact ⟨x.toVert, hx⟩
  · rintro ⟨hL, hC, -, hdist, hsurj⟩
    refine ⟨⟨hL, hC, fun x y ↦ hdist x.toVert y.toVert⟩, fun n ↦ ?_⟩
    obtain ⟨x, hx⟩ := hsurj n; exact ⟨SimpleGraph.WithGraphDist.ofVert x, hx⟩

/-- Equivalence between `IntQuasiIsometry` and `Metric.IsQuasiIsometric Γ.WithGraphDist ℤ`. -/
theorem intQuasiIsometry_iff_isQuasiIsometric {X : Type*} (Γ : SimpleGraph X) [Fact Γ.Connected] :
    (∃ (α β γ : ℝ) (f : X → ℤ), IntQuasiIsometry Γ α β γ f) ↔
      Metric.IsQuasiIsometric Γ.WithGraphDist ℤ := by
  constructor
  · rintro ⟨α, β, γ, f, hf⟩; exact hf.to_isQuasiIsometry.isQuasiIsometric
  · rintro ⟨L, C, g, hg⟩
    exact ⟨L, C, C, fun x ↦ g (SimpleGraph.WithGraphDist.ofVert x),
      (isQuasiIsometry_iff_intQuasiIsometry Γ).mp (by simpa using hg)⟩

private lemma dist_leftSchreier_le_mul_of_finite_symm_gen {G X : Type*} [Group G] [MulAction G X]
    {S₁ S₂ : Set G} (hS₁_fin : S₁.Finite) (hS₁_symm : S₁⁻¹ = S₁)
    (hS₂_gen : Subgroup.closure S₂ = ⊤)
    (hconn₁ : (SimpleGraph.leftSchreier G (X := X) S₁).Connected)
    (hconn₂ : (SimpleGraph.leftSchreier G (X := X) S₂).Connected) (x y : X) :
    (SimpleGraph.leftSchreier G (X := X) S₂).dist x y ≤
      max 1 (hS₁_fin.toFinset.sup (Group.wordLength S₂)) *
        (SimpleGraph.leftSchreier G (X := X) S₁).dist x y := by
  classical
  let Γ₁ := SimpleGraph.leftSchreier G (X := X) S₁
  let Γ₂ := SimpleGraph.leftSchreier G (X := X) S₂
  let k : ℕ := max 1 (hS₁_fin.toFinset.sup (Group.wordLength S₂))
  have hwalk : ∀ {a b : X} (w : Γ₁.Walk a b), Γ₂.dist a b ≤ k * w.length := by
    intro a b w
    induction w with
    | nil => simp
    | @cons u v z hadj w' ih =>
      rw [SimpleGraph.leftSchreier_adj_of_symm G hS₁_symm] at hadj
      obtain ⟨_, s, hsS₁, rfl⟩ := hadj
      have huv : Γ₂.dist u (s • u) ≤ k := (dist_smul_le_wordLength hS₂_gen u s).trans
        ((Finset.le_sup (f := Group.wordLength S₂) (hS₁_fin.mem_toFinset.mpr hsS₁)).trans
          (le_max_right _ _))
      calc
        Γ₂.dist u z ≤ Γ₂.dist u (s • u) + Γ₂.dist (s • u) z := hconn₂.dist_triangle
        _ ≤ k + k * w'.length := Nat.add_le_add huv ih
        _ = k * (w'.length + 1) := by ring
  obtain ⟨w, hw⟩ := hconn₁.exists_walk_length_eq_dist x y
  exact (hwalk w).trans_eq (by rw [hw])

/-- Changing between finite symmetric generating sets $S_1, S_2$ of $G$ gives a bi-Lipschitz
quasi-isometry via the vertex identity map on the corresponding left Schreier graphs. -/
theorem isQuasiIsometry_leftSchreier_of_finite_symm_gen {G X : Type*} [Group G] [MulAction G X]
    {S₁ S₂ : Set G} (hS₁_fin : S₁.Finite) (hS₁_symm : S₁⁻¹ = S₁)
    (hS₁_gen : Subgroup.closure S₁ = ⊤) (hS₂_fin : S₂.Finite) (hS₂_symm : S₂⁻¹ = S₂)
    (hS₂_gen : Subgroup.closure S₂ = ⊤)
    [hconn₁ : Fact (SimpleGraph.leftSchreier G (X := X) S₁).Connected]
    [hconn₂ : Fact (SimpleGraph.leftSchreier G (X := X) S₂).Connected] :
    ∃ L : ℝ, Metric.IsQuasiIsometry L 0
      (fun x : (SimpleGraph.leftSchreier G (X := X) S₁).WithGraphDist ↦
        SimpleGraph.WithGraphDist.ofVert
          (Γ := SimpleGraph.leftSchreier G (X := X) S₂) x.toVert) := by
  classical
  let k₁₂ : ℕ := max 1 (hS₁_fin.toFinset.sup (Group.wordLength S₂))
  let k₂₁ : ℕ := max 1 (hS₂_fin.toFinset.sup (Group.wordLength S₁))
  let L : ℝ := ((max k₁₂ k₂₁ : ℕ) : ℝ)
  have hL1 : 1 ≤ L := Nat.one_le_cast.mpr ((le_max_left 1 _).trans (le_max_left k₁₂ k₂₁))
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  refine ⟨L, Metric.isQuasiIsometry_iff.mpr
    ⟨Metric.isQuasiIsometricEmbedding_iff.mpr ⟨hL1, le_rfl, fun x y ↦ ?_⟩, fun y ↦ ?_⟩⟩
  · simp only [SimpleGraph.dist_withGraphDist, SimpleGraph.realDist_def, sub_zero, add_zero]
    have h12Nat := dist_leftSchreier_le_mul_of_finite_symm_gen hS₁_fin hS₁_symm hS₂_gen
      hconn₁.out hconn₂.out x.toVert y.toVert
    have h21Nat := dist_leftSchreier_le_mul_of_finite_symm_gen hS₂_fin hS₂_symm hS₁_gen
      hconn₂.out hconn₁.out x.toVert y.toVert
    have h12 : ((SimpleGraph.leftSchreier G (X := X) S₂).dist x.toVert y.toVert : ℝ) ≤
        L * ((SimpleGraph.leftSchreier G (X := X) S₁).dist x.toVert y.toVert : ℝ) := by
      simpa only [L, Nat.cast_mul] using
        (Nat.cast_le (α := ℝ)).mpr (h12Nat.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
    have h21 : ((SimpleGraph.leftSchreier G (X := X) S₁).dist x.toVert y.toVert : ℝ) ≤
        L * ((SimpleGraph.leftSchreier G (X := X) S₂).dist x.toVert y.toVert : ℝ) := by
      simpa only [L, Nat.cast_mul] using
        (Nat.cast_le (α := ℝ)).mpr (h21Nat.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
    refine ⟨?_, h12⟩
    calc
      L⁻¹ * ((SimpleGraph.leftSchreier G (X := X) S₁).dist x.toVert y.toVert : ℝ)
          ≤ L⁻¹ * (L *
              ((SimpleGraph.leftSchreier G (X := X) S₂).dist x.toVert y.toVert : ℝ)) :=
            mul_le_mul_of_nonneg_left h21 (inv_nonneg.mpr hLpos.le)
      _ = ((SimpleGraph.leftSchreier G (X := X) S₂).dist x.toVert y.toVert : ℝ) := by
            rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul]
  · exact ⟨SimpleGraph.WithGraphDist.ofVert y.toVert, by simp⟩

/-- Two left Schreier graphs of the same group action with respect to finite symmetric generating
sets are quasi-isometric. -/
theorem isQuasiIsometric_leftSchreier_of_finite_symm_gen {G X : Type*} [Group G] [MulAction G X]
    {S₁ S₂ : Set G} (hS₁_fin : S₁.Finite) (hS₁_symm : S₁⁻¹ = S₁)
    (hS₁_gen : Subgroup.closure S₁ = ⊤) (hS₂_fin : S₂.Finite) (hS₂_symm : S₂⁻¹ = S₂)
    (hS₂_gen : Subgroup.closure S₂ = ⊤)
    [Fact (SimpleGraph.leftSchreier G (X := X) S₁).Connected]
    [Fact (SimpleGraph.leftSchreier G (X := X) S₂).Connected] :
    Metric.IsQuasiIsometric
      (SimpleGraph.leftSchreier G (X := X) S₁).WithGraphDist
      (SimpleGraph.leftSchreier G (X := X) S₂).WithGraphDist :=
  (isQuasiIsometry_leftSchreier_of_finite_symm_gen (X := X)
    hS₁_fin hS₁_symm hS₁_gen hS₂_fin hS₂_symm hS₂_gen).choose_spec.isQuasiIsometric

end QuasiIsometrySection

/-! ### 3. Extensive Amenability, Recurrence Transfer, and Orbit Restriction -/

section ExtensiveAmenabilitySection

/-- **Proposition 2.4 (`prop:recurrent_orbits`)**: if for every finite symmetric subset
$T \subseteq G$ and every $x \in X$ the orbit Schreier graph of $\langle T \rangle$ on
$\langle T \rangle \cdot x$ is recurrent, then the piecewise group
$\mathrm{PW}(G \curvearrowright X)$ acts extensively amenably on $X$. -/
theorem piecewise_isExtensivelyAmenable_of_recurrent_orbits (G X : Type*) [Group G]
    [MulAction G X]
    (hrec : ∀ (T : Set G), T.Finite → T⁻¹ = T → ∀ x : X,
      (SimpleGraph.leftSchreier (Subgroup.closure T)
        (X := MulAction.orbit (Subgroup.closure T) x) (Subtype.val ⁻¹' T)).IsRecurrentGraph) :
    MulAction.IsExtensivelyAmenable (MulAction.piecewiseSubgroup G X) X :=
  MulAction.isExtensivelyAmenable_piecewiseSubgroup_of_effectiveConductanceInf_eq_zero
    G X fun T hFin hSymm x a ↦ (SimpleGraph.isRecurrentGraph_iff.mp (hrec T hFin hSymm x)).2 a

/-- **Proposition 2.4 (`Group.FG` form)**: if for every finitely generated subgroup $H \le G$,
finite symmetric generating set $T \subseteq H$, and $H$-orbit $H \cdot x \subseteq X$, the
Schreier graph of $H \curvearrowright H \cdot x$ is recurrent, then
$\mathrm{PW}(G \curvearrowright X) \curvearrowright X$ is extensively amenable. -/
theorem piecewise_isExtensivelyAmenable_of_fg_recurrent_orbits (G X : Type*) [Group G]
    [MulAction G X]
    (hrec : ∀ (H : Subgroup G), Group.FG H →
      ∀ (T : Set H), T.Finite → T⁻¹ = T → Subgroup.closure T = ⊤ → ∀ x : X,
        (SimpleGraph.leftSchreier H (X := MulAction.orbit H x) T).IsRecurrentGraph) :
    MulAction.IsExtensivelyAmenable (MulAction.piecewiseSubgroup G X) X := by
  refine piecewise_isExtensivelyAmenable_of_recurrent_orbits G X fun T hFin hSymm x ↦ ?_
  have hT'_fin : (Subtype.val ⁻¹' T : Set (Subgroup.closure T)).Finite :=
    hFin.preimage Subtype.val_injective.injOn
  have hFG : Group.FG (Subgroup.closure T) :=
    Group.fg_iff.mpr ⟨Subtype.val ⁻¹' T, SimpleGraph.closure_preimage_val_eq_top T, hT'_fin⟩
  have hT'_symm : (Subtype.val ⁻¹' T : Set (Subgroup.closure T))⁻¹ = Subtype.val ⁻¹' T := by
    ext ⟨g, hg⟩
    simp only [Set.mem_inv, Set.mem_preimage, Subgroup.coe_inv]
    refine ⟨fun hginv ↦ ?_, fun hgT ↦ hSymm ▸ Set.inv_mem_inv.mpr hgT⟩
    rw [← inv_inv g]; exact hSymm ▸ Set.inv_mem_inv.mpr hginv
  exact hrec (Subgroup.closure T) hFG (Subtype.val ⁻¹' T) hT'_fin hT'_symm
    (SimpleGraph.closure_preimage_val_eq_top T) x

private lemma exists_isWordOver_of_symm_closure_eq_top {G : Type*} [Group G] {S : Set G}
    (hSymm : ∀ s ∈ S, s⁻¹ ∈ S) (hGen : Subgroup.closure S = ⊤) (g : G) :
    ∃ w : List G, Monoid.IsWordOver S w g := by
  refine Subgroup.closure_induction
    (p := fun x _ ↦ ∃ w : List G, Monoid.IsWordOver S w x)
    (fun s hs ↦ ⟨[s], Monoid.IsWordOver.singleton hs⟩) ⟨[], Monoid.IsWordOver.nil S⟩
    (fun _ _ _ _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₁ ++ w₂, hw₁.append hw₂⟩)
    (fun _ _ ⟨w, hw⟩ ↦ ⟨w.reverse.map Inv.inv, fun x hx ↦ ?_, ?_⟩)
    (hGen ▸ Subgroup.mem_top g)
  · rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
    exact hSymm a (hw.1 a (List.mem_reverse.mp ha))
  · rw [List.map_reverse, ← List.prod_inv_reverse, hw.2]

private lemma finite_support_shift_sq {G X : Type*} [Group G] [MulAction G X]
    {f : X → ℝ} (hf : (Function.support f).Finite) (g : G) :
    (Function.support fun x : X ↦ (f x - f (g • x)) ^ 2).Finite := by
  refine (hf.union (hf.preimage (MulAction.injective g).injOn)).subset fun x hx ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Function.mem_support, ne_eq, Set.mem_preimage, not_or, not_not]
    at hnot
  exact hx (by simp [hnot.1, hnot.2])

private lemma finsum_shift_sq_of_mem_le {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) {s : G} (hs : s ∈ S)
    {f : X → ℝ} (hf_fin : (Function.support f).Finite) :
    ∑ᶠ x : X, (f x - f (s • x)) ^ 2 ≤
      2 * ProbabilityTheory.infNetworkEnergy
        (SimpleGraph.leftSchreier G (X := X) S).unitConductance f := by
  classical
  let Γ := SimpleGraph.leftSchreier G (X := X) S
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hFin
  let M : Finset X := hf_fin.toFinset
  let T : Finset X :=
    M ∪ M.image (s • ·) ∪ M.image (s⁻¹ • ·) ∪ M.biUnion fun x ↦ Γ.neighborFinset x
  have hsupp_sub : Function.support (fun x : X ↦ (f x - f (s • x)) ^ 2) ⊆ (T : Set X) := by
    intro x hx
    rw [Function.mem_support, ne_eq, sq_eq_zero_iff, sub_eq_zero] at hx
    by_cases hfx : f x = 0
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s • x, hf_fin.mem_toFinset.mpr fun h ↦ hx (hfx.trans h.symm),
          inv_smul_smul s x⟩)))
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr hfx))))
  have hf_sub : Function.support f ⊆ (T : Set X) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr hx))))
  have hnb : ∀ x ∈ Function.support f, Function.support (Γ.unitConductance x) ⊆ (T : Set X) :=
    fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hf_fin.mem_toFinset.mpr hx, (Γ.mem_neighborFinset x y).mpr
        (Classical.byContradiction fun hn ↦
          (Function.mem_support.mp hy) (SimpleGraph.unitConductance_of_not_adj hn))⟩))
  have hpt : ∀ x ∈ T, (f x - f (s • x)) ^ 2 ≤
      ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 := by
    intro x _
    by_cases hfx : f x = f (s • x)
    · rw [hfx, sub_self, zero_pow two_ne_zero]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
    · have hadj : Γ.Adj x (s • x) :=
        (SimpleGraph.leftSchreier_adj G).mpr ⟨fun h ↦ hfx (congrArg f h), s, hs, Or.inl rfl⟩
      have hsxT : s • x ∈ T := by
        by_cases hfx0 : f x = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (hf_fin.mem_toFinset.mpr fun h ↦ hfx (hfx0.trans h.symm))))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (hf_fin.mem_toFinset.mpr hfx0))))
      simpa [SimpleGraph.unitConductance_of_adj hadj] using Finset.single_le_sum
        (f := fun y ↦ (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2)
        (fun _ _ ↦ mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)) hsxT
  rw [finsum_eq_sum_of_support_subset _ hsupp_sub,
    ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset
      (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier G hFin) hf_sub hnb]
  calc
    ∑ x ∈ T, (f x - f (s • x)) ^ 2
        ≤ ∑ x ∈ T, ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2 :=
          Finset.sum_le_sum hpt
    _ = 2 * ((1 / 2 : ℝ) * ∑ x ∈ T, ∑ y ∈ T, (Γ.unitConductance x y : ℝ) * (f x - f y) ^ 2) :=
          by ring

private lemma finsum_shift_sq_word_le {G X : Type*} [Group G] [MulAction G X]
    {S : Set G} (hFin : S.Finite) {w : List G} (hw : ∀ s ∈ w, s ∈ S)
    {f : X → ℝ} (hf_fin : (Function.support f).Finite) :
    ∑ᶠ x : X, (f x - f (w.prod • x)) ^ 2 ≤
      (w.length : ℝ) ^ 2 * (2 * ProbabilityTheory.infNetworkEnergy
        (SimpleGraph.leftSchreier G (X := X) S).unitConductance f) := by
  classical
  let E2 : ℝ := 2 * ProbabilityTheory.infNetworkEnergy
    (SimpleGraph.leftSchreier G (X := X) S).unitConductance f
  change ∑ᶠ x : X, (f x - f (w.prod • x)) ^ 2 ≤ (w.length : ℝ) ^ 2 * E2
  induction w with
  | nil => simp
  | cons s w' ih =>
    have hs : s ∈ S := hw s List.mem_cons_self
    have hih := ih fun a ha ↦ hw a (List.mem_cons_of_mem s ha)
    have h1 : ∑ᶠ x : X, (f x - f (s • x)) ^ 2 ≤ E2 := finsum_shift_sq_of_mem_le hFin hs hf_fin
    cases w' with
    | nil => simpa using h1
    | cons s' w'' =>
      let g : G := (s' :: w'').prod
      let k : ℕ := (s' :: w'').length
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by simp [k])
      let φc : X → ℝ := fun x ↦ (f x - f ((s * g) • x)) ^ 2
      let φa : X → ℝ := fun x ↦ (f x - f (g • x)) ^ 2
      let φb : X → ℝ := fun x ↦ (f (g • x) - f (s • (g • x))) ^ 2
      have hsupp_b : (Function.support φb).Finite :=
        (finite_support_shift_sq hf_fin s).preimage (MulAction.toPerm g).injective.injOn
      let U : Finset X := (finite_support_shift_sq hf_fin (s * g)).toFinset ∪
        (finite_support_shift_sq hf_fin g).toFinset ∪ hsupp_b.toFinset
      have hU_c : Function.support φc ⊆ (U : Set X) := fun x hx ↦ Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_left _
          ((finite_support_shift_sq hf_fin (s * g)).mem_toFinset.mpr hx)))
      have hU_a : Function.support φa ⊆ (U : Set X) := fun x hx ↦ Finset.mem_coe.mpr
        (Finset.mem_union_left _ (Finset.mem_union_right _
          ((finite_support_shift_sq hf_fin g).mem_toFinset.mpr hx)))
      have hU_b : Function.support φb ⊆ (U : Set X) := fun x hx ↦
        Finset.mem_coe.mpr (Finset.mem_union_right _ (hsupp_b.mem_toFinset.mpr hx))
      have hb_eq : ∑ᶠ x : X, φb x = ∑ᶠ u : X, (f u - f (s • u)) ^ 2 :=
        finsum_comp_equiv (MulAction.toPerm g : Equiv.Perm X) (f := fun u ↦ (f u - f (s • u)) ^ 2)
      have hsum_step : (k : ℝ) * ∑ᶠ x : X, φc x ≤
          ((k : ℝ) + 1) * ((∑ᶠ x : X, φa x) + (k : ℝ) * ∑ᶠ u : X, (f u - f (s • u)) ^ 2) := by
        rw [finsum_eq_sum_of_support_subset _ hU_c, finsum_eq_sum_of_support_subset _ hU_a,
          ← hb_eq, finsum_eq_sum_of_support_subset _ hU_b, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        dsimp only [φc, φa, φb]; rw [mul_smul]
        nlinarith [sq_nonneg ((f x - f (g • x)) - (k : ℝ) * (f (g • x) - f (s • (g • x))))]
      have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
      have hbound : (k : ℝ) * ∑ᶠ x : X, φc x ≤ (k : ℝ) * (((k : ℝ) + 1) ^ 2 * E2) := by
        calc
          (k : ℝ) * ∑ᶠ x : X, φc x
              ≤ ((k : ℝ) + 1) * ((∑ᶠ x : X, φa x) +
                  (k : ℝ) * ∑ᶠ u : X, (f u - f (s • u)) ^ 2) := hsum_step
          _ ≤ ((k : ℝ) + 1) * ((k : ℝ) ^ 2 * E2 + (k : ℝ) * E2) := by gcongr
          _ = (k : ℝ) * (((k : ℝ) + 1) ^ 2 * E2) := by ring
      simpa [φc, g, k, List.length_cons, Nat.cast_add, Nat.cast_one] using
        le_of_mul_le_mul_left hbound hk_pos

private lemma infNetworkEnergy_leftSchreier_le_sum_shifts {G X : Type*} [Group G] [MulAction G X]
    {T : Set G} (hT_fin : T.Finite) (hT_symm : T⁻¹ = T)
    {f : X → ℝ} (hf_fin : (Function.support f).Finite) :
    ProbabilityTheory.infNetworkEnergy (SimpleGraph.leftSchreier G (X := X) T).unitConductance f ≤
      (1 / 2 : ℝ) * ∑ t ∈ hT_fin.toFinset, ∑ᶠ x : X, (f x - f (t • x)) ^ 2 := by
  classical
  let ΓT := SimpleGraph.leftSchreier G (X := X) T
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G hT_fin
  let Tfin : Finset G := hT_fin.toFinset
  let M : Finset X := hf_fin.toFinset
  let N : Finset X := M ∪ M.biUnion fun x ↦ ΓT.neighborFinset x
  have hf_sub : Function.support f ⊆ (N : Set X) := fun x hx ↦
    Finset.mem_coe.mpr (Finset.mem_union_left _ (hf_fin.mem_toFinset.mpr hx))
  have hnb : ∀ x ∈ Function.support f, Function.support (ΓT.unitConductance x) ⊆ (N : Set X) :=
    fun x hx y hy ↦ Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨x, hf_fin.mem_toFinset.mpr hx, (ΓT.mem_neighborFinset x y).mpr
        (Classical.byContradiction fun hn ↦
          (Function.mem_support.mp hy) (SimpleGraph.unitConductance_of_not_adj hn))⟩))
  have hpt : ∀ x y : X, (ΓT.unitConductance x y : ℝ) * (f x - f y) ^ 2 ≤
      ∑ t ∈ Tfin, (if y = t • x then (f x - f (t • x)) ^ 2 else 0) := by
    intro x y
    by_cases hadj : ΓT.Adj x y
    · rw [SimpleGraph.unitConductance_of_adj hadj, NNReal.coe_one, one_mul]
      rw [SimpleGraph.leftSchreier_adj_of_symm G hT_symm] at hadj
      obtain ⟨_, t, ht, rfl⟩ := hadj
      calc
        (f x - f (t • x)) ^ 2
            = if t • x = t • x then (f x - f (t • x)) ^ 2 else 0 := by simp
        _ ≤ ∑ s ∈ Tfin, (if s • x = t • x then (f x - f (t • x)) ^ 2 else 0) :=
            Finset.single_le_sum
              (f := fun s ↦ if s • x = t • x then (f x - f (t • x)) ^ 2 else 0)
              (fun s _ ↦ by split_ifs <;> positivity) (hT_fin.mem_toFinset.mpr ht)
        _ = ∑ s ∈ Tfin, (if t • x = s • x then (f x - f (s • x)) ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            split_ifs with h1 h2 h2
            · rw [h1]
            · exact absurd h1.symm h2
            · exact absurd h2.symm h1
            · rfl
    · rw [SimpleGraph.unitConductance_of_not_adj hadj, NNReal.coe_zero, zero_mul]
      exact Finset.sum_nonneg fun s _ ↦ by split_ifs <;> positivity
  have ht_le : ∀ t ∈ Tfin,
      ∑ x ∈ N, ∑ y ∈ N, (if y = t • x then (f x - f (t • x)) ^ 2 else 0) ≤
        ∑ᶠ x : X, (f x - f (t • x)) ^ 2 := fun t _ ↦ by
    calc
      ∑ x ∈ N, ∑ y ∈ N, (if y = t • x then (f x - f (t • x)) ^ 2 else 0)
          ≤ ∑ x ∈ N, (f x - f (t • x)) ^ 2 := Finset.sum_le_sum fun x _ ↦ by
            by_cases htx : t • x ∈ N
            · simp [htx]
            · simp only [Finset.sum_ite_eq', htx, ↓reduceIte]; positivity
      _ ≤ ∑ᶠ x : X, (f x - f (t • x)) ^ 2 := by
            have hfin := finite_support_shift_sq hf_fin t
            rw [finsum_eq_sum_of_support_subset (s := N ∪ hfin.toFinset) _ fun x hx ↦
              Finset.mem_coe.mpr (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hx))]
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
              fun _ _ _ ↦ sq_nonneg _
  rw [ProbabilityTheory.infNetworkEnergy_eq_half_sum_of_support_subset
    (SimpleGraph.isLocallyFiniteConductance_unitConductance_leftSchreier G hT_fin) hf_sub hnb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    ∑ x ∈ N, ∑ y ∈ N, (ΓT.unitConductance x y : ℝ) * (f x - f y) ^ 2
        ≤ ∑ x ∈ N, ∑ y ∈ N, ∑ t ∈ Tfin, (if y = t • x then (f x - f (t • x)) ^ 2 else 0) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
    _ = ∑ t ∈ Tfin, ∑ x ∈ N, ∑ y ∈ N, (if y = t • x then (f x - f (t • x)) ^ 2 else 0) := by
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ t ∈ Tfin, ∑ᶠ x : X, (f x - f (t • x)) ^ 2 := Finset.sum_le_sum ht_le

/-- **Bounded-step recurrence transfer**: if a finite symmetric generating set $S$ gives a
recurrent left Schreier graph on $X$, then $\mathrm{PW}(G \curvearrowright X)$ acts extensively
amenably on $X$. -/
theorem isExtensivelyAmenable_piecewiseSubgroup_of_isRecurrentGraph (G X : Type*) [Group G]
    [MulAction G X] (S : Finset G) (hSymm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hGen : Subgroup.closure (S : Set G) = ⊤)
    (hRec : (SimpleGraph.leftSchreier G (X := X) (S : Set G)).IsRecurrentGraph) :
    MulAction.IsExtensivelyAmenable (MulAction.piecewiseSubgroup G X) X := by
  classical
  let ΓS := SimpleGraph.leftSchreier G (X := X) (S : Set G)
  let _ := SimpleGraph.locallyFiniteLeftSchreier (X := X) G S.finite_toSet
  choose w hw using fun g : G ↦ exists_isWordOver_of_symm_closure_eq_top hSymm hGen g
  refine MulAction.isExtensivelyAmenable_piecewiseSubgroup_of_global_potentials
    G X fun T hT_fin hT_symm E δ hδ ↦ ?_
  let Tfin : Finset G := hT_fin.toFinset
  let K : ℕ := Tfin.sup fun t ↦ (w t).length
  let C : ℝ := (Tfin.card : ℝ) * (K : ℝ) ^ 2 + 1
  have hC : 0 < C := by positivity
  obtain ⟨f, hf_fin, hf_rng, hf_E, hf_en⟩ :=
    hRec.exists_finset_potential_eq_one E (div_pos hδ hC)
  let En : ℝ := ProbabilityTheory.infNetworkEnergy ΓS.unitConductance f
  have hEn_nonneg : 0 ≤ En := ProbabilityTheory.infNetworkEnergy_nonneg _ _
  refine ⟨f, hf_fin, hf_rng, hf_E, ?_⟩
  have hT_bound : ProbabilityTheory.infNetworkEnergy
      (SimpleGraph.leftSchreier G (X := X) T).unitConductance f ≤
        ((Tfin.card : ℝ) * (K : ℝ) ^ 2) * En := by
    calc
      ProbabilityTheory.infNetworkEnergy (SimpleGraph.leftSchreier G (X := X) T).unitConductance f
          ≤ (1 / 2 : ℝ) * ∑ t ∈ Tfin, ∑ᶠ x : X, (f x - f (t • x)) ^ 2 :=
            infNetworkEnergy_leftSchreier_le_sum_shifts hT_fin hT_symm hf_fin
      _ ≤ (1 / 2 : ℝ) * ∑ t ∈ Tfin, ((w t).length : ℝ) ^ 2 * (2 * En) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
          simpa [(hw t).2] using finsum_shift_sq_word_le (X := X) S.finite_toSet (hw t).1 hf_fin
      _ = (∑ t ∈ Tfin, ((w t).length : ℝ) ^ 2) * En := by rw [← Finset.sum_mul]; ring
      _ ≤ ((Tfin.card : ℝ) * (K : ℝ) ^ 2) * En := by
          refine mul_le_mul_of_nonneg_right ?_ hEn_nonneg
          calc
            ∑ t ∈ Tfin, ((w t).length : ℝ) ^ 2
                ≤ ∑ _t ∈ Tfin, (K : ℝ) ^ 2 := Finset.sum_le_sum fun t ht ↦ by
                  have hle : ((w t).length : ℝ) ≤ (K : ℝ) :=
                    (Nat.cast_le (α := ℝ)).mpr (Finset.le_sup (f := fun g ↦ (w g).length) ht)
                  nlinarith
            _ = (Tfin.card : ℝ) * (K : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ProbabilityTheory.infNetworkEnergy (SimpleGraph.leftSchreier G (X := X) T).unitConductance f
        ≤ ((Tfin.card : ℝ) * (K : ℝ) ^ 2) * En := hT_bound
    _ ≤ C * En := by gcongr; linarith
    _ < C * (δ / C) := mul_lt_mul_of_pos_left hf_en hC
    _ = δ := mul_div_cancel₀ δ hC.ne'

/-- **Proposition 2.5 (`prop:cocycle_amen_kernel`, Følner form)**: if $G \curvearrowright X$
is extensively amenable and $c : G \to \mathscr{P}_f(X)$ is a finite symmetric-difference cocycle
whose kernel has Følner sets, then $G$ has Følner sets. -/
theorem hasFoelnerSets_of_cocycle_amenable_kernel {G X : Type*} [Group G] [MulAction G X]
    (hX : MulAction.IsExtensivelyAmenable G X) {c : G → Set X}
    (hc : MulAction.IsFiniteSymmDiffCocycle c) (hker : TauCeti.HasFoelnerSets hc.kerSubgroup) :
    TauCeti.HasFoelnerSets G :=
  hX.hasFoelnerSets_of_cocycle hc hker

/-- **Proposition 2.5 (`prop:cocycle_amen_kernel`, amenability form)**: if a topological group $G$
acts extensively amenably on $X$ and admits a finite symmetric-difference cocycle whose kernel has
Følner sets, then $G$ is amenable. -/
theorem amenable_of_cocycle_amenable_kernel {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
    (hX : MulAction.IsExtensivelyAmenable G X) {c : G → Set X}
    (hc : MulAction.IsFiniteSymmDiffCocycle c) (hker : TauCeti.HasFoelnerSets hc.kerSubgroup) :
    TauCeti.Amenable G :=
  hX.amenable_of_cocycle hc hker

/-- **Proposition 2.5 with locally finite kernel**: if a topological group $G$ acts extensively
amenably on $X$ and admits a finite symmetric-difference cocycle whose kernel is locally finite,
then $G$ is amenable. -/
theorem amenable_of_cocycle_locallyFinite_kernel {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X]
    (hX : MulAction.IsExtensivelyAmenable G X) {c : G → Set X}
    (hc : MulAction.IsFiniteSymmDiffCocycle c) [TauCeti.Group.IsLocallyFinite hc.kerSubgroup] :
    TauCeti.Amenable G :=
  amenable_of_cocycle_amenable_kernel hX hc TauCeti.Group.IsLocallyFinite.hasFoelnerSets

/-- **Section 3.1 (`eps_X`)**: the canonical orbit restriction homomorphism
$\varepsilon_X : [[G \curvearrowright \Omega]] \to \mathrm{PW}(G \curvearrowright G \cdot x_0)$
from the topological full group to the piecewise group on an orbit. -/
def epsOrbitHom {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) :
    MulAction.topologicalFullGroup G Ω →*
      MulAction.piecewiseSubgroup G (MulAction.orbit G x₀) :=
  MulAction.topologicalFullGroupOrbitPiecewiseHom x₀

/-- Definitional unfolding of `epsOrbitHom`. -/
theorem epsOrbitHom_def {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) :
    epsOrbitHom (G := G) x₀ = MulAction.topologicalFullGroupOrbitPiecewiseHom x₀ := by rfl

/-- Pointwise evaluation of `epsOrbitHom`. -/
@[simp, grind =]
theorem coe_epsOrbitHom_apply {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] (x₀ : Ω) (φ : MulAction.topologicalFullGroup G Ω)
    (y : MulAction.orbit G x₀) :
    (((epsOrbitHom x₀ φ : Equiv.Perm (MulAction.orbit G x₀)) y :
      MulAction.orbit G x₀) : Ω) = (φ : Ω ≃ₜ Ω) y.1 := by rfl

/-- When $G \curvearrowright \Omega$ is minimal on a compact Hausdorff space $\Omega$, the orbit
restriction homomorphism `epsOrbitHom` is injective. -/
theorem epsOrbitHom_injective {G Ω : Type*} [Group G] [TopologicalSpace Ω] [MulAction G Ω]
    [CompactSpace Ω] [T2Space Ω] [MulAction.IsMinimal G Ω] (x₀ : Ω) :
    Function.Injective (epsOrbitHom x₀ (G := G)) :=
  MulAction.topologicalFullGroupOrbitPiecewiseHom_injective_of_isMinimal x₀

end ExtensiveAmenabilitySection

end Papers.arxiv_2101_02042

end

end
