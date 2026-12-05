module

public import PaperLib.Topology.FixedPoint.Caristi
public import Mathlib.Topology.UniformSpace.UniformEmbedding

/-!
# Variational and Metric-Graph Tool Theorems

This module formalizes Section 3 (`Tool theorems, and inward mappings`, ``) of Lech
Pasicki's preprint *Contractions, inwardness, tool theorems* (`arXiv:2104.12393v1`), specifically
the variational "tool" theorems (``, ``, ``, ``,
``), the direct equivalence between Caristi's theorem and Pasicki's first tool
theorem, and explicit counterexamples documenting the typesetting slip `v \in F(x)` in
`\eqref{co16}` and `\eqref{co20}`, the missing lower-semicontinuity hypothesis in Theorem 3.12,
and the need for uniform (rather than merely topological) metric equivalence in Theorem 3.8.

## Main declarations

- `Papers.arxiv_2104_12393.exists_fixedPt_caristi_th31`: Caristi's fixed-point theorem
  (``) for nonnegative lower semicontinuous potentials on nonempty complete metric
  spaces.
- `Papers.arxiv_2104_12393.exists_mem_tool1_th32`: Pasicki's first tool theorem (``,
  `\eqref{co13}`) for multivalued mappings $F : X \to 2^Y$ on a nonempty complete metric space
  $(X, \delta)$ with $X \subseteq Y$.
- `Papers.arxiv_2104_12393.theorem31_iff_theorem32`: direct logical equivalence between
  Theorem 3.1 (``) and Theorem 3.2 (``).
- `Papers.arxiv_2104_12393.exists_mem_tool1_infDist_th33`,
  `Papers.arxiv_2104_12393.exists_mem_tool1_infDist_isComplete_th33`: specializations of
  Theorem 3.2 to the point-to-set infimum distance potential $\varphi(x) = d(x, F(x))$
  (``).
- `Papers.arxiv_2104_12393.exists_mem_tool3_th312`: Pasicki's third tool theorem (``,
  repaired `\eqref{co20}` with $v \in F(z)$) for correspondences whose graph carries a complete
  metric (omitting completeness of $(Y, d)$ from `main.tex:777`, since completeness of $(G, \delta)$
  already suffices).
- `Papers.arxiv_2104_12393.exists_mem_tool2_th38`,
  `Papers.arxiv_2104_12393.exists_mem_tool2_th38_of_biLipschitz`: Pasicki's second tool theorem
  (``, repaired `\eqref{co16}` with $v \in F(z)$) for closed-graph correspondences
  and uniformly equivalent metrics on $X \cup F(X)$, deduced directly from Theorem 3.12 via the
  weighted graph metric $\max\{\delta(x, z), \delta(t, v)/k\}$.
- `Papers.arxiv_2104_12393.twoPointSwapSet`, `Papers.arxiv_2104_12393.twoPointSwapMap`,
  `Papers.arxiv_2104_12393.tool2_literal_counterexample`: explicit two-point counterexample
  $X = \{0, 1\} \subseteq \mathbb{R}$ with $F(0) = \{1\}$ and $F(1) = \{0\}$ showing that literal
  $v \in F(x)$ in `\eqref{co16}` and `\eqref{co20}` admits fixed-point-free correspondences.
- `Papers.arxiv_2104_12393.unitJumpMap`,
  `Papers.arxiv_2104_12393.tool3_without_lsc_counterexample`: explicit counterexample on
  $X = [0, 1] \subseteq \mathbb{R}$ showing that Theorem 3.12 (``) requires lower
  semicontinuity of $(x, t) \mapsto d(x, t)$ with respect to the complete graph metric $\delta$.
- `Papers.arxiv_2104_12393.recipShiftSet`, `Papers.arxiv_2104_12393.recipShiftMap`,
  `Papers.arxiv_2104_12393.tool2_topological_equiv_counterexample`: explicit counterexample on
  $X = [1, \infty) \subseteq \mathbb{R}$ with $F(x) = \{x + 1/x\}$ and
  $\delta(a, b) = |1/(4a) - 1/(4b)|$ showing that Theorem 3.8 (``) fails under mere
  topological equivalence of $\delta$ and $d$.

## Source correspondence

- Source: `main.tex` (`arXiv:2104.12393v1`, CC0 1.0).
- ``: `Papers.arxiv_2104_12393.exists_fixedPt_caristi_th31`.
- ``, `\eqref{co13}`: `Papers.arxiv_2104_12393.exists_mem_tool1_th32`,
  `Papers.arxiv_2104_12393.theorem31_iff_theorem32`.
- ``: `Papers.arxiv_2104_12393.exists_mem_tool1_infDist_th33`,
  `Papers.arxiv_2104_12393.exists_mem_tool1_infDist_isComplete_th33`.
- ``, `\eqref{co16}`: `Papers.arxiv_2104_12393.exists_mem_tool2_th38`,
  `Papers.arxiv_2104_12393.exists_mem_tool2_th38_of_biLipschitz`,
  `Papers.arxiv_2104_12393.tool2_literal_counterexample`,
  `Papers.arxiv_2104_12393.tool2_topological_equiv_counterexample`.
- ``, `\eqref{co20}`: `Papers.arxiv_2104_12393.exists_mem_tool3_th312`,
  `Papers.arxiv_2104_12393.tool2_literal_counterexample`,
  `Papers.arxiv_2104_12393.tool3_without_lsc_counterexample`.

## Formalization Notes

- In Theorem 3.8 (``, `\eqref{co16}`, lines 666–667) and Theorem 3.12
  (``, `\eqref{co20}`, lines 782–783) of `arXiv:2104.12393v1`, the condition on the
  second coordinate of the target pair $(z, v)$ is printed as $v \in F(x)$ rather than
  $v \in F(z)$. Both proofs immediately place $(z, v)$ in $G = \mathrm{graph}(F)$ (lines 692, 703,
  808, 813), which requires $v \in F(z)$. With literal $v \in F(x)$, both statements fail on
  $X = \{0, 1\} \subseteq \mathbb{R}$ with $F(0) = \{1\}$ and $F(1) = \{0\}$ (see
  `Papers.arxiv_2104_12393.tool2_literal_counterexample`). The repaired statements with
  $v \in F(z)$ are formalized in `Papers.arxiv_2104_12393.exists_mem_tool2_th38` and
  `Papers.arxiv_2104_12393.exists_mem_tool3_th312`.
- In Theorem 3.8 (``, `main.tex:662`), $\delta$ is stated to be topologically
  equivalent to $d$ on $S = X \cup F(X)$, under which the theorem fails: on
  $X = [1, \infty) \subseteq \mathbb{R}$ with $F(x) = \{x + 1/x\}$ and
  $\delta(a, b) = |1/(4a) - 1/(4b)|$, $\delta$ induces the Euclidean subspace topology on $S$, all
  other hypotheses including repaired `\eqref{co16}` with $k = 1$ hold, yet $F$ has no fixed point
  (see `Papers.arxiv_2104_12393.tool2_topological_equiv_counterexample`). The proof on
  `main.tex:684-685` actually requires uniform equivalence
  (`mS.toUniformSpace = instUniformSpaceSubtype`) so that Cauchy sequences for $\delta$ are Cauchy
  for $d$ and completeness of the closed graph transfers to $(G, \delta_k)$.
- In Theorem 3.12 (``, lines 775–787), $\delta$ is assumed to be an arbitrary complete
  metric on $G = \mathrm{graph}(F)$ without requiring $(x, t) \mapsto d(x, t)$ to be lower
  semicontinuous with respect to $\delta$. Without this compatibility hypothesis, the statement
  fails on $X = [0, 1] \subseteq \mathbb{R}$ with $F(x) = \{1\}$ for $x < 1$, $F(1) = \{0\}$, and
  the complete graph metric $\delta((x, t), (z, v)) = |x - z|$ (see
  `Papers.arxiv_2104_12393.tool3_without_lsc_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2104_12393

open Filter Metric Set
open scoped Topology

/-! ### Caristi's Theorem and Pasicki's First Tool Theorem (Theorems 3.1–3.3) -/

/-- Caristi's fixed-point theorem: on a nonempty complete metric space $(X, d)$, if
$\varphi : X \to [0, \infty)$ is lower semicontinuous and $g : X \to X$ satisfies
$d(x, g(x)) \le \varphi(x) - \varphi(g(x))$ for every $x \in X$, then $g$ has a fixed point. -/
theorem exists_fixedPt_caristi_th31 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {g : X → X} {φ : X → ℝ} (hφ : LowerSemicontinuous φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hg : ∀ x, dist x (g x) ≤ φ x - φ (g x)) :
    ∃ x : X, Function.IsFixedPt g x :=
  exists_fixedPt_of_dist_le_sub_of_nonneg hφ hφ_nonneg hg

/-- Pasicki's first multivalued variational tool theorem: let $(X, \delta)$ be a nonempty complete
metric space with $X \subseteq Y$, let $\varphi : X \to \mathbb{R}$ be lower semicontinuous and
bounded below, and let $F : X \to 2^Y$ satisfy that for every $x \in X \setminus F(x)$ there
exists $z \in X \setminus \{x\}$ with $\delta(x, z) \le \varphi(x) - \varphi(z)$. Then there
exists $x \in X$ with $x \in F(x)$. -/
theorem exists_mem_tool1_th32 {Y : Type*} {s : Set Y} [MetricSpace s] [CompleteSpace s]
    [Nonempty s] {F : s → Set Y} {φ : s → ℝ} (hφ : LowerSemicontinuous φ)
    (hbdd : BddBelow (Set.range φ))
    (hF : ∀ x : s, (x : Y) ∉ F x → ∃ z : s, z ≠ x ∧ dist x z ≤ φ x - φ z) :
    ∃ x : s, (x : Y) ∈ F x :=
  exists_coe_mem_of_forall_notMem_exists_ne_dist_le_sub hφ hbdd hF

/-- Direct equivalence between Caristi's fixed-point theorem and Pasicki's first multivalued
variational tool theorem: the single-valued case follows via $F(x) := \{g(x)\}$, while the
multivalued case follows by contradiction via choosing $g(x) := z$ and shifting $\varphi$ by
a lower bound. -/
theorem theorem31_iff_theorem32.{u} :
    (∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [Nonempty X] (g : X → X) (φ : X → ℝ),
      LowerSemicontinuous φ → (∀ x, 0 ≤ φ x) → (∀ x, dist x (g x) ≤ φ x - φ (g x)) →
        ∃ x : X, Function.IsFixedPt g x) ↔
    (∀ (Y : Type u) (s : Set Y) [MetricSpace s] [CompleteSpace s] [Nonempty s]
      (F : s → Set Y) (φ : s → ℝ),
      LowerSemicontinuous φ → BddBelow (Set.range φ) →
        (∀ x : s, (x : Y) ∉ F x → ∃ z : s, z ≠ x ∧ dist x z ≤ φ x - φ z) →
        ∃ x : s, (x : Y) ∈ F x) := by
  classical
  constructor
  · intro h31 Y s _ _ _ F φ hφ hbdd hF
    by_contra! hno
    choose g hg_ne hg_dist using fun x : s ↦ hF x (hno x)
    obtain ⟨B, hB⟩ := hbdd
    let ψ : s → ℝ := fun x ↦ φ x + (-B)
    have hψ_lsc : LowerSemicontinuous ψ := hφ.add continuous_const.lowerSemicontinuous
    have hψ_nonneg : ∀ x : s, 0 ≤ ψ x := fun x ↦ by
      dsimp [ψ]
      linarith [hB (mem_range_self x)]
    have hg_ψ : ∀ x : s, dist x (g x) ≤ ψ x - ψ (g x) := fun x ↦ by
      dsimp [ψ]
      linarith [hg_dist x]
    obtain ⟨x, hx⟩ := h31 s g ψ hψ_lsc hψ_nonneg hg_ψ
    exact hg_ne x hx.eq
  · intro h32 X _ _ _ g φ hφ hφ_nonneg hg
    let U : Set X := Set.univ
    have huniv_comp : CompleteSpace U := completeSpace_coe_iff_isComplete.mpr isComplete_univ
    have huniv_ne : Nonempty U := ⟨⟨Classical.arbitrary X, mem_univ _⟩⟩
    let F : U → Set X := fun x ↦ {g (x : X)}
    have hF : ∀ x : U, (x : X) ∉ F x →
        ∃ z : U, z ≠ x ∧ dist x z ≤ φ (x : X) - φ (z : X) := by
      intro x hx
      refine ⟨⟨g (x : X), mem_univ _⟩, fun hzx ↦ hx ?_, hg (x : X)⟩
      simpa [F] using (congrArg Subtype.val hzx).symm
    obtain ⟨x, hx⟩ := h32 X U F (fun x ↦ φ (x : X))
      (hφ.comp continuous_subtype_val) ⟨0, forall_mem_range.mpr fun x ↦ hφ_nonneg (x : X)⟩ hF
    exact ⟨(x : X), (mem_singleton_iff.mp hx).symm⟩

/-- Specialization of Pasicki's first variational tool theorem to the point-to-set infimum
distance potential $\varphi(x) = d(x, F(x))$ on a subset $s \subseteq Y$ carrying an arbitrary
complete metric $\delta$. -/
theorem exists_mem_tool1_infDist_th33 {Y : Type*} [PseudoMetricSpace Y] {s : Set Y}
    [hne : Nonempty s] (ms : MetricSpace s) (hcomp : @CompleteSpace s ms.toUniformSpace)
    {F : s → Set Y}
    (hlsc : @LowerSemicontinuous s ℝ ms.toUniformSpace.toTopologicalSpace _
      (fun x : s ↦ infDist (x : Y) (F x)))
    (hF : ∀ x : s, (x : Y) ∉ F x →
      ∃ z : s, z ≠ x ∧ @dist s ms.toDist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z)) :
    ∃ x : s, (x : Y) ∈ F x :=
  @exists_mem_tool1_th32 Y s ms hcomp hne F (fun x : s ↦ infDist (x : Y) (F x)) hlsc
    ⟨0, forall_mem_range.mpr fun _ ↦ infDist_nonneg⟩ hF

/-- Infimum-distance variational fixed-point theorem when $s \subseteq Y$ is a complete subset of
a metric space $(Y, d)$ equipped with the induced subspace metric. -/
theorem exists_mem_tool1_infDist_isComplete_th33 {Y : Type*} [MetricSpace Y] {s : Set Y}
    (hs : IsComplete s) [Nonempty s] {F : s → Set Y}
    (hlsc : LowerSemicontinuous (fun x : s ↦ infDist (x : Y) (F x)))
    (hF : ∀ x : s, (x : Y) ∉ F x →
      ∃ z : s, z ≠ x ∧ dist x z ≤ infDist (x : Y) (F x) - infDist (z : Y) (F z)) :
    ∃ x : s, (x : Y) ∈ F x :=
  exists_mem_tool1_infDist_th33 inferInstance (completeSpace_coe_iff_isComplete.mpr hs) hlsc hF

/-! ### Pasicki's Third Tool Theorem on Complete Correspondence Graphs (Theorem 3.12) -/

/-- Graph-metric variational fixed-point theorem (with graph membership $v \in F(z)$): let $(Y, d)$
be a metric space, $X \subseteq Y$ nonempty, and $F : X \to 2^Y$ a nonempty-valued correspondence
whose graph $G = \{(x, t) \in X \times Y \mid t \in F(x)\}$ carries a complete metric $\delta$ for
which $(x, t) \mapsto d(x, t)$ is lower semicontinuous. Completeness of $(Y, d)$ is omitted here,
strictly generalizing the statement with `[CompleteSpace Y]`, since completeness of $(G, \delta)$
already suffices. If for every $(x, t) \in G$ with $x \notin F(x)$ there exists $(z, v) \in G$
with $z \ne x$ and $\delta((x, t), (z, v)) \le d(x, t) - d(z, v)$, then $F$ has a fixed point. -/
theorem exists_mem_tool3_th312 {Y : Type*} [MetricSpace Y] {X : Set Y} [Nonempty X]
    {F : X → Set Y} (hF_ne : ∀ x : X, (F x).Nonempty)
    (mG : MetricSpace {p : X × Y | p.2 ∈ F p.1})
    (hG_comp : @CompleteSpace _ mG.toUniformSpace)
    (hlsc : @LowerSemicontinuous _ _ mG.toUniformSpace.toTopologicalSpace _
      (fun p : {p : X × Y | p.2 ∈ F p.1} ↦ dist (p.1.1 : Y) p.1.2))
    (hF : ∀ p : {p : X × Y | p.2 ∈ F p.1}, (p.1.1 : Y) ∉ F p.1.1 →
      ∃ q : {p : X × Y | p.2 ∈ F p.1}, q.1.1 ≠ p.1.1 ∧
        @dist _ mG.toDist p q ≤ dist (p.1.1 : Y) p.1.2 - dist (q.1.1 : Y) q.1.2) :
    ∃ x : X, (x : Y) ∈ F x := by
  let x₀ : X := Classical.arbitrary X
  obtain ⟨t₀, ht₀⟩ := hF_ne x₀
  let hG_ne : Nonempty {p : X × Y | p.2 ∈ F p.1} := ⟨⟨(x₀, t₀), ht₀⟩⟩
  let ι : {p : X × Y | p.2 ∈ F p.1} → X := fun p ↦ p.1.1
  let F' : {p : X × Y | p.2 ∈ F p.1} → Set X := fun p ↦ {x : X | (x : Y) ∈ F p.1.1}
  let φ : {p : X × Y | p.2 ∈ F p.1} → ℝ := fun p ↦ dist (p.1.1 : Y) p.1.2
  obtain ⟨p, hp⟩ := @exists_mem_of_forall_notMem_exists_ne_dist_le_sub_of_nonneg
    {p : X × Y | p.2 ∈ F p.1} mG hG_comp hG_ne X ι F' φ hlsc (fun _ ↦ dist_nonneg)
    fun p hp_notMem ↦ by
      obtain ⟨q, hqz, hdist⟩ := hF p hp_notMem
      exact ⟨q, fun hqp ↦ hqz (congrArg (fun r : {p : X × Y | p.2 ∈ F p.1} ↦ r.1.1) hqp), hdist⟩
  exact ⟨p.1.1, hp⟩

/-! ### Pasicki's Second Tool Theorem on Equivalent Metrics (Theorem 3.8) -/

private noncomputable def weightedProdDist {S : Type*} (mS : MetricSpace S) (k : ℝ)
    (p q : S × S) : ℝ :=
  max (@dist S mS.toDist p.1 q.1) (@dist S mS.toDist p.2 q.2 / k)

private noncomputable abbrev weightedProdMetricSpace {S : Type*} (mS : MetricSpace S)
    {k : ℝ} (hk : 0 < k) : MetricSpace (S × S) :=
  let _ : MetricSpace S := mS
  @MetricSpace.ofDistTopology (S × S)
    (@instTopologicalSpaceProd S S mS.toUniformSpace.toTopologicalSpace
      mS.toUniformSpace.toTopologicalSpace)
    (weightedProdDist mS k)
    (fun p ↦ by simp [weightedProdDist])
    (fun p q ↦ by simp [weightedProdDist, dist_comm])
    (fun p q r ↦ by
      dsimp [weightedProdDist]
      refine max_le ?_ ?_
      · exact (dist_triangle p.1 q.1 r.1).trans
          (add_le_add (le_max_left _ _) (le_max_left _ _))
      · calc
          dist p.2 r.2 / k ≤ (dist p.2 q.2 + dist q.2 r.2) / k :=
            div_le_div_of_nonneg_right (dist_triangle p.2 q.2 r.2) hk.le
          _ = dist p.2 q.2 / k + dist q.2 r.2 / k := add_div _ _ _
          _ ≤ max (dist p.1 q.1) (dist p.2 q.2 / k) +
              max (dist q.1 r.1) (dist q.2 r.2 / k) :=
            add_le_add (le_max_right _ _) (le_max_right _ _))
    (fun s ↦ by
      rw [@isOpen_iff_mem_nhds (S × S)
        (@instTopologicalSpaceProd S S mS.toUniformSpace.toTopologicalSpace
          mS.toUniformSpace.toTopologicalSpace)]
      constructor
      · intro hs p hp
        have hnhds : s ∈ @nhds (S × S)
            (@instTopologicalSpaceProd S S mS.toUniformSpace.toTopologicalSpace
              mS.toUniformSpace.toTopologicalSpace) p := hs p hp
        rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
        obtain ⟨A, hA, B, hB, hAB⟩ := hnhds
        obtain ⟨ε₁, hε₁, hA'⟩ := Metric.mem_nhds_iff.mp hA
        obtain ⟨ε₂, hε₂, hB'⟩ := Metric.mem_nhds_iff.mp hB
        refine ⟨min ε₁ (ε₂ / k), lt_min hε₁ (div_pos hε₂ hk), fun y hy ↦ ?_⟩
        dsimp [weightedProdDist] at hy
        have hlt := max_lt_iff.mp hy
        have hy₁ : y.1 ∈ Metric.ball p.1 ε₁ := by
          rw [Metric.mem_ball, dist_comm]
          exact lt_of_lt_of_le hlt.1 (min_le_left _ _)
        have hy₂ : y.2 ∈ Metric.ball p.2 ε₂ := by
          rw [Metric.mem_ball, dist_comm]
          have hdiv : dist p.2 y.2 / k < ε₂ / k :=
            lt_of_lt_of_le hlt.2 (min_le_right _ _)
          exact (div_lt_div_iff_of_pos_right hk).mp hdiv
        exact hAB ⟨hA' hy₁, hB' hy₂⟩
      · intro hnhds p hp
        obtain ⟨ε, hε, hball⟩ := hnhds p hp
        rw [nhds_prod_eq]
        refine Filter.mem_of_superset
          (Filter.prod_mem_prod (Metric.ball_mem_nhds p.1 hε)
            (Metric.ball_mem_nhds p.2 (mul_pos hk hε))) ?_
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        refine hball (u, v) ?_
        rw [Metric.mem_ball, dist_comm] at hu hv
        dsimp [weightedProdDist]
        exact max_lt hu ((div_lt_iff₀' hk).mpr hv))
    (fun p q hzero ↦ by
      dsimp [weightedProdDist] at hzero
      have h1 : dist p.1 q.1 ≤ 0 := le_trans (le_max_left _ _) hzero.le
      have h2 : dist p.2 q.2 / k ≤ 0 := le_trans (le_max_right _ _) hzero.le
      have hp1 : p.1 = q.1 := dist_le_zero.mp h1
      have hp2 : p.2 = q.2 := dist_le_zero.mp ((div_nonpos_iff.mp h2).resolve_left
        (fun h ↦ not_lt.mpr h.2 hk) |>.1)
      exact Prod.ext hp1 hp2)

private lemma weightedProdMetricSpace_toUniformSpace {S : Type*} (mS : MetricSpace S)
    {k : ℝ} (hk : 0 < k) :
    (weightedProdMetricSpace mS hk).toUniformSpace =
      @instUniformSpaceProd S S mS.toUniformSpace mS.toUniformSpace := by
  let _ : MetricSpace S := mS
  apply UniformSpace.ext
  ext U
  rw [@Metric.mem_uniformity_dist (S × S) (weightedProdMetricSpace mS hk).toPseudoMetricSpace,
    uniformity_prod_eq_prod, Filter.mem_map, Filter.mem_prod_iff]
  constructor
  · rintro ⟨ε, hε, hU⟩
    refine ⟨{p : S × S | dist p.1 p.2 < ε},
      Metric.mem_uniformity_dist.mpr ⟨ε, hε, fun _ _ h ↦ h⟩,
      {p : S × S | dist p.1 p.2 < k * ε},
      Metric.mem_uniformity_dist.mpr ⟨k * ε, mul_pos hk hε, fun _ _ h ↦ h⟩, ?_⟩
    rintro ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩⟩ ⟨hu, hv⟩
    refine hU ?_
    change weightedProdDist mS k (u₁, v₁) (u₂, v₂) < ε
    dsimp [weightedProdDist]
    exact max_lt hu ((div_lt_iff₀' hk).mpr hv)
  · rintro ⟨A, hA, B, hB, hAB⟩
    obtain ⟨ε₁, hε₁, hA'⟩ := Metric.mem_uniformity_dist.mp hA
    obtain ⟨ε₂, hε₂, hB'⟩ := Metric.mem_uniformity_dist.mp hB
    refine ⟨min ε₁ (ε₂ / k), lt_min hε₁ (div_pos hε₂ hk), ?_⟩
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ hdist
    change weightedProdDist mS k (u₁, v₁) (u₂, v₂) < min ε₁ (ε₂ / k) at hdist
    dsimp [weightedProdDist] at hdist
    have hlt := max_lt_iff.mp hdist
    have hv : dist v₁ v₂ < ε₂ := by
      have hdiv := (div_lt_iff₀' hk).mp (lt_of_lt_of_le hlt.2 (min_le_right _ _))
      rwa [mul_div_cancel₀ _ hk.ne'] at hdiv
    exact @hAB ((u₁, u₂), (v₁, v₂))
      ⟨@hA' u₁ u₂ (lt_of_lt_of_le hlt.1 (min_le_left _ _)), @hB' v₁ v₂ hv⟩

private lemma uniformSpace_eq_of_biLipschitz {Y : Type*} [MetricSpace Y] {S : Set Y}
    (mS : MetricSpace S) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbilip : ∀ a b : S, c₁ * dist (a : Y) (b : Y) ≤ @dist S mS.toDist a b ∧
      @dist S mS.toDist a b ≤ c₂ * dist (a : Y) (b : Y)) :
    mS.toUniformSpace = instUniformSpaceSubtype := by
  apply UniformSpace.ext
  ext U
  rw [@Metric.mem_uniformity_dist S mS.toPseudoMetricSpace, uniformity_subtype,
    Filter.mem_comap]
  constructor
  · rintro ⟨ε, hε, hU⟩
    refine ⟨{p : Y × Y | dist p.1 p.2 < ε / c₂},
      Metric.mem_uniformity_dist.mpr ⟨ε / c₂, div_pos hε hc₂, fun _ _ h ↦ h⟩, ?_⟩
    rintro ⟨a, b⟩ hab
    refine hU ?_
    have hlt : c₂ * dist (a : Y) (b : Y) < ε := (lt_div_iff₀' hc₂).mp hab
    exact lt_of_le_of_lt (hbilip a b).2 hlt
  · rintro ⟨V, hV, hVU⟩
    obtain ⟨ε, hε, hV'⟩ := Metric.mem_uniformity_dist.mp hV
    refine ⟨c₁ * ε, mul_pos hc₁ hε, ?_⟩
    rintro a b hab
    refine hVU (hV' ?_)
    have hmul : c₁ * dist (a : Y) (b : Y) < c₁ * ε := lt_of_le_of_lt (hbilip a b).1 hab
    exact lt_of_mul_lt_mul_left hmul hc₁.le

/-- Pasicki's second tool theorem (with graph membership $v \in F(z)$): let $(Y, d)$ be a complete
metric space, $X \subseteq Y$ nonempty, and $F : X \to 2^Y$ a nonempty-valued correspondence with
closed graph in $Y \times Y$. Suppose $S = X \cup \bigcup_{x \in X} F(x)$ carries a metric
$\delta$ uniformly equivalent to $d$, and there exists $k > 0$ such that for every
$x \in X \setminus F(x)$ and $t \in F(x)$ there exist $z \in X \setminus \{x\}$ and $v \in F(z)$
with $\delta(x, z) \le d(x, t) - d(z, v)$ and $\delta(t, v) \le k (d(x, t) - d(z, v))$. Then $F$
has a fixed point. -/
theorem exists_mem_tool2_th38 {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {X : Set Y} [Nonempty X] {F : X → Set Y} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hgraph : IsClosed {p : Y × Y | ∃ hx : p.1 ∈ X, p.2 ∈ F ⟨p.1, hx⟩})
    (mS : MetricSpace ↑(X ∪ ⋃ x : ↑X, F x)) (hmS : mS.toUniformSpace = instUniformSpaceSubtype)
    {k : ℝ} (hk : 0 < k)
    (hF : ∀ (x : X) (t : Y), (x : Y) ∉ F x → ∀ ht : t ∈ F x,
      ∃ (z : X) (v : Y) (hv : v ∈ F z), z ≠ x ∧
        @dist _ mS.toDist ⟨(x : Y), Or.inl x.2⟩ ⟨(z : Y), Or.inl z.2⟩ ≤
          dist (x : Y) t - dist (z : Y) v ∧
        @dist _ mS.toDist ⟨t, Or.inr (mem_iUnion.mpr ⟨x, ht⟩)⟩
          ⟨v, Or.inr (mem_iUnion.mpr ⟨z, hv⟩)⟩ ≤
          k * (dist (x : Y) t - dist (z : Y) v)) :
    ∃ x : X, (x : Y) ∈ F x := by
  let S : Set Y := X ∪ ⋃ x : ↑X, F x
  let G : Set (X × Y) := {p : X × Y | p.2 ∈ F p.1}
  let A : Set (Y × Y) := {p : Y × Y | ∃ hx : p.1 ∈ X, p.2 ∈ F ⟨p.1, hx⟩}
  let emb : G → S × S := fun p ↦
    (⟨p.1.1.1, Or.inl p.1.1.2⟩, ⟨p.1.2, Or.inr (mem_iUnion.mpr ⟨p.1.1, p.2⟩)⟩)
  have hemb_inj : Function.Injective emb := by
    rintro ⟨⟨⟨x₁, hx₁⟩, t₁⟩, ht₁⟩ ⟨⟨⟨x₂, hx₂⟩, t₂⟩, ht₂⟩ heq
    have hx : x₁ = x₂ := congrArg (fun r : S × S ↦ (r.1 : Y)) heq
    have ht : t₁ = t₂ := congrArg (fun r : S × S ↦ (r.2 : Y)) heq
    subst hx
    subst ht
    rfl
  let mSS : MetricSpace (S × S) := weightedProdMetricSpace mS hk
  let mG : MetricSpace G := MetricSpace.induced emb hemb_inj mSS
  let e : G ≃ A :=
    { toFun := fun p ↦ ⟨((p.1.1 : Y), p.1.2), ⟨p.1.1.2, p.2⟩⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, q.2.1⟩, q.1.2), q.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have he_unif : @IsUniformInducing G A mG.toUniformSpace instUniformSpaceSubtype e := by
    rw [@isUniformInducing_iff_uniformSpace G A mG.toUniformSpace instUniformSpaceSubtype]
    have hmG_unif : mG.toUniformSpace =
        UniformSpace.comap emb
          (@instUniformSpaceProd S S instUniformSpaceSubtype instUniformSpaceSubtype) := by
      change UniformSpace.comap emb mSS.toUniformSpace = _
      rw [weightedProdMetricSpace_toUniformSpace mS hk, hmS]
    rw [hmG_unif]
    apply UniformSpace.ext
    ext U
    simp only [uniformity_comap, Filter.mem_comap]
    constructor
    · rintro ⟨V, ⟨t, ht, htV⟩, hVU⟩
      rw [uniformity_prod_eq_prod, Filter.mem_map, Filter.mem_prod_iff] at ht
      obtain ⟨t₁, ht₁, t₂, ht₂, ht₁₂⟩ := ht
      let projS : S × S → Y × Y := fun q ↦ ((q.1 : Y), (q.2 : Y))
      refine ⟨Prod.map projS projS ⁻¹' t, ?_, fun p hp ↦ hVU (htV hp)⟩
      rw [uniformity_prod_eq_prod, Filter.mem_map, Filter.mem_prod_iff]
      refine ⟨Prod.map Subtype.val Subtype.val ⁻¹' t₁,
        Filter.mem_comap.mpr ⟨t₁, ht₁, Subset.rfl⟩,
        Prod.map Subtype.val Subtype.val ⁻¹' t₂,
        Filter.mem_comap.mpr ⟨t₂, ht₂, Subset.rfl⟩,
        fun q hq ↦ ht₁₂ (show (((q.1.1 : Y), (q.1.2 : Y)), ((q.2.1 : Y), (q.2.2 : Y))) ∈ t₁ ×ˢ t₂
          from ⟨hq.1, hq.2⟩)⟩
    · rintro ⟨W, hW, hWU⟩
      rw [uniformity_prod_eq_prod, Filter.mem_map, Filter.mem_prod_iff] at hW
      obtain ⟨t₁, ht₁, t₂, ht₂, ht₁₂⟩ := hW
      obtain ⟨u₁, hu₁, hu₁t⟩ := Filter.mem_comap.mp ht₁
      obtain ⟨u₂, hu₂, hu₂t⟩ := Filter.mem_comap.mp ht₂
      let u : Set ((Y × Y) × (Y × Y)) :=
        (fun p : (Y × Y) × (Y × Y) ↦ ((p.1.1, p.2.1), p.1.2, p.2.2)) ⁻¹' (u₁ ×ˢ u₂)
      have hu : u ∈ uniformity (Y × Y) := by
        rw [uniformity_prod_eq_prod, Filter.mem_map]
        exact Filter.prod_mem_prod hu₁ hu₂
      refine ⟨Prod.map Subtype.val Subtype.val ⁻¹' u, ⟨u, hu, Subset.rfl⟩,
        fun p hp ↦ hWU (ht₁₂
          (show (((emb p.1).1, (emb p.2).1), ((emb p.1).2, (emb p.2).2)) ∈ t₁ ×ˢ t₂
            from ⟨hu₁t hp.1, hu₂t hp.2⟩))⟩
  have hA_comp : @CompleteSpace A instUniformSpaceSubtype := hgraph.completeSpace_coe
  have hG_comp : @CompleteSpace G mG.toUniformSpace :=
    (@IsUniformInducing.completeSpace_congr G A mG.toUniformSpace
      instUniformSpaceSubtype e (hf := he_unif) e.surjective).mpr hA_comp
  have hlsc : @LowerSemicontinuous G ℝ mG.toUniformSpace.toTopologicalSpace _
      (fun p : G ↦ dist (p.1.1 : Y) p.1.2) := by
    have he_unif_cont :
        @UniformContinuous G A mG.toUniformSpace instUniformSpaceSubtype e :=
      @IsUniformInducing.uniformContinuous G A mG.toUniformSpace
        instUniformSpaceSubtype e he_unif
    have he_cont : @Continuous G A mG.toUniformSpace.toTopologicalSpace
        instTopologicalSpaceSubtype e :=
      @UniformContinuous.continuous G A mG.toUniformSpace instUniformSpaceSubtype e he_unif_cont
    have hval_cont : @Continuous A (Y × Y) instTopologicalSpaceSubtype _ Subtype.val :=
      @continuous_subtype_val (Y × Y) _ (fun p ↦ p ∈ A)
    have hd_cont : @Continuous A ℝ instTopologicalSpaceSubtype _
        (fun q : A ↦ dist q.1.1 q.1.2) :=
      (continuous_fst.comp hval_cont).dist (continuous_snd.comp hval_cont)
    exact @Continuous.lowerSemicontinuous G mG.toUniformSpace.toTopologicalSpace ℝ _ _ _
      (fun p : G ↦ dist (p.1.1 : Y) p.1.2)
      (@Continuous.comp G A ℝ mG.toUniformSpace.toTopologicalSpace
        instTopologicalSpaceSubtype _ _ _ hd_cont he_cont)
  refine exists_mem_tool3_th312 hF_ne mG hG_comp hlsc ?_
  rintro ⟨⟨x, t⟩, ht⟩ hx_notMem
  obtain ⟨z, v, hv, hzx, hdist₁, hdist₂⟩ := hF x t hx_notMem ht
  refine ⟨⟨(z, v), hv⟩, hzx, ?_⟩
  change weightedProdDist mS k (emb ⟨(x, t), ht⟩) (emb ⟨(z, v), hv⟩) ≤
    dist (x : Y) t - dist (z : Y) v
  dsimp [weightedProdDist, emb]
  exact max_le hdist₁ ((div_le_iff₀' hk).mpr hdist₂)

/-- Specialization of Pasicki's second tool theorem when the metric $\delta$ on
$S = X \cup \bigcup_{x \in X} F(x)$ is bi-Lipschitz equivalent to the ambient metric $d$:
$c_1 d(a, b) \le \delta(a, b) \le c_2 d(a, b)$ for $0 < c_1, c_2$. -/
theorem exists_mem_tool2_th38_of_biLipschitz {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    {X : Set Y} [Nonempty X] {F : X → Set Y} (hF_ne : ∀ x : X, (F x).Nonempty)
    (hgraph : IsClosed {p : Y × Y | ∃ hx : p.1 ∈ X, p.2 ∈ F ⟨p.1, hx⟩})
    (mS : MetricSpace ↑(X ∪ ⋃ x : ↑X, F x)) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbilip : ∀ a b : ↑(X ∪ ⋃ x : ↑X, F x),
      c₁ * dist (a : Y) (b : Y) ≤ @dist _ mS.toDist a b ∧
      @dist _ mS.toDist a b ≤ c₂ * dist (a : Y) (b : Y))
    {k : ℝ} (hk : 0 < k)
    (hF : ∀ (x : X) (t : Y), (x : Y) ∉ F x → ∀ ht : t ∈ F x,
      ∃ (z : X) (v : Y) (hv : v ∈ F z), z ≠ x ∧
        @dist _ mS.toDist ⟨(x : Y), Or.inl x.2⟩ ⟨(z : Y), Or.inl z.2⟩ ≤
          dist (x : Y) t - dist (z : Y) v ∧
        @dist _ mS.toDist ⟨t, Or.inr (mem_iUnion.mpr ⟨x, ht⟩)⟩
          ⟨v, Or.inr (mem_iUnion.mpr ⟨z, hv⟩)⟩ ≤
          k * (dist (x : Y) t - dist (z : Y) v)) :
    ∃ x : X, (x : Y) ∈ F x :=
  exists_mem_tool2_th38 hF_ne hgraph mS
    (uniformSpace_eq_of_biLipschitz mS hc₁ hc₂ hbilip) hk hF

/-! ### Explicit Two-Point Counterexample to the Literal `v \in F(x)` Slip -/

/-- The two-point domain $X = \{0, 1\} \subseteq \mathbb{R}$. -/
def twoPointSwapSet : Set ℝ := {0, 1}

/-- Definitional unfolding of `twoPointSwapSet`. -/
lemma twoPointSwapSet_def : twoPointSwapSet = ({0, 1} : Set ℝ) := rfl

/-- The two-point swap correspondence $F : \{0, 1\} \to 2^{\mathbb{R}}$ with $F(0) = \{1\}$ and
$F(1) = \{0\}$. -/
noncomputable def twoPointSwapMap (x : twoPointSwapSet) : Set ℝ :=
  if (x : ℝ) = 0 then {1} else {0}

/-- Definitional unfolding of `twoPointSwapMap`. -/
lemma twoPointSwapMap_def (x : twoPointSwapSet) :
    twoPointSwapMap x = if (x : ℝ) = 0 then {1} else {0} := rfl

/-- Explicit two-point counterexample ($X = \{0, 1\} \subseteq \mathbb{R}$, $F(0) = \{1\}$,
$F(1) = \{0\}$) showing that with the literal target membership $v \in F(x)$ (instead of
$v \in F(z)$), the step inequalities hold with $\delta = d$ and $k = 1$, yet $F$ has no fixed
point. -/
theorem tool2_literal_counterexample :
    Nonempty twoPointSwapSet ∧
    (∀ x : twoPointSwapSet, (twoPointSwapMap x).Nonempty) ∧
    IsClosed {p : ℝ × ℝ | ∃ hx : p.1 ∈ twoPointSwapSet, p.2 ∈ twoPointSwapMap ⟨p.1, hx⟩} ∧
    CompleteSpace {p : twoPointSwapSet × ℝ | p.2 ∈ twoPointSwapMap p.1} ∧
    (∀ (x : twoPointSwapSet) (t : ℝ), (x : ℝ) ∉ twoPointSwapMap x → t ∈ twoPointSwapMap x →
      ∃ (z : twoPointSwapSet) (v : ℝ), z ≠ x ∧ v ∈ twoPointSwapMap x ∧
        dist (x : ℝ) (z : ℝ) ≤ dist (x : ℝ) t - dist (z : ℝ) v ∧
        dist t v ≤ 1 * (dist (x : ℝ) t - dist (z : ℝ) v)) ∧
    (∀ (x : twoPointSwapSet) (t : ℝ), (x : ℝ) ∉ twoPointSwapMap x → t ∈ twoPointSwapMap x →
      ∃ (z : twoPointSwapSet) (v : ℝ), z ≠ x ∧ v ∈ twoPointSwapMap x ∧
        dist ((x, t) : twoPointSwapSet × ℝ) (z, v) ≤
          dist (x : ℝ) t - dist (z : ℝ) v) ∧
    ¬ ∃ x : twoPointSwapSet, (x : ℝ) ∈ twoPointSwapMap x := by
  have hne : Nonempty twoPointSwapSet := ⟨⟨0, Or.inl rfl⟩⟩
  have hF_ne : ∀ x : twoPointSwapSet, (twoPointSwapMap x).Nonempty := by
    rintro ⟨x, hx⟩
    have hx' : x = 0 ∨ x = 1 := by
      simpa [twoPointSwapSet_def] using hx
    rcases hx' with rfl | rfl
    · exact ⟨1, by simp [twoPointSwapMap_def]⟩
    · exact ⟨0, by simp [twoPointSwapMap_def]⟩
  have hgraph_sub :
      {p : ℝ × ℝ | ∃ hx : p.1 ∈ twoPointSwapSet, p.2 ∈ twoPointSwapMap ⟨p.1, hx⟩} ⊆
        ({(0, 1), (1, 0)} : Set (ℝ × ℝ)) := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    have ha' : a = 0 ∨ a = 1 := by simpa [twoPointSwapSet_def] using ha
    rcases ha' with rfl | rfl
    · have hb' : b = 1 := by simpa [twoPointSwapMap_def] using hb
      subst hb'
      exact Or.inl rfl
    · have hb' : b = 0 := by simpa [twoPointSwapMap_def] using hb
      subst hb'
      exact Or.inr rfl
  have hgraph :
      IsClosed {p : ℝ × ℝ | ∃ hx : p.1 ∈ twoPointSwapSet, p.2 ∈ twoPointSwapMap ⟨p.1, hx⟩} :=
    ((Set.finite_singleton (0, (1 : ℝ))).union (Set.finite_singleton (1, (0 : ℝ)))
      |>.subset hgraph_sub).isClosed
  have hdom_closed : IsClosed twoPointSwapSet :=
    ((Set.finite_singleton (0 : ℝ)).union (Set.finite_singleton (1 : ℝ))).isClosed
  have _ : CompleteSpace twoPointSwapSet := hdom_closed.completeSpace_coe
  have hG_closed : IsClosed {p : twoPointSwapSet × ℝ | p.2 ∈ twoPointSwapMap p.1} := by
    have hpre :
        {p : twoPointSwapSet × ℝ | p.2 ∈ twoPointSwapMap p.1} =
          (fun p : twoPointSwapSet × ℝ ↦ ((p.1 : ℝ), p.2)) ⁻¹'
            {p : ℝ × ℝ | ∃ hx : p.1 ∈ twoPointSwapSet, p.2 ∈ twoPointSwapMap ⟨p.1, hx⟩} := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_preimage]
      exact ⟨fun hy ↦ ⟨x.2, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
    rw [hpre]
    exact hgraph.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hco16 :
      ∀ (x : twoPointSwapSet) (t : ℝ), (x : ℝ) ∉ twoPointSwapMap x → t ∈ twoPointSwapMap x →
        ∃ (z : twoPointSwapSet) (v : ℝ), z ≠ x ∧ v ∈ twoPointSwapMap x ∧
          dist (x : ℝ) (z : ℝ) ≤ dist (x : ℝ) t - dist (z : ℝ) v ∧
          dist t v ≤ 1 * (dist (x : ℝ) t - dist (z : ℝ) v) := by
    rintro ⟨x, hx⟩ t _ ht
    have hx' : x = 0 ∨ x = 1 := by simpa [twoPointSwapSet_def] using hx
    rcases hx' with rfl | rfl
    · have ht' : t = 1 := by simpa [twoPointSwapMap_def] using ht
      subst ht'
      refine ⟨⟨1, Or.inr rfl⟩, 1, fun h ↦ one_ne_zero (congrArg Subtype.val h), ?_, ?_, ?_⟩
      · simp [twoPointSwapMap_def]
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
    · have ht' : t = 0 := by simpa [twoPointSwapMap_def] using ht
      subst ht'
      refine ⟨⟨0, Or.inl rfl⟩, 0, fun h ↦ zero_ne_one (congrArg Subtype.val h), ?_, ?_, ?_⟩
      · simp [twoPointSwapMap_def]
      · norm_num [Real.dist_eq]
      · norm_num [Real.dist_eq]
  have hco20 :
      ∀ (x : twoPointSwapSet) (t : ℝ), (x : ℝ) ∉ twoPointSwapMap x → t ∈ twoPointSwapMap x →
        ∃ (z : twoPointSwapSet) (v : ℝ), z ≠ x ∧ v ∈ twoPointSwapMap x ∧
          dist ((x, t) : twoPointSwapSet × ℝ) (z, v) ≤
            dist (x : ℝ) t - dist (z : ℝ) v := by
    intro x t hx ht
    obtain ⟨z, v, hzx, hv, hd1, hd2⟩ := hco16 x t hx ht
    refine ⟨z, v, hzx, hv, ?_⟩
    rw [Prod.dist_eq, Subtype.dist_eq]
    exact max_le hd1 (by linarith)
  have hnofix : ¬ ∃ x : twoPointSwapSet, (x : ℝ) ∈ twoPointSwapMap x := by
    rintro ⟨⟨x, hx⟩, hfix⟩
    have hx' : x = 0 ∨ x = 1 := by simpa [twoPointSwapSet_def] using hx
    rcases hx' with rfl | rfl
    · simp [twoPointSwapMap_def] at hfix
    · simp [twoPointSwapMap_def] at hfix
  exact ⟨hne, hF_ne, hgraph, hG_closed.completeSpace_coe, hco16, hco20, hnofix⟩

/-- Single-valued jump correspondence $F : [0, 1] \to 2^{\mathbb{R}}$ sending $x < 1$ to $\{1\}$
and $1$ to $\{0\}$, demonstrating that the graph-metric fixed-point theorem fails without lower
semicontinuity of $(x, t) \mapsto d(x, t)$ with respect to the complete graph metric $\delta$. -/
noncomputable def unitJumpMap (x : Set.Icc (0 : ℝ) 1) : Set ℝ :=
  if (x : ℝ) < 1 then {1} else {0}

/-- Definitional unfolding of `Papers.arxiv_2104_12393.unitJumpMap`. -/
lemma unitJumpMap_def (x : Set.Icc (0 : ℝ) 1) :
    unitJumpMap x = if (x : ℝ) < 1 then {1} else {0} :=
  rfl

/-- Counterexample showing that the graph-metric fixed-point theorem fails if
$(x, t) \mapsto d(x, t)$ is not lower semicontinuous with respect to the complete metric
$\delta$ on $G = \mathrm{graph}(F)$: on $X = [0, 1] \subseteq \mathbb{R}$ with
$F = \text{unitJumpMap}$ and $\delta((x, t), (z, v)) := |x - z|$, $(G, \delta)$ is complete and
the step inequality holds with $v \in F(z)$, yet $F$ has no fixed point. -/
theorem tool3_without_lsc_counterexample :
    ∃ (mG : MetricSpace {p : Set.Icc (0 : ℝ) 1 × ℝ | p.2 ∈ unitJumpMap p.1}),
      Nonempty (Set.Icc (0 : ℝ) 1) ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (unitJumpMap x).Nonempty) ∧
      @CompleteSpace _ mG.toUniformSpace ∧
      (∀ p : {p : Set.Icc (0 : ℝ) 1 × ℝ | p.2 ∈ unitJumpMap p.1},
        (p.1.1 : ℝ) ∉ unitJumpMap p.1.1 →
        ∃ q : {p : Set.Icc (0 : ℝ) 1 × ℝ | p.2 ∈ unitJumpMap p.1}, q.1.1 ≠ p.1.1 ∧
          @dist _ mG.toDist p q ≤ dist (p.1.1 : ℝ) p.1.2 - dist (q.1.1 : ℝ) q.1.2) ∧
      ¬ ∃ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ unitJumpMap x := by
  classical
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  have hF_ne : ∀ x : Set.Icc (0 : ℝ) 1, (unitJumpMap x).Nonempty := by
    intro x
    dsimp [unitJumpMap]
    split_ifs <;> simp
  let G := {p : Set.Icc (0 : ℝ) 1 × ℝ | p.2 ∈ unitJumpMap p.1}
  let proj : G → Set.Icc (0 : ℝ) 1 := fun p ↦ p.1.1
  have hproj_inj : Function.Injective proj := by
    rintro ⟨⟨x, t⟩, ht⟩ ⟨⟨z, v⟩, hv⟩ hxz
    dsimp [proj] at hxz
    subst hxz
    have htv : t = v := by
      dsimp [G, unitJumpMap] at ht hv
      split_ifs at ht hv <;> simp_all
    subst htv
    rfl
  let mG : MetricSpace G := MetricSpace.induced proj hproj_inj inferInstance
  let lift : Set.Icc (0 : ℝ) 1 → G := fun x ↦ ⟨(x, if (x : ℝ) < 1 then 1 else 0), by
    dsimp [G, unitJumpMap]
    split_ifs <;> simp⟩
  have hdist_eq : ∀ p q : G, @dist G mG.toDist p q = dist p.1.1 q.1.1 := fun _ _ ↦ rfl
  have hG_comp : @CompleteSpace G mG.toUniformSpace := by
    have _ : CompleteSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.completeSpace_coe
    refine @Metric.complete_of_cauchySeq_tendsto G mG.toPseudoMetricSpace fun u hu ↦ ?_
    have hu' : CauchySeq (fun n ↦ (u n).1.1) := by
      rw [@Metric.cauchySeq_iff G ℕ mG.toPseudoMetricSpace] at hu
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hu ε hε
      exact ⟨N, fun m hm n hn ↦ hN m hm n hn⟩
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨lift x, ?_⟩
    rw [@tendsto_iff_dist_tendsto_zero G _ mG.toPseudoMetricSpace]
    rw [tendsto_iff_dist_tendsto_zero] at hx
    exact hx
  have hco20 :
      ∀ p : G, (p.1.1 : ℝ) ∉ unitJumpMap p.1.1 →
        ∃ q : G, q.1.1 ≠ p.1.1 ∧
          @dist G mG.toDist p q ≤ dist (p.1.1 : ℝ) p.1.2 - dist (q.1.1 : ℝ) q.1.2 := by
    rintro ⟨⟨x, t⟩, ht⟩ _
    by_cases hx1 : (x : ℝ) < 1
    · have ht1 : t = 1 := by
        simpa [G, unitJumpMap, hx1] using ht
      subst ht1
      have hmid_lt : ((x : ℝ) + 1) / 2 < 1 := by linarith
      let mid : Set.Icc (0 : ℝ) 1 :=
        ⟨((x : ℝ) + 1) / 2, by linarith [x.2.1], le_of_lt hmid_lt⟩
      refine ⟨lift mid, fun h ↦ by
        have hv := congrArg Subtype.val h
        dsimp [lift, mid] at hv
        linarith, ?_⟩
      rw [hdist_eq]
      dsimp [lift, mid]
      simp only [hmid_lt, ↓reduceIte, Subtype.dist_eq, Real.dist_eq]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hx_eq : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx1)
      have ht0 : t = 0 := by
        simpa [G, unitJumpMap, hx1] using ht
      subst ht0
      let half : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
      refine ⟨lift half, fun h ↦ by
        have hv := congrArg Subtype.val h
        dsimp [lift, half] at hv
        linarith, ?_⟩
      rw [hdist_eq]
      dsimp [lift, half]
      norm_num [Subtype.dist_eq, Real.dist_eq, hx_eq]
  have hnofix : ¬ ∃ x : Set.Icc (0 : ℝ) 1, (x : ℝ) ∈ unitJumpMap x := by
    rintro ⟨x, hx⟩
    dsimp [unitJumpMap] at hx
    split_ifs at hx with h
    · rw [mem_singleton_iff] at hx
      linarith
    · rw [mem_singleton_iff] at hx
      linarith [x.2.1]
  exact ⟨mG, hne, hF_ne, hG_comp, hco20, hnofix⟩

/-! ### Explicit Counterexample for Topological vs. Uniform Equivalence in Theorem 3.8 -/

/-- The closed ray $X = [1, \infty) \subseteq \mathbb{R}$. -/
def recipShiftSet : Set ℝ := Set.Ici (1 : ℝ)

/-- Definitional unfolding of `recipShiftSet`. -/
lemma recipShiftSet_def : recipShiftSet = Set.Ici (1 : ℝ) := rfl

/-- The reciprocal-shift correspondence $F : [1, \infty) \to 2^{\mathbb{R}}$ given by
$F(x) = \{x + 1/x\}$. -/
noncomputable def recipShiftMap (x : recipShiftSet) : Set ℝ :=
  {(x : ℝ) + 1 / (x : ℝ)}

/-- Definitional unfolding of `recipShiftMap`. -/
lemma recipShiftMap_def (x : recipShiftSet) :
    recipShiftMap x = {(x : ℝ) + 1 / (x : ℝ)} :=
  rfl

/-- Counterexample showing that Pasicki's second tool theorem fails under mere topological
equivalence of $\delta$ and $d$ (rather than uniform equivalence): on
$X = [1, \infty) \subseteq \mathbb{R}$ with $F(x) = \{x + 1/x\}$ and
$\delta(a, b) = |1/(4a) - 1/(4b)|$, the metric $\delta$ induces the Euclidean subspace topology on
$S = X \cup \bigcup_{x \in X} F(x)$, $F$ is nonempty-valued with closed graph in $\mathbb{R}^2$,
and the step inequalities hold with $v \in F(z)$ and $k = 1$, yet $F$ has no fixed point. -/
theorem tool2_topological_equiv_counterexample :
    ∃ mS : MetricSpace ↑(recipShiftSet ∪ ⋃ x : recipShiftSet, recipShiftMap x),
      Nonempty recipShiftSet ∧
      IsClosed recipShiftSet ∧
      (∀ x : recipShiftSet, (recipShiftMap x).Nonempty) ∧
      IsClosed {p : ℝ × ℝ | ∃ hx : p.1 ∈ recipShiftSet, p.2 ∈ recipShiftMap ⟨p.1, hx⟩} ∧
      mS.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype ∧
      (∀ (x : recipShiftSet) (t : ℝ), (x : ℝ) ∉ recipShiftMap x → ∀ ht : t ∈ recipShiftMap x,
        ∃ (z : recipShiftSet) (v : ℝ) (hv : v ∈ recipShiftMap z), z ≠ x ∧
          @dist _ mS.toDist ⟨(x : ℝ), Or.inl x.2⟩ ⟨(z : ℝ), Or.inl z.2⟩ ≤
            dist (x : ℝ) t - dist (z : ℝ) v ∧
          @dist _ mS.toDist ⟨t, Or.inr (mem_iUnion.mpr ⟨x, ht⟩)⟩
            ⟨v, Or.inr (mem_iUnion.mpr ⟨z, hv⟩)⟩ ≤
            1 * (dist (x : ℝ) t - dist (z : ℝ) v)) ∧
      ¬ ∃ x : recipShiftSet, (x : ℝ) ∈ recipShiftMap x := by
  let S : Set ℝ := recipShiftSet ∪ ⋃ x : recipShiftSet, recipShiftMap x
  have hS_ge : ∀ a : S, 1 ≤ (a : ℝ) := by
    rintro ⟨a, ha | ha⟩
    · exact ha
    · obtain ⟨x, hx⟩ := mem_iUnion.mp ha
      have hxa : a = (x : ℝ) + 1 / (x : ℝ) := mem_singleton_iff.mp hx
      have hx1 : (1 : ℝ) ≤ (x : ℝ) := x.2
      have hinv : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
      linarith
  let g : S → ℝ := fun a ↦ 1 / (4 * (a : ℝ))
  have hg_pos : ∀ a : S, 0 < g a := fun a ↦ by
    have ha : (1 : ℝ) ≤ (a : ℝ) := hS_ge a
    dsimp [g]
    positivity
  have hg_inj : Function.Injective g := by
    intro a b hab
    have ha : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one (hS_ge a)
    have hb : (0 : ℝ) < (b : ℝ) := lt_of_lt_of_le zero_lt_one (hS_ge b)
    dsimp [g] at hab
    have hmul : (4 : ℝ) * (a : ℝ) = 4 * (b : ℝ) := by
      have ha4 : (4 : ℝ) * (a : ℝ) ≠ 0 := by positivity
      have hb4 : (4 : ℝ) * (b : ℝ) ≠ 0 := by positivity
      have h := congrArg (fun r : ℝ ↦ r * (4 * (a : ℝ)) * (4 * (b : ℝ))) hab
      field_simp at h
      linarith
    exact Subtype.ext (by linarith)
  let mS : MetricSpace S := MetricSpace.induced g hg_inj inferInstance
  have hmS_top : mS.toUniformSpace.toTopologicalSpace = instTopologicalSpaceSubtype := by
    have htop_eq : mS.toUniformSpace.toTopologicalSpace =
        TopologicalSpace.induced g inferInstance := rfl
    rw [htop_eq]
    apply le_antisymm
    · have hval_cont :
          @Continuous S ℝ (TopologicalSpace.induced g inferInstance) _ Subtype.val := by
        let _ : TopologicalSpace S := TopologicalSpace.induced g inferInstance
        have hg_cont_ind : Continuous g := continuous_induced_dom
        have hval_eq : (Subtype.val : S → ℝ) = fun a ↦ 1 / (4 * g a) := by
          ext a
          have ha : (0 : ℝ) < (a : ℝ) := lt_of_lt_of_le zero_lt_one (hS_ge a)
          dsimp [g]
          field_simp
        rw [hval_eq]
        exact continuous_const.div (continuous_const.mul hg_cont_ind)
          (fun a ↦ (mul_pos (by norm_num) (hg_pos a)).ne')
      exact continuous_iff_le_induced.mp hval_cont
    · have hg_cont_sub :
          @Continuous S ℝ instTopologicalSpaceSubtype _ g :=
        continuous_const.div (continuous_const.mul continuous_subtype_val)
          (fun a ↦ by linarith [hS_ge a])
      exact continuous_iff_le_induced.mp hg_cont_sub
  have hne : Nonempty recipShiftSet := ⟨⟨1, le_rfl⟩⟩
  have hclosed_dom : IsClosed recipShiftSet := isClosed_Ici
  have hF_ne : ∀ x : recipShiftSet, (recipShiftMap x).Nonempty :=
    fun x ↦ ⟨(x : ℝ) + 1 / (x : ℝ), rfl⟩
  have hgraph :
      IsClosed {p : ℝ × ℝ | ∃ hx : p.1 ∈ recipShiftSet, p.2 ∈ recipShiftMap ⟨p.1, hx⟩} := by
    have hset_eq :
        {p : ℝ × ℝ | ∃ hx : p.1 ∈ recipShiftSet, p.2 ∈ recipShiftMap ⟨p.1, hx⟩} =
          {p : ℝ × ℝ | 1 ≤ p.1} ∩ {p : ℝ × ℝ | p.2 * p.1 = p.1 * p.1 + 1} := by
      ext ⟨a, b⟩
      simp only [mem_ofPred_eq, mem_inter_iff]
      constructor
      · rintro ⟨ha, hb⟩
        rw [recipShiftMap_def, mem_singleton_iff] at hb
        have ha1 : (1 : ℝ) ≤ a := ha
        refine ⟨ha1, ?_⟩
        have ha0 : a ≠ 0 := by linarith
        rw [hb]
        field_simp
      · rintro ⟨ha1, hmul⟩
        have ha : a ∈ recipShiftSet := ha1
        refine ⟨ha, ?_⟩
        rw [recipShiftMap_def, mem_singleton_iff]
        have ha0 : a ≠ 0 := by linarith
        field_simp
        linarith
    rw [hset_eq]
    exact (isClosed_le continuous_const continuous_fst).inter
      (isClosed_eq (continuous_snd.mul continuous_fst)
        ((continuous_fst.mul continuous_fst).add continuous_const))
  have hco16 :
      ∀ (x : recipShiftSet) (t : ℝ), (x : ℝ) ∉ recipShiftMap x → ∀ ht : t ∈ recipShiftMap x,
        ∃ (z : recipShiftSet) (v : ℝ) (hv : v ∈ recipShiftMap z), z ≠ x ∧
          @dist _ mS.toDist ⟨(x : ℝ), Or.inl x.2⟩ ⟨(z : ℝ), Or.inl z.2⟩ ≤
            dist (x : ℝ) t - dist (z : ℝ) v ∧
          @dist _ mS.toDist ⟨t, Or.inr (mem_iUnion.mpr ⟨x, ht⟩)⟩
            ⟨v, Or.inr (mem_iUnion.mpr ⟨z, hv⟩)⟩ ≤
            1 * (dist (x : ℝ) t - dist (z : ℝ) v) := by
    intro x t _ ht
    have ht_eq : t = (x : ℝ) + 1 / (x : ℝ) := mem_singleton_iff.mp ht
    have hx1 : (1 : ℝ) ≤ (x : ℝ) := x.2
    have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le zero_lt_one hx1
    have hx1_pos : (0 : ℝ) < (x : ℝ) + 1 := by linarith
    let z : recipShiftSet := ⟨(x : ℝ) + 1, show (1 : ℝ) ≤ (x : ℝ) + 1 by linarith⟩
    let v : ℝ := (z : ℝ) + 1 / (z : ℝ)
    have hv : v ∈ recipShiftMap z := rfl
    have hzx : z ≠ x := fun h ↦ by
      have hval := congrArg Subtype.val h
      dsimp [z] at hval
      linarith
    have hdt : dist (x : ℝ) t = 1 / (x : ℝ) := by
      rw [ht_eq, Real.dist_eq]
      have hsub : (x : ℝ) - ((x : ℝ) + 1 / (x : ℝ)) = -(1 / (x : ℝ)) := by ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hdv : dist (z : ℝ) v = 1 / ((x : ℝ) + 1) := by
      dsimp [v, z]
      rw [Real.dist_eq]
      have hsub : (x : ℝ) + 1 - ((x : ℝ) + 1 + 1 / ((x : ℝ) + 1)) = -(1 / ((x : ℝ) + 1)) := by
        ring
      rw [hsub, abs_neg, abs_of_pos (by positivity)]
    have hrhs : dist (x : ℝ) t - dist (z : ℝ) v = 1 / ((x : ℝ) * ((x : ℝ) + 1)) := by
      rw [hdt, hdv]
      field_simp
      ring
    refine ⟨z, v, hv, hzx, ?_, ?_⟩
    · rw [hrhs]
      change dist (1 / (4 * (x : ℝ))) (1 / (4 * ((x : ℝ) + 1))) ≤
        1 / ((x : ℝ) * ((x : ℝ) + 1))
      rw [Real.dist_eq]
      have hdiff :
          1 / (4 * (x : ℝ)) - 1 / (4 * ((x : ℝ) + 1)) =
            1 / (4 * (x : ℝ) * ((x : ℝ) + 1)) := by
        field_simp
        ring
      rw [hdiff, abs_of_pos (by positivity)]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith
    · rw [one_mul, hrhs]
      change dist (1 / (4 * t)) (1 / (4 * v)) ≤ 1 / ((x : ℝ) * ((x : ℝ) + 1))
      rw [Real.dist_eq]
      have ht_ge : (x : ℝ) ≤ t := by
        rw [ht_eq]
        have : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
        linarith
      have hv_ge : (x : ℝ) + 1 ≤ v := by
        dsimp [v, z]
        have : (0 : ℝ) ≤ 1 / ((x : ℝ) + 1) := by positivity
        linarith
      have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le hx0 ht_ge
      have hv_pos : (0 : ℝ) < v := lt_of_lt_of_le hx1_pos hv_ge
      have hvt_eq : v - t = 1 - 1 / ((x : ℝ) * ((x : ℝ) + 1)) := by
        dsimp [v, z]
        rw [ht_eq]
        field_simp
        ring
      have hprod_ge : (2 : ℝ) ≤ (x : ℝ) * ((x : ℝ) + 1) := by nlinarith
      have hinv_le : 1 / ((x : ℝ) * ((x : ℝ) + 1)) ≤ (1 : ℝ) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hvt_pos : 0 < v - t := by linarith
      have hvt_le : v - t ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / ((x : ℝ) * ((x : ℝ) + 1)) := by positivity
        linarith
      have hdiff : 1 / (4 * t) - 1 / (4 * v) = (v - t) / (4 * t * v) := by
        field_simp
      rw [hdiff, abs_of_pos (by positivity)]
      have htv_ge : (x : ℝ) * ((x : ℝ) + 1) ≤ t * v :=
        mul_le_mul ht_ge hv_ge hx1_pos.le ht_pos.le
      calc
        (v - t) / (4 * t * v) ≤ 1 / (4 * t * v) :=
          div_le_div_of_nonneg_right hvt_le (by positivity)
        _ ≤ 1 / (4 * ((x : ℝ) * ((x : ℝ) + 1))) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          linarith
        _ ≤ 1 / ((x : ℝ) * ((x : ℝ) + 1)) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          nlinarith
  have hnofix : ¬ ∃ x : recipShiftSet, (x : ℝ) ∈ recipShiftMap x := by
    rintro ⟨x, hx⟩
    have hx_eq : (x : ℝ) = (x : ℝ) + 1 / (x : ℝ) := mem_singleton_iff.mp hx
    have hx0 : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le zero_lt_one x.2
    have hinv_pos : (0 : ℝ) < 1 / (x : ℝ) := one_div_pos.mpr hx0
    linarith
  exact ⟨mS, hne, hclosed_dom, hF_ne, hgraph, hmS_top, hco16, hnofix⟩

end Papers.arxiv_2104_12393

end
