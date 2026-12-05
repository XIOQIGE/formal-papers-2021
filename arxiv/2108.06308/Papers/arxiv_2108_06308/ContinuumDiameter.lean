module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Donoso, Lei Jin, Alejandro Maass,
   Yixiao Qiao, "Directional mean dimension and continuum-wise expansive ℤ^{𝕜}-actions",
   arXiv:2108.06308v2, https://arxiv.org/abs/2108.06308, DOI: https://doi.org/10.1090/proc/16027.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06308.CoverJoin

/-!
# Continuum Diameter Functional and Continuum-Wise Expansive Estimates

Continuum-theory preliminaries and dynamical subcontinuum diameter estimates from the first half
of Section 4 of Donoso–Jin–Maass–Qiao (`arXiv:2108.06308v2`):

1. **Maximum dynamical translate diameter (`dynDistMaxDiam`)**: maximum diameter of the
   $\Omega$-translates `(n +ᵥ ·) '' A` for finite $\Omega \subseteq \mathbb{Z}^k$, together with
   bound characterizations and agreement with diameter in `dynMetricSpace` on compact spaces.
2. **Continuum-theory tools**: Order Arc Theorem (`continuum_orderArc`) and countable decreasing
   clopen approximation of connected components
   (`exists_antitone_isClopen_iInter_eq_connectedComponent`) on compact metric spaces.
3. **Hyperspace continuity and component lifting**: continuous image action `subcontinuaMap` on
   `TopologicalSpace.Subcontinua X`, closed connected-component lifting
   `subcontinua_of_connectedComponentIn`, and continuity of `dynDistMaxDiam Ω` on `Subcontinua X`
   (`continuous_dynDistMaxDiam_subcontinua`).
4. **Boundary nondegeneracy and local smallness**: `prop_contexpansive_one` (subcontinua of
   intermediate dynamical diameter $[c, 2c]$ on $[-N, N]^k$ stay uniformly nondegenerate on
   $\partial[-N, N]^k$) and `prop_contexpansive_two` (bounded translates on $[-m, m]^k$ force
   arbitrarily small diameter).

## Main declarations

- `Papers.arxiv_2108_06308.dynDistMaxDiam`,
  `Papers.arxiv_2108_06308.dynDistMaxDiam_eq_diam_dynMetricSpace`: maximum dynamical translate
  diameter and its identification with diameter in `dynMetricSpace`.
- `Papers.arxiv_2108_06308.continuum_orderArc`,
  `Papers.arxiv_2108_06308.exists_antitone_isClopen_iInter_eq_connectedComponent`: Order Arc
  Theorem and countable decreasing clopen approximation of connected components.
- `Papers.arxiv_2108_06308.subcontinuaMap`,
  `Papers.arxiv_2108_06308.subcontinua_of_connectedComponentIn`,
  `Papers.arxiv_2108_06308.dynDistMaxDiam_connectedComponentIn_lt`,
  `Papers.arxiv_2108_06308.continuous_dynDistMaxDiam_subcontinua`: subcontinua operations and
  continuity of `dynDistMaxDiam` on `TopologicalSpace.Subcontinua X`.
- `Papers.arxiv_2108_06308.intCubeBoundary_nonempty`,
  `Papers.arxiv_2108_06308.neg_mem_intCubeBoundary`: nonemptiness ($k \ge 1$) and negation
  symmetry of $\partial[-N, N]^k$.
- `Papers.arxiv_2108_06308.prop_contexpansive_one`,
  `Papers.arxiv_2108_06308.prop_contexpansive_two`: boundary nondegeneracy and local smallness
  for continuum-wise expansive $\mathbb{Z}^k$-actions.

## Implementation notes

- `dynDistMaxDiam Ω A` is guarded by `0` when $\Omega = \emptyset$.
- In `prop_contexpansive_one`, the standing assumption $k \ge 1$ (`main.tex` line 146) is made
  explicit via `(hk : 1 ≤ k)` because $\partial[-N, N]^0 = \emptyset$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2108.06308v2`, Section 4,
lines 295–334):

- Lemma 4.1 (lines 296–298): `continuum_orderArc`.
- Lemma 4.2 (lines 301–312):
  `exists_antitone_isClopen_iInter_eq_connectedComponent`.
- Lemma 4.3 (1) & (2) (lines 314–334): `prop_contexpansive_one`,
  `prop_contexpansive_two`.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators ENNReal NNReal Pointwise unitInterval

namespace Papers.arxiv_2108_06308

section DynMaxDiam

variable {k : ℕ} {X : Type*} [PseudoMetricSpace X] [VAdd (Fin k → ℤ) X]

/-- Maximum diameter of the $\Omega$-translates `(n +ᵥ ·) '' A` for a finite set
$\Omega \subseteq \mathbb{Z}^k$, guarded by `0` when $\Omega = \emptyset$. -/
noncomputable def dynDistMaxDiam (Ω : Finset (Fin k → ℤ)) (A : Set X) : ℝ :=
  if h : Ω.Nonempty then Ω.sup' h fun n ↦ Metric.diam ((n +ᵥ ·) '' A) else 0

/-- Definitional formula for `dynDistMaxDiam`. -/
theorem dynDistMaxDiam_def (Ω : Finset (Fin k → ℤ)) (A : Set X) :
    dynDistMaxDiam Ω A =
      if h : Ω.Nonempty then Ω.sup' h fun n ↦ Metric.diam ((n +ᵥ ·) '' A) else 0 := rfl

/-- Over the empty index finset, `dynDistMaxDiam` is `0`. -/
@[simp, grind =]
theorem dynDistMaxDiam_empty (A : Set X) :
    dynDistMaxDiam (k := k) (∅ : Finset (Fin k → ℤ)) A = 0 := by
  simp [dynDistMaxDiam_def]

/-- Explicit `Finset.sup'` evaluation of `dynDistMaxDiam` on nonempty finite sets. -/
theorem dynDistMaxDiam_nonempty {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) (A : Set X) :
    dynDistMaxDiam Ω A = Ω.sup' hΩ fun n ↦ Metric.diam ((n +ᵥ ·) '' A) := by
  simp [dynDistMaxDiam_def, hΩ]

/-- Nonnegativity of `dynDistMaxDiam`. -/
theorem dynDistMaxDiam_nonneg (Ω : Finset (Fin k → ℤ)) (A : Set X) :
    0 ≤ dynDistMaxDiam Ω A := by
  by_cases hΩ : Ω.Nonempty
  · rw [dynDistMaxDiam_nonempty hΩ]
    obtain ⟨n, hn⟩ := hΩ
    exact Metric.diam_nonneg.trans
      (Finset.le_sup' (fun m ↦ Metric.diam ((m +ᵥ ·) '' A)) hn)
  · simp [dynDistMaxDiam_def, hΩ]

/-- Upper bound characterization of `dynDistMaxDiam` on nonempty finite sets. -/
theorem dynDistMaxDiam_le_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {A : Set X} {r : ℝ} :
    dynDistMaxDiam Ω A ≤ r ↔ ∀ n ∈ Ω, Metric.diam ((n +ᵥ ·) '' A) ≤ r := by
  rw [dynDistMaxDiam_nonempty hΩ, Finset.sup'_le_iff]

/-- Lower bound characterization of `dynDistMaxDiam` on nonempty finite sets. -/
theorem le_dynDistMaxDiam_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {A : Set X} {r : ℝ} :
    r ≤ dynDistMaxDiam Ω A ↔ ∃ n ∈ Ω, r ≤ Metric.diam ((n +ᵥ ·) '' A) := by
  rw [dynDistMaxDiam_nonempty hΩ, Finset.le_sup'_iff]

/-- Strict lower bound characterization of `dynDistMaxDiam` on nonempty finite sets. -/
theorem lt_dynDistMaxDiam_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {A : Set X} {r : ℝ} :
    r < dynDistMaxDiam Ω A ↔ ∃ n ∈ Ω, r < Metric.diam ((n +ᵥ ·) '' A) := by
  rw [dynDistMaxDiam_nonempty hΩ, Finset.lt_sup'_iff]

/-- Strict upper bound characterization of `dynDistMaxDiam` on nonempty finite sets. -/
theorem dynDistMaxDiam_lt_iff {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {A : Set X} {r : ℝ} :
    dynDistMaxDiam Ω A < r ↔ ∀ n ∈ Ω, Metric.diam ((n +ᵥ ·) '' A) < r := by
  rw [dynDistMaxDiam_nonempty hΩ, Finset.sup'_lt_iff]

end DynMaxDiam

section DynMaxDiamMetric

/-- Identification of `dynDistMaxDiam Ω A` with the diameter of `A` in `dynMetricSpace hΩ` when
`X` is compact. -/
theorem dynDistMaxDiam_eq_diam_dynMetricSpace {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) (A : Set X) :
    dynDistMaxDiam Ω A = @Metric.diam X (dynMetricSpace hΩ).toPseudoMetricSpace A := by
  rw [dynDistMaxDiam_nonempty hΩ, diam_dynMetricSpace_eq_of_compactSpace hΩ A]

end DynMaxDiamMetric

section ContinuumTools

/-- Order Arc Theorem for subcontinua in compact metric spaces: for any subcontinuum
`A : TopologicalSpace.Subcontinua X` and `a ∈ A`, there exists a continuous inclusion-monotone
map `κ : unitInterval → TopologicalSpace.Subcontinua X` from `singleton a` to `A`. -/
theorem continuum_orderArc {X : Type*} [MetricSpace X] [CompactSpace X]
    (A : TopologicalSpace.Subcontinua X) {a : X} (ha : a ∈ A) :
    ∃ κ : unitInterval → TopologicalSpace.Subcontinua X,
      Continuous κ ∧ κ 0 = TopologicalSpace.Subcontinua.singleton a ∧ κ 1 = A ∧
        ∀ {s t : unitInterval}, s ≤ t → (κ s : Set X) ⊆ (κ t : Set X) :=
  TopologicalSpace.Subcontinua.exists_orderArc A ha

/-- Countable decreasing clopen approximation of a connected component in a compact metric
space: if `C` is a connected component of `X`, then `C` is the intersection of a decreasing
sequence of clopen subsets of `X`. -/
theorem exists_antitone_isClopen_iInter_eq_connectedComponent {X : Type*} [MetricSpace X]
    [CompactSpace X] {C : Set X} (hC : ∃ x : X, C = connectedComponent x) :
    ∃ F : ℕ → Set X, (∀ n, IsClopen (F n)) ∧ Antitone F ∧ (⋂ n, F n) = C := by
  obtain ⟨x, rfl⟩ := hC
  exact TopologicalSpace.exists_antitone_isClopen_iInter_eq_connectedComponent x

end ContinuumTools

section SubcontinuaAndBoundaryAPI

/-- Image of a subcontinuum `A` under a continuous self-map `f : X → X`. -/
def subcontinuaMap {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) (A : TopologicalSpace.Subcontinua X) :
    TopologicalSpace.Subcontinua X :=
  TopologicalSpace.Subcontinua.ofIsContinuum (A.isContinuum.image hf.continuousOn)

/-- Underlying subset of `subcontinuaMap hf A`. -/
@[simp]
theorem coe_subcontinuaMap {X : Type*} [TopologicalSpace X] {f : X → X}
    (hf : Continuous f) (A : TopologicalSpace.Subcontinua X) :
    (subcontinuaMap hf A : Set X) = f '' (A : Set X) := rfl

/-- In a compact space `X`, the connected component `connectedComponentIn W x` of any point
`x ∈ W` inside a closed subset `W ⊆ X` lifts to `TopologicalSpace.Subcontinua X`. -/
theorem subcontinua_of_connectedComponentIn {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {W : Set X} (hW : IsClosed W) {x : X} (hx : x ∈ W) :
    ∃ C_sub : TopologicalSpace.Subcontinua X,
      (C_sub : Set X) = connectedComponentIn W x := by
  have hC_cl : IsClosed (connectedComponentIn W x) := by
    rw [connectedComponentIn_eq_image hx]
    exact (hW.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp
      isClosed_connectedComponent
  have hC_conn : IsConnected (connectedComponentIn W x) :=
    isConnected_connectedComponentIn_iff.mpr hx
  exact ⟨TopologicalSpace.Subcontinua.ofIsContinuum
    ⟨hC_conn.nonempty, hC_cl.isCompact, hC_conn⟩, rfl⟩

/-- If a finite family `𝒲` has dynamical cover mesh `< r` on a nonempty finite set `Ω`, then
every connected component of every `W ∈ 𝒲` has `dynDistMaxDiam Ω` strictly less than `r`. -/
theorem dynDistMaxDiam_connectedComponentIn_lt {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    {Ω : Finset (Fin k → ℤ)} (hΩ : Ω.Nonempty) {𝒲 : Finset (Set X)} {r : ℝ}
    (hmesh : @PaperLib.Metric.coverMesh X (dynMetricSpace hΩ).toPseudoMetricSpace 𝒲 < r)
    {W : Set X} (hW : W ∈ 𝒲) (x : X) :
    dynDistMaxDiam Ω (connectedComponentIn W x) < r := by
  rw [dynDistMaxDiam_eq_diam_dynMetricSpace hΩ]
  have hbddW : @Bornology.IsBounded X (dynMetricSpace hΩ).toPseudoMetricSpace.toBornology W :=
    (@IsCompact.isBounded X (dynMetricSpace hΩ).toPseudoMetricSpace Set.univ
      isCompact_univ).subset (subset_univ _)
  exact (@Metric.diam_mono X (dynMetricSpace hΩ).toPseudoMetricSpace
    (connectedComponentIn W x) W (connectedComponentIn_subset W x) hbddW).trans_lt
    ((@PaperLib.Metric.diam_le_coverMesh X (dynMetricSpace hΩ).toPseudoMetricSpace 𝒲 W hW).trans_lt
      hmesh)

private lemma lipschitz_diam_nonemptyCompacts {X : Type*} [MetricSpace X] :
    LipschitzWith 2 (fun K : TopologicalSpace.NonemptyCompacts X ↦ Metric.diam (K : Set X)) := by
  refine LipschitzWith.of_dist_le_mul fun A B ↦ ?_
  have hside : ∀ U V : TopologicalSpace.NonemptyCompacts X,
      Metric.diam (U : Set X) - Metric.diam (V : Set X) ≤ 2 * dist U V := fun U V ↦ by
    have hle : Metric.diam (U : Set X) ≤ Metric.diam (V : Set X) + 2 * dist U V := by
      refine Metric.diam_le_of_forall_dist_le
        (add_nonneg Metric.diam_nonneg (mul_nonneg zero_le_two dist_nonneg)) fun x hx y hy ↦ ?_
      obtain ⟨x', hx'V, hxx'⟩ := V.isCompact.exists_infDist_eq_dist V.nonempty x
      obtain ⟨y', hy'V, hyy'⟩ := V.isCompact.exists_infDist_eq_dist V.nonempty y
      have hdx : dist x x' ≤ dist U V :=
        hxx' ▸ Metric.infDist_le_hausdorffDist_of_mem hx (edist_ne_top U V)
      have hdy : dist y y' ≤ dist U V :=
        hyy' ▸ Metric.infDist_le_hausdorffDist_of_mem hy (edist_ne_top U V)
      have hxy' : dist x' y' ≤ Metric.diam (V : Set X) :=
        Metric.dist_le_diam_of_mem V.isCompact.isBounded hx'V hy'V
      calc
        dist x y ≤ dist x x' + dist x' y' + dist y' y := dist_triangle4 x x' y' y
        _ = dist x x' + dist x' y' + dist y y' := by rw [dist_comm y' y]
        _ ≤ dist U V + Metric.diam (V : Set X) + dist U V := add_le_add (add_le_add hdx hxy') hdy
        _ = Metric.diam (V : Set X) + 2 * dist U V := by ring
    linarith
  rw [Real.dist_eq, abs_le]
  refine ⟨?_, by push_cast; exact hside A B⟩
  have h := hside B A
  rw [dist_comm B A] at h
  push_cast
  linarith

private lemma continuous_diam_subcontinua {X : Type*} [MetricSpace X] :
    Continuous (fun A : TopologicalSpace.Subcontinua X ↦ Metric.diam (A : Set X)) :=
  lipschitz_diam_nonemptyCompacts.continuous.comp
    TopologicalSpace.Subcontinua.continuous_toNonemptyCompacts

private lemma continuous_diam_vadd_subcontinua {k : ℕ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X] (n : Fin k → ℤ) :
    Continuous
      (fun A : TopologicalSpace.Subcontinua X ↦ Metric.diam ((n +ᵥ ·) '' (A : Set X))) := by
  have hcomp :
      (fun A : TopologicalSpace.Subcontinua X ↦ Metric.diam ((n +ᵥ ·) '' (A : Set X))) =
        (fun K : TopologicalSpace.NonemptyCompacts X ↦ Metric.diam (K : Set X)) ∘
          (TopologicalSpace.NonemptyCompacts.map (n +ᵥ ·) (continuous_const_vadd n)) ∘
            TopologicalSpace.Subcontinua.toNonemptyCompacts := rfl
  rw [hcomp]
  exact lipschitz_diam_nonemptyCompacts.continuous.comp
    ((continuous_const_vadd n).nonemptyCompacts_map.comp
      TopologicalSpace.Subcontinua.continuous_toNonemptyCompacts)

/-- Continuity of `A ↦ dynDistMaxDiam Ω (A : Set X)` on `TopologicalSpace.Subcontinua X`. -/
theorem continuous_dynDistMaxDiam_subcontinua {k : ℕ} {X : Type*} [MetricSpace X]
    [AddAction (Fin k → ℤ) X] [ContinuousConstVAdd (Fin k → ℤ) X]
    (Ω : Finset (Fin k → ℤ)) :
    Continuous (fun A : TopologicalSpace.Subcontinua X ↦ dynDistMaxDiam Ω (A : Set X)) := by
  classical
  by_cases hΩ : Ω.Nonempty
  · simp_rw [dynDistMaxDiam_nonempty hΩ]
    have haux : ∀ s : Finset (Fin k → ℤ), ∀ hs : s.Nonempty,
        Continuous (fun A : TopologicalSpace.Subcontinua X ↦
          s.sup' hs fun n ↦ Metric.diam ((n +ᵥ ·) '' (A : Set X))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a t _ ih =>
        intro hne
        by_cases ht : t.Nonempty
        · have heq : (fun A : TopologicalSpace.Subcontinua X ↦
              (insert a t).sup' hne fun n ↦ Metric.diam ((n +ᵥ ·) '' (A : Set X))) =
              fun A : TopologicalSpace.Subcontinua X ↦
                max (Metric.diam ((a +ᵥ ·) '' (A : Set X)))
                  (t.sup' ht fun n ↦ Metric.diam ((n +ᵥ ·) '' (A : Set X))) := by
            ext A
            exact Finset.sup'_insert ht _
          rw [heq]
          exact (continuous_diam_vadd_subcontinua a).max (ih ht)
        · rw [Finset.not_nonempty_iff_eq_empty] at ht
          subst ht
          have heq : (fun A : TopologicalSpace.Subcontinua X ↦
              (insert a (∅ : Finset (Fin k → ℤ))).sup' hne fun n ↦
                Metric.diam ((n +ᵥ ·) '' (A : Set X))) =
              fun A : TopologicalSpace.Subcontinua X ↦
                Metric.diam ((a +ᵥ ·) '' (A : Set X)) := by
            ext A
            exact Finset.sup'_singleton _
          rw [heq]
          exact continuous_diam_vadd_subcontinua a
    exact haux Ω hΩ
  · have heq : (fun A : TopologicalSpace.Subcontinua X ↦ dynDistMaxDiam Ω (A : Set X)) =
        fun _ ↦ 0 := by ext A; simp [dynDistMaxDiam_def, hΩ]
    rw [heq]
    exact continuous_const

/-- For `1 ≤ k`, the discrete cube boundary `Dynamics.intCubeBoundary k N` is nonempty. -/
theorem intCubeBoundary_nonempty {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    (Dynamics.intCubeBoundary k N).Nonempty :=
  ⟨fun _ ↦ (N : ℤ), Dynamics.mem_intCubeBoundary_iff.mpr
    ⟨fun _ ↦ ⟨neg_le_self (Int.natCast_nonneg N), le_rfl⟩, ⟨⟨0, hk⟩, Or.inr rfl⟩⟩⟩

/-- Symmetry of `Dynamics.intCubeBoundary k N` under negation. -/
theorem neg_mem_intCubeBoundary {k N : ℕ} {u : Fin k → ℤ}
    (hu : u ∈ Dynamics.intCubeBoundary k N) :
    -u ∈ Dynamics.intCubeBoundary k N := by
  rw [Dynamics.mem_intCubeBoundary_iff] at hu ⊢
  refine ⟨fun i ↦ ⟨neg_le_neg (hu.1 i).2, neg_le.mp (hu.1 i).1⟩, ?_⟩
  obtain ⟨j, hj | hj⟩ := hu.2
  · exact ⟨j, Or.inr (by simp [hj])⟩
  · exact ⟨j, Or.inl (by simp [hj])⟩

end SubcontinuaAndBoundaryAPI

section ContinuumExpansiveEstimates

private lemma vadd_image_vadd_image {G X : Type*} [AddGroup G] [AddAction G X]
    (u v : G) (S : Set X) :
    (u +ᵥ ·) '' ((v +ᵥ ·) '' S) = ((u + v) +ᵥ ·) '' S := by
  ext z
  simp only [Set.mem_image]
  exact ⟨fun ⟨y, ⟨a, ha, hay⟩, hyz⟩ ↦ ⟨a, ha, by rw [← hyz, ← hay, add_vadd]⟩,
    fun ⟨a, ha, haz⟩ ↦ ⟨v +ᵥ a, ⟨a, ha, rfl⟩, by rw [← haz, add_vadd]⟩⟩

private lemma nontrivial_of_diam_pos {X : Type*} [PseudoMetricSpace X] {S : Set X}
    (h : 0 < Metric.diam S) : S.Nontrivial := by
  by_contra hnot
  linarith [Metric.diam_subsingleton (Set.not_nontrivial_iff.mp hnot)]

private lemma diam_vadd_eq_zero_of_diam_eq_zero {k : ℕ} {X : Type*} [MetricSpace X]
    [CompactSpace X] [AddAction (Fin k → ℤ) X]
    {A : Set X} {n₀ : Fin k → ℤ} (hzero : Metric.diam ((n₀ +ᵥ ·) '' A) = 0)
    (n : Fin k → ℤ) :
    Metric.diam ((n +ᵥ ·) '' A) = 0 := by
  have hsub_img : ((n₀ +ᵥ ·) '' A).Subsingleton := fun a ha b hb ↦ by
    rw [← dist_eq_zero]
    refine le_antisymm ?_ dist_nonneg
    exact (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _))
      ha hb).trans_eq hzero
  have hsub_A : A.Subsingleton := fun x hx y hy ↦
    vadd_left_cancel n₀ (hsub_img ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
  exact Metric.diam_subsingleton (hsub_A.image (n +ᵥ ·))

private lemma exists_strictMono_subseq_nat_ge {N : ℕ → ℕ}
    (hunbdd : ¬ BddAbove (Set.range N)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, r ≤ N (φ r) := by
  have hstep : ∀ a M : ℕ, ∃ j : ℕ, a < j ∧ M < N j := fun a M ↦ by
    by_contra hnot
    push Not at hnot
    refine hunbdd ⟨max M ((Finset.range (a + 1)).sup N), ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ≤ a
    · exact (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
    · exact (hnot j (Nat.lt_of_not_ge hj)).trans (le_max_left _ _)
  choose! next hnext_gt hnext_N using hstep
  let φ : ℕ → ℕ := Nat.rec 0 fun r prev ↦ next prev (r + 1)
  refine ⟨φ, strictMono_nat_of_lt_succ fun r ↦ hnext_gt (φ r) (r + 1), fun r ↦ ?_⟩
  cases r with
  | zero => exact Nat.zero_le _
  | succ r => exact (hnext_N (φ r) (r + 1)).le

private lemma eventually_intCube_interior_of_max_diam
    {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc_pos : 0 < c) {X : Type*}
    [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X]
    {A' : ℕ → TopologicalSpace.Subcontinua X} {M : ℕ → ℕ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {n : ℕ → Fin k → ℤ} (hn_mem : ∀ r, n r ∈ Dynamics.intCube k (M r))
    (h_lo : ∀ r, c ≤ Metric.diam ((n r +ᵥ ·) '' (A' r : Set X)))
    (h_bdry : ∀ r, dynDistMaxDiam (Dynamics.intCubeBoundary k (M r)) (A' r : Set X) ≤
      1 / ((φ r : ℝ) + 1))
    (l : ℕ) :
    ∀ᶠ r in atTop, ∀ j : Fin k, -(M r : ℤ) + l ≤ n r j ∧ n r j ≤ (M r : ℤ) - l := by
  by_contra hnot_gap
  have hfreq : ∃ᶠ r in atTop, ∃ j : Fin k, n r j < -(M r : ℤ) + l ∨ (M r : ℤ) - l < n r j := by
    simpa only [Filter.not_eventually, not_forall, not_and_or, not_le] using hnot_gap
  have hunif : ∀ p : Dynamics.intCube k l,
      ∃ ε > 0, ∀ x y : X, dist x y < ε → dist (p.1 +ᵥ x) (p.1 +ᵥ y) < c / 2 := fun p ↦
    Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (continuous_const_vadd p.1))
      (c / 2) (half_pos hc_pos)
  choose ε_p hεp_pos hεp_dist using hunif
  let ε : ℝ := (Dynamics.intCube k l).attach.inf'
    (Finset.attach_nonempty_iff.mpr (intCube_nonempty k l)) ε_p
  obtain ⟨R₀, hR₀⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff _).mpr fun p _ ↦ hεp_pos p)
  obtain ⟨r, hr_ge, j, hj_bad⟩ := (Filter.frequently_atTop.mp hfreq) R₀
  let q : Fin k → ℤ :=
    Function.update (n r) j (if n r j < -(M r : ℤ) + l then -(M r : ℤ) else (M r : ℤ))
  let p : Fin k → ℤ := n r - q
  have hnr_cube := Dynamics.mem_intCube_iff.mp (hn_mem r)
  have hq_bdry : q ∈ Dynamics.intCubeBoundary k (M r) :=
    Dynamics.mem_intCubeBoundary_iff.mpr ⟨fun i ↦ by
      by_cases hij : i = j
      · subst hij; dsimp [q]; rw [Function.update_self]
        split_ifs <;> [exact ⟨le_rfl, neg_le_self (Int.natCast_nonneg (M r))⟩;
          exact ⟨neg_le_self (Int.natCast_nonneg (M r)), le_rfl⟩]
      · dsimp [q]; rw [Function.update_of_ne hij]; exact hnr_cube i,
      ⟨j, by
        dsimp [q]; rw [Function.update_self]
        split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]⟩⟩
  have hp_cube : p ∈ Dynamics.intCube k l := Dynamics.mem_intCube_iff.mpr fun i ↦ by
    change -(l : ℤ) ≤ n r i - q i ∧ n r i - q i ≤ l
    by_cases hij : i = j
    · subst hij; dsimp only [q]; rw [Function.update_self]
      have hi := hnr_cube i
      split_ifs with hlt
      · omega
      · rcases hj_bad with hbad | hbad <;> [exact absurd hbad hlt; omega]
    · dsimp only [q]; rw [Function.update_of_ne hij, sub_self]
      exact ⟨neg_nonpos.mpr (Int.natCast_nonneg l), Int.natCast_nonneg l⟩
  have hq_diam : Metric.diam ((q +ᵥ ·) '' (A' r : Set X)) < ε := by
    have h1 : Metric.diam ((q +ᵥ ·) '' (A' r : Set X)) ≤
        dynDistMaxDiam (Dynamics.intCubeBoundary k (M r)) (A' r : Set X) := by
      rw [dynDistMaxDiam_nonempty (intCubeBoundary_nonempty hk (M r))]
      exact Finset.le_sup' (fun m ↦ Metric.diam ((m +ᵥ ·) '' (A' r : Set X))) hq_bdry
    have h3 : (1 : ℝ) / ((φ r : ℝ) + 1) ≤ 1 / ((R₀ : ℝ) + 1) := by
      have hle : (R₀ : ℝ) ≤ φ r := by exact_mod_cast hr_ge.trans (hφ.id_le r)
      exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hle 1)
    exact h1.trans_lt ((h_bdry r).trans_lt (h3.trans_lt hR₀))
  have hnp_diam : Metric.diam ((n r +ᵥ ·) '' (A' r : Set X)) ≤ c / 2 := by
    rw [← sub_add_cancel (n r) q, ← vadd_image_vadd_image p q]
    refine Metric.diam_le_of_forall_dist_le (half_pos hc_pos).le ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hab : dist a b < ε :=
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb).trans_lt
        hq_diam
    exact (hεp_dist ⟨p, hp_cube⟩ a b
      (hab.trans_le (Finset.inf'_le ε_p (Finset.mem_attach _ _)))).le
  linarith [h_lo r]

/-- **Boundary nondegeneracy for continuum-wise expansive actions**: for a continuum-wise
expansive $\mathbb{Z}^k$-action ($k \ge 1$) with expansivity constant $2c > 0$, there exists
$\delta > 0$ such that any subcontinuum $A$ with dynamical diameter in $[c, 2c]$ over $[-N, N]^k$
($N \ge 1$) has dynamical diameter strictly greater than $\delta$ on $\partial[-N, N]^k$. -/
theorem prop_contexpansive_one {k : ℕ} (hk : 1 ≤ k) {c : ℝ} {X : Type*}
    [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansiveWith k (2 * c) X) :
    ∃ δ > 0, ∀ (A : TopologicalSpace.Subcontinua X) (N : ℕ), 1 ≤ N →
      c ≤ dynDistMaxDiam (Dynamics.intCube k N) (A : Set X) →
      dynDistMaxDiam (Dynamics.intCube k N) (A : Set X) ≤ 2 * c →
      δ < dynDistMaxDiam (Dynamics.intCubeBoundary k N) (A : Set X) := by
  have hc_pos : 0 < c := by linarith [(isContinuumWiseExpansiveWith_iff.mp hexp).1]
  by_contra hnot
  push Not at hnot
  choose A N hN_ge hA_lo hA_hi hA_bdry using
    fun i : ℕ ↦ hnot (1 / ((i : ℝ) + 1)) (by positivity)
  by_cases hbdd : BddAbove (Set.range N)
  · obtain ⟨M, hM⟩ := hbdd
    let fN : ℕ → Finset.Icc 1 M := fun i ↦ ⟨N i, Finset.mem_Icc.mpr ⟨hN_ge i, hM ⟨i, rfl⟩⟩⟩
    obtain ⟨N₀, hN₀_inf⟩ := Finite.exists_infinite_fiber fN
    have hex : ∀ a : ℕ, ∃ j : ℕ, a < j ∧ N j = N₀.1 := fun a ↦ by
      obtain ⟨j, hj_mem, hj_gt⟩ := (Set.infinite_coe_iff.mp hN₀_inf).exists_gt a
      exact ⟨j, hj_gt, congrArg Subtype.val hj_mem⟩
    choose next hnext using hex
    let φ : ℕ → ℕ := Nat.rec (next 0) fun _ prev ↦ next prev
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun r ↦ (hnext (φ r)).1
    have hφ_eq : ∀ r : ℕ, N (φ r) = N₀.1 := fun r ↦ by
      cases r with | zero => exact (hnext 0).2 | succ r => exact (hnext (φ r)).2
    obtain ⟨A₀, -, ψ, hψ_strict, hA_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun r ↦ Set.mem_univ (A (φ r)))
    have hcont_cube := continuous_dynDistMaxDiam_subcontinua (X := X) (Dynamics.intCube k N₀.1)
    have hcont_bdry :=
      continuous_dynDistMaxDiam_subcontinua (X := X) (Dynamics.intCubeBoundary k N₀.1)
    have hlim_cube : c ≤ dynDistMaxDiam (Dynamics.intCube k N₀.1) (A₀ : Set X) :=
      ge_of_tendsto ((hcont_cube.tendsto A₀).comp hA_tend)
        (Filter.Eventually.of_forall fun r ↦ by
          dsimp [Function.comp_def]; rw [← hφ_eq (ψ r)]; exact hA_lo (φ (ψ r)))
    have hlim_bdry : dynDistMaxDiam (Dynamics.intCubeBoundary k N₀.1) (A₀ : Set X) ≤ 0 :=
      le_of_tendsto_of_tendsto ((hcont_bdry.tendsto A₀).comp hA_tend)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ_strict.comp hψ_strict).tendsto_atTop)
        (Filter.Eventually.of_forall fun r ↦ by
          dsimp [Function.comp_def]; rw [← hφ_eq (ψ r)]; exact hA_bdry (φ (ψ r)))
    obtain ⟨n₀, hn₀⟩ := intCubeBoundary_nonempty hk N₀.1
    have hdiam_n₀ : Metric.diam ((n₀ +ᵥ ·) '' (A₀ : Set X)) = 0 := by
      refine le_antisymm ?_ Metric.diam_nonneg
      refine (?_ : _ ≤ dynDistMaxDiam (Dynamics.intCubeBoundary k N₀.1) (A₀ : Set X)).trans
        hlim_bdry
      rw [dynDistMaxDiam_nonempty (intCubeBoundary_nonempty hk N₀.1)]
      exact Finset.le_sup' (fun m ↦ Metric.diam ((m +ᵥ ·) '' (A₀ : Set X))) hn₀
    have hcube_zero : dynDistMaxDiam (Dynamics.intCube k N₀.1) (A₀ : Set X) = 0 := by
      rw [dynDistMaxDiam_nonempty (intCube_nonempty k N₀.1)]
      refine le_antisymm
        (Finset.sup'_le _ _ fun n _ ↦ (diam_vadd_eq_zero_of_diam_eq_zero hdiam_n₀ n).le)
        (Metric.diam_nonneg.trans
          (Finset.le_sup' (fun m ↦ Metric.diam ((m +ᵥ ·) '' (A₀ : Set X)))
            (zero_mem_intCube k N₀.1)))
    linarith
  · obtain ⟨φ, hφ_strict, _⟩ := exists_strictMono_subseq_nat_ge hbdd
    let A' : ℕ → TopologicalSpace.Subcontinua X := fun r ↦ A (φ r)
    let M : ℕ → ℕ := fun r ↦ N (φ r)
    have hmax_ex : ∀ r : ℕ, ∃ n ∈ Dynamics.intCube k (M r),
        Metric.diam ((n +ᵥ ·) '' (A' r : Set X)) =
          dynDistMaxDiam (Dynamics.intCube k (M r)) (A' r : Set X) := fun r ↦ by
      rw [dynDistMaxDiam_nonempty (intCube_nonempty k (M r))]
      obtain ⟨n, hn, hsup⟩ := Finset.exists_mem_eq_sup' (intCube_nonempty k (M r))
        (fun m ↦ Metric.diam ((m +ᵥ ·) '' (A' r : Set X)))
      exact ⟨n, hn, hsup.symm⟩
    choose n hn_mem hn_eq using hmax_ex
    have hgap := eventually_intCube_interior_of_max_diam hk hc_pos hφ_strict hn_mem
      (fun r ↦ hn_eq r ▸ hA_lo (φ r)) (fun r ↦ hA_bdry (φ r))
    let B : ℕ → TopologicalSpace.Subcontinua X := fun r ↦
      subcontinuaMap (continuous_const_vadd (n r)) (A' r)
    obtain ⟨B₀, -, ψ, hψ_strict, hB_tend⟩ :=
      isCompact_univ.tendsto_subseq (fun r ↦ Set.mem_univ (B r))
    have hB₀_diam : c ≤ Metric.diam (B₀ : Set X) := by
      refine ge_of_tendsto ((continuous_diam_subcontinua.tendsto B₀).comp hB_tend)
        (Filter.Eventually.of_forall fun s ↦ ?_)
      change c ≤ Metric.diam ((B (ψ s) : Set X))
      dsimp only [B]; rw [coe_subcontinuaMap, hn_eq (ψ s)]; exact hA_lo (φ (ψ s))
    have hB₀_nontriv : (B₀ : Set X).Nontrivial := nontrivial_of_diam_pos (hc_pos.trans_le hB₀_diam)
    have hB₀_bound : ∀ m : Fin k → ℤ, Metric.diam ((m +ᵥ ·) '' (B₀ : Set X)) ≤ 2 * c := fun m ↦ by
      let l : ℕ := Finset.univ.sup fun j : Fin k ↦ (m j).natAbs
      have hm_le : ∀ j : Fin k, -(l : ℤ) ≤ m j ∧ m j ≤ l := fun j ↦ by
        have hj : (m j).natAbs ≤ l :=
          Finset.le_sup (f := fun j : Fin k ↦ (m j).natAbs) (Finset.mem_univ j)
        omega
      refine le_of_tendsto (((continuous_diam_vadd_subcontinua (X := X) m).tendsto B₀).comp hB_tend)
        ((hψ_strict.tendsto_atTop.eventually (hgap l)).mono fun s hs ↦ ?_)
      have hmn_cube : m + n (ψ s) ∈ Dynamics.intCube k (M (ψ s)) :=
        Dynamics.mem_intCube_iff.mpr fun j ↦ by
          have hj1 := hm_le j; have hj2 := hs j; rw [Pi.add_apply]; exact ⟨by linarith, by linarith⟩
      change Metric.diam ((m +ᵥ ·) '' (B (ψ s) : Set X)) ≤ 2 * c
      dsimp only [B]; rw [coe_subcontinuaMap, vadd_image_vadd_image]
      exact (dynDistMaxDiam_le_iff (intCube_nonempty k (M (ψ s)))).mp
        (hA_hi (φ (ψ s))) (m + n (ψ s)) hmn_cube
    obtain ⟨m, hm⟩ := (isContinuumWiseExpansiveWith_iff.mp hexp).2 B₀ hB₀_nontriv
    exact hm.not_ge (hB₀_bound m)

/-- **Local smallness for continuum-wise expansive actions**: for a continuum-wise expansive
$\mathbb{Z}^k$-action with expansivity constant $2c > 0$ and any $\varepsilon > 0$, there exists
$m \ge 1$ such that any subcontinuum $A$ with $\mathrm{diam}(n +ᵥ A) \le 2c$ for all
$n \in [-m, m]^k$ satisfies $\mathrm{diam}(A) < \varepsilon$. -/
theorem prop_contexpansive_two {k : ℕ} {c : ℝ} {X : Type*}
    [MetricSpace X] [CompactSpace X] [AddAction (Fin k → ℤ) X]
    [ContinuousConstVAdd (Fin k → ℤ) X]
    (hexp : IsContinuumWiseExpansiveWith k (2 * c) X) :
    ∀ {ε : ℝ}, 0 < ε → ∃ m : ℕ, 0 < m ∧
      ∀ A : TopologicalSpace.Subcontinua X,
        (∀ n ∈ Dynamics.intCube k m, Metric.diam ((n +ᵥ ·) '' (A : Set X)) ≤ 2 * c) →
        Metric.diam (A : Set X) < ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  choose A hA_cube hA_diam using fun i : ℕ ↦ hnot (i + 1) (Nat.succ_pos i)
  obtain ⟨A₀, -, φ, hφ_strict, hA_tend⟩ :=
    isCompact_univ.tendsto_subseq (fun i ↦ Set.mem_univ (A i))
  have hA₀_diam : ε ≤ Metric.diam (A₀ : Set X) :=
    ge_of_tendsto ((continuous_diam_subcontinua.tendsto A₀).comp hA_tend)
      (Filter.Eventually.of_forall fun r ↦ hA_diam (φ r))
  have hA₀_nontriv : (A₀ : Set X).Nontrivial := nontrivial_of_diam_pos (hε.trans_le hA₀_diam)
  have hA₀_bound : ∀ m : Fin k → ℤ, Metric.diam ((m +ᵥ ·) '' (A₀ : Set X)) ≤ 2 * c := fun m ↦ by
    let M : ℕ := Finset.univ.sup fun j : Fin k ↦ (m j).natAbs
    have hm_cube : ∀ i : ℕ, M ≤ i + 1 → m ∈ Dynamics.intCube k (i + 1) := fun i hi ↦
      Dynamics.mem_intCube_iff.mpr fun j ↦ by
        have hj : (m j).natAbs ≤ M :=
          Finset.le_sup (f := fun j : Fin k ↦ (m j).natAbs) (Finset.mem_univ j)
        omega
    refine le_of_tendsto (((continuous_diam_vadd_subcontinua (X := X) m).tendsto A₀).comp hA_tend)
      (Filter.eventually_atTop.mpr ⟨M, fun r hr ↦ ?_⟩)
    exact hA_cube (φ r) m (hm_cube (φ r) (hr.trans ((hφ_strict.id_le r).trans (Nat.le_succ _))))
  obtain ⟨m, hm⟩ := (isContinuumWiseExpansiveWith_iff.mp hexp).2 A₀ hA₀_nontriv
  exact hm.not_ge (hA₀_bound m)

end ContinuumExpansiveEstimates

end Papers.arxiv_2108_06308
