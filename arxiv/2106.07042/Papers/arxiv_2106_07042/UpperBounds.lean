module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kauê Cardoso, Renata Del-Vecchio, Lucas
   Portugal, Vilmar Trevisan, "Adjacency energy of hypergraphs", arXiv:2106.07042v1,
   https://arxiv.org/abs/2106.07042, DOI: https://doi.org/10.1016/j.laa.2022.04.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07042.Energy

import Papers.arxiv_2106_07042.NeverOdd
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Sharp Upper Bounds for Hypergraph Adjacency Energy

Formalization of Section 7 Part 1 ("Sharp bounds for energy", upper bounds) of Cardoso, Del-Vecchio,
Portugal, and Trevisan, *Adjacency energy of hypergraphs* (`arXiv:2106.07042v1`), under standard
Lean axioms, establishing the second spectral moment bound in terms of the Zagreb index, the
McClelland–Zagreb upper bounds and their exact equality characterizations, the Koolen–Moulton upper
bound together with the counterexample and sharp repaired equality characterization, the degree
bounds for the largest adjacency eigenvalue, and the corollary for regular uniform hypergraphs.

## Main declarations

- **Isolated-edge degree & matching orthogonality API**:
  `Hypergraph.HasIsolatedEdges.degree_le_one`,
  `Hypergraph.HasIsolatedEdges.degree_eq_one_of_not_isIsolated`,
  `Hypergraph.HasIsolatedEdges.isRegularOfDegree_one`,
  `Hypergraph.HasIsolatedEdges.transpose_mul_adjMatrix_eq_one`,
  `Hypergraph.HasIsolatedEdges.energy_eq_order`.
- **Second spectral moment & Zagreb index upper bounds**:
  `Hypergraph.sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex`,
  `Hypergraph.sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff`,
  `Hypergraph.zagrebIndex_le_maxDegree_mul_maxRank_mul_size`.
- **McClelland–Zagreb upper bounds & equality characterizations**:
  `Hypergraph.energy_le_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex`,
  `Hypergraph.sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_le`,
  `Hypergraph.energy_le_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree`,
  `Hypergraph.energy_eq_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_iff`,
  `Hypergraph.energy_eq_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree_iff`.
- **Koolen–Moulton upper bound, errata disproof & repaired equality characterization**:
  `Hypergraph.maxEigenvalue_sq_le_maxRank_sub_one_mul_zagrebIndex`,
  `Hypergraph.energy_le_maxEigenvalue_add_sqrt`, `Hypergraph.completeUniform_self_maxEigenvalue`,
  `Hypergraph.completeUniform_self_zagrebIndex`, `Hypergraph.energy_eq_maxEigenvalue_add_sqrt_iff`,
  `Hypergraph.not_forall_energy_eq_maxEigenvalue_add_sqrt_iff`.
- **Largest-eigenvalue degree bounds & regular uniform hypergraph upper bound**:
  `Hypergraph.coRank_sub_one_mul_minDegree_le_maxEigenvalue`,
  `Hypergraph.maxEigenvalue_le_maxRank_sub_one_mul_maxDegree`,
  `Hypergraph.maxEigenvalue_mem_Icc_degree_bounds`,
  `Hypergraph.IsUniform.maxEigenvalue_eq_of_isRegularOfDegree`,
  `Hypergraph.IsUniform.sub_sq_nonneg_of_isRegularOfDegree`,
  `Hypergraph.IsUniform.energy_le_of_isRegularOfDegree`.
- **Intended-domain `3`-uniform benchmarks**:
  `Hypergraph.completeUniform_three_three_upper_bounds_benchmark`,
  `Hypergraph.completeUniform_four_three_upper_bounds_benchmark`.

## Source correspondence

`Energia_hipergrafos.tex`, `\label{bounds}` (lines 718–795):
- Definition (lines 721–723): `Hypergraph.zagrebIndex` (defined in
  `Papers.arxiv_2106_07042.Defs`).
- `\label{cota-sup1}` (lines 727–750): second-moment Zagreb bound, McClelland–Zagreb bounds, and
  sharp equality characterizations (`sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex`
  through `energy_eq_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree_iff`).
- `\label{cota-sup2}` (lines 753–770): Koolen–Moulton bound, errata disproof, and repaired equality
  (`maxEigenvalue_sq_le_maxRank_sub_one_mul_zagrebIndex` through
  `not_forall_energy_eq_maxEigenvalue_add_sqrt_iff`).
- Lemma (lines 774–786) & Corollary (lines 789–792): `coRank_sub_one_mul_minDegree_le_maxEigenvalue`
  through `IsUniform.energy_le_of_isRegularOfDegree`.

## Formalization Notes

- **`\label{cota-sup2}` equality characterization (lines 756 & 769)**: The paper claims equality in
  `E(H) ≤ λ_1 + √((n - 1)[(r - 1) Z(H) - λ_1^2])` holds if and only if `H` is a `2`-graph with
  isolated edges and no isolated vertices or `H` is edgeless. In line 769, the proof overlooks
  single spanning `r`-edges `E(H) = {V(H)}` (`r ≥ 3`, i.e. `K_r^[r]`), whose adjacency eigenvalues
  are `r - 1` (with multiplicity `1`, absorbed into `λ_1`) and `-1` (with multiplicity `r - 1`), so
  `|λ_2| = ⋯ = |λ_r| = 1` does hold and equality is attained (`E(K_r^[r]) = 2(r - 1)`). We disprove
  the literal characterization on `completeUniform 3 3` in
  `Hypergraph.not_forall_energy_eq_maxEigenvalue_add_sqrt_iff` and prove the exact repaired `↔`
  characterization adding `E(H) = {V(H)}` in `Hypergraph.energy_eq_maxEigenvalue_add_sqrt_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2106_07042

open scoped _root_.Hypergraph Finset Polynomial Matrix

namespace Hypergraph

open _root_.Hypergraph

/-! ### 1. Isolated-Edge Degree, Matching Orthogonality, and Eigenvector Helpers -/

section IsolatedEdgesAndSpectrumHelpers

private lemma lagrange_sum_sq_sub {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((#s : ℝ) * (∑ i ∈ s, f i ^ 2) - (∑ i ∈ s, f i) ^ 2) := by
  have hexp : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      (#s : ℝ) * f i ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, f j ^ 2 := fun i _ ↦ by
    have h1 : ∀ j ∈ s, (f i - f j) ^ 2 = f i ^ 2 - 2 * f i * f j + f j ^ 2 := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hmid : ∑ x ∈ s, 2 * f x * ∑ j ∈ s, f j = 2 * (∑ i ∈ s, f i) ^ 2 := by
    rw [sq, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hmid]; ring

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (#s : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [lagrange_sum_sq_sub s f]

private lemma sq_sum_eq_card_mul_sum_sq_iff {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 = (#s : ℝ) * ∑ i ∈ s, f i ^ 2 ↔ ∀ i ∈ s, ∀ j ∈ s, f i = f j := by
  have hid := lagrange_sum_sq_sub s f
  refine ⟨fun heq i hi j hj ↦ ?_, fun hall ↦ ?_⟩
  · have hzero : ∑ a ∈ s, ∑ b ∈ s, (f a - f b) ^ 2 = 0 := by linarith
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg (f a - f b)).mp hzero i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ sq_nonneg (f i - f b)).mp hrow j hj))
  · have hzero : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by simp [hall i hi j hj]
    linarith

variable {V : Type*}

private lemma incEdges_eq_singleton_of_hasIsolatedEdges {H : Hypergraph V}
    (hiso : HasIsolatedEdges H) {e : Set V} (he : e ∈ E(H)) {v : V} (hv : v ∈ e) :
    H.incEdges v = {e} :=
  Set.ext fun _ ↦ ⟨fun ⟨hf, hvf⟩ ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hiso hf he hne) hvf hv,
    fun hfe ↦ hfe.symm ▸ ⟨he, hv⟩⟩

/-- In a hypergraph with isolated edges, every vertex has degree at most `1`. -/
theorem HasIsolatedEdges.degree_le_one {H : Hypergraph V} (hiso : HasIsolatedEdges H) (v : V) :
    H.degree v ≤ 1 := by
  rcases (H.incEdges v).eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · simp [degree_def, hemp]
  · rw [degree_def, incEdges_eq_singleton_of_hasIsolatedEdges hiso he.1 he.2, Set.ncard_singleton]

/-- In a hypergraph with isolated edges, any non-isolated vertex has degree `1`. -/
theorem HasIsolatedEdges.degree_eq_one_of_not_isIsolated {H : Hypergraph V}
    (hiso : HasIsolatedEdges H) {v : V} (hv : ¬ H.IsIsolated v) :
    H.degree v = 1 := by
  obtain ⟨e, he, hve⟩ : ∃ e ∈ E(H), v ∈ e := by simpa [IsIsolated] using hv
  rw [degree_def, incEdges_eq_singleton_of_hasIsolatedEdges hiso he hve, Set.ncard_singleton]

/-- A hypergraph with isolated edges and no isolated vertices in `V(H)` is `1`-regular. -/
theorem HasIsolatedEdges.isRegularOfDegree_one {H : Hypergraph V}
    (hiso : HasIsolatedEdges H) (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) :
    H.IsRegularOfDegree 1 :=
  fun v hv ↦ hiso.degree_eq_one_of_not_isIsolated (hnoiso v hv)

private lemma adjMatrix_apply_of_hasIsolatedEdges_of_mem {H : Hypergraph V}
    (hiso : HasIsolatedEdges H) {e : Set V} (he : e ∈ E(H)) {u : V(H)} (hu : (u : V) ∈ e)
    (z : V(H)) :
    adjMatrix H z u = by classical exact if z ≠ u ∧ (z : V) ∈ e then 1 else 0 := by
  classical
  by_cases hzu : z = u
  · subst hzu; simp
  · rw [adjMatrix_apply_of_ne H hzu]
    have hinc := incEdges_eq_singleton_of_hasIsolatedEdges hiso he hu
    by_cases hze : (z : V) ∈ e
    · have hset : {f ∈ E(H) | {(z : V), (u : V)} ⊆ f} = {e} := Set.ext fun f ↦
        ⟨fun ⟨hfE, hsub⟩ ↦ Set.mem_singleton_iff.mp (hinc ▸
          mem_incEdges_iff.mpr ⟨hfE, hsub (Set.mem_insert_of_mem _ rfl)⟩),
         fun hfe ↦ hfe.symm ▸ ⟨he, Set.insert_subset hze (Set.singleton_subset_iff.mpr hu)⟩⟩
      rw [ite_eq_left (by simp [hzu, hze]), setDegree_def, hset, Set.ncard_singleton, Nat.cast_one]
    · have hset : {f ∈ E(H) | {(z : V), (u : V)} ⊆ f} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun f ⟨hfE, hsub⟩ ↦ hze (Set.mem_singleton_iff.mp (hinc ▸
          mem_incEdges_iff.mpr ⟨hfE, hsub (Set.mem_insert_of_mem _ rfl)⟩) ▸
          hsub (Set.mem_insert _ _))
      rw [ite_eq_right (by simp [hze]), setDegree_def, hset, Set.ncard_empty, Nat.cast_zero]

/-- For a finite `2`-uniform hypergraph with isolated edges and no isolated vertices, the adjacency
matrix is orthogonal (`(adjMatrix H)ᵀ * adjMatrix H = 1`). -/
theorem HasIsolatedEdges.transpose_mul_adjMatrix_eq_one (H : Hypergraph V) [Fintype V(H)]
    [DecidableEq V(H)] (hu : H.IsUniform 2) (hiso : HasIsolatedEdges H)
    (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) : (adjMatrix H)ᵀ * adjMatrix H = 1 := by
  classical
  have hsym (a b : V(H)) : adjMatrix H a b = adjMatrix H b a :=
    congrFun (congrFun (isSymm_adjMatrix H).eq b) a
  have hpartner : ∀ u : V(H), ∃ y : V(H), ∀ z : V(H),
      adjMatrix H z u = if z = y then 1 else 0 := fun u ↦ by
    obtain ⟨e, he, hue⟩ : ∃ e ∈ E(H), (u : V) ∈ e := by simpa [IsIsolated] using hnoiso u.1 u.2
    obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp (by
      rw [Set.ncard_sdiff_singleton_of_mem hue, hu.ncard_eq he])
    have hye : y ∈ e \ {(u : V)} := hy.symm ▸ Set.mem_singleton y
    let y' : V(H) := ⟨y, H.mem_vertexSet_of_mem_edgeSet he hye.1⟩
    refine ⟨y', fun z ↦ ?_⟩
    rw [adjMatrix_apply_of_hasIsolatedEdges_of_mem hiso he hue z]
    have hiff : (z ≠ u ∧ (z : V) ∈ e) ↔ z = y' :=
      ⟨fun ⟨hzu, hze⟩ ↦ Subtype.ext <| Set.mem_singleton_iff.mp <| hy ▸
        (⟨hze, fun h ↦ hzu (Subtype.ext (Set.mem_singleton_iff.mp h))⟩ : (z : V) ∈ e \ {(u : V)}),
       fun h ↦ h ▸ ⟨fun h' ↦ hye.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h')), hye.1⟩⟩
    simp only [hiff]
  rw [(isSymm_adjMatrix H).eq]; ext u w
  obtain ⟨y, hy⟩ := hpartner u; obtain ⟨q, hq⟩ := hpartner y
  have h1 : adjMatrix H u y = 1 := by rw [hsym u y, hy y, ite_eq_left rfl]
  have huq : u = q := by
    rw [hq u] at h1; by_contra hne; rw [ite_eq_right hne] at h1; exact zero_ne_one h1
  subst huq
  have hsum : ∀ x : V(H), adjMatrix H u x * adjMatrix H x w =
      (if x = y then 1 else 0) * (if w = u then 1 else 0) := fun x ↦ by
    rw [hsym u x, hy x, hsym x w]
    by_cases hxy : x = y <;> [subst hxy; skip]; exacts [by rw [hq w], by simp [hxy]]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun x _ ↦ hsum x]; simp [Matrix.one_apply, eq_comm]

/-- A finite `2`-uniform hypergraph with isolated edges and no isolated vertices has energy equal
to its order `H.order`. -/
theorem HasIsolatedEdges.energy_eq_order {H : Hypergraph V} (hV : V(H).Finite)
    (hu : H.IsUniform 2) (hiso : HasIsolatedEdges H) (hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v) :
    energy H = (H.order : ℝ) := by
  classical
  let _ : Fintype V(H) := hV.fintype
  rw [energy_eq_nuclearNorm_adjMatrix H, ← Matrix.one_mul (adjMatrix H),
    Matrix.nuclearNorm_mul_orthogonal
      (HasIsolatedEdges.transpose_mul_adjMatrix_eq_one H hu hiso hnoiso),
    Matrix.nuclearNorm_one, card_vertexSet_eq_order hV]

private lemma eigenvalues_mul_inner_eigenvectorBasis {H : Hypergraph V} [Fintype V(H)]
    [DecidableEq V(H)] {x : V(H) → ℝ} {μ : ℝ} (hx : adjMatrix H *ᵥ x = μ • x) (u : V(H)) :
    (isHermitian_adjMatrix H).eigenvalues u *
        inner ℝ ((isHermitian_adjMatrix H).eigenvectorBasis u) (WithLp.toLp 2 x) =
      μ * inner ℝ ((isHermitian_adjMatrix H).eigenvectorBasis u) (WithLp.toLp 2 x) := by
  let b := (isHermitian_adjMatrix H).eigenvectorBasis
  have h1 : (b u).ofLp ⬝ᵥ (adjMatrix H *ᵥ x) = μ * ((b u).ofLp ⬝ᵥ x) := by
    rw [hx, dotProduct_smul, smul_eq_mul]
  have h2 : (b u).ofLp ⬝ᵥ (adjMatrix H *ᵥ x) =
      (isHermitian_adjMatrix H).eigenvalues u * ((b u).ofLp ⬝ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_adjMatrix H).eq]
    change (adjMatrix H *ᵥ (b u).ofLp) ⬝ᵥ x = _
    rw [(isHermitian_adjMatrix H).mulVec_eigenvectorBasis u, smul_dotProduct, smul_eq_mul]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp, dotProduct_comm]
  change (isHermitian_adjMatrix H).eigenvalues u * ((b u).ofLp ⬝ᵥ x) = μ * ((b u).ofLp ⬝ᵥ x)
  linarith

private lemma adjEigenvalues_of_equiv {H : Hypergraph V} (hV : V(H).Finite) [Fintype V(H)]
    [DecidableEq V(H)] (e : Fin (Fintype.card V(H)) ≃ V(H))
    (he : ∀ j, (isHermitian_adjMatrix H).eigenvalues (e j) =
      (isHermitian_adjMatrix H).eigenvalues₀ j) (u : V(H)) :
    adjEigenvalues H (finCongr (card_vertexSet_eq_order hV) (e.symm u)) =
      (isHermitian_adjMatrix H).eigenvalues u := by
  rw [adjEigenvalues_eq_eigenvalues₀ H, finCongr_apply, finCongr_apply, Fin.cast_cast,
    Fin.cast_eq_self, ← he (e.symm u), e.apply_symm_apply]

private lemma exists_inner_eigenvectorBasis_ne_zero {H : Hypergraph V} [Fintype V(H)]
    [DecidableEq V(H)] {x : V(H) → ℝ} (hne : x ≠ 0) :
    ∃ u : V(H), inner ℝ ((isHermitian_adjMatrix H).eigenvectorBasis u) (WithLp.toLp 2 x) ≠ 0 := by
  by_contra hall; push Not at hall
  have hrepr := (isHermitian_adjMatrix H).eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)
  simp only [hall, zero_smul, Finset.sum_const_zero] at hrepr
  exact hne (WithLp.toLp_injective 2 hrepr.symm)

private lemma exists_adjEigenvalues_eq_of_mulVec {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype V(H)] {x : V(H) → ℝ} {μ : ℝ} (hne : x ≠ 0) (hx : adjMatrix H *ᵥ x = μ • x) :
    ∃ i : Fin H.order, adjEigenvalues H i = μ := by
  classical
  obtain ⟨u, hu⟩ := exists_inner_eigenvectorBasis_ne_zero (H := H) hne
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
  exact ⟨finCongr (card_vertexSet_eq_order hV) (e.symm u),
    (adjEigenvalues_of_equiv hV e (isHermitian_adjMatrix H).eigenvalues_apply_equivOfCardEq u).trans
      (mul_right_cancel₀ hu (eigenvalues_mul_inner_eigenvectorBasis hx u))⟩

private lemma repr_smul_single_of_mulVec {H : Hypergraph V} [Fintype V(H)] [DecidableEq V(H)]
    {x : V(H) → ℝ} {μ : ℝ} (hx : adjMatrix H *ᵥ x = μ • x) {u₁ : V(H)}
    (hno : ∀ u : V(H), u ≠ u₁ → (isHermitian_adjMatrix H).eigenvalues u ≠ μ) :
    WithLp.toLp 2 x = inner ℝ ((isHermitian_adjMatrix H).eigenvectorBasis u₁) (WithLp.toLp 2 x) •
      (isHermitian_adjMatrix H).eigenvectorBasis u₁ := by
  have h := ((isHermitian_adjMatrix H).eigenvectorBasis.sum_repr' (WithLp.toLp 2 x)).symm
  rwa [Finset.sum_eq_single u₁ (fun u _ hne ↦ by
    have hv : inner ℝ ((isHermitian_adjMatrix H).eigenvectorBasis u) (WithLp.toLp 2 x) = 0 :=
      by_contra fun hnz ↦ hno u hne (mul_right_cancel₀ hnz
        (eigenvalues_mul_inner_eigenvectorBasis hx u))
    simp [hv]) (fun hm ↦ absurd (Finset.mem_univ u₁) hm)] at h

private lemma exists_ne_adjEigenvalues_eq_of_mulVec_orthog {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype V(H)] {x₁ x₂ : V(H) → ℝ} {μ : ℝ} (hne₁ : x₁ ≠ 0) (hne₂ : x₂ ≠ 0)
    (horth : x₁ ⬝ᵥ x₂ = 0) (hx₁ : adjMatrix H *ᵥ x₁ = μ • x₁)
    (hx₂ : adjMatrix H *ᵥ x₂ = μ • x₂) :
    ∃ i₁ i₂ : Fin H.order, i₁ ≠ i₂ ∧ adjEigenvalues H i₁ = μ ∧ adjEigenvalues H i₂ = μ := by
  classical
  let b := (isHermitian_adjMatrix H).eigenvectorBasis
  obtain ⟨u₁, hu₁⟩ := exists_inner_eigenvectorBasis_ne_zero (H := H) hne₁
  have hev₁ := mul_right_cancel₀ hu₁ (eigenvalues_mul_inner_eigenvectorBasis hx₁ u₁)
  obtain ⟨u₂, hne_u, hev₂⟩ :
      ∃ u₂ : V(H), u₂ ≠ u₁ ∧ (isHermitian_adjMatrix H).eigenvalues u₂ = μ := by
    by_contra hno; push Not at hno
    have hr₁ := repr_smul_single_of_mulVec hx₁ hno
    have hr₂ := repr_smul_single_of_mulVec hx₂ hno
    have hu₂ : inner ℝ (b u₁) (WithLp.toLp 2 x₂) ≠ 0 := fun h0 ↦
      hne₂ (WithLp.toLp_injective 2 (by rw [h0, zero_smul] at hr₂; exact hr₂))
    have hinn0 : inner ℝ (WithLp.toLp 2 x₁) (WithLp.toLp 2 x₂) = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
        WithLp.ofLp_toLp, dotProduct_comm, horth]
    rw [hr₁, hr₂, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      b.norm_eq_one u₁, one_pow, mul_one] at hinn0
    exact mul_ne_zero hu₁ hu₂ hinn0
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
  have hmap := (isHermitian_adjMatrix H).eigenvalues_apply_equivOfCardEq
  exact ⟨finCongr (card_vertexSet_eq_order hV) (e.symm u₁),
    finCongr (card_vertexSet_eq_order hV) (e.symm u₂),
    fun h ↦ hne_u (e.symm.injective ((finCongr _).injective h)).symm,
    (adjEigenvalues_of_equiv hV e hmap u₁).trans hev₁,
    (adjEigenvalues_of_equiv hV e hmap u₂).trans hev₂⟩

private lemma exists_adjEigenvalues_eq_zero_of_isIsolated {H : Hypergraph V} (hV : V(H).Finite)
    {v : V} (hv : v ∈ V(H)) (hiso_v : H.IsIsolated v) :
    ∃ i : Fin H.order, adjEigenvalues H i = 0 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  let v' : V(H) := ⟨v, hv⟩; let x : V(H) → ℝ := fun u ↦ if u = v' then 1 else 0
  have hdeg0 := (H.degree_eq_zero_iff_isIsolated (H.finite_incEdges hV v)).mpr hiso_v
  refine exists_adjEigenvalues_eq_of_mulVec (x := x) hV
    (fun h0 ↦ by have h1 := congrFun h0 v'; simp [x] at h1) (funext fun u ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, x, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, zero_smul, Pi.zero_apply]
  by_cases huv : u = v'
  · subst huv; exact adjMatrix_apply_self H v'
  · rw [adjMatrix_apply_of_ne H huv]
    have hle := hdeg0 ▸ setDegree_pair_comm H u.1 v ▸
      setDegree_pair_le_degree_left (H := H) hV v u.1
    simp [v', Nat.eq_zero_of_le_zero hle]

private lemma exists_adjEigenvalues_eq_neg_one_of_hasIsolatedEdges {H : Hypergraph V}
    (hV : V(H).Finite) (hiso : HasIsolatedEdges H) {e : Set V} (he : e ∈ E(H))
    (he2 : 2 ≤ e.ncard) : ∃ i : Fin H.order, adjEigenvalues H i = -1 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  obtain ⟨u, w, hu, hw, huw⟩ :=
    (Set.one_lt_ncard_iff (H.finite_of_mem_edgeSet hV he)).mp (by omega : 1 < e.ncard)
  let u' : V(H) := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu⟩
  let w' : V(H) := ⟨w, H.mem_vertexSet_of_mem_edgeSet he hw⟩
  have huw' : u' ≠ w' := fun h ↦ huw (congrArg Subtype.val h)
  let x : V(H) → ℝ := fun z ↦ (if z = u' then 1 else 0) - (if z = w' then 1 else 0)
  refine exists_adjEigenvalues_eq_of_mulVec (x := x) hV
    (fun h0 ↦ by have hval := congrFun h0 u'; simp [x, huw'] at hval) (funext fun z ↦ ?_)
  simp only [Matrix.mulVec, dotProduct, x, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  rw [adjMatrix_apply_of_hasIsolatedEdges_of_mem hiso he hu z,
    adjMatrix_apply_of_hasIsolatedEdges_of_mem hiso he hw z]
  by_cases hzu : z = u'
  · subst hzu; simp [u', huw', hu]
  · by_cases hzw : z = w'
    · subst hzw; simp [w', huw'.symm, hw]
    · by_cases hze : (z : V) ∈ e <;> simp [hzu, hzw, hze]

private noncomputable def edgeIndicator (H : Hypergraph V) (e : Set V) (z : V(H)) : ℝ :=
  by classical exact if (z : V) ∈ e then 1 else 0

private lemma mulVec_edgeIndicator_of_hasIsolatedEdges {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype V(H)] (hiso : HasIsolatedEdges H) {e : Set V} (he : e ∈ E(H)) (he1 : 1 ≤ e.ncard) :
    edgeIndicator H e ≠ 0 ∧
      adjMatrix H *ᵥ edgeIndicator H e = ((e.ncard : ℝ) - 1) • edgeIndicator H e := by
  classical
  obtain ⟨u, hu⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp he1
  let u' : V(H) := ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu⟩
  refine ⟨fun h0 ↦ by have h1 := congrFun h0 u'; simp [edgeIndicator, u', hu] at h1,
    funext fun z ↦ ?_⟩
  simp only [Matrix.mulVec, dotProduct, edgeIndicator, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ y : V(H), adjMatrix H z y * (if (y : V) ∈ e then 1 else 0) =
      if (y : V) ∈ e ∧ z ≠ y ∧ (z : V) ∈ e then 1 else 0 := fun y ↦ by
    by_cases hye : (y : V) ∈ e
    · rw [ite_eq_left hye, mul_one, adjMatrix_apply_of_hasIsolatedEdges_of_mem hiso he hye z]
      by_cases hz : z ≠ y ∧ (z : V) ∈ e <;> simp [hye, hz]
    · simp [hye]
  rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
  by_cases hze : (z : V) ∈ e
  · have hsum : (∑ y : V(H), if (y : V) ∈ e ∧ z ≠ y ∧ (z : V) ∈ e then (1 : ℝ) else 0) =
        (#(Finset.univ.filter fun y : V(H) ↦ (y : V) ∈ e ∧ y ≠ z) : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : (y : V) ∈ e ∧ y ≠ z
      · rw [ite_eq_left ⟨hy.1, hy.2.symm, hze⟩, ite_eq_left hy, Nat.cast_one]
      · rw [ite_eq_right (fun h ↦ hy ⟨h.1, h.2.1.symm⟩), ite_eq_right hy, Nat.cast_zero]
    have hsub : (e \ {(z : V)}).Finite := (H.finite_of_mem_edgeSet hV he).sdiff
    have hcard : #(Finset.univ.filter fun y : V(H) ↦ (y : V) ∈ e ∧ y ≠ z) = e.ncard - 1 := by
      rw [← Set.ncard_sdiff_singleton_of_mem hze, Set.ncard_eq_toFinset_card _ hsub]
      exact Finset.card_bij (fun y _ ↦ (y : V))
        (fun y hy ↦ let ⟨_, hye, hyz⟩ := Finset.mem_filter.mp hy
          hsub.mem_toFinset.mpr ⟨hye, fun h ↦ hyz (Subtype.ext h)⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
          let ⟨hwe, hwz⟩ := hsub.mem_toFinset.mp hw
          ⟨⟨w, H.mem_vertexSet_of_mem_edgeSet he hwe⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwe, fun h ↦ hwz (congrArg Subtype.val h)⟩,
            rfl⟩
    rw [hsum, hcard, ite_eq_left hze, mul_one, Nat.cast_sub he1, Nat.cast_one]
  · simp [hze]

private lemma exists_adjEigenvalues_eq_ncard_sub_one_of_hasIsolatedEdges {H : Hypergraph V}
    (hV : V(H).Finite) (hiso : HasIsolatedEdges H) {e : Set V} (he : e ∈ E(H))
    (he1 : 1 ≤ e.ncard) : ∃ i : Fin H.order, adjEigenvalues H i = (e.ncard : ℝ) - 1 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  obtain ⟨hne, hx⟩ := mulVec_edgeIndicator_of_hasIsolatedEdges hV hiso he he1
  exact exists_adjEigenvalues_eq_of_mulVec hV hne hx

private lemma exists_ne_adjEigenvalues_eq_of_two_isolatedEdges {H : Hypergraph V}
    (hV : V(H).Finite) (hiso : HasIsolatedEdges H) {e₁ e₂ : Set V} {r : ℕ}
    (he₁ : e₁ ∈ E(H)) (he₂ : e₂ ∈ E(H)) (hne₁₂ : e₁ ≠ e₂) (hr : 1 ≤ r)
    (hc₁ : e₁.ncard = r) (hc₂ : e₂.ncard = r) :
    ∃ i₁ i₂ : Fin H.order,
      i₁ ≠ i₂ ∧ adjEigenvalues H i₁ = (r : ℝ) - 1 ∧ adjEigenvalues H i₂ = (r : ℝ) - 1 := by
  classical
  let _ : Fintype V(H) := hV.fintype
  obtain ⟨hne₁, hx₁⟩ := mulVec_edgeIndicator_of_hasIsolatedEdges hV hiso he₁ (hc₁ ▸ hr)
  obtain ⟨hne₂, hx₂⟩ := mulVec_edgeIndicator_of_hasIsolatedEdges hV hiso he₂ (hc₂ ▸ hr)
  rw [hc₁] at hx₁; rw [hc₂] at hx₂
  have hdisj := hiso he₁ he₂ hne₁₂
  have horth : edgeIndicator H e₁ ⬝ᵥ edgeIndicator H e₂ = 0 := Finset.sum_eq_zero fun z _ ↦ by
    simp only [edgeIndicator]
    by_cases hz₁ : (z : V) ∈ e₁ <;> [simp [hz₁, Set.disjoint_left.mp hdisj hz₁]; simp [hz₁]]
  exact exists_ne_adjEigenvalues_eq_of_mulVec_orthog hV hne₁ hne₂ horth hx₁ hx₂

end IsolatedEdgesAndSpectrumHelpers

/-! ### 2. Second Spectral Moment & Zagreb Index Upper Bounds -/

section SecondMomentAndZagrebBounds

variable {V : Type*}

private lemma sum_setDegree_sq_le_nat {H : Hypergraph V} (hV : V(H).Finite) (u : V) :
    (by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2) ≤
      (by classical exact H.degree u * ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w}) := by
  classical
  rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
    rw [sq]; exact Nat.mul_le_mul_right _ (setDegree_pair_le_degree_left (H := H) hV u w)

private lemma degree_mul_sum_setDegree_le_nat {H : Hypergraph V} (hV : V(H).Finite) (u : V) :
    (by classical exact H.degree u * ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w}) ≤
      (H.maxRank - 1) * H.degree u ^ 2 := by
  classical
  exact (Nat.mul_le_mul_left (H.degree u)
    (sum_setDegree_le_maxRank_sub_one_mul_degree (H := H) hV u)).trans_eq (by ring)

private lemma edge_eq_empty_of_maxRank_eq_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hr0 : H.maxRank = 0) {e : Set V} (heE : e ∈ E(H)) : e = ∅ :=
  (Set.ncard_eq_zero (H.finite_of_mem_edgeSet hV heE)).mp (Nat.eq_zero_of_le_zero
    (hr0 ▸ H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) heE))

private lemma zagrebIndex_eq_zero_of_maxRank_eq_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hr0 : H.maxRank = 0) : zagrebIndex H = 0 := by
  rw [zagrebIndex_eq_sum (H := H) hV]; refine Finset.sum_eq_zero fun v _ ↦ ?_
  have hinc : H.incEdges v = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e ⟨heE, hve⟩ ↦
    Set.notMem_empty v (edge_eq_empty_of_maxRank_eq_zero hV hr0 heE ▸ hve)
  have hd : H.degree v = 0 := by rw [degree_def, hinc, Set.ncard_empty]
  simp [hd]

private lemma setDegree_pair_eq_zero_of_maxRank_eq_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hr0 : H.maxRank = 0) (u w : V) : setDegree H {u, w} = 0 := by
  have hset : {e ∈ E(H) | {u, w} ⊆ e} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e ⟨heE, hs⟩ ↦
    Set.notMem_empty u (edge_eq_empty_of_maxRank_eq_zero hV hr0 heE ▸ hs (Set.mem_insert u {w}))
  rw [setDegree_def, hset, Set.ncard_empty]

/-- Second spectral moment bound in terms of maximum rank and Zagreb index: for any hypergraph `H`
with finite vertex set `V(H)`,
`∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤ ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)`. -/
theorem sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex {H : Hypergraph V}
    (hV : V(H).Finite) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ≤ ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) := by
  classical
  rw [sum_adjEigenvalues_sq_eq (H := H) hV]
  rcases Nat.eq_zero_or_pos H.maxRank with hr0 | hrpos
  · rw [Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
      simp [setDegree_pair_eq_zero_of_maxRank_eq_zero hV hr0 u w],
      zagrebIndex_eq_zero_of_maxRank_eq_zero hV hr0, Nat.cast_zero, mul_zero]
  · have hnat : ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 ≤
        (H.maxRank - 1) * zagrebIndex H := by
      rw [zagrebIndex_eq_sum (H := H) hV, Finset.mul_sum]
      exact Finset.sum_le_sum fun u _ ↦
        (sum_setDegree_sq_le_nat hV u).trans (degree_mul_sum_setDegree_le_nat hV u)
    have hcast : ((∑ u ∈ hV.toFinset,
        ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 : ℕ) : ℝ) ≤
        (((H.maxRank - 1) * zagrebIndex H : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hrpos, Nat.cast_one] using
      hcast

/-- Exact equality characterization for the second spectral moment Zagreb bound: when `V(H)` is
finite and every hyperedge has cardinality at least `2`,
`∑ i, adjEigenvalues H i ^ 2 = ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)` holds if and only if
`E(H) = ∅` or `H` is `H.maxRank`-uniform with isolated edges. -/
theorem sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff {H : Hypergraph V}
    (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    ∑ i : Fin H.order, adjEigenvalues H i ^ 2 = ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) ↔
      E(H) = ∅ ∨ (H.IsUniform H.maxRank ∧ HasIsolatedEdges H) := by
  classical
  have hedgeless : E(H) = ∅ → ∑ i : Fin H.order, adjEigenvalues H i ^ 2 =
      ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) := fun hemp ↦ by
    rw [sum_adjEigenvalues_sq_eq (H := H) hV,
      Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun w _ ↦ by
        simp [setDegree_eq_zero_of_edgeSet_eq_empty (H := H) hemp],
      zagrebIndex_eq_sum (H := H) hV, Finset.sum_eq_zero fun v _ ↦ by
        have hd : H.degree v = 0 := by simp [degree_def, incEdges_def, hemp]
        simp [hd], Nat.cast_zero, mul_zero]
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · exact Or.inl hemp
    · right
      have hr2 := (hE e₀ he₀).trans
        (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₀)
      have hr1 : 1 ≤ H.maxRank := by omega
      rw [sum_adjEigenvalues_sq_eq (H := H) hV] at heq
      have hnat : ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 =
          ∑ u ∈ hV.toFinset, (H.maxRank - 1) * H.degree u ^ 2 := by
        rw [← Finset.mul_sum, ← zagrebIndex_eq_sum (H := H) hV]; apply Nat.cast_injective (R := ℝ)
        simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
          using heq
      have hu_all := (Finset.sum_eq_sum_iff_of_le fun u _ ↦
        (sum_setDegree_sq_le_nat hV u).trans (degree_mul_sum_setDegree_le_nat hV u)).mp hnat
      have hpair_eq : ∀ u ∈ V(H), ∀ w ∈ V(H), w ≠ u →
          setDegree H {u, w} ^ 2 = H.degree u * setDegree H {u, w} := fun u hu w hw hwu ↦ by
        have hstep1 : ∑ x ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, x} ^ 2 =
            ∑ x ∈ hV.toFinset.filter (· ≠ u), H.degree u * setDegree H {u, x} := by
          rw [← Finset.mul_sum]; exact le_antisymm (sum_setDegree_sq_le_nat hV u)
            ((hu_all u (hV.mem_toFinset.mpr hu)).symm ▸ degree_mul_sum_setDegree_le_nat hV u)
        exact (Finset.sum_eq_sum_iff_of_le fun x _ ↦ by
          rw [sq]; exact Nat.mul_le_mul_right _ (setDegree_pair_le_degree_left (H := H) hV u x)).mp
          hstep1 w (Finset.mem_filter.mpr ⟨hV.mem_toFinset.mpr hw, hwu⟩)
      have hiso : HasIsolatedEdges H := fun e₁ he₁ e₂ he₂ hne ↦
        Set.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
          have hsub : ∀ a ∈ E(H), ∀ b ∈ E(H), u ∈ a → u ∈ b → b ⊆ a := by
            intro a ha b hb hua hub w hwb
            by_cases hwu : w = u
            · exact hwu ▸ hua
            · have hd_pos : 0 < setDegree H {u, w} :=
                (Set.ncard_pos (finite_edges_superset (H := H) hV {u, w})).mpr
                  ⟨b, hb, Set.insert_subset hub (Set.singleton_subset_iff.mpr hwb)⟩
              have hpeq := hpair_eq u (H.mem_vertexSet_of_mem_edgeSet ha hua) w
                (H.mem_vertexSet_of_mem_edgeSet hb hwb) hwu
              rw [sq] at hpeq
              have hset_eq : {f ∈ E(H) | {u, w} ⊆ f} = H.incEdges u :=
                Set.eq_of_subset_of_ncard_le (fun f hf ↦ ⟨hf.1, hf.2 (Set.mem_insert u {w})⟩)
                  (by rw [← degree_def, ← setDegree_def, Nat.eq_of_mul_eq_mul_right hd_pos hpeq])
                  (H.finite_incEdges hV u)
              exact (hset_eq.symm ▸ mem_incEdges_iff.mpr ⟨ha, hua⟩).2 (Set.mem_insert_of_mem u rfl)
          exact hne (Set.Subset.antisymm (hsub e₂ he₂ e₁ he₁ hu₂ hu₁) (hsub e₁ he₁ e₂ he₂ hu₁ hu₂))
      have hunif : H.IsUniform H.maxRank := fun e he ↦ ⟨H.finite_of_mem_edgeSet hV he, by
        have he2 := hE e he
        obtain ⟨u, hu⟩ := (Set.ncard_pos (H.finite_of_mem_edgeSet hV he)).mp (by omega)
        have hmul_eq : H.degree u * (∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w}) =
            H.degree u * ((H.maxRank - 1) * H.degree u) := by
          have h1 := sum_setDegree_sq_le_nat hV u
          have h2 := Nat.mul_le_mul_left (H.degree u)
            (sum_setDegree_le_maxRank_sub_one_mul_degree (H := H) hV u)
          have h3 : H.degree u * ((H.maxRank - 1) * H.degree u) =
              (H.maxRank - 1) * H.degree u ^ 2 := by ring
          have h4 := hu_all u (hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hu)); omega
        have hsum_eq := Nat.eq_of_mul_eq_mul_left (H.degree_pos_of_mem_edge hV he hu) hmul_eq
        rw [sum_setDegree_pair_eq (H := H) hV u,
          show H.degree u = #(H.finite_incEdges hV u).toFinset by
            rw [degree_def, Set.ncard_eq_toFinset_card _ (H.finite_incEdges hV u)],
          mul_comm, ← smul_eq_mul, ← Finset.sum_const] at hsum_eq
        have hcard_sub := (Finset.sum_eq_sum_iff_of_le fun f hf ↦ Nat.sub_le_sub_right
          (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV)
            ((H.finite_incEdges hV u).mem_toFinset.mp hf).1) 1).mp hsum_eq e
          ((H.finite_incEdges hV u).mem_toFinset.mpr ⟨he, hu⟩)
        omega⟩
      exact ⟨hunif, hiso⟩
  · rintro (hemp | ⟨hunif, hiso⟩)
    · exact hedgeless hemp
    · rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
      · exact hedgeless hemp
      · have hr1 : 1 ≤ H.maxRank := by
          have := (hE e₀ he₀).trans
            (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₀); omega
        rw [sum_adjEigenvalues_sq_eq (H := H) hV]
        have hnat : ∑ u ∈ hV.toFinset, ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 =
            (H.maxRank - 1) * zagrebIndex H := by
          rw [zagrebIndex_eq_sum (H := H) hV, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hd1 := hiso.degree_le_one u
          have hstep1 : ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} ^ 2 =
              H.degree u * ∑ w ∈ hV.toFinset.filter (· ≠ u), setDegree H {u, w} := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hle := setDegree_pair_le_degree_left (H := H) hV u w
            interval_cases H.degree u <;> interval_cases setDegree H {u, w} <;> rfl
          rw [hstep1, IsUniform.sum_setDegree_pair_eq hunif hV u]; ring
        simpa only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
          using congrArg ((↑) : ℕ → ℝ) hnat

/-- Upper bound on the Zagreb index in terms of maximum degree, maximum rank, and size:
`zagrebIndex H ≤ H.maxDegree * H.maxRank * H.size` for every hypergraph `H` with finite `V(H)`. -/
theorem zagrebIndex_le_maxDegree_mul_maxRank_mul_size {H : Hypergraph V} (hV : V(H).Finite) :
    zagrebIndex H ≤ H.maxDegree * H.maxRank * H.size := by
  have h1 : zagrebIndex H ≤ H.maxDegree * ∑ v ∈ hV.toFinset, H.degree v := by
    rw [zagrebIndex_eq_sum (H := H) hV, Finset.mul_sum]; exact Finset.sum_le_sum fun v hv ↦ by
      rw [sq]; exact Nat.mul_le_mul_right _ (H.degree_le_maxDegree hV (hV.mem_toFinset.mp hv))
  have h2 : ∑ v ∈ hV.toFinset, H.degree v ≤ H.maxRank * H.size := by
    rw [H.sum_degree_eq_sum_ncard hV, size_def,
      Set.ncard_eq_toFinset_card E(H) (H.finite_edgeSet_of_finite_vertexSet hV), mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e he ↦ H.le_maxRank_of_mem
      (H.finite_edgeSet_of_finite_vertexSet hV)
      ((H.finite_edgeSet_of_finite_vertexSet hV).mem_toFinset.mp he)
  exact h1.trans ((Nat.mul_le_mul_left H.maxDegree h2).trans_eq (Nat.mul_assoc _ _ _).symm)

end SecondMomentAndZagrebBounds

/-! ### 3. McClelland–Zagreb Upper Bounds & Equality Characterizations -/

section McClellandZagrebBounds

variable {V : Type*}

/-- McClelland–Zagreb upper bound on hypergraph energy: for any hypergraph `H` with finite `V(H)`,
`energy H ≤ Real.sqrt ((H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ))`. -/
theorem energy_le_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex {H : Hypergraph V}
    (hV : V(H).Finite) :
    energy H ≤ Real.sqrt ((H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)) := by
  have hcs : energy H ^ 2 ≤ (H.order : ℝ) * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
    rw [energy_def]; simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
      sq_sum_le_card_mul_sum_sq Finset.univ (fun i : Fin H.order ↦ |adjEigenvalues H i|)
  have hmom := mul_le_mul_of_nonneg_left
    (sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV) (Nat.cast_nonneg H.order)
  rw [← mul_assoc] at hmom; rw [← Real.sqrt_sq (energy_nonneg H)]
  exact Real.sqrt_le_sqrt (hcs.trans hmom)

/-- Degree-rank-size comparison for the McClelland–Zagreb bound: for any hypergraph `H` with finite
`V(H)`, `√(n (r - 1) Z(H)) ≤ √(n m (r^2 - r) Δ)`. -/
theorem sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_le {H : Hypergraph V} (hV : V(H).Finite) :
    Real.sqrt ((H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)) ≤
      Real.sqrt ((H.order : ℝ) * (H.size : ℝ) * ((H.maxRank : ℝ) ^ 2 - (H.maxRank : ℝ)) *
        (H.maxDegree : ℝ)) := by
  refine Real.sqrt_le_sqrt ?_
  rcases Nat.eq_zero_or_pos H.maxRank with hr0 | hrpos
  · rw [hr0, zagrebIndex_eq_zero_of_maxRank_eq_zero hV hr0]; simp
  · have hr_nonneg : (0 : ℝ) ≤ (H.maxRank : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (H.maxRank : ℝ) := by exact_mod_cast hrpos
      linarith
    have hz : (zagrebIndex H : ℝ) ≤ (H.maxDegree : ℝ) * (H.maxRank : ℝ) * (H.size : ℝ) := by
      exact_mod_cast zagrebIndex_le_maxDegree_mul_maxRank_mul_size hV
    have hmul := mul_le_mul_of_nonneg_left hz (mul_nonneg (Nat.cast_nonneg H.order) hr_nonneg)
    linarith [show (H.order : ℝ) * ((H.maxRank : ℝ) - 1) *
        ((H.maxDegree : ℝ) * (H.maxRank : ℝ) * (H.size : ℝ)) =
        (H.order : ℝ) * (H.size : ℝ) * ((H.maxRank : ℝ) ^ 2 - (H.maxRank : ℝ)) *
          (H.maxDegree : ℝ) by ring]

/-- Structural McClelland upper bound on hypergraph energy in terms of order, size, maximum rank,
and maximum degree: for any hypergraph `H` with finite `V(H)`,
`energy H ≤ √(n m (r^2 - r) Δ)`. -/
theorem energy_le_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree {H : Hypergraph V}
    (hV : V(H).Finite) :
    energy H ≤ Real.sqrt ((H.order : ℝ) * (H.size : ℝ) * ((H.maxRank : ℝ) ^ 2 - (H.maxRank : ℝ)) *
      (H.maxDegree : ℝ)) :=
  (energy_le_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex hV).trans
    (sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_le hV)

private lemma edgeless_zagreb_and_energy_zero {H : Hypergraph V} (hV : V(H).Finite)
    (hemp : E(H) = ∅) :
    energy H = 0 ∧ zagrebIndex H = 0 ∧ H.size = 0 ∧ maxEigenvalue H = 0 := by
  have he : energy H = 0 := by
    classical
    let _ : Fintype V(H) := hV.fintype
    rw [energy_eq_nuclearNorm_adjMatrix H, adjMatrix_eq_zero_of_edgeSet_eq_empty (H := H) hemp,
      Matrix.nuclearNorm_zero]
  have hz : zagrebIndex H = 0 := by
    rw [zagrebIndex_eq_sum (H := H) hV]; refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hd : H.degree v = 0 := by simp [degree_def, incEdges_def, hemp]
    simp [hd]
  have hmax : maxEigenvalue H = 0 := by
    by_cases hpos : 0 < H.order
    · rw [maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos]
      exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        abs_nonneg (adjEigenvalues H j)).mp he ⟨0, hpos⟩ (Finset.mem_univ _))
    · rw [maxEigenvalue_def, dite_eq_right hpos]
  exact ⟨he, hz, by simp [size_def, hemp], hmax⟩

private lemma IsRegularOfDegree.minDegree_and_maxDegree_eq {H : Hypergraph V} {d : ℕ}
    (hne : V(H).Nonempty) (hreg : H.IsRegularOfDegree d) :
    H.minDegree = d ∧ H.maxDegree = d := by
  obtain ⟨v₀, hv₀⟩ := hne
  have himg : H.degree '' V(H) = {d} := Set.ext fun k ↦
    ⟨fun ⟨v, hv, hk⟩ ↦ hk.symm.trans (hreg v hv),
      fun hk ↦ ⟨v₀, hv₀, (hreg v₀ hv₀).trans hk.symm⟩⟩
  exact ⟨by rw [minDegree_def, himg, csInf_singleton],
    by rw [maxDegree_def, himg, csSup_singleton]⟩

/-- Exact equality characterization for the McClelland–Zagreb energy bound: when `V(H)` is finite
and every hyperedge has cardinality at least `2`,
`energy H = √(n (r - 1) Z(H))` holds if and only if `E(H) = ∅` or `H` is `2`-uniform with isolated
edges and no isolated vertices. -/
theorem energy_eq_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_iff {H : Hypergraph V}
    (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = Real.sqrt ((H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)) ↔
      E(H) = ∅ ∨ (H.IsUniform 2 ∧ HasIsolatedEdges H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v) := by
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · exact Or.inl hemp
    · right
      have hne : E(H) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨e₀, he₀⟩
      have hn_pos : 0 < H.order := by
        have h2 := (hE e₀ he₀).trans
          (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV)
        rw [order_def]; omega
      have hr2 := (hE e₀ he₀).trans
        (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₀)
      have hrad_nonneg : 0 ≤ (H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) := by
        have hr0 : (0 : ℝ) ≤ (H.maxRank : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (H.maxRank : ℝ) := by exact_mod_cast hr2
          linarith
        positivity
      have hsq : energy H ^ 2 =
          (H.order : ℝ) * (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)) := by
        have h := congrArg (· ^ 2) heq; rw [Real.sq_sqrt hrad_nonneg] at h; linarith
      have hcs : energy H ^ 2 ≤ (H.order : ℝ) * ∑ i : Fin H.order, adjEigenvalues H i ^ 2 := by
        rw [energy_def]; simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using
          sq_sum_le_card_mul_sum_sq Finset.univ (fun i : Fin H.order ↦ |adjEigenvalues H i|)
      have hmom := sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV
      have hn_real : (0 : ℝ) < (H.order : ℝ) := Nat.cast_pos.mpr hn_pos
      have hmom_eq : ∑ i : Fin H.order, adjEigenvalues H i ^ 2 =
          ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) := by
        nlinarith [mul_le_mul_of_nonneg_left hmom hn_real.le]
      have hall_abs := (sq_sum_eq_card_mul_sum_sq_iff Finset.univ
        (fun i : Fin H.order ↦ |adjEigenvalues H i|)).mp (by
          simpa only [Finset.card_univ, Fintype.card_fin, sq_abs, ← energy_def, hmom_eq] using hsq)
      rcases (sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff hV hE).mp hmom_eq with
        hemp | ⟨hunif, hiso⟩
      · exact False.elim (hne hemp)
      · obtain ⟨i₁, hi₁⟩ := exists_adjEigenvalues_eq_neg_one_of_hasIsolatedEdges hV hiso he₀
          (hE e₀ he₀)
        have habs_one : ∀ i : Fin H.order, |adjEigenvalues H i| = 1 := fun i ↦ by
          simpa [hi₁] using hall_abs i (Finset.mem_univ i) i₁ (Finset.mem_univ i₁)
        obtain ⟨i₂, hi₂⟩ := exists_adjEigenvalues_eq_ncard_sub_one_of_hasIsolatedEdges hV hiso he₀
          (by have := hE e₀ he₀; omega)
        have hrm1 : |(H.maxRank : ℝ) - 1| = 1 := by
          have h := habs_one i₂; rwa [hi₂, hunif.ncard_eq he₀] at h
        have hr_eq : H.maxRank = 2 := by
          have hr_ge : (2 : ℝ) ≤ (H.maxRank : ℝ) := by exact_mod_cast hr2
          rw [abs_of_nonneg (by linarith)] at hrm1
          exact_mod_cast (by linarith : (H.maxRank : ℝ) = 2)
        refine ⟨hr_eq ▸ hunif, hiso, fun v hv hiso_v ↦ ?_⟩
        obtain ⟨i₀, hi₀⟩ := exists_adjEigenvalues_eq_zero_of_isIsolated hV hv hiso_v
        have h1 := habs_one i₀; simp [hi₀] at h1
  · rintro (hemp | ⟨hu2, hiso, hnoiso⟩)
    · obtain ⟨he, hz, -, -⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hz]
    · rcases E(H).eq_empty_or_nonempty with hemp | hEne
      · obtain ⟨he, hz, -, -⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hz]
      · rw [hiso.energy_eq_order hV hu2 hnoiso, hu2.maxRank_eq hEne,
          IsRegularOfDegree.zagrebIndex_eq hV (hiso.isRegularOfDegree_one hnoiso),
          show (H.order : ℝ) * (((2 : ℕ) : ℝ) - 1) * ((H.order * 1 ^ 2 : ℕ) : ℝ) =
            (H.order : ℝ) ^ 2 by push_cast; ring, Real.sqrt_sq (Nat.cast_nonneg H.order)]

/-- Exact equality characterization for the degree-rank-size McClelland energy bound: when `V(H)`
is finite and every hyperedge has cardinality at least `2`,
`energy H = √(n m (r^2 - r) Δ)` holds if and only if `E(H) = ∅` or `H` is `2`-uniform with
isolated edges and no isolated vertices. -/
theorem energy_eq_sqrt_order_mul_size_mul_maxRank_sq_sub_mul_maxDegree_iff {H : Hypergraph V}
    (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = Real.sqrt ((H.order : ℝ) * (H.size : ℝ) *
      ((H.maxRank : ℝ) ^ 2 - (H.maxRank : ℝ)) * (H.maxDegree : ℝ)) ↔
      E(H) = ∅ ∨ (H.IsUniform 2 ∧ HasIsolatedEdges H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v) := by
  refine ⟨fun heq ↦ (energy_eq_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_iff hV hE).mp
    (le_antisymm (energy_le_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex hV)
      (heq ▸ sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_le hV)), ?_⟩
  rintro (hemp | ⟨hu2, hiso, hnoiso⟩)
  · obtain ⟨he, -, hs, -⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hs]
  · rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
    · obtain ⟨he, -, hs, -⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hs]
    · have hreg := hiso.isRegularOfDegree_one hnoiso
      obtain ⟨v₀, hv₀⟩ := (hu2.hasNonemptyEdges (by omega)) e₀ he₀
      have hmaxD := (IsRegularOfDegree.minDegree_and_maxDegree_eq
        ⟨v₀, H.mem_vertexSet_of_mem_edgeSet he₀ hv₀⟩ hreg).2
      have hhand : 2 * H.size = H.order := by
        have h := hu2.sum_degree_eq_mul_size hV
        rw [Finset.sum_congr rfl fun v hv ↦ hreg v (hV.mem_toFinset.mp hv), Finset.sum_const,
          smul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card V(H) hV, ← order_def] at h
        exact h.symm
      have hhandR : (2 : ℝ) * (H.size : ℝ) = (H.order : ℝ) := by exact_mod_cast hhand
      rw [hiso.energy_eq_order hV hu2 hnoiso, hu2.maxRank_eq ⟨e₀, he₀⟩, hmaxD,
        show (H.order : ℝ) * (H.size : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ)) * ((1 : ℕ) : ℝ) =
          (H.order : ℝ) ^ 2 by push_cast; linarith [congrArg ((H.order : ℝ) * ·) hhandR],
        Real.sqrt_sq (Nat.cast_nonneg H.order)]

end McClellandZagrebBounds

/-! ### 4. Koolen–Moulton Upper Bound, Source Discrepancy Disproof & Repaired Equality -/

section KoolenMoultonBounds

variable {V : Type*}

/-- The square of the largest adjacency eigenvalue is bounded by `(H.maxRank - 1) * zagrebIndex H`:
`maxEigenvalue H ^ 2 ≤ ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)` for finite `V(H)`. -/
theorem maxEigenvalue_sq_le_maxRank_sub_one_mul_zagrebIndex {H : Hypergraph V}
    (hV : V(H).Finite) :
    maxEigenvalue H ^ 2 ≤ ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) := by
  by_cases hpos : 0 < H.order
  · rw [maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos]
    exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (adjEigenvalues H i))
      (Finset.mem_univ ⟨0, hpos⟩)).trans
      (sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV)
  · have hVemp : V(H) = ∅ := (Set.ncard_eq_zero hV).mp (Nat.eq_zero_of_not_pos hpos)
    rw [maxEigenvalue_def, dite_eq_right hpos, zagrebIndex_eq_sum (H := H) hV,
      Set.Finite.toFinset_eq_empty.mpr hVemp]; simp

private lemma tail_energy_and_sq_of_order_pos {H : Hypergraph V} (hpos : 0 < H.order) :
    let s : Finset (Fin H.order) := Finset.univ.erase ⟨0, hpos⟩
    energy H = maxEigenvalue H + ∑ i ∈ s, |adjEigenvalues H i| ∧
      maxEigenvalue H ^ 2 + ∑ i ∈ s, |adjEigenvalues H i| ^ 2 =
        ∑ i : Fin H.order, adjEigenvalues H i ^ 2 ∧ (#s : ℝ) = (H.order : ℝ) - 1 := by
  intro s
  refine ⟨by rw [energy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hpos⟩ : Fin H.order)),
      ← maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos, abs_of_nonneg (maxEigenvalue_nonneg H)],
    by rw [maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos,
        Finset.sum_congr rfl fun i _ ↦ sq_abs (adjEigenvalues H i)]
       exact Finset.add_sum_erase Finset.univ (fun i ↦ adjEigenvalues H i ^ 2)
         (Finset.mem_univ (⟨0, hpos⟩ : Fin H.order)),
    by have hc : #s = H.order - 1 := by simp [s]
       rw [hc, Nat.cast_sub hpos, Nat.cast_one]⟩

/-- Koolen–Moulton upper bound on hypergraph energy: for any hypergraph `H` with finite `V(H)`,
`energy H ≤ maxEigenvalue H + √((n - 1) ((r - 1) Z(H) - λ_1(H)^2))`. -/
theorem energy_le_maxEigenvalue_add_sqrt {H : Hypergraph V} (hV : V(H).Finite) :
    energy H ≤ maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
      (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) := by
  by_cases hpos : 0 < H.order
  · obtain ⟨hsplit_e, hsplit_sq, hcard_s⟩ := tail_energy_and_sq_of_order_pos hpos
    let s : Finset (Fin H.order) := Finset.univ.erase ⟨0, hpos⟩
    have hcs := hcard_s ▸ sq_sum_le_card_mul_sum_sq s (fun i ↦ |adjEigenvalues H i|)
    have hn1_nonneg : (0 : ℝ) ≤ (H.order : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hpos
      linarith
    have hmom := sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV
    have hrem := mul_le_mul_of_nonneg_left
      (by linarith : ∑ i ∈ s, |adjEigenvalues H i| ^ 2 ≤
        ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2) hn1_nonneg
    have hsqrt : ∑ i ∈ s, |adjEigenvalues H i| ≤ Real.sqrt (((H.order : ℝ) - 1) *
        (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact Real.sqrt_le_sqrt (hcs.trans hrem)
    linarith
  · have hempty : IsEmpty (Fin H.order) := by rw [Nat.eq_zero_of_not_pos hpos]; infer_instance
    rw [show energy H = 0 by rw [energy_def]; exact Finset.sum_eq_zero fun i _ ↦ hempty.elim i]
    exact add_nonneg (maxEigenvalue_nonneg H) (Real.sqrt_nonneg _)

private lemma completeUniform_self_edgeSet_eq_singleton {n : ℕ} :
    E(completeUniform n n) = {Set.univ} := Set.ext fun s ↦ by
  simp only [mem_completeUniform_edgeSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hc ↦ Set.eq_of_subset_of_ncard_le (Set.subset_univ s) (by simp [hc]),
    fun hs ↦ hs ▸ by simp⟩

private lemma completeUniform_self_isRegularOfDegree_one {n : ℕ} :
    (completeUniform n n).IsRegularOfDegree 1 := fun v _ ↦ by
  have hinc : (completeUniform n n).incEdges v = {Set.univ} := Set.ext fun s ↦ by
    simp only [mem_incEdges_iff, completeUniform_self_edgeSet_eq_singleton, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ trivial⟩⟩
  rw [degree_def, hinc, Set.ncard_singleton]

/-- Largest adjacency eigenvalue of `completeUniform n n` (`1 ≤ n`):
`maxEigenvalue (completeUniform n n) = n - 1`. -/
theorem completeUniform_self_maxEigenvalue {n : ℕ} (hn : 1 ≤ n) :
    maxEigenvalue (completeUniform n n) = (n : ℝ) - 1 := by
  have hpos : 0 < (completeUniform n n).order := by simp; omega
  have hev := eval_charpoly_adjEigenvalues (completeUniform n n) ⟨0, hpos⟩
  rw [← maxEigenvalue_eq_adjEigenvalues_zero (H := completeUniform n n) hpos,
    completeUniform_self_charpoly hn] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one] at hev
  have hpos_one : 0 < (maxEigenvalue (completeUniform n n) + 1) ^ (n - 1) :=
    pow_pos (by linarith [maxEigenvalue_nonneg (completeUniform n n)]) _
  exact (mul_eq_zero.mp hev).elim sub_eq_zero.mp fun h2 ↦ False.elim (hpos_one.ne' h2)

/-- Zagreb index of `completeUniform n n`: `zagrebIndex (completeUniform n n) = n`. -/
theorem completeUniform_self_zagrebIndex (n : ℕ) : zagrebIndex (completeUniform n n) = n := by
  simpa using IsRegularOfDegree.zagrebIndex_eq
    (Set.toFinite V(completeUniform n n)) completeUniform_self_isRegularOfDegree_one

private noncomputable def isoCompleteUniformSelfOfEdgeSetSingleton {H : Hypergraph V}
    (hV : V(H).Finite) (hEV : E(H) = {V(H)}) : H.Iso (completeUniform H.order H.order) where
  toEquiv := by
    have : Finite V(H) := hV.to_subtype
    exact (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, ← order_def])).trans
      ⟨fun i ↦ ⟨i, trivial⟩, Subtype.val, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  map_edgeSet' := by
    rw [hEV, Set.image_singleton, completeUniform_self_edgeSet_eq_singleton]; congr 1
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
    rw [ncard_mapSet _ Set.Subset.rfl, ← order_def]; simp

/-- Sharp repaired equality characterization for the Koolen–Moulton upper bound: when `V(H)` is
finite and every hyperedge has cardinality at least `2`,
`energy H = maxEigenvalue H + √((n - 1) ((r - 1) Z(H) - λ_1(H)^2))` holds if and only if
`E(H) = ∅`, or `H` is `2`-uniform with isolated edges and no isolated vertices, or `E(H) = {V(H)}`
(a single spanning hyperedge). -/
theorem energy_eq_maxEigenvalue_add_sqrt_iff {H : Hypergraph V}
    (hV : V(H).Finite) (hE : ∀ e ∈ E(H), 2 ≤ e.ncard) :
    energy H = maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
      (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) ↔
      E(H) = ∅ ∨ (H.IsUniform 2 ∧ HasIsolatedEdges H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v) ∨
        E(H) = {V(H)} := by
  constructor
  · intro heq
    rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₁, he₁⟩
    · exact Or.inl hemp
    · right
      have hne : E(H) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨e₁, he₁⟩
      have hn2 : 2 ≤ H.order := order_def H ▸
        (hE e₁ he₁).trans (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₁) hV)
      have hpos : 0 < H.order := by omega
      have hr2 := (hE e₁ he₁).trans
        (H.le_maxRank_of_mem (H.finite_edgeSet_of_finite_vertexSet hV) he₁)
      obtain ⟨hsplit_e, hsplit_sq, hcard_s⟩ := tail_energy_and_sq_of_order_pos hpos
      let i₀ : Fin H.order := ⟨0, hpos⟩; let s : Finset (Fin H.order) := Finset.univ.erase i₀
      have hn1_pos : (0 : ℝ) < (H.order : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
        linarith
      have hdiff_nonneg := sub_nonneg.mpr (maxEigenvalue_sq_le_maxRank_sub_one_mul_zagrebIndex hV)
      have htail_eq : ∑ i ∈ s, |adjEigenvalues H i| = Real.sqrt (((H.order : ℝ) - 1) *
          (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) := by linarith
      have hsq : (∑ i ∈ s, |adjEigenvalues H i|) ^ 2 = ((H.order : ℝ) - 1) *
          (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2) := by
        have h := congrArg (· ^ 2) htail_eq
        rwa [Real.sq_sqrt (mul_nonneg hn1_pos.le hdiff_nonneg)] at h
      have hcs := hcard_s ▸ sq_sum_le_card_mul_sum_sq s (fun i ↦ |adjEigenvalues H i|)
      have hmom := sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV
      have htail_sq_eq : ∑ i ∈ s, |adjEigenvalues H i| ^ 2 =
          ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2 := by
        have hle : ∑ i ∈ s, |adjEigenvalues H i| ^ 2 ≤
            ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hle hn1_pos.le]
      rcases (sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff hV hE).mp
        (by linarith) with hemp | ⟨hunif, hiso⟩
      · exact False.elim (hne hemp)
      · have hall_s := (sq_sum_eq_card_mul_sum_sq_iff s
          (fun i ↦ |adjEigenvalues H i|)).mp (by rw [hcard_s, htail_sq_eq, hsq])
        obtain ⟨k₁, hk₁⟩ := exists_adjEigenvalues_eq_neg_one_of_hasIsolatedEdges hV hiso he₁
          (hE e₁ he₁)
        have hk₁_ne : k₁ ≠ i₀ := fun h ↦ by
          have h0 := maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos ▸ maxEigenvalue_nonneg H
          change k₁ = ⟨0, hpos⟩ at h; rw [← h, hk₁] at h0; linarith
        have habs_s : ∀ i ∈ s, |adjEigenvalues H i| = 1 := fun i hi ↦ by
          simpa [hk₁] using hall_s i hi k₁ (Finset.mem_erase.mpr ⟨hk₁_ne, Finset.mem_univ k₁⟩)
        have hmax_pos : 0 < maxEigenvalue H := by
          by_contra hle; push Not at hle
          have hrem_nonpos : ∑ i ∈ Finset.univ.erase k₁, adjEigenvalues H i ≤ 0 :=
            Finset.sum_nonpos fun i _ ↦ (adjEigenvalues_le_maxEigenvalue (H := H) i).trans hle
          have hsum_eq := Finset.add_sum_erase Finset.univ (adjEigenvalues H) (Finset.mem_univ k₁)
          rw [sum_adjEigenvalues_eq_zero H, hk₁] at hsum_eq; linarith
        have hnoiso : ∀ v ∈ V(H), ¬ H.IsIsolated v := fun v hv hiso_v ↦ by
          obtain ⟨j, hj⟩ := exists_adjEigenvalues_eq_zero_of_isIsolated hV hv hiso_v
          by_cases hj0 : j = i₀
          · rw [maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos] at hmax_pos
            change j = ⟨0, hpos⟩ at hj0; rw [← hj0, hj] at hmax_pos; exact lt_irrefl 0 hmax_pos
          · have h1 := habs_s j (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩); simp [hj] at h1
        by_cases hsingle : ∀ e ∈ E(H), e = e₁
        · right
          have hE_eq : E(H) = {e₁} := Set.ext fun e ↦
            ⟨fun he ↦ Set.mem_singleton_iff.mpr (hsingle e he),
              fun he ↦ Set.mem_singleton_iff.mp he ▸ he₁⟩
          have he₁_eq : e₁ = V(H) := Set.Subset.antisymm (H.subset_vertexSet_of_mem_edgeSet he₁)
            fun v hv ↦ by
              obtain ⟨e, he, hve⟩ : ∃ e ∈ E(H), v ∈ e := by simpa [IsIsolated] using hnoiso v hv
              rwa [hsingle e he] at hve
          rwa [he₁_eq] at hE_eq
        · left; push Not at hsingle; obtain ⟨e₂, he₂, hne₂₁⟩ := hsingle
          obtain ⟨j₁, j₂, hj_ne, hj₁, hj₂⟩ := exists_ne_adjEigenvalues_eq_of_two_isolatedEdges
            hV hiso he₁ he₂ hne₂₁.symm (by omega) (hunif.ncard_eq he₁) (hunif.ncard_eq he₂)
          obtain ⟨j, hj_mem, hj_val⟩ : ∃ j ∈ s, adjEigenvalues H j = (H.maxRank : ℝ) - 1 := by
            by_cases h1 : j₁ = i₀
            · exact ⟨j₂, Finset.mem_erase.mpr ⟨fun h2 ↦ hj_ne (h1.trans h2.symm),
                Finset.mem_univ j₂⟩, hj₂⟩
            · exact ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j₁⟩, hj₁⟩
          have hrm1 : |(H.maxRank : ℝ) - 1| = 1 := hj_val ▸ habs_s j hj_mem
          have hr_eq : H.maxRank = 2 := by
            have hr_ge : (2 : ℝ) ≤ (H.maxRank : ℝ) := by exact_mod_cast hr2
            rw [abs_of_nonneg (by linarith)] at hrm1
            exact_mod_cast (by linarith : (H.maxRank : ℝ) = 2)
          exact ⟨hr_eq ▸ hunif, hiso, hnoiso⟩
  · rintro (hemp | ⟨hu2, hiso, hnoiso⟩ | hEV)
    · obtain ⟨he, hz, -, hmax⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hz, hmax]
    · rcases E(H).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
      · obtain ⟨he, hz, -, hmax⟩ := edgeless_zagreb_and_energy_zero hV hemp; simp [he, hz, hmax]
      · have hn1 : 1 ≤ H.order := by
          have h := (hE e₀ he₀).trans
            (Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he₀) hV)
          rw [order_def]; omega
        have hm1 : (0 : ℝ) ≤ (H.order : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn1
          linarith
        let S : ℝ := ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)
        have hS := sub_nonneg.mpr (maxEigenvalue_sq_le_maxRank_sub_one_mul_zagrebIndex hV)
        have hkm_le_mc : maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
            (S - maxEigenvalue H ^ 2)) ≤ Real.sqrt ((H.order : ℝ) * S) := by
          rw [← Real.sqrt_sq (add_nonneg (maxEigenvalue_nonneg H) (Real.sqrt_nonneg _))]
          refine Real.sqrt_le_sqrt ?_; rw [Real.sqrt_mul hm1]
          set a := maxEigenvalue H; set m := Real.sqrt ((H.order : ℝ) - 1)
          set b := Real.sqrt (S - a ^ 2)
          have hdiff : (H.order : ℝ) * S - (a + m * b) ^ 2 = (m * a - b) ^ 2 :=
            calc (H.order : ℝ) * S - (a + m * b) ^ 2
              _ = (1 + m ^ 2) * (a ^ 2 + b ^ 2) - (a + m * b) ^ 2 := by
                rw [Real.sq_sqrt hm1, Real.sq_sqrt hS]; ring
              _ = (m * a - b) ^ 2 := by ring
          nlinarith [sq_nonneg (m * a - b)]
        have hmc_eq : energy H = Real.sqrt ((H.order : ℝ) * S) := by
          simpa [S, mul_assoc] using
            (energy_eq_sqrt_order_mul_maxRank_sub_one_mul_zagrebIndex_iff hV hE).mpr
              (Or.inr ⟨hu2, hiso, hnoiso⟩)
        exact le_antisymm (energy_le_maxEigenvalue_add_sqrt hV) (hmc_eq ▸ hkm_le_mc)
    · have hn2 : 2 ≤ H.order := by rw [order_def]; exact hE V(H) (by simp [hEV])
      have hn1 : 1 ≤ H.order := by omega
      let φ := isoCompleteUniformSelfOfEdgeSetSingleton hV hEV
      rw [Iso.energy_eq φ, Iso.maxEigenvalue_eq φ, Iso.maxRank_eq φ, Iso.zagrebIndex_eq φ,
        completeUniform_self_energy hn1, completeUniform_self_maxEigenvalue hn1,
        completeUniform_self_zagrebIndex,
        (isUniform_completeUniform H.order H.order).maxRank_eq
          ⟨Set.univ, by simp [completeUniform_self_edgeSet_eq_singleton]⟩]
      have hn_sub : (0 : ℝ) ≤ (H.order : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hn2
        linarith
      rw [show ((H.order : ℝ) - 1) *
          (((H.order : ℝ) - 1) * (H.order : ℝ) - ((H.order : ℝ) - 1) ^ 2) =
          ((H.order : ℝ) - 1) ^ 2 by ring, Real.sqrt_sq hn_sub]; ring

/-- Disproof of the unamended Koolen–Moulton equality characterization omitting single spanning
hyperedges, witnessed on `completeUniform 3 3`: equality holds (`4 = 2 + 2`), yet
`completeUniform 3 3` is neither edgeless nor `2`-uniform. -/
theorem not_forall_energy_eq_maxEigenvalue_add_sqrt_iff :
    ¬ ∀ (n : ℕ) (H : Hypergraph (Fin n)), (∀ e ∈ E(H), 2 ≤ e.ncard) →
      (energy H = maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
        (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) ↔
        E(H) = ∅ ∨ (H.IsUniform 2 ∧ HasIsolatedEdges H ∧ ∀ v ∈ V(H), ¬ H.IsIsolated v)) := by
  intro hall; let H := completeUniform 3 3
  have hE : ∀ e ∈ E(H), 2 ≤ e.ncard := fun e he ↦ by
    have := (isUniform_completeUniform 3 3).ncard_eq he; omega
  have heq := (energy_eq_maxEigenvalue_add_sqrt_iff (Set.toFinite V(H)) hE).mpr
    (Or.inr (Or.inr completeUniform_self_edgeSet_eq_singleton))
  have hmem : (Set.univ : Set (Fin 3)) ∈ E(H) := by
    simp [H, completeUniform_self_edgeSet_eq_singleton]
  rcases (hall 3 H hE).mp heq with hemp | ⟨hu2, -, -⟩
  · exact Set.notMem_empty _ (hemp ▸ hmem)
  · have hc2 := hu2.ncard_eq hmem; have hc3 := (isUniform_completeUniform 3 3).ncard_eq hmem; omega

end KoolenMoultonBounds

/-! ### 5. Degree Bounds for Largest Eigenvalue & Regular Uniform Upper Bound -/

section MaxEigenvalueDegreeBounds

variable {V : Type*}

private lemma sum_adjMatrix_row_eq_sum_setDegree {H : Hypergraph V} (hV : V(H).Finite)
    [Fintype V(H)] (u : V(H)) :
    ∑ w : V(H), adjMatrix H u w =
      by classical exact ∑ w ∈ hV.toFinset.filter (· ≠ u.1), (setDegree H {u.1, w} : ℝ) := by
  classical
  have hbij : hV.toFinset =
      (Finset.univ : Finset V(H)).map ⟨Subtype.val, Subtype.val_injective⟩ := by ext x; simp
  rw [hbij, Finset.filter_map, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Function.comp_apply]
  rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwu : (w : V) = (u : V)
  · have hwueq : w = u := Subtype.ext hwu; subst hwueq; simp
  · rw [ite_eq_left hwu, adjMatrix_apply_of_ne H (fun h ↦ hwu (congrArg Subtype.val h).symm)]

/-- Lower bound on the largest adjacency eigenvalue in terms of co-rank and minimum degree:
`((coRank H : ℝ) - 1) * (H.minDegree : ℝ) ≤ maxEigenvalue H` for every hypergraph `H` with finite
`V(H)`. -/
theorem coRank_sub_one_mul_minDegree_le_maxEigenvalue {H : Hypergraph V} (hV : V(H).Finite) :
    ((coRank H : ℝ) - 1) * (H.minDegree : ℝ) ≤ maxEigenvalue H := by
  rcases V(H).eq_empty_or_nonempty with hVemp | hVne
  · simp only [minDegree_def, hVemp, Set.image_empty, Nat.sInf_empty, Nat.cast_zero, mul_zero]
    exact maxEigenvalue_nonneg H
  · rcases Nat.eq_zero_or_pos (coRank H) with hs0 | hspos
    · rw [hs0, Nat.cast_zero]
      exact (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)).trans
        (maxEigenvalue_nonneg H)
    · classical
      let _ : Fintype V(H) := hV.fintype
      let x : V(H) → ℝ := fun _ ↦ 1
      have hray := quadForm_le_maxEigenvalue_mul_sum_sq H x
      rw [show ∑ u : V(H), x u ^ 2 = (H.order : ℝ) by simp [x, card_vertexSet_eq_order hV]] at hray
      have hquad_lo : (((coRank H : ℝ) - 1) * (H.minDegree : ℝ)) * (H.order : ℝ) ≤
          x ⬝ᵥ (adjMatrix H *ᵥ x) := by
        rw [show (((coRank H : ℝ) - 1) * (H.minDegree : ℝ)) * (H.order : ℝ) =
            ∑ _u : V(H), ((coRank H : ℝ) - 1) * (H.minDegree : ℝ) by
          rw [Finset.sum_const, Finset.card_univ, card_vertexSet_eq_order hV, nsmul_eq_mul,
            mul_comm], dotProduct]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        simp only [x, one_mul, Matrix.mulVec, dotProduct, mul_one]
        rw [sum_adjMatrix_row_eq_sum_setDegree hV u]
        have hnat := (Nat.mul_le_mul_left _ (H.minDegree_le_degree u.2)).trans
          (coRank_sub_one_mul_degree_le_sum_setDegree (H := H) hV u.1)
        have hcast : (((coRank H - 1) * H.minDegree : ℕ) : ℝ) ≤
            ((∑ w ∈ hV.toFinset.filter (· ≠ u.1), setDegree H {u.1, w} : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa only [Nat.cast_mul, Nat.cast_sub hspos, Nat.cast_one, Nat.cast_sum] using hcast
      exact le_of_mul_le_mul_right (hquad_lo.trans hray)
        (order_def H ▸ Nat.cast_pos.mpr ((Set.ncard_pos hV).mpr hVne))

/-- Upper bound on the largest adjacency eigenvalue in terms of maximum rank and maximum degree:
`maxEigenvalue H ≤ ((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ)` for every hypergraph `H` with finite
`V(H)`. -/
theorem maxEigenvalue_le_maxRank_sub_one_mul_maxDegree {H : Hypergraph V} (hV : V(H).Finite) :
    maxEigenvalue H ≤ ((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ) := by
  classical
  rcases V(H).eq_empty_or_nonempty with hVemp | ⟨v₀, hv₀⟩
  · have hn0 : H.order = 0 := by rw [order_def, hVemp, Set.ncard_empty]
    rw [maxEigenvalue_def, dite_eq_right (by omega)]; simp [maxDegree_def, hVemp]
  · let _ : Fintype V(H) := hV.fintype
    have hpos : 0 < H.order := (Set.ncard_pos hV).mpr ⟨v₀, hv₀⟩
    rcases Nat.eq_zero_or_pos H.maxRank with hr0 | hrpos
    · have hreg0 : H.IsRegularOfDegree 0 := fun v hv ↦ by
        have hz := zagrebIndex_eq_sum (H := H) hV ▸ zagrebIndex_eq_zero_of_maxRank_eq_zero hV hr0
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          Nat.zero_le (H.degree u ^ 2)).mp hz v (hV.mem_toFinset.mpr hv))
      have hadj0 : adjMatrix H = 0 := by
        ext i j; rw [adjMatrix_apply, Matrix.zero_apply]
        split_ifs <;> [rfl; simp [setDegree_pair_eq_zero_of_maxRank_eq_zero hV hr0]]
      have he0 : energy H = 0 := by
        rw [energy_eq_nuclearNorm_adjMatrix H, hadj0, Matrix.nuclearNorm_zero]
      have hmax0 : maxEigenvalue H = 0 := maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos ▸
        abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          abs_nonneg (adjEigenvalues H j)).mp he0 ⟨0, hpos⟩ (Finset.mem_univ _))
      rw [hmax0, (IsRegularOfDegree.minDegree_and_maxDegree_eq ⟨v₀, hv₀⟩ hreg0).2, Nat.cast_zero,
        mul_zero]
    · let j₀ : Fin (Fintype.card V(H)) := finCongr (card_vertexSet_eq_order hV).symm ⟨0, hpos⟩
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V(H)))
      let b := (isHermitian_adjMatrix H).eigenvectorBasis; let x : V(H) → ℝ := (b (e j₀)).ofLp
      have hx_norm : ∑ u : V(H), x u ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) (EuclideanSpace.norm_eq (b (e j₀)) ▸ b.norm_eq_one (e j₀))
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
        simpa only [Real.norm_eq_abs, sq_abs, x] using hsq
      have hx_eig : adjMatrix H *ᵥ x = maxEigenvalue H • x := by
        have h := (isHermitian_adjMatrix H).eigenvalues_apply_equivOfCardEq j₀ ▸
          (isHermitian_adjMatrix H).mulVec_eigenvectorBasis (e j₀)
        have hev : (isHermitian_adjMatrix H).eigenvalues₀ j₀ = maxEigenvalue H := by
          rw [maxEigenvalue_eq_adjEigenvalues_zero (H := H) hpos, adjEigenvalues_eq_eigenvalues₀ H]
        simpa only [hev, x] using h
      obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image (Finset.univ : Finset V(H))
        (fun u ↦ |x u|) ⟨⟨v₀, hv₀⟩, Finset.mem_univ _⟩
      have hxv_pos : 0 < |x v| := by
        by_contra hle; push Not at hle
        have hx0 : ∀ u : V(H), x u = 0 := fun u ↦
          abs_eq_zero.mp (le_antisymm ((hv_max u (Finset.mem_univ u)).trans hle) (abs_nonneg _))
        simp [hx0] at hx_norm
      have habs_eq : maxEigenvalue H * |x v| = |∑ u : V(H), adjMatrix H v u * x u| := by
        have hm : ∑ u : V(H), adjMatrix H v u * x u = maxEigenvalue H * x v := congrFun hx_eig v
        rw [hm, abs_mul, abs_of_nonneg (maxEigenvalue_nonneg H)]
      have htri : |∑ u : V(H), adjMatrix H v u * x u| ≤ (∑ u : V(H), adjMatrix H v u) * |x v| := by
        rw [Finset.sum_mul]; refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun u _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (adjMatrix_apply_nonneg H v u)]
        exact mul_le_mul_of_nonneg_left (hv_max u (Finset.mem_univ u))
          (adjMatrix_apply_nonneg H v u)
      have hrow_le : ∑ u : V(H), adjMatrix H v u ≤ ((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ) := by
        rw [sum_adjMatrix_row_eq_sum_setDegree hV v]
        have hnat := (sum_setDegree_le_maxRank_sub_one_mul_degree (H := H) hV v.1).trans
          (Nat.mul_le_mul_left _ (H.degree_le_maxDegree hV v.2))
        have hcast : ((∑ w ∈ hV.toFinset.filter (· ≠ v.1), setDegree H {v.1, w} : ℕ) : ℝ) ≤
            (((H.maxRank - 1) * H.maxDegree : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hrpos, Nat.cast_one] using hcast
      exact (le_of_mul_le_mul_right (habs_eq.trans_le htri) hxv_pos).trans hrow_le

/-- Combined degree-rank interval bound `(s - 1) δ ≤ λ_1(H) ≤ (r - 1) Δ` for the largest adjacency
eigenvalue of any hypergraph `H` with finite `V(H)`. -/
theorem maxEigenvalue_mem_Icc_degree_bounds {H : Hypergraph V} (hV : V(H).Finite) :
    maxEigenvalue H ∈ Set.Icc (((coRank H : ℝ) - 1) * (H.minDegree : ℝ))
      (((H.maxRank : ℝ) - 1) * (H.maxDegree : ℝ)) :=
  ⟨coRank_sub_one_mul_minDegree_le_maxEigenvalue hV,
    maxEigenvalue_le_maxRank_sub_one_mul_maxDegree hV⟩

private lemma IsRegularOfDegree.nonempty_edges_of_pos {H : Hypergraph V} {d : ℕ}
    (hV : V(H).Finite) (hne : V(H).Nonempty) (hd_pos : 0 < d) (hreg : H.IsRegularOfDegree d) :
    E(H).Nonempty := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hd : 0 < H.degree v₀ := by rw [hreg v₀ hv₀]; exact hd_pos
  obtain ⟨e, he⟩ := (Set.ncard_pos (H.finite_incEdges hV v₀)).mp (degree_def H v₀ ▸ hd)
  exact ⟨e, he.1⟩

private lemma IsUniform.edgeSet_eq_empty_of_isRegularOfDegree_zero {H : Hypergraph V} {r : ℕ}
    (hV : V(H).Finite) (hr : 1 ≤ r) (hu : H.IsUniform r) (hreg : H.IsRegularOfDegree 0) :
    E(H) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
    obtain ⟨v, hv⟩ := hu.hasNonemptyEdges hr e he
    have hd := H.degree_pos_of_mem_edge hV he hv
    rw [hreg v (H.mem_vertexSet_of_mem_edgeSet he hv)] at hd; omega

/-- On a finite nonempty `r`-uniform `d`-regular hypergraph (`1 ≤ r`), the largest adjacency
eigenvalue equals `(r - 1) * d`. -/
theorem IsUniform.maxEigenvalue_eq_of_isRegularOfDegree {H : Hypergraph V} {r d : ℕ}
    (hV : V(H).Finite) (hne : V(H).Nonempty) (hr : 1 ≤ r)
    (hu : H.IsUniform r) (hreg : H.IsRegularOfDegree d) :
    maxEigenvalue H = ((r : ℝ) - 1) * (d : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · obtain ⟨-, -, -, hmax⟩ := edgeless_zagreb_and_energy_zero hV
      (IsUniform.edgeSet_eq_empty_of_isRegularOfDegree_zero hV hr hu hreg)
    simp [hmax]
  · have hEne := IsRegularOfDegree.nonempty_edges_of_pos hV hne hd_pos hreg
    obtain ⟨hminD, hmaxD⟩ := IsRegularOfDegree.minDegree_and_maxDegree_eq hne hreg
    obtain ⟨hlo, hhi⟩ := maxEigenvalue_mem_Icc_degree_bounds hV
    rw [IsUniform.coRank_eq hu hEne, hminD] at hlo; rw [hu.maxRank_eq hEne, hmaxD] at hhi
    exact le_antisymm hhi hlo

/-- Nonnegativity of the Koolen–Moulton inner radicand `(r - 1) n d^2 - (r - 1)^2 d^2` for any
finite nonempty `r`-uniform `d`-regular hypergraph (`1 ≤ r`). -/
theorem IsUniform.sub_sq_nonneg_of_isRegularOfDegree {H : Hypergraph V} {r d : ℕ}
    (hV : V(H).Finite) (hne : V(H).Nonempty) (hr : 1 ≤ r)
    (hu : H.IsUniform r) (hreg : H.IsRegularOfDegree d) :
    0 ≤ ((r : ℝ) - 1) * (H.order : ℝ) * (d : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · simp
  · obtain ⟨e, he⟩ := IsRegularOfDegree.nonempty_edges_of_pos hV hne hd_pos hreg
    have hr_le : r ≤ H.order :=
      order_def H ▸ hu.ncard_eq he ▸ Set.ncard_le_ncard (H.subset_vertexSet_of_mem_edgeSet he) hV
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hn_real : (r : ℝ) ≤ (H.order : ℝ) := by exact_mod_cast hr_le
    rw [show ((r : ℝ) - 1) * (H.order : ℝ) * (d : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 =
      ((r : ℝ) - 1) * ((H.order : ℝ) - ((r : ℝ) - 1)) * (d : ℝ) ^ 2 by ring]
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)

/-- Upper bound on the adjacency energy of a finite `r`-uniform `d`-regular hypergraph (`1 ≤ r`):
`energy H ≤ (r - 1) d + √((n - 1) ((r - 1) n d^2 - (r - 1)^2 d^2))`. -/
theorem IsUniform.energy_le_of_isRegularOfDegree {H : Hypergraph V} {r d : ℕ}
    (hV : V(H).Finite) (hr : 1 ≤ r) (hu : H.IsUniform r) (hreg : H.IsRegularOfDegree d) :
    energy H ≤ ((r : ℝ) - 1) * (d : ℝ) + Real.sqrt (((H.order : ℝ) - 1) *
      (((r : ℝ) - 1) * (H.order : ℝ) * (d : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2)) := by
  rcases V(H).eq_empty_or_nonempty with hVemp | hne
  · have hn0 : H.order = 0 := by rw [order_def, hVemp, Set.ncard_empty]
    have hempty : IsEmpty (Fin H.order) := by rw [hn0]; infer_instance
    have hr0 : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    rw [show energy H = 0 by rw [energy_def]; exact Finset.sum_eq_zero fun i _ ↦ hempty.elim i]
    exact add_nonneg (mul_nonneg hr0 (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)
  · rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · obtain ⟨he, -, -, -⟩ := edgeless_zagreb_and_energy_zero hV
        (IsUniform.edgeSet_eq_empty_of_isRegularOfDegree_zero hV hr hu hreg)
      simp [he]
    · have hkm := energy_le_maxEigenvalue_add_sqrt (H := H) hV
      rw [IsUniform.maxEigenvalue_eq_of_isRegularOfDegree hV hne hr hu hreg,
        hu.maxRank_eq (IsRegularOfDegree.nonempty_edges_of_pos hV hne hd_pos hreg),
        IsRegularOfDegree.zagrebIndex_eq hV hreg] at hkm
      rwa [show (((r : ℝ) - 1) * ((H.order * d ^ 2 : ℕ) : ℝ) - (((r : ℝ) - 1) * (d : ℝ)) ^ 2) =
        ((r : ℝ) - 1) * (H.order : ℝ) * (d : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2 * (d : ℝ) ^ 2 by
        push_cast; ring] at hkm

end MaxEigenvalueDegreeBounds

/-! ### 6. Intended-Domain Non-Vacuity Benchmarks (`completeUniform 3 3` & `completeUniform 4 3`) -/

section NonVacuityBenchmarks

/-- Non-vacuity benchmark on the single-edge `3`-uniform hypergraph `completeUniform 3 3`:
evaluates `order = 3`, `maxRank = 3`, `zagrebIndex = 3`, `maxEigenvalue = 2`, and `energy = 4`,
showing exact equality in the second spectral moment bound (`6 = 6`) and Koolen–Moulton bound
(`4 = 2 + 2`), while demonstrating strictness of the McClelland–Zagreb bound (`4 < √18`). -/
theorem completeUniform_three_three_upper_bounds_benchmark :
    let H := completeUniform 3 3
    H.IsUniform 3 ∧ H.IsRegularOfDegree 1 ∧ H.order = 3 ∧ H.maxRank = 3 ∧ zagrebIndex H = 3 ∧
      maxEigenvalue H = 2 ∧ energy H = 4 ∧
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 = ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) ∧
      energy H < Real.sqrt ((H.order : ℝ) * ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ)) ∧
      energy H = maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
        (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) := by
  dsimp only
  have hu : (completeUniform 3 3).IsUniform 3 := isUniform_completeUniform 3 3
  have hord : (completeUniform 3 3).order = 3 := completeUniform_order 3 3
  have hrk : (completeUniform 3 3).maxRank = 3 :=
    hu.maxRank_eq ⟨Set.univ, by simp [completeUniform_self_edgeSet_eq_singleton]⟩
  have hzag : zagrebIndex (completeUniform 3 3) = 3 := completeUniform_self_zagrebIndex 3
  have hmax : maxEigenvalue (completeUniform 3 3) = 2 := by
    rw [completeUniform_self_maxEigenvalue (by omega)]; norm_num
  have henergy : energy (completeUniform 3 3) = 4 := by
    rw [completeUniform_self_energy (by omega)]; norm_num
  have hiso : HasIsolatedEdges (completeUniform 3 3) := fun e₁ he₁ e₂ he₂ hne ↦ by
    rw [completeUniform_self_edgeSet_eq_singleton, Set.mem_singleton_iff] at he₁ he₂
    exact False.elim (hne (he₁.trans he₂.symm))
  have hE2 : ∀ e ∈ E(completeUniform 3 3), 2 ≤ e.ncard := fun e he ↦ by
    have := hu.ncard_eq he; omega
  have hstrict : energy (completeUniform 3 3) < Real.sqrt (((completeUniform 3 3).order : ℝ) *
      (((completeUniform 3 3).maxRank : ℝ) - 1) * (zagrebIndex (completeUniform 3 3) : ℝ)) := by
    rw [henergy, hord, hrk, hzag, show (4 : ℝ) = Real.sqrt (4 ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨hu, completeUniform_self_isRegularOfDegree_one, hord, hrk, hzag, hmax, henergy,
    (sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff (Set.toFinite _) hE2).mpr
      (Or.inr ⟨hrk.symm ▸ hu, hiso⟩), hstrict,
    (energy_eq_maxEigenvalue_add_sqrt_iff (Set.toFinite _) hE2).mpr
      (Or.inr (Or.inr completeUniform_self_edgeSet_eq_singleton))⟩

/-- Non-vacuity benchmark on the complete `3`-uniform hypergraph `completeUniform 4 3` (`K_4^[3]`,
with intersecting hyperedges): evaluates `order = 4`, `size = 4`, `IsRegularOfDegree 3`,
`zagrebIndex = 36`, `maxEigenvalue = 6`, and `energy = 12`, demonstrating strict inequality in both
the second spectral moment bound and the Koolen–Moulton bound (`12 < 6 + √108 < √288`). -/
theorem completeUniform_four_three_upper_bounds_benchmark :
    let H := completeUniform 4 3
    H.IsUniform 3 ∧ H.IsRegularOfDegree 3 ∧ H.order = 4 ∧ H.size = 4 ∧ H.maxRank = 3 ∧
      zagrebIndex H = 36 ∧ maxEigenvalue H = 6 ∧ energy H = 12 ∧
      ∑ i : Fin H.order, adjEigenvalues H i ^ 2 < ((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) ∧
      energy H < maxEigenvalue H + Real.sqrt (((H.order : ℝ) - 1) *
        (((H.maxRank : ℝ) - 1) * (zagrebIndex H : ℝ) - maxEigenvalue H ^ 2)) := by
  classical
  dsimp only
  have hu : (completeUniform 4 3).IsUniform 3 := isUniform_completeUniform 4 3
  have hord : (completeUniform 4 3).order = 4 := completeUniform_order 4 3
  have hedg : (completeUniform 4 3).edgeFinset = (Finset.univ : Finset (Fin 4)).powersetCard 3 := by
    ext s; simp [mem_edgeFinset, Finset.mem_powersetCard, Set.ncard_coe_finset]
  have hsize : (completeUniform 4 3).size = 4 := by
    rw [← card_edgeFinset, hedg, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hreg : (completeUniform 4 3).IsRegularOfDegree 3 := fun v _ ↦ by
    rw [← card_incEdgeFinset, show (completeUniform 4 3).incEdgeFinset v =
      ((Finset.univ : Finset (Fin 4)).powersetCard 3).filter (v ∈ ·) by
      ext s; simp [mem_incEdgeFinset, Finset.mem_powersetCard, Set.ncard_coe_finset]]
    fin_cases v <;> decide
  have hEne := IsRegularOfDegree.nonempty_edges_of_pos (Set.toFinite _) ⟨0, trivial⟩ (by omega) hreg
  have hrk : (completeUniform 4 3).maxRank = 3 := hu.maxRank_eq hEne
  have hzag : zagrebIndex (completeUniform 4 3) = 36 := by
    rw [IsRegularOfDegree.zagrebIndex_eq (Set.toFinite _) hreg, hord]; norm_num
  have hmax : maxEigenvalue (completeUniform 4 3) = 6 := by
    have h := IsUniform.maxEigenvalue_eq_of_isRegularOfDegree
      (Set.toFinite _) ⟨0, trivial⟩ (by omega) hu hreg
    norm_num at h; exact h
  have hpair : ∀ u w : Fin 4, w ≠ u → setDegree (completeUniform 4 3) {u, w} = 2 := fun u w hwu ↦ by
    have hset : {e ∈ E(completeUniform 4 3) | {u, w} ⊆ e} =
        (((completeUniform 4 3).edgeFinset.filter fun s ↦ u ∈ s ∧ w ∈ s) :
          Set (Finset (Fin 4))).image ((↑) : Finset (Fin 4) → Set (Fin 4)) := Set.ext fun e ↦ by
      simp only [Set.mem_sep_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        mem_edgeFinset, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨fun ⟨he, hue, hwe⟩ ↦ ⟨(Set.toFinite e).toFinset, by simp [he, hue, hwe], by simp⟩,
        fun ⟨s, ⟨hs, hus, hws⟩, hr⟩ ↦ hr ▸ ⟨hs, hus, hws⟩⟩
    rw [setDegree_def, hset, Set.ncard_image_of_injective _ Finset.coe_injective,
      Set.ncard_coe_finset, hedg]
    revert hwu; fin_cases u <;> fin_cases w <;> decide
  let eV : V(completeUniform 4 3) ≃ V(completeUniform 4 4) :=
    ⟨fun i ↦ ⟨i.1, trivial⟩, fun i ↦ ⟨i.1, trivial⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have hadj_smul : Matrix.reindex eV eV (adjMatrix (completeUniform 4 3)) =
      (2 : ℝ) • adjMatrix (completeUniform 4 4) := by
    ext i j
    change adjMatrix (completeUniform 4 3) (eV.symm i) (eV.symm j) =
      2 * adjMatrix (completeUniform 4 4) i j
    by_cases hij : i = j
    · subst hij
      rw [adjMatrix_apply_self (completeUniform 4 3), adjMatrix_apply_self (completeUniform 4 4),
        mul_zero]
    · rw [adjMatrix_apply_of_ne (completeUniform 4 3) (fun h ↦ hij (eV.symm.injective h)),
        adjMatrix_apply_of_ne (completeUniform 4 4) hij]
      change (setDegree (completeUniform 4 3) {i.1, j.1} : ℝ) =
        2 * (setDegree (completeUniform 4 4) {i.1, j.1} : ℝ)
      rw [hpair i.1 j.1 (fun h ↦ hij (Subtype.ext h.symm)), setDegree_def,
        show {s ∈ E(completeUniform 4 4) | {i.1, j.1} ⊆ s} = {Set.univ} from Set.ext fun s ↦ by
          simp only [completeUniform_self_edgeSet_eq_singleton, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ Set.subset_univ _⟩⟩,
        Set.ncard_singleton]; norm_num
  have henergy : energy (completeUniform 4 3) = 12 := by
    rw [energy_eq_nuclearNorm_adjMatrix (completeUniform 4 3),
      ← Matrix.nuclearNorm_reindex eV eV (adjMatrix (completeUniform 4 3)), hadj_smul,
      Matrix.nuclearNorm_smul, ← energy_eq_nuclearNorm_adjMatrix (completeUniform 4 4),
      completeUniform_self_energy (by omega)]; norm_num
  have hmom_lt : ∑ i : Fin (completeUniform 4 3).order, adjEigenvalues (completeUniform 4 3) i ^ 2 <
      (((completeUniform 4 3).maxRank : ℝ) - 1) * (zagrebIndex (completeUniform 4 3) : ℝ) := by
    have hV4 : V(completeUniform 4 3).Finite := Set.toFinite _
    have hE2 : ∀ e ∈ E(completeUniform 4 3), 2 ≤ e.ncard := fun e he ↦ by
      have := hu.ncard_eq he; omega
    refine lt_of_le_of_ne (sum_adjEigenvalues_sq_le_maxRank_sub_one_mul_zagrebIndex hV4)
      fun heq ↦ ?_
    rcases (sum_adjEigenvalues_sq_eq_maxRank_sub_one_mul_zagrebIndex_iff hV4 hE2).mp heq with
      hemp | ⟨-, hiso⟩
    · exact hEne.ne_empty hemp
    · have he₁ : ({0, 1, 2} : Set (Fin 4)) ∈ E(completeUniform 4 3) := by
        rw [mem_completeUniform_edgeSet_iff, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_pair (by decide)]
      have he₂ : ({0, 1, 3} : Set (Fin 4)) ∈ E(completeUniform 4 3) := by
        rw [mem_completeUniform_edgeSet_iff, Set.ncard_insert_of_notMem (by simp),
          Set.ncard_pair (by decide)]
      have hne12 : ({0, 1, 2} : Set (Fin 4)) ≠ {0, 1, 3} := fun h ↦ by
        have hmem : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4)) := h ▸ by simp
        simp at hmem
      exact Set.disjoint_left.mp (hiso he₁ he₂ hne12) (by simp : (0 : Fin 4) ∈ _) (by simp)
  have hkm_lt : energy (completeUniform 4 3) < maxEigenvalue (completeUniform 4 3) +
      Real.sqrt ((((completeUniform 4 3).order : ℝ) - 1) *
        ((((completeUniform 4 3).maxRank : ℝ) - 1) * (zagrebIndex (completeUniform 4 3) : ℝ) -
          maxEigenvalue (completeUniform 4 3) ^ 2)) := by
    rw [henergy, hmax, hord, hrk, hzag]
    have h6 : (6 : ℝ) < Real.sqrt
        ((((4 : ℕ) : ℝ) - 1) * ((((3 : ℕ) : ℝ) - 1) * ((36 : ℕ) : ℝ) - 6 ^ 2)) := by
      rw [show (6 : ℝ) = Real.sqrt (6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hu, hreg, hord, hsize, hrk, hzag, hmax, henergy, hmom_lt, hkm_lt⟩

end NonVacuityBenchmarks

end Hypergraph

end Papers.arxiv_2106_07042
