module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shiquan Ren, Chong Wang, Chengyuan Wu, and
Jie Wu, "On The Discrete Morse Functions for Hypergraphs", arXiv:2108.02384 (v1),
https://arxiv.org/abs/2108.02384. Original paper copyright (c) 2021 Shiquan Ren, Chong Wang,
Chengyuan Wu, and Jie Wu, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2108_02384.HypergraphComplexes
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite

/-!
# Geometric Realization of Hypergraphs and Topological Closedness

This module formalizes the geometric realization $|\mathcal{H}|$ of a hypergraph
`H : FinHypergraph V` inside `AbstractSimplicialComplex.Realization K` for an ambient abstract
simplicial complex `K` containing every hyperedge of `H`, together with its coordinate image in
Euclidean space `V → ℝ`, and proves the equivalence between combinatorial downward-closedness
(`FinHypergraph.IsSimplicialComplex`) and topological closedness of $|\mathcal{H}|$.

## Main declarations

- **Open geometric simplices and realizations**: `FinHypergraph.openGeometricSimplex`,
  `FinHypergraph.mem_openGeometricSimplex_iff`, `FinHypergraph.openGeometricSimplex_nonempty_iff`,
  `FinHypergraph.openGeometricSimplex_disjoint`, `FinHypergraph.geometricRealization`,
  `FinHypergraph.mem_geometricRealization_iff`, `FinHypergraph.geometricRealization_mono`,
  `FinHypergraph.geometricRealization_eq_biUnion_openGeometricSimplex`,
  `FinHypergraph.euclideanRealization`, `FinHypergraph.mem_euclideanRealization_iff`,
  `FinHypergraph.euclideanRealization_mono`, `FinHypergraph.euclideanRealization_eq_biUnion`.
- **Combinatorial vs. topological closedness**:
  `FinHypergraph.isClosed_euclideanRealization_ofPreComplex`,
  `FinHypergraph.isSimplicialComplex_iff_isClosed_geometricRealization`,
  `FinHypergraph.isClosed_geometricRealization_iff_isClosed_euclideanRealization_of_finite`,
  `FinHypergraph.isClosed_geometricRealization_iff_isClosed_euclideanRealization`,
  `FinHypergraph.isSimplicialComplex_iff_isClosed_euclideanRealization_of_finite`,
  `FinHypergraph.isSimplicialComplex_iff_isClosed_euclideanRealization`,
  `FinHypergraph.not_isSimplicialComplex_iff`,
  `FinHypergraph.not_isSimplicialComplex_iff_not_isClosed_geometricRealization`,
  `FinHypergraph.exists_nonempty_subset_notMem_iff_not_isClosed_geometricRealization`,
  `FinHypergraph.not_isSimplicialComplex_iff_not_isClosed_euclideanRealization`,
  `FinHypergraph.exists_nonempty_subset_notMem_iff_not_isClosed_euclideanRealization`,
  `FinHypergraph.exists_nonClosed_euclideanRealization_fin_three`.

## Source correspondence

Section 1, Footnote 2 (`lines 151–176`) of `main.tex`
(`arXiv:2108.02384v1`):
- Open geometric simplices $\mathrm{Int}(|\sigma|)$ and $|\mathcal{H}| = \{x \in \mathbb{R}^N \mid
  \exists \sigma \in \mathcal{H},\, x \in \mathrm{Int}(|\sigma|)\}$ (`lines 159–165`):
  `FinHypergraph.openGeometricSimplex`, `FinHypergraph.geometricRealization`,
  `FinHypergraph.geometricRealization_eq_biUnion_openGeometricSimplex`,
  `FinHypergraph.euclideanRealization`, `FinHypergraph.euclideanRealization_eq_biUnion`.
- Equivalence `(a) ⇔ (b)` (`lines 151–158`):
  `FinHypergraph.isClosed_euclideanRealization_ofPreComplex`,
  `FinHypergraph.isSimplicialComplex_iff_isClosed_geometricRealization`,
  `FinHypergraph.isSimplicialComplex_iff_isClosed_euclideanRealization`.
- Negated equivalence `(a)' ⇔ (b)'` and witness (`lines 167–176`):
  `FinHypergraph.not_isSimplicialComplex_iff`,
  `FinHypergraph.exists_nonempty_subset_notMem_iff_not_isClosed_geometricRealization`,
  `FinHypergraph.exists_nonempty_subset_notMem_iff_not_isClosed_euclideanRealization`,
  `FinHypergraph.exists_nonClosed_euclideanRealization_fin_three`.

-/

public section

namespace Papers.arxiv_2108_02384
universe u

namespace FinHypergraph
open AbstractSimplicialComplex

section RealizationDefs
variable {V : Type u}

/-- The *open geometric simplex* $\mathrm{Int}(|\sigma|)$ of `σ` inside `Realization K`: the points
whose barycentric coordinate support equals `σ`. -/
def openGeometricSimplex (K : AbstractSimplicialComplex V) (σ : Finset V) : Set (Realization K) :=
  {x | x.1.support = σ}
lemma openGeometricSimplex_def (K : AbstractSimplicialComplex V) (σ : Finset V) :
    openGeometricSimplex K σ = {x | x.1.support = σ} := by rfl
@[simp, grind =] theorem mem_openGeometricSimplex_iff {K : AbstractSimplicialComplex V}
    {σ : Finset V} {x : Realization K} :
    x ∈ openGeometricSimplex K σ ↔ x.1.support = σ := by rfl
/-- Membership in `openGeometricSimplex K σ` is equivalent to the minimal carrying face
`carrier K x` having vertex set `σ`. -/
theorem mem_openGeometricSimplex_iff_carrier_val {K : AbstractSimplicialComplex V} {σ : Finset V}
    {x : Realization K} :
    x ∈ openGeometricSimplex K σ ↔ (carrier K x).1 = σ := by
  rw [mem_openGeometricSimplex_iff, carrier_val]

private lemma support_faceBarycenter (K : AbstractSimplicialComplex V)
    (σ : TauCeti.SetLike.Face K) : (faceBarycenter K σ).support = σ.1 := by
  ext v; rw [Finsupp.mem_support_iff, faceBarycenter_apply]
  split_ifs with hv
  · exact ⟨fun _ ↦ hv, fun _ ↦
      inv_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (K.isRelLowerSet_faces σ.2).1))⟩
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hv h).elim⟩

/-- The open geometric simplex of `σ` inside `Realization K` is nonempty if and only if `σ ∈ K`. -/
theorem openGeometricSimplex_nonempty_iff {K : AbstractSimplicialComplex V} {σ : Finset V} :
    (openGeometricSimplex K σ).Nonempty ↔ σ ∈ K := by
  refine ⟨fun ⟨x, hx⟩ ↦ mem_openGeometricSimplex_iff.mp hx ▸ support_mem K x, fun hσ ↦ ?_⟩
  refine ⟨faceInclusion K ⟨σ, hσ⟩ ⟨faceBarycenter K ⟨σ, hσ⟩, faceBarycenter_mem K ⟨σ, hσ⟩⟩, ?_⟩
  rw [mem_openGeometricSimplex_iff, faceInclusion_val]; exact support_faceBarycenter K ⟨σ, hσ⟩
/-- Distinct finite vertex sets have disjoint open geometric simplices in `Realization K`. -/
theorem openGeometricSimplex_disjoint (K : AbstractSimplicialComplex V) {σ τ : Finset V}
    (h : σ ≠ τ) : Disjoint (openGeometricSimplex K σ) (openGeometricSimplex K τ) :=
  Set.disjoint_left.mpr fun _ hσ hτ ↦
    h ((mem_openGeometricSimplex_iff.mp hσ).symm.trans (mem_openGeometricSimplex_iff.mp hτ))

/-- The *geometric realization* $|\mathcal{H}|$ of `H : FinHypergraph V` inside `Realization K`:
the points whose barycentric coordinate support is a hyperedge of `H`. -/
def geometricRealization (H : FinHypergraph V) (K : AbstractSimplicialComplex V) :
    Set (Realization K) :=
  {x | x.1.support ∈ H}
lemma geometricRealization_def (H : FinHypergraph V) (K : AbstractSimplicialComplex V) :
    H.geometricRealization K = {x | x.1.support ∈ H} := by rfl
@[simp, grind =] theorem mem_geometricRealization_iff {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} {x : Realization K} :
    x ∈ H.geometricRealization K ↔ x.1.support ∈ H := by rfl
/-- Hypergraph geometric realization is monotone with respect to hyperedge inclusion `H ≤ H'`. -/
theorem geometricRealization_mono {H H' : FinHypergraph V} (K : AbstractSimplicialComplex V)
    (h : H ≤ H') : H.geometricRealization K ⊆ H'.geometricRealization K :=
  fun _ hx ↦ h (mem_geometricRealization_iff.mp hx)

/-- Decomposition of $|\mathcal{H}|$ as the union of open geometric simplices
$\mathrm{Int}(|\sigma|)$ over all hyperedges $\sigma \in \mathcal{H}$. -/
theorem geometricRealization_eq_biUnion_openGeometricSimplex (H : FinHypergraph V)
    (K : AbstractSimplicialComplex V) :
    H.geometricRealization K = ⋃ σ ∈ (H : Set (Finset V)), openGeometricSimplex K σ := by
  ext x
  refine ⟨fun hx ↦ Set.mem_iUnion₂.mpr
    ⟨x.1.support, mem_geometricRealization_iff.mp hx, mem_openGeometricSimplex_iff.mpr rfl⟩,
    fun hx ↦ ?_⟩
  obtain ⟨σ, hσ, hEq⟩ := Set.mem_iUnion₂.mp hx
  rw [mem_geometricRealization_iff, mem_openGeometricSimplex_iff.mp hEq]; exact hσ

@[simp] theorem geometricRealization_bot (K : AbstractSimplicialComplex V) :
    (⊥ : FinHypergraph V).geometricRealization K = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ notMem_bot _ (mem_geometricRealization_iff.mp hx)
@[simp] theorem geometricRealization_ofPreComplex_self (K : AbstractSimplicialComplex V) :
    (K.toPreAbstractSimplicialComplex : FinHypergraph V).geometricRealization K = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_geometricRealization_iff.mpr (support_mem K x)

/-- The *Euclidean geometric realization* of `H : FinHypergraph V` in coordinate space `V → ℝ`:
the coordinate image of `H.geometricRealization K` under `Realization K → (V → ℝ)`. -/
def euclideanRealization (H : FinHypergraph V) (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  (fun x : Realization K ↦ (x.1 : V → ℝ)) '' H.geometricRealization K
lemma euclideanRealization_def (H : FinHypergraph V) (K : AbstractSimplicialComplex V) :
    H.euclideanRealization K =
      (fun x : Realization K ↦ (x.1 : V → ℝ)) '' H.geometricRealization K := by rfl
@[simp, grind =] theorem mem_euclideanRealization_iff {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} {y : V → ℝ} :
    y ∈ H.euclideanRealization K ↔
      ∃ x : Realization K, x.1.support ∈ H ∧ (x.1 : V → ℝ) = y := by rfl
/-- Euclidean geometric realization is monotone with respect to hyperedge inclusion `H ≤ H'`. -/
theorem euclideanRealization_mono {H H' : FinHypergraph V} (K : AbstractSimplicialComplex V)
    (h : H ≤ H') : H.euclideanRealization K ⊆ H'.euclideanRealization K := by
  rw [euclideanRealization_def, euclideanRealization_def]
  exact Set.image_mono (geometricRealization_mono K h)

/-- In coordinate space `V → ℝ`, `H.euclideanRealization K` equals the union over `σ ∈ H` of the
coordinate images of `openGeometricSimplex K σ`. -/
theorem euclideanRealization_eq_biUnion (H : FinHypergraph V) (K : AbstractSimplicialComplex V) :
    H.euclideanRealization K =
      ⋃ σ ∈ (H : Set (Finset V)), (fun x : Realization K ↦ (x.1 : V → ℝ)) ''
        openGeometricSimplex K σ := by
  rw [euclideanRealization_def, geometricRealization_eq_biUnion_openGeometricSimplex,
    Set.image_iUnion₂]
/-- The Euclidean geometric realization of `(K.toPreAbstractSimplicialComplex : FinHypergraph V)`
is the full coordinate range of `Realization K`. -/
theorem euclideanRealization_ofPreComplex_self (K : AbstractSimplicialComplex V) :
    (K.toPreAbstractSimplicialComplex : FinHypergraph V).euclideanRealization K =
      Set.range (fun x : Realization K ↦ (x.1 : V → ℝ)) := by
  rw [euclideanRealization_def, geometricRealization_ofPreComplex_self, Set.image_univ]

end RealizationDefs

section TopologicalClosedness
variable {V : Type u}

private lemma support_lineMap_faceBarycenter {K : AbstractSimplicialComplex V} {σ : Finset V}
    (hσK : σ ∈ K) (bτ : StandardSimplex σ) {t : unitInterval} (ht : 0 < (t : ℝ)) :
    (StandardSimplex.lineMap bτ ⟨faceBarycenter K ⟨σ, hσK⟩, faceBarycenter_mem K ⟨σ, hσK⟩⟩ t :
      V →₀ ℝ).support = σ := by
  refine Finset.Subset.antisymm (StandardSimplex.support_subset _) fun v hv ↦ ?_
  rw [Finsupp.mem_support_iff, StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    faceBarycenter_apply]
  simp only [hv, ↓reduceIte]
  have hcard : 0 < (σ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hv⟩)
  have hleft : 0 ≤ (1 - (t : ℝ)) * bτ.1 v :=
    mul_nonneg (sub_nonneg.mpr t.2.2) (StandardSimplex.nonneg bτ v)
  exact ne_of_gt (add_pos_of_nonneg_of_pos hleft (mul_pos ht (inv_pos.mpr hcard)))

private lemma continuous_standardSimplex_lineMap {σ : Finset V} (b x : StandardSimplex σ) :
    Continuous (StandardSimplex.lineMap b x) := by
  refine continuous_induced_rng.mpr (continuous_pi fun v ↦ ?_)
  have hEq : (fun t : unitInterval ↦ ((StandardSimplex.lineMap b x t : V →₀ ℝ) : V → ℝ) v) =
      fun t : unitInterval ↦ (1 - (t : ℝ)) * b.1 v + (t : ℝ) * x.1 v := by
    ext t
    rw [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module, Finsupp.add_apply,
      Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  change Continuous (fun t : unitInterval ↦ ((StandardSimplex.lineMap b x t : V →₀ ℝ) : V → ℝ) v)
  rw [hEq]
  exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.mul continuous_const)

private lemma zero_mem_of_isClosed_of_pos {S : Set unitInterval} (hS : IsClosed S)
    (hpos : ∀ t : unitInterval, 0 < (t : ℝ) → t ∈ S) : (0 : unitInterval) ∈ S := by
  rw [← hS.closure_eq, Metric.mem_closure_iff]; intro ε hε
  have hr : 0 < min (ε / 2) 1 := lt_min (half_pos hε) zero_lt_one
  let y : unitInterval := ⟨min (ε / 2) 1, Set.mem_Icc.mpr ⟨hr.le, min_le_right _ _⟩⟩
  refine ⟨y, hpos y hr, ?_⟩
  rw [Subtype.dist_eq]; change dist (0 : ℝ) (min (ε / 2) 1) < ε
  rw [dist_zero_left, Real.norm_of_nonneg hr.le]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

/-- For a hypergraph `H` whose hyperedges are all faces of an ambient abstract simplicial complex
`K`, `H` is downward-closed (`H.IsSimplicialComplex`) if and only if its geometric realization
`H.geometricRealization K` is topologically closed in `Realization K`. -/
theorem isSimplicialComplex_iff_isClosed_geometricRealization {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    H.IsSimplicialComplex ↔ IsClosed (H.geometricRealization K) := by
  rw [geometricRealization_def]
  refine ⟨fun hH ↦ isClosed_setOf_support_mem
    (P := hH.toPreAbstractSimplicialComplex) (fun _ hσ ↦ hHK hσ), ?_⟩
  intro hClosed σ hσH τ hτσ hτne; classical
  have hσK : σ ∈ K := hHK hσH
  have hτK : τ ∈ K := (K.isRelLowerSet_faces hσK).2 hτσ hτne
  let yτ : StandardSimplex τ := ⟨faceBarycenter K ⟨τ, hτK⟩, faceBarycenter_mem K ⟨τ, hτK⟩⟩
  let bτ : StandardSimplex σ := ⟨yτ.1, by
    rw [Finset.coe_image, mem_standardSimplex_iff]
    exact ⟨StandardSimplex.nonneg yτ, StandardSimplex.sum_eq_one yτ,
      (StandardSimplex.support_subset yτ).trans hτσ⟩⟩
  let bσ : StandardSimplex σ := ⟨faceBarycenter K ⟨σ, hσK⟩, faceBarycenter_mem K ⟨σ, hσK⟩⟩
  let γ : unitInterval → Realization K :=
    fun t ↦ faceInclusion K ⟨σ, hσK⟩ (StandardSimplex.lineMap bτ bσ t)
  have hγ_cont : Continuous γ :=
    (continuous_faceInclusion K ⟨σ, hσK⟩).comp (continuous_standardSimplex_lineMap bτ bσ)
  have h0 : (0 : unitInterval) ∈ γ ⁻¹' {x | x.1.support ∈ H} :=
    zero_mem_of_isClosed_of_pos (hClosed.preimage hγ_cont) fun t ht ↦ by
      change (γ t).1.support ∈ H
      rw [faceInclusion_val, support_lineMap_faceBarycenter hσK bτ ht]; exact hσH
  change (γ 0).1.support ∈ H at h0
  simpa only [γ, StandardSimplex.lineMap_zero, faceInclusion_val, bτ, yτ,
    support_faceBarycenter K ⟨τ, hτK⟩] using h0

/-- When `K` has finitely many faces, `H.geometricRealization K` is closed in `Realization K` if
and only if `H.euclideanRealization K` is closed in coordinate space `V → ℝ`. -/
theorem isClosed_geometricRealization_iff_isClosed_euclideanRealization_of_finite
    {H : FinHypergraph V} {K : AbstractSimplicialComplex V} (hfin : K.faces.Finite) :
    IsClosed (H.geometricRealization K) ↔ IsClosed (H.euclideanRealization K) := by
  rw [euclideanRealization_def]
  exact (K.isClosedEmbedding_realization_coe hfin).isClosed_iff_image_isClosed

private lemma finite_faces_of_finite [Finite V] (K : AbstractSimplicialComplex V) :
    K.faces.Finite := by
  have : Finite (Finset V) :=
    Finite.of_injective (fun s : Finset V ↦ fun v : V ↦ v ∈ s) fun _ _ h ↦
      Finset.ext fun v ↦ iff_of_eq (congrFun h v)
  exact Set.toFinite K.faces

/-- On a finite vertex type `V`, `H.geometricRealization K` is closed in `Realization K` if and
only if `H.euclideanRealization K` is closed in Euclidean space `V → ℝ`. -/
theorem isClosed_geometricRealization_iff_isClosed_euclideanRealization [Finite V]
    (H : FinHypergraph V) (K : AbstractSimplicialComplex V) :
    IsClosed (H.geometricRealization K) ↔ IsClosed (H.euclideanRealization K) :=
  isClosed_geometricRealization_iff_isClosed_euclideanRealization_of_finite
    (finite_faces_of_finite K)
/-- On a finite vertex type `V`, the Euclidean geometric realization of any abstract simplicial
complex `K` is a closed subset of `V → ℝ`. -/
theorem isClosed_euclideanRealization_ofPreComplex [Finite V] (K : AbstractSimplicialComplex V) :
    IsClosed ((K.toPreAbstractSimplicialComplex : FinHypergraph V).euclideanRealization K) := by
  rw [← isClosed_geometricRealization_iff_isClosed_euclideanRealization,
    geometricRealization_ofPreComplex_self]; exact isClosed_univ

/-- For an ambient complex `K` with finitely many faces containing every hyperedge of `H`, `H` is
combinatorially downward-closed (`H.IsSimplicialComplex`) if and only if `H.euclideanRealization K`
is a closed subset of `V → ℝ`. -/
theorem isSimplicialComplex_iff_isClosed_euclideanRealization_of_finite {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} (hfin : K.faces.Finite)
    (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    H.IsSimplicialComplex ↔ IsClosed (H.euclideanRealization K) :=
  (isSimplicialComplex_iff_isClosed_geometricRealization hHK).trans
    (isClosed_geometricRealization_iff_isClosed_euclideanRealization_of_finite hfin)
/-- On a finite vertex type `V`, for any hypergraph `H` whose hyperedges are faces of `K`, `H` is
combinatorially downward-closed (`H.IsSimplicialComplex`) if and only if `H.euclideanRealization K`
is a closed subset of Euclidean coordinate space `V → ℝ`. -/
theorem isSimplicialComplex_iff_isClosed_euclideanRealization [Finite V] {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    H.IsSimplicialComplex ↔ IsClosed (H.euclideanRealization K) :=
  isSimplicialComplex_iff_isClosed_euclideanRealization_of_finite (finite_faces_of_finite K) hHK

/-- A hypergraph `H` fails to be a simplicial complex if and only if some hyperedge `σ ∈ H` admits
a nonempty subset `τ ⊆ σ` with `τ ∉ H`. -/
theorem not_isSimplicialComplex_iff {H : FinHypergraph V} :
    ¬ H.IsSimplicialComplex ↔ ∃ σ ∈ H, ∃ τ ⊆ σ, τ.Nonempty ∧ τ ∉ H := by
  rw [isSimplicialComplex_iff]; push Not; rfl
/-- For a hypergraph `H` whose hyperedges are faces of `K`, `¬ H.IsSimplicialComplex` holds if and
only if `H.geometricRealization K` is not closed in `Realization K`. -/
theorem not_isSimplicialComplex_iff_not_isClosed_geometricRealization {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    ¬ H.IsSimplicialComplex ↔ ¬ IsClosed (H.geometricRealization K) :=
  not_congr (isSimplicialComplex_iff_isClosed_geometricRealization hHK)
/-- For a hypergraph `H` whose hyperedges are faces of `K`, there exists `σ ∈ H` and a nonempty
`τ ⊆ σ` with `τ ∉ H` if and only if `H.geometricRealization K` is not closed in `Realization K`. -/
theorem exists_nonempty_subset_notMem_iff_not_isClosed_geometricRealization {H : FinHypergraph V}
    {K : AbstractSimplicialComplex V} (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    (∃ σ ∈ H, ∃ τ ⊆ σ, τ.Nonempty ∧ τ ∉ H) ↔ ¬ IsClosed (H.geometricRealization K) :=
  not_isSimplicialComplex_iff.symm.trans
    (not_isSimplicialComplex_iff_not_isClosed_geometricRealization hHK)

/-- On a finite vertex type `V`, for a hypergraph `H` whose hyperedges are faces of `K`,
`¬ H.IsSimplicialComplex` holds if and only if `H.euclideanRealization K` is not a closed subset of
`V → ℝ`. -/
theorem not_isSimplicialComplex_iff_not_isClosed_euclideanRealization [Finite V]
    {H : FinHypergraph V} {K : AbstractSimplicialComplex V}
    (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    ¬ H.IsSimplicialComplex ↔ ¬ IsClosed (H.euclideanRealization K) :=
  not_congr (isSimplicialComplex_iff_isClosed_euclideanRealization hHK)
/-- On a finite vertex type `V`, for a hypergraph `H` whose hyperedges are faces of `K`, there
exists `σ ∈ H` and a nonempty `τ ⊆ σ` with `τ ∉ H` if and only if `H.euclideanRealization K` is not
a closed subset of `V → ℝ`. -/
theorem exists_nonempty_subset_notMem_iff_not_isClosed_euclideanRealization [Finite V]
    {H : FinHypergraph V} {K : AbstractSimplicialComplex V}
    (hHK : ∀ ⦃σ : Finset V⦄, σ ∈ H → σ ∈ K) :
    (∃ σ ∈ H, ∃ τ ⊆ σ, τ.Nonempty ∧ τ ∉ H) ↔ ¬ IsClosed (H.euclideanRealization K) :=
  not_isSimplicialComplex_iff.symm.trans
    (not_isSimplicialComplex_iff_not_isClosed_euclideanRealization hHK)

/-- Concrete witness on `Fin 3` (`H = {{0}, {1}, {0, 1, 2}}` in `K = ⊤`) exhibiting a hypergraph
whose hyperedges are faces of `⊤`, that is combinatorially non-closed (`¬ H.IsSimplicialComplex`),
and whose Euclidean geometric realization in `Fin 3 → ℝ` is not topologically closed. -/
theorem exists_nonClosed_euclideanRealization_fin_three :
    ∃ H : FinHypergraph (Fin 3),
      (∀ ⦃σ : Finset (Fin 3)⦄, σ ∈ H → σ ∈ (⊤ : AbstractSimplicialComplex (Fin 3))) ∧
      ¬ H.IsSimplicialComplex ∧
      ¬ IsClosed (H.euclideanRealization (⊤ : AbstractSimplicialComplex (Fin 3))) := by
  let H : FinHypergraph (Fin 3) := ofFinset {{0}, {1}, {0, 1, 2}} (by decide)
  have hHK : ∀ ⦃σ : Finset (Fin 3)⦄, σ ∈ H → σ ∈ (⊤ : AbstractSimplicialComplex (Fin 3)) :=
    fun _ hσ ↦ TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (H.nonempty_of_mem hσ)
  have hnot_mem : ({0, 1} : Finset (Fin 3)) ∉ H := by rw [mem_ofFinset_iff]; decide
  have htop_mem : ({0, 1, 2} : Finset (Fin 3)) ∈ H := by rw [mem_ofFinset_iff]; decide
  have hnot_sc : ¬ H.IsSimplicialComplex := fun hsc ↦
    hnot_mem (hsc htop_mem (by decide) (by decide))
  exact ⟨H, hHK, hnot_sc,
    (not_isSimplicialComplex_iff_not_isClosed_euclideanRealization hHK).mp hnot_sc⟩

end TopologicalClosedness
end FinHypergraph
end Papers.arxiv_2108_02384
