module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leili Rafiee Sevyeri, Robert M. Corless,
   "Approximate GCD in Lagrange bases", arXiv:2103.13949, https://arxiv.org/abs/2103.13949.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_13949.RootPseudometric
public import Papers.arxiv_2103_13949.CompanionPencil
public import Papers.arxiv_2103_13949.WeightedMatching

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.FinRange

/-!
# Approximate Polynomial Construction, Exact GCD Recovery, and Closeness Bounds

This module formalizes the indexed root-marriage bipartite graph $G^\sigma_{PQ}$ on root-cluster
families, the approximate greatest common divisor $G(x)$ and perturbed polynomials
$\tilde{P}(x), \tilde{Q}(x)$, exact $\gcd(\tilde{P}, \tilde{Q}) = G$ recovery under $\sigma$-
separation and maximal matchings, $\ell_p$ root-pseudometric closeness bounds, and real-cluster
lifting into `realPseudoGcdSet` from Sections 5 and 6 of Leili Rafiee Sevyeri and Robert M.
Corless, *Approximate GCD in Lagrange bases* (`arXiv:2103.13949`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13949.rootMarriageGraph`,
  `Papers.arxiv_2103_13949.rootMarriageWeight`,
  `Papers.arxiv_2103_13949.clusteredFamilyPoly`: specialization of $G^\sigma_{PQ}$ and
  associated monic polynomials to indexed `RootCluster` families.
- `Papers.arxiv_2103_13949.approxGcdPoly`,
  `Papers.arxiv_2103_13949.matchedWeightLeft`,
  `Papers.arxiv_2103_13949.matchedWeightRight`,
  `Papers.arxiv_2103_13949.cofactorPolyLeft`,
  `Papers.arxiv_2103_13949.cofactorPolyRight`,
  `Papers.arxiv_2103_13949.perturbedPolyLeft`,
  `Papers.arxiv_2103_13949.perturbedPolyRight`: approximate GCD $G(x)$, cofactors, and
  perturbed polynomials $\tilde{P}(x), \tilde{Q}(x)$ with Lagrange interpolation identities.
- `Papers.arxiv_2103_13949.IsSigmaSeparated`,
  `Papers.arxiv_2103_13949.isRelPrime_cofactorPoly_of_isMaximalMatchingSet`,
  `Papers.arxiv_2103_13949.monicGcd_perturbedPoly_eq_approxGcdPoly`: coprimality of cofactors
  and exact recovery $\gcd(\tilde{P}, \tilde{Q}) = G$ for maximal, MWM, and greedy matchings.
- `Papers.arxiv_2103_13949.complexRootPseudometric_clustered_perturbedLeft_le`,
  `Papers.arxiv_2103_13949.approxGcdPoly_mem_complexPseudoGcdSet`,
  `Papers.arxiv_2103_13949.realApproxGcdPoly`,
  `Papers.arxiv_2103_13949.realApproxGcdPoly_mem_realPseudoGcdSet`: $\ell_p$ root-pseudometric
  bounds ($1 \le p \le \infty$) and real-polynomial lifting.

## Source correspondence

- Section 5 (weighted matching): `rootMarriageGraph`, `rootMarriageWeight`,
  `clusteredFamilyPoly`, `card_edgeFinset_rootMarriageGraph_le`,
  `IsMaxWeightMatching.isMaximalMatchingSet_rootMarriageGraph`.
- Section 6 (approximate polynomial construction): `approxGcdPoly`,
  `cofactorPolyLeft`, `cofactorPolyRight`, `perturbedPolyLeft`, `perturbedPolyRight`,
  `monicGcd_perturbedPoly_eq_approxGcdPoly`,
  `complexRootPseudometric_clustered_perturbedLeft_le`, `realApproxGcdPoly`.

## Formalization Notes

None (see `Papers.arxiv_2103_13949.Section6Erratum` for the Section 6 shift-compounding
analysis).
-/

public section

namespace Papers.arxiv_2103_13949

open Polynomial
open scoped BigOperators ENNReal

/-! ### Section 5 Specialization: Root-Marriage Bipartite Graph on `RootCluster` Families -/

section RootMarriageGraph

variable {α β : Type*}

/-- Root-marriage bipartite graph $G^\sigma_{PQ}$ on indexed `RootCluster` families `V_P` and
`V_Q` at tolerance `σ`. -/
@[expose, reducible] def rootMarriageGraph (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (σ : ℝ) : SimpleGraph (α ⊕ β) :=
  proximityBipartiteGraph (fun a ↦ (V_P a).center) (fun b ↦ (V_Q b).center) σ

/-- Definitional characterization of `rootMarriageGraph`. -/
theorem rootMarriageGraph_def (V_P : α → RootCluster) (V_Q : β → RootCluster) (σ : ℝ) :
    rootMarriageGraph V_P V_Q σ =
      proximityBipartiteGraph (fun a ↦ (V_P a).center) (fun b ↦ (V_Q b).center) σ := rfl

theorem rootMarriageGraph_adj_inl_inr (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (σ : ℝ) (a : α) (b : β) :
    (rootMarriageGraph V_P V_Q σ).Adj (.inl a) (.inr b) ↔ ‖(V_P a).center - (V_Q b).center‖ ≤ σ :=
  by rw [rootMarriageGraph_def]; exact proximityBipartiteGraph_adj_inl_inr _ _ σ a b

theorem rootMarriageGraph_adj_inr_inl (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (σ : ℝ) (a : α) (b : β) :
    (rootMarriageGraph V_P V_Q σ).Adj (.inr b) (.inl a) ↔ ‖(V_P a).center - (V_Q b).center‖ ≤ σ :=
  by rw [rootMarriageGraph_def]; exact proximityBipartiteGraph_adj_inr_inl _ _ σ a b

theorem rootMarriageGraph_not_adj_inl_inl (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (σ : ℝ) (a₁ a₂ : α) : ¬ (rootMarriageGraph V_P V_Q σ).Adj (.inl a₁) (.inl a₂) :=
  by rw [rootMarriageGraph_def]; exact proximityBipartiteGraph_not_adj_inl_inl _ _ σ a₁ a₂

theorem rootMarriageGraph_not_adj_inr_inr (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (σ : ℝ) (b₁ b₂ : β) : ¬ (rootMarriageGraph V_P V_Q σ).Adj (.inr b₁) (.inr b₂) :=
  by rw [rootMarriageGraph_def]; exact proximityBipartiteGraph_not_adj_inr_inr _ _ σ b₁ b₂

/-- Every `rootMarriageGraph V_P V_Q σ` is bipartite. -/
theorem isBipartite_rootMarriageGraph (V_P : α → RootCluster) (V_Q : β → RootCluster) (σ : ℝ) :
    (rootMarriageGraph V_P V_Q σ).IsBipartite :=
  by rw [rootMarriageGraph_def]; exact isBipartite_proximityBipartiteGraph _ _ σ

/-- Minimum-multiplicity edge weight $W_{PQ}$ on `Sym2 (α ⊕ β)` for cluster families `V_P`,
`V_Q`. -/
@[expose, reducible] def rootMarriageWeight (V_P : α → RootCluster) (V_Q : β → RootCluster) :
    Sym2 (α ⊕ β) → ℝ :=
  minMultEdgeWeight (fun a ↦ (V_P a).mult) (fun b ↦ (V_Q b).mult)

/-- Definitional characterization of `rootMarriageWeight`. -/
theorem rootMarriageWeight_def (V_P : α → RootCluster) (V_Q : β → RootCluster) :
    rootMarriageWeight V_P V_Q =
      minMultEdgeWeight (fun a ↦ (V_P a).mult) (fun b ↦ (V_Q b).mult) := rfl

theorem rootMarriageWeight_inl_inr (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (a : α) (b : β) :
    rootMarriageWeight V_P V_Q s(.inl a, .inr b) = (min (V_P a).mult (V_Q b).mult : ℝ) :=
  by rw [rootMarriageWeight_def]; exact minMultEdgeWeight_inl_inr _ _ a b

theorem rootMarriageWeight_inr_inl (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (a : α) (b : β) :
    rootMarriageWeight V_P V_Q s(.inr b, .inl a) = (min (V_P a).mult (V_Q b).mult : ℝ) :=
  by rw [rootMarriageWeight_def]; exact minMultEdgeWeight_inr_inl _ _ a b

theorem rootMarriageWeight_inl_inl (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (a₁ a₂ : α) : rootMarriageWeight V_P V_Q s(.inl a₁, .inl a₂) = 0 :=
  by rw [rootMarriageWeight_def]; exact minMultEdgeWeight_inl_inl _ _ a₁ a₂

theorem rootMarriageWeight_inr_inr (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (b₁ b₂ : β) : rootMarriageWeight V_P V_Q s(.inr b₁, .inr b₂) = 0 :=
  by rw [rootMarriageWeight_def]; exact minMultEdgeWeight_inr_inr _ _ b₁ b₂

/-- `rootMarriageWeight V_P V_Q` is nonnegative on every vertex pair. -/
theorem rootMarriageWeight_nonneg (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (e : Sym2 (α ⊕ β)) : 0 ≤ rootMarriageWeight V_P V_Q e :=
  by rw [rootMarriageWeight_def]; exact minMultEdgeWeight_nonneg _ _ e

/-- When all cluster multiplicities are strictly positive, every edge of `rootMarriageGraph` has
strictly positive `rootMarriageWeight`. -/
theorem rootMarriageWeight_pos_of_mem_edgeSet {V_P : α → RootCluster} {V_Q : β → RootCluster}
    {σ : ℝ} (hP : ∀ a, 0 < (V_P a).mult) (hQ : ∀ b, 0 < (V_Q b).mult)
    {e : Sym2 (α ⊕ β)} (he : e ∈ (rootMarriageGraph V_P V_Q σ).edgeSet) :
    0 < rootMarriageWeight V_P V_Q e := by
  rw [rootMarriageWeight_def]; rw [rootMarriageGraph_def] at he
  exact minMultEdgeWeight_pos_of_mem_edgeSet hP hQ he

/-- The number of edges in `rootMarriageGraph V_P V_Q σ` is at most
`Fintype.card α * Fintype.card β`. -/
theorem card_edgeFinset_rootMarriageGraph_le [Fintype α] [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) (σ : ℝ) [Fintype (rootMarriageGraph V_P V_Q σ).edgeSet] :
    (rootMarriageGraph V_P V_Q σ).edgeFinset.card ≤ Fintype.card α * Fintype.card β :=
  card_edgeFinset_proximityBipartiteGraph_le (fun a ↦ (V_P a).center) (fun b ↦ (V_Q b).center) σ

/-- Under strictly positive cluster multiplicities, every maximum weight matching of
`rootMarriageGraph` is an inclusion-maximal matching. -/
theorem IsMaxWeightMatching.isMaximalMatchingSet_rootMarriageGraph {V_P : α → RootCluster}
    {V_Q : β → RootCluster} {σ : ℝ} (hP : ∀ a, 0 < (V_P a).mult) (hQ : ∀ b, 0 < (V_Q b).mult)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : IsMaxWeightMatching (rootMarriageGraph V_P V_Q σ) (rootMarriageWeight V_P V_Q) M) :
    (rootMarriageGraph V_P V_Q σ).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β))) :=
  hM.isMaximalMatchingSet fun _ he ↦ rootMarriageWeight_pos_of_mem_edgeSet hP hQ he

/-- Monic polynomial $\prod_{a} (X - c_a)^{m_a} \in \mathbb{C}[X]$ associated with an indexed
family of root clusters `V : α → RootCluster`. -/
noncomputable def clusteredFamilyPoly {α : Type*} [Fintype α] (V : α → RootCluster) : ℂ[X] :=
  ∏ a : α, (V a).polyFactor

/-- Definitional characterization of `clusteredFamilyPoly`. -/
theorem clusteredFamilyPoly_def {α : Type*} [Fintype α] (V : α → RootCluster) :
    clusteredFamilyPoly V = ∏ a : α, (V a).polyFactor := by rfl

@[simp] theorem monic_clusteredFamilyPoly {α : Type*} [Fintype α] (V : α → RootCluster) :
    (clusteredFamilyPoly V).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ (fun a ↦ (V a).polyFactor)
    fun a _ ↦ monic_polyFactor (V a)

@[simp, grind =] theorem natDegree_clusteredFamilyPoly {α : Type*} [Fintype α]
    (V : α → RootCluster) : (clusteredFamilyPoly V).natDegree = ∑ a : α, (V a).mult := by
  rw [clusteredFamilyPoly_def, Polynomial.natDegree_prod_of_monic Finset.univ
    (fun a ↦ (V a).polyFactor) fun a _ ↦ monic_polyFactor (V a)]
  exact Finset.sum_congr rfl fun a _ ↦ natDegree_polyFactor (V a)

@[simp, grind =] theorem degree_clusteredFamilyPoly {α : Type*} [Fintype α]
    (V : α → RootCluster) :
    (clusteredFamilyPoly V).degree = ((∑ a : α, (V a).mult : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_clusteredFamilyPoly V).ne_zero,
    natDegree_clusteredFamilyPoly]

@[simp, grind =] theorem roots_clusteredFamilyPoly {α : Type*} [Fintype α]
    (V : α → RootCluster) :
    (clusteredFamilyPoly V).roots = ∑ a : α, Multiset.replicate (V a).mult (V a).center := by
  classical
  have hprod : ∀ S : Finset α,
      (∏ a ∈ S, (V a).polyFactor).roots = ∑ a ∈ S, Multiset.replicate (V a).mult (V a).center := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      have hne : ((V a).polyFactor * ∏ b ∈ S, (V b).polyFactor) ≠ 0 :=
        ((monic_polyFactor (V a)).mul (Polynomial.monic_prod_of_monic S
          (fun b ↦ (V b).polyFactor) fun b _ ↦ monic_polyFactor (V b))).ne_zero
      rw [Finset.prod_insert ha, Polynomial.roots_mul hne, roots_polyFactor, ih,
        Finset.sum_insert ha]
  simpa [clusteredFamilyPoly_def] using hprod Finset.univ

/-- `clusteredFamilyPoly` indexed by `Fin L.length` agrees with `clusteredListPoly L`. -/
theorem clusteredFamilyPoly_fin_eq_clusteredListPoly (L : List RootCluster) :
    clusteredFamilyPoly (fun i : Fin L.length ↦ L[i]) = clusteredListPoly L := by
  rw [clusteredFamilyPoly_def, clusteredListPoly_def]
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.length_cons, Fin.prod_univ_succ, List.map_cons, List.prod_cons]
    exact congrArg (c.polyFactor * ·) ih

end RootMarriageGraph

/-! ### Section 6: Approximate GCD, Cofactors, and Perturbed Polynomials -/

section ApproxPolynomials

variable {α β : Type*}

/-- Approximate greatest common divisor $G(x)$ associated with an edge matching `M` in
`rootMarriageGraph V_P V_Q σ`, formed as the product of `(X - C (mergeClusters (V_P p.1)
(V_Q p.2)).center) ^ min (V_P p.1).mult (V_Q p.2).mult` over all matched pairs
`p ∈ pairsOfEdges hM`. -/
noncomputable def approxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) : ℂ[X] :=
  ∏ p ∈ pairsOfEdges hM,
    (Polynomial.X - Polynomial.C (mergeClusters (V_P p.1) (V_Q p.2)).center) ^
      min (V_P p.1).mult (V_Q p.2).mult

/-- Definitional characterization of `approxGcdPoly`. -/
theorem approxGcdPoly_def (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    approxGcdPoly V_P V_Q hM = ∏ p ∈ pairsOfEdges hM,
      (Polynomial.X - Polynomial.C (mergeClusters (V_P p.1) (V_Q p.2)).center) ^
        min (V_P p.1).mult (V_Q p.2).mult := by rfl

/-- Total matched multiplicity absorbed from cluster `V_P a` by the matching `M`. -/
noncomputable def matchedWeightLeft (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (a : α) :
    ℕ :=
  have := Classical.propDecidable
  ∑ p ∈ (pairsOfEdges hM).filter (fun p ↦ p.1 = a), min (V_P p.1).mult (V_Q p.2).mult

/-- Definitional characterization of `matchedWeightLeft`. -/
theorem matchedWeightLeft_def (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (a : α) :
    matchedWeightLeft V_P V_Q hM a = (have := Classical.propDecidable;
      ∑ p ∈ (pairsOfEdges hM).filter (fun p ↦ p.1 = a),
        min (V_P p.1).mult (V_Q p.2).mult) := by rfl

/-- Total matched multiplicity absorbed from cluster `V_Q b` by the matching `M`. -/
noncomputable def matchedWeightRight (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (b : β) :
    ℕ :=
  have := Classical.propDecidable
  ∑ p ∈ (pairsOfEdges hM).filter (fun p ↦ p.2 = b), min (V_P p.1).mult (V_Q p.2).mult

/-- Definitional characterization of `matchedWeightRight`. -/
theorem matchedWeightRight_def (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (b : β) :
    matchedWeightRight V_P V_Q hM b = (have := Classical.propDecidable;
      ∑ p ∈ (pairsOfEdges hM).filter (fun p ↦ p.2 = b),
        min (V_P p.1).mult (V_Q p.2).mult) := by rfl

private lemma pairsOfEdges_eq_of_fst_eq {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
    {p₁ p₂ : α × β} (hp₁ : p₁ ∈ pairsOfEdges hM) (hp₂ : p₂ ∈ pairsOfEdges hM)
    (hfst : p₁.1 = p₂.1) : p₁ = p₂ :=
  ((isValidBipartitePairMatching_def _ _ _ _).mp
    (isValidBipartitePairMatching_pairsOfEdges hM)).2.1 hp₁ hp₂ hfst

private lemma pairsOfEdges_eq_of_snd_eq {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
    {p₁ p₂ : α × β} (hp₁ : p₁ ∈ pairsOfEdges hM) (hp₂ : p₂ ∈ pairsOfEdges hM)
    (hsnd : p₁.2 = p₂.2) : p₁ = p₂ :=
  ((isValidBipartitePairMatching_def _ _ _ _).mp
    (isValidBipartitePairMatching_pairsOfEdges hM)).2.2 hp₁ hp₂ hsnd

private lemma filter_proj_eq_empty {γ : Type*} (S : Finset (α × β)) (proj : α × β → γ) (g : γ)
    (hun : ∀ p ∈ S, proj p ≠ g) :
    (@Finset.filter (α × β) (fun p ↦ proj p = g) (fun _ ↦ Classical.propDecidable _) S) = ∅ := by
  classical
  rw [Finset.filter_eq_empty_iff]; exact hun

private lemma filter_proj_eq_singleton {γ : Type*} (S : Finset (α × β)) (proj : α × β → γ)
    {p₀ : α × β} (hp₀ : p₀ ∈ S) (hinj : ∀ p ∈ S, proj p = proj p₀ → p = p₀) :
    (@Finset.filter (α × β) (fun p ↦ proj p = proj p₀)
      (fun _ ↦ Classical.propDecidable _) S) = {p₀} := by
  classical
  ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hp, h⟩ ↦ hinj p hp h, fun h ↦ h.symm ▸ ⟨hp₀, rfl⟩⟩

/-- If left cluster `a` participates in no matched edge of `M`, then `matchedWeightLeft` is `0`.
-/
theorem matchedWeightLeft_eq_zero_of_unmatched (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
    {a : α} (hun : ∀ b : β, (a, b) ∉ pairsOfEdges hM) : matchedWeightLeft V_P V_Q hM a = 0 := by
  rw [matchedWeightLeft_def]; dsimp only
  rw [filter_proj_eq_empty (pairsOfEdges hM) Prod.fst a (fun p hp hpa ↦ hun p.2 (hpa ▸ hp)),
    Finset.sum_empty]

/-- If right cluster `b` participates in no matched edge of `M`, then `matchedWeightRight` is `0`.
-/
theorem matchedWeightRight_eq_zero_of_unmatched (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
    {b : β} (hun : ∀ a : α, (a, b) ∉ pairsOfEdges hM) : matchedWeightRight V_P V_Q hM b = 0 := by
  rw [matchedWeightRight_def]; dsimp only
  rw [filter_proj_eq_empty (pairsOfEdges hM) Prod.snd b (fun p hp hpb ↦ hun p.1 (hpb ▸ hp)),
    Finset.sum_empty]

/-- If `(a, b)` belongs to `pairsOfEdges hM`, then `matchedWeightLeft ... a` equals
`min (V_P a).mult (V_Q b).mult`. -/
theorem matchedWeightLeft_eq_min_of_mem_pairsOfEdges (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {a : α} {b : β}
    (hab : (a, b) ∈ pairsOfEdges hM) :
    matchedWeightLeft V_P V_Q hM a = min (V_P a).mult (V_Q b).mult := by
  rw [matchedWeightLeft_def]; dsimp only
  rw [filter_proj_eq_singleton (pairsOfEdges hM) Prod.fst hab
    (fun p hp hpa ↦ pairsOfEdges_eq_of_fst_eq hM hp hab hpa), Finset.sum_singleton]

/-- If `(a, b)` belongs to `pairsOfEdges hM`, then `matchedWeightRight ... b` equals
`min (V_P a).mult (V_Q b).mult`. -/
theorem matchedWeightRight_eq_min_of_mem_pairsOfEdges (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {a : α} {b : β}
    (hab : (a, b) ∈ pairsOfEdges hM) :
    matchedWeightRight V_P V_Q hM b = min (V_P a).mult (V_Q b).mult := by
  rw [matchedWeightRight_def]; dsimp only
  rw [filter_proj_eq_singleton (pairsOfEdges hM) Prod.snd hab
    (fun p hp hpb ↦ pairsOfEdges_eq_of_snd_eq hM hp hab hpb), Finset.sum_singleton]

/-- The matched multiplicity absorbed from `V_P a` never exceeds `(V_P a).mult`. -/
theorem matchedWeightLeft_le_mult (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (a : α) :
    matchedWeightLeft V_P V_Q hM a ≤ (V_P a).mult := by
  by_cases h : ∃ b : β, (a, b) ∈ pairsOfEdges hM
  · obtain ⟨b, hab⟩ := h
    rw [matchedWeightLeft_eq_min_of_mem_pairsOfEdges V_P V_Q hM hab]; exact min_le_left _ _
  · push Not at h; rw [matchedWeightLeft_eq_zero_of_unmatched V_P V_Q hM h]; exact Nat.zero_le _

/-- The matched multiplicity absorbed from `V_Q b` never exceeds `(V_Q b).mult`. -/
theorem matchedWeightRight_le_mult (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (b : β) :
    matchedWeightRight V_P V_Q hM b ≤ (V_Q b).mult := by
  by_cases h : ∃ a : α, (a, b) ∈ pairsOfEdges hM
  · obtain ⟨a, hab⟩ := h
    rw [matchedWeightRight_eq_min_of_mem_pairsOfEdges V_P V_Q hM hab]; exact min_le_right _ _
  · push Not at h; rw [matchedWeightRight_eq_zero_of_unmatched V_P V_Q hM h]; exact Nat.zero_le _

/-- Summing `matchedWeightLeft` over all `a : α` recovers the total matching weight
`∑ p ∈ pairsOfEdges hM, min (V_P p.1).mult (V_Q p.2).mult`. -/
theorem sum_matchedWeightLeft_eq [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ∑ a : α, matchedWeightLeft V_P V_Q hM a =
      ∑ p ∈ pairsOfEdges hM, min (V_P p.1).mult (V_Q p.2).mult := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := pairsOfEdges hM) (t := (Finset.univ : Finset α))
    (g := Prod.fst) (f := fun p : α × β ↦ min (V_P p.1).mult (V_Q p.2).mult)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [matchedWeightLeft_def]

/-- Summing `matchedWeightRight` over all `b : β` recovers the total matching weight
`∑ p ∈ pairsOfEdges hM, min (V_P p.1).mult (V_Q p.2).mult`. -/
theorem sum_matchedWeightRight_eq [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ∑ b : β, matchedWeightRight V_P V_Q hM b =
      ∑ p ∈ pairsOfEdges hM, min (V_P p.1).mult (V_Q p.2).mult := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := pairsOfEdges hM) (t := (Finset.univ : Finset β))
    (g := Prod.snd) (f := fun p : α × β ↦ min (V_P p.1).mult (V_Q p.2).mult)
    (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun b _ ↦ by rw [matchedWeightRight_def]

/-- Left cofactor polynomial $\tilde{P} / G$ formed from residual unmatched multiplicities of `V_P`.
-/
noncomputable def cofactorPolyLeft [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ℂ[X] :=
  ∏ a : α, (Polynomial.X - Polynomial.C (V_P a).center) ^
    ((V_P a).mult - matchedWeightLeft V_P V_Q hM a)

/-- Definitional characterization of `cofactorPolyLeft`. -/
theorem cofactorPolyLeft_def [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    cofactorPolyLeft V_P V_Q hM = ∏ a : α, (Polynomial.X - Polynomial.C (V_P a).center) ^
      ((V_P a).mult - matchedWeightLeft V_P V_Q hM a) := by rfl

/-- Right cofactor polynomial $\tilde{Q} / G$ formed from residual unmatched multiplicities of
`V_Q`. -/
noncomputable def cofactorPolyRight [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ℂ[X] :=
  ∏ b : β, (Polynomial.X - Polynomial.C (V_Q b).center) ^
    ((V_Q b).mult - matchedWeightRight V_P V_Q hM b)

/-- Definitional characterization of `cofactorPolyRight`. -/
theorem cofactorPolyRight_def [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    cofactorPolyRight V_P V_Q hM = ∏ b : β, (Polynomial.X - Polynomial.C (V_Q b).center) ^
      ((V_Q b).mult - matchedWeightRight V_P V_Q hM b) := by rfl

/-- Perturbed left polynomial $\tilde{P}(x) = G(x) \cdot \mathrm{cofactor}_L(x)$. -/
noncomputable def perturbedPolyLeft [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ℂ[X] :=
  approxGcdPoly V_P V_Q hM * cofactorPolyLeft V_P V_Q hM

/-- Definitional characterization of `perturbedPolyLeft`. -/
theorem perturbedPolyLeft_def [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    perturbedPolyLeft V_P V_Q hM = approxGcdPoly V_P V_Q hM * cofactorPolyLeft V_P V_Q hM := by rfl

/-- Perturbed right polynomial $\tilde{Q}(x) = G(x) \cdot \mathrm{cofactor}_R(x)$. -/
noncomputable def perturbedPolyRight [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ℂ[X] :=
  approxGcdPoly V_P V_Q hM * cofactorPolyRight V_P V_Q hM

/-- Definitional characterization of `perturbedPolyRight`. -/
theorem perturbedPolyRight_def [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    perturbedPolyRight V_P V_Q hM = approxGcdPoly V_P V_Q hM * cofactorPolyRight V_P V_Q hM := by
  rfl

@[simp] theorem monic_approxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (approxGcdPoly V_P V_Q hM).Monic :=
  Polynomial.monic_prod_of_monic (pairsOfEdges hM) _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _

@[simp] theorem monic_cofactorPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) : (cofactorPolyLeft V_P V_Q hM).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _

@[simp] theorem monic_cofactorPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
      : (cofactorPolyRight V_P V_Q hM).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _

@[simp] theorem monic_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M)
      : (perturbedPolyLeft V_P V_Q hM).Monic :=
  (monic_approxGcdPoly V_P V_Q hM).mul (monic_cofactorPolyLeft V_P V_Q hM)

@[simp] theorem monic_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyRight V_P V_Q hM).Monic :=
  (monic_approxGcdPoly V_P V_Q hM).mul (monic_cofactorPolyRight V_P V_Q hM)

private lemma natDegree_prod_X_sub_C_pow {F ι : Type*} [Field F] (S : Finset ι) (c : ι → F)
    (m : ι → ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (c i)) ^ m i).natDegree = ∑ i ∈ S, m i := by
  rw [Polynomial.natDegree_prod_of_monic S _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

/-- Natural-number degree of `approxGcdPoly V_P V_Q hM` equals the sum of matched edge weights. -/
theorem natDegree_approxGcdPoly_eq_sum (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (approxGcdPoly V_P V_Q hM).natDegree =
      ∑ p ∈ pairsOfEdges hM, min (V_P p.1).mult (V_Q p.2).mult :=
  natDegree_prod_X_sub_C_pow (pairsOfEdges hM) _ _

/-- Real-valued degree of `approxGcdPoly V_P V_Q hM` equals
`edgeMatchingWeight (rootMarriageWeight V_P V_Q) M`. -/
theorem natDegree_approxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ((approxGcdPoly V_P V_Q hM).natDegree : ℝ) =
      edgeMatchingWeight (rootMarriageWeight V_P V_Q) M := by
  rw [natDegree_approxGcdPoly_eq_sum, Nat.cast_sum]
  simp_rw [Nat.cast_min]
  rw [rootMarriageWeight_def, ← edgeMatchingWeight_edgesOfPairs (fun a ↦ (V_P a).mult)
      (fun b ↦ (V_Q b).mult) (pairsOfEdges hM), edgesOfPairs_pairsOfEdges hM]

@[simp, grind =] theorem natDegree_cofactorPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (cofactorPolyLeft V_P V_Q hM).natDegree =
      ∑ a : α, ((V_P a).mult - matchedWeightLeft V_P V_Q hM a) :=
  natDegree_prod_X_sub_C_pow Finset.univ _ _

@[simp, grind =] theorem natDegree_cofactorPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (cofactorPolyRight V_P V_Q hM).natDegree =
      ∑ b : β, ((V_Q b).mult - matchedWeightRight V_P V_Q hM b) :=
  natDegree_prod_X_sub_C_pow Finset.univ _ _

@[simp, grind =] theorem natDegree_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyLeft V_P V_Q hM).natDegree = ∑ a : α, (V_P a).mult := by
  rw [perturbedPolyLeft_def,
    (monic_approxGcdPoly V_P V_Q hM).natDegree_mul (monic_cofactorPolyLeft V_P V_Q hM),
    natDegree_approxGcdPoly_eq_sum, ← sum_matchedWeightLeft_eq V_P V_Q hM,
    natDegree_cofactorPolyLeft, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (matchedWeightLeft_le_mult V_P V_Q hM a)

@[simp, grind =] theorem natDegree_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyRight V_P V_Q hM).natDegree = ∑ b : β, (V_Q b).mult := by
  rw [perturbedPolyRight_def,
    (monic_approxGcdPoly V_P V_Q hM).natDegree_mul (monic_cofactorPolyRight V_P V_Q hM),
    natDegree_approxGcdPoly_eq_sum, ← sum_matchedWeightRight_eq V_P V_Q hM,
    natDegree_cofactorPolyRight, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ Nat.add_sub_of_le (matchedWeightRight_le_mult V_P V_Q hM b)

@[simp, grind =] theorem degree_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyLeft V_P V_Q hM).degree = ((∑ a : α, (V_P a).mult : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_perturbedPolyLeft V_P V_Q hM).ne_zero,
    natDegree_perturbedPolyLeft]

@[simp, grind =] theorem degree_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyRight V_P V_Q hM).degree = ((∑ b : β, (V_Q b).mult : ℕ) : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_perturbedPolyRight V_P V_Q hM).ne_zero,
    natDegree_perturbedPolyRight]

private lemma cofactorPoly_eq_unmatched_mul_matched {γ : Type*} [Fintype γ]
    (S : Finset (α × β)) (proj : α × β → γ)
    (hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, proj p₁ = proj p₂ → p₁ = p₂)
    (c : γ → ℂ) (m w : γ → ℕ) (f : α × β → ℕ)
    (hzero : ∀ g : γ, (∀ p ∈ S, proj p ≠ g) → w g = 0)
    (hsome : ∀ p ∈ S, w (proj p) = f p) :
    ∏ g : γ, (Polynomial.X - Polynomial.C (c g)) ^ (m g - w g) =
      (have := Classical.propDecidable
       (∏ g ∈ Finset.univ.filter (fun g : γ ↦ ∀ p ∈ S, proj p ≠ g),
          (Polynomial.X - Polynomial.C (c g)) ^ m g) *
        (∏ p ∈ S, (Polynomial.X - Polynomial.C (c (proj p))) ^ (m (proj p) - f p))) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset γ))
    (p := fun g : γ ↦ ∀ p ∈ S, proj p ≠ g)]
  congr 1
  · refine Finset.prod_congr (by ext g; simp) fun g hg ↦ ?_
    rw [hzero g (by simpa using hg), Nat.sub_zero]
  · have hfilt : Finset.univ.filter (fun g : γ ↦ ¬ ∀ p ∈ S, proj p ≠ g) = S.image proj := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, not_forall,
        not_not]
      exact ⟨fun ⟨p, hp, hpg⟩ ↦ ⟨p, hp, hpg⟩, fun ⟨p, hp, hpg⟩ ↦ ⟨p, hp, hpg⟩⟩
    rw [hfilt, Finset.prod_image fun p₁ hp₁ p₂ hp₂ h ↦ hinj p₁ hp₁ p₂ hp₂ h]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [hsome p hp]

/-- Explicit split of `perturbedPolyLeft` into `approxGcdPoly` times the product over unmatched
left clusters times the product of residual powers over matched pairs. -/
theorem perturbedPolyLeft_eq_mul_unmatched_mul_matched [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    perturbedPolyLeft V_P V_Q hM =
      (have := Classical.propDecidable
       approxGcdPoly V_P V_Q hM *
        (∏ a ∈ Finset.univ.filter (fun a : α ↦ ∀ b : β, (a, b) ∉ pairsOfEdges hM),
          (Polynomial.X - Polynomial.C (V_P a).center) ^ (V_P a).mult) *
        (∏ p ∈ pairsOfEdges hM, (Polynomial.X - Polynomial.C (V_P p.1).center) ^
          ((V_P p.1).mult - min (V_P p.1).mult (V_Q p.2).mult))) := by
  classical
  rw [perturbedPolyLeft_def, mul_assoc, cofactorPolyLeft_def,
    cofactorPoly_eq_unmatched_mul_matched (pairsOfEdges hM) Prod.fst
      (fun _ hp₁ _ hp₂ h ↦ pairsOfEdges_eq_of_fst_eq hM hp₁ hp₂ h)
      (fun a ↦ (V_P a).center) (fun a ↦ (V_P a).mult) (matchedWeightLeft V_P V_Q hM)
      (fun p ↦ min (V_P p.1).mult (V_Q p.2).mult)
      (fun a ha ↦ matchedWeightLeft_eq_zero_of_unmatched V_P V_Q hM fun b hab ↦ ha (a, b) hab rfl)
      (fun p hp ↦ matchedWeightLeft_eq_min_of_mem_pairsOfEdges V_P V_Q hM hp)]
  refine congrArg (approxGcdPoly V_P V_Q hM * ·)
    (congrArg (· * _) (Finset.prod_congr (by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h b hb ↦ h (a, b) hb rfl, fun h p hp hpa ↦ h p.2 (hpa ▸ hp)⟩) fun _ _ ↦ rfl))

/-- Explicit split of `perturbedPolyRight` into `approxGcdPoly` times the product over unmatched
right clusters times the product of residual powers over matched pairs. -/
theorem perturbedPolyRight_eq_mul_unmatched_mul_matched [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    perturbedPolyRight V_P V_Q hM =
      (have := Classical.propDecidable
       approxGcdPoly V_P V_Q hM *
        (∏ b ∈ Finset.univ.filter (fun b : β ↦ ∀ a : α, (a, b) ∉ pairsOfEdges hM),
          (Polynomial.X - Polynomial.C (V_Q b).center) ^ (V_Q b).mult) *
        (∏ p ∈ pairsOfEdges hM, (Polynomial.X - Polynomial.C (V_Q p.2).center) ^
          ((V_Q p.2).mult - min (V_P p.1).mult (V_Q p.2).mult))) := by
  classical
  rw [perturbedPolyRight_def, mul_assoc, cofactorPolyRight_def,
    cofactorPoly_eq_unmatched_mul_matched (pairsOfEdges hM) Prod.snd
      (fun _ hp₁ _ hp₂ h ↦ pairsOfEdges_eq_of_snd_eq hM hp₁ hp₂ h)
      (fun b ↦ (V_Q b).center) (fun b ↦ (V_Q b).mult) (matchedWeightRight V_P V_Q hM)
      (fun p ↦ min (V_P p.1).mult (V_Q p.2).mult)
      (fun b hb ↦ matchedWeightRight_eq_zero_of_unmatched V_P V_Q hM fun a hab ↦ hb (a, b) hab rfl)
      (fun p hp ↦ matchedWeightRight_eq_min_of_mem_pairsOfEdges V_P V_Q hM hp)]
  refine congrArg (approxGcdPoly V_P V_Q hM * ·)
    (congrArg (· * _) (Finset.prod_congr (by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h a ha ↦ h (a, b) ha rfl, fun h p hp hpb ↦ h p.1 (hpb ▸ hp)⟩) fun _ _ ↦ rfl))

private lemma interpolate_eval_of_natDegree_le {P : ℂ[X]} {n : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : Function.Injective x) (hdeg : P.natDegree ≤ n) :
    Lagrange.interpolate Finset.univ x (fun k ↦ P.eval (x k)) = P := by
  have hlt : P.degree < (((Finset.univ : Finset (Fin (n + 1))).card : ℕ) : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.degree_le_of_natDegree_le hdeg).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n))
  classical
  exact (Lagrange.eq_interpolate hx.injOn hlt).symm

/-- Lagrange node-value representation of `approxGcdPoly V_P V_Q hM` on `n + 1` distinct complex
nodes whenever `(approxGcdPoly V_P V_Q hM).natDegree ≤ n`. -/
theorem interpolate_eval_approxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {n : ℕ}
    {x : Fin (n + 1) → ℂ} (hx : Function.Injective x)
    (hdeg : (approxGcdPoly V_P V_Q hM).natDegree ≤ n) :
    Lagrange.interpolate Finset.univ x (fun k ↦ (approxGcdPoly V_P V_Q hM).eval (x k)) =
      approxGcdPoly V_P V_Q hM :=
  interpolate_eval_of_natDegree_le hx hdeg

/-- Lagrange node-value representation of `perturbedPolyLeft V_P V_Q hM` on `n + 1` distinct
complex nodes whenever `∑ a, (V_P a).mult ≤ n`. -/
theorem interpolate_eval_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {n : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : Function.Injective x) (hdeg : ∑ a : α, (V_P a).mult ≤ n) :
    Lagrange.interpolate Finset.univ x (fun k ↦ (perturbedPolyLeft V_P V_Q hM).eval (x k)) =
      perturbedPolyLeft V_P V_Q hM :=
  interpolate_eval_of_natDegree_le hx ((natDegree_perturbedPolyLeft V_P V_Q hM).trans_le hdeg)

/-- Lagrange node-value representation of `perturbedPolyRight V_P V_Q hM` on `n + 1` distinct
complex nodes whenever `∑ b, (V_Q b).mult ≤ n`. -/
theorem interpolate_eval_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {n : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : Function.Injective x) (hdeg : ∑ b : β, (V_Q b).mult ≤ n) :
    Lagrange.interpolate Finset.univ x (fun k ↦ (perturbedPolyRight V_P V_Q hM).eval (x k)) =
      perturbedPolyRight V_P V_Q hM :=
  interpolate_eval_of_natDegree_le hx ((natDegree_perturbedPolyRight V_P V_Q hM).trans_le hdeg)

end ApproxPolynomials

/-! ### Exact GCD Recovery under Sigma-Separation and Maximal Matchings -/

section ExactGcdRecovery

variable {α β : Type*}

/-- `approxGcdPoly V_P V_Q hM` divides `perturbedPolyLeft V_P V_Q hM`. -/
theorem approxGcdPoly_dvd_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    approxGcdPoly V_P V_Q hM ∣ perturbedPolyLeft V_P V_Q hM :=
  by rw [perturbedPolyLeft_def]; exact dvd_mul_right _ _

/-- `approxGcdPoly V_P V_Q hM` divides `perturbedPolyRight V_P V_Q hM`. -/
theorem approxGcdPoly_dvd_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    approxGcdPoly V_P V_Q hM ∣ perturbedPolyRight V_P V_Q hM :=
  by rw [perturbedPolyRight_def]; exact dvd_mul_right _ _

/-- `approxGcdPoly V_P V_Q hM` divides `monicGcd (perturbedPolyLeft ...) (perturbedPolyRight ...)`.
-/
theorem approxGcdPoly_dvd_monicGcd [Fintype α] [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    approxGcdPoly V_P V_Q hM ∣
      monicGcd (perturbedPolyLeft V_P V_Q hM) (perturbedPolyRight V_P V_Q hM) :=
  dvd_monicGcd (approxGcdPoly_dvd_perturbedPolyLeft V_P V_Q hM)
    (approxGcdPoly_dvd_perturbedPolyRight V_P V_Q hM)

/-- Predicate stating that distinct cluster centers in `V` are pairwise separated by Euclidean
distance strictly greater than `σ`. -/
def IsSigmaSeparated {α : Type*} (V : α → RootCluster) (σ : ℝ) : Prop :=
  ∀ a₁ a₂ : α, a₁ ≠ a₂ → σ < ‖(V a₁).center - (V a₂).center‖

/-- Definitional characterization of `IsSigmaSeparated`. -/
theorem isSigmaSeparated_def {α : Type*} (V : α → RootCluster) (σ : ℝ) :
    IsSigmaSeparated V σ = (∀ a₁ a₂ : α, a₁ ≠ a₂ → σ < ‖(V a₁).center - (V a₂).center‖) := by rfl

@[simp, grind =] theorem isSigmaSeparated_iff {α : Type*} (V : α → RootCluster) (σ : ℝ) :
    IsSigmaSeparated V σ ↔ ∀ a₁ a₂ : α, a₁ ≠ a₂ → σ < ‖(V a₁).center - (V a₂).center‖ :=
  by exact Iff.rfl

private lemma exists_center_of_prod_isRoot {ι : Type*} (S : Finset ι) (c : ι → ℂ) (m : ι → ℕ)
    {z : ℂ} (hz : (∏ i ∈ S, (Polynomial.X - Polynomial.C (c i)) ^ m i).IsRoot z) :
    ∃ i ∈ S, z = c i ∧ 0 < m i := by
  rw [Polynomial.IsRoot.def, Polynomial.eval_prod] at hz
  obtain ⟨i, hi, hzi⟩ := Finset.prod_eq_zero_iff.mp hz
  simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    pow_eq_zero_iff'] at hzi
  exact ⟨i, hi, sub_eq_zero.mp hzi.1, Nat.pos_of_ne_zero hzi.2⟩

private lemma exists_pair_of_mem_matching_rootMarriage {V_P : α → RootCluster}
    {V_Q : β → RootCluster} {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) {f : Sym2 (α ⊕ β)} (hf : f ∈ M) :
    ∃ p ∈ pairsOfEdges hM, f = s(.inl p.1, .inr p.2) := by
  have heq : edgesOfPairs (pairsOfEdges hM) = M := edgesOfPairs_pairsOfEdges hM
  rw [← heq, mem_edgesOfPairs] at hf
  obtain ⟨p, hp, hpe⟩ := hf
  exact ⟨p, hp, hpe.symm⟩

/-- Every inclusion-maximal matching finset is a finset matching. -/
theorem isMatchingFinset_of_isMaximalMatchingSet {V : Type*} {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsMaximalMatchingSet (↑M : Set (Sym2 V))) :
    G.IsMatchingFinset M :=
  ((isMaximalMatchingSet_coe_iff_forall_not_disjoint G M).mp hM).1

/-- Every maximum weight matching is a finset matching. -/
theorem IsMaxWeightMatching.isMatchingFinset {V : Type*} {G : SimpleGraph V} {W : Sym2 V → ℝ}
    {M : Finset (Sym2 V)} (hM : IsMaxWeightMatching G W M) : G.IsMatchingFinset M :=
  ((isMaxWeightMatching_def G W M).mp hM).1

/-- For nonnegative tolerance `σ`, whenever `V_P` and `V_Q` are `σ`-separated and `M` is an
inclusion-maximal matching in `rootMarriageGraph V_P V_Q σ`, the left and right cofactors
have no common complex root and are therefore relatively prime in `ℂ[X]`. -/
theorem isRelPrime_cofactorPoly_of_isMaximalMatchingSet [Fintype α] [Fintype β]
    {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ} (hσ : 0 ≤ σ)
    (hsepP : IsSigmaSeparated V_P σ) (hsepQ : IsSigmaSeparated V_Q σ)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β)))) :
    IsRelPrime (cofactorPolyLeft V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM))
      (cofactorPolyRight V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM)) := by
  have hM_match : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M :=
    isMatchingFinset_of_isMaximalMatchingSet hM
  intro d hdL hdR; by_contra hnu
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (monic_cofactorPolyLeft V_P V_Q hM_match).ne_zero hdL
  have hdeg_ne : d.degree ≠ 0 := fun hdeg0 ↦ by
    have hdc := Polynomial.eq_C_of_degree_eq_zero hdeg0
    have hc0 : d.coeff 0 ≠ 0 := fun hc ↦ hd_ne (by rw [hdc, hc, map_zero])
    exact hnu (hdc ▸ Polynomial.isUnit_C.mpr hc0.isUnit)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d hdeg_ne
  obtain ⟨a, _, hza, ha_lt⟩ := exists_center_of_prod_isRoot Finset.univ _ _ (hz.dvd hdL)
  obtain ⟨b, _, hzb, hb_lt⟩ := exists_center_of_prod_isRoot Finset.univ _ _ (hz.dvd hdR)
  have hcenter_eq : (V_P a).center = (V_Q b).center := hza.symm.trans hzb
  let e : Sym2 (α ⊕ β) := s(.inl a, .inr b)
  have heG : e ∈ (rootMarriageGraph V_P V_Q σ).edgeSet := by
    rw [SimpleGraph.mem_edgeSet, rootMarriageGraph_adj_inl_inr, hcenter_eq, sub_self, norm_zero]
    exact hσ
  have heM : e ∉ M := fun hin ↦ by
    have hab : (a, b) ∈ pairsOfEdges hM_match := (mem_pairsOfEdges hM_match (a, b)).mpr hin
    have hL := matchedWeightLeft_eq_min_of_mem_pairsOfEdges V_P V_Q hM_match hab
    have hR := matchedWeightRight_eq_min_of_mem_pairsOfEdges V_P V_Q hM_match hab
    omega
  obtain ⟨f, hfM, hndisj⟩ :=
    ((isMaximalMatchingSet_coe_iff_forall_not_disjoint _ M).mp hM).2 e heG heM
  obtain ⟨⟨a', b'⟩, hp', rfl⟩ := exists_pair_of_mem_matching_rootMarriage hM_match hfM
  obtain ⟨v, hve, hvf⟩ := Set.not_disjoint_iff.mp hndisj
  have hp_dist : ‖(V_P a').center - (V_Q b').center‖ ≤ σ :=
    ((isValidBipartitePairMatching_def _ _ _ _).mp
      (isValidBipartitePairMatching_pairsOfEdges hM_match)).1 (a', b') hp'
  rcases Sym2.mem_iff.mp hve with rfl | rfl <;> rcases Sym2.mem_iff.mp hvf with hv | hv
  · have haa' := Sum.inl.inj hv; subst haa'
    have hsep := (isSigmaSeparated_iff V_Q σ).mp hsepQ b b' (by rintro rfl; exact heM hfM)
    rw [← hcenter_eq] at hsep; linarith
  · cases hv
  · cases hv
  · have hbb' := Sum.inr.inj hv; subst hbb'
    have hsep := (isSigmaSeparated_iff V_P σ).mp hsepP a' a (by rintro rfl; exact heM hfM)
    rw [hcenter_eq] at hsep; linarith

private theorem monicGcd_mul_eq_of_isRelPrime {G C₁ C₂ : ℂ[X]} (hG : G.Monic) (hC₁ : C₁ ≠ 0)
    (hrel : IsRelPrime C₁ C₂) : monicGcd (G * C₁) (G * C₂) = G := by
  have hd_left := dvd_monicGcd (dvd_mul_right G C₁) (dvd_mul_right G C₂)
  have ⟨Q, hQ⟩ := hd_left
  have hQ₁ : Q ∣ C₁ :=
    (mul_dvd_mul_iff_left hG.ne_zero).mp (hQ ▸ monicGcd_dvd_left (G * C₁) (G * C₂))
  have hQ₂ : Q ∣ C₂ :=
    (mul_dvd_mul_iff_left hG.ne_zero).mp (hQ ▸ monicGcd_dvd_right (G * C₁) (G * C₂))
  have hd_right : monicGcd (G * C₁) (G * C₂) ∣ G := by
    rw [hQ]
    have hGQ : G * Q ∣ G * 1 := mul_dvd_mul dvd_rfl (hrel hQ₁ hQ₂).dvd
    rwa [mul_one] at hGQ
  exact Polynomial.eq_of_monic_of_associated
    (monic_monicGcd_of_ne_zero_left (mul_ne_zero hG.ne_zero hC₁)) hG
    (associated_of_dvd_dvd hd_right hd_left)

/-- **Exact GCD Recovery Theorem**: for nonnegative tolerance `σ`, if `V_P` and `V_Q` are
`σ`-separated and `M` is an inclusion-maximal matching of `rootMarriageGraph V_P V_Q σ`,
then `monicGcd (perturbedPolyLeft V_P V_Q _) (perturbedPolyRight V_P V_Q _)` equals
`approxGcdPoly V_P V_Q _`. -/
theorem monicGcd_perturbedPoly_eq_approxGcdPoly [Fintype α] [Fintype β]
    {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ} (hσ : 0 ≤ σ)
    (hsepP : IsSigmaSeparated V_P σ) (hsepQ : IsSigmaSeparated V_Q σ)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β)))) :
    monicGcd (perturbedPolyLeft V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM))
        (perturbedPolyRight V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM)) =
      approxGcdPoly V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM) := by
  rw [perturbedPolyLeft_def, perturbedPolyRight_def]
  exact monicGcd_mul_eq_of_isRelPrime (monic_approxGcdPoly V_P V_Q _)
    (monic_cofactorPolyLeft V_P V_Q _).ne_zero
    (isRelPrime_cofactorPoly_of_isMaximalMatchingSet hσ hsepP hsepQ hM)

/-- Exact GCD recovery specialized to any maximum weight matching `M` of
`rootMarriageGraph V_P V_Q σ` when all cluster multiplicities are strictly positive. -/
theorem monicGcd_perturbedPoly_eq_approxGcdPoly_of_isMaxWeightMatching [Fintype α] [Fintype β]
    {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ} (hσ : 0 ≤ σ)
    (hsepP : IsSigmaSeparated V_P σ) (hsepQ : IsSigmaSeparated V_Q σ)
    (hposP : ∀ a : α, 0 < (V_P a).mult) (hposQ : ∀ b : β, 0 < (V_Q b).mult)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : IsMaxWeightMatching (rootMarriageGraph V_P V_Q σ) (rootMarriageWeight V_P V_Q) M) :
    monicGcd (perturbedPolyLeft V_P V_Q hM.isMatchingFinset)
        (perturbedPolyRight V_P V_Q hM.isMatchingFinset) =
      approxGcdPoly V_P V_Q hM.isMatchingFinset :=
  monicGcd_perturbedPoly_eq_approxGcdPoly hσ hsepP hsepQ
    (hM.isMaximalMatchingSet_rootMarriageGraph hposP hposQ)

/-- Exact GCD recovery specialized to the greedy matching `greedyMWM L` on any edge list `L`
enumerating `(rootMarriageGraph V_P V_Q σ).edgeSet`. -/
theorem monicGcd_perturbedPoly_eq_approxGcdPoly_greedyMWM [Fintype α] [Fintype β]
    {V_P : α → RootCluster} {V_Q : β → RootCluster} {σ : ℝ} (hσ : 0 ≤ σ)
    (hsepP : IsSigmaSeparated V_P σ) (hsepQ : IsSigmaSeparated V_Q σ)
    {L : List (Sym2 (α ⊕ β))}
    (hL : ∀ e, e ∈ L ↔ e ∈ (rootMarriageGraph V_P V_Q σ).edgeSet) :
    monicGcd
        (perturbedPolyLeft V_P V_Q (greedyMWM_isMatchingFinset fun e he ↦ (hL e).mp he))
        (perturbedPolyRight V_P V_Q (greedyMWM_isMatchingFinset fun e he ↦ (hL e).mp he)) =
      approxGcdPoly V_P V_Q (greedyMWM_isMatchingFinset fun e he ↦ (hL e).mp he) :=
  monicGcd_perturbedPoly_eq_approxGcdPoly hσ hsepP hsepQ (greedyMWM_isMaximalMatchingSet hL)

end ExactGcdRecovery

/-! ### Root-Pseudometric Closeness Bounds and Real-Polynomial Lifting -/

section ClosenessAndRealLifting

variable {α β : Type*}

private lemma roots_prod_X_sub_C_pow {ι : Type*} (S : Finset ι) (c : ι → ℂ) (m : ι → ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (c i)) ^ m i).roots =
      ∑ i ∈ S, Multiset.replicate (m i) (c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have hm₁ : ((Polynomial.X - Polynomial.C (c i)) ^ m i).Monic :=
      (Polynomial.monic_X_sub_C _).pow _
    have hm₂ : (∏ j ∈ S, (Polynomial.X - Polynomial.C (c j)) ^ m j).Monic :=
      Polynomial.monic_prod_of_monic S _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _
    rw [Finset.prod_insert hi, Polynomial.roots_mul (hm₁.mul hm₂).ne_zero,
      Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, ih,
      Finset.sum_insert hi]

@[simp, grind =] theorem roots_approxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (approxGcdPoly V_P V_Q hM).roots = ∑ p ∈ pairsOfEdges hM,
      Multiset.replicate (min (V_P p.1).mult (V_Q p.2).mult)
        (mergeClusters (V_P p.1) (V_Q p.2)).center :=
  roots_prod_X_sub_C_pow (pairsOfEdges hM) _ _

@[simp, grind =] theorem roots_cofactorPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (cofactorPolyLeft V_P V_Q hM).roots = ∑ a : α,
      Multiset.replicate ((V_P a).mult - matchedWeightLeft V_P V_Q hM a) (V_P a).center :=
  roots_prod_X_sub_C_pow Finset.univ _ _

@[simp, grind =] theorem roots_cofactorPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (cofactorPolyRight V_P V_Q hM).roots = ∑ b : β,
      Multiset.replicate ((V_Q b).mult - matchedWeightRight V_P V_Q hM b) (V_Q b).center :=
  roots_prod_X_sub_C_pow Finset.univ _ _

@[simp, grind =] theorem roots_perturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyLeft V_P V_Q hM).roots =
      (approxGcdPoly V_P V_Q hM).roots + (cofactorPolyLeft V_P V_Q hM).roots :=
  by rw [perturbedPolyLeft_def, Polynomial.roots_mul (monic_perturbedPolyLeft V_P V_Q hM).ne_zero]

@[simp, grind =] theorem roots_perturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedPolyRight V_P V_Q hM).roots =
      (approxGcdPoly V_P V_Q hM).roots + (cofactorPolyRight V_P V_Q hM).roots :=
  by rw [perturbedPolyRight_def, Polynomial.roots_mul (monic_perturbedPolyRight V_P V_Q hM).ne_zero]

/-- `DegreeNPoly ℂ` wrapper for `clusteredFamilyPoly V`. -/
noncomputable def clusteredFamilyDegreeNPoly [Fintype α] (V : α → RootCluster) :
    DegreeNPoly ℂ (∑ a : α, (V a).mult) := ⟨clusteredFamilyPoly V, degree_clusteredFamilyPoly V⟩

@[simp, grind =] theorem coe_clusteredFamilyDegreeNPoly [Fintype α] (V : α → RootCluster) :
    (clusteredFamilyDegreeNPoly V).1 = clusteredFamilyPoly V := by rfl

/-- `DegreeNPoly ℂ` wrapper for `perturbedPolyLeft V_P V_Q hM`. -/
noncomputable def perturbedDegreeNPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    DegreeNPoly ℂ (∑ a : α, (V_P a).mult) :=
  ⟨perturbedPolyLeft V_P V_Q hM, degree_perturbedPolyLeft V_P V_Q hM⟩

@[simp, grind =] theorem coe_perturbedDegreeNPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedDegreeNPolyLeft V_P V_Q hM).1 = perturbedPolyLeft V_P V_Q hM := by rfl

/-- `DegreeNPoly ℂ` wrapper for `perturbedPolyRight V_P V_Q hM`. -/
noncomputable def perturbedDegreeNPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    DegreeNPoly ℂ (∑ b : β, (V_Q b).mult) :=
  ⟨perturbedPolyRight V_P V_Q hM, degree_perturbedPolyRight V_P V_Q hM⟩

@[simp, grind =] theorem coe_perturbedDegreeNPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (perturbedDegreeNPolyRight V_P V_Q hM).1 = perturbedPolyRight V_P V_Q hM := by rfl

private lemma exists_aligned_lists_of_finset {ι : Type*} (S : Finset ι) (c mc : ι → ℂ)
    (m w : ι → ℕ) {B : ℝ} (hB : 0 ≤ B) (hw_le : ∀ i ∈ S, w i ≤ m i)
    (hnorm : ∀ i ∈ S, 0 < w i → ‖c i - mc i‖ ≤ B) :
    ∃ L₁ L₂ : List ℂ,
      (L₁ : Multiset ℂ) = ∑ i ∈ S, Multiset.replicate (m i) (c i) ∧
      (L₂ : Multiset ℂ) = (∑ i ∈ S, Multiset.replicate (w i) (mc i)) +
        ∑ i ∈ S, Multiset.replicate (m i - w i) (c i) ∧
      L₁.length = L₂.length ∧
      ∀ k (hk₁ : k < L₁.length) (hk₂ : k < L₂.length), ‖L₁[k] - L₂[k]‖ ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], [], by simp, by simp, rfl, fun _ hk ↦ by simp at hk⟩
  | insert i S hi ih =>
    obtain ⟨L₁, L₂, hL₁, hL₂, hlen, hbd⟩ := ih (fun j hj ↦ hw_le j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hnorm j (Finset.mem_insert_of_mem hj))
    have hwi : w i ≤ m i := hw_le i (Finset.mem_insert_self i S)
    let B₁ : List ℂ := List.replicate (m i) (c i)
    let B₂ : List ℂ := List.replicate (w i) (mc i) ++ List.replicate (m i - w i) (c i)
    have hB_len : B₁.length = B₂.length := by simp [B₁, B₂]; omega
    refine ⟨B₁ ++ L₁, B₂ ++ L₂, ?_, ?_, by simp [hB_len, hlen], fun k hk₁ hk₂ ↦ ?_⟩
    · simp only [Finset.sum_insert hi, B₁]; rw [← Multiset.coe_add, hL₁, Multiset.coe_replicate]
    · simp only [Finset.sum_insert hi, B₂]
      rw [← Multiset.coe_add, ← Multiset.coe_add, hL₂, Multiset.coe_replicate,
        Multiset.coe_replicate]; abel
    · rw [List.length_append] at hk₁ hk₂
      by_cases hkB : k < B₁.length
      · rw [List.getElem_append_left hkB, List.getElem_append_left (hB_len ▸ hkB)]
        simp only [B₁, List.getElem_replicate]
        by_cases hkw : k < w i
        · rw [List.getElem_append_left (by simpa), List.getElem_replicate]
          exact hnorm i (Finset.mem_insert_self i S) (Nat.zero_lt_of_lt hkw)
        · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt hkw),
            List.getElem_replicate, sub_self, norm_zero]; exact hB
      · have hle : B₁.length ≤ k := Nat.le_of_not_lt hkB
        rw [List.getElem_append_right hle, List.getElem_append_right (hB_len ▸ hle)]
        simpa [hB_len] using hbd (k - B₁.length) (by omega) (by omega)

private lemma exists_aligned_rootTuples_of_proj {α β γ : Type*} [Fintype γ]
    (S : Finset (α × β)) (proj : α × β → γ)
    (hinj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, proj p₁ = proj p₂ → p₁ = p₂) (c : γ → ℂ) (m w : γ → ℕ)
    (f : α × β → ℕ) (fc : α × β → ℂ) {B : ℝ} (hB : 0 ≤ B) (hw_le : ∀ g : γ, w g ≤ m g)
    (hzero : ∀ g : γ, (∀ p ∈ S, proj p ≠ g) → w g = 0)
    (hsome : ∀ p ∈ S, w (proj p) = f p ∧ (0 < f p → ‖c (proj p) - fc p‖ ≤ B)) :
    ∃ R₁ R₂ : Fin (∑ g : γ, m g) → ℂ,
      (List.ofFn R₁ : Multiset ℂ) = ∑ g : γ, Multiset.replicate (m g) (c g) ∧
      (List.ofFn R₂ : Multiset ℂ) = (∑ p ∈ S, Multiset.replicate (f p) (fc p)) +
        ∑ g : γ, Multiset.replicate (m g - w g) (c g) ∧
      ∀ k : Fin (∑ g : γ, m g), ‖R₁ k - R₂ k‖ ≤ B := by
  classical
  let mc : γ → ℂ := fun g ↦ if h : ∃ p ∈ S, proj p = g then fc h.choose else c g
  have hnorm : ∀ g : γ, 0 < w g → ‖c g - mc g‖ ≤ B := fun g hg ↦ by
    by_cases h : ∃ p ∈ S, proj p = g
    · obtain ⟨hp, hpg⟩ := h.choose_spec
      simp only [mc, dite_eq_left h]
      have hs := hsome h.choose hp
      have hw_eq : w g = f h.choose := by have h1 := hs.1; rwa [hpg] at h1
      have hle := hs.2 (by omega)
      rwa [hpg] at hle
    · push Not at h; rw [hzero g h] at hg; exact absurd hg (Nat.lt_irrefl 0)
  obtain ⟨L₁, L₂, hL₁, hL₂, hlen, hbd⟩ := exists_aligned_lists_of_finset Finset.univ c mc m w hB
    (fun g _ ↦ hw_le g) (fun g _ ↦ hnorm g)
  have hcard : L₁.length = ∑ g : γ, m g := by simpa using congrArg Multiset.card hL₁
  let R₁ : Fin (∑ g : γ, m g) → ℂ := fun k ↦ L₁[k.1]'(by omega)
  let R₂ : Fin (∑ g : γ, m g) → ℂ := fun k ↦ L₂[k.1]'(by omega)
  have hof₁ : List.ofFn R₁ = L₁ := List.ext_getElem (by simp [hcard]) fun k hk _ ↦ by simp [R₁]
  have hof₂ : List.ofFn R₂ = L₂ :=
    List.ext_getElem (by simp [hcard.symm.trans hlen]) fun k hk _ ↦ by simp [R₂]
  have hsum : ∑ g : γ, Multiset.replicate (w g) (mc g) =
      ∑ p ∈ S, Multiset.replicate (f p) (fc p) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := (Finset.univ : Finset γ)) (g := proj)
      (f := fun p ↦ Multiset.replicate (f p) (fc p)) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases h : ∃ p ∈ S, proj p = g
    · obtain ⟨p₀, hp₀, hpg⟩ := h
      have hex : ∃ p ∈ S, proj p = g := ⟨p₀, hp₀, hpg⟩
      have hch := hinj _ hex.choose_spec.1 p₀ hp₀ (hex.choose_spec.2.trans hpg.symm)
      have hfilt : (@Finset.filter (α × β) (fun p ↦ proj p = g)
          (fun _ ↦ Classical.propDecidable _) S) = {p₀} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hp, h'⟩ ↦ hinj p hp p₀ hp₀ (h'.trans hpg.symm), fun h' ↦ h'.symm ▸ ⟨hp₀, hpg⟩⟩
      rw [hfilt, Finset.sum_singleton]
      have hmc_g : mc g = fc p₀ := by simp only [mc, dite_eq_left hex, hch]
      rw [hmc_g, ← hpg, (hsome p₀ hp₀).1]
    · push Not at h
      rw [hzero g h, Multiset.replicate_zero, filter_proj_eq_empty S proj g h, Finset.sum_empty]
  exact ⟨R₁, R₂, hof₁ ▸ hL₁, hsum ▸ (hof₂ ▸ hL₂), fun k ↦ hbd k.1 (by omega) (by omega)⟩

/-- Explicit aligned root tuples for `clusteredFamilyPoly V_P` and `perturbedPolyLeft V_P V_Q hM`
whose entries differ pairwise by at most `max σ 0`. -/
theorem exists_aligned_rootTuples_left [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ∃ R_clust R_pert : Fin (∑ a : α, (V_P a).mult) → ℂ,
      IsComplexRootTuple (clusteredFamilyPoly V_P) R_clust ∧
      IsComplexRootTuple (perturbedPolyLeft V_P V_Q hM) R_pert ∧
      ∀ k : Fin (∑ a : α, (V_P a).mult), ‖R_clust k - R_pert k‖ ≤ max σ 0 := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hbd⟩ := exists_aligned_rootTuples_of_proj (pairsOfEdges hM) Prod.fst
    (fun _ hp₁ _ hp₂ h ↦ pairsOfEdges_eq_of_fst_eq hM hp₁ hp₂ h) (fun a ↦ (V_P a).center)
    (fun a ↦ (V_P a).mult) (matchedWeightLeft V_P V_Q hM)
    (fun p ↦ min (V_P p.1).mult (V_Q p.2).mult)
    (fun p ↦ (mergeClusters (V_P p.1) (V_Q p.2)).center) (le_max_right σ 0)
    (matchedWeightLeft_le_mult V_P V_Q hM)
    (fun a ha ↦ matchedWeightLeft_eq_zero_of_unmatched V_P V_Q hM fun b hab ↦ ha (a, b) hab rfl)
    fun p hp ↦ ⟨matchedWeightLeft_eq_min_of_mem_pairsOfEdges V_P V_Q hM hp, fun hpos ↦
      norm_center_sub_mergeClusters_left_le (by omega)
        ((((isValidBipartitePairMatching_def _ _ _ _).mp
          (isValidBipartitePairMatching_pairsOfEdges hM)).1 p hp).trans (le_max_left σ 0))⟩
  exact ⟨R₁, R₂, by rw [isComplexRootTuple_iff, roots_clusteredFamilyPoly]; exact hR₁,
    by rw [isComplexRootTuple_iff, roots_perturbedPolyLeft, roots_approxGcdPoly,
      roots_cofactorPolyLeft]; exact hR₂, hbd⟩

/-- Explicit aligned root tuples for `clusteredFamilyPoly V_Q` and `perturbedPolyRight V_P V_Q hM`
whose entries differ pairwise by at most `max σ 0`. -/
theorem exists_aligned_rootTuples_right [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    ∃ R_clust R_pert : Fin (∑ b : β, (V_Q b).mult) → ℂ,
      IsComplexRootTuple (clusteredFamilyPoly V_Q) R_clust ∧
      IsComplexRootTuple (perturbedPolyRight V_P V_Q hM) R_pert ∧
      ∀ k : Fin (∑ b : β, (V_Q b).mult), ‖R_clust k - R_pert k‖ ≤ max σ 0 := by
  obtain ⟨R₁, R₂, hR₁, hR₂, hbd⟩ := exists_aligned_rootTuples_of_proj (pairsOfEdges hM) Prod.snd
    (fun _ hp₁ _ hp₂ h ↦ pairsOfEdges_eq_of_snd_eq hM hp₁ hp₂ h) (fun b ↦ (V_Q b).center)
    (fun b ↦ (V_Q b).mult) (matchedWeightRight V_P V_Q hM)
    (fun p ↦ min (V_P p.1).mult (V_Q p.2).mult)
    (fun p ↦ (mergeClusters (V_P p.1) (V_Q p.2)).center) (le_max_right σ 0)
    (matchedWeightRight_le_mult V_P V_Q hM)
    (fun b hb ↦ matchedWeightRight_eq_zero_of_unmatched V_P V_Q hM fun a hab ↦ hb (a, b) hab rfl)
    fun p hp ↦ ⟨matchedWeightRight_eq_min_of_mem_pairsOfEdges V_P V_Q hM hp, fun hpos ↦
      norm_center_sub_mergeClusters_right_le (by omega)
        ((((isValidBipartitePairMatching_def _ _ _ _).mp
          (isValidBipartitePairMatching_pairsOfEdges hM)).1 p hp).trans (le_max_left σ 0))⟩
  exact ⟨R₁, R₂, by rw [isComplexRootTuple_iff, roots_clusteredFamilyPoly]; exact hR₁,
    by rw [isComplexRootTuple_iff, roots_perturbedPolyRight, roots_approxGcdPoly,
      roots_cofactorPolyRight]; exact hR₂, hbd⟩

private lemma complexRootPseudometric_le_of_aligned {n : ℕ} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f g : DegreeNPoly ℂ n} {R₁ R₂ : Fin n → ℂ} (h₁ : IsComplexRootTuple f.1 R₁)
    (h₂ : IsComplexRootTuple g.1 R₂) {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ i : Fin n, ‖R₁ i - R₂ i‖ ≤ B) :
    complexRootPseudometric (piLpComplexMetric n p) f g ≤ B := by
  have hle := complexRootPseudometric_le_of_isComplexRootTuple
    (isPermInvariantMetric_piLpComplexMetric n p) h₁ h₂ 1
  rw [permAct_one] at hle
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (1 / ((0 : ℕ) : ℝ)) * metricDist (piLpComplexMetric 0 p) R₁ R₂ = 0 := by simp
    rw [h0] at hle; exact hle.trans hB
  · exact hle.trans (one_div_mul_piLpComplexMetric_le_of_norm_le hn p hB hbd)

/-- For every `1 ≤ p ≤ ∞` and `σ ≥ 0`, `clusteredFamilyDegreeNPoly V_P` and
`perturbedDegreeNPolyLeft V_P V_Q hM` lie within `σ` in the `ℓ_p` root-pseudometric. -/
theorem complexRootPseudometric_clustered_perturbedLeft_le [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} (hσ : 0 ≤ σ) {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    complexRootPseudometric (piLpComplexMetric (∑ a : α, (V_P a).mult) p)
      (clusteredFamilyDegreeNPoly V_P) (perturbedDegreeNPolyLeft V_P V_Q hM) ≤ σ := by
  obtain ⟨R₁, R₂, h₁, h₂, hbd⟩ := exists_aligned_rootTuples_left V_P V_Q hM
  exact complexRootPseudometric_le_of_aligned p h₁ h₂ hσ (by simpa [max_eq_left hσ] using hbd)

/-- For every `1 ≤ p ≤ ∞` and `σ ≥ 0`, `clusteredFamilyDegreeNPoly V_Q` and
`perturbedDegreeNPolyRight V_P V_Q hM` lie within `σ` in the `ℓ_p` root-pseudometric. -/
theorem complexRootPseudometric_clustered_perturbedRight_le [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} (hσ : 0 ≤ σ) {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    complexRootPseudometric (piLpComplexMetric (∑ b : β, (V_Q b).mult) p)
      (clusteredFamilyDegreeNPoly V_Q) (perturbedDegreeNPolyRight V_P V_Q hM) ≤ σ := by
  obtain ⟨R₁, R₂, h₁, h₂, hbd⟩ := exists_aligned_rootTuples_right V_P V_Q hM
  exact complexRootPseudometric_le_of_aligned p h₁ h₂ hσ (by simpa [max_eq_left hσ] using hbd)

/-- Triangle bound for `perturbedDegreeNPolyLeft` from an arbitrary `P : DegreeNPoly ℂ n`. -/
theorem complexRootPseudometric_perturbedLeft_le_add [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} (hσ : 0 ≤ σ) {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (P : DegreeNPoly ℂ (∑ a : α, (V_P a).mult)) {τ_P : ℝ}
    (hP : complexRootPseudometric (piLpComplexMetric (∑ a : α, (V_P a).mult) p) P
      (clusteredFamilyDegreeNPoly V_P) ≤ τ_P) :
    complexRootPseudometric (piLpComplexMetric (∑ a : α, (V_P a).mult) p) P
      (perturbedDegreeNPolyLeft V_P V_Q hM) ≤ τ_P + σ :=
  (complexRootPseudometric_triangle (isPermInvariantMetric_piLpComplexMetric _ p) P
    (clusteredFamilyDegreeNPoly V_P) (perturbedDegreeNPolyLeft V_P V_Q hM)).trans
    (add_le_add hP (complexRootPseudometric_clustered_perturbedLeft_le V_P V_Q hσ hM p))

/-- Triangle bound for `perturbedDegreeNPolyRight` from an arbitrary `Q : DegreeNPoly ℂ m`. -/
theorem complexRootPseudometric_perturbedRight_le_add [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} (hσ : 0 ≤ σ) {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Q : DegreeNPoly ℂ (∑ b : β, (V_Q b).mult)) {τ_Q : ℝ}
    (hQ : complexRootPseudometric (piLpComplexMetric (∑ b : β, (V_Q b).mult) p) Q
      (clusteredFamilyDegreeNPoly V_Q) ≤ τ_Q) :
    complexRootPseudometric (piLpComplexMetric (∑ b : β, (V_Q b).mult) p) Q
      (perturbedDegreeNPolyRight V_P V_Q hM) ≤ τ_Q + σ :=
  (complexRootPseudometric_triangle (isPermInvariantMetric_piLpComplexMetric _ p) Q
    (clusteredFamilyDegreeNPoly V_Q) (perturbedDegreeNPolyRight V_P V_Q hM)).trans
    (add_le_add hQ (complexRootPseudometric_clustered_perturbedRight_le V_P V_Q hσ hM p))

/-- Membership of `approxGcdPoly` in `complexPseudoGcdSet (piLpComplexMetric _ p)
(piLpComplexMetric _ q) P Q σ` under `σ₁`-separation, maximal matching, and combined root
clustering + matching error at most `σ`. -/
theorem approxGcdPoly_mem_complexPseudoGcdSet [Fintype α] [Fintype β]
    (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ₁ σ τ_P τ_Q : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hsepP : IsSigmaSeparated V_P σ₁) (hsepQ : IsSigmaSeparated V_Q σ₁)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ₁).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {P : DegreeNPoly ℂ (∑ a : α, (V_P a).mult)} {Q : DegreeNPoly ℂ (∑ b : β, (V_Q b).mult)}
    (hP : complexRootPseudometric (piLpComplexMetric (∑ a : α, (V_P a).mult) p) P
      (clusteredFamilyDegreeNPoly V_P) ≤ τ_P)
    (hQ : complexRootPseudometric (piLpComplexMetric (∑ b : β, (V_Q b).mult) q) Q
      (clusteredFamilyDegreeNPoly V_Q) ≤ τ_Q) (hbP : τ_P + σ₁ ≤ σ) (hbQ : τ_Q + σ₁ ≤ σ) :
    approxGcdPoly V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM) ∈
      complexPseudoGcdSet (piLpComplexMetric (∑ a : α, (V_P a).mult) p)
        (piLpComplexMetric (∑ b : β, (V_Q b).mult) q) P Q σ := by
  rw [mem_complexPseudoGcdSet_iff]
  exact ⟨perturbedDegreeNPolyLeft V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM),
    perturbedDegreeNPolyRight V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM),
    (complexRootPseudometric_perturbedLeft_le_add V_P V_Q hσ₁
      (isMatchingFinset_of_isMaximalMatchingSet hM) p P hP).trans hbP,
    (complexRootPseudometric_perturbedRight_le_add V_P V_Q hσ₁
      (isMatchingFinset_of_isMaximalMatchingSet hM) q Q hQ).trans hbQ,
    (monicGcd_perturbedPoly_eq_approxGcdPoly hσ₁ hsepP hsepQ hM).symm⟩

/-- Real-coefficient approximate GCD `realApproxGcdPoly V_P V_Q hM : ℝ[X]` formed from the real
parts of the merged cluster centers. -/
noncomputable def realApproxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) : ℝ[X] :=
  ∏ p ∈ pairsOfEdges hM,
    (Polynomial.X - Polynomial.C (mergeClusters (V_P p.1) (V_Q p.2)).center.re) ^
      min (V_P p.1).mult (V_Q p.2).mult

/-- Definitional characterization of `realApproxGcdPoly`. -/
theorem realApproxGcdPoly_def (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    realApproxGcdPoly V_P V_Q hM = ∏ p ∈ pairsOfEdges hM,
      (Polynomial.X - Polynomial.C (mergeClusters (V_P p.1) (V_Q p.2)).center.re) ^
        min (V_P p.1).mult (V_Q p.2).mult := by rfl

private noncomputable def realCofactorPoly {γ : Type*} [Fintype γ] (V : γ → RootCluster)
    (w : γ → ℕ) : ℝ[X] :=
  ∏ g : γ, (Polynomial.X - Polynomial.C (V g).center.re) ^ ((V g).mult - w g)

/-- Real-coefficient perturbed left polynomial `realPerturbedPolyLeft V_P V_Q hM : ℝ[X]`. -/
noncomputable def realPerturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) : ℝ[X] :=
  realApproxGcdPoly V_P V_Q hM * realCofactorPoly V_P (matchedWeightLeft V_P V_Q hM)

/-- Definitional characterization of `realPerturbedPolyLeft`. -/
theorem realPerturbedPolyLeft_def [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    realPerturbedPolyLeft V_P V_Q hM = realApproxGcdPoly V_P V_Q hM *
      ∏ a : α, (Polynomial.X - Polynomial.C (V_P a).center.re) ^
        ((V_P a).mult - matchedWeightLeft V_P V_Q hM a) := by rfl

/-- Real-coefficient perturbed right polynomial `realPerturbedPolyRight V_P V_Q hM : ℝ[X]`. -/
noncomputable def realPerturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) : ℝ[X] :=
  realApproxGcdPoly V_P V_Q hM * realCofactorPoly V_Q (matchedWeightRight V_P V_Q hM)

/-- Definitional characterization of `realPerturbedPolyRight`. -/
theorem realPerturbedPolyRight_def [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    realPerturbedPolyRight V_P V_Q hM = realApproxGcdPoly V_P V_Q hM *
      ∏ b : β, (Polynomial.X - Polynomial.C (V_Q b).center.re) ^
        ((V_Q b).mult - matchedWeightRight V_P V_Q hM b) := by rfl

@[simp] theorem monic_realApproxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster) {σ : ℝ}
    {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realApproxGcdPoly V_P V_Q hM).Monic :=
  Polynomial.monic_prod_of_monic (pairsOfEdges hM) _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _

private lemma monic_realCofactorPoly {γ : Type*} [Fintype γ] (V : γ → RootCluster) (w : γ → ℕ) :
    (realCofactorPoly V w).Monic :=
  Polynomial.monic_prod_of_monic Finset.univ _ fun _ _ ↦ (Polynomial.monic_X_sub_C _).pow _

@[simp] theorem monic_realPerturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyLeft V_P V_Q hM).Monic :=
  (monic_realApproxGcdPoly V_P V_Q hM).mul (monic_realCofactorPoly _ _)

@[simp] theorem monic_realPerturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyRight V_P V_Q hM).Monic :=
  (monic_realApproxGcdPoly V_P V_Q hM).mul (monic_realCofactorPoly _ _)

private lemma complex_ofReal_re_eq_of_im_zero {z : ℂ} (hz : z.im = 0) :
    (algebraMap ℝ ℂ z.re) = z := Complex.ext rfl hz.symm

private lemma mergeClusters_im_eq_zero {u v : RootCluster} (hu : u.center.im = 0)
    (hv : v.center.im = 0) : (mergeClusters u v).center.im = 0 := by
  rw [mergeClusters_center, ← complex_ofReal_re_eq_of_im_zero hu,
    ← complex_ofReal_re_eq_of_im_zero hv]
  have hcast : ((u.mult : ℂ) * (algebraMap ℝ ℂ u.center.re) +
      (v.mult : ℂ) * (algebraMap ℝ ℂ v.center.re)) / ((u.mult + v.mult : ℕ) : ℂ) =
      ((((u.mult : ℝ) * u.center.re + (v.mult : ℝ) * v.center.re) /
        ((u.mult + v.mult : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_im]

private lemma map_prod_X_sub_C_re_pow {ι : Type*} (S : Finset ι) (c : ι → ℂ) (m : ι → ℕ)
    (hc : ∀ i ∈ S, (c i).im = 0) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (c i).re) ^ m i).map (algebraMap ℝ ℂ) =
      ∏ i ∈ S, (Polynomial.X - Polynomial.C (c i)) ^ m i := by
  rw [Polynomial.map_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    complex_ofReal_re_eq_of_im_zero (hc i hi)]

/-- Complexifying `realApproxGcdPoly` recovers `approxGcdPoly` when all cluster centers are
real. -/
theorem map_realApproxGcdPoly (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (himP : ∀ a : α, (V_P a).center.im = 0) (himQ : ∀ b : β, (V_Q b).center.im = 0)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realApproxGcdPoly V_P V_Q hM).map (algebraMap ℝ ℂ) = approxGcdPoly V_P V_Q hM :=
  map_prod_X_sub_C_re_pow (pairsOfEdges hM) _ _ fun p _ ↦
    mergeClusters_im_eq_zero (himP p.1) (himQ p.2)

/-- Complexifying `realPerturbedPolyLeft` recovers `perturbedPolyLeft` when all cluster centers
are real. -/
theorem map_realPerturbedPolyLeft [Fintype α] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (himP : ∀ a : α, (V_P a).center.im = 0) (himQ : ∀ b : β, (V_Q b).center.im = 0)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyLeft V_P V_Q hM).map (algebraMap ℝ ℂ) = perturbedPolyLeft V_P V_Q hM := by
  rw [realPerturbedPolyLeft, Polynomial.map_mul, map_realApproxGcdPoly V_P V_Q himP himQ hM,
    perturbedPolyLeft_def, realCofactorPoly, cofactorPolyLeft_def]
  exact congrArg (approxGcdPoly V_P V_Q hM * ·)
    (map_prod_X_sub_C_re_pow Finset.univ _ _ fun a _ ↦ himP a)

/-- Complexifying `realPerturbedPolyRight` recovers `perturbedPolyRight` when all cluster centers
are real. -/
theorem map_realPerturbedPolyRight [Fintype β] (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (himP : ∀ a : α, (V_P a).center.im = 0) (himQ : ∀ b : β, (V_Q b).center.im = 0)
    {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))} (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyRight V_P V_Q hM).map (algebraMap ℝ ℂ) = perturbedPolyRight V_P V_Q hM := by
  rw [realPerturbedPolyRight, Polynomial.map_mul, map_realApproxGcdPoly V_P V_Q himP himQ hM,
    perturbedPolyRight_def, realCofactorPoly, cofactorPolyRight_def]
  exact congrArg (approxGcdPoly V_P V_Q hM * ·)
    (map_prod_X_sub_C_re_pow Finset.univ _ _ fun b _ ↦ himQ b)

@[simp, grind =] theorem natDegree_realPerturbedPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyLeft V_P V_Q hM).natDegree = ∑ a : α, (V_P a).mult := by
  rw [realPerturbedPolyLeft,
    (monic_realApproxGcdPoly V_P V_Q hM).natDegree_mul (monic_realCofactorPoly _ _),
    realApproxGcdPoly_def, realCofactorPoly, natDegree_prod_X_sub_C_pow,
    natDegree_prod_X_sub_C_pow, ← sum_matchedWeightLeft_eq V_P V_Q hM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ Nat.add_sub_of_le (matchedWeightLeft_le_mult V_P V_Q hM a)

@[simp, grind =] theorem natDegree_realPerturbedPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedPolyRight V_P V_Q hM).natDegree = ∑ b : β, (V_Q b).mult := by
  rw [realPerturbedPolyRight,
    (monic_realApproxGcdPoly V_P V_Q hM).natDegree_mul (monic_realCofactorPoly _ _),
    realApproxGcdPoly_def, realCofactorPoly, natDegree_prod_X_sub_C_pow,
    natDegree_prod_X_sub_C_pow, ← sum_matchedWeightRight_eq V_P V_Q hM, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ ↦ Nat.add_sub_of_le (matchedWeightRight_le_mult V_P V_Q hM b)

/-- `DegreeNPoly ℝ` wrapper for `realPerturbedPolyLeft V_P V_Q hM`. -/
noncomputable def realPerturbedDegreeNPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    DegreeNPoly ℝ (∑ a : α, (V_P a).mult) :=
  ⟨realPerturbedPolyLeft V_P V_Q hM, by
    rw [Polynomial.degree_eq_natDegree (monic_realPerturbedPolyLeft V_P V_Q hM).ne_zero,
      natDegree_realPerturbedPolyLeft]⟩

@[simp, grind =] theorem coe_realPerturbedDegreeNPolyLeft [Fintype α] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedDegreeNPolyLeft V_P V_Q hM).1 = realPerturbedPolyLeft V_P V_Q hM := by rfl

/-- `DegreeNPoly ℝ` wrapper for `realPerturbedPolyRight V_P V_Q hM`. -/
noncomputable def realPerturbedDegreeNPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    DegreeNPoly ℝ (∑ b : β, (V_Q b).mult) :=
  ⟨realPerturbedPolyRight V_P V_Q hM, by
    rw [Polynomial.degree_eq_natDegree (monic_realPerturbedPolyRight V_P V_Q hM).ne_zero,
      natDegree_realPerturbedPolyRight]⟩

@[simp, grind =] theorem coe_realPerturbedDegreeNPolyRight [Fintype β] (V_P : α → RootCluster)
    (V_Q : β → RootCluster) {σ : ℝ} {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMatchingFinset M) :
    (realPerturbedDegreeNPolyRight V_P V_Q hM).1 = realPerturbedPolyRight V_P V_Q hM := by rfl

/-- Exact real-polynomial GCD recovery: when all cluster centers are real, `V_P` and `V_Q` are
`σ`-separated, `0 ≤ σ`, and `M` is inclusion-maximal, `monicGcd` of the real perturbed
polynomials equals `realApproxGcdPoly`. -/
theorem monicGcd_realPerturbedPoly_eq_realApproxGcdPoly [Fintype α] [Fintype β]
    {V_P : α → RootCluster} {V_Q : β → RootCluster}
    (himP : ∀ a : α, (V_P a).center.im = 0) (himQ : ∀ b : β, (V_Q b).center.im = 0)
    {σ : ℝ} (hσ : 0 ≤ σ) (hsepP : IsSigmaSeparated V_P σ) (hsepQ : IsSigmaSeparated V_Q σ)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β)))) :
    monicGcd (realPerturbedPolyLeft V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM))
        (realPerturbedPolyRight V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM)) =
      realApproxGcdPoly V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM) := by
  let hMf := isMatchingFinset_of_isMaximalMatchingSet hM
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  rw [map_monicGcd (algebraMap ℝ ℂ) (monic_realPerturbedPolyLeft V_P V_Q hMf).ne_zero,
    map_realPerturbedPolyLeft V_P V_Q himP himQ hMf,
    map_realPerturbedPolyRight V_P V_Q himP himQ hMf,
    map_realApproxGcdPoly V_P V_Q himP himQ hMf]
  exact monicGcd_perturbedPoly_eq_approxGcdPoly hσ hsepP hsepQ hM

/-- Real-polynomial membership in `realPseudoGcdSet (piLpComplexMetric _ p)
(piLpComplexMetric _ q) P Q σ` when all cluster centers are real, `V_P` and `V_Q` are
`σ₁`-separated, `M` is maximal, and combined clustering + matching error is at most `σ`. -/
theorem realApproxGcdPoly_mem_realPseudoGcdSet [Fintype α] [Fintype β]
    (V_P : α → RootCluster) (V_Q : β → RootCluster)
    (himP : ∀ a : α, (V_P a).center.im = 0) (himQ : ∀ b : β, (V_Q b).center.im = 0)
    {σ₁ σ τ_P τ_Q : ℝ} (hσ₁ : 0 ≤ σ₁)
    (hsepP : IsSigmaSeparated V_P σ₁) (hsepQ : IsSigmaSeparated V_Q σ₁)
    {M : Finset (Sym2 (α ⊕ β))}
    (hM : (rootMarriageGraph V_P V_Q σ₁).IsMaximalMatchingSet (↑M : Set (Sym2 (α ⊕ β))))
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {P : DegreeNPoly ℝ (∑ a : α, (V_P a).mult)} {Q : DegreeNPoly ℝ (∑ b : β, (V_Q b).mult)}
    (hP : complexRootPseudometric (piLpComplexMetric (∑ a : α, (V_P a).mult) p) P.toComplex
      (clusteredFamilyDegreeNPoly V_P) ≤ τ_P)
    (hQ : complexRootPseudometric (piLpComplexMetric (∑ b : β, (V_Q b).mult) q) Q.toComplex
      (clusteredFamilyDegreeNPoly V_Q) ≤ τ_Q) (hbP : τ_P + σ₁ ≤ σ) (hbQ : τ_Q + σ₁ ≤ σ) :
    realApproxGcdPoly V_P V_Q (isMatchingFinset_of_isMaximalMatchingSet hM) ∈
      realPseudoGcdSet (piLpComplexMetric (∑ a : α, (V_P a).mult) p)
        (piLpComplexMetric (∑ b : β, (V_Q b).mult) q) P Q σ := by
  let hMf := isMatchingFinset_of_isMaximalMatchingSet hM
  rw [mem_realPseudoGcdSet_iff]
  have htoL : (realPerturbedDegreeNPolyLeft V_P V_Q hMf).toComplex =
      perturbedDegreeNPolyLeft V_P V_Q hMf := DegreeNPoly.ext (by
    rw [DegreeNPoly.coe_toComplex, coe_realPerturbedDegreeNPolyLeft, coe_perturbedDegreeNPolyLeft]
    exact map_realPerturbedPolyLeft V_P V_Q himP himQ hMf)
  have htoR : (realPerturbedDegreeNPolyRight V_P V_Q hMf).toComplex =
      perturbedDegreeNPolyRight V_P V_Q hMf := DegreeNPoly.ext (by
    rw [DegreeNPoly.coe_toComplex, coe_realPerturbedDegreeNPolyRight, coe_perturbedDegreeNPolyRight]
    exact map_realPerturbedPolyRight V_P V_Q himP himQ hMf)
  exact ⟨realPerturbedDegreeNPolyLeft V_P V_Q hMf,
    realPerturbedDegreeNPolyRight V_P V_Q hMf,
    by rw [rootPseudometric_def, htoL]; exact
      (complexRootPseudometric_perturbedLeft_le_add V_P V_Q hσ₁ hMf p P.toComplex hP).trans hbP,
    by rw [rootPseudometric_def, htoR]; exact
      (complexRootPseudometric_perturbedRight_le_add V_P V_Q hσ₁ hMf q Q.toComplex hQ).trans hbQ,
    (monicGcd_realPerturbedPoly_eq_realApproxGcdPoly himP himQ hσ₁ hsepP hsepQ hM).symm⟩

end ClosenessAndRealLifting

end Papers.arxiv_2103_13949
