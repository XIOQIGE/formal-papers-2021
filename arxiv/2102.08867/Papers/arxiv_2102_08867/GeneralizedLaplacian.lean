module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mehmet Emin Aktas, Esra Akbas, "Hypergraph
   Laplacians in Diffusion Framework", arXiv:2102.08867 (v1), https://arxiv.org/abs/2102.08867.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08867.FixedDimLaplacian

/-!
# Generalized Hypergraph Laplacians Across All Simplex Dimensions

Formalization of Section 3.2 (`def:incprq`, `def:incpq`, `def:lapH`, matrix product
factorizations, symmetry, and combinatorial neighbor-count interpretation) of Mehmet Emin Aktas
and Esra Akbas, *Hypergraph Laplacians in Diffusion Framework* (`arXiv:2102.08867v1`).

## Main declarations

- `Papers.«arxiv-2102.08867».AreAdjacentSimplices`: cross-dimensional incidence/adjacency
  relation `σ ⊆ τ ∨ τ ⊆ σ` between simplices of a simplicial complex.
- `Papers.«arxiv-2102.08867».mediatedIncidenceMatrix`: incidence matrix `D_{p,r}^q` between
  `p`-simplices and `r`-simplices mediated through `q`-simplices (`\label{def:incprq}`), with
  unification across `q ∈ {p, r}` and `q ∉ {p, r}` and matrix factorizations in terms of `D_{a,b}`.
- `Papers.«arxiv-2102.08867».totalIncidenceMatrix`: total incidence matrix `\mathcal{D}_{p,r} =
  \sum_{q=0}^n D_{p,r}^q` through all simplices of dimension `≤ n` (`\label{def:incpq}`).
- `Papers.«arxiv-2102.08867».TotalSimplexCell`,
  `Papers.«arxiv-2102.08867».generalizedHypergraphLaplacian`: graded cell carrier and block-matrix
  generalized hypergraph Laplacian `\mathcal{L}_H` (`\label{def:lapH}`), with block evaluations,
  unweighted symmetry, and diagonal neighbor-count formula.

## Source correspondence

- `template.tex` (`arXiv:2102.08867v1`):
  - Definition 4 (`\label{def:incprq}`, `template.tex:257-263`): `AreAdjacentSimplices`,
    `mediatedIncidenceMatrix`, `mediatedIncidenceMatrix_self_left`,
    `mediatedIncidenceMatrix_self_right`, `mediatedIncidenceMatrix_of_ne`,
    `mediatedIncidenceMatrix_apply_eq_card`, `mediatedIncidenceMatrix_eq_mul_of_lt`,
    `mediatedIncidenceMatrix_eq_mul_of_between`, `mediatedIncidenceMatrix_eq_mul_of_gt`.
  - Definition 5 (`\label{def:incpq}`, `template.tex:267-272`): `totalIncidenceMatrix`,
    `totalIncidenceMatrix_apply_eq_sum_card`.
  - Definition 6 (`\label{def:lapH}`, `template.tex:275-289`) and combinatorial interpretation
    (`template.tex:346`): `TotalSimplexCell`, `generalizedHypergraphLaplacian`,
    `generalizedHypergraphLaplacian_diag_block`, `generalizedHypergraphLaplacian_upper_block`,
    `generalizedHypergraphLaplacian_lower_block`, `generalizedHypergraphLaplacian_unit_transpose`,
    `generalizedHypergraphLaplacian_unit_diag_eq_sum_card`,
    `generalizedHypergraphLaplacian_unit_same_dim_eq_sum_card`,
    `generalizedHypergraphLaplacian_unit_diff_dim_eq_sum_card`.

## Formalization notes

None beyond the weighted ordering in `\mathcal{L}_k` documented in `FixedDimLaplacian.lean`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2102_08867

section GeneralizedLaplacian

variable {ι : Type*}

/-! ### 1. Cross-dimensional simplex adjacency and mediated incidence (`\label{def:incprq}`) -/

/-- Two simplices `σ` and `τ` of an abstract simplicial complex `K` are incident/adjacent across
dimensions when one is a face of the other (`σ ⊆ τ ∨ τ ⊆ σ`). -/
def AreAdjacentSimplices {K : AbstractSimplicialComplex ι} {p q : ℕ}
    (σ : K.RealizationCell p) (τ : K.RealizationCell q) : Prop :=
  σ.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ.1.1

/-- Definitional characterization of `AreAdjacentSimplices`. -/
theorem areAdjacentSimplices_def {K : AbstractSimplicialComplex ι} {p q : ℕ}
    (σ : K.RealizationCell p) (τ : K.RealizationCell q) :
    AreAdjacentSimplices σ τ ↔ σ.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ.1.1 := by rfl

/-- Characterization lemma for `AreAdjacentSimplices`. -/
@[simp]
theorem areAdjacentSimplices_iff {K : AbstractSimplicialComplex ι} {p q : ℕ}
    (σ : K.RealizationCell p) (τ : K.RealizationCell q) :
    AreAdjacentSimplices σ τ ↔ σ.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ.1.1 := by rfl

/-- Adjacency of simplices is symmetric. -/
theorem AreAdjacentSimplices.symm {K : AbstractSimplicialComplex ι} {p q : ℕ}
    {σ : K.RealizationCell p} {τ : K.RealizationCell q}
    (h : AreAdjacentSimplices σ τ) : AreAdjacentSimplices τ σ :=
  Or.symm h

/-- Decidability of `AreAdjacentSimplices` when `ι` has decidable equality. -/
instance instDecidableAreAdjacentSimplices [DecidableEq ι] {K : AbstractSimplicialComplex ι}
    {p q : ℕ} (σ : K.RealizationCell p) (τ : K.RealizationCell q) :
    Decidable (AreAdjacentSimplices σ τ) :=
  inferInstanceAs (Decidable (σ.1.1 ⊆ τ.1.1 ∨ τ.1.1 ⊆ σ.1.1))

/-- Two simplices of the same dimension `p` are adjacent if and only if they are equal. -/
theorem areAdjacentSimplices_self_dim_iff {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ τ : K.RealizationCell p) :
    AreAdjacentSimplices σ τ ↔ σ = τ := by
  constructor
  · rintro (hsub | hsub)
    · exact AbstractSimplicialComplex.RealizationCell.ext
        (Finset.eq_of_subset_of_card_le hsub (by omega))
    · exact AbstractSimplicialComplex.RealizationCell.ext
        (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · rintro rfl
    exact Or.inl (Finset.Subset.refl _)

/-- When `p < q`, `σ : K.RealizationCell p` and `τ : K.RealizationCell q` are adjacent if and
only if `σ ⊆ τ`. -/
theorem areAdjacentSimplices_of_lt_iff {K : AbstractSimplicialComplex ι} {p q : ℕ} (h : p < q)
    (σ : K.RealizationCell p) (τ : K.RealizationCell q) :
    AreAdjacentSimplices σ τ ↔ σ.1.1 ⊆ τ.1.1 := by
  constructor
  · rintro (hsub | hsub)
    · exact hsub
    · have hcard := Finset.card_le_card hsub
      omega
  · exact Or.inl

/-- When `q < p`, `σ : K.RealizationCell p` and `τ : K.RealizationCell q` are adjacent if and
only if `τ ⊆ σ`. -/
theorem areAdjacentSimplices_of_gt_iff {K : AbstractSimplicialComplex ι} {p q : ℕ} (h : q < p)
    (σ : K.RealizationCell p) (τ : K.RealizationCell q) :
    AreAdjacentSimplices σ τ ↔ τ.1.1 ⊆ σ.1.1 := by
  constructor
  · rintro (hsub | hsub)
    · have hcard := Finset.card_le_card hsub
      omega
    · exact hsub
  · exact Or.inr

/-- Incidence matrix `D_{p,r}^q` between `p`-simplices and `r`-simplices mediated through
`q`-simplices (`Definition 4`, `\label{def:incprq}`): for `q ∈ {p, r}` it coincides with
`D_{p,r}`, and for `q ∉ {p, r}` entry `(τ, σ)` counts the `q`-simplices incident to both `σ`
and `τ`. -/
def mediatedIncidenceMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι) (p r q : ℕ)
    [Fintype (K.RealizationCell q)] :
    Matrix (K.RealizationCell r) (K.RealizationCell p) ℝ :=
  if q = p ∨ q = r then
    incidenceMatrix K p r
  else
    Matrix.of fun τ σ ↦
      ((Finset.univ.filter fun γ : K.RealizationCell q ↦
        AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ)

/-- Definitional characterization of `mediatedIncidenceMatrix`. -/
theorem mediatedIncidenceMatrix_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (p r q : ℕ) [Fintype (K.RealizationCell q)] :
    mediatedIncidenceMatrix K p r q =
      if q = p ∨ q = r then
        incidenceMatrix K p r
      else
        Matrix.of fun τ σ ↦
          ((Finset.univ.filter fun γ : K.RealizationCell q ↦
            AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ) := by rfl

/-- Boundary case `q = p`: `D_{p,r}^p = D_{p,r}` (`\label{def:incprq}`). -/
@[simp]
theorem mediatedIncidenceMatrix_self_left [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (p r : ℕ) [Fintype (K.RealizationCell p)] :
    mediatedIncidenceMatrix K p r p = incidenceMatrix K p r := by
  simp [mediatedIncidenceMatrix]

/-- Boundary case `q = r`: `D_{p,r}^r = D_{p,r}` (`\label{def:incprq}`). -/
@[simp]
theorem mediatedIncidenceMatrix_self_right [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (p r : ℕ) [Fintype (K.RealizationCell r)] :
    mediatedIncidenceMatrix K p r r = incidenceMatrix K p r := by
  simp [mediatedIncidenceMatrix]

/-- Off-boundary case `q ∉ {p, r}` (`\label{def:incprq}`). -/
theorem mediatedIncidenceMatrix_of_ne [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    {p r q : ℕ} (hqp : q ≠ p) (hqr : q ≠ r) [Fintype (K.RealizationCell q)] :
    mediatedIncidenceMatrix K p r q =
      Matrix.of fun τ σ ↦
        ((Finset.univ.filter fun γ : K.RealizationCell q ↦
          AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ) := by
  simp [mediatedIncidenceMatrix, hqp, hqr]

/-- Unified entrywise characterization of `D_{p,r}^q` for `p < r`: for every `q : ℕ`
(including `q = p` and `q = r`), `D_{p,r}^q(τ, σ)` counts the `q`-simplices incident to both
`σ` and `τ`. -/
theorem mediatedIncidenceMatrix_apply_eq_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p r : ℕ} (hpr : p < r) (q : ℕ)
    [Fintype (K.RealizationCell q)] (τ : K.RealizationCell r) (σ : K.RealizationCell p) :
    mediatedIncidenceMatrix K p r q τ σ =
      ((Finset.univ.filter fun γ : K.RealizationCell q ↦
        AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ) := by
  by_cases hqp : q = p
  · subst hqp
    rw [mediatedIncidenceMatrix_self_left, incidenceMatrix_apply]
    have hfilter : (Finset.univ.filter fun γ : K.RealizationCell q ↦
        AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ) =
        if σ.1.1 ⊆ τ.1.1 then {σ} else ∅ := by
      ext γ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        areAdjacentSimplices_self_dim_iff, areAdjacentSimplices_of_gt_iff hpr]
      by_cases hsub : σ.1.1 ⊆ τ.1.1
      · simp only [hsub, ↓reduceIte, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, _⟩; rfl
        · rintro rfl; exact ⟨rfl, hsub⟩
      · simp only [hsub, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        exact hsub
    rw [hfilter]
    by_cases hsub : σ.1.1 ⊆ τ.1.1 <;> simp [hsub]
  · by_cases hqr : q = r
    · subst hqr
      rw [mediatedIncidenceMatrix_self_right, incidenceMatrix_apply]
      have hfilter : (Finset.univ.filter fun γ : K.RealizationCell q ↦
          AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ) =
          if σ.1.1 ⊆ τ.1.1 then {τ} else ∅ := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          areAdjacentSimplices_self_dim_iff, areAdjacentSimplices_of_lt_iff hpr]
        by_cases hsub : σ.1.1 ⊆ τ.1.1
        · simp only [hsub, ↓reduceIte, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl⟩; rfl
          · rintro rfl; exact ⟨hsub, rfl⟩
        · simp only [hsub, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
          rintro h rfl
          exact hsub h
      rw [hfilter]
      by_cases hsub : σ.1.1 ⊆ τ.1.1 <;> simp [hsub]
    · simp [mediatedIncidenceMatrix, hqp, hqr]

/-- Matrix product factorization when `q < p < r`: `D_{p,r}^q = D_{q,r} D_{q,p}^T`. -/
theorem mediatedIncidenceMatrix_eq_mul_of_lt [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {q p r : ℕ} (hqp : q < p) (hpr : p < r)
    [Fintype (K.RealizationCell q)] :
    mediatedIncidenceMatrix K p r q =
      incidenceMatrix K q r * (incidenceMatrix K q p)ᵀ := by
  have hqr : q < r := Nat.lt_trans hqp hpr
  ext τ σ
  rw [mediatedIncidenceMatrix_apply_eq_card K hpr q, Matrix.mul_apply,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [areAdjacentSimplices_of_gt_iff hqp, areAdjacentSimplices_of_gt_iff hqr,
    Matrix.transpose_apply, incidenceMatrix_apply]
  by_cases h₁ : γ.1.1 ⊆ σ.1.1 <;> by_cases h₂ : γ.1.1 ⊆ τ.1.1 <;> simp [h₁, h₂]

/-- Matrix product factorization when `p < q < r`: `D_{p,r}^q = D_{q,r} D_{p,q}`. -/
theorem mediatedIncidenceMatrix_eq_mul_of_between [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p q r : ℕ} (hpq : p < q) (hqr : q < r)
    [Fintype (K.RealizationCell q)] :
    mediatedIncidenceMatrix K p r q =
      incidenceMatrix K q r * incidenceMatrix K p q := by
  have hpr : p < r := Nat.lt_trans hpq hqr
  ext τ σ
  rw [mediatedIncidenceMatrix_apply_eq_card K hpr q, Matrix.mul_apply,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [areAdjacentSimplices_of_lt_iff hpq, areAdjacentSimplices_of_gt_iff hqr,
    incidenceMatrix_apply]
  by_cases h₁ : σ.1.1 ⊆ γ.1.1 <;> by_cases h₂ : γ.1.1 ⊆ τ.1.1 <;> simp [h₁, h₂]

/-- Matrix product factorization when `p < r < q`: `D_{p,r}^q = D_{r,q}^T D_{p,q}`. -/
theorem mediatedIncidenceMatrix_eq_mul_of_gt [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) {p r q : ℕ} (hpr : p < r) (hrq : r < q)
    [Fintype (K.RealizationCell q)] :
    mediatedIncidenceMatrix K p r q =
      (incidenceMatrix K r q)ᵀ * incidenceMatrix K p q := by
  have hpq : p < q := Nat.lt_trans hpr hrq
  ext τ σ
  rw [mediatedIncidenceMatrix_apply_eq_card K hpr q, Matrix.mul_apply,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [areAdjacentSimplices_of_lt_iff hpq, areAdjacentSimplices_of_lt_iff hrq,
    Matrix.transpose_apply, incidenceMatrix_apply]
  by_cases h₁ : σ.1.1 ⊆ γ.1.1 <;> by_cases h₂ : τ.1.1 ⊆ γ.1.1 <;> simp [h₁, h₂]

/-! ### 2. Total incidence matrix and generalized hypergraph Laplacian (`\label{def:incpq}`,
`\label{def:lapH}`) -/

/-- Total incidence matrix `\mathcal{D}_{p,r} = \sum_{q=0}^n D_{p,r}^q` between `p`-simplices
and `r`-simplices through all simplices of dimension `≤ n` (`Definition 5`,
`\label{def:incpq}`). -/
def totalIncidenceMatrix [DecidableEq ι] (K : AbstractSimplicialComplex ι) (n p r : ℕ)
    [∀ q, Fintype (K.RealizationCell q)] :
    Matrix (K.RealizationCell r) (K.RealizationCell p) ℝ :=
  ∑ q ∈ Finset.range (n + 1), mediatedIncidenceMatrix K p r q

/-- Definitional characterization of `totalIncidenceMatrix`. -/
theorem totalIncidenceMatrix_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (n p r : ℕ) [∀ q, Fintype (K.RealizationCell q)] :
    totalIncidenceMatrix K n p r =
      ∑ q ∈ Finset.range (n + 1), mediatedIncidenceMatrix K p r q := by rfl

/-- Entrywise combinatorial formula for `totalIncidenceMatrix` when `p < r`:
`\mathcal{D}_{p,r}(τ, σ)` counts all simplices `γ` of dimension `0 ≤ q ≤ n` incident to both
`σ` and `τ`. -/
theorem totalIncidenceMatrix_apply_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) {p r : ℕ} (hpr : p < r)
    [∀ q, Fintype (K.RealizationCell q)] (τ : K.RealizationCell r) (σ : K.RealizationCell p) :
    totalIncidenceMatrix K n p r τ σ =
      ∑ q ∈ Finset.range (n + 1),
        ((Finset.univ.filter fun γ : K.RealizationCell q ↦
          AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ) := by
  simp only [totalIncidenceMatrix, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact mediatedIncidenceMatrix_apply_eq_card K hpr q τ σ

/-- Graded index type `\bigsqcup_{k=0}^n S_k(K)` of all simplices of `K` of dimension `≤ n`. -/
abbrev TotalSimplexCell (K : AbstractSimplicialComplex ι) (n : ℕ) :=
  Σ k : Fin (n + 1), K.RealizationCell k.1

/-- Generalized hypergraph Laplacian `\mathcal{L}_H` (`Definition 6`, `\label{def:lapH}`):
block matrix on `\bigsqcup_{k=0}^n S_k(K)` with diagonal blocks `\mathcal{L}_k`, upper blocks
`\mathcal{D}_{k,l}^T` (`k < l`), and lower blocks `\mathcal{D}_{l,k}` (`l < k`). -/
def generalizedHypergraphLaplacian [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n : ℕ)
    [∀ l, Fintype (K.RealizationCell l)] :
    Matrix (TotalSimplexCell K n) (TotalSimplexCell K n) ℝ :=
  Matrix.of fun ⟨k, σ⟩ ⟨l, τ⟩ ↦
    if h : k = l then
      fixedDimLaplacian K w n k.1 σ (h ▸ τ)
    else if k < l then
      (totalIncidenceMatrix K n k.1 l.1)ᵀ σ τ
    else
      totalIncidenceMatrix K n l.1 k.1 σ τ

/-- Definitional characterization of `generalizedHypergraphLaplacian`. -/
theorem generalizedHypergraphLaplacian_def [DecidableEq ι] (K : AbstractSimplicialComplex ι)
    (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n : ℕ)
    [∀ l, Fintype (K.RealizationCell l)] :
    generalizedHypergraphLaplacian K w n =
      Matrix.of fun ⟨k, σ⟩ ⟨l, τ⟩ ↦
        if h : k = l then
          fixedDimLaplacian K w n k.1 σ (h ▸ τ)
        else if k < l then
          (totalIncidenceMatrix K n k.1 l.1)ᵀ σ τ
        else
          totalIncidenceMatrix K n l.1 k.1 σ τ := by rfl

/-- Diagonal block evaluation of `\mathcal{L}_H` at `(⟨k, σ⟩, ⟨k, τ⟩)`. -/
@[simp]
theorem generalizedHypergraphLaplacian_diag_block [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n : ℕ)
    [∀ l, Fintype (K.RealizationCell l)] (k : Fin (n + 1)) (σ τ : K.RealizationCell k.1) :
    generalizedHypergraphLaplacian K w n ⟨k, σ⟩ ⟨k, τ⟩ =
      fixedDimLaplacian K w n k.1 σ τ := by
  simp [generalizedHypergraphLaplacian]

/-- Upper-triangular block evaluation of `\mathcal{L}_H` for `k < l`. -/
theorem generalizedHypergraphLaplacian_upper_block [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n : ℕ)
    [∀ l, Fintype (K.RealizationCell l)] {k l : Fin (n + 1)} (hkl : k < l)
    (σ : K.RealizationCell k.1) (τ : K.RealizationCell l.1) :
    generalizedHypergraphLaplacian K w n ⟨k, σ⟩ ⟨l, τ⟩ =
      (totalIncidenceMatrix K n k.1 l.1)ᵀ σ τ := by
  have hne : k ≠ l := Fin.ne_of_lt hkl
  simp [generalizedHypergraphLaplacian, hne, hkl]

/-- Lower-triangular block evaluation of `\mathcal{L}_H` for `l < k`. -/
theorem generalizedHypergraphLaplacian_lower_block [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (w : ∀ k : ℕ, K.RealizationCell k → ℝ) (n : ℕ)
    [∀ l, Fintype (K.RealizationCell l)] {k l : Fin (n + 1)} (hlk : l < k)
    (σ : K.RealizationCell k.1) (τ : K.RealizationCell l.1) :
    generalizedHypergraphLaplacian K w n ⟨k, σ⟩ ⟨l, τ⟩ =
      totalIncidenceMatrix K n l.1 k.1 σ τ := by
  have hne : k ≠ l := (Fin.ne_of_lt hlk).symm
  have hnot : ¬ k < l := Fin.not_lt.mpr (Fin.le_of_lt hlk)
  simp [generalizedHypergraphLaplacian, hne, hnot]

/-- The unweighted generalized hypergraph Laplacian `\mathcal{L}_H` is symmetric. -/
theorem generalizedHypergraphLaplacian_unit_transpose [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [∀ l, Fintype (K.RealizationCell l)] :
    (generalizedHypergraphLaplacian K (unitWeight K) n)ᵀ =
      generalizedHypergraphLaplacian K (unitWeight K) n := by
  ext ⟨k, σ⟩ ⟨l, τ⟩
  rcases lt_trichotomy k l with hlt | rfl | hgt
  · simp [Matrix.transpose_apply, generalizedHypergraphLaplacian_upper_block K _ n hlt,
      generalizedHypergraphLaplacian_lower_block K _ n hlt]
  · simp only [Matrix.transpose_apply, generalizedHypergraphLaplacian_diag_block]
    exact congrFun (congrFun (fixedDimLaplacian_unit_transpose K n k.1) σ) τ
  · simp [Matrix.transpose_apply, generalizedHypergraphLaplacian_upper_block K _ n hgt,
      generalizedHypergraphLaplacian_lower_block K _ n hgt]

/-- Diagonal entry formula (`template.tex:346`): in the unweighted case, the diagonal entry
`\mathcal{L}_H(⟨k, σ⟩, ⟨k, σ⟩)` counts all neighboring simplices of `σ` of dimension
`l ∈ {0, ..., n} \ {k}`. -/
theorem generalizedHypergraphLaplacian_unit_diag_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [∀ l, Fintype (K.RealizationCell l)]
    (k : Fin (n + 1)) (σ : K.RealizationCell k.1) :
    generalizedHypergraphLaplacian K (unitWeight K) n ⟨k, σ⟩ ⟨k, σ⟩ =
      ∑ l ∈ (Finset.range (n + 1)).erase k.1,
        ((Finset.univ.filter fun τ : K.RealizationCell l ↦
          AreAdjacentSimplices σ τ).card : ℝ) := by
  rw [generalizedHypergraphLaplacian_diag_block, fixedDimLaplacian_unit_diag_eq_sum_card]
  rfl

/-- Same-dimension entry formula (`template.tex:346`): for `k`-simplices `σ₁, σ₂`,
`\mathcal{L}_H(⟨k, σ₁⟩, ⟨k, σ₂⟩)` counts all simplices `τ` of dimension `l ∈ {0, ..., n} \ {k}`
incident to both `σ₁` and `σ₂`. -/
theorem generalizedHypergraphLaplacian_unit_same_dim_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [∀ l, Fintype (K.RealizationCell l)]
    (k : Fin (n + 1)) (σ₁ σ₂ : K.RealizationCell k.1) :
    generalizedHypergraphLaplacian K (unitWeight K) n ⟨k, σ₁⟩ ⟨k, σ₂⟩ =
      ∑ l ∈ (Finset.range (n + 1)).erase k.1,
        ((Finset.univ.filter fun τ : K.RealizationCell l ↦
          AreAdjacentSimplices σ₁ τ ∧ AreAdjacentSimplices σ₂ τ).card : ℝ) := by
  rw [generalizedHypergraphLaplacian_diag_block, fixedDimLaplacian_unit_apply_eq_sum_card]
  rfl

/-- Cross-dimension off-diagonal entry formula (`template.tex:346`): for `k ≠ l`,
`\mathcal{L}_H(⟨k, σ⟩, ⟨l, τ⟩)` counts all simplices `γ` of dimension `0 ≤ q ≤ n` incident to both
`σ` and `τ` (including `γ = σ` and `γ = τ` when `σ` and `τ` are directly incident). -/
theorem generalizedHypergraphLaplacian_unit_diff_dim_eq_sum_card [DecidableEq ι]
    (K : AbstractSimplicialComplex ι) (n : ℕ) [∀ m, Fintype (K.RealizationCell m)]
    {k l : Fin (n + 1)} (hne : k ≠ l)
    (σ : K.RealizationCell k.1) (τ : K.RealizationCell l.1) :
    generalizedHypergraphLaplacian K (unitWeight K) n ⟨k, σ⟩ ⟨l, τ⟩ =
      ∑ q ∈ Finset.range (n + 1),
        ((Finset.univ.filter fun γ : K.RealizationCell q ↦
          AreAdjacentSimplices σ γ ∧ AreAdjacentSimplices τ γ).card : ℝ) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [generalizedHypergraphLaplacian_upper_block K _ n hlt, Matrix.transpose_apply,
      totalIncidenceMatrix_apply_eq_sum_card K n hlt]
  · rw [generalizedHypergraphLaplacian_lower_block K _ n hgt,
      totalIncidenceMatrix_apply_eq_sum_card K n hgt]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [and_comm]

end GeneralizedLaplacian

end Papers.arxiv_2102_08867
