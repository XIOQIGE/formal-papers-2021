module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre M. Tartakovsky, "Time-dependent stochastic basis adaptation for uncertainty
   quantification", arXiv:2103.03316 (v1, 2021-03-04), https://arxiv.org/abs/2103.03316.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Definitions for Time-Dependent Stochastic Basis Adaptation (`arXiv:2103.03316`, §3)

Core definitions, structures, and definitional API lemmas for the time-dependent subdomain Hilbert
Karhunen–Loève (KL) basis adaptation construction from Section 3 (`main.tex` lines 129–191) of
Ramakrishna Tipireddy, Panos Stinis, and Alexandre M. Tartakovsky, *Time-dependent stochastic
basis adaptation for uncertainty quantification* (`arXiv:2103.03316`, 2021-03-04).

All definitions are stated under standard Lean axioms and exported for `BasisAdaptation`. -/

public section

open MeasureTheory Matrix
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2103_03316

/-! ### Linear PC surrogate and domain decomposition (`RK:eq:pce_ug2`, `eq:dd`, `RK:eq:pce_ug_s`) -/

section LinearPC

variable {T X : Type*}

/-- Linear-order polynomial chaos approximation
`u_g(t, x, \xi) = u_0(t, x) + \sum_{i : Fin d} u_i(t, x) \xi_i`. -/
def linearPC {d : ℕ} (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (t : T) (x : X) (ξ : Fin d → ℝ) : ℝ :=
  u₀ t x + ∑ i : Fin d, u i t x * ξ i

theorem linearPC_def {d : ℕ} (u₀ : T → X → ℝ) (u : Fin d → T → X → ℝ)
    (t : T) (x : X) (ξ : Fin d → ℝ) :
    linearPC u₀ u t x ξ = u₀ t x + ∑ i : Fin d, u i t x * ξ i := by rfl

/-- Multi-index set of total degree `≤ 1` on `Fin d`: `{0} ∪ {e_i | i : Fin d}`. -/
noncomputable def linearMultiIndexSet (d : ℕ) : Finset (Fin d → ℕ) :=
  insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i 1)

theorem linearMultiIndexSet_def (d : ℕ) :
    linearMultiIndexSet d = insert 0 (Finset.univ.image fun i : Fin d ↦ Pi.single i 1) := by rfl

/-- Non-overlapping domain decomposition of `D` into `K` pairwise disjoint subdomains. -/
def IsDomainDecomposition {K : ℕ} (D : Set X) (sub : Fin K → Set X) : Prop :=
  (⋃ s : Fin K, sub s) = D ∧ Pairwise fun s₁ s₂ ↦ Disjoint (sub s₁) (sub s₂)

theorem isDomainDecomposition_def {K : ℕ} (D : Set X) (sub : Fin K → Set X) :
    IsDomainDecomposition D sub ↔
      (⋃ s : Fin K, sub s) = D ∧ Pairwise fun s₁ s₂ ↦ Disjoint (sub s₁) (sub s₂) :=
  Iff.rfl

@[simp, grind =]
theorem isDomainDecomposition_iff {K : ℕ} (D : Set X) (sub : Fin K → Set X) :
    IsDomainDecomposition D sub ↔
      (⋃ s : Fin K, sub s) = D ∧ Pairwise fun s₁ s₂ ↦ Disjoint (sub s₁) (sub s₂) :=
  Iff.rfl

/-- Indicator restriction of a field to a subdomain `D_s`:
`u_g^s(x) = u_g(x) \mathbb{I}_{D_s}(x)`. -/
noncomputable def subdomainRestrict (D_s : Set X) (f : X → ℝ) (x : X) : ℝ :=
  D_s.indicator f x

theorem subdomainRestrict_def (D_s : Set X) (f : X → ℝ) (x : X) :
    subdomainRestrict D_s f x = D_s.indicator f x := by rfl

@[simp, grind =]
theorem subdomainRestrict_of_mem {D_s : Set X} {f : X → ℝ} {x : X} (hx : x ∈ D_s) :
    subdomainRestrict D_s f x = f x := by
  rw [subdomainRestrict_def, Set.indicator_of_mem hx f]

@[simp, grind =]
theorem subdomainRestrict_of_notMem {D_s : Set X} {f : X → ℝ} {x : X} (hx : x ∉ D_s) :
    subdomainRestrict D_s f x = 0 := by
  rw [subdomainRestrict_def, Set.indicator_of_notMem hx f]

/-- Subdomain covariance kernel
`C_{u_g}^{s, t}(x_1, x_2) = \sum_{i : Fin d} u_i(t, x_1) u_i(t, x_2)`. -/
def subdomainCovKernel {d : ℕ} (u : Fin d → X → ℝ) (x₁ x₂ : X) : ℝ :=
  ∑ i : Fin d, u i x₁ * u i x₂

theorem subdomainCovKernel_def {d : ℕ} (u : Fin d → X → ℝ) (x₁ x₂ : X) :
    subdomainCovKernel u x₁ x₂ = ∑ i : Fin d, u i x₁ * u i x₂ := by rfl

end LinearPC

/-! ### Integral and linear forms of the adaptation map (`eq:pce_eta`, `eq:eta_xi`) -/

section AdaptationFormula

variable {X : Type*} [MeasurableSpace X]

/-- Basis adaptation matrix entry
`a_{ij}^s(t) = (1 / \sqrt{\mu_i}) \int_{D_s} u_j(x) \phi_i(x) d\mu(x)`. -/
noncomputable def basisAdaptationCoeff (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u_j phi_i : X → ℝ) : ℝ :=
  (Real.sqrt mu_i)⁻¹ * ∫ x in D_s, u_j x * phi_i x ∂μ

theorem basisAdaptationCoeff_def (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u_j phi_i : X → ℝ) :
    basisAdaptationCoeff μ D_s mu_i u_j phi_i =
      (Real.sqrt mu_i)⁻¹ * ∫ x in D_s, u_j x * phi_i x ∂μ := by rfl

/-- Adapted random variable defined directly by projecting the centered subdomain linear PC field
onto eigenfunction `\phi_i`:
`\eta_i = (1 / \sqrt{\mu_i}) \int_{D_s} (u_g^s(x, \xi) - u_0^s(x)) \phi_i(x) d\mu(x)`. -/
noncomputable def adaptedVarFromIntegral {d : ℕ} (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u₀ : X → ℝ) (u : Fin d → X → ℝ) (phi_i : X → ℝ) (ξ : Fin d → ℝ) : ℝ :=
  (Real.sqrt mu_i)⁻¹ *
    ∫ x in D_s,
      (subdomainRestrict D_s (fun y ↦ u₀ y + ∑ j : Fin d, u j y * ξ j) x -
        subdomainRestrict D_s u₀ x) * phi_i x ∂μ

theorem adaptedVarFromIntegral_def {d : ℕ} (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u₀ : X → ℝ) (u : Fin d → X → ℝ) (phi_i : X → ℝ) (ξ : Fin d → ℝ) :
    adaptedVarFromIntegral μ D_s mu_i u₀ u phi_i ξ =
      (Real.sqrt mu_i)⁻¹ *
        ∫ x in D_s,
          (subdomainRestrict D_s (fun y ↦ u₀ y + ∑ j : Fin d, u j y * ξ j) x -
            subdomainRestrict D_s u₀ x) * phi_i x ∂μ := by rfl

/-- Adapted random variable expressed as the linear combination
`\sum_{j : Fin d} a_{ij}^s(t) \xi_j`. -/
noncomputable def adaptedVarLinear {d : ℕ} (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u : Fin d → X → ℝ) (phi_i : X → ℝ) (ξ : Fin d → ℝ) : ℝ :=
  ∑ j : Fin d, basisAdaptationCoeff μ D_s mu_i (u j) phi_i * ξ j

theorem adaptedVarLinear_def {d : ℕ} (μ : Measure X) (D_s : Set X)
    (mu_i : ℝ) (u : Fin d → X → ℝ) (phi_i : X → ℝ) (ξ : Fin d → ℝ) :
    adaptedVarLinear μ D_s mu_i u phi_i ξ =
      ∑ j : Fin d, basisAdaptationCoeff μ D_s mu_i (u j) phi_i * ξ j := by rfl

end AdaptationFormula

/-! ### Subdomain spatial Gram matrix and Hilbert KL spectral basis -/

section HilbertKL

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Spatial Gram matrix `G_{jk} = \langle u_j, u_k \rangle_H` of the `d` linear PC coefficient
vectors in a real inner product space `H` (e.g. `H = Lp ℝ 2 (μ.restrict D_s)`), defined as
Mathlib's canonical `Matrix.gram ℝ u`. -/
abbrev subdomainGramMatrix {d : ℕ} (u : Fin d → H) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.gram ℝ u

theorem subdomainGramMatrix_def {d : ℕ} (u : Fin d → H) :
    subdomainGramMatrix u = Matrix.gram ℝ u := by rfl

@[simp, grind =]
theorem subdomainGramMatrix_apply {d : ℕ} (u : Fin d → H) (j k : Fin d) :
    subdomainGramMatrix u j k = inner ℝ (u j) (u k) := by
  simp [subdomainGramMatrix, Matrix.gram_apply]

/-- Finite-rank Hilbert-space covariance operator `T(v) = \sum_j \langle u_j, v \rangle u_j`
corresponding to the subdomain kernel `C_{u_g}^{s,t}(x_1, x_2) = \sum_j u_j(x_1) u_j(x_2)`. -/
def subdomainCovOp {d : ℕ} (u : Fin d → H) (v : H) : H :=
  ∑ j : Fin d, inner ℝ (u j) v • u j

theorem subdomainCovOp_def {d : ℕ} (u : Fin d → H) (v : H) :
    subdomainCovOp u v = ∑ j : Fin d, inner ℝ (u j) v • u j := by rfl

/-- Bundled Hilbert-space Karhunen–Loève eigensystem for a `d`-mode linear PC coefficient family
`u : Fin d → H` in a real inner product space `H`, constructed directly from the spectral
decomposition of the spatial Gram matrix `subdomainGramMatrix u`. -/
@[ext]
structure HilbertKLBasis {d : ℕ} (u : Fin d → H) where
  /-- Nonnegative eigenvalues `\mu_0, \dots, \mu_{d-1}` in non-increasing order. -/
  eigval : Fin d → ℝ
  /-- Orthonormal Gram eigenvectors `V_i \in \mathbb{R}^d` (`\sum_j V_{ij} V_{i'j} = \delta_{ii'}`).
  -/
  gramVec : Fin d → Fin d → ℝ
  /-- Nonnegativity of every KL eigenvalue. -/
  eigval_nonneg : ∀ i, 0 ≤ eigval i
  /-- Non-increasing ordering of KL eigenvalues (`\mu_0 \ge \mu_1 \ge \dots \ge \mu_{d-1}`). -/
  eigval_antitone : Antitone eigval
  /-- Orthonormality of the Gram eigenvectors in `\mathbb{R}^d`. -/
  gramVec_orthonormal : ∀ i k, ∑ j : Fin d, gramVec i j * gramVec k j = if i = k then 1 else 0
  /-- Gram eigenvalue equation `G V_i = \mu_i V_i`. -/
  gram_eig : ∀ i j, ∑ k : Fin d, inner ℝ (u j) (u k) * gramVec i k = eigval i * gramVec i j

/-- Spatial Hilbert KL eigenfunction `\phi_i = \mu_i^{-1/2} \sum_j V_{ij} u_j` (and `0` when
`\mu_i = 0`). -/
noncomputable def HilbertKLBasis.eigenfun {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (i : Fin d) : H :=
  (Real.sqrt (B.eigval i))⁻¹ • ∑ j : Fin d, B.gramVec i j • u j

theorem HilbertKLBasis.eigenfun_def {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (i : Fin d) :
    B.eigenfun i = (Real.sqrt (B.eigval i))⁻¹ • ∑ j : Fin d, B.gramVec i j • u j := by rfl

/-- Basis-adaptation coefficient `a_{ij} = \mu_i^{-1/2} \langle u_j, \phi_i \rangle_H`
for the Hilbert KL basis `B`. -/
noncomputable def HilbertKLBasis.adaptMatrix {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ (Real.sqrt (B.eigval i))⁻¹ * inner ℝ (u j) (B.eigenfun i)

theorem HilbertKLBasis.adaptMatrix_def {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) :
    B.adaptMatrix = Matrix.of fun i j ↦
      (Real.sqrt (B.eigval i))⁻¹ * inner ℝ (u j) (B.eigenfun i) := by rfl

@[simp, grind =]
theorem HilbertKLBasis.adaptMatrix_apply {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) (i j : Fin d) :
    B.adaptMatrix i j = (Real.sqrt (B.eigval i))⁻¹ * inner ℝ (u j) (B.eigenfun i) := by rfl

/-- Reduced `r × d` adaptation matrix extracting the first `r` rows (`r ≤ d`) of
`B.adaptMatrix`. -/
noncomputable def HilbertKLBasis.reducedAdaptMatrix {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {r : ℕ} (hr : r ≤ d) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun (i : Fin r) (j : Fin d) ↦ B.adaptMatrix (Fin.castLE hr i) j

theorem HilbertKLBasis.reducedAdaptMatrix_def {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {r : ℕ} (hr : r ≤ d) :
    B.reducedAdaptMatrix hr =
      Matrix.of fun (i : Fin r) (j : Fin d) ↦ B.adaptMatrix (Fin.castLE hr i) j := by rfl

@[simp, grind =]
theorem HilbertKLBasis.reducedAdaptMatrix_apply {d : ℕ} {u : Fin d → H}
    (B : HilbertKLBasis u) {r : ℕ} (hr : r ≤ d) (i : Fin r) (j : Fin d) :
    B.reducedAdaptMatrix hr i j = B.adaptMatrix (Fin.castLE hr i) j := by rfl

end HilbertKL

end Papers.arxiv_2103_03316
