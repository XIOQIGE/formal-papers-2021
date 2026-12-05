module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bendokat, Ralf Zimmermann,
   "Efficient Quasi-Geodesics on the Stiefel Manifold", arXiv:2105.07017,
   https://arxiv.org/abs/2105.07017, DOI: https://doi.org/10.1007/978-3-030-80209-7_82. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2105_07017.Defs

/-!
# Short Economy-Size Quasi-Geodesics on the Stiefel Manifold

This module formalizes Section 3.2 of Thomas Bendokat and Ralf Zimmermann, *Efficient
Quasi-Geodesics on the Stiefel Manifold* (`arXiv:2105.07017`,
`quasigeodesics_arxiv.tex`), using standard Lean axioms.

## Main definitions

* `cartanV`, `cartanH`, `lieBracket`: the Cartan decomposition
  $\mathfrak{so}(p + q) = \mathfrak{v} \oplus \mathfrak{h}$ and matrix commutator.
* `algShortMatrix`: the $2p \times 2p$ orthogonal factor in Step 8 of Algorithm 2.
* `shortQuasiGeodesic`, `shortQuasiGeodesicPerp`: the curve $\rho(t)$ and companion frame
  $\rho_\perp(t)$ of Proposition 3.
* `c1Choice`: the first-order BCH fixed-point choice $c_1(a, b) = -\tfrac{1}{6} b a b^T$.

## Main results

* `skewAdjoint_eq_cartanV_add_cartanH`, `cartanV_inter_cartanH`,
  `lieBracket_mem_cartanV_of_mem_cartanV`, `lieBracket_mem_cartanH_of_mem_cartanV_cartanH`,
  `lieBracket_mem_cartanV_of_mem_cartanH`: Cartan decomposition and Lie bracket relations.
* `shortQG_factor_rewrite`, `algShortMatrix_eq_exp_mul_exp`,
  `algShortMatrix_mem_orthogonalGroup`: factorization identities for Algorithm 2.
* `proposition_3`, `shortQuasiGeodesic_isQuasiGeodesic`, `shortQuasiGeodesic_isGeodesic_iff`,
  `shortQuasiGeodesic_isGeodesic_of_C_eq_zero`, `two_mul_le_of_stiefel_orth`: Proposition 3,
  geodesic criterion $C B = 0$, and dimension bound $2p \le n$.
* `exists_orth_compactSVD`, `c1Choice_mem_skewAdjoint`, `algShortQuasiGeodesic_spec`,
  `shortQuasiGeodesic_nonvacuous_witness`: Algorithm 2 correctness and non-vacuity witness.
-/

public section

namespace Papers.arxiv_2105_07017

open Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Cartan Decomposition of $\mathfrak{so}(p + q)$ -/

/-- Vertical subspace $\mathfrak{v} \subseteq \mathfrak{so}(p + q)$ of block-diagonal
skew-symmetric matrices $\mathrm{diag}(A, C)$. -/
def cartanV (p q : ℕ) : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
  {X | ∃ (A : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin q) (Fin q) ℝ),
    A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
    C ∈ skewAdjoint (Matrix (Fin q) (Fin q) ℝ) ∧ X = Matrix.fromBlocks A 0 0 C}

/-- Definitional expansion of `cartanV`. -/
theorem cartanV_def (p q : ℕ) :
    cartanV p q =
      {X | ∃ (A : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin q) (Fin q) ℝ),
        A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
        C ∈ skewAdjoint (Matrix (Fin q) (Fin q) ℝ) ∧ X = Matrix.fromBlocks A 0 0 C} := by rfl

/-- Membership characterization for `cartanV`. -/
@[simp]
theorem mem_cartanV_iff {p q : ℕ} {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} :
    X ∈ cartanV p q ↔
      ∃ (A : Matrix (Fin p) (Fin p) ℝ) (C : Matrix (Fin q) (Fin q) ℝ),
        Aᵀ = -A ∧ Cᵀ = -C ∧ X = Matrix.fromBlocks A 0 0 C := by
  simp [cartanV_def, mem_skewAdjoint_real_iff]

/-- Horizontal subspace $\mathfrak{h} \subseteq \mathfrak{so}(p + q)$ of off-diagonal
skew-symmetric block matrices $\begin{pmatrix} 0 & -B^T \\ B & 0 \end{pmatrix}$. -/
def cartanH (p q : ℕ) : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :=
  {X | ∃ B : Matrix (Fin q) (Fin p) ℝ, X = Matrix.fromBlocks 0 (-Bᵀ) B 0}

/-- Definitional expansion of `cartanH`. -/
theorem cartanH_def (p q : ℕ) :
    cartanH p q =
      {X | ∃ B : Matrix (Fin q) (Fin p) ℝ, X = Matrix.fromBlocks 0 (-Bᵀ) B 0} := by rfl

/-- Membership characterization for `cartanH`. -/
@[simp]
theorem mem_cartanH_iff {p q : ℕ} {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} :
    X ∈ cartanH p q ↔
      ∃ B : Matrix (Fin q) (Fin p) ℝ, X = Matrix.fromBlocks 0 (-Bᵀ) B 0 := Iff.rfl

/-- The matrix Lie bracket $[X, Y] = X Y - Y X$. -/
def lieBracket {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) : Matrix m m ℝ :=
  X * Y - Y * X

/-- Definitional expansion of `lieBracket`. -/
theorem lieBracket_def {m : Type*} [Fintype m] (X Y : Matrix m m ℝ) :
    lieBracket X Y = X * Y - Y * X := by rfl

private theorem skewAdjoint_lieBracket {m : Type*} [Fintype m] {A B : Matrix m m ℝ}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B) : (A * B - B * A)ᵀ = -(A * B - B * A) := by
  simp [Matrix.transpose_sub, Matrix.transpose_mul, hA, hB, neg_sub]

private theorem fromBlocks_skewAdjoint {p q : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin q) (Fin p) ℝ}
    {C : Matrix (Fin q) (Fin q) ℝ}
    (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hC : C ∈ skewAdjoint (Matrix (Fin q) (Fin q) ℝ)) :
    Matrix.fromBlocks A (-Bᵀ) B C ∈
      skewAdjoint (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := by
  rw [mem_skewAdjoint_real_iff] at hA hC ⊢
  rw [Matrix.fromBlocks_transpose, hA, hC, Matrix.transpose_neg, Matrix.transpose_transpose,
    Matrix.fromBlocks_neg, neg_neg]

/-- Every element of the vertical subspace $\mathfrak{v}$ is skew-symmetric. -/
theorem cartanV_subset_skewAdjoint {p q : ℕ} :
    cartanV p q ⊆ skewAdjoint (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := by
  rintro X ⟨A, C, hA, hC, rfl⟩
  simpa using fromBlocks_skewAdjoint (B := (0 : Matrix (Fin q) (Fin p) ℝ)) hA hC

/-- Every element of the horizontal subspace $\mathfrak{h}$ is skew-symmetric. -/
theorem cartanH_subset_skewAdjoint {p q : ℕ} :
    cartanH p q ⊆ skewAdjoint (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) := by
  rintro X ⟨B, rfl⟩
  exact fromBlocks_skewAdjoint (A := 0) (B := B) (C := 0) (by simp) (by simp)

/-- The vertical and horizontal subspaces intersect trivially:
$\mathfrak{v} \cap \mathfrak{h} = \{0\}$. -/
theorem cartanV_inter_cartanH {p q : ℕ} : cartanV p q ∩ cartanH p q = {0} := by
  ext X
  simp only [Set.mem_inter_iff, mem_cartanV_iff, mem_cartanH_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨A, C, _, _, rfl⟩, ⟨B, hEq⟩⟩
    have hA : A = 0 := by simpa using congr_arg Matrix.toBlocks₁₁ hEq
    have hC : C = 0 := by simpa using congr_arg Matrix.toBlocks₂₂ hEq
    rw [hA, hC, Matrix.fromBlocks_zero]
  · rintro rfl
    exact ⟨⟨0, 0, by simp, by simp, Matrix.fromBlocks_zero.symm⟩,
      ⟨0, by simp [Matrix.fromBlocks_zero]⟩⟩

/-- Direct-sum Cartan decomposition $\mathfrak{so}(p + q) = \mathfrak{v} \oplus \mathfrak{h}$:
every skew-symmetric block matrix decomposes uniquely as a sum of vertical and horizontal parts. -/
theorem skewAdjoint_eq_cartanV_add_cartanH {p q : ℕ}
    {X : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ skewAdjoint (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)) :
    ∃! pVH : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ ×
        Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ,
      pVH.1 ∈ cartanV p q ∧ pVH.2 ∈ cartanH p q ∧ X = pVH.1 + pVH.2 := by
  have hXt : Xᵀ = -X := mem_skewAdjoint_real_iff.1 hX
  have h11 : X.toBlocks₁₁ᵀ = -X.toBlocks₁₁ := by
    ext i j; simpa [Matrix.toBlocks₁₁, Matrix.transpose_apply] using
      congr_fun (congr_fun hXt (Sum.inl i)) (Sum.inl j)
  have h22 : X.toBlocks₂₂ᵀ = -X.toBlocks₂₂ := by
    ext i j; simpa [Matrix.toBlocks₂₂, Matrix.transpose_apply] using
      congr_fun (congr_fun hXt (Sum.inr i)) (Sum.inr j)
  have h12 : X.toBlocks₁₂ = -X.toBlocks₂₁ᵀ := by
    ext i j; simpa [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.transpose_apply] using
      congr_fun (congr_fun hXt (Sum.inr j)) (Sum.inl i)
  refine ⟨(Matrix.fromBlocks X.toBlocks₁₁ 0 0 X.toBlocks₂₂,
      Matrix.fromBlocks 0 (-X.toBlocks₂₁ᵀ) X.toBlocks₂₁ 0), ?_, ?_⟩
  · refine ⟨mem_cartanV_iff.2 ⟨X.toBlocks₁₁, X.toBlocks₂₂, h11, h22, rfl⟩, ⟨X.toBlocks₂₁, rfl⟩, ?_⟩
    rw [Matrix.fromBlocks_add, add_zero, zero_add, add_zero, zero_add, ← h12,
      Matrix.fromBlocks_toBlocks]
  · rintro ⟨V, H⟩ ⟨hV, ⟨B, rfl⟩, hsum⟩
    rcases mem_cartanV_iff.1 hV with ⟨A, C, _, _, rfl⟩
    rw [Matrix.fromBlocks_add, add_zero, zero_add, add_zero, zero_add] at hsum
    have hA : A = X.toBlocks₁₁ := by simpa using (congr_arg Matrix.toBlocks₁₁ hsum).symm
    have hB : B = X.toBlocks₂₁ := by simpa using (congr_arg Matrix.toBlocks₂₁ hsum).symm
    have hC : C = X.toBlocks₂₂ := by simpa using (congr_arg Matrix.toBlocks₂₂ hsum).symm
    subst hA hB hC; rfl

/-- Cartan bracket relation $[\mathfrak{v}, \mathfrak{v}] \subseteq \mathfrak{v}$. -/
theorem lieBracket_mem_cartanV_of_mem_cartanV {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ cartanV p q) (hY : Y ∈ cartanV p q) :
    lieBracket X Y ∈ cartanV p q := by
  rcases mem_cartanV_iff.1 hX with ⟨A₁, C₁, hA₁, hC₁, rfl⟩
  rcases mem_cartanV_iff.1 hY with ⟨A₂, C₂, hA₂, hC₂, rfl⟩
  refine mem_cartanV_iff.2 ⟨A₁ * A₂ - A₂ * A₁, C₁ * C₂ - C₂ * C₁,
    skewAdjoint_lieBracket hA₁ hA₂, skewAdjoint_lieBracket hC₁ hC₂, ?_⟩
  rw [lieBracket_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp [sub_eq_add_neg]

/-- Cartan bracket relation $[\mathfrak{v}, \mathfrak{h}] \subseteq \mathfrak{h}$. -/
theorem lieBracket_mem_cartanH_of_mem_cartanV_cartanH {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ cartanV p q) (hY : Y ∈ cartanH p q) :
    lieBracket X Y ∈ cartanH p q := by
  rcases mem_cartanV_iff.1 hX with ⟨A, C, hA, hC, rfl⟩
  rcases hY with ⟨B, rfl⟩
  refine ⟨C * B - B * A, ?_⟩
  rw [lieBracket_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp [Matrix.transpose_mul, hA, hC, sub_eq_add_neg, add_comm]

/-- Cartan bracket relation $[\mathfrak{h}, \mathfrak{h}] \subseteq \mathfrak{v}$. -/
theorem lieBracket_mem_cartanV_of_mem_cartanH {p q : ℕ}
    {X Y : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ}
    (hX : X ∈ cartanH p q) (hY : Y ∈ cartanH p q) :
    lieBracket X Y ∈ cartanV p q := by
  rcases hX with ⟨B₁, rfl⟩
  rcases hY with ⟨B₂, rfl⟩
  refine mem_cartanV_iff.2 ⟨B₂ᵀ * B₁ - B₁ᵀ * B₂, B₂ * B₁ᵀ - B₁ * B₂ᵀ,
    by simp [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub],
    by simp [Matrix.transpose_sub, Matrix.transpose_mul, neg_sub], ?_⟩
  rw [lieBracket_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
  simp [sub_eq_add_neg, add_comm]

/-! ### 2. Factorization Rewrite and Algorithm 2 Matrix Identity -/

/-- Rewriting the endpoint product with an arbitrary lower-right block $c \in \mathfrak{so}(p)$:
multiplying on the right by $\exp_m(a)$ after projecting onto the first block column agrees
with inserting $\exp_m(\mathrm{diag}(a, c))$ before projecting. -/
theorem shortQG_factor_rewrite {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (a c b : Matrix (Fin p) (Fin p) ℝ) :
    hcatMat U Q * NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
      vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin p) ℝ) *
        NormedSpace.exp a =
    hcatMat U Q * NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
      NormedSpace.exp (Matrix.fromBlocks a 0 0 c) *
      vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) (0 : Matrix (Fin p) (Fin p) ℝ) := by
  rw [exp_fromBlocks_diag, Matrix.mul_assoc _ (Matrix.fromBlocks _ _ _ _),
    fromBlocks_mul_vcatMat, Matrix.mul_assoc _ (vcatMat _ _)]
  simp

/-- The $2p \times 2p$ orthogonal matrix factor computed in Step 8 of Algorithm 2:
$$\begin{pmatrix}
  V \cos(\Sigma) V^T R^T & -V \sin(\Sigma) \exp_m(c) \\
  \sin(\Sigma) V^T R^T   & \cos(\Sigma) \exp_m(c)
\end{pmatrix}.$$ -/
noncomputable def algShortMatrix {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (σ : Fin p → ℝ)
    (R c : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
  Matrix.fromBlocks
    (V * Matrix.diagonal (Real.cos ∘ σ) * Vᵀ * Rᵀ)
    (-(V * Matrix.diagonal (Real.sin ∘ σ) * NormedSpace.exp c))
    (Matrix.diagonal (Real.sin ∘ σ) * Vᵀ * Rᵀ)
    (Matrix.diagonal (Real.cos ∘ σ) * NormedSpace.exp c)

/-- Definitional expansion of `algShortMatrix`. -/
theorem algShortMatrix_def {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) (σ : Fin p → ℝ)
    (R c : Matrix (Fin p) (Fin p) ℝ) :
    algShortMatrix V σ R c =
      Matrix.fromBlocks
        (V * Matrix.diagonal (Real.cos ∘ σ) * Vᵀ * Rᵀ)
        (-(V * Matrix.diagonal (Real.sin ∘ σ) * NormedSpace.exp c))
        (Matrix.diagonal (Real.sin ∘ σ) * Vᵀ * Rᵀ)
        (Matrix.diagonal (Real.cos ∘ σ) * NormedSpace.exp c) := by rfl

private theorem exp_skew_of_diagonal_mul_orth {p : ℕ}
    {V b : Matrix (Fin p) (Fin p) ℝ} {σ : Fin p → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hb : b = Matrix.diagonal σ * Vᵀ) :
    NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) =
      Matrix.fromBlocks (V * Matrix.diagonal (Real.cos ∘ σ) * Vᵀ)
        (-(V * Matrix.diagonal (Real.sin ∘ σ)))
        (Matrix.diagonal (Real.sin ∘ σ) * Vᵀ) (Matrix.diagonal (Real.cos ∘ σ)) := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hV
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hV
  have hbt : bᵀ = V * Matrix.diagonal σ := by
    rw [hb, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
  let J : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := Matrix.fromBlocks V 0 0 1
  have hJJt : J * Matrix.fromBlocks Vᵀ 0 0 1 = 1 := by
    simp [J, Matrix.fromBlocks_multiply, hVVt, Matrix.fromBlocks_one]
  have hXJ : Matrix.fromBlocks 0 (-bᵀ) b 0 * J =
      J * Matrix.fromBlocks 0 (-Matrix.diagonal σ) (Matrix.diagonal σ) 0 := by
    rw [hbt, hb]
    simp only [J, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, neg_zero, Matrix.mul_assoc, hVtV]
  have hexp := exp_smul_mul_eq_mul_exp_smul hXJ 1
  have hdiag := exp_fromBlocks_skew_diagonal σ 1
  simp only [one_smul, one_mul] at hexp hdiag
  calc
    NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0)
        = (NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) * J) *
            Matrix.fromBlocks Vᵀ 0 0 1 := by rw [Matrix.mul_assoc, hJJt, Matrix.mul_one]
    _ = J * NormedSpace.exp (Matrix.fromBlocks 0 (-Matrix.diagonal σ) (Matrix.diagonal σ) 0) *
          Matrix.fromBlocks Vᵀ 0 0 1 := by rw [hexp]
    _ = Matrix.fromBlocks (V * Matrix.diagonal (Real.cos ∘ σ) * Vᵀ)
          (-(V * Matrix.diagonal (Real.sin ∘ σ)))
          (Matrix.diagonal (Real.sin ∘ σ) * Vᵀ) (Matrix.diagonal (Real.cos ∘ σ)) := by
          rw [hdiag]
          simp only [J, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, Matrix.mul_neg, neg_zero]
          rfl

/-- Algorithm 2 matrix product identity: for $V \in \mathrm{O}(p)$, $b = \Sigma V^T$, and
$\exp_m(a) = R^T$, `algShortMatrix V σ R c` equals
$\exp_m\!\begin{pmatrix} 0 & -b^T \\ b & 0 \end{pmatrix}
 \exp_m\!\begin{pmatrix} a & 0 \\ 0 & c \end{pmatrix}$. -/
theorem algShortMatrix_eq_exp_mul_exp {p : ℕ}
    {V R a c b : Matrix (Fin p) (Fin p) ℝ} {σ : Fin p → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hb : b = Matrix.diagonal σ * Vᵀ) (ha : NormedSpace.exp a = Rᵀ) :
    algShortMatrix V σ R c =
      NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
      NormedSpace.exp (Matrix.fromBlocks a 0 0 c) := by
  rw [exp_skew_of_diagonal_mul_orth hV hb, exp_fromBlocks_diag, ha,
    Matrix.fromBlocks_multiply, algShortMatrix_def]
  simp [Matrix.mul_assoc]

/-- The Algorithm 2 matrix `algShortMatrix V σ R c` lies in $\mathrm{O}(2p)$ whenever
$V, R \in \mathrm{O}(p)$ and $c \in \mathfrak{so}(p)$. -/
theorem algShortMatrix_mem_orthogonalGroup {p : ℕ}
    {V R c : Matrix (Fin p) (Fin p) ℝ} {σ : Fin p → ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hc : c ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)) :
    algShortMatrix V σ R c ∈ Matrix.orthogonalGroup (Fin p ⊕ Fin p) ℝ := by
  let b : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal σ * Vᵀ
  have hsplit : algShortMatrix V σ R c =
      NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
        Matrix.fromBlocks Rᵀ 0 0 (NormedSpace.exp c) := by
    rw [exp_skew_of_diagonal_mul_orth hV rfl, Matrix.fromBlocks_multiply, algShortMatrix_def]
    simp [Matrix.mul_assoc]
  rw [hsplit]
  refine Submonoid.mul_mem _
    (exp_skewAdjoint_mem_orthogonalGroup (cartanH_subset_skewAdjoint ⟨b, rfl⟩)) ?_
  have hRt : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hR
  have hEc : NormedSpace.exp c * (NormedSpace.exp c)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 (exp_skewAdjoint_mem_orthogonalGroup hc)
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [hRt, hEc, Matrix.fromBlocks_one]

/-! ### 3. Proposition 3: Short Quasi-Geodesics -/

/-- The short economy-size quasi-geodesic curve $\rho(t)$ of Proposition 3:
$$\rho(t) = \begin{pmatrix} U & Q \end{pmatrix}
  \exp_m\!\left(t \begin{pmatrix} A & -B^T \\ B & C \end{pmatrix}\right)
  \begin{pmatrix} I_p \\ 0 \end{pmatrix}.$$ -/
noncomputable def shortQuasiGeodesic {n p : ℕ} (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A B C : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
    vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) 0

/-- Definitional expansion of `shortQuasiGeodesic`. -/
theorem shortQuasiGeodesic_def {n p : ℕ} (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A B C : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    shortQuasiGeodesic U Q A B C t =
      hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) 0 := by rfl

/-- The companion orthogonal frame $\rho_\perp(t)$ of Proposition 3:
$$\rho_\perp(t) = \begin{pmatrix} U & Q \end{pmatrix}
  \exp_m\!\left(t \begin{pmatrix} A & -B^T \\ B & C \end{pmatrix}\right)
  \begin{pmatrix} 0 \\ I_p \end{pmatrix}.$$ -/
noncomputable def shortQuasiGeodesicPerp {n p : ℕ} (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A B C : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
    vcatMat 0 (1 : Matrix (Fin p) (Fin p) ℝ)

/-- Definitional expansion of `shortQuasiGeodesicPerp`. -/
theorem shortQuasiGeodesicPerp_def {n p : ℕ} (U Q : Matrix (Fin n) (Fin p) ℝ)
    (A B C : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    shortQuasiGeodesicPerp U Q A B C t =
      hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat 0 (1 : Matrix (Fin p) (Fin p) ℝ) := by rfl

private theorem hcatMat_transpose_mul_self_of_orth {n p : ℕ}
    {U Q : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hQ : Q ∈ Stiefel n p) (hUQ : Uᵀ * Q = 0) :
    (hcatMat U Q)ᵀ * hcatMat U Q = 1 := by
  have hQU : Qᵀ * U = 0 := by simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hUQ
  rw [transpose_hcatMat, vcatMat_mul_hcatMat, mem_stiefel_iff.1 hU, mem_stiefel_iff.1 hQ,
    hUQ, hQU, Matrix.fromBlocks_one]

private theorem shortQG_mul_vcatMat {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (A B C X Y : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) * vcatMat X Y =
      shortQuasiGeodesic U Q A B C t * X + shortQuasiGeodesicPerp U Q A B C t * Y := by
  have hv : vcatMat X Y = vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) 0 * X +
      vcatMat 0 (1 : Matrix (Fin p) (Fin p) ℝ) * Y := by ext i j; cases i <;> simp
  rw [hv, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    shortQuasiGeodesic_def, shortQuasiGeodesicPerp_def]

private theorem hasDerivAt_shortQG_block {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (A B C X Y : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ hcatMat U Q * NormedSpace.exp (u • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat X Y)
      (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        (Matrix.fromBlocks A (-Bᵀ) B C * vcatMat X Y)) t := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let L : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ hcatMat U Q * M * vcatMat X Y
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  simpa [L, Function.comp_def, Matrix.mul_assoc] using
    L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_mat (Matrix.fromBlocks A (-Bᵀ) B C) t)

/-- The curve $\rho$ is smooth (`ContDiff ℝ ⊤`). -/
theorem contDiff_shortQuasiGeodesic {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (A B C : Matrix (Fin p) (Fin p) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (shortQuasiGeodesic U Q A B C) := by
  let _ : NormedAlgebra ℝ (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) :=
    Matrix.l2OpNormedAlgebraReal
  let L : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ →L[ℝ] Matrix (Fin n) (Fin p) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ hcatMat U Q * M * vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) 0
        map_add' := fun M₁ M₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun r M ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] }
  exact L.contDiff.comp (contDiff_exp_smul (Matrix.fromBlocks A (-Bᵀ) B C))

/-- Proposition 3, item 1: $\rho(0) = U$. -/
theorem shortQuasiGeodesic_zero {n p : ℕ}
    (U Q : Matrix (Fin n) (Fin p) ℝ) (A B C : Matrix (Fin p) (Fin p) ℝ) :
    shortQuasiGeodesic U Q A B C 0 = U := by
  rw [shortQuasiGeodesic_def, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    hcatMat_mul_vcatMat_one_zero]

section Prop3

variable {n p : ℕ} {U Q : Matrix (Fin n) (Fin p) ℝ} {A B C : Matrix (Fin p) (Fin p) ℝ}
  (hU : U ∈ Stiefel n p) (hQ : Q ∈ Stiefel n p) (hUQ : Uᵀ * Q = 0)
  (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
  (hC : C ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))

include hU hQ hUQ hA hC

private theorem shortQG_frame_orthonormal (t : ℝ) :
    (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C))ᵀ *
      (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C)) = 1 := by
  have hK : t • Matrix.fromBlocks A (-Bᵀ) B C ∈
      skewAdjoint (Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) := by
    rw [mem_skewAdjoint_real_iff, Matrix.transpose_smul,
      mem_skewAdjoint_real_iff.1 (fromBlocks_skewAdjoint (B := B) hA hC), smul_neg]
  have hE : (NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C))ᵀ *
      NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p ⊕ Fin p) ℝ).1
      (exp_skewAdjoint_mem_orthogonalGroup hK)
  calc
    (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C))ᵀ *
        (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C))
        = (NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C))ᵀ *
            ((hcatMat U Q)ᵀ * hcatMat U Q) *
            NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hcatMat_transpose_mul_self_of_orth hU hQ hUQ, Matrix.mul_one, hE]

/-- The curve $\rho(t)$ remains in $\mathrm{St}(n, p)$ for all $t \in \mathbb{R}$. -/
theorem shortQuasiGeodesic_mem_stiefel (t : ℝ) :
    shortQuasiGeodesic U Q A B C t ∈ Stiefel n p := by
  rw [mem_stiefel_iff, shortQuasiGeodesic_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hcatMat U Q * _ : Matrix _ _ _)ᵀ,
    shortQG_frame_orthonormal hU hQ hUQ hA hC t, Matrix.one_mul]
  simp

/-- The companion curve $\rho_\perp(t)$ remains in $\mathrm{St}(n, p)$ for all
$t \in \mathbb{R}$. -/
theorem shortQuasiGeodesicPerp_mem_stiefel (t : ℝ) :
    shortQuasiGeodesicPerp U Q A B C t ∈ Stiefel n p := by
  rw [mem_stiefel_iff, shortQuasiGeodesicPerp_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hcatMat U Q * _ : Matrix _ _ _)ᵀ,
    shortQG_frame_orthonormal hU hQ hUQ hA hC t, Matrix.one_mul]
  simp

/-- The curves $\rho(t)$ and $\rho_\perp(t)$ are mutually orthogonal:
$\rho(t)^T \rho_\perp(t) = 0$. -/
theorem shortQuasiGeodesic_transpose_mul_perp (t : ℝ) :
    (shortQuasiGeodesic U Q A B C t)ᵀ * shortQuasiGeodesicPerp U Q A B C t = 0 := by
  rw [shortQuasiGeodesic_def, shortQuasiGeodesicPerp_def, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hcatMat U Q * _ : Matrix _ _ _)ᵀ,
    shortQG_frame_orthonormal hU hQ hUQ hA hC t, Matrix.one_mul]
  simp

/-- Proposition 3, item 3: first derivative formula and tangency
$\dot{\rho}(t) = \rho(t) A + \rho_\perp(t) B \in T_{\rho(t)} \mathrm{St}(n, p)$. -/
theorem deriv_shortQuasiGeodesic (t : ℝ) :
    deriv (shortQuasiGeodesic U Q A B C) t =
      hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) * vcatMat A B ∧
    deriv (shortQuasiGeodesic U Q A B C) t =
      shortQuasiGeodesic U Q A B C t * A + shortQuasiGeodesicPerp U Q A B C t * B ∧
    deriv (shortQuasiGeodesic U Q A B C) t ∈
      StiefelTangent (shortQuasiGeodesic U Q A B C t) := by
  have hd : HasDerivAt (shortQuasiGeodesic U Q A B C)
      (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) * vcatMat A B) t := by
    have h1 := hasDerivAt_shortQG_block U Q A B C 1 0 t
    have hK : Matrix.fromBlocks A (-Bᵀ) B C * vcatMat (1 : Matrix (Fin p) (Fin p) ℝ) 0 =
        vcatMat A B := by simp
    rwa [hK] at h1
  have h1 := hd.deriv
  have h2 : deriv (shortQuasiGeodesic U Q A B C) t =
      shortQuasiGeodesic U Q A B C t * A + shortQuasiGeodesicPerp U Q A B C t * B := by
    rw [h1, shortQG_mul_vcatMat]
  refine ⟨h1, h2, ?_⟩
  rw [h2, mem_stiefelTangent_iff]
  have hρ := mem_stiefel_iff.1 (shortQuasiGeodesic_mem_stiefel (B := B) hU hQ hUQ hA hC t)
  have hρp := shortQuasiGeodesic_transpose_mul_perp (B := B) hU hQ hUQ hA hC t
  have hmul : (shortQuasiGeodesic U Q A B C t)ᵀ *
      (shortQuasiGeodesic U Q A B C t * A + shortQuasiGeodesicPerp U Q A B C t * B) = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hρ, Matrix.one_mul, ← Matrix.mul_assoc, hρp,
      Matrix.zero_mul, add_zero]
  rw [hmul]; exact mem_skewAdjoint_real_iff.1 hA

/-- Proposition 3, item 2: initial velocity
$\dot{\rho}(0) = U A + Q B \in T_U \mathrm{St}(n, p)$. -/
theorem deriv_shortQuasiGeodesic_zero :
    deriv (shortQuasiGeodesic U Q A B C) 0 = U * A + Q * B ∧
    deriv (shortQuasiGeodesic U Q A B C) 0 ∈ StiefelTangent U := by
  have h0 := deriv_shortQuasiGeodesic (B := B) hU hQ hUQ hA hC 0
  have hρ0 := shortQuasiGeodesic_zero U Q A B C
  have hρp0 : shortQuasiGeodesicPerp U Q A B C 0 = Q := by
    rw [shortQuasiGeodesicPerp_def, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
      hcatMat_mul_vcatMat_zero_one]
  exact ⟨by rw [h0.2.1, hρ0, hρp0], by have ht := h0.2.2; rwa [hρ0] at ht⟩

/-- Proposition 3, item 4: constant canonical speed
$\|\dot{\rho}(t)\|_{\rho(t)}^2 = \tfrac{1}{2} \mathrm{tr}(A^T A) + \mathrm{tr}(B^T B)$. -/
theorem canonicalNormSq_deriv_shortQuasiGeodesic (t : ℝ) :
    canonicalNormSq (shortQuasiGeodesic U Q A B C t)
      (deriv (shortQuasiGeodesic U Q A B C) t) =
      (1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace := by
  rw [(deriv_shortQuasiGeodesic hU hQ hUQ hA hC t).2.1]
  exact canonicalNormSq_decomp
    (mem_stiefel_iff.1 (shortQuasiGeodesic_mem_stiefel hU hQ hUQ hA hC t))
    (mem_stiefel_iff.1 (shortQuasiGeodesicPerp_mem_stiefel hU hQ hUQ hA hC t))
    (shortQuasiGeodesic_transpose_mul_perp hU hQ hUQ hA hC t) A B

/-- Proposition 3, item 5: second derivative formula
$\ddot{\rho}(t) = \rho(t)(A^2 - B^T B) + \rho_\perp(t)(B A + C B)$. -/
theorem secondDeriv_shortQuasiGeodesic (t : ℝ) :
    deriv (deriv (shortQuasiGeodesic U Q A B C)) t =
      hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat (A ^ 2 - Bᵀ * B) (B * A + C * B) ∧
    deriv (deriv (shortQuasiGeodesic U Q A B C)) t =
      shortQuasiGeodesic U Q A B C t * (A ^ 2 - Bᵀ * B) +
      shortQuasiGeodesicPerp U Q A B C t * (B * A + C * B) := by
  have hfun : deriv (shortQuasiGeodesic U Q A B C) = fun u : ℝ ↦
      hcatMat U Q * NormedSpace.exp (u • Matrix.fromBlocks A (-Bᵀ) B C) * vcatMat A B :=
    funext fun u ↦ (deriv_shortQuasiGeodesic hU hQ hUQ hA hC u).1
  have hd2 : HasDerivAt (deriv (shortQuasiGeodesic U Q A B C))
      (hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat (A ^ 2 - Bᵀ * B) (B * A + C * B)) t := by
    rw [hfun]
    have h1 := hasDerivAt_shortQG_block U Q A B C A B t
    have hK : Matrix.fromBlocks A (-Bᵀ) B C * vcatMat A B =
        vcatMat (A ^ 2 - Bᵀ * B) (B * A + C * B) := by
      rw [fromBlocks_mul_vcatMat, Matrix.neg_mul, pow_two, sub_eq_add_neg]
    rwa [hK] at h1
  exact ⟨hd2.deriv, by rw [hd2.deriv, shortQG_mul_vcatMat]⟩

/-- Proposition 3, item 6: covariant acceleration $D_t \dot{\rho}(t) = \rho_\perp(t) C B$. -/
theorem covariantAccel_shortQuasiGeodesic (t : ℝ) :
    covariantAccel (shortQuasiGeodesic U Q A B C) t =
      shortQuasiGeodesicPerp U Q A B C t * C * B := by
  set ρt := shortQuasiGeodesic U Q A B C t
  set ρpt := shortQuasiGeodesicPerp U Q A B C t
  have hρ := mem_stiefel_iff.1 (shortQuasiGeodesic_mem_stiefel (B := B) hU hQ hUQ hA hC t)
  have hρp := mem_stiefel_iff.1 (shortQuasiGeodesicPerp_mem_stiefel (B := B) hU hQ hUQ hA hC t)
  have hρρp := shortQuasiGeodesic_transpose_mul_perp (B := B) hU hQ hUQ hA hC t
  have hρpρ : ρptᵀ * ρt = 0 := by
    simpa [Matrix.transpose_mul] using congr_arg Matrix.transpose hρρp
  have hAt : Aᵀ = -A := mem_skewAdjoint_real_iff.1 hA
  have hd1 := (deriv_shortQuasiGeodesic (B := B) hU hQ hUQ hA hC t).2.1
  have hd2 := (secondDeriv_shortQuasiGeodesic (B := B) hU hQ hUQ hA hC t).2
  have hρt_d1 : ρtᵀ * (ρt * A + ρpt * B) = A := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, hρ, Matrix.one_mul, ← Matrix.mul_assoc, hρρp,
      Matrix.zero_mul, add_zero]
  have hd1t_ρ : (ρt * A + ρpt * B)ᵀ * ρt = -A := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hAt, Matrix.add_mul,
      Matrix.mul_assoc, hρ, Matrix.mul_one, Matrix.mul_assoc, hρpρ, Matrix.mul_zero, add_zero]
  have hd1t_d1 : (ρt * A + ρpt * B)ᵀ * (ρt * A + ρpt * B) = -(A ^ 2) + Bᵀ * B := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hAt,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    have h1 : -A * ρtᵀ * (ρt * A) = -(A ^ 2) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ρtᵀ, hρ, Matrix.one_mul, Matrix.neg_mul, pow_two]
    have h2 : -A * ρtᵀ * (ρpt * B) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ρtᵀ, hρρp, Matrix.zero_mul, Matrix.mul_zero]
    have h3 : Bᵀ * ρptᵀ * (ρt * A) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ρptᵀ, hρpρ, Matrix.zero_mul, Matrix.mul_zero]
    have h4 : Bᵀ * ρptᵀ * (ρpt * B) = Bᵀ * B := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ρptᵀ, hρp, Matrix.one_mul]
    rw [h1, h2, h3, h4, add_zero, zero_add]
  rw [covariantAccel_def, hd2, hd1, Matrix.mul_assoc (ρt * A + ρpt * B), hd1t_ρ, hρt_d1, hd1t_d1,
    add_neg_cancel_left, Matrix.mul_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg,
    Matrix.mul_neg, Matrix.mul_assoc ρt A A, ← pow_two, Matrix.mul_assoc ρpt B A,
    Matrix.mul_assoc ρpt C B]
  abel

/-- Proposition 3, item 7: constant canonical-norm covariant acceleration
$\|D_t \dot{\rho}(t)\|_{\rho(t)}^2 = \|C B\|_F^2$. -/
theorem canonicalNormSq_covariantAccel_shortQuasiGeodesic (t : ℝ) :
    canonicalNormSq (shortQuasiGeodesic U Q A B C t)
      (covariantAccel (shortQuasiGeodesic U Q A B C) t) =
      frobeniusNormSq (C * B) := by
  rw [covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC t, Matrix.mul_assoc]
  exact canonicalNormSq_horiz
    (mem_stiefel_iff.1 (shortQuasiGeodesic_mem_stiefel hU hQ hUQ hA hC t))
    (mem_stiefel_iff.1 (shortQuasiGeodesicPerp_mem_stiefel hU hQ hUQ hA hC t))
    (shortQuasiGeodesic_transpose_mul_perp hU hQ hUQ hA hC t) (C * B)

/-- Every curve of the form `shortQuasiGeodesic` is a quasi-geodesic on $\mathrm{St}(n, p)$. -/
theorem shortQuasiGeodesic_isQuasiGeodesic :
    IsQuasiGeodesic (shortQuasiGeodesic U Q A B C) := by
  rw [isQuasiGeodesic_def]
  exact ⟨shortQuasiGeodesic_mem_stiefel hU hQ hUQ hA hC,
    (contDiff_shortQuasiGeodesic U Q A B C).of_le (by simp),
    ⟨(1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace,
      canonicalNormSq_deriv_shortQuasiGeodesic hU hQ hUQ hA hC⟩,
    ⟨frobeniusNormSq (C * B),
      canonicalNormSq_covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC⟩⟩

/-- A short quasi-geodesic $\rho$ is a geodesic if and only if $C B = 0$. -/
theorem shortQuasiGeodesic_isGeodesic_iff :
    IsGeodesic (shortQuasiGeodesic U Q A B C) ↔ C * B = 0 := by
  rw [isGeodesic_def]
  constructor
  · intro hgeo
    have h0 := hgeo.2.2 0
    rw [covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC 0, Matrix.mul_assoc] at h0
    have hρp0 : shortQuasiGeodesicPerp U Q A B C 0 = Q := by
      rw [shortQuasiGeodesicPerp_def, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
        hcatMat_mul_vcatMat_zero_one]
    rw [hρp0] at h0
    calc
      C * B = Qᵀ * (Q * (C * B)) := by rw [← Matrix.mul_assoc, mem_stiefel_iff.1 hQ, Matrix.one_mul]
      _ = 0 := by rw [h0, Matrix.mul_zero]
  · intro hCB
    refine ⟨shortQuasiGeodesic_mem_stiefel hU hQ hUQ hA hC,
      (contDiff_shortQuasiGeodesic U Q A B C).of_le (by simp), fun t ↦ ?_⟩
    rw [covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC t, Matrix.mul_assoc, hCB, Matrix.mul_zero]

/-- Bundled statement of Proposition 3: all seven numbered properties of `shortQuasiGeodesic`
together with the quasi-geodesic property. -/
theorem proposition_3 :
    let ρ := shortQuasiGeodesic U Q A B C
    let ρ_perp := shortQuasiGeodesicPerp U Q A B C
    ρ 0 = U ∧
    (deriv ρ 0 = U * A + Q * B ∧ deriv ρ 0 ∈ StiefelTangent U) ∧
    (∀ t, deriv ρ t = hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
        vcatMat A B ∧
      deriv ρ t = ρ t * A + ρ_perp t * B ∧
      deriv ρ t ∈ StiefelTangent (ρ t)) ∧
    (∀ t, canonicalNormSq (ρ t) (deriv ρ t) =
      (1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace) ∧
    (∀ t, deriv (deriv ρ) t =
        hcatMat U Q * NormedSpace.exp (t • Matrix.fromBlocks A (-Bᵀ) B C) *
          vcatMat (A ^ 2 - Bᵀ * B) (B * A + C * B) ∧
      deriv (deriv ρ) t = ρ t * (A ^ 2 - Bᵀ * B) + ρ_perp t * (B * A + C * B)) ∧
    (∀ t, covariantAccel ρ t = ρ_perp t * C * B) ∧
    (∀ t, canonicalNormSq (ρ t) (covariantAccel ρ t) = frobeniusNormSq (C * B)) ∧
    IsQuasiGeodesic ρ :=
  ⟨shortQuasiGeodesic_zero U Q A B C,
   deriv_shortQuasiGeodesic_zero hU hQ hUQ hA hC,
   deriv_shortQuasiGeodesic hU hQ hUQ hA hC,
   canonicalNormSq_deriv_shortQuasiGeodesic hU hQ hUQ hA hC,
   secondDeriv_shortQuasiGeodesic hU hQ hUQ hA hC,
   covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC,
   canonicalNormSq_covariantAccel_shortQuasiGeodesic hU hQ hUQ hA hC,
   shortQuasiGeodesic_isQuasiGeodesic hU hQ hUQ hA hC⟩

end Prop3

/-- If $C = 0$, the curve $\rho$ is an exact Stiefel geodesic. -/
theorem shortQuasiGeodesic_isGeodesic_of_C_eq_zero {n p : ℕ}
    {U Q : Matrix (Fin n) (Fin p) ℝ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hQ : Q ∈ Stiefel n p) (hUQ : Uᵀ * Q = 0)
    (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)) :
    IsGeodesic (shortQuasiGeodesic U Q A B 0) :=
  (shortQuasiGeodesic_isGeodesic_iff hU hQ hUQ hA (by simp)).2 (Matrix.zero_mul B)

/-- Orthogonality of two frames $U, Q \in \mathrm{St}(n, p)$ with $U^T Q = 0$ requires
$2 p \le n$. -/
theorem two_mul_le_of_stiefel_orth {n p : ℕ} {U Q : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hQ : Q ∈ Stiefel n p) (hUQ : Uᵀ * Q = 0) :
    2 * p ≤ n := by
  let e : Fin p ⊕ Fin p ≃ Fin (2 * p) := finSumFinEquiv.trans (finCongr (two_mul p).symm)
  let W : Matrix (Fin n) (Fin (2 * p)) ℝ := (hcatMat U Q).submatrix id e.symm
  have hW : W.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    have hH := hcatMat_transpose_mul_self_of_orth hU hQ hUQ
    ext i j
    have hij := congr_fun (congr_fun hH (e.symm i)) (e.symm j)
    rw [Matrix.mul_apply] at hij ⊢
    simpa [W, Matrix.transpose_apply, Matrix.one_apply, e.symm.injective.eq_iff] using hij
  exact Matrix.IsOrthonormalCols.le_of_fin hW

/-! ### 4. Algorithm 2 and Endpoint Correctness -/

/-- Existence of a $U$-orthogonal compact SVD: when $2 p \le n$, $U \in \mathrm{St}(n, p)$,
and $U^T M = 0$, there exists a compact SVD $D$ of $M$ of inner dimension $p$ with
$U^T D.U = 0$. -/
theorem exists_orth_compactSVD {n p : ℕ} (h2p : 2 * p ≤ n)
    {U M : Matrix (Fin n) (Fin p) ℝ} (hU : U ∈ Stiefel n p) (hUM : Uᵀ * M = 0) :
    ∃ D : Matrix.CompactSVD n p p, D.IsCompactSVD M ∧ Uᵀ * D.U = 0 := by
  obtain ⟨U_perp, hcomp⟩ := exists_orthonormalCompletion hU
  obtain ⟨E, hE⟩ := Matrix.exists_orderedThinSVD (U_perpᵀ * M)
  let E' := E.castRank (Nat.min_eq_right (by omega : p ≤ n - p))
  rcases (Matrix.CompactSVD.isCompactSVD_iff E' _).1 (hE.1.castRank _) with ⟨hEU, hEV, hs, hN⟩
  refine ⟨⟨U_perp * E'.U, E'.s, E'.V⟩, ?_,
    by rw [← Matrix.mul_assoc, hcomp.transpose_mul_perp, Matrix.zero_mul]⟩
  rw [Matrix.CompactSVD.isCompactSVD_iff]
  refine ⟨?_, hEV, hs, ?_⟩
  · calc
      (U_perp * E'.U)ᵀ * (U_perp * E'.U)
          = E'.Uᵀ * (U_perpᵀ * U_perp) * E'.U := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hcomp.transpose_mul_self_right, Matrix.mul_one, hEU]
  · rw [Matrix.CompactSVD.eval_def]
    calc
      M = (U * Uᵀ + U_perp * U_perpᵀ) * M := by rw [hcomp.proj_add_eq_one, Matrix.one_mul]
      _ = U * (Uᵀ * M) + U_perp * (U_perpᵀ * M) := by
          rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U_perp * E'.U * Matrix.diagonal E'.s * E'.Vᵀ := by
          rw [hUM, Matrix.mul_zero, zero_add, hN, Matrix.CompactSVD.eval_def]
          simp [Matrix.mul_assoc]

/-- The first-order BCH fixed-point choice $c_1(a, b) = -\tfrac{1}{6} b a b^T$. -/
noncomputable def c1Choice {p : ℕ} (a b : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  -((1 : ℝ) / 6) • (b * a * bᵀ)

/-- Definitional expansion of `c1Choice`. -/
theorem c1Choice_def {p : ℕ} (a b : Matrix (Fin p) (Fin p) ℝ) :
    c1Choice a b = -((1 : ℝ) / 6) • (b * a * bᵀ) := by rfl

/-- If $a \in \mathfrak{so}(p)$, then $c_1(a, b) \in \mathfrak{so}(p)$. -/
theorem c1Choice_mem_skewAdjoint {p : ℕ} {a : Matrix (Fin p) (Fin p) ℝ}
    (ha : a ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ)) (b : Matrix (Fin p) (Fin p) ℝ) :
    c1Choice a b ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) := by
  rw [c1Choice_def, mem_skewAdjoint_real_iff]
  rw [mem_skewAdjoint_real_iff] at ha
  rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ha, Matrix.neg_mul, Matrix.mul_neg, smul_neg, Matrix.mul_assoc]

private theorem orth_diag_sq {p : ℕ} {W : Matrix (Fin p) (Fin p) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin p) ℝ) (d : Fin p → ℝ) :
    (W * Matrix.diagonal d * Wᵀ) * (W * Matrix.diagonal d * Wᵀ) =
      W * Matrix.diagonal (fun i ↦ d i ^ 2) * Wᵀ := by
  have hWl : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hW
  calc
    (W * Matrix.diagonal d * Wᵀ) * (W * Matrix.diagonal d * Wᵀ)
        = W * Matrix.diagonal d * (Wᵀ * W * Matrix.diagonal d) * Wᵀ := by simp [Matrix.mul_assoc]
    _ = W * (Matrix.diagonal d * Matrix.diagonal d) * Wᵀ := by
          rw [hWl, Matrix.one_mul, Matrix.mul_assoc W]
    _ = W * Matrix.diagonal (fun i ↦ d i ^ 2) * Wᵀ := by
          rw [Matrix.diagonal_mul_diagonal]; simp [sq]

private theorem psd_sqrt_unique_orth_diag {p : ℕ}
    {W₁ W₂ : Matrix (Fin p) (Fin p) ℝ} {d₁ d₂ : Fin p → ℝ}
    (hW₁ : W₁ ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hW₂ : W₂ ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hsq : (W₁ * Matrix.diagonal d₁ * W₁ᵀ) * (W₁ * Matrix.diagonal d₁ * W₁ᵀ) =
      (W₂ * Matrix.diagonal d₂ * W₂ᵀ) * (W₂ * Matrix.diagonal d₂ * W₂ᵀ)) :
    W₁ * Matrix.diagonal d₁ * W₁ᵀ = W₂ * Matrix.diagonal d₂ * W₂ᵀ := by
  have hW₁_l : W₁ᵀ * W₁ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hW₁
  have hW₁_r : W₁ * W₁ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hW₁
  have hW₂_l : W₂ᵀ * W₂ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hW₂
  have hW₂_r : W₂ * W₂ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hW₂
  rw [orth_diag_sq hW₁, orth_diag_sq hW₂] at hsq
  let P : Matrix (Fin p) (Fin p) ℝ := W₁ᵀ * W₂
  have hcomm_sq : Matrix.diagonal (fun i ↦ d₁ i ^ 2) * P =
      P * Matrix.diagonal (fun i ↦ d₂ i ^ 2) := by
    calc
      Matrix.diagonal (fun i ↦ d₁ i ^ 2) * P
          = W₁ᵀ * (W₁ * Matrix.diagonal (fun i ↦ d₁ i ^ 2) * W₁ᵀ) * W₂ := by
            simp [P, Matrix.mul_assoc, ← Matrix.mul_assoc W₁ᵀ, hW₁_l]
      _ = W₁ᵀ * (W₂ * Matrix.diagonal (fun i ↦ d₂ i ^ 2) * W₂ᵀ) * W₂ := by rw [hsq]
      _ = P * Matrix.diagonal (fun i ↦ d₂ i ^ 2) := by simp [P, Matrix.mul_assoc, hW₂_l]
  have hcomm : Matrix.diagonal d₁ * P = P * Matrix.diagonal d₂ := by
    ext i j
    have hij := congr_fun (congr_fun hcomm_sq i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hP : P i j = 0
    · simp [hP]
    · have hdeq : d₁ i ^ 2 = d₂ j ^ 2 := mul_right_cancel₀ hP (by linarith)
      have hd : d₁ i = d₂ j := by nlinarith [hd₁ i, hd₂ j]
      rw [hd, mul_comm]
  calc
    W₁ * Matrix.diagonal d₁ * W₁ᵀ = W₁ * (Matrix.diagonal d₁ * P) * W₂ᵀ := by
      simp [P, Matrix.mul_assoc, hW₂_r]
    _ = W₁ * (P * Matrix.diagonal d₂) * W₂ᵀ := by rw [hcomm]
    _ = W₂ * Matrix.diagonal d₂ * W₂ᵀ := by simp [P, ← Matrix.mul_assoc, hW₁_r]

/-- Correctness of Algorithm 2 (`alg:short_quasigeodesic`): the constructed curve $\rho(t)$
is a quasi-geodesic connecting $\rho(0) = U$ to $\rho(1) = \tilde{U}$ with initial velocity
$\dot{\rho}(0) = U A + Q B \in T_U \mathrm{St}(n, p)$, arc length
$\sqrt{\tfrac{1}{2} \mathrm{tr}(A^T A) + \mathrm{tr}(B^T B)}$, and exponential factor
matching the BCH equation. -/
theorem algShortQuasiGeodesic_spec {n p : ℕ}
    {U U_tilde : Matrix (Fin n) (Fin p) ℝ}
    (hU : U ∈ Stiefel n p) (hU_tilde : U_tilde ∈ Stiefel n p)
    {D₁ : Matrix.FullSVD p p} (hD₁ : D₁.IsFullSVD (U_tildeᵀ * U))
    {a : Matrix (Fin p) (Fin p) ℝ}
    (ha : a ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hexpa : NormedSpace.exp a = (D₁.U * D₁.Vᵀ)ᵀ)
    {D₂ : Matrix.CompactSVD n p p}
    (hD₂ : D₂.IsCompactSVD ((1 - U * Uᵀ) * (U_tilde * (D₁.U * D₁.Vᵀ))))
    (hUD₂ : Uᵀ * D₂.U = 0)
    {A B C : Matrix (Fin p) (Fin p) ℝ}
    (hA : A ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hC : C ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ))
    (hlog : NormedSpace.exp (Matrix.fromBlocks A (-Bᵀ) B C) =
      algShortMatrix D₂.V (fun i ↦ Real.arcsin (D₂.s i)) (D₁.U * D₁.Vᵀ)
        (c1Choice a (Matrix.diagonal (fun i ↦ Real.arcsin (D₂.s i)) * D₂.Vᵀ))) :
    let σ := fun i ↦ Real.arcsin (D₂.s i)
    let b := Matrix.diagonal σ * D₂.Vᵀ
    let c := c1Choice a b
    let ρ := shortQuasiGeodesic U D₂.U A B C
    IsQuasiGeodesic ρ ∧ ρ 0 = U ∧ ρ 1 = U_tilde ∧
    deriv ρ 0 = U * A + D₂.U * B ∧ deriv ρ 0 ∈ StiefelTangent U ∧
    curveLength ρ = Real.sqrt ((1 / 2 : ℝ) * (Aᵀ * A).trace + (Bᵀ * B).trace) ∧
    c ∈ skewAdjoint (Matrix (Fin p) (Fin p) ℝ) ∧
    NormedSpace.exp (Matrix.fromBlocks A (-Bᵀ) B C) =
      NormedSpace.exp (Matrix.fromBlocks 0 (-bᵀ) b 0) *
      NormedSpace.exp (Matrix.fromBlocks a 0 0 c) := by
  intro σ b c ρ
  let R : Matrix (Fin p) (Fin p) ℝ := D₁.U * D₁.Vᵀ
  rcases hD₁ with ⟨hD₁U, hD₁V, hs₁_nn, _, hD₁eq⟩
  rcases (Matrix.CompactSVD.isCompactSVD_iff D₂ _).1 hD₂ with ⟨hQ_mul, hV_mul, hs₂_nn, hD₂eq⟩
  have hQ : D₂.U ∈ Stiefel n p := mem_stiefel_iff.2 hQ_mul
  have hV : D₂.V ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
    (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).2 hV_mul
  have hD₁Vt : D₁.Vᵀ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hD₁V
  have hR : R ∈ Matrix.orthogonalGroup (Fin p) ℝ := Submonoid.mul_mem _ hD₁U hD₁Vt
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hR
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hR
  have hUtU : Uᵀ * U = 1 := mem_stiefel_iff.1 hU
  have hUtilde_t : U_tildeᵀ * U_tilde = 1 := mem_stiefel_iff.1 hU_tilde
  have hD₁U_l : D₁.Uᵀ * D₁.U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).1 hD₁U
  have hVVt : D₂.V * D₂.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).1 hV
  let s₁ : Fin p → ℝ := fun i ↦ D₁.s (Fin.cast (min_self p).symm i)
  have hsig1 : D₁.sigmaMatrix = Matrix.diagonal s₁ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.FullSVD.sigmaMatrix_apply, s₁]; rfl
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [Matrix.FullSVD.sigmaMatrix_apply, hij, hne]
  have hM₁ : Uᵀ * (U_tilde * R) = D₁.V * Matrix.diagonal s₁ * D₁.Vᵀ := by
    have htr : Uᵀ * U_tilde = D₁.V * Matrix.diagonal s₁ * D₁.Uᵀ := by
      have h1 := congr_arg Matrix.transpose hD₁eq
      rw [Matrix.FullSVD.eval_def, hsig1, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose,
        Matrix.diagonal_transpose, ← Matrix.mul_assoc] at h1
      exact h1
    calc
      Uᵀ * (U_tilde * R) = (Uᵀ * U_tilde) * R := (Matrix.mul_assoc _ _ _).symm
      _ = D₁.V * Matrix.diagonal s₁ * (D₁.Uᵀ * D₁.U) * D₁.Vᵀ := by
            rw [htr]; simp [R, Matrix.mul_assoc]
      _ = D₁.V * Matrix.diagonal s₁ * D₁.Vᵀ := by rw [hD₁U_l, Matrix.mul_one]
  set M₁ := Uᵀ * (U_tilde * R)
  set M₂ := (1 - U * Uᵀ) * (U_tilde * R)
  have hM₁_symm : M₁ᵀ = M₁ := by
    rw [hM₁, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hsum_sq : M₁ * M₁ + M₂ᵀ * M₂ = 1 := by
    have hP_idemp : (1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc U Uᵀ, ← Matrix.mul_assoc Uᵀ,
        hUtU, Matrix.one_mul, Matrix.one_mul]
      abel
    have h1 : M₁ * M₁ = (U_tilde * R)ᵀ * (U * Uᵀ) * (U_tilde * R) := by
      calc M₁ * M₁ = M₁ᵀ * M₁ := by rw [hM₁_symm]
        _ = (U_tilde * R)ᵀ * (U * Uᵀ) * (U_tilde * R) := by
              simp [M₁, Matrix.transpose_mul, Matrix.mul_assoc]
    have h2 : M₂ᵀ * M₂ = (U_tilde * R)ᵀ * (1 - U * Uᵀ) * (U_tilde * R) := by
      calc M₂ᵀ * M₂ = (U_tilde * R)ᵀ * ((1 - U * Uᵀ)ᵀ * (1 - U * Uᵀ)) * (U_tilde * R) := by
            simp [M₂, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (U_tilde * R)ᵀ * (1 - U * Uᵀ) * (U_tilde * R) := by rw [hP_idemp]
    calc
      M₁ * M₁ + M₂ᵀ * M₂ = (U_tilde * R)ᵀ * (U * Uᵀ + (1 - U * Uᵀ)) * (U_tilde * R) := by
            rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
      _ = Rᵀ * (U_tildeᵀ * U_tilde) * R := by
            rw [add_sub_cancel, Matrix.mul_one]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hUtilde_t, Matrix.mul_one, hRtR]
  have hM₂_sq : M₂ᵀ * M₂ = D₂.V * Matrix.diagonal (fun i ↦ D₂.s i ^ 2) * D₂.Vᵀ := by
    rw [hD₂eq, Matrix.CompactSVD.eval_def]
    calc
      (D₂.U * Matrix.diagonal D₂.s * D₂.Vᵀ)ᵀ * (D₂.U * Matrix.diagonal D₂.s * D₂.Vᵀ)
          = D₂.V * Matrix.diagonal D₂.s * (D₂.Uᵀ * D₂.U) * Matrix.diagonal D₂.s * D₂.Vᵀ := by
            simp [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = D₂.V * (Matrix.diagonal D₂.s * Matrix.diagonal D₂.s) * D₂.Vᵀ := by
            rw [hQ_mul, Matrix.mul_one, Matrix.mul_assoc D₂.V]
      _ = D₂.V * Matrix.diagonal (fun i ↦ D₂.s i ^ 2) * D₂.Vᵀ := by
            rw [Matrix.diagonal_mul_diagonal]; simp [sq]
  have hM₁_sq : M₁ * M₁ = D₂.V * Matrix.diagonal (fun i ↦ 1 - D₂.s i ^ 2) * D₂.Vᵀ := by
    rw [eq_sub_of_add_eq hsum_sq, hM₂_sq]
    calc
      (1 : Matrix (Fin p) (Fin p) ℝ) - D₂.V * Matrix.diagonal (fun i ↦ D₂.s i ^ 2) * D₂.Vᵀ
          = D₂.V * (Matrix.diagonal (fun _ : Fin p ↦ (1 : ℝ)) -
              Matrix.diagonal (fun i ↦ D₂.s i ^ 2)) * D₂.Vᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.diagonal_one, Matrix.mul_one, hVVt]
      _ = D₂.V * Matrix.diagonal (fun i ↦ 1 - D₂.s i ^ 2) * D₂.Vᵀ := by
            rw [← Matrix.diagonal_sub]
  have hs₂_le_one : ∀ i : Fin p, D₂.s i ≤ 1 := by
    intro i
    have hdiag : (D₂.Vᵀ * (M₁ * M₁) * D₂.V) i i = 1 - D₂.s i ^ 2 := by
      rw [hM₁_sq]
      have hconj : D₂.Vᵀ * (D₂.V * Matrix.diagonal (fun j ↦ 1 - D₂.s j ^ 2) * D₂.Vᵀ) * D₂.V =
          Matrix.diagonal (fun j ↦ 1 - D₂.s j ^ 2) := by
        simp [Matrix.mul_assoc, ← Matrix.mul_assoc D₂.Vᵀ, hV_mul]
      rw [hconj, Matrix.diagonal_apply_eq]
    have hnn : 0 ≤ (D₂.Vᵀ * (M₁ * M₁) * D₂.V) i i := by
      have hfac : D₂.Vᵀ * (M₁ * M₁) * D₂.V = (M₁ * D₂.V)ᵀ * (M₁ * D₂.V) := by
        rw [Matrix.transpose_mul, hM₁_symm]; simp [Matrix.mul_assoc]
      rw [hfac, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ ↦ by
        rw [Matrix.transpose_apply]; exact mul_self_nonneg ((M₁ * D₂.V) k i)
    nlinarith [hs₂_nn i]
  have hsin : (Real.sin ∘ σ) = D₂.s := funext fun i ↦
    Real.sin_arcsin (by linarith [hs₂_nn i]) (hs₂_le_one i)
  have hcos_nn : ∀ i : Fin p, 0 ≤ (Real.cos ∘ σ) i := fun i ↦ by
    simp only [Function.comp_apply, σ, Real.cos_arcsin]; exact Real.sqrt_nonneg _
  have hcos_sq : (fun i ↦ (Real.cos ∘ σ) i ^ 2) = fun i ↦ 1 - D₂.s i ^ 2 := funext fun i ↦ by
    simp only [Function.comp_apply, σ, Real.cos_arcsin]
    exact Real.sq_sqrt (by nlinarith [hs₂_nn i, hs₂_le_one i])
  have hM₁_eq_cos : M₁ = D₂.V * Matrix.diagonal (Real.cos ∘ σ) * D₂.Vᵀ := by
    rw [hM₁]
    apply psd_sqrt_unique_orth_diag hD₁V hV (fun i ↦ hs₁_nn _) hcos_nn
    rw [← hM₁, hM₁_sq, orth_diag_sq hV, hcos_sq]
  have hρ1 : ρ 1 = U_tilde := by
    change shortQuasiGeodesic U D₂.U A B C 1 = U_tilde
    rw [shortQuasiGeodesic_def, one_smul, hlog, algShortMatrix_def, Matrix.mul_assoc,
      fromBlocks_mul_vcatMat]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, hcatMat_mul_vcatMat]
    have hsplit : U_tilde * R = U * M₁ + M₂ := by
      calc U_tilde * R = (U * Uᵀ + (1 - U * Uᵀ)) * (U_tilde * R) := by
            rw [add_sub_cancel, Matrix.one_mul]
        _ = U * M₁ + M₂ := by rw [Matrix.add_mul, Matrix.mul_assoc]
    calc
      U * (D₂.V * Matrix.diagonal (Real.cos ∘ σ) * D₂.Vᵀ * Rᵀ) +
          D₂.U * (Matrix.diagonal (Real.sin ∘ σ) * D₂.Vᵀ * Rᵀ)
          = (U * M₁ + M₂) * Rᵀ := by
            rw [hM₁_eq_cos, hD₂eq, Matrix.CompactSVD.eval_def, hsin, Matrix.add_mul]
            simp [Matrix.mul_assoc]
      _ = U_tilde := by rw [← hsplit, Matrix.mul_assoc, hRRt, Matrix.mul_one]
  have hd0 := deriv_shortQuasiGeodesic_zero (B := B) hU hQ hUD₂ hA hC
  refine ⟨shortQuasiGeodesic_isQuasiGeodesic hU hQ hUD₂ hA hC,
    shortQuasiGeodesic_zero U D₂.U A B C, hρ1, hd0.1, hd0.2,
    curveLength_of_const_speed (canonicalNormSq_deriv_shortQuasiGeodesic hU hQ hUD₂ hA hC),
    c1Choice_mem_skewAdjoint ha b, ?_⟩
  rw [hlog]
  exact algShortMatrix_eq_exp_mul_exp hV rfl hexpa

/-! ### 5. Non-Vacuity Witness for Proposition 3 -/

/-- Concrete non-vacuity witness on $\mathrm{St}(4, 2)$: there exist orthogonal frames
$U, Q \in \mathrm{St}(4, 2)$ with $U^T Q = 0$ and skew-symmetric $A, C \in \mathfrak{so}(2)$,
$B \in \mathbb{R}^{2 \times 2}$ with $C B \ne 0$, yielding a genuine quasi-geodesic that is
not a geodesic. -/
theorem shortQuasiGeodesic_nonvacuous_witness :
    ∃ (U Q : Matrix (Fin 4) (Fin 2) ℝ) (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      U ∈ Stiefel 4 2 ∧ Q ∈ Stiefel 4 2 ∧ Uᵀ * Q = 0 ∧
      A ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
      C ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) ∧
      C * B ≠ 0 ∧
      IsQuasiGeodesic (shortQuasiGeodesic U Q A B C) ∧
      ¬ IsGeodesic (shortQuasiGeodesic U Q A B C) := by
  let U : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  let Q : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 + 2 then 1 else 0
  let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
  have hU : U ∈ Stiefel 4 2 := by
    rw [mem_stiefel_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_four]
  have hQ : Q ∈ Stiefel 4 2 := by
    rw [mem_stiefel_iff]; ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hUQ : Uᵀ * Q = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hJ : J ∈ skewAdjoint (Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [mem_skewAdjoint_real_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  have hJne : J * (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    rw [Matrix.mul_one]; intro h
    have h10 := congr_fun (congr_fun h 1) 0; simp [J] at h10
  exact ⟨U, Q, J, 1, J, hU, hQ, hUQ, hJ, hJ, hJne,
    shortQuasiGeodesic_isQuasiGeodesic hU hQ hUQ hJ hJ,
    fun hgeo ↦ hJne ((shortQuasiGeodesic_isGeodesic_iff hU hQ hUQ hJ hJ).1 hgeo)⟩

end Papers.arxiv_2105_07017
