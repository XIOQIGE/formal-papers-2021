module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Otmane Benchiheb, Fatimaezzahra Sadek,
   Mohamed Amouch, "On super-rigid and uniformly super-rigid operators", arXiv:2108.01424,
   https://arxiv.org/abs/2108.01424. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Rigidity.Diagonal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2108_01424.UniformlySuperRigid

/-!
# Canonical Real Block-Diagonal Matrices (`arXiv:2108.01424v1`, Section 4)

Canonical real block-diagonal matrix family `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix`
for the real finite-dimensional characterization theorem in Section 4 of *On super-rigid and
uniformly super-rigid operators* by Otmane Benchiheb, Fatimaezzahra Sadek, and Mohamed Amouch
(`arXiv:2108.01424v1`, submitted 2021-08-03; `main.tex` lines
759–832), built on `Mathlib.LinearAlgebra.Matrix.Block` (`Matrix.blockDiagonal'`),
`Dynamics.realTwoByTwoRotBlock`, and `Papers.arxiv_2108_01424.UniformlySuperRigid`.

## Main declarations

- **Block-diagonal carrier & index API (`main.tex:769–791`)**:
  `Papers.arxiv_2108_01424.realSuperRigidBlockSize`,
  `Papers.arxiv_2108_01424.instFintypeRealSuperRigidBlockSize`,
  `Papers.arxiv_2108_01424.instDecidableEqRealSuperRigidBlockSize`,
  `Papers.arxiv_2108_01424.realSuperRigidSigmaEquiv`,
  `Papers.arxiv_2108_01424.realSuperRigidBlocks`,
  `Papers.arxiv_2108_01424.realSuperRigidRotIdx`,
  `Papers.arxiv_2108_01424.realSuperRigidRotIdx_def`,
  `Papers.arxiv_2108_01424.val_realSuperRigidRotIdx`,
  `Papers.arxiv_2108_01424.realSuperRigidSigmaEquiv_inl`,
  `Papers.arxiv_2108_01424.realSuperRigidSigmaEquiv_inr`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_def`.
- **Algebraic & `mulVec` lemmas (`main.tex:795–831`)**:
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_one`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_smul`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_sub`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_mul`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_pow`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_mulVec_castAdd`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_mulVec_rotIdx_zero`,
  `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix_mulVec_rotIdx_one`.
- **Direction `(4) ⇒ (3)` for the real finite-dimensional theorem (`main.tex:795–803`)**:
  `Papers.arxiv_2108_01424.isUniformlySuperRigid_toEuclideanLin_realSuperRigidBlockMatrix`.

## Source correspondence

Corresponds to the canonical real block-diagonal construction and `(4) ⇒ (3)` argument in Section 4
of `main.tex` (`arXiv:2108.01424v1`, lines 769–803).

## Formalization notes

See `Papers/arxiv_2108_01424/FiniteDimensionalReal.lean` and `Papers/arxiv_2108_01424/README.md`
(`## Formalization Notes`) for the necessity of $0 < R$ and $a_j^2 + b_j^2 = R^2$ in
`isUniformlySuperRigid_toEuclideanLin_realSuperRigidBlockMatrix`.
-/

@[expose] public section

namespace Papers.arxiv_2108_01424

open Dynamics

/-- Block dimension family (`Fin 1` on `Sum.inl`, `Fin 2` on `Sum.inr`) for
`Papers.arxiv_2108_01424.realSuperRigidBlockMatrix`. -/
abbrev realSuperRigidBlockSize (r s : ℕ) : Fin r ⊕ Fin s → Type
  | Sum.inl _ => Fin 1
  | Sum.inr _ => Fin 2

/-- `Fintype` instance for `Papers.arxiv_2108_01424.realSuperRigidBlockSize`. -/
instance instFintypeRealSuperRigidBlockSize (r s : ℕ) (k : Fin r ⊕ Fin s) :
    Fintype (realSuperRigidBlockSize r s k) := by
  cases k <;> dsimp [realSuperRigidBlockSize] <;> infer_instance

/-- `DecidableEq` instance for `Papers.arxiv_2108_01424.realSuperRigidBlockSize`. -/
instance instDecidableEqRealSuperRigidBlockSize (r s : ℕ) (k : Fin r ⊕ Fin s) :
    DecidableEq (realSuperRigidBlockSize r s k) := by
  cases k <;> dsimp [realSuperRigidBlockSize] <;> infer_instance

/-- Index equivalence between the sigma index of `realSuperRigidBlockSize r s` and
`Fin (r + 2 * s)`. -/
def realSuperRigidSigmaEquiv (r s : ℕ) :
    (Σ k : Fin r ⊕ Fin s, realSuperRigidBlockSize r s k) ≃ Fin (r + 2 * s) :=
  (Equiv.sumSigmaDistrib (fun k ↦ realSuperRigidBlockSize r s k)).trans <|
    (Equiv.sumCongr
      ((Equiv.sigmaEquivProd (Fin r) (Fin 1)).trans (Equiv.prodUnique (Fin r) (Fin 1)))
      ((Equiv.sigmaEquivProd (Fin s) (Fin 2)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2))))).trans
      finSumFinEquiv

/-- Block family of $r$ scalar $1 \times 1$ matrices and $s$ real $2 \times 2$ rotation-dilation
matrices (`Dynamics.realTwoByTwoRotBlock`). -/
def realSuperRigidBlocks {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ) :
    ∀ k : Fin r ⊕ Fin s, Matrix (realSuperRigidBlockSize r s k)
      (realSuperRigidBlockSize r s k) ℝ
  | Sum.inl i => Matrix.of fun _ _ : Fin 1 ↦ sgn i
  | Sum.inr j => realTwoByTwoRotBlock (a j) (b j)

/-- Index in `Fin (r + 2 * s)` of the `p`-th coordinate (`p : Fin 2`) of the `j`-th $2 \times 2$
rotation-dilation block (`j : Fin s`). -/
def realSuperRigidRotIdx {r s : ℕ} (j : Fin s) (p : Fin 2) : Fin (r + 2 * s) :=
  Fin.natAdd r (Fin.cast (Nat.mul_comm s 2) (finProdFinEquiv (j, p)))

/-- Definitional equality for `Papers.arxiv_2108_01424.realSuperRigidRotIdx`. -/
lemma realSuperRigidRotIdx_def {r s : ℕ} (j : Fin s) (p : Fin 2) :
    realSuperRigidRotIdx (r := r) j p =
      Fin.natAdd r (Fin.cast (Nat.mul_comm s 2) (finProdFinEquiv (j, p))) :=
  rfl

/-- Underlying natural-number index of `realSuperRigidRotIdx j p`. -/
@[simp]
lemma val_realSuperRigidRotIdx {r s : ℕ} (j : Fin s) (p : Fin 2) :
    (realSuperRigidRotIdx (r := r) j p).val = r + (p.val + 2 * j.val) := by
  simp [realSuperRigidRotIdx, finProdFinEquiv]

/-- Action of `realSuperRigidSigmaEquiv` on the $1 \times 1$ block summands. -/
theorem realSuperRigidSigmaEquiv_inl {r s : ℕ} (i : Fin r) (u : Fin 1) :
    realSuperRigidSigmaEquiv r s ⟨Sum.inl i, u⟩ = Fin.castAdd (2 * s) i := by
  simp [realSuperRigidSigmaEquiv]

/-- Action of `realSuperRigidSigmaEquiv` on the $2 \times 2$ block summands. -/
theorem realSuperRigidSigmaEquiv_inr {r s : ℕ} (j : Fin s) (p : Fin 2) :
    realSuperRigidSigmaEquiv r s ⟨Sum.inr j, p⟩ = realSuperRigidRotIdx j p := by
  simp [realSuperRigidSigmaEquiv, realSuperRigidRotIdx]

/-- Canonical real block-diagonal matrix on `Fin (r + 2 * s)` built via `Matrix.reindex` of
`Matrix.blockDiagonal'` with $r$ scalar $1 \times 1$ blocks `sgn i` followed by $s$ real
$2 \times 2$ rotation-dilation blocks `Dynamics.realTwoByTwoRotBlock (a j) (b j)`
(`main.tex:769–791`). -/
def realSuperRigidBlockMatrix {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ) :
    Matrix (Fin (r + 2 * s)) (Fin (r + 2 * s)) ℝ :=
  Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
    (Matrix.blockDiagonal' (realSuperRigidBlocks sgn a b))

/-- Definitional equality for `Papers.arxiv_2108_01424.realSuperRigidBlockMatrix`. -/
lemma realSuperRigidBlockMatrix_def {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ) :
    realSuperRigidBlockMatrix sgn a b =
      Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
        (Matrix.blockDiagonal' (realSuperRigidBlocks sgn a b)) :=
  rfl

private lemma realSuperRigidBlockMatrix_eq_reindex {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ) :
    realSuperRigidBlockMatrix sgn a b =
      Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
        (Matrix.blockDiagonal' (realSuperRigidBlocks sgn a b)) :=
  rfl

/-- Diagonal entry of `realSuperRigidBlockMatrix` on the $i$-th $1 \times 1$ block. -/
@[simp, grind =]
lemma realSuperRigidBlockMatrix_castAdd_self {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (i : Fin r) :
    realSuperRigidBlockMatrix sgn a b (Fin.castAdd (2 * s) i) (Fin.castAdd (2 * s) i) =
      sgn i := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inl i 0]
  simp [realSuperRigidBlocks]

/-- Off-diagonal vanishing between distinct $1 \times 1$ blocks of `realSuperRigidBlockMatrix`. -/
lemma realSuperRigidBlockMatrix_castAdd_ne {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    {i₁ i₂ : Fin r} (h : i₁ ≠ i₂) :
    realSuperRigidBlockMatrix sgn a b (Fin.castAdd (2 * s) i₁) (Fin.castAdd (2 * s) i₂) = 0 := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inl i₁ 0,
    ← realSuperRigidSigmaEquiv_inl i₂ 0]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne (realSuperRigidBlocks sgn a b)
    (0 : realSuperRigidBlockSize r s (Sum.inl i₁))
    (0 : realSuperRigidBlockSize r s (Sum.inl i₂)) (fun heq ↦ h (Sum.inl.inj heq))

/-- Off-block vanishing from $1 \times 1$ rows to $2 \times 2$ columns. -/
@[simp, grind =]
lemma realSuperRigidBlockMatrix_castAdd_rotIdx {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (i : Fin r) (j : Fin s) (p : Fin 2) :
    realSuperRigidBlockMatrix sgn a b (Fin.castAdd (2 * s) i) (realSuperRigidRotIdx j p) = 0 := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inl i 0,
    ← realSuperRigidSigmaEquiv_inr j p]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne (realSuperRigidBlocks sgn a b)
    (0 : realSuperRigidBlockSize r s (Sum.inl i))
    (p : realSuperRigidBlockSize r s (Sum.inr j)) Sum.inl_ne_inr

/-- Off-block vanishing from $2 \times 2$ rows to $1 \times 1$ columns. -/
@[simp, grind =]
lemma realSuperRigidBlockMatrix_rotIdx_castAdd {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (j : Fin s) (p : Fin 2) (i : Fin r) :
    realSuperRigidBlockMatrix sgn a b (realSuperRigidRotIdx j p) (Fin.castAdd (2 * s) i) = 0 := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inr j p,
    ← realSuperRigidSigmaEquiv_inl i 0]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne (realSuperRigidBlocks sgn a b)
    (p : realSuperRigidBlockSize r s (Sum.inr j))
    (0 : realSuperRigidBlockSize r s (Sum.inl i)) Sum.inr_ne_inl

/-- Entries of `realSuperRigidBlockMatrix` inside the $j$-th $2 \times 2$ rotation-dilation
block. -/
@[simp, grind =]
lemma realSuperRigidBlockMatrix_rotIdx_self {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (j : Fin s) (p₁ p₂ : Fin 2) :
    realSuperRigidBlockMatrix sgn a b (realSuperRigidRotIdx j p₁) (realSuperRigidRotIdx j p₂) =
      realTwoByTwoRotBlock (a j) (b j) p₁ p₂ := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inr j p₁,
    ← realSuperRigidSigmaEquiv_inr j p₂]
  simp [realSuperRigidBlocks]

/-- Off-block vanishing between distinct $2 \times 2$ blocks of `realSuperRigidBlockMatrix`. -/
lemma realSuperRigidBlockMatrix_rotIdx_ne {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    {j₁ j₂ : Fin s} (h : j₁ ≠ j₂) (p₁ p₂ : Fin 2) :
    realSuperRigidBlockMatrix sgn a b (realSuperRigidRotIdx j₁ p₁)
      (realSuperRigidRotIdx j₂ p₂) = 0 := by
  rw [realSuperRigidBlockMatrix_eq_reindex, ← realSuperRigidSigmaEquiv_inr j₁ p₁,
    ← realSuperRigidSigmaEquiv_inr j₂ p₂]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact Matrix.blockDiagonal'_apply_ne (realSuperRigidBlocks sgn a b)
    (p₁ : realSuperRigidBlockSize r s (Sum.inr j₁))
    (p₂ : realSuperRigidBlockSize r s (Sum.inr j₂)) (fun heq ↦ h (Sum.inr.inj heq))

/-- Identity matrix representation via `realSuperRigidBlockMatrix`. -/
@[simp]
lemma realSuperRigidBlockMatrix_one (r s : ℕ) :
    realSuperRigidBlockMatrix (r := r) (s := s) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
  have hblocks :
      realSuperRigidBlocks (r := r) (s := s) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) = 1 := by
    funext k
    cases k with
    | inl i =>
      ext u v
      fin_cases u; fin_cases v
      simp [realSuperRigidBlocks]
    | inr j =>
      simp [realSuperRigidBlocks]
  rw [realSuperRigidBlockMatrix_eq_reindex, hblocks, Matrix.blockDiagonal'_one]
  exact Matrix.reindexAlgEquiv ℝ ℝ (realSuperRigidSigmaEquiv r s) |>.map_one

/-- Scalar multiplication of `realSuperRigidBlockMatrix`. -/
lemma realSuperRigidBlockMatrix_smul {r s : ℕ} (c : ℝ) (sgn : Fin r → ℝ) (a b : Fin s → ℝ) :
    c • realSuperRigidBlockMatrix sgn a b =
      realSuperRigidBlockMatrix (fun i ↦ c * sgn i) (fun j ↦ c * a j) (fun j ↦ c * b j) := by
  have hblocks : c • realSuperRigidBlocks sgn a b =
      realSuperRigidBlocks (fun i ↦ c * sgn i) (fun j ↦ c * a j) (fun j ↦ c * b j) := by
    funext k
    cases k with
    | inl i =>
      ext u v
      simp [realSuperRigidBlocks]
    | inr j =>
      simpa [realSuperRigidBlocks] using realTwoByTwoRotBlock_smul c (a j) (b j)
  rw [realSuperRigidBlockMatrix_eq_reindex, realSuperRigidBlockMatrix_eq_reindex, ← hblocks,
    Matrix.blockDiagonal'_smul]
  rfl

/-- Matrix subtraction of `realSuperRigidBlockMatrix`. -/
lemma realSuperRigidBlockMatrix_sub {r s : ℕ} (sgn₁ sgn₂ : Fin r → ℝ)
    (a₁ b₁ a₂ b₂ : Fin s → ℝ) :
    realSuperRigidBlockMatrix sgn₁ a₁ b₁ - realSuperRigidBlockMatrix sgn₂ a₂ b₂ =
      realSuperRigidBlockMatrix (fun i ↦ sgn₁ i - sgn₂ i)
        (fun j ↦ a₁ j - a₂ j) (fun j ↦ b₁ j - b₂ j) := by
  have hblocks : realSuperRigidBlocks sgn₁ a₁ b₁ - realSuperRigidBlocks sgn₂ a₂ b₂ =
      realSuperRigidBlocks (fun i ↦ sgn₁ i - sgn₂ i)
        (fun j ↦ a₁ j - a₂ j) (fun j ↦ b₁ j - b₂ j) := by
    funext k
    cases k with
    | inl i =>
      ext u v
      simp [realSuperRigidBlocks]
    | inr j =>
      simpa [realSuperRigidBlocks] using (realTwoByTwoRotBlock_sub (a₁ j) (b₁ j) (a₂ j) (b₂ j)).symm
  rw [realSuperRigidBlockMatrix_eq_reindex, realSuperRigidBlockMatrix_eq_reindex,
    realSuperRigidBlockMatrix_eq_reindex]
  calc
    Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁)) -
        Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂))
      = Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁) -
            Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂)) := by
        simpa only [Matrix.coe_reindexAlgEquiv] using
          (map_sub (Matrix.reindexAlgEquiv ℝ ℝ (realSuperRigidSigmaEquiv r s))
            (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁))
            (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂))).symm
    _ = Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks (fun i ↦ sgn₁ i - sgn₂ i)
            (fun j ↦ a₁ j - a₂ j) (fun j ↦ b₁ j - b₂ j))) := by
        rw [← Matrix.blockDiagonal'_sub, hblocks]

/-- Matrix multiplication of `realSuperRigidBlockMatrix` multiplies the $1 \times 1$ and
$2 \times 2$ blocks independently. -/
theorem realSuperRigidBlockMatrix_mul {r s : ℕ} (sgn₁ sgn₂ : Fin r → ℝ)
    (a₁ b₁ a₂ b₂ : Fin s → ℝ) :
    realSuperRigidBlockMatrix sgn₁ a₁ b₁ * realSuperRigidBlockMatrix sgn₂ a₂ b₂ =
      realSuperRigidBlockMatrix (fun i ↦ sgn₁ i * sgn₂ i)
        (fun j ↦ a₁ j * a₂ j - b₁ j * b₂ j) (fun j ↦ a₁ j * b₂ j + b₁ j * a₂ j) := by
  have hblocks : (fun k ↦ realSuperRigidBlocks sgn₁ a₁ b₁ k * realSuperRigidBlocks sgn₂ a₂ b₂ k) =
      realSuperRigidBlocks (fun i ↦ sgn₁ i * sgn₂ i)
        (fun j ↦ a₁ j * a₂ j - b₁ j * b₂ j) (fun j ↦ a₁ j * b₂ j + b₁ j * a₂ j) := by
    funext k
    cases k with
    | inl i =>
      ext u v
      fin_cases u; fin_cases v
      simp [realSuperRigidBlocks, Matrix.mul_apply]
    | inr j =>
      simpa [realSuperRigidBlocks] using realTwoByTwoRotBlock_mul (a₁ j) (b₁ j) (a₂ j) (b₂ j)
  rw [realSuperRigidBlockMatrix_eq_reindex, realSuperRigidBlockMatrix_eq_reindex,
    realSuperRigidBlockMatrix_eq_reindex]
  calc
    Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁)) *
        Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂))
      = Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁) *
            Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂)) := by
        simpa only [Matrix.coe_reindexAlgEquiv] using
          (map_mul (Matrix.reindexAlgEquiv ℝ ℝ (realSuperRigidSigmaEquiv r s))
            (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₁ a₁ b₁))
            (Matrix.blockDiagonal' (realSuperRigidBlocks sgn₂ a₂ b₂))).symm
    _ = Matrix.reindex (realSuperRigidSigmaEquiv r s) (realSuperRigidSigmaEquiv r s)
          (Matrix.blockDiagonal' (realSuperRigidBlocks (fun i ↦ sgn₁ i * sgn₂ i)
            (fun j ↦ a₁ j * a₂ j - b₁ j * b₂ j) (fun j ↦ a₁ j * b₂ j + b₁ j * a₂ j))) := by
        rw [← Matrix.blockDiagonal'_mul, hblocks]

/-- Matrix powers of `realSuperRigidBlockMatrix` raise each $1 \times 1$ block to the $n$-th power
and evolve each $2 \times 2$ block via $(a_j + b_j i)^n$. -/
theorem realSuperRigidBlockMatrix_pow {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ) (n : ℕ) :
    (realSuperRigidBlockMatrix sgn a b) ^ n =
      realSuperRigidBlockMatrix (fun i ↦ sgn i ^ n)
        (fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ n).re)) (fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ n).im)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, realSuperRigidBlockMatrix_mul]
    have hsgn_eq : (fun i ↦ sgn i ^ n * sgn i) = fun i ↦ sgn i ^ (n + 1) :=
      funext fun i ↦ (pow_succ (sgn i) n).symm
    have ha_eq : (fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ n).re) * a j -
          (((⟨a j, b j⟩ : ℂ) ^ n).im) * b j) =
        fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ (n + 1)).re) :=
      funext fun j ↦ by rw [pow_succ, Complex.mul_re]
    have hb_eq : (fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ n).re) * b j +
          (((⟨a j, b j⟩ : ℂ) ^ n).im) * a j) =
        fun j ↦ (((⟨a j, b j⟩ : ℂ) ^ (n + 1)).im) :=
      funext fun j ↦ by rw [pow_succ, Complex.mul_im]
    rw [hsgn_eq, ha_eq, hb_eq]

/-- Matrix-vector action of `realSuperRigidBlockMatrix` on the $i$-th $1 \times 1$ block
coordinate. -/
@[simp]
theorem realSuperRigidBlockMatrix_mulVec_castAdd {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (v : Fin (r + 2 * s) → ℝ) (i : Fin r) :
    Matrix.mulVec (realSuperRigidBlockMatrix sgn a b) v (Fin.castAdd (2 * s) i) =
      sgn i * v (Fin.castAdd (2 * s) i) := by
  rw [Matrix.mulVec, dotProduct, ← (realSuperRigidSigmaEquiv r s).sum_comp]
  rw [Fintype.sum_eq_single ⟨Sum.inl i, 0⟩]
  · rw [realSuperRigidSigmaEquiv_inl, realSuperRigidBlockMatrix_castAdd_self]
  · rintro ⟨k, u⟩ hne
    cases k with
    | inl i' =>
      fin_cases u
      have hi : i ≠ i' := fun heq ↦ hne (by subst heq; rfl)
      rw [realSuperRigidSigmaEquiv_inl, realSuperRigidBlockMatrix_castAdd_ne _ _ _ hi, zero_mul]
    | inr j =>
      rw [realSuperRigidSigmaEquiv_inr, realSuperRigidBlockMatrix_castAdd_rotIdx, zero_mul]

private lemma realSuperRigidBlockMatrix_mulVec_rotIdx {r s : ℕ} (sgn : Fin r → ℝ)
    (a b : Fin s → ℝ) (v : Fin (r + 2 * s) → ℝ) (j : Fin s) (p : Fin 2) :
    Matrix.mulVec (realSuperRigidBlockMatrix sgn a b) v (realSuperRigidRotIdx j p) =
      realTwoByTwoRotBlock (a j) (b j) p 0 * v (realSuperRigidRotIdx j 0) +
        realTwoByTwoRotBlock (a j) (b j) p 1 * v (realSuperRigidRotIdx j 1) := by
  rw [Matrix.mulVec, dotProduct, ← (realSuperRigidSigmaEquiv r s).sum_comp, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single (Sum.inr j)]
  · simp [Fin.sum_univ_two, realSuperRigidSigmaEquiv_inr]
  · intro k hk
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    cases k with
    | inl i =>
      fin_cases u
      rw [realSuperRigidSigmaEquiv_inl, realSuperRigidBlockMatrix_rotIdx_castAdd, zero_mul]
    | inr j' =>
      have hj : j ≠ j' := fun heq ↦ hk (by subst heq; rfl)
      rw [realSuperRigidSigmaEquiv_inr, realSuperRigidBlockMatrix_rotIdx_ne _ _ _ hj, zero_mul]

/-- Matrix-vector action of `realSuperRigidBlockMatrix` on the first coordinate of the $j$-th
$2 \times 2$ rotation-dilation block. -/
@[simp]
theorem realSuperRigidBlockMatrix_mulVec_rotIdx_zero {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (v : Fin (r + 2 * s) → ℝ) (j : Fin s) :
    Matrix.mulVec (realSuperRigidBlockMatrix sgn a b) v (realSuperRigidRotIdx j 0) =
      a j * v (realSuperRigidRotIdx j 0) + b j * v (realSuperRigidRotIdx j 1) := by
  simpa using realSuperRigidBlockMatrix_mulVec_rotIdx sgn a b v j 0

/-- Matrix-vector action of `realSuperRigidBlockMatrix` on the second coordinate of the $j$-th
$2 \times 2$ rotation-dilation block. -/
@[simp]
theorem realSuperRigidBlockMatrix_mulVec_rotIdx_one {r s : ℕ} (sgn : Fin r → ℝ) (a b : Fin s → ℝ)
    (v : Fin (r + 2 * s) → ℝ) (j : Fin s) :
    Matrix.mulVec (realSuperRigidBlockMatrix sgn a b) v (realSuperRigidRotIdx j 1) =
      -(b j * v (realSuperRigidRotIdx j 0)) + a j * v (realSuperRigidRotIdx j 1) := by
  simpa using realSuperRigidBlockMatrix_mulVec_rotIdx sgn a b v j 1

/-- Direction `(4) ⇒ (3)` of the real finite-dimensional theorem (`main.tex:795–803`): if $R > 0$,
every $1 \times 1$ block entry satisfies $\mathrm{sgn}_i \in \{R, -R\}$, and every $2 \times 2$
block pair satisfies $a_j^2 + b_j^2 = R^2$, then the operator on
`EuclideanSpace ℝ (Fin (r + 2 * s))` induced by `realSuperRigidBlockMatrix sgn a b` is uniformly
super-rigid. -/
theorem isUniformlySuperRigid_toEuclideanLin_realSuperRigidBlockMatrix {r s : ℕ}
    {sgn : Fin r → ℝ} {a b : Fin s → ℝ} {R : ℝ} (hR : 0 < R)
    (hsgn : ∀ i : Fin r, sgn i = R ∨ sgn i = -R)
    (hab : ∀ j : Fin s, a j ^ 2 + b j ^ 2 = R ^ 2) :
    IsUniformlySuperRigid
      (realSuperRigidBlockMatrix sgn a b).toEuclideanLin.toContinuousLinearMap := by
  let u : Fin r ⊕ Fin s → Circle := fun idx ↦
    match idx with
    | Sum.inl i =>
      ⟨((R⁻¹ * sgn i : ℝ) : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hR)]
        rcases hsgn i with hi | hi <;> simp [hi, abs_of_pos hR, inv_mul_cancel₀ hR.ne']⟩
    | Sum.inr j =>
      ⟨(R : ℂ)⁻¹ * (⟨a j, b j⟩ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
        have hnorm_z : ‖(⟨a j, b j⟩ : ℂ)‖ = R := by
          rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hab j, Real.sqrt_sq hR.le]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, hnorm_z,
          inv_mul_cancel₀ hR.ne']⟩
  obtain ⟨n, hn, _, hlim⟩ := exists_strictMono_circle_pow_tendsto_one u
  let M : Matrix (Fin (r + 2 * s)) (Fin (r + 2 * s)) ℝ := realSuperRigidBlockMatrix sgn a b
  have hmat_eq : ∀ k : ℕ, (R⁻¹) ^ n k • M ^ n k - 1 =
      realSuperRigidBlockMatrix
        (fun i ↦ (R⁻¹ * sgn i) ^ n k - 1)
        (fun j ↦ (((u (Sum.inr j) : ℂ) ^ n k) - 1).re)
        (fun j ↦ (((u (Sum.inr j) : ℂ) ^ n k) - 1).im) := fun k ↦ by
    rw [realSuperRigidBlockMatrix_pow, realSuperRigidBlockMatrix_smul,
      ← realSuperRigidBlockMatrix_one r s, realSuperRigidBlockMatrix_sub]
    congr 1
    · funext i; rw [mul_pow]
    · funext j
      have hc : (u (Sum.inr j) : ℂ) ^ n k = (((R⁻¹) ^ n k : ℝ) : ℂ) * (⟨a j, b j⟩ : ℂ) ^ n k := by
        simp [u, mul_pow]
      change (R⁻¹) ^ n k * (((⟨a j, b j⟩ : ℂ) ^ n k).re) - 1 =
        ((u (Sum.inr j) : ℂ) ^ n k - 1).re
      rw [hc, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    · funext j
      have hc : (u (Sum.inr j) : ℂ) ^ n k = (((R⁻¹) ^ n k : ℝ) : ℂ) * (⟨a j, b j⟩ : ℂ) ^ n k := by
        simp [u, mul_pow]
      change (R⁻¹) ^ n k * (((⟨a j, b j⟩ : ℂ) ^ n k).im) - 0 =
        ((u (Sum.inr j) : ℂ) ^ n k - 1).im
      rw [hc, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
  have hsgn_lim : ∀ i : Fin r,
      Filter.Tendsto (fun k ↦ ‖(R⁻¹ * sgn i) ^ n k - 1‖) Filter.atTop (nhds 0) := fun i ↦
    (tendsto_iff_norm_sub_tendsto_zero.mp (hlim (Sum.inl i))).congr fun k ↦ by
      have hcast : ((u (Sum.inl i) : ℂ) ^ n k - 1) = (((R⁻¹ * sgn i) ^ n k - 1 : ℝ) : ℂ) := by
        simp [u]
      rw [hcast, Complex.norm_real]
  have hre_lim : ∀ j : Fin s,
      Filter.Tendsto (fun k ↦ ‖(((u (Sum.inr j) : ℂ) ^ n k) - 1).re‖) Filter.atTop (nhds 0) :=
    fun j ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hlim (Sum.inr j)))
  have him_lim : ∀ j : Fin s,
      Filter.Tendsto (fun k ↦ ‖(((u (Sum.inr j) : ℂ) ^ n k) - 1).im‖) Filter.atTop (nhds 0) :=
    fun j ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by simpa only [Real.norm_eq_abs] using Complex.abs_im_le_norm _)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hlim (Sum.inr j)))
  refine isUniformlySuperRigid_toEuclideanLin_of_entry_tendsto (A := M)
    (c := fun k ↦ (R⁻¹) ^ n k) hn fun p q ↦ ?_
  obtain ⟨⟨kp, up⟩, rfl⟩ := (realSuperRigidSigmaEquiv r s).surjective p
  obtain ⟨⟨kq, uq⟩, rfl⟩ := (realSuperRigidSigmaEquiv r s).surjective q
  have hcongr : ∀ k : ℕ, ((R⁻¹) ^ n k • M ^ n k - 1)
      (realSuperRigidSigmaEquiv r s ⟨kp, up⟩) (realSuperRigidSigmaEquiv r s ⟨kq, uq⟩) =
      realSuperRigidBlockMatrix
        (fun i ↦ (R⁻¹ * sgn i) ^ n k - 1)
        (fun j ↦ (((u (Sum.inr j) : ℂ) ^ n k) - 1).re)
        (fun j ↦ (((u (Sum.inr j) : ℂ) ^ n k) - 1).im)
        (realSuperRigidSigmaEquiv r s ⟨kp, up⟩) (realSuperRigidSigmaEquiv r s ⟨kq, uq⟩) :=
    fun k ↦ by rw [hmat_eq k]
  simp_rw [hcongr]
  cases kp with
  | inl i₁ =>
    fin_cases up
    cases kq with
    | inl i₂ =>
      fin_cases uq
      simp_rw [realSuperRigidSigmaEquiv_inl]
      by_cases hi : i₁ = i₂
      · subst hi; simp_rw [realSuperRigidBlockMatrix_castAdd_self]; exact hsgn_lim i₁
      · simp_rw [realSuperRigidBlockMatrix_castAdd_ne _ _ _ hi, norm_zero]; exact tendsto_const_nhds
    | inr j₂ =>
      simp_rw [realSuperRigidSigmaEquiv_inl, realSuperRigidSigmaEquiv_inr,
        realSuperRigidBlockMatrix_castAdd_rotIdx, norm_zero]
      exact tendsto_const_nhds
  | inr j₁ =>
    cases kq with
    | inl i₂ =>
      fin_cases uq
      simp_rw [realSuperRigidSigmaEquiv_inr, realSuperRigidSigmaEquiv_inl,
        realSuperRigidBlockMatrix_rotIdx_castAdd, norm_zero]
      exact tendsto_const_nhds
    | inr j₂ =>
      simp_rw [realSuperRigidSigmaEquiv_inr]
      by_cases hj : j₁ = j₂
      · subst hj
        simp_rw [realSuperRigidBlockMatrix_rotIdx_self]
        fin_cases up <;> fin_cases uq
        · exact (hre_lim j₁).congr fun _ ↦ rfl
        · exact (him_lim j₁).congr fun _ ↦ rfl
        · exact (him_lim j₁).congr fun k ↦
            (norm_neg (((u (Sum.inr j₁) : ℂ) ^ n k - 1).im)).symm
        · exact (hre_lim j₁).congr fun _ ↦ rfl
      · simp_rw [realSuperRigidBlockMatrix_rotIdx_ne _ _ _ hj, norm_zero]; exact tendsto_const_nhds

end Papers.arxiv_2108_01424
