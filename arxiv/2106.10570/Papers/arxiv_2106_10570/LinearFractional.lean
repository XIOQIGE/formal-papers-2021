module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "A Generalized Cross
   Ratio", arXiv:2106.10570, https://arxiv.org/abs/2106.10570, DOI:
   https://doi.org/10.1090/conm/799/16019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Projectivization.Action

import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Multidimensional Linear Fractional Maps and Associated Matrices

Formalization of multidimensional linear fractional maps in $\mathbb{C}^N$, their associated
$(N+1) \times (N+1)$ homogeneous-coordinate matrices, composition, inversion, scalar equivalence,
and the projective correspondence between $\mathbb{C}^N$ and $\mathbb{CP}^N$ from Section 3 of
Michael R. Pilla, *A Generalized Cross Ratio* (`arXiv:2106.10570`).

## Main declarations

- `Papers.arxiv_2106_10570.LinearFractionalMap`: data `(A, B, C, D)` of a linear fractional map
  $\phi(z) = (A z + B) / (\langle z, C \rangle + D)$ on $\mathbb{C}^N$.
- `Papers.arxiv_2106_10570.LinearFractionalMap.assocMatrix`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.ofAssocMatrix`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.assocMatrixEquiv`: bijection with
  $(N+1) \times (N+1)$ complex matrices $\begin{pmatrix} A & B \\ C^* & D \end{pmatrix}$.
- `Papers.arxiv_2106_10570.LinearFractionalMap.id`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.comp`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.inv`: identity, composition, and inverse matching
  matrix multiplication and inversion on `assocMatrix`.
- `Papers.arxiv_2106_10570.LinearFractionalMap.denom`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.eval`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.evalEuclidean`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.DefinedOn`: evaluation on $\mathbb{C}^N$ and
  `EuclideanSpace ℂ (Fin N)`.
- `Papers.arxiv_2106_10570.affineLift`, `Papers.arxiv_2106_10570.embedAffine`,
  `Papers.arxiv_2106_10570.projEval`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.mk_assocMatrix_mulVec_eq_embedAffine`:
  projective lift from $\mathbb{C}^N$ to $\mathbb{CP}^N$ intertwining linear action with `eval`.

## Source correspondence

From `main.tex` (`arXiv:2106.10570`):

- Section 3, Equation (3) (LFM definition) and associated-matrix properties:
  `LinearFractionalMap`, `LinearFractionalMap.assocMatrix`, `LinearFractionalMap.ofAssocMatrix`,
  `LinearFractionalMap.assocMatrixEquiv`, `LinearFractionalMap.comp`,
  `LinearFractionalMap.inv`, `LinearFractionalMap.denom`, `LinearFractionalMap.eval`,
  `LinearFractionalMap.evalEuclidean`, `LinearFractionalMap.eval_comp`,
  `LinearFractionalMap.eval_inv_eval`, `LinearFractionalMap.injOn_of_det_ne_zero`,
  `affineLift`, `embedAffine`, `projEval`.
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization Matrix

noncomputable section

namespace Papers.arxiv_2106_10570

/-! ### Multidimensional linear fractional maps and associated matrices -/

/-- A linear fractional map $\phi(z) = \frac{Az + B}{\langle z, C \rangle + D}$ on
$\mathbb{C}^N$, represented by $A \in M_N(\mathbb{C})$, $B, C \in \mathbb{C}^N$, and
$D \in \mathbb{C}$. -/
@[ext]
structure LinearFractionalMap (N : ℕ) where
  /-- The $N \times N$ linear matrix $A$. -/
  A : Matrix (Fin N) (Fin N) ℂ
  /-- The translation vector $B \in \mathbb{C}^N$. -/
  B : Fin N → ℂ
  /-- The denominator inner-product vector $C \in \mathbb{C}^N$. -/
  C : Fin N → ℂ
  /-- The scalar denominator constant $D \in \mathbb{C}$. -/
  D : ℂ

namespace LinearFractionalMap

/-- The associated $(N+1) \times (N+1)$ homogeneous-coordinate matrix
$\begin{pmatrix} A & B \\ C^* & D \end{pmatrix}$ of a linear fractional map on $\mathbb{C}^N$. -/
def assocMatrix {N : ℕ} (φ : LinearFractionalMap N) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun i j ↦
    Fin.lastCases
      (Fin.lastCases φ.D (fun c ↦ star (φ.C c)) j)
      (fun r ↦ Fin.lastCases (φ.B r) (fun c ↦ φ.A r c) j)
      i

/-- Explicit defining formula for `LinearFractionalMap.assocMatrix`. -/
theorem assocMatrix_def {N : ℕ} (φ : LinearFractionalMap N) :
    φ.assocMatrix =
      Matrix.of fun i j ↦
        Fin.lastCases
          (Fin.lastCases φ.D (fun c ↦ star (φ.C c)) j)
          (fun r ↦ Fin.lastCases (φ.B r) (fun c ↦ φ.A r c) j)
          i := by rfl

@[simp, grind =]
theorem assocMatrix_apply_castSucc_castSucc {N : ℕ} (φ : LinearFractionalMap N)
    (r c : Fin N) : φ.assocMatrix r.castSucc c.castSucc = φ.A r c := by
  simp [assocMatrix_def]

@[simp, grind =]
theorem assocMatrix_apply_castSucc_last {N : ℕ} (φ : LinearFractionalMap N) (r : Fin N) :
    φ.assocMatrix r.castSucc (Fin.last N) = φ.B r := by
  simp [assocMatrix_def]

@[simp, grind =]
theorem assocMatrix_apply_last_castSucc {N : ℕ} (φ : LinearFractionalMap N) (c : Fin N) :
    φ.assocMatrix (Fin.last N) c.castSucc = star (φ.C c) := by
  simp [assocMatrix_def]

@[simp, grind =]
theorem assocMatrix_apply_last_last {N : ℕ} (φ : LinearFractionalMap N) :
    φ.assocMatrix (Fin.last N) (Fin.last N) = φ.D := by
  simp [assocMatrix_def]

/-- Reconstruct a linear fractional map on $\mathbb{C}^N$ from an
$(N+1) \times (N+1)$ complex matrix by reading its block entries. -/
def ofAssocMatrix {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    LinearFractionalMap N where
  A := fun r c ↦ M r.castSucc c.castSucc
  B := fun r ↦ M r.castSucc (Fin.last N)
  C := fun c ↦ star (M (Fin.last N) c.castSucc)
  D := M (Fin.last N) (Fin.last N)

/-- Explicit defining formula for `LinearFractionalMap.ofAssocMatrix`. -/
theorem ofAssocMatrix_def {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    ofAssocMatrix M =
      { A := fun r c ↦ M r.castSucc c.castSucc
        B := fun r ↦ M r.castSucc (Fin.last N)
        C := fun c ↦ star (M (Fin.last N) c.castSucc)
        D := M (Fin.last N) (Fin.last N) } := by rfl

@[simp, grind =]
theorem ofAssocMatrix_A {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (r c : Fin N) :
    (ofAssocMatrix M).A r c = M r.castSucc c.castSucc := by
  rw [ofAssocMatrix_def]

@[simp, grind =]
theorem ofAssocMatrix_B {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (r : Fin N) :
    (ofAssocMatrix M).B r = M r.castSucc (Fin.last N) := by
  rw [ofAssocMatrix_def]

@[simp, grind =]
theorem ofAssocMatrix_C {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (c : Fin N) :
    (ofAssocMatrix M).C c = star (M (Fin.last N) c.castSucc) := by
  rw [ofAssocMatrix_def]

@[simp, grind =]
theorem ofAssocMatrix_D {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (ofAssocMatrix M).D = M (Fin.last N) (Fin.last N) := by
  rw [ofAssocMatrix_def]

@[simp, grind =]
theorem assocMatrix_ofAssocMatrix {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (ofAssocMatrix M).assocMatrix = M := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

@[simp, grind =]
theorem ofAssocMatrix_assocMatrix {N : ℕ} (φ : LinearFractionalMap N) :
    ofAssocMatrix φ.assocMatrix = φ := by
  ext i j <;> simp

/-- Equivalence between `LinearFractionalMap N` and `(N + 1) × (N + 1)` complex matrices via
`assocMatrix` and `ofAssocMatrix`. -/
def assocMatrixEquiv (N : ℕ) :
    LinearFractionalMap N ≃ Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ where
  toFun := assocMatrix
  invFun := ofAssocMatrix
  left_inv := ofAssocMatrix_assocMatrix
  right_inv := assocMatrix_ofAssocMatrix

@[simp, grind =]
theorem assocMatrixEquiv_apply {N : ℕ} (φ : LinearFractionalMap N) :
    assocMatrixEquiv N φ = φ.assocMatrix := by rfl

@[simp, grind =]
theorem assocMatrixEquiv_symm_apply {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    (assocMatrixEquiv N).symm M = ofAssocMatrix M := by rfl

theorem assocMatrix_injective {N : ℕ} : Function.Injective (assocMatrix (N := N)) :=
  (assocMatrixEquiv N).injective

/-- The identity linear fractional map $z \mapsto z$ on $\mathbb{C}^N$. -/
def id (N : ℕ) : LinearFractionalMap N where
  A := 1
  B := 0
  C := 0
  D := 1

/-- Explicit defining formula for `LinearFractionalMap.id`. -/
theorem id_def (N : ℕ) :
    id N = { A := 1, B := 0, C := 0, D := 1 } := by rfl

@[simp, grind =]
theorem id_A (N : ℕ) : (id N).A = 1 := by rw [id_def]

@[simp, grind =]
theorem id_B (N : ℕ) : (id N).B = 0 := by rw [id_def]

@[simp, grind =]
theorem id_C (N : ℕ) : (id N).C = 0 := by rw [id_def]

@[simp, grind =]
theorem id_D (N : ℕ) : (id N).D = 1 := by rw [id_def]

@[simp, grind =]
theorem assocMatrix_id (N : ℕ) : (id N).assocMatrix = 1 := by
  ext i j
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast c => simp [(Fin.castSucc_ne_last c).symm]
  | cast r =>
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last r]
    | cast c => simp [Matrix.one_apply]

/-- Composition $\phi_1 \circ \phi_2$ of linear fractional maps via matrix multiplication of their
associated matrices. -/
def comp {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) : LinearFractionalMap N :=
  ofAssocMatrix (φ₁.assocMatrix * φ₂.assocMatrix)

/-- Explicit defining formula for `LinearFractionalMap.comp`. -/
theorem comp_def {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) :
    φ₁.comp φ₂ = ofAssocMatrix (φ₁.assocMatrix * φ₂.assocMatrix) := by rfl

@[simp, grind =]
theorem assocMatrix_comp {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) :
    (φ₁.comp φ₂).assocMatrix = φ₁.assocMatrix * φ₂.assocMatrix := by
  rw [comp_def, assocMatrix_ofAssocMatrix]

theorem comp_A {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) (r c : Fin N) :
    (φ₁.comp φ₂).A r c = (φ₁.A * φ₂.A) r c + φ₁.B r * star (φ₂.C c) := by
  rw [comp_def, ofAssocMatrix_A, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Matrix.mul_apply]

theorem comp_B {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) (r : Fin N) :
    (φ₁.comp φ₂).B r = φ₁.A.mulVec φ₂.B r + φ₁.B r * φ₂.D := by
  rw [comp_def, ofAssocMatrix_B, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp [Matrix.mulVec, dotProduct]

theorem comp_C {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) (c : Fin N) :
    (φ₁.comp φ₂).C c = (φ₂.Aᴴ.mulVec φ₁.C) c + star φ₁.D * φ₂.C c := by
  rw [comp_def, ofAssocMatrix_C, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [assocMatrix_apply_last_castSucc, assocMatrix_apply_castSucc_castSucc,
    assocMatrix_apply_last_last, star_add, star_sum, star_mul, star_star, Matrix.mulVec,
    dotProduct, Matrix.conjTranspose_apply, mul_comm]

theorem comp_D {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) :
    (φ₁.comp φ₂).D = (∑ k : Fin N, star (φ₁.C k) * φ₂.B k) + φ₁.D * φ₂.D := by
  rw [comp_def, ofAssocMatrix_D, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp

@[simp, grind =]
theorem comp_id {N : ℕ} (φ : LinearFractionalMap N) : φ.comp (id N) = φ :=
  assocMatrix_injective (by simp)

@[simp, grind =]
theorem id_comp {N : ℕ} (φ : LinearFractionalMap N) : (id N).comp φ = φ :=
  assocMatrix_injective (by simp)

theorem comp_assoc {N : ℕ} (φ₁ φ₂ φ₃ : LinearFractionalMap N) :
    (φ₁.comp φ₂).comp φ₃ = φ₁.comp (φ₂.comp φ₃) :=
  assocMatrix_injective (by simp [Matrix.mul_assoc])

/-- Formal inverse of a linear fractional map via inversion of its associated matrix. -/
def inv {N : ℕ} (φ : LinearFractionalMap N) : LinearFractionalMap N :=
  ofAssocMatrix φ.assocMatrix⁻¹

/-- Explicit defining formula for `LinearFractionalMap.inv`. -/
theorem inv_def {N : ℕ} (φ : LinearFractionalMap N) :
    φ.inv = ofAssocMatrix φ.assocMatrix⁻¹ := by rfl

@[simp, grind =]
theorem assocMatrix_inv {N : ℕ} (φ : LinearFractionalMap N) :
    φ.inv.assocMatrix = φ.assocMatrix⁻¹ := by
  rw [inv_def, assocMatrix_ofAssocMatrix]

theorem inv_comp_self {N : ℕ} {φ : LinearFractionalMap N} (hdet : φ.assocMatrix.det ≠ 0) :
    φ.inv.comp φ = id N :=
  assocMatrix_injective (by
    rw [assocMatrix_comp, assocMatrix_inv, assocMatrix_id,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)])

theorem comp_inv_self {N : ℕ} {φ : LinearFractionalMap N} (hdet : φ.assocMatrix.det ≠ 0) :
    φ.comp φ.inv = id N :=
  assocMatrix_injective (by
    rw [assocMatrix_comp, assocMatrix_inv, assocMatrix_id,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)])

/-! ### Inner-product formula and affine evaluation on $\mathbb{C}^N$ -/

/-- The scalar denominator $\langle z, C \rangle + D = \sum_i \overline{C_i} z_i + D$ of a linear
fractional map at $z \in \mathbb{C}^N$. -/
def denom {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) : ℂ :=
  (∑ i : Fin N, star (φ.C i) * z i) + φ.D

/-- Explicit defining formula for `LinearFractionalMap.denom`. -/
theorem denom_def {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) :
    φ.denom z = (∑ i : Fin N, star (φ.C i) * z i) + φ.D := by rfl

theorem denom_eq_inner {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) :
    φ.denom z = ⟪WithLp.toLp 2 φ.C, WithLp.toLp 2 z⟫_ℂ + φ.D := by
  rw [denom_def, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply]
  change star (φ.C i) * z i = z i * starRingEnd ℂ (φ.C i)
  rw [← Complex.star_def, mul_comm]

/-- Evaluation $\phi(z) = \frac{Az + B}{\langle z, C \rangle + D}$ on $\mathbb{C}^N$ (totalized to
$0$ when the denominator vanishes). -/
def eval {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) : Fin N → ℂ :=
  (φ.denom z)⁻¹ • (φ.A.mulVec z + φ.B)

/-- Explicit defining formula for `LinearFractionalMap.eval`. -/
theorem eval_def {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) :
    φ.eval z = (φ.denom z)⁻¹ • (φ.A.mulVec z + φ.B) := by rfl

@[simp, grind =]
theorem eval_apply {N : ℕ} (φ : LinearFractionalMap N) (z : Fin N → ℂ) (i : Fin N) :
    φ.eval z i = (φ.A.mulVec z i + φ.B i) / φ.denom z := by
  rw [eval_def, Pi.smul_apply, smul_eq_mul, Pi.add_apply, div_eq_inv_mul]

@[simp, grind =]
theorem denom_id (N : ℕ) (z : Fin N → ℂ) : (id N).denom z = 1 := by
  simp [denom_def]

@[simp, grind =]
theorem eval_id (N : ℕ) (z : Fin N → ℂ) : (id N).eval z = z := by
  ext i; simp [eval_apply]

theorem denom_ofAssocMatrix_smul {N : ℕ} (c : ℂ) (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (z : Fin N → ℂ) : (ofAssocMatrix (c • M)).denom z = c * (ofAssocMatrix M).denom z := by
  simp only [denom_def, ofAssocMatrix_C, ofAssocMatrix_D, Matrix.smul_apply, smul_eq_mul,
    star_mul, star_star, mul_assoc, ← Finset.mul_sum]
  ring

theorem eval_ofAssocMatrix_smul {N : ℕ} {c : ℂ} (hc : c ≠ 0)
    (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (z : Fin N → ℂ) :
    (ofAssocMatrix (c • M)).eval z = (ofAssocMatrix M).eval z := by
  ext i
  rw [eval_apply, eval_apply, denom_ofAssocMatrix_smul]
  have hnum : (ofAssocMatrix (c • M)).A.mulVec z i + (ofAssocMatrix (c • M)).B i =
      c * ((ofAssocMatrix M).A.mulVec z i + (ofAssocMatrix M).B i) := by
    simp only [Matrix.mulVec, dotProduct, ofAssocMatrix_A, ofAssocMatrix_B, Matrix.smul_apply,
      smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
  rw [hnum, mul_div_mul_left _ _ hc]

/-- Evaluation of a linear fractional map as a map on `EuclideanSpace ℂ (Fin N)`. -/
def evalEuclidean {N : ℕ} (φ : LinearFractionalMap N) (z : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (φ.eval z.ofLp)

/-- Explicit defining formula for `LinearFractionalMap.evalEuclidean`. -/
theorem evalEuclidean_def {N : ℕ} (φ : LinearFractionalMap N) (z : EuclideanSpace ℂ (Fin N)) :
    φ.evalEuclidean z = WithLp.toLp 2 (φ.eval z.ofLp) := by rfl

@[simp, grind =]
theorem ofLp_evalEuclidean {N : ℕ} (φ : LinearFractionalMap N) (z : EuclideanSpace ℂ (Fin N)) :
    (φ.evalEuclidean z).ofLp = φ.eval z.ofLp := by
  rw [evalEuclidean_def]

/-- Domain condition asserting that $\langle z, C \rangle + D \neq 0$ throughout $S$. -/
def DefinedOn {N : ℕ} (φ : LinearFractionalMap N) (S : Set (EuclideanSpace ℂ (Fin N))) : Prop :=
  ∀ z ∈ S, φ.denom z.ofLp ≠ 0

/-- Explicit defining formula for `LinearFractionalMap.DefinedOn`. -/
theorem definedOn_def {N : ℕ} (φ : LinearFractionalMap N) (S : Set (EuclideanSpace ℂ (Fin N))) :
    φ.DefinedOn S = ∀ z ∈ S, φ.denom z.ofLp ≠ 0 := by rfl

@[grind =]
theorem definedOn_iff {N : ℕ} {φ : LinearFractionalMap N}
    {S : Set (EuclideanSpace ℂ (Fin N))} :
    φ.DefinedOn S ↔ ∀ z ∈ S, φ.denom z.ofLp ≠ 0 := by
  rw [definedOn_def]

end LinearFractionalMap

/-! ### Homogeneous coordinates and the $\mathbb{C}^N \leftrightarrow \mathbb{CP}^N$ map -/

/-- Homogeneous lift $z \mapsto (z_1, \dots, z_N, 1)^T \in \mathbb{C}^{N+1}$ of
$z \in \mathbb{C}^N$. -/
def affineLift {N : ℕ} (z : Fin N → ℂ) : Fin (N + 1) → ℂ :=
  Fin.snoc z 1

/-- Explicit defining formula for `affineLift`. -/
theorem affineLift_def {N : ℕ} (z : Fin N → ℂ) : affineLift z = Fin.snoc z 1 := by rfl

@[simp, grind =]
theorem affineLift_castSucc {N : ℕ} (z : Fin N → ℂ) (i : Fin N) :
    affineLift z i.castSucc = z i := by
  rw [affineLift_def]
  exact Fin.snoc_castSucc (α := fun _ ↦ ℂ) 1 z i

@[simp, grind =]
theorem affineLift_last {N : ℕ} (z : Fin N → ℂ) :
    affineLift z (Fin.last N) = 1 := by
  rw [affineLift_def]
  exact Fin.snoc_last (α := fun _ ↦ ℂ) 1 z

theorem affineLift_ne_zero {N : ℕ} (z : Fin N → ℂ) : affineLift z ≠ 0 := fun h ↦ by
  have h1 := congrFun h (Fin.last N)
  simp at h1

theorem affineLift_injective {N : ℕ} : Function.Injective (affineLift (N := N)) := by
  intro z₁ z₂ h
  ext i
  have hi := congrFun h i.castSucc
  simpa using hi

/-- Canonical affine embedding $\mathbb{C}^N \hookrightarrow \mathbb{CP}^N$ sending $z$ to
$[z_1 : \dots : z_N : 1]$. -/
def embedAffine {N : ℕ} (z : Fin N → ℂ) : ℙ ℂ (Fin (N + 1) → ℂ) :=
  Projectivization.mk ℂ (affineLift z) (affineLift_ne_zero z)

/-- Explicit defining formula for `embedAffine`. -/
theorem embedAffine_def {N : ℕ} (z : Fin N → ℂ) :
    embedAffine z = Projectivization.mk ℂ (affineLift z) (affineLift_ne_zero z) := by rfl

theorem embedAffine_injective {N : ℕ} : Function.Injective (embedAffine (N := N)) := by
  intro z₁ z₂ h
  rw [embedAffine_def, embedAffine_def] at h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp h
  have hlast := congrFun hc (Fin.last N)
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, affineLift_last, mul_one] at hlast
  ext i
  have hi := congrFun hc i.castSucc
  simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, affineLift_castSucc, hlast, one_mul] at hi
  exact hi.symm

/-- Dehomogenization $(v_1, \dots, v_N, v_{N+1}) \mapsto v_{N+1}^{-1} (v_1, \dots, v_N)$
on $\mathbb{C}^{N+1}$ (totalized to $0$ when $v_{N+1} = 0$). -/
def projEval {N : ℕ} (v : Fin (N + 1) → ℂ) : Fin N → ℂ :=
  fun i ↦ v i.castSucc / v (Fin.last N)

/-- Explicit defining formula for `projEval`. -/
theorem projEval_def {N : ℕ} (v : Fin (N + 1) → ℂ) :
    projEval v = fun i ↦ v i.castSucc / v (Fin.last N) := by rfl

@[simp, grind =]
theorem projEval_apply {N : ℕ} (v : Fin (N + 1) → ℂ) (i : Fin N) :
    projEval v i = v i.castSucc / v (Fin.last N) := by rw [projEval_def]

theorem projEval_smul {N : ℕ} {c : ℂ} (hc : c ≠ 0) (v : Fin (N + 1) → ℂ) :
    projEval (c • v) = projEval v := by
  ext i
  simp [projEval_apply, mul_div_mul_left _ _ hc]

@[simp, grind =]
theorem projEval_affineLift {N : ℕ} (z : Fin N → ℂ) : projEval (affineLift z) = z := by
  ext i; simp

theorem mk_eq_embedAffine_iff {N : ℕ} {v : Fin (N + 1) → ℂ} (hv : v ≠ 0) (z : Fin N → ℂ) :
    Projectivization.mk ℂ v hv = embedAffine z ↔ v (Fin.last N) ≠ 0 ∧ projEval v = z := by
  rw [embedAffine_def, Projectivization.mk_eq_mk_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨hlast, hproj⟩ ↦ ?_⟩
  · have hc_last : (c : ℂ) = v (Fin.last N) := by
      simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using congrFun hc (Fin.last N)
    have hvlast : v (Fin.last N) ≠ 0 := hc_last ▸ c.ne_zero
    refine ⟨hvlast, ?_⟩
    ext i
    have hi : (c : ℂ) * z i = v i.castSucc := by
      simpa [Units.smul_def, Pi.smul_apply, smul_eq_mul] using congrFun hc i.castSucc
    rw [projEval_apply, ← hi, ← hc_last, mul_div_cancel_left₀ _ c.ne_zero]
  · refine ⟨Units.mk0 (v (Fin.last N)) hlast, funext fun i ↦ ?_⟩
    induction i using Fin.lastCases with
    | last => simp [Units.smul_def]
    | cast r =>
      have hr : v r.castSucc / v (Fin.last N) = z r := congrFun hproj r
      simp [Units.smul_def, ← hr, mul_div_cancel₀ _ hlast]

namespace LinearFractionalMap

theorem assocMatrix_mulVec_castSucc {N : ℕ} (φ : LinearFractionalMap N)
    (v : Fin (N + 1) → ℂ) (r : Fin N) :
    (φ.assocMatrix.mulVec v) r.castSucc =
      (∑ c : Fin N, φ.A r c * v c.castSucc) + φ.B r * v (Fin.last N) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp

theorem assocMatrix_mulVec_last {N : ℕ} (φ : LinearFractionalMap N)
    (v : Fin (N + 1) → ℂ) :
    (φ.assocMatrix.mulVec v) (Fin.last N) =
      (∑ c : Fin N, star (φ.C c) * v c.castSucc) + φ.D * v (Fin.last N) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  simp

theorem assocMatrix_mulVec_affineLift_castSucc {N : ℕ} (φ : LinearFractionalMap N)
    (z : Fin N → ℂ) (r : Fin N) :
    (φ.assocMatrix.mulVec (affineLift z)) r.castSucc = φ.A.mulVec z r + φ.B r := by
  rw [assocMatrix_mulVec_castSucc]
  simp [Matrix.mulVec, dotProduct]

theorem assocMatrix_mulVec_affineLift_last {N : ℕ} (φ : LinearFractionalMap N)
    (z : Fin N → ℂ) :
    (φ.assocMatrix.mulVec (affineLift z)) (Fin.last N) = φ.denom z := by
  rw [assocMatrix_mulVec_last, denom_def]
  simp

theorem assocMatrix_mulVec_affineLift_eq_smul {N : ℕ} (φ : LinearFractionalMap N)
    {z : Fin N → ℂ} (hz : φ.denom z ≠ 0) :
    φ.assocMatrix.mulVec (affineLift z) = φ.denom z • affineLift (φ.eval z) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [assocMatrix_mulVec_affineLift_last, Pi.smul_apply, smul_eq_mul, affineLift_last, mul_one]
  | cast r =>
    rw [assocMatrix_mulVec_affineLift_castSucc, Pi.smul_apply, smul_eq_mul,
      affineLift_castSucc, eval_apply, mul_div_cancel₀ _ hz]

theorem assocMatrix_mulVec_affineLift_ne_zero {N : ℕ} (φ : LinearFractionalMap N)
    {z : Fin N → ℂ} (hz : φ.denom z ≠ 0) :
    φ.assocMatrix.mulVec (affineLift z) ≠ 0 := by
  rw [assocMatrix_mulVec_affineLift_eq_smul φ hz]
  exact smul_ne_zero hz (affineLift_ne_zero _)

theorem projEval_assocMatrix_mulVec_affineLift {N : ℕ} (φ : LinearFractionalMap N)
    {z : Fin N → ℂ} (hz : φ.denom z ≠ 0) :
    projEval (φ.assocMatrix.mulVec (affineLift z)) = φ.eval z := by
  rw [assocMatrix_mulVec_affineLift_eq_smul φ hz, projEval_smul hz, projEval_affineLift]

theorem embedAffine_eval {N : ℕ} (φ : LinearFractionalMap N) {z : Fin N → ℂ} (hz : φ.denom z ≠ 0)
    (hv : φ.assocMatrix.mulVec (affineLift z) ≠ 0 :=
      φ.assocMatrix_mulVec_affineLift_ne_zero hz) :
    embedAffine (φ.eval z) = Projectivization.mk ℂ (φ.assocMatrix.mulVec (affineLift z)) hv := by
  rw [eq_comm, mk_eq_embedAffine_iff]
  exact ⟨by simpa [assocMatrix_mulVec_affineLift_last] using hz,
    φ.projEval_assocMatrix_mulVec_affineLift hz⟩

/-- Forward projective correspondence: if `u` represents `z` in $\mathbb{CP}^N$ and
$\langle z, C \rangle + D \neq 0$, then $m_\phi u$ represents $\phi(z)$ in $\mathbb{CP}^N$. -/
theorem mk_assocMatrix_mulVec_eq_embedAffine {N : ℕ} (φ : LinearFractionalMap N)
    {u : Fin (N + 1) → ℂ} {hu : u ≠ 0} {z : Fin N → ℂ}
    (huz : Projectivization.mk ℂ u hu = embedAffine z) (hz : φ.denom z ≠ 0)
    (hmu : φ.assocMatrix.mulVec u ≠ 0 := by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp
        (by simpa [embedAffine_def] using huz)
      intro h0
      have hzero : φ.assocMatrix.mulVec (affineLift z) = 0 := by
        have h1 : (c : ℂ) • φ.assocMatrix.mulVec (affineLift z) = 0 := by
          rw [← Matrix.mulVec_smul]; change φ.assocMatrix.mulVec ((c : ℂ) • affineLift z) = 0
          rw [← Units.smul_def, hc, h0]
        exact (smul_eq_zero.mp h1).resolve_left c.ne_zero
      exact φ.assocMatrix_mulVec_affineLift_ne_zero hz hzero) :
    Projectivization.mk ℂ (φ.assocMatrix.mulVec u) hmu = embedAffine (φ.eval z) := by
  rw [embedAffine_def] at huz
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp huz
  have hmul : c • φ.assocMatrix.mulVec (affineLift z) = φ.assocMatrix.mulVec u := by
    rw [Units.smul_def, ← Matrix.mulVec_smul, ← Units.smul_def, hc]
  have hmk : Projectivization.mk ℂ (φ.assocMatrix.mulVec u) hmu =
      Projectivization.mk ℂ (φ.assocMatrix.mulVec (affineLift z))
        (φ.assocMatrix_mulVec_affineLift_ne_zero hz) := by
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨c, hmul⟩
  exact hmk.trans (φ.embedAffine_eval hz).symm

/-- Converse projective correspondence: if `u` represents `z` and $m_\phi u$ represents `w` in
$\mathbb{CP}^N$, then $\langle z, C \rangle + D \neq 0$ and $\phi(z) = w$. -/
theorem denom_ne_zero_and_eval_eq_of_mk_assocMatrix_mulVec {N : ℕ} (φ : LinearFractionalMap N)
    {u : Fin (N + 1) → ℂ} {hu : u ≠ 0} {z w : Fin N → ℂ}
    (huz : Projectivization.mk ℂ u hu = embedAffine z)
    {hmu : φ.assocMatrix.mulVec u ≠ 0}
    (hmw : Projectivization.mk ℂ (φ.assocMatrix.mulVec u) hmu = embedAffine w) :
    φ.denom z ≠ 0 ∧ φ.eval z = w := by
  rw [embedAffine_def] at huz
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp huz
  obtain ⟨hlast, hproj⟩ := (mk_eq_embedAffine_iff hmu w).mp hmw
  have hml : (φ.assocMatrix.mulVec u) (Fin.last N) = (c : ℂ) * φ.denom z := by
    have hsmul : u = (c : ℂ) • affineLift z := by rw [← hc, Units.smul_def]
    rw [hsmul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, assocMatrix_mulVec_affineLift_last]
  have hz : φ.denom z ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hml
    exact hlast hml
  refine ⟨hz, ?_⟩
  have hemb : embedAffine (φ.eval z) = embedAffine w :=
    (φ.mk_assocMatrix_mulVec_eq_embedAffine
      (by simpa [embedAffine_def] using huz) hz hmu).symm.trans hmw
  exact embedAffine_injective hemb

theorem gl_smul_mk_eq_mk_assocMatrix_mulVec {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {u : Fin (N + 1) → ℂ} (hu : u ≠ 0)
    (hmu : φ.assocMatrix.mulVec u ≠ 0 := fun h0 ↦
      hu (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero φ.assocMatrix hdet •
        Projectivization.mk ℂ u hu =
      Projectivization.mk ℂ (φ.assocMatrix.mulVec u) hmu := by
  rw [Projectivization.smul_mk]
  rfl

theorem denom_comp_ne_zero {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) {z : Fin N → ℂ}
    (hz₂ : φ₂.denom z ≠ 0) (hz₁ : φ₁.denom (φ₂.eval z) ≠ 0) :
    (φ₁.comp φ₂).denom z ≠ 0 := by
  have hlast :
      ((φ₁.comp φ₂).assocMatrix.mulVec (affineLift z)) (Fin.last N) =
        φ₂.denom z * φ₁.denom (φ₂.eval z) := by
    rw [assocMatrix_comp, ← Matrix.mulVec_mulVec, φ₂.assocMatrix_mulVec_affineLift_eq_smul hz₂,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, assocMatrix_mulVec_affineLift_last]
  rw [assocMatrix_mulVec_affineLift_last] at hlast
  rw [hlast]
  exact mul_ne_zero hz₂ hz₁

theorem eval_comp {N : ℕ} (φ₁ φ₂ : LinearFractionalMap N) {z : Fin N → ℂ}
    (hz₂ : φ₂.denom z ≠ 0) (hz₁ : φ₁.denom (φ₂.eval z) ≠ 0) :
    (φ₁.comp φ₂).eval z = φ₁.eval (φ₂.eval z) := by
  apply embedAffine_injective
  have h12 : (φ₁.comp φ₂).denom z ≠ 0 := φ₁.denom_comp_ne_zero φ₂ hz₂ hz₁
  rw [LinearFractionalMap.embedAffine_eval (φ₁.comp φ₂) h12]
  have hvec : (φ₁.comp φ₂).assocMatrix.mulVec (affineLift z) =
      φ₂.denom z • φ₁.assocMatrix.mulVec (affineLift (φ₂.eval z)) := by
    rw [assocMatrix_comp, ← Matrix.mulVec_mulVec, φ₂.assocMatrix_mulVec_affineLift_eq_smul hz₂,
      Matrix.mulVec_smul]
  have hmk :
      Projectivization.mk ℂ ((φ₁.comp φ₂).assocMatrix.mulVec (affineLift z))
        ((φ₁.comp φ₂).assocMatrix_mulVec_affineLift_ne_zero h12) =
      Projectivization.mk ℂ (φ₁.assocMatrix.mulVec (affineLift (φ₂.eval z)))
        (φ₁.assocMatrix_mulVec_affineLift_ne_zero hz₁) := by
    rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (φ₂.denom z) hz₂, by rw [Units.smul_def, hvec]; rfl⟩
  exact hmk.trans (φ₁.embedAffine_eval hz₁).symm

theorem denom_inv_eval_ne_zero {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {z : Fin N → ℂ} (hz : φ.denom z ≠ 0) :
    φ.inv.denom (φ.eval z) ≠ 0 := by
  have hmul : φ.inv.assocMatrix.mulVec (affineLift (φ.eval z)) =
      (φ.denom z)⁻¹ • affineLift z := by
    rw [assocMatrix_inv]
    have h1 := congrArg (φ.assocMatrix⁻¹.mulVec) (φ.assocMatrix_mulVec_affineLift_eq_smul hz)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((φ.denom z)⁻¹ • ·) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hz] using h2
  have hlast := congrFun hmul (Fin.last N)
  rw [assocMatrix_mulVec_affineLift_last, Pi.smul_apply, smul_eq_mul, affineLift_last,
    mul_one] at hlast
  rw [hlast]
  exact inv_ne_zero hz

theorem eval_inv_eval {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {z : Fin N → ℂ} (hz : φ.denom z ≠ 0) :
    φ.inv.eval (φ.eval z) = z := by
  rw [← eval_comp φ.inv φ hz (φ.denom_inv_eval_ne_zero hdet hz),
    inv_comp_self hdet, eval_id]

theorem denom_eval_inv_ne_zero {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {w : Fin N → ℂ} (hw : φ.inv.denom w ≠ 0) :
    φ.denom (φ.inv.eval w) ≠ 0 := by
  have hmul : φ.assocMatrix.mulVec (affineLift (φ.inv.eval w)) =
      (φ.inv.denom w)⁻¹ • affineLift w := by
    have h1 := congrArg (φ.assocMatrix.mulVec) (φ.inv.assocMatrix_mulVec_affineLift_eq_smul hw)
    rw [Matrix.mulVec_mulVec, assocMatrix_inv,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec, Matrix.mulVec_smul] at h1
    have h2 := congrArg ((φ.inv.denom w)⁻¹ • ·) h1.symm
    simpa [smul_smul, inv_mul_cancel₀ hw] using h2
  have hlast := congrFun hmul (Fin.last N)
  rw [assocMatrix_mulVec_affineLift_last, Pi.smul_apply, smul_eq_mul, affineLift_last,
    mul_one] at hlast
  rw [hlast]
  exact inv_ne_zero hw

theorem eval_eval_inv {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {w : Fin N → ℂ} (hw : φ.inv.denom w ≠ 0) :
    φ.eval (φ.inv.eval w) = w := by
  rw [← eval_comp φ φ.inv hw (φ.denom_eval_inv_ne_zero hdet hw),
    comp_inv_self hdet, eval_id]

/-- Any linear fractional map with $\det m_\phi \neq 0$ is injective on every domain where its
denominator does not vanish. -/
theorem injOn_of_det_ne_zero {N : ℕ} {φ : LinearFractionalMap N}
    (hdet : φ.assocMatrix.det ≠ 0) {S : Set (EuclideanSpace ℂ (Fin N))}
    (hdef : φ.DefinedOn S) : Set.InjOn φ.evalEuclidean S := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hd₁ : φ.denom z₁.ofLp ≠ 0 := hdef z₁ hz₁
  have hd₂ : φ.denom z₂.ofLp ≠ 0 := hdef z₂ hz₂
  have heval : φ.eval z₁.ofLp = φ.eval z₂.ofLp := congrArg WithLp.ofLp heq
  have hinv : z₁.ofLp = z₂.ofLp := by
    calc
      z₁.ofLp = φ.inv.eval (φ.eval z₁.ofLp) := (φ.eval_inv_eval hdet hd₁).symm
      _ = φ.inv.eval (φ.eval z₂.ofLp) := by rw [heval]
      _ = z₂.ofLp := φ.eval_inv_eval hdet hd₂
  exact WithLp.ofLp_injective 2 hinv

end LinearFractionalMap

end Papers.arxiv_2106_10570
