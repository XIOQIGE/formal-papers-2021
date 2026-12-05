module

/- Source paper attribution (adapted work):
Juan Tolosa, "Length-Preserving Directions and Some Diophantine Equations", arXiv:2106.12019v1
(2021-06-22), https://arxiv.org/abs/2106.12019 (Amer. Math. Monthly 128:2 (2021), 125-139,
DOI: 10.1080/00029890). Original paper copyright © 2021 Juan Tolosa, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the author or licensor is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.InnerProductSpace.CourantFischer
public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Length-Preserving Directions: Core Definitions and General Theory

Core definitions, general linear-algebraic properties, spectral Rayleigh characterization, and
introductory concrete examples for Juan Tolosa,
*"Length-Preserving Directions and Some Diophantine Equations"* (`arXiv:2106.12019v1`, Sections
1 and 2, plus the Gram quadratic form and extreme-eigenvalue characterization in arbitrary
dimension).

## Main declarations

- `Papers.arxiv_2106_12019.intVec`, `Papers.arxiv_2106_12019.ratVec`,
  `Papers.arxiv_2106_12019.exists_intVec_eq_smul_ratVec`: embeddings of `Fin n → ℤ` and
  `Fin n → ℚ` into `EuclideanSpace ℝ (Fin n)` with coordinatewise evaluation, algebraic, and
  common-denominator clearing lemmas.
- `Papers.arxiv_2106_12019.IsNormPreservingVector`,
  `Papers.arxiv_2106_12019.HasNormPreservingVector`,
  `Papers.arxiv_2106_12019.IsNormPreservingLine`,
  `Papers.arxiv_2106_12019.HasNormPreservingLine`,
  `Papers.arxiv_2106_12019.IsIntegerNormPreservingLine`,
  `Papers.arxiv_2106_12019.HasIntegerNormPreservingLine`: predicates for nonzero vectors `v`
  satisfying `‖A v‖ = ‖v‖`, one-dimensional norm-preserving subspaces, and integer solution lines,
  with `_def`/`_iff` APIs, scaling invariance, the Gram inner-product form
  `⟪v, (Aᵀ * A - 1) v⟫ = 0`, and equivalences with nonzero integer and rational solutions.
- `Papers.arxiv_2106_12019.isNormPreservingVector_of_hasEigenvector_one`,
  `Papers.arxiv_2106_12019.isNormPreservingVector_of_hasEigenvector_neg_one`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_of_mem_eigenspace_one`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_of_mem_eigenspace_neg_one`: eigenvectors and
  eigenlines for `±1` are norm-preserving.
- `Papers.arxiv_2106_12019.isNormPreservingVector_of_mem_orthogonalGroup`,
  `Papers.arxiv_2106_12019.isNormPreservingLine_of_mem_orthogonalGroup`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_of_mem_orthogonalGroup`,
  `Papers.arxiv_2106_12019.rot2Matrix`: orthogonal matrices preserve norms on all vectors and
  lines, and 2D rotations `rot2Matrix θ` rotate every nonzero vector by constant angle
  `Real.arccos (Real.cos θ)` and have no invariant lines when `Real.sin θ ≠ 0`.
- `Papers.arxiv_2106_12019.gramEigenvalues`,
  `Papers.arxiv_2106_12019.gramEigenvectorBasis`,
  `Papers.arxiv_2106_12019.norm_sq_toEuclideanLin_eq_inner_gram`,
  `Papers.arxiv_2106_12019.sInf_norm_sq_sphere_eq_min_gramEigenvalue`,
  `Papers.arxiv_2106_12019.sSup_norm_sq_sphere_eq_max_gramEigenvalue`,
  `Papers.arxiv_2106_12019.hasNormPreservingLine_iff_gramEigenvalues_straddle_one`,
  `Papers.arxiv_2106_12019.hasNormPreservingVector_iff_gramEigenvalues_straddle_one`: general
  `n`-dimensional spectral Rayleigh characterization of norm-preserving directions via eigenvalues
  of `Aᵀ * A`.
- `Papers.arxiv_2106_12019.lopezExampleMatrix`, `Papers.arxiv_2106_12019.sec2ExampleMatrix`:
  concrete `2 × 2` examples from Sections 1 and 2, with proofs of their norm-preserving vectors,
  eigenvector / non-eigenvector status, and distinct line-rotation angles.

## Source correspondence

Anchored to `LenghPreservDirsTolosa.tex` (`arXiv:2106.12019v1`):

- Section 1 (lines 86–93): Robert Lopez's example `lopezExampleMatrix`, integer non-eigenvector
  norm-preserving vectors `⟨1, -1⟩` and `⟨17, -19⟩`, and their distinct rotation angles
  (`lopezExampleMatrix`, `isNormPreservingVector_lopezExample_v1`,
  `not_eigenvector_lopezExample_v1`, `isNormPreservingVector_lopezExample_v2`,
  `not_eigenvector_lopezExample_v2`, `cos_angle_lopezExample_v1`, `cos_angle_lopezExample_v2`,
  `lopezExample_normPreserving_different_angles`).
- Section 1–2 (lines 105–108, 118–126, Eq. ``): nontrivial norm-preserving vectors
  and lines (`IsNormPreservingVector`, `IsNormPreservingLine`, `isNormPreservingVector_smul`,
  `isNormPreservingLine_span_singleton_iff`, `hasNormPreservingLine_iff_hasNormPreservingVector`).
- Section 2 (lines 129–130): `±1`-eigenspaces are norm-preserving
  (`isNormPreservingVector_of_hasEigenvector_one`,
  `isNormPreservingVector_of_hasEigenvector_neg_one`,
  `isNormPreservingLine_of_mem_eigenspace_one`,
  `isNormPreservingLine_of_mem_eigenspace_neg_one`).
- Section 2 (lines 135–142): example with eigenvalue `1`, non-eigenvector norm-preserving
  direction `⟨9, 2⟩`, and distinct rotation angles (`sec2ExampleMatrix`,
  `hasEigenvector_sec2Example_v1`, `isNormPreservingVector_sec2Example_v1`,
  `isNormPreservingVector_sec2Example_w`, `not_eigenvector_sec2Example_w`,
  `cos_angle_sec2Example_v1`, `cos_angle_sec2Example_w`,
  `sec2Example_normPreserving_different_angles`).
- Section 2 (lines 144–148): orthogonal matrices and `2 × 2` rotations
  (`isNormPreservingVector_of_mem_orthogonalGroup`,
  `isNormPreservingLine_of_mem_orthogonalGroup`,
  `hasNormPreservingLine_of_mem_orthogonalGroup`, `rot2Matrix`, `rot2Matrix_mem_orthogonalGroup`,
  `isNormPreservingLine_rot2Matrix`, `cos_angle_rot2Matrix`, `angle_rot2Matrix`,
  `not_eigenvector_rot2Matrix`).
- Section 3.1 (lines 168–183, Eq. ``; lines 264–286; Section 4, lines 494–516):
  Gram quadratic form and extreme-eigenvalue straddling criterion in arbitrary dimension
  (`isNormPreservingVector_iff_inner_gram`, `gramEigenvalues`,
  `sInf_norm_sq_sphere_eq_min_gramEigenvalue`, `sSup_norm_sq_sphere_eq_max_gramEigenvalue`,
  `hasNormPreservingLine_iff_gramEigenvalues_straddle_one`).
- Section 3.2 (lines 338–347, footnote): integer solution lines and rational vectors
  (`IsIntegerNormPreservingLine`, `HasIntegerNormPreservingLine`,
  `exists_intVec_eq_smul_ratVec`, `hasIntegerNormPreservingLine_iff_exists_intVec`,
  `hasIntegerNormPreservingLine_iff_exists_ratVec`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2106_12019

open scoped InnerProductSpace Matrix

/-! ### Integer and rational vectors in Euclidean space -/

/-- The canonical embedding of an integer tuple `z : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def intVec {n : ℕ} (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

theorem intVec_def {n : ℕ} (z : Fin n → ℤ) :
    intVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl

@[simp, grind =]
theorem intVec_apply {n : ℕ} (z : Fin n → ℤ) (i : Fin n) :
    intVec z i = (z i : ℝ) := rfl

@[simp]
theorem intVec_zero {n : ℕ} : intVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem intVec_eq_zero_iff {n : ℕ} {z : Fin n → ℤ} : intVec z = 0 ↔ z = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi : intVec z i = (0 : EuclideanSpace ℝ (Fin n)) i := congrArg (fun v ↦ v i) h
  simpa using hi

/-- The integer vector embedding `intVec` is injective. -/
theorem intVec_injective {n : ℕ} : Function.Injective (intVec (n := n)) := by
  intro z₁ z₂ h
  ext i
  have hi : intVec z₁ i = intVec z₂ i := congrArg (fun v ↦ v i) h
  simpa using hi

@[simp]
theorem intVec_inj {n : ℕ} {z₁ z₂ : Fin n → ℤ} : intVec z₁ = intVec z₂ ↔ z₁ = z₂ :=
  intVec_injective.eq_iff

theorem intVec_smul {n : ℕ} (c : ℤ) (z : Fin n → ℤ) :
    intVec (c • z) = (c : ℝ) • intVec z := by
  ext i
  simp

@[simp]
theorem intVec_add {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVec (z₁ + z₂) = intVec z₁ + intVec z₂ := by
  ext i
  simp

@[simp]
theorem intVec_sub {n : ℕ} (z₁ z₂ : Fin n → ℤ) :
    intVec (z₁ - z₂) = intVec z₁ - intVec z₂ := by
  ext i
  simp

@[simp]
theorem intVec_neg {n : ℕ} (z : Fin n → ℤ) : intVec (-z) = -intVec z := by
  ext i
  simp

/-- The canonical embedding of a rational tuple `q : Fin n → ℚ` into
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def ratVec {n : ℕ} (q : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (q i : ℝ))

theorem ratVec_def {n : ℕ} (q : Fin n → ℚ) :
    ratVec q = WithLp.toLp 2 (fun i ↦ (q i : ℝ)) := rfl

@[simp, grind =]
theorem ratVec_apply {n : ℕ} (q : Fin n → ℚ) (i : Fin n) :
    ratVec q i = (q i : ℝ) := rfl

@[simp]
theorem ratVec_zero {n : ℕ} : ratVec (0 : Fin n → ℚ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem ratVec_eq_zero_iff {n : ℕ} {q : Fin n → ℚ} : ratVec q = 0 ↔ q = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi : ratVec q i = (0 : EuclideanSpace ℝ (Fin n)) i := congrArg (fun v ↦ v i) h
  simpa using hi

/-- The rational vector embedding `ratVec` is injective. -/
theorem ratVec_injective {n : ℕ} : Function.Injective (ratVec (n := n)) := by
  intro q₁ q₂ h
  ext i
  have hi : ratVec q₁ i = ratVec q₂ i := congrArg (fun v ↦ v i) h
  simpa using hi

@[simp]
theorem ratVec_inj {n : ℕ} {q₁ q₂ : Fin n → ℚ} : ratVec q₁ = ratVec q₂ ↔ q₁ = q₂ :=
  ratVec_injective.eq_iff

theorem ratVec_smul {n : ℕ} (c : ℚ) (q : Fin n → ℚ) :
    ratVec (c • q) = (c : ℝ) • ratVec q := by
  ext i
  simp

@[simp]
theorem ratVec_add {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVec (q₁ + q₂) = ratVec q₁ + ratVec q₂ := by
  ext i
  simp

@[simp]
theorem ratVec_sub {n : ℕ} (q₁ q₂ : Fin n → ℚ) :
    ratVec (q₁ - q₂) = ratVec q₁ - ratVec q₂ := by
  ext i
  simp

@[simp]
theorem ratVec_neg {n : ℕ} (q : Fin n → ℚ) : ratVec (-q) = -ratVec q := by
  ext i
  simp

@[simp]
theorem ratVec_intCast {n : ℕ} (z : Fin n → ℤ) :
    ratVec (fun i ↦ (z i : ℚ)) = intVec z := by
  ext i
  simp

/-- Clearing denominators of a rational vector `q : Fin n → ℚ` yields a positive natural scale `k`
and an integer vector `z : Fin n → ℤ` with `intVec z = (k : ℝ) • ratVec q`, preserving
nonzeroness. -/
theorem exists_intVec_eq_smul_ratVec {n : ℕ} (q : Fin n → ℚ) :
    ∃ k : ℕ, 0 < k ∧ ∃ z : Fin n → ℤ,
      intVec z = (k : ℝ) • ratVec q ∧ (q ≠ 0 → z ≠ 0) := by
  let k : ℕ := ∏ i : Fin n, (q i).den
  have hk_pos : 0 < k := Finset.prod_pos fun i _ ↦ (q i).pos
  let z : Fin n → ℤ := fun i ↦ ((k / (q i).den : ℕ) : ℤ) * (q i).num
  have hz_eq : intVec z = (k : ℝ) • ratVec q := by
    ext i
    have hdiv : (q i).den ∣ k := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_nz
    have hmul : ((k / (q i).den : ℕ) : ℝ) * ((q i).den : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv
    have hdiv_eq : ((k / (q i).den : ℕ) : ℝ) = (k : ℝ) / ((q i).den : ℝ) :=
      eq_div_of_mul_eq hden_ne hmul
    simp only [intVec_apply, PiLp.smul_apply, smul_eq_mul, ratVec_apply, z, Int.cast_mul,
      Int.cast_natCast]
    rw [Rat.cast_def (q i), hdiv_eq]
    ring
  refine ⟨k, hk_pos, z, hz_eq, fun hq hz ↦ hq ?_⟩
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hsmul : (k : ℝ) • ratVec q = 0 := by
    rw [← hz_eq, hz, intVec_zero]
  exact ratVec_eq_zero_iff.mp ((smul_eq_zero.mp hsmul).resolve_left hkr)

/-! ### Norm-preserving vectors, lines, and integer solution lines -/

/-- A vector `v : EuclideanSpace ℝ (Fin n)` is norm-preserving for `A : Matrix (Fin n) (Fin n) ℝ`
if `v ≠ 0` and `‖A.toEuclideanLin v‖ = ‖v‖`. -/
def IsNormPreservingVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Prop :=
  v ≠ 0 ∧ ‖A.toEuclideanLin v‖ = ‖v‖

theorem isNormPreservingVector_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsNormPreservingVector A v ↔ v ≠ 0 ∧ ‖A.toEuclideanLin v‖ = ‖v‖ :=
  Iff.rfl

@[simp, grind =]
theorem isNormPreservingVector_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsNormPreservingVector A v ↔ v ≠ 0 ∧ ‖A.toEuclideanLin v‖ = ‖v‖ :=
  Iff.rfl

/-- `HasNormPreservingVector A` holds when there exists a nonzero vector whose Euclidean norm is
preserved by `A`. -/
def HasNormPreservingVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ v, IsNormPreservingVector A v

theorem hasNormPreservingVector_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingVector A ↔ ∃ v, IsNormPreservingVector A v :=
  Iff.rfl

@[simp, grind =]
theorem hasNormPreservingVector_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingVector A ↔ ∃ v, IsNormPreservingVector A v :=
  Iff.rfl

/-- A submodule `L` of `EuclideanSpace ℝ (Fin n)` is a norm-preserving line for `A` if `L` is
one-dimensional and `A.toEuclideanLin` preserves the norm of every vector in `L`. -/
def IsNormPreservingLine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  Module.finrank ℝ L = 1 ∧ ∀ v ∈ L, ‖A.toEuclideanLin v‖ = ‖v‖

theorem isNormPreservingLine_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsNormPreservingLine A L ↔ Module.finrank ℝ L = 1 ∧ ∀ v ∈ L, ‖A.toEuclideanLin v‖ = ‖v‖ :=
  Iff.rfl

@[simp, grind =]
theorem isNormPreservingLine_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsNormPreservingLine A L ↔ Module.finrank ℝ L = 1 ∧ ∀ v ∈ L, ‖A.toEuclideanLin v‖ = ‖v‖ :=
  Iff.rfl

/-- `HasNormPreservingLine A` holds when there exists a norm-preserving line for `A`. -/
def HasNormPreservingLine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ L, IsNormPreservingLine A L

theorem hasNormPreservingLine_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingLine A ↔ ∃ L, IsNormPreservingLine A L :=
  Iff.rfl

@[simp, grind =]
theorem hasNormPreservingLine_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingLine A ↔ ∃ L, IsNormPreservingLine A L :=
  Iff.rfl

/-- A submodule `L` is an integer norm-preserving line (integer solution line) for `A` if it is a
norm-preserving line containing `intVec z` for some nonzero integer tuple `z : Fin n → ℤ`. -/
def IsIntegerNormPreservingLine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsNormPreservingLine A L ∧ ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVec z ∈ L

theorem isIntegerNormPreservingLine_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsIntegerNormPreservingLine A L ↔
      IsNormPreservingLine A L ∧ ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVec z ∈ L :=
  Iff.rfl

@[simp, grind =]
theorem isIntegerNormPreservingLine_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    IsIntegerNormPreservingLine A L ↔
      IsNormPreservingLine A L ∧ ∃ z : Fin n → ℤ, z ≠ 0 ∧ intVec z ∈ L :=
  Iff.rfl

/-- `HasIntegerNormPreservingLine A` holds when `A` admits at least one integer norm-preserving
line. -/
def HasIntegerNormPreservingLine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ L, IsIntegerNormPreservingLine A L

theorem hasIntegerNormPreservingLine_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasIntegerNormPreservingLine A ↔ ∃ L, IsIntegerNormPreservingLine A L :=
  Iff.rfl

@[simp, grind =]
theorem hasIntegerNormPreservingLine_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasIntegerNormPreservingLine A ↔ ∃ L, IsIntegerNormPreservingLine A L :=
  Iff.rfl

/-- Nonzero scalar multiples of a norm-preserving vector remain norm-preserving. -/
theorem isNormPreservingVector_smul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsNormPreservingVector A v) {c : ℝ} (hc : c ≠ 0) :
    IsNormPreservingVector A (c • v) := by
  refine ⟨smul_ne_zero hc hv.1, ?_⟩
  rw [map_smul, norm_smul, norm_smul, hv.2]

/-- Scaling by a nonzero real scalar preserves the `IsNormPreservingVector` predicate. -/
theorem isNormPreservingVector_smul_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} {c : ℝ} (hc : c ≠ 0) :
    IsNormPreservingVector A (c • v) ↔ IsNormPreservingVector A v :=
  ⟨fun h ↦ by simpa [hc] using isNormPreservingVector_smul h (inv_ne_zero hc),
    fun h ↦ isNormPreservingVector_smul h hc⟩

/-- The negation of a norm-preserving vector is norm-preserving. -/
theorem isNormPreservingVector_neg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : IsNormPreservingVector A v) :
    IsNormPreservingVector A (-v) := by
  simpa only [neg_one_smul] using isNormPreservingVector_smul hv (neg_ne_zero.mpr one_ne_zero)

/-- A nonzero vector preserves norm under `A` iff it preserves squared norm. -/
theorem isNormPreservingVector_iff_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsNormPreservingVector A v ↔ v ≠ 0 ∧ ‖A.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h ↦ congrArg (· ^ 2) h, fun h ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h⟩

/-- **Gram quadratic form of `A`**: `‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ`.
-/
theorem norm_sq_toEuclideanLin_eq_inner_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 = ⟪v, (Aᵀ * A).toEuclideanLin v⟫_ℝ := by
  have h := Matrix.inner_toEuclideanLin_toEuclideanLin A (1 : Matrix (Fin n) (Fin n) ℝ) v
  simpa [real_inner_self_eq_norm_sq, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Norm preservation in terms of the Gram operator `Aᵀ * A - 1`: `v` is norm-preserving for `A`
iff `v ≠ 0` and `⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = 0`. -/
theorem isNormPreservingVector_iff_inner_gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsNormPreservingVector A v ↔ v ≠ 0 ∧ ⟪v, (Aᵀ * A - 1).toEuclideanLin v⟫_ℝ = 0 := by
  rw [isNormPreservingVector_iff_norm_sq]
  refine and_congr_right fun _ ↦ ?_
  rw [norm_sq_toEuclideanLin_eq_inner_gram, map_sub, LinearMap.sub_apply, inner_sub_right,
    Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq, sub_eq_zero]

/-- The line spanned by `v` is norm-preserving for `A` iff `v` is a norm-preserving vector. -/
theorem isNormPreservingLine_span_singleton_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    IsNormPreservingLine A (ℝ ∙ v) ↔ IsNormPreservingVector A v := by
  constructor
  · rintro ⟨hdim, hnorm⟩
    have hv0 : v ≠ 0 := by
      rintro rfl
      rw [Submodule.span_zero_singleton, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    exact ⟨hv0, hnorm v (Submodule.mem_span_singleton_self v)⟩
  · rintro ⟨hv0, hnorm⟩
    refine ⟨finrank_span_singleton hv0, fun w hw ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, norm_smul, norm_smul, hnorm]

/-- A norm-preserving line is spanned by any of its nonzero elements. -/
theorem IsNormPreservingLine.eq_span_of_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : IsNormPreservingLine A L)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ L) (hv0 : v ≠ 0) :
    L = ℝ ∙ v :=
  eq_span_singleton_of_mem_of_finrank_eq_one hL.1 hv hv0

/-- `A` has a norm-preserving line iff it has a norm-preserving vector. -/
theorem hasNormPreservingLine_iff_hasNormPreservingVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingLine A ↔ HasNormPreservingVector A := by
  constructor
  · rintro ⟨L, hL⟩
    have hbot : L ≠ ⊥ := by
      intro h
      have hdim := hL.1
      rw [h, finrank_bot] at hdim
      exact one_ne_zero hdim.symm
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact ⟨v, hv0, hL.2 v hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨ℝ ∙ v, (isNormPreservingLine_span_singleton_iff A v).mpr hv⟩

/-- The span of `intVec z` is an integer norm-preserving line for `A` iff `z ≠ 0` and
`‖A.toEuclideanLin (intVec z)‖ = ‖intVec z‖`. -/
theorem isIntegerNormPreservingLine_span_intVec_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → ℤ) :
    IsIntegerNormPreservingLine A (ℝ ∙ intVec z) ↔
      z ≠ 0 ∧ ‖A.toEuclideanLin (intVec z)‖ = ‖intVec z‖ := by
  rw [isIntegerNormPreservingLine_iff, isNormPreservingLine_span_singleton_iff,
    isNormPreservingVector_iff, ne_eq, intVec_eq_zero_iff, ← ne_eq]
  constructor
  · rintro ⟨h, -⟩
    exact h
  · intro h
    exact ⟨h, z, h.1, Submodule.mem_span_singleton_self _⟩

/-- `A` has an integer norm-preserving line iff there exists a nonzero integer vector `z` with
`‖A.toEuclideanLin (intVec z)‖ = ‖intVec z‖`. -/
theorem hasIntegerNormPreservingLine_iff_exists_intVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasIntegerNormPreservingLine A ↔
      ∃ z : Fin n → ℤ, z ≠ 0 ∧ ‖A.toEuclideanLin (intVec z)‖ = ‖intVec z‖ := by
  constructor
  · rintro ⟨L, hL, z, hz, hzL⟩
    exact ⟨z, hz, hL.2 _ hzL⟩
  · rintro ⟨z, hz, hnorm⟩
    exact ⟨ℝ ∙ intVec z, (isIntegerNormPreservingLine_span_intVec_iff A z).mpr ⟨hz, hnorm⟩⟩

/-- `A` has an integer norm-preserving line iff there exists a nonzero rational vector `q` with
`‖A.toEuclideanLin (ratVec q)‖ = ‖ratVec q‖`. -/
theorem hasIntegerNormPreservingLine_iff_exists_ratVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasIntegerNormPreservingLine A ↔
      ∃ q : Fin n → ℚ, q ≠ 0 ∧ ‖A.toEuclideanLin (ratVec q)‖ = ‖ratVec q‖ := by
  rw [hasIntegerNormPreservingLine_iff_exists_intVec]
  constructor
  · rintro ⟨z, hz, hnorm⟩
    refine ⟨fun i ↦ (z i : ℚ), fun hq ↦ hz (funext fun i ↦ ?_), by simpa using hnorm⟩
    have hi : (z i : ℚ) = 0 := congrFun hq i
    exact Int.cast_eq_zero.mp hi
  · rintro ⟨q, hq, hnorm⟩
    obtain ⟨_, -, z, hz_eq, hz_ne⟩ := exists_intVec_eq_smul_ratVec q
    refine ⟨z, hz_ne hq, ?_⟩
    rw [hz_eq, map_smul, norm_smul, norm_smul, hnorm]

/-! ### Eigenlines for `±1` and orthogonal matrices -/

/-- Any eigenvector of `A.toEuclideanLin` with eigenvalue `1` is norm-preserving. -/
theorem isNormPreservingVector_of_hasEigenvector_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : Module.End.HasEigenvector A.toEuclideanLin 1 v) :
    IsNormPreservingVector A v :=
  ⟨hv.2, by rw [hv.apply_eq_smul, one_smul]⟩

/-- Any eigenvector of `A.toEuclideanLin` with eigenvalue `-1` is norm-preserving. -/
theorem isNormPreservingVector_of_hasEigenvector_neg_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : Module.End.HasEigenvector A.toEuclideanLin (-1) v) :
    IsNormPreservingVector A v :=
  ⟨hv.2, by rw [hv.apply_eq_smul, neg_one_smul, norm_neg]⟩

/-- Any one-dimensional subspace contained in the `1`-eigenspace of `A.toEuclideanLin` is a
norm-preserving line. -/
theorem isNormPreservingLine_of_le_eigenspace_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = 1)
    (hsub : L ≤ Module.End.eigenspace A.toEuclideanLin 1) : IsNormPreservingLine A L :=
  ⟨hL, fun v hv ↦ by rw [Module.End.mem_eigenspace_iff.mp (hsub hv), one_smul]⟩

/-- Any one-dimensional subspace contained in the `(-1)`-eigenspace of `A.toEuclideanLin` is a
norm-preserving line. -/
theorem isNormPreservingLine_of_le_eigenspace_neg_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))} (hL : Module.finrank ℝ L = 1)
    (hsub : L ≤ Module.End.eigenspace A.toEuclideanLin (-1)) : IsNormPreservingLine A L :=
  ⟨hL, fun v hv ↦ by rw [Module.End.mem_eigenspace_iff.mp (hsub hv), neg_one_smul, norm_neg]⟩

/-- A nonzero vector in the `1`-eigenspace of `A.toEuclideanLin` spans a norm-preserving line. -/
theorem isNormPreservingLine_of_mem_eigenspace_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Module.End.eigenspace A.toEuclideanLin 1)
    (hv₀ : v ≠ 0) : IsNormPreservingLine A (ℝ ∙ v) :=
  isNormPreservingLine_of_le_eigenspace_one (finrank_span_singleton hv₀)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))

/-- A nonzero vector in the `(-1)`-eigenspace of `A.toEuclideanLin` spans a norm-preserving
line. -/
theorem isNormPreservingLine_of_mem_eigenspace_neg_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ Module.End.eigenspace A.toEuclideanLin (-1))
    (hv₀ : v ≠ 0) : IsNormPreservingLine A (ℝ ∙ v) :=
  isNormPreservingLine_of_le_eigenspace_neg_one (finrank_span_singleton hv₀)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))

private lemma norm_toEuclideanLin_of_mem_orthogonalGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ = ‖v‖ := by
  have hAtA : Aᵀ * A = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hA
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_toEuclideanLin_eq_inner_gram, hAtA, Matrix.toLpLin_one, LinearMap.id_apply,
    real_inner_self_eq_norm_sq]

/-- An orthogonal matrix preserves the norm of every nonzero vector. -/
theorem isNormPreservingVector_of_mem_orthogonalGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    IsNormPreservingVector A v :=
  ⟨hv, norm_toEuclideanLin_of_mem_orthogonalGroup hA v⟩

/-- For an orthogonal matrix, every one-dimensional subspace is norm-preserving. -/
theorem isNormPreservingLine_of_mem_orthogonalGroup {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {L : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hL : Module.finrank ℝ L = 1) : IsNormPreservingLine A L :=
  ⟨hL, fun v _ ↦ norm_toEuclideanLin_of_mem_orthogonalGroup hA v⟩

/-- In positive dimension, every orthogonal matrix has a norm-preserving line. -/
theorem hasNormPreservingLine_of_mem_orthogonalGroup {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    HasNormPreservingLine A := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h0 : e₀ 0 = (0 : EuclideanSpace ℝ (Fin n)) 0 := congrArg (fun v ↦ v 0) h
    simp [e₀] at h0
  exact (hasNormPreservingLine_iff_hasNormPreservingVector A).mpr
    ⟨e₀, isNormPreservingVector_of_mem_orthogonalGroup hA he₀⟩

/-- The `2 × 2` counterclockwise rotation matrix by angle `θ`. -/
@[expose] noncomputable def rot2Matrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem rot2Matrix_def (θ : ℝ) :
    rot2Matrix θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

@[simp, grind =]
theorem rot2Matrix_zero_zero (θ : ℝ) : rot2Matrix θ 0 0 = Real.cos θ := rfl

@[simp, grind =]
theorem rot2Matrix_zero_one (θ : ℝ) : rot2Matrix θ 0 1 = -Real.sin θ := rfl

@[simp, grind =]
theorem rot2Matrix_one_zero (θ : ℝ) : rot2Matrix θ 1 0 = Real.sin θ := rfl

@[simp, grind =]
theorem rot2Matrix_one_one (θ : ℝ) : rot2Matrix θ 1 1 = Real.cos θ := rfl

private lemma toEuclideanLin_rot2Matrix_apply (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    (rot2Matrix θ).toEuclideanLin v =
      WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
        Real.sin θ * v 0 + Real.cos θ * v 1] := by
  ext i
  fin_cases i
  · simp [rot2Matrix, Matrix.toLpLin_apply, Fin.sum_univ_two, dotProduct]
    ring
  · simp [rot2Matrix, Matrix.toLpLin_apply, Fin.sum_univ_two, dotProduct]

/-- Every `2 × 2` rotation matrix `rot2Matrix θ` lies in the orthogonal group `O(2)`. -/
theorem rot2Matrix_mem_orthogonalGroup (θ : ℝ) :
    rot2Matrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot2Matrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [pow_two] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa [pow_two] using Real.sin_sq_add_cos_sq θ

/-- For a `2 × 2` rotation matrix `rot2Matrix θ`, every line through the origin is
norm-preserving. -/
theorem isNormPreservingLine_rot2Matrix (θ : ℝ)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 1) :
    IsNormPreservingLine (rot2Matrix θ) L :=
  isNormPreservingLine_of_mem_orthogonalGroup (rot2Matrix_mem_orthogonalGroup θ) hL

/-- The cosine of the angle between any nonzero vector `v` and `(rot2Matrix θ).toEuclideanLin v`
is the constant `Real.cos θ`. -/
theorem cos_angle_rot2Matrix (θ : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ⟪v, (rot2Matrix θ).toEuclideanLin v⟫_ℝ /
        (‖v‖ * ‖(rot2Matrix θ).toEuclideanLin v‖) =
      Real.cos θ := by
  have hnorm : ‖(rot2Matrix θ).toEuclideanLin v‖ = ‖v‖ :=
    norm_toEuclideanLin_of_mem_orthogonalGroup (rot2Matrix_mem_orthogonalGroup θ) v
  have hv_sq_ne : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hinner : ⟪v, (rot2Matrix θ).toEuclideanLin v⟫_ℝ = Real.cos θ * ‖v‖ ^ 2 := by
    rw [toEuclideanLin_rot2Matrix_apply, PiLp.inner_apply, Fin.sum_univ_two,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      conj_trivial]
    ring
  rw [hnorm, hinner, ← sq, mul_div_cancel_right₀ _ hv_sq_ne]

/-- Every nonzero vector `v : EuclideanSpace ℝ (Fin 2)` is rotated by the same unoriented angle
`Real.arccos (Real.cos θ)` under `rot2Matrix θ`. -/
theorem angle_rot2Matrix (θ : ℝ) {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    InnerProductGeometry.angle v ((rot2Matrix θ).toEuclideanLin v) = Real.arccos (Real.cos θ) := by
  unfold InnerProductGeometry.angle
  rw [cos_angle_rot2Matrix θ hv]

/-- Whenever `Real.sin θ ≠ 0`, `rot2Matrix θ` has no eigenvectors (hence no invariant lines). -/
theorem not_eigenvector_rot2Matrix {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    ∀ (v : EuclideanSpace ℝ (Fin 2)), v ≠ 0 → ∀ μ : ℝ,
      (rot2Matrix θ).toEuclideanLin v ≠ μ • v := by
  intro v hv μ h
  rw [toEuclideanLin_rot2Matrix_apply] at h
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
  simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro hsum
    apply hv
    ext i
    fin_cases i
    · have : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact sq_eq_zero_iff.mp this
    · have : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      exact sq_eq_zero_iff.mp this
  have hkill : Real.sin θ * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
    calc
      Real.sin θ * (v 0 ^ 2 + v 1 ^ 2)
        = v 0 * (Real.sin θ * v 0 + Real.cos θ * v 1 - μ * v 1) -
            v 1 * (Real.cos θ * v 0 - Real.sin θ * v 1 - μ * v 0) := by ring
      _ = 0 := by rw [h0, h1]; ring
  exact (mul_ne_zero hsin hv_sq) hkill

/-! ### General `n`-dimensional Gram spectral and Rayleigh characterization -/

/-- The eigenvalues of the Gram matrix `Aᵀ * A` in decreasing order. -/
@[expose] noncomputable def gramEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → ℝ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self A))).eigenvalues
    finrank_euclideanSpace_fin

theorem gramEigenvalues_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    gramEigenvalues A =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self A))).eigenvalues
        finrank_euclideanSpace_fin := rfl

/-- An orthonormal eigenbasis of `EuclideanSpace ℝ (Fin n)` for `Aᵀ * A` corresponding to
`gramEigenvalues A`. -/
@[expose] noncomputable def gramEigenvectorBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self A))).eigenvectorBasis
    finrank_euclideanSpace_fin

theorem gramEigenvectorBasis_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    gramEigenvectorBasis A =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr
        (Matrix.isHermitian_iff_isSymm.mpr (Matrix.isSymm_transpose_mul_self A))).eigenvectorBasis
        finrank_euclideanSpace_fin := rfl

/-- The eigenvalues of `Aᵀ * A` are sorted in decreasing order. -/
theorem gramEigenvalues_antitone {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Antitone (gramEigenvalues A) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ finrank_euclideanSpace_fin

/-- Applying `(Aᵀ * A).toEuclideanLin` to the `i`-th Gram eigenbasis vector scales it by
`gramEigenvalues A i`. -/
theorem toEuclideanLin_gram_apply_gramEigenvectorBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    (Aᵀ * A).toEuclideanLin (gramEigenvectorBasis A i) =
      gramEigenvalues A i • gramEigenvectorBasis A i :=
  LinearMap.IsSymmetric.apply_eigenvectorBasis _ finrank_euclideanSpace_fin i

/-- The squared Euclidean norm of `A` applied to the `i`-th Gram eigenbasis vector equals
`gramEigenvalues A i`. -/
theorem norm_sq_toEuclideanLin_gramEigenvectorBasis {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) :
    ‖A.toEuclideanLin (gramEigenvectorBasis A i)‖ ^ 2 = gramEigenvalues A i := by
  rw [norm_sq_toEuclideanLin_eq_inner_gram, toEuclideanLin_gram_apply_gramEigenvectorBasis,
    inner_smul_right, real_inner_self_eq_norm_sq, (gramEigenvectorBasis A).orthonormal.1 i,
    one_pow, mul_one]

/-- Every eigenvalue of `Aᵀ * A` is nonnegative. -/
theorem gramEigenvalues_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ gramEigenvalues A i := by
  rw [← norm_sq_toEuclideanLin_gramEigenvectorBasis A i]
  exact sq_nonneg _

/-- Diagonal expansion of `‖A.toEuclideanLin v‖ ^ 2` in the orthonormal eigenbasis of `Aᵀ * A`. -/
theorem norm_sq_toEuclideanLin_eq_sum_gramEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 =
      ∑ i : Fin n, gramEigenvalues A i * ‖(gramEigenvectorBasis A).repr v i‖ ^ 2 := by
  have h := (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr
      (Matrix.isSymm_transpose_mul_self A))).re_inner_apply_self_eq_sum_eigenvalues_mul_sq
    finrank_euclideanSpace_fin v
  rw [RCLike.re_to_real] at h
  rw [norm_sq_toEuclideanLin_eq_inner_gram, real_inner_comm]
  exact h

private lemma sum_sq_norm_gramEigenvectorBasis_repr {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, ‖(gramEigenvectorBasis A).repr v i‖ ^ 2 = ‖v‖ ^ 2 := by
  simp_rw [(gramEigenvectorBasis A).repr_apply_apply]
  exact (gramEigenvectorBasis A).sum_sq_norm_inner_right v

/-- On the unit sphere `‖v‖ = 1`, `‖A v‖ ^ 2` is bounded below by the smallest eigenvalue of
`Aᵀ * A`. -/
theorem min_gramEigenvalue_le_norm_sq_of_norm_eq_one {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    gramEigenvalues A ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ≤ ‖A.toEuclideanLin v‖ ^ 2 := by
  let m : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  rw [norm_sq_toEuclideanLin_eq_sum_gramEigenvalues]
  have hsum : gramEigenvalues A m =
      ∑ i : Fin n, gramEigenvalues A m * ‖(gramEigenvectorBasis A).repr v i‖ ^ 2 := by
    rw [← Finset.mul_sum, sum_sq_norm_gramEigenvectorBasis_repr, hv, one_pow, mul_one]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine mul_le_mul_of_nonneg_right (gramEigenvalues_antitone A ?_) (sq_nonneg _)
  change (i : ℕ) ≤ n - 1
  have hi := i.2
  omega

/-- On the unit sphere `‖v‖ = 1`, `‖A v‖ ^ 2` is bounded above by the largest eigenvalue of
`Aᵀ * A`. -/
theorem norm_sq_le_max_gramEigenvalue_of_norm_eq_one {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ gramEigenvalues A 0 := by
  rw [norm_sq_toEuclideanLin_eq_sum_gramEigenvalues]
  have hsum : gramEigenvalues A 0 =
      ∑ i : Fin n, gramEigenvalues A 0 * ‖(gramEigenvectorBasis A).repr v i‖ ^ 2 := by
    rw [← Finset.mul_sum, sum_sq_norm_gramEigenvectorBasis_repr, hv, one_pow, mul_one]
  rw [hsum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (gramEigenvalues_antitone A (Fin.zero_le i)) (sq_nonneg _)

/-- The infimum of `‖A v‖ ^ 2` over the unit sphere equals the smallest eigenvalue of `Aᵀ * A`. -/
theorem sInf_norm_sq_sphere_eq_min_gramEigenvalue {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    sInf ((fun v : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin v‖ ^ 2) '' Metric.sphere 0 1) =
      gramEigenvalues A ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ := by
  let m : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  let u := gramEigenvectorBasis A m
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (gramEigenvectorBasis A).orthonormal.1 m
  have hu_val : ‖A.toEuclideanLin u‖ ^ 2 = gramEigenvalues A m :=
    norm_sq_toEuclideanLin_gramEigenvectorBasis A m
  have hmem : gramEigenvalues A m ∈
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin v‖ ^ 2) '' Metric.sphere 0 1 :=
    ⟨u, hu_sphere, hu_val⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ hmem
    rintro _ ⟨v, _, rfl⟩
    exact sq_nonneg _
  · refine le_csInf ⟨gramEigenvalues A m, hmem⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact min_gramEigenvalue_le_norm_sq_of_norm_eq_one A (mem_sphere_zero_iff_norm.mp hv)

/-- The supremum of `‖A v‖ ^ 2` over the unit sphere equals the largest eigenvalue of `Aᵀ * A`. -/
theorem sSup_norm_sq_sphere_eq_max_gramEigenvalue {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    sSup ((fun v : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin v‖ ^ 2) '' Metric.sphere 0 1) =
      gramEigenvalues A 0 := by
  let w := gramEigenvectorBasis A 0
  have hw_sphere : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact (gramEigenvectorBasis A).orthonormal.1 0
  have hw_val : ‖A.toEuclideanLin w‖ ^ 2 = gramEigenvalues A 0 :=
    norm_sq_toEuclideanLin_gramEigenvectorBasis A 0
  have hmem : gramEigenvalues A 0 ∈
      (fun v : EuclideanSpace ℝ (Fin n) ↦ ‖A.toEuclideanLin v‖ ^ 2) '' Metric.sphere 0 1 :=
    ⟨w, hw_sphere, hw_val⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨gramEigenvalues A 0, hmem⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact norm_sq_le_max_gramEigenvalue_of_norm_eq_one A (mem_sphere_zero_iff_norm.mp hv)
  · refine le_csSup ⟨gramEigenvalues A 0, ?_⟩ hmem
    rintro _ ⟨v, hv, rfl⟩
    exact norm_sq_le_max_gramEigenvalue_of_norm_eq_one A (mem_sphere_zero_iff_norm.mp hv)

/-- **Rayleigh straddling criterion (vector form)**: in dimension `n ≥ 1`, `A` has a
norm-preserving vector iff the smallest and largest eigenvalues of `Aᵀ * A` straddle `1`. -/
theorem hasNormPreservingVector_iff_gramEigenvalues_straddle_one {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingVector A ↔
      gramEigenvalues A ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ≤ 1 ∧
        1 ≤ gramEigenvalues A 0 := by
  let m : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩
  constructor
  · rintro ⟨v, hv0, hnorm⟩
    have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ hvnorm]
    have hAu : ‖A.toEuclideanLin u‖ ^ 2 = 1 := by
      rw [map_smul, norm_smul, hnorm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ hvnorm, one_pow]
    refine ⟨?_, ?_⟩
    · simpa only [hAu] using min_gramEigenvalue_le_norm_sq_of_norm_eq_one A hu
    · simpa only [hAu] using norm_sq_le_max_gramEigenvalue_of_norm_eq_one A hu
  · rintro ⟨hmin, hmax⟩
    let b := gramEigenvectorBasis A
    by_cases heq : gramEigenvalues A m = gramEigenvalues A 0
    · have h0_eq : gramEigenvalues A 0 = 1 := le_antisymm (heq ▸ hmin) hmax
      refine ⟨b 0, b.orthonormal.ne_zero 0, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
      rw [norm_sq_toEuclideanLin_gramEigenvectorBasis A 0, h0_eq, b.orthonormal.1 0, one_pow]
    · have hm0 : m ≠ 0 := fun h ↦ heq (congrArg (gramEigenvalues A) h)
      let α : ℝ := Real.sqrt (gramEigenvalues A 0 - 1)
      let β : ℝ := Real.sqrt (1 - gramEigenvalues A m)
      let v : EuclideanSpace ℝ (Fin n) := α • b m + β • b 0
      have hα_sq : α ^ 2 = gramEigenvalues A 0 - 1 := Real.sq_sqrt (sub_nonneg.mpr hmax)
      have hβ_sq : β ^ 2 = 1 - gramEigenvalues A m := Real.sq_sqrt (sub_nonneg.mpr hmin)
      have hortho : ⟪b m, b 0⟫_ℝ = 0 := b.orthonormal.2 hm0
      have hortho' : ⟪b 0, b m⟫_ℝ = 0 := b.orthonormal.2 hm0.symm
      have hbm : ⟪b m, b m⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 m, one_pow]
      have hb0 : ⟪b 0, b 0⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 0, one_pow]
      have hv_sq : ‖v‖ ^ 2 = gramEigenvalues A 0 - gramEigenvalues A m := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, hortho, hortho', hbm, hb0, mul_zero, mul_one, zero_add]
        nlinarith [hα_sq, hβ_sq]
      have hv0 : v ≠ 0 := by
        intro hvz
        have hdiff : gramEigenvalues A 0 - gramEigenvalues A m = 0 := by
          rw [← hv_sq, hvz, norm_zero, sq, mul_zero]
        exact heq (sub_eq_zero.mp hdiff).symm
      have hAv_sq : ‖A.toEuclideanLin v‖ ^ 2 = gramEigenvalues A 0 - gramEigenvalues A m := by
        rw [norm_sq_toEuclideanLin_eq_inner_gram]
        have hGm : (Aᵀ * A).toEuclideanLin (b m) = gramEigenvalues A m • b m :=
          toEuclideanLin_gram_apply_gramEigenvectorBasis A m
        have hG0 : (Aᵀ * A).toEuclideanLin (b 0) = gramEigenvalues A 0 • b 0 :=
          toEuclideanLin_gram_apply_gramEigenvectorBasis A 0
        simp only [v, map_add, map_smul, hGm, hG0, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial, hortho, hortho', hbm, hb0,
          mul_zero, mul_one, zero_add]
        nlinarith [hα_sq, hβ_sq]
      exact ⟨v, hv0, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hAv_sq.trans hv_sq.symm)⟩

/-- **Rayleigh straddling criterion (line form)**: in dimension `n ≥ 1`, `A` has a norm-preserving
line iff `λ_{n - 1}(Aᵀ * A) ≤ 1 ≤ λ_0(Aᵀ * A)`. -/
theorem hasNormPreservingLine_iff_gramEigenvalues_straddle_one {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    HasNormPreservingLine A ↔
      gramEigenvalues A ⟨n - 1, Nat.sub_lt (NeZero.pos n) one_pos⟩ ≤ 1 ∧
        1 ≤ gramEigenvalues A 0 :=
  (hasNormPreservingLine_iff_hasNormPreservingVector A).trans
    (hasNormPreservingVector_iff_gramEigenvalues_straddle_one A)

/-! ### Section 1 and Section 2 concrete examples -/

private lemma intVec_fin2_eq (a b : ℤ) :
    intVec ![a, b] = WithLp.toLp 2 ![(a : ℝ), (b : ℝ)] := by
  ext i
  fin_cases i <;> simp

private lemma intVec_fin2_ne_zero_of_left {a b : ℤ} (ha : a ≠ 0) :
    intVec ![a, b] ≠ 0 := by
  intro h
  have h0 : intVec ![a, b] 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 := congrArg (fun v ↦ v 0) h
  simp only [intVec_apply, Matrix.cons_val_zero, PiLp.zero_apply, Int.cast_eq_zero] at h0
  exact ha h0

/-- Robert Lopez's `2 × 2` example matrix `[[4, 3], [-2, -3]]`. -/
@[expose] def lopezExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![4, 3], ![-2, -3]]

theorem lopezExampleMatrix_def :
    lopezExampleMatrix = Matrix.of ![![4, 3], ![-2, -3]] := rfl

private lemma toEuclideanLin_lopezExampleMatrix_apply (x y : ℝ) :
    lopezExampleMatrix.toEuclideanLin (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![4 * x + 3 * y, -2 * x - 3 * y] := by
  ext i
  fin_cases i <;> (simp [lopezExampleMatrix, Matrix.toLpLin_apply]; ring)

/-- The integer vector `⟨1, -1⟩` is norm-preserving for `lopezExampleMatrix`. -/
theorem isNormPreservingVector_lopezExample_v1 :
    IsNormPreservingVector lopezExampleMatrix (intVec ![1, -1]) := by
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr
    ⟨intVec_fin2_ne_zero_of_left one_ne_zero, ?_⟩
  rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Int.cast_one, Int.cast_neg,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `⟨1, -1⟩` is not an eigenvector of `lopezExampleMatrix`. -/
theorem not_eigenvector_lopezExample_v1 :
    ∀ μ : ℝ, lopezExampleMatrix.toEuclideanLin (intVec ![1, -1]) ≠ μ • intVec ![1, -1] := by
  intro μ h
  rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp at h0 h1
  linarith

/-- The integer vector `⟨17, -19⟩` is norm-preserving for `lopezExampleMatrix`. -/
theorem isNormPreservingVector_lopezExample_v2 :
    IsNormPreservingVector lopezExampleMatrix (intVec ![17, -19]) := by
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr
    ⟨intVec_fin2_ne_zero_of_left (by decide), ?_⟩
  rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Int.cast_ofNat, Int.cast_neg,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `⟨17, -19⟩` is not an eigenvector of `lopezExampleMatrix`. -/
theorem not_eigenvector_lopezExample_v2 :
    ∀ μ : ℝ, lopezExampleMatrix.toEuclideanLin (intVec ![17, -19]) ≠ μ • intVec ![17, -19] := by
  intro μ h
  rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp at h0 h1
  linarith

/-- Normalized inner product of `v₁ = ⟨1, -1⟩` with `lopezExampleMatrix v₁` equals `0`
(orthogonal rotation by `π / 2`). -/
theorem cos_angle_lopezExample_v1 :
    ⟪intVec ![1, -1], lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])⟫_ℝ /
        ‖intVec ![1, -1]‖ ^ 2 =
      0 := by
  have hinner :
      ⟪intVec ![1, -1], lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])⟫_ℝ = 0 := by
    rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
      RCLike.inner_apply, conj_trivial]
    norm_num
  rw [hinner, zero_div]

/-- `lopezExampleMatrix` rotates `v₁ = ⟨1, -1⟩` by `π / 2`. -/
theorem angle_lopezExample_v1 :
    InnerProductGeometry.angle (intVec ![1, -1])
        (lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])) =
      Real.pi / 2 := by
  refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ?_
  rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
    RCLike.inner_apply, conj_trivial]
  norm_num

/-- Normalized inner product of `v₂ = ⟨17, -19⟩` with `lopezExampleMatrix v₂` equals `-5 / 13`. -/
theorem cos_angle_lopezExample_v2 :
    ⟪intVec ![17, -19], lopezExampleMatrix.toEuclideanLin (intVec ![17, -19])⟫_ℝ /
        ‖intVec ![17, -19]‖ ^ 2 =
      -5 / 13 := by
  have hinner :
      ⟪intVec ![17, -19], lopezExampleMatrix.toEuclideanLin (intVec ![17, -19])⟫_ℝ = -250 := by
    rw [intVec_fin2_eq, toEuclideanLin_lopezExampleMatrix_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat,
      Int.cast_neg, RCLike.inner_apply, conj_trivial]
    norm_num
  have hnorm : ‖intVec ![17, -19]‖ ^ 2 = 650 := by
    rw [intVec_fin2_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat,
      Int.cast_neg]
    norm_num
  rw [hinner, hnorm]
  norm_num

/-- The two norm-preserving lines `⟨1, -1⟩` and `⟨17, -19⟩` of `lopezExampleMatrix` are rotated by
strictly different angles (both `|cos|` and unoriented `InnerProductGeometry.angle` differ). -/
theorem lopezExample_normPreserving_different_angles :
    |⟪intVec ![1, -1], lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])⟫_ℝ| /
          ‖intVec ![1, -1]‖ ^ 2 ≠
        |⟪intVec ![17, -19], lopezExampleMatrix.toEuclideanLin (intVec ![17, -19])⟫_ℝ| /
          ‖intVec ![17, -19]‖ ^ 2 ∧
      InnerProductGeometry.angle (intVec ![1, -1])
          (lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])) ≠
        InnerProductGeometry.angle (intVec ![17, -19])
          (lopezExampleMatrix.toEuclideanLin (intVec ![17, -19])) := by
  have hsq1 : 0 ≤ ‖intVec ![1, -1]‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖intVec ![17, -19]‖ ^ 2 := sq_nonneg _
  have hcos1 :
      |⟪intVec ![1, -1], lopezExampleMatrix.toEuclideanLin (intVec ![1, -1])⟫_ℝ| /
          ‖intVec ![1, -1]‖ ^ 2 =
        0 := by
    rw [← abs_of_nonneg hsq1, ← abs_div, cos_angle_lopezExample_v1, abs_zero]
  have hcos2 :
      |⟪intVec ![17, -19], lopezExampleMatrix.toEuclideanLin (intVec ![17, -19])⟫_ℝ| /
          ‖intVec ![17, -19]‖ ^ 2 =
        5 / 13 := by
    rw [← abs_of_nonneg hsq2, ← abs_div, cos_angle_lopezExample_v2]
    norm_num
  refine ⟨by rw [hcos1, hcos2]; norm_num, fun hang ↦ ?_⟩
  have hcos_eq := congrArg Real.cos hang
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    isNormPreservingVector_lopezExample_v1.2, isNormPreservingVector_lopezExample_v2.2,
    ← sq, ← sq, cos_angle_lopezExample_v1, cos_angle_lopezExample_v2] at hcos_eq
  norm_num at hcos_eq

/-- Section 2 example matrix `[[1, -8], [0, 3]]`, having both an eigenline for `1` and a
non-eigenvector integer norm-preserving line. -/
@[expose] def sec2ExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -8], ![0, 3]]

theorem sec2ExampleMatrix_def :
    sec2ExampleMatrix = Matrix.of ![![1, -8], ![0, 3]] := rfl

private lemma toEuclideanLin_sec2ExampleMatrix_apply (x y : ℝ) :
    sec2ExampleMatrix.toEuclideanLin (WithLp.toLp 2 ![x, y]) =
      WithLp.toLp 2 ![x - 8 * y, 3 * y] := by
  ext i
  fin_cases i <;> (simp [sec2ExampleMatrix, Matrix.toLpLin_apply]; ring)

/-- `⟨1, 0⟩` is an eigenvector of `sec2ExampleMatrix` with eigenvalue `1`. -/
theorem hasEigenvector_sec2Example_v1 :
    Module.End.HasEigenvector sec2ExampleMatrix.toEuclideanLin 1 (intVec ![1, 0]) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, intVec_fin2_ne_zero_of_left one_ne_zero⟩
  rw [intVec_fin2_eq, toEuclideanLin_sec2ExampleMatrix_apply, one_smul]
  ext i
  fin_cases i <;> simp

/-- `⟨1, 0⟩` is norm-preserving for `sec2ExampleMatrix`. -/
theorem isNormPreservingVector_sec2Example_v1 :
    IsNormPreservingVector sec2ExampleMatrix (intVec ![1, 0]) :=
  isNormPreservingVector_of_hasEigenvector_one hasEigenvector_sec2Example_v1

/-- `⟨9, 2⟩` is norm-preserving for `sec2ExampleMatrix`. -/
theorem isNormPreservingVector_sec2Example_w :
    IsNormPreservingVector sec2ExampleMatrix (intVec ![9, 2]) := by
  refine (isNormPreservingVector_iff_norm_sq _ _).mpr
    ⟨intVec_fin2_ne_zero_of_left (by decide), ?_⟩
  rw [intVec_fin2_eq, toEuclideanLin_sec2ExampleMatrix_apply]
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Int.cast_ofNat,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- `⟨9, 2⟩` is not an eigenvector of `sec2ExampleMatrix`. -/
theorem not_eigenvector_sec2Example_w :
    ∀ μ : ℝ, sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2]) ≠ μ • intVec ![9, 2] := by
  intro μ h
  rw [intVec_fin2_eq, toEuclideanLin_sec2ExampleMatrix_apply] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  simp at h0 h1
  linarith

/-- Normalized inner product of `v₁ = ⟨1, 0⟩` with `sec2ExampleMatrix v₁` equals `1`
(angle `0`, fixed vector). -/
theorem cos_angle_sec2Example_v1 :
    ⟪intVec ![1, 0], sec2ExampleMatrix.toEuclideanLin (intVec ![1, 0])⟫_ℝ /
        ‖intVec ![1, 0]‖ ^ 2 =
      1 := by
  have hfixed : sec2ExampleMatrix.toEuclideanLin (intVec ![1, 0]) = intVec ![1, 0] := by
    simpa only [one_smul] using hasEigenvector_sec2Example_v1.apply_eq_smul
  have hne : ‖intVec ![1, 0]‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr isNormPreservingVector_sec2Example_v1.1)
  rw [hfixed, real_inner_self_eq_norm_sq, div_self hne]

/-- Normalized inner product of `w = ⟨9, 2⟩` with `sec2ExampleMatrix w` equals `-3 / 5`. -/
theorem cos_angle_sec2Example_w :
    ⟪intVec ![9, 2], sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2])⟫_ℝ /
        ‖intVec ![9, 2]‖ ^ 2 =
      -3 / 5 := by
  have hinner :
      ⟪intVec ![9, 2], sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2])⟫_ℝ = -51 := by
    rw [intVec_fin2_eq, toEuclideanLin_sec2ExampleMatrix_apply, PiLp.inner_apply,
      Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat,
      RCLike.inner_apply, conj_trivial]
    norm_num
  have hnorm : ‖intVec ![9, 2]‖ ^ 2 = 85 := by
    rw [intVec_fin2_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_ofNat]
    norm_num
  rw [hinner, hnorm]
  norm_num

/-- The two norm-preserving lines `⟨1, 0⟩` and `⟨9, 2⟩` of `sec2ExampleMatrix` are rotated by
strictly different angles (both `|cos|` and unoriented `InnerProductGeometry.angle` differ). -/
theorem sec2Example_normPreserving_different_angles :
    |⟪intVec ![1, 0], sec2ExampleMatrix.toEuclideanLin (intVec ![1, 0])⟫_ℝ| /
          ‖intVec ![1, 0]‖ ^ 2 ≠
        |⟪intVec ![9, 2], sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2])⟫_ℝ| /
          ‖intVec ![9, 2]‖ ^ 2 ∧
      InnerProductGeometry.angle (intVec ![1, 0])
          (sec2ExampleMatrix.toEuclideanLin (intVec ![1, 0])) ≠
        InnerProductGeometry.angle (intVec ![9, 2])
          (sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2])) := by
  have hsq1 : 0 ≤ ‖intVec ![1, 0]‖ ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ ‖intVec ![9, 2]‖ ^ 2 := sq_nonneg _
  have hcos1 :
      |⟪intVec ![1, 0], sec2ExampleMatrix.toEuclideanLin (intVec ![1, 0])⟫_ℝ| /
          ‖intVec ![1, 0]‖ ^ 2 =
        1 := by
    rw [← abs_of_nonneg hsq1, ← abs_div, cos_angle_sec2Example_v1, abs_one]
  have hcos2 :
      |⟪intVec ![9, 2], sec2ExampleMatrix.toEuclideanLin (intVec ![9, 2])⟫_ℝ| /
          ‖intVec ![9, 2]‖ ^ 2 =
        3 / 5 := by
    rw [← abs_of_nonneg hsq2, ← abs_div, cos_angle_sec2Example_w]
    norm_num
  refine ⟨by rw [hcos1, hcos2]; norm_num, fun hang ↦ ?_⟩
  have hcos_eq := congrArg Real.cos hang
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle,
    isNormPreservingVector_sec2Example_v1.2, isNormPreservingVector_sec2Example_w.2,
    ← sq, ← sq, cos_angle_sec2Example_v1, cos_angle_sec2Example_w] at hcos_eq
  norm_num at hcos_eq

end Papers.arxiv_2106_12019

end
