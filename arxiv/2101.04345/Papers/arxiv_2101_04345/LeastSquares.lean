module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deyuan Meng, Yuxin Wu, "From Control to
   Mathematics-Part I: Controllability-Based Design for Iterative Methods in Solving Linear
   Equations", arXiv:2101.04345 (v1), https://arxiv.org/abs/2101.04345, DOI:
   https://doi.org/10.1109/TAC.2021.3115455. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2101_04345.Controllability

import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# Least-Squares ILC Learning for Untrackable References (`arXiv:2101.04345v1`)

This module formalizes the untrackable-reference least-squares learning theory in Section V
(untrackable regime) and Appendix B of Deyuan Meng and Yuxin Wu, *"From Control to
Mathematics--Part I: Controllability-Based Design for Iterative Methods in Solving Linear
Equations"* (`arXiv:2101.04345v1`, `tilc_s.tex`), under standard
Lean axioms:

1. **Euclidean $\ell^2$ norm and least-squares solutions**: `euclideanNorm`,
   `IsLeastSquaresSolution`, `leastSquaresSet`, `IsLeast` and normal-equation characterizations,
   and `leastSquaresSet_eq_solutionSet_of_isTrackable`.
2. **Least-squares $\{1,3\}$-inverses**: `leastSquaresInverseSet`, Moore–Penrose membership,
   and affine/union parameterizations of `leastSquaresSet`.
3. **Asymptotic ILC limits and orthogonality equivalences**: `untrackableInputLimit`,
   `untrackableLearnedSet`, convexity, iterate decompositions, convergence limits, and exact
   orthogonality criteria (`d.H₁ᵀ * d.H₂ = 0` and `(d.H₁ᵀ * d.H₂ * d.F₂ᵀ) *ᵥ Y_d = 0`).

## Source correspondence

- `tilc_s.tex` (`arXiv:2101.04345v1`):
  - Section V (``, lines 764–821, `\eqref{e1}`–`\eqref{e4}`, ``,
    ``): least-squares solution sets and untrackable-reference learning theorems.
  - Appendix B (lines 1960–2226, ``, `\eqref{e8}`–`\eqref{e17}`): $\{1,3\}$-inverse
    parameterizations, controllable-mode contractions, and orthogonality criteria.
-/

public section

namespace Papers.arxiv_2101_04345

open Filter Matrix
open scoped Topology InnerProductSpace

/-! ### Euclidean $\ell^2$ norm and least-squares solution sets -/

section EuclideanLeastSquares

/-- Genuine Euclidean $\ell^2$ norm on `Fin n → ℝ`, defined via `WithLp.toLp 2`. -/
noncomputable def euclideanNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

theorem euclideanNorm_def {n : ℕ} (x : Fin n → ℝ) : euclideanNorm x = ‖WithLp.toLp 2 x‖ := by rfl

/-- The Euclidean norm of the zero vector vanishes. -/
@[simp]
theorem euclideanNorm_zero {n : ℕ} : euclideanNorm (0 : Fin n → ℝ) = 0 := by
  rw [euclideanNorm_def, WithLp.toLp_zero, norm_zero]

/-- The Euclidean norm is nonnegative. -/
theorem euclideanNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ euclideanNorm x := by
  rw [euclideanNorm_def]; exact norm_nonneg _

/-- The Euclidean norm vanishes if and only if the vector is zero. -/
@[simp]
theorem euclideanNorm_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : euclideanNorm x = 0 ↔ x = 0 := by
  rw [euclideanNorm_def, norm_eq_zero]
  exact ⟨fun h ↦ by simpa using congrArg WithLp.ofLp h, fun h ↦ by simp [h]⟩

/-- Negating a vector preserves its Euclidean norm. -/
@[simp]
theorem euclideanNorm_neg {n : ℕ} (x : Fin n → ℝ) : euclideanNorm (-x) = euclideanNorm x := by
  rw [euclideanNorm_def, euclideanNorm_def, WithLp.toLp_neg, norm_neg]

/-- Symmetry of Euclidean distance `euclideanNorm (x - y) = euclideanNorm (y - x)`. -/
theorem euclideanNorm_sub_comm {n : ℕ} (x y : Fin n → ℝ) :
    euclideanNorm (x - y) = euclideanNorm (y - x) := by rw [← neg_sub y x, euclideanNorm_neg]

/-- Squared Euclidean norm equals the standard dot product `x ⬝ᵥ x`. -/
theorem sq_euclideanNorm_eq_dotProduct {n : ℕ} (x : Fin n → ℝ) :
    euclideanNorm x ^ 2 = x ⬝ᵥ x := by
  rw [euclideanNorm_def, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp

/-- Monotonicity equivalence between Euclidean norms and squared Euclidean norms. -/
theorem euclideanNorm_le_iff_sq_le {n : ℕ} {x y : Fin n → ℝ} :
    euclideanNorm x ≤ euclideanNorm y ↔ euclideanNorm x ^ 2 ≤ euclideanNorm y ^ 2 :=
  (sq_le_sq₀ (euclideanNorm_nonneg x) (euclideanNorm_nonneg y)).symm

/-- Pythagorean identity for Euclidean norm under `x ⬝ᵥ y = 0`. -/
theorem sq_euclideanNorm_add_of_dotProduct_eq_zero {n : ℕ} {x y : Fin n → ℝ} (h : x ⬝ᵥ y = 0) :
    euclideanNorm (x + y) ^ 2 = euclideanNorm x ^ 2 + euclideanNorm y ^ 2 := by
  rw [sq_euclideanNorm_eq_dotProduct, sq_euclideanNorm_eq_dotProduct,
    sq_euclideanNorm_eq_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add, h,
    dotProduct_comm y x, h]; ring

/-- Predicate stating that `U_d : Fin q → ℝ` minimizes `euclideanNorm (Y_d - G *ᵥ U)`. -/
def IsLeastSquaresSolution {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ)
    (Y_d : Fin p → ℝ) (U_d : Fin q → ℝ) : Prop :=
  ∀ U : Fin q → ℝ, euclideanNorm (Y_d - G *ᵥ U_d) ≤ euclideanNorm (Y_d - G *ᵥ U)

theorem isLeastSquaresSolution_def {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ)
    (Y_d : Fin p → ℝ) (U_d : Fin q → ℝ) :
    IsLeastSquaresSolution G Y_d U_d =
      ∀ U : Fin q → ℝ, euclideanNorm (Y_d - G *ᵥ U_d) ≤ euclideanNorm (Y_d - G *ᵥ U) := by rfl

@[simp, grind =]
theorem isLeastSquaresSolution_iff {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ} :
    IsLeastSquaresSolution G Y_d U_d ↔
      ∀ U : Fin q → ℝ, euclideanNorm (Y_d - G *ᵥ U_d) ≤ euclideanNorm (Y_d - G *ᵥ U) := by rfl

/-- Set of all Euclidean least-squares solutions `U_d : Fin q → ℝ` for `G` and `Y_d`. -/
def leastSquaresSet {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    Set (Fin q → ℝ) := { U_d | IsLeastSquaresSolution G Y_d U_d }

theorem leastSquaresSet_def {p q : ℕ} (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    leastSquaresSet G Y_d = { U_d | IsLeastSquaresSolution G Y_d U_d } := by rfl

@[simp, grind =]
theorem mem_leastSquaresSet_iff {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ} :
    U_d ∈ leastSquaresSet G Y_d ↔ IsLeastSquaresSolution G Y_d U_d := by rfl

/-- Order-theoretic `IsLeast` characterization of `leastSquaresSet`. -/
theorem mem_leastSquaresSet_iff_isLeast {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ} :
    U_d ∈ leastSquaresSet G Y_d ↔
      IsLeast ((fun U : Fin q → ℝ ↦ euclideanNorm (Y_d - G *ᵥ U)) '' Set.univ)
        (euclideanNorm (Y_d - G *ᵥ U_d)) := by
  rw [mem_leastSquaresSet_iff, isLeastSquaresSolution_iff, IsLeast, mem_lowerBounds]
  refine ⟨fun h ↦ ⟨⟨U_d, trivial, rfl⟩, ?_⟩, fun ⟨_, h⟩ U ↦ h _ ⟨U, trivial, rfl⟩⟩
  rintro _ ⟨U, _, rfl⟩; exact h U

private lemma orth_residual_of_isLeastSquaresInverse {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {X : Matrix (Fin q) (Fin p) ℝ} (hX : Matrix.IsLeastSquaresInverse G X)
    (Y_d : Fin p → ℝ) (U : Fin q → ℝ) :
    ((G * X) *ᵥ Y_d - Y_d) ⬝ᵥ (G *ᵥ U - (G * X) *ᵥ Y_d) = 0 := by
  have hGX_eq : Gᵀ * (G * X) = Gᵀ := by
    have h := hX.conjTranspose_mul_self_mul
    rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at h
  have hdiff : G *ᵥ U - (G * X) *ᵥ Y_d = G *ᵥ (U - X *ᵥ Y_d) := by rw [mulVec_sub, mulVec_mulVec]
  rw [hdiff, dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec, hGX_eq, sub_self,
    zero_dotProduct]

/-- Normal-equation characterization
`IsLeastSquaresSolution G Y_d U_d ↔ (Gᵀ * G) *ᵥ U_d = Gᵀ *ᵥ Y_d`. -/
theorem isLeastSquaresSolution_iff_normal_eq {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {Y_d : Fin p → ℝ} {U_d : Fin q → ℝ} :
    IsLeastSquaresSolution G Y_d U_d ↔ (Gᵀ * G) *ᵥ U_d = Gᵀ *ᵥ Y_d := by
  rw [isLeastSquaresSolution_iff]; refine ⟨fun h ↦ ?_, fun h U ↦ ?_⟩
  · have hX := Matrix.isLeastSquaresInverse_pinv G
    have hsplit : G *ᵥ U_d - Y_d = (G *ᵥ U_d - (G * G.pinv) *ᵥ Y_d) +
        ((G * G.pinv) *ᵥ Y_d - Y_d) := by abel
    have horth : (G *ᵥ U_d - (G * G.pinv) *ᵥ Y_d) ⬝ᵥ ((G * G.pinv) *ᵥ Y_d - Y_d) = 0 := by
      rw [dotProduct_comm]; exact orth_residual_of_isLeastSquaresInverse hX Y_d U_d
    have hle := euclideanNorm_le_iff_sq_le.mp (h (G.pinv *ᵥ Y_d))
    rw [euclideanNorm_sub_comm Y_d (G *ᵥ U_d), hsplit,
      sq_euclideanNorm_add_of_dotProduct_eq_zero horth,
      euclideanNorm_sub_comm Y_d (G *ᵥ (G.pinv *ᵥ Y_d)), mulVec_mulVec Y_d G G.pinv] at hle
    have hsq0 : euclideanNorm (G *ᵥ U_d - (G * G.pinv) *ᵥ Y_d) ^ 2 ≤ 0 := by linarith
    have heq : G *ᵥ U_d = (G * G.pinv) *ᵥ Y_d := sub_eq_zero.mp <|
      euclideanNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hGX : Gᵀ * (G * G.pinv) = Gᵀ := by
      have h1 := hX.conjTranspose_mul_self_mul
      rwa [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] at h1
    rw [← mulVec_mulVec U_d Gᵀ G, heq, mulVec_mulVec Y_d Gᵀ (G * G.pinv), hGX]
  · rw [euclideanNorm_le_iff_sq_le]
    have hsplit : Y_d - G *ᵥ U = (Y_d - G *ᵥ U_d) + G *ᵥ (U_d - U) := by rw [mulVec_sub]; abel
    have horth : (Y_d - G *ᵥ U_d) ⬝ᵥ (G *ᵥ (U_d - U)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_sub, mulVec_mulVec, h, sub_self,
        zero_dotProduct]
    rw [hsplit, sq_euclideanNorm_add_of_dotProduct_eq_zero horth]
    linarith [sq_nonneg (euclideanNorm (G *ᵥ (U_d - U)))]

/-- For any trackable reference `Y_d`, `leastSquaresSet G Y_d = solutionSet G Y_d`. -/
theorem leastSquaresSet_eq_solutionSet_of_isTrackable {p q : ℕ} {G : Matrix (Fin p) (Fin q) ℝ}
    {Y_d : Fin p → ℝ} (hY : IsTrackable G Y_d) :
    leastSquaresSet G Y_d = solutionSet G Y_d := by
  obtain ⟨U₀, hU₀⟩ := isTrackable_iff.mp hY; ext U_d
  rw [mem_leastSquaresSet_iff, isLeastSquaresSolution_iff, mem_solutionSet_iff]
  refine ⟨fun h ↦ ?_, fun h U ↦ ?_⟩
  · have hle : euclideanNorm (Y_d - G *ᵥ U_d) ≤ 0 := by simpa [hU₀] using h U₀
    have heq := le_antisymm hle (euclideanNorm_nonneg _)
    exact (sub_eq_zero.mp (euclideanNorm_eq_zero_iff.mp heq)).symm
  · rw [h, sub_self, euclideanNorm_zero]; exact euclideanNorm_nonneg _

end EuclideanLeastSquares

/-! ### Least-squares $\{1,3\}$-inverses and general solution parameterization -/

section LeastSquaresInverseParameterization

variable {p q : ℕ}

/-- Set of all least-squares generalized $\{1,3\}$-inverses of `G : Matrix (Fin p) (Fin q) ℝ`. -/
def leastSquaresInverseSet (G : Matrix (Fin p) (Fin q) ℝ) : Set (Matrix (Fin q) (Fin p) ℝ) :=
  { X | Matrix.IsLeastSquaresInverse G X }

theorem leastSquaresInverseSet_def (G : Matrix (Fin p) (Fin q) ℝ) :
    leastSquaresInverseSet G = { X | Matrix.IsLeastSquaresInverse G X } := by rfl

/-- Membership in `leastSquaresInverseSet G` is equivalent to `G * X * G = G` and
`(G * X)ᵀ = G * X`. -/
@[simp, grind =]
theorem mem_leastSquaresInverseSet_iff {G : Matrix (Fin p) (Fin q) ℝ}
    {X : Matrix (Fin q) (Fin p) ℝ} :
    X ∈ leastSquaresInverseSet G ↔ G * X * G = G ∧ (G * X)ᵀ = G * X := by
  rw [leastSquaresInverseSet_def, Set.mem_ofPred_eq, Matrix.isLeastSquaresInverse_iff,
    Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]

/-- The Moore–Penrose pseudoinverse `G.pinv` belongs to `leastSquaresInverseSet G`. -/
theorem pinv_mem_leastSquaresInverseSet (G : Matrix (Fin p) (Fin q) ℝ) :
    G.pinv ∈ leastSquaresInverseSet G := by
  rw [leastSquaresInverseSet_def, Set.mem_ofPred_eq]; exact Matrix.isLeastSquaresInverse_pinv G

/-- For any inner `{1}`-inverse `X` of `G`, `ker G = range (1 - X * G)`. -/
theorem ker_mulVecLin_eq_range_one_sub_of_isInnerInverse {G : Matrix (Fin p) (Fin q) ℝ}
    {X : Matrix (Fin q) (Fin p) ℝ} (hX : Matrix.IsInnerInverse G X) :
    LinearMap.ker G.mulVecLin = LinearMap.range (1 - X * G).mulVecLin := by
  ext v; rw [LinearMap.mem_ker, LinearMap.mem_range]; refine ⟨fun hv ↦ ⟨v, ?_⟩, ?_⟩
  · rw [mulVecLin_apply, sub_mulVec, one_mulVec, ← mulVec_mulVec]
    rw [mulVecLin_apply] at hv; rw [hv, mulVec_zero, sub_zero]
  · rintro ⟨Z, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      ← Matrix.mul_assoc, hX.mul_mul_eq_self, sub_self, zero_mulVec]

/-- Affine parameterization of `leastSquaresSet G Y_d` using any fixed least-squares
`{1,3}`-inverse `X` of `G`. -/
theorem leastSquaresSet_eq_of_isLeastSquaresInverse {G : Matrix (Fin p) (Fin q) ℝ}
    {X : Matrix (Fin q) (Fin p) ℝ} (hX : Matrix.IsLeastSquaresInverse G X) (Y_d : Fin p → ℝ) :
    leastSquaresSet G Y_d = { U | ∃ Z : Fin q → ℝ, U = X *ᵥ Y_d + (1 - X * G) *ᵥ Z } := by
  have hpyth : ∀ U : Fin q → ℝ, euclideanNorm (Y_d - G *ᵥ U) ^ 2 =
      euclideanNorm (G *ᵥ U - (G * X) *ᵥ Y_d) ^ 2 +
        euclideanNorm ((G * X) *ᵥ Y_d - Y_d) ^ 2 := fun U ↦ by
    rw [euclideanNorm_sub_comm Y_d (G *ᵥ U)]
    have hsplit : G *ᵥ U - Y_d = (G *ᵥ U - (G * X) *ᵥ Y_d) + ((G * X) *ᵥ Y_d - Y_d) := by abel
    have horth : (G *ᵥ U - (G * X) *ᵥ Y_d) ⬝ᵥ ((G * X) *ᵥ Y_d - Y_d) = 0 := by
      rw [dotProduct_comm]; exact orth_residual_of_isLeastSquaresInverse hX Y_d U
    rw [hsplit, sq_euclideanNorm_add_of_dotProduct_eq_zero horth]
  ext U_d; rw [mem_leastSquaresSet_iff, isLeastSquaresSolution_iff, Set.mem_ofPred_eq]
  have hiff_zero :
      (∀ U : Fin q → ℝ, euclideanNorm (Y_d - G *ᵥ U_d) ≤ euclideanNorm (Y_d - G *ᵥ U)) ↔
        G *ᵥ (U_d - X *ᵥ Y_d) = 0 := by
    refine ⟨fun h ↦ ?_, fun h U ↦ ?_⟩
    · have hle := euclideanNorm_le_iff_sq_le.mp (h (X *ᵥ Y_d))
      rw [hpyth U_d, hpyth (X *ᵥ Y_d), mulVec_mulVec Y_d G X, sub_self, euclideanNorm_zero] at hle
      have hsq0 : euclideanNorm (G *ᵥ U_d - (G * X) *ᵥ Y_d) ^ 2 ≤ 0 := by linarith
      have h0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
      have heq := euclideanNorm_eq_zero_iff.mp h0
      rwa [← mulVec_mulVec Y_d G X, ← mulVec_sub] at heq
    · rw [euclideanNorm_le_iff_sq_le, hpyth U_d, hpyth U]
      have h0 : G *ᵥ U_d - (G * X) *ᵥ Y_d = 0 := by rwa [← mulVec_mulVec Y_d G X, ← mulVec_sub]
      rw [h0, euclideanNorm_zero]
      linarith [sq_nonneg (euclideanNorm (G *ᵥ U - (G * X) *ᵥ Y_d))]
  rw [hiff_zero]
  have hker := ker_mulVecLin_eq_range_one_sub_of_isInnerInverse hX.isInnerInverse
  have hmem : G *ᵥ (U_d - X *ᵥ Y_d) = 0 ↔ U_d - X *ᵥ Y_d ∈ LinearMap.ker G.mulVecLin := Iff.rfl
  rw [hmem, hker, LinearMap.mem_range]
  refine ⟨fun ⟨Z, hZ⟩ ↦ ⟨Z, ?_⟩, fun ⟨Z, hZ⟩ ↦ ⟨Z, ?_⟩⟩
  · rw [mulVecLin_apply] at hZ; simpa [add_comm] using eq_add_of_sub_eq' hZ.symm
  · rw [mulVecLin_apply, hZ, add_sub_cancel_left]

/-- Union-over-all-`{1,3}`-inverses description of `leastSquaresSet G Y_d`. -/
theorem leastSquaresSet_eq_biUnion_leastSquaresInverseSet
    (G : Matrix (Fin p) (Fin q) ℝ) (Y_d : Fin p → ℝ) :
    leastSquaresSet G Y_d =
      { U | ∃ X ∈ leastSquaresInverseSet G, ∃ Z : Fin q → ℝ,
        U = X *ᵥ Y_d + (1 - X * G) *ᵥ Z } := by
  ext U; refine ⟨fun hU ↦ ?_, ?_⟩
  · have hls := Matrix.isLeastSquaresInverse_pinv G
    rw [leastSquaresSet_eq_of_isLeastSquaresInverse hls Y_d] at hU
    exact ⟨G.pinv, pinv_mem_leastSquaresInverseSet G, hU⟩
  · rintro ⟨X, hX, Z, rfl⟩
    have hX' : Matrix.IsLeastSquaresInverse G X := by
      rwa [leastSquaresInverseSet_def, Set.mem_ofPred_eq] at hX
    rw [leastSquaresSet_eq_of_isLeastSquaresInverse hX' Y_d]; exact ⟨Z, rfl⟩

end LeastSquaresInverseParameterization

/-! ### Asymptotic ILC learning and orthogonality criteria for untrackable references -/

section UntrackableILCConvergence

variable {p q m : ℕ}

/-- Asymptotic learned input `U_∞` produced by `ilcInput G (Khat * d.F₁ᵀ) Y_d U₀`. -/
noncomputable def untrackableInputLimit {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) : Fin q → ℝ :=
  (1 - Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
    (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) *ᵥ Y_d

theorem untrackableInputLimit_def {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) :
    untrackableInputLimit d Khat Y_d = fun U₀ ↦
      (1 - Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
        (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) *ᵥ Y_d := by rfl

@[simp, grind =]
theorem untrackableInputLimit_apply {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    untrackableInputLimit d Khat Y_d U₀ =
      (1 - Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ * G) *ᵥ U₀ +
        (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) *ᵥ Y_d := by rfl

/-- Affine set of all converged inputs `untrackableInputLimit d Khat Y_d U₀` as `U₀` varies. -/
def untrackableLearnedSet {G : Matrix (Fin p) (Fin q) ℝ} (d : ColumnSpaceDecomp G m)
    (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) : Set (Fin q → ℝ) :=
  { U | ∃ U₀ : Fin q → ℝ, U = untrackableInputLimit d Khat Y_d U₀ }

theorem untrackableLearnedSet_def {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) :
    untrackableLearnedSet d Khat Y_d =
      { U | ∃ U₀ : Fin q → ℝ, U = untrackableInputLimit d Khat Y_d U₀ } := by rfl

@[simp, grind =]
theorem mem_untrackableLearnedSet_iff {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    {Y_d : Fin p → ℝ} {U : Fin q → ℝ} :
    U ∈ untrackableLearnedSet d Khat Y_d ↔
      ∃ U₀ : Fin q → ℝ, U = untrackableInputLimit d Khat Y_d U₀ := by rfl

/-- The learned input set `untrackableLearnedSet d Khat Y_d` is convex in `Fin q → ℝ`. -/
theorem convex_untrackableLearnedSet {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ) (Y_d : Fin p → ℝ) :
    Convex ℝ (untrackableLearnedSet d Khat Y_d) := by
  rintro _ ⟨U₁, rfl⟩ _ ⟨U₂, rfl⟩ a b _ _ hab; refine ⟨a • U₁ + b • U₂, ?_⟩
  let A := 1 - Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ * G
  let c := (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) *ᵥ Y_d
  change a • (A *ᵥ U₁ + c) + b • (A *ᵥ U₂ + c) = A *ᵥ (a • U₁ + b • U₂) + c
  calc a • (A *ᵥ U₁ + c) + b • (A *ᵥ U₂ + c)
      = A *ᵥ (a • U₁ + b • U₂) + (a + b) • c := by
        rw [mulVec_add, mulVec_smul, mulVec_smul, smul_add, smul_add, add_smul]; abel
    _ = A *ᵥ (a • U₁ + b • U₂) + c := by rw [hab, one_smul]

/-- `HasSubsystemGainCondition d Khat` implies invertibility of `d.F₁ᵀ * G * Khat`. -/
theorem isUnit_F₁_transpose_mul_G_mul_Khat {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) : IsUnit (d.F₁ᵀ * G * Khat) := by
  rw [hasSubsystemGainCondition_iff] at hK
  simpa [sub_sub_cancel] using isUnit_one_sub_of_spectralRadius_lt_one hK

/-- One-step controllable-mode tracking error recursion under `K = Khat * d.F₁ᵀ`. -/
theorem F₁_transpose_trackingError_mul_F₁_transpose_succ {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (k + 1)) =
      (1 - d.F₁ᵀ * G * Khat) *ᵥ
        (d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
  have h1 : trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (k + 1)) =
      trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) -
        G *ᵥ ((Khat * d.F₁ᵀ) *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
    simp only [ilcInput_succ, trackingError_apply, mulVec_add]; abel
  rw [h1, mulVec_sub, sub_mulVec, one_mulVec]; simp only [← mulVec_mulVec]

private lemma F₁_transpose_trackingError_mul_F₁_transpose_eq_pow {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) =
      (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d U₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [F₁_transpose_trackingError_mul_F₁_transpose_succ, ih, mulVec_mulVec, ← pow_succ']

/-- Closed-form geometric evolution of `d.F₁ᵀ *ᵥ (G *ᵥ U_k) - d.F₁ᵀ *ᵥ Y_d` under
`K = Khat * d.F₁ᵀ`. -/
theorem F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d =
      (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d) := by
  have herr := F₁_transpose_trackingError_mul_F₁_transpose_eq_pow d Khat Y_d U₀ k
  have hlhs : d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) - d.F₁ᵀ *ᵥ Y_d =
      -(d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
    rw [trackingError_apply, mulVec_sub, neg_sub]
  have hrhs : d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d = -(d.F₁ᵀ *ᵥ trackingError G Y_d U₀) := by
    rw [trackingError_apply, mulVec_sub, neg_sub]
  rw [hlhs, herr, hrhs, mulVec_neg]

/-- Exact output deviation identity from `(d.H₁ * d.F₁ᵀ) *ᵥ Y_d` at iteration `k`. -/
theorem ilcOutput_ilcInput_mul_F₁_transpose_sub_eq_H₁_mul_pow {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (Khat : Matrix (Fin q) (Fin m) ℝ)
    (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d =
      d.H₁ *ᵥ ((1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) := by
  have hG : G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k =
      d.H₁ *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
    rw [mulVec_mulVec, mulVec_mulVec, d.H₁_mul_F₁_transpose_mul_G]
  rw [ilcOutput_apply, hG, ← mulVec_mulVec Y_d d.H₁ d.F₁ᵀ, ← mulVec_sub,
    F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow]

/-- Exact input deviation identity between `ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k` and
`untrackableInputLimit d Khat Y_d U₀` when `IsUnit (d.F₁ᵀ * G * Khat)`. -/
theorem ilcInput_mul_F₁_transpose_sub_untrackableInputLimit_eq {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hM : IsUnit (d.F₁ᵀ * G * Khat)) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) (k : ℕ) :
    ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k - untrackableInputLimit d Khat Y_d U₀ =
      (Khat * (d.F₁ᵀ * G * Khat)⁻¹) *ᵥ
        ((1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) := by
  have hdet : IsUnit (d.F₁ᵀ * G * Khat).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  induction k with
  | zero =>
    rw [ilcInput_zero, untrackableInputLimit_apply, pow_zero, one_mulVec, sub_mulVec, one_mulVec,
      mulVec_sub]; simp only [mulVec_mulVec, Matrix.mul_assoc]; abel
  | succ k ih =>
    let vₖ : Fin m → ℝ := (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)
    have hstep : ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ (k + 1) - untrackableInputLimit d Khat Y_d U₀ =
        (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k - untrackableInputLimit d Khat Y_d U₀) +
          Khat *ᵥ (d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) := by
      rw [ilcInput_succ, ← mulVec_mulVec]; abel
    have herr : d.F₁ᵀ *ᵥ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k) = -vₖ := by
      dsimp only [vₖ]
      rw [← F₁_transpose_mul_G_ilcInput_mul_F₁_transpose_sub_eq_pow, trackingError_apply,
        mulVec_sub, neg_sub]
    have hKhat : Khat * (d.F₁ᵀ * G * Khat)⁻¹ * (d.F₁ᵀ * G * Khat) = Khat := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    have hrhs : (Khat * (d.F₁ᵀ * G * Khat)⁻¹) *ᵥ
        ((1 - d.F₁ᵀ * G * Khat) ^ (k + 1) *ᵥ (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)) =
        (Khat * (d.F₁ᵀ * G * Khat)⁻¹) *ᵥ vₖ - Khat *ᵥ vₖ := by
      rw [pow_succ', ← mulVec_mulVec _ (1 - d.F₁ᵀ * G * Khat),
        mulVec_mulVec vₖ (Khat * (d.F₁ᵀ * G * Khat)⁻¹) (1 - d.F₁ᵀ * G * Khat),
        Matrix.mul_sub, Matrix.mul_one, hKhat, sub_mulVec]
    rw [hstep, ih, herr, mulVec_neg, hrhs]; dsimp only [vₖ]; abel

/-- Matrix-vector multiplication by `Khat * (d.F₁ᵀ * G * Khat)⁻¹` is injective whenever
`IsUnit (d.F₁ᵀ * G * Khat)`. -/
theorem mulVec_Khat_mul_inv_injective {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hM : IsUnit (d.F₁ᵀ * G * Khat)) :
    Function.Injective (Khat * (d.F₁ᵀ * G * Khat)⁻¹).mulVec := by
  have hdet : IsUnit (d.F₁ᵀ * G * Khat).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hleft : (d.F₁ᵀ * G) * (Khat * (d.F₁ᵀ * G * Khat)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]
  intro x y hxy
  have h1 : ((d.F₁ᵀ * G) * (Khat * (d.F₁ᵀ * G * Khat)⁻¹)) *ᵥ x =
      ((d.F₁ᵀ * G) * (Khat * (d.F₁ᵀ * G * Khat)⁻¹)) *ᵥ y := by
    rw [← mulVec_mulVec x (d.F₁ᵀ * G), ← mulVec_mulVec y (d.F₁ᵀ * G), hxy]
  simpa [hleft] using h1

private lemma tendsto_pow_mulVec_zero_of_hasSubsystemGainCondition {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (v : Fin m → ℝ) :
    Tendsto (fun k : ℕ ↦ (1 - d.F₁ᵀ * G * Khat) ^ k *ᵥ v) atTop (𝓝 0) := by
  have hK' : IsKStable (1 : Matrix (Fin m) (Fin m) ℝ) (d.F₁ᵀ * G * Khat) :=
    isKStable_iff_spectralRadius_lt_one.mpr (by simpa [hasSubsystemGainCondition_iff] using hK)
  have hpow : Tendsto (fun k : ℕ ↦ (1 - d.F₁ᵀ * G * Khat) ^ k) atTop (𝓝 0) := by
    simpa [isKStable_iff, Matrix.isSchurStable_iff] using hK'
  have hcont : Continuous (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M *ᵥ v) := by fun_prop
  simpa only [zero_mulVec, Function.comp_def] using (hcont.tendsto 0).comp hpow

/-- Under `HasSubsystemGainCondition d Khat`, the ILC output sequence converges to
`(d.H₁ * d.F₁ᵀ) *ᵥ Y_d`. -/
theorem tendsto_ilcOutput_mul_F₁_transpose {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ ilcOutput G (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) atTop
      (𝓝 ((d.H₁ * d.F₁ᵀ) *ᵥ Y_d)) := by
  have hpow := tendsto_pow_mulVec_zero_of_hasSubsystemGainCondition hK
    (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)
  have hcont : Continuous (fun v : Fin m → ℝ ↦ (d.H₁ * d.F₁ᵀ) *ᵥ Y_d + d.H₁ *ᵥ v) := by fun_prop
  have hlim := (hcont.tendsto 0).comp hpow
  rw [Function.comp_def] at hlim; simp only [mulVec_zero, add_zero] at hlim
  refine hlim.congr fun k ↦ ?_
  exact (eq_add_of_sub_eq'
    (ilcOutput_ilcInput_mul_F₁_transpose_sub_eq_H₁_mul_pow d Khat Y_d U₀ k)).symm

/-- Under `HasSubsystemGainCondition d Khat`, the tracking error sequence converges to
`(1 - d.H₁ * d.F₁ᵀ) *ᵥ Y_d`. -/
theorem tendsto_trackingError_mul_F₁_transpose {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (fun k ↦ trackingError G Y_d (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀ k)) atTop
      (𝓝 ((1 - d.H₁ * d.F₁ᵀ) *ᵥ Y_d)) := by
  have hlim := (tendsto_const_nhds (x := Y_d)).sub (tendsto_ilcOutput_mul_F₁_transpose hK Y_d U₀)
  have hsub : Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d = (1 - d.H₁ * d.F₁ᵀ) *ᵥ Y_d := by
    rw [sub_mulVec, one_mulVec]
  rw [hsub] at hlim
  exact hlim.congr fun k ↦ by rw [trackingError_apply, ilcOutput_apply]

/-- Under `HasSubsystemGainCondition d Khat`, the ILC input sequence converges to
`untrackableInputLimit d Khat Y_d U₀`. -/
theorem tendsto_ilcInput_untrackableInputLimit {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    Tendsto (ilcInput G (Khat * d.F₁ᵀ) Y_d U₀) atTop
      (𝓝 (untrackableInputLimit d Khat Y_d U₀)) := by
  have hM := isUnit_F₁_transpose_mul_G_mul_Khat hK
  have hpow := tendsto_pow_mulVec_zero_of_hasSubsystemGainCondition hK
    (d.F₁ᵀ *ᵥ (G *ᵥ U₀) - d.F₁ᵀ *ᵥ Y_d)
  have hcont : Continuous (fun v : Fin m → ℝ ↦
      untrackableInputLimit d Khat Y_d U₀ + (Khat * (d.F₁ᵀ * G * Khat)⁻¹) *ᵥ v) := by fun_prop
  have hlim := (hcont.tendsto 0).comp hpow
  rw [Function.comp_def] at hlim; simp only [mulVec_zero, add_zero] at hlim
  exact hlim.congr fun k ↦
    (eq_add_of_sub_eq' (ilcInput_mul_F₁_transpose_sub_untrackableInputLimit_eq hM Y_d U₀ k)).symm

/-- Projection identity `G * (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) = d.H₁ * d.F₁ᵀ` whenever
`IsUnit (d.F₁ᵀ * G * Khat)`. -/
theorem G_mul_Khat_mul_inv_mul_F₁_transpose {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hM : IsUnit (d.F₁ᵀ * G * Khat)) :
    G * (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) = d.H₁ * d.F₁ᵀ := by
  have hdet : IsUnit (d.F₁ᵀ * G * Khat).det := (Matrix.isUnit_iff_isUnit_det _).mp hM
  calc G * (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ)
      = (d.H₁ * d.F₁ᵀ * G) * (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) := by
        rw [d.H₁_mul_F₁_transpose_mul_G]
    _ = d.H₁ * ((d.F₁ᵀ * G * Khat) * (d.F₁ᵀ * G * Khat)⁻¹) * d.F₁ᵀ := by
        simp only [Matrix.mul_assoc]
    _ = d.H₁ * d.F₁ᵀ := by rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Under `HasSubsystemGainCondition d Khat`, `Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ` is a
least-squares `{1,3}`-inverse of `G` if and only if `d.H₁ᵀ * d.H₂ = 0`. -/
theorem isLeastSquaresInverse_iff_H₁_transpose_mul_H₂_eq_zero {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) :
    Matrix.IsLeastSquaresInverse G (Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ) ↔
      d.H₁ᵀ * d.H₂ = 0 := by
  have hGX := G_mul_Khat_mul_inv_mul_F₁_transpose (isUnit_F₁_transpose_mul_G_mul_Khat hK)
  rw [Matrix.isLeastSquaresInverse_iff, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial,
    hGX]
  refine ⟨fun ⟨_, hsymm⟩ ↦ ?_, fun horth ↦ ⟨d.H₁_mul_F₁_transpose_mul_G, ?_⟩⟩
  · have hsymm' : d.F₁ * d.H₁ᵀ = d.H₁ * d.F₁ᵀ := by simpa [Matrix.transpose_mul] using hsymm
    have hF₁H₂ : d.F₁ * (d.H₁ᵀ * d.H₂) = 0 := by
      rw [← Matrix.mul_assoc, hsymm', Matrix.mul_assoc, d.F₁_transpose_mul_H₂, Matrix.mul_zero]
    have hH₁F₁ : d.H₁ᵀ * d.F₁ = 1 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose d.F₁_transpose_mul_H₁
    calc d.H₁ᵀ * d.H₂ = (d.H₁ᵀ * d.F₁) * (d.H₁ᵀ * d.H₂) := by rw [hH₁F₁, Matrix.one_mul]
      _ = d.H₁ᵀ * (d.F₁ * (d.H₁ᵀ * d.H₂)) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hF₁H₂, Matrix.mul_zero]
  · have htr_comp : d.F₁ * d.H₁ᵀ + d.F₂ * d.H₂ᵀ = 1 := by
      simpa [Matrix.transpose_add, Matrix.transpose_mul] using
        congrArg Matrix.transpose d.H₁_F₁_add_H₂_F₂
    have hH₂H₁ : d.H₂ᵀ * d.H₁ = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
    have hprod : d.H₁ * d.F₁ᵀ = d.F₁ * d.H₁ᵀ * d.H₁ * d.F₁ᵀ := by
      calc d.H₁ * d.F₁ᵀ = 1 * (d.H₁ * d.F₁ᵀ) := (Matrix.one_mul _).symm
        _ = (d.F₁ * d.H₁ᵀ + d.F₂ * d.H₂ᵀ) * (d.H₁ * d.F₁ᵀ) := by rw [htr_comp]
        _ = d.F₁ * d.H₁ᵀ * d.H₁ * d.F₁ᵀ + d.F₂ * (d.H₂ᵀ * d.H₁) * d.F₁ᵀ := by
            rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
        _ = d.F₁ * d.H₁ᵀ * d.H₁ * d.F₁ᵀ := by
            rw [hH₂H₁, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    rw [hprod]; simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Under `HasSubsystemGainCondition d Khat`, `U ∈ untrackableLearnedSet d Khat Y_d` holds if and
only if `G *ᵥ U = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d`. -/
theorem mem_untrackableLearnedSet_iff_mulVec_eq {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) {Y_d : Fin p → ℝ} {U : Fin q → ℝ} :
    U ∈ untrackableLearnedSet d Khat Y_d ↔ G *ᵥ U = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d := by
  set X₀ : Matrix (Fin q) (Fin p) ℝ := Khat * (d.F₁ᵀ * G * Khat)⁻¹ * d.F₁ᵀ
  have hGX₀ : G * X₀ = d.H₁ * d.F₁ᵀ :=
    G_mul_Khat_mul_inv_mul_F₁_transpose (isUnit_F₁_transpose_mul_G_mul_Khat hK)
  have hGXG : G * (X₀ * G) = G := by rw [← Matrix.mul_assoc, hGX₀, d.H₁_mul_F₁_transpose_mul_G]
  rw [mem_untrackableLearnedSet_iff]; refine ⟨?_, fun hU ↦ ⟨U - X₀ *ᵥ Y_d, ?_⟩⟩
  · rintro ⟨U₀, rfl⟩; rw [untrackableInputLimit_apply]
    change G *ᵥ ((1 - X₀ * G) *ᵥ U₀ + X₀ *ᵥ Y_d) = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hGXG,
      sub_self, zero_mulVec, zero_add, hGX₀]
  · rw [untrackableInputLimit_apply]
    change U = (1 - X₀ * G) *ᵥ (U - X₀ *ᵥ Y_d) + X₀ *ᵥ Y_d
    have hdiff : G *ᵥ (U - X₀ *ᵥ Y_d) = 0 := by rw [mulVec_sub, hU, mulVec_mulVec, hGX₀, sub_self]
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec _ X₀ G, hdiff, mulVec_zero, sub_zero,
      sub_add_cancel]

private lemma transpose_mulVec_eq_zero_iff_H₁_transpose {G : Matrix (Fin p) (Fin q) ℝ}
    (d : ColumnSpaceDecomp G m) (v : Fin p → ℝ) : Gᵀ *ᵥ v = 0 ↔ d.H₁ᵀ *ᵥ v = 0 := by
  refine ⟨fun hG ↦ ?_, fun hH₁ ↦ ?_⟩
  · ext j
    obtain ⟨u, hu⟩ : d.H₁ *ᵥ Pi.single j 1 ∈ LinearMap.range G.mulVecLin := by
      rw [← d.range_H₁]; exact ⟨Pi.single j 1, rfl⟩
    have hdot : v ⬝ᵥ (d.H₁ *ᵥ Pi.single j 1) = 0 := by
      rw [← hu, mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, hG, zero_dotProduct]
    rw [dotProduct_comm] at hdot
    simpa [mulVec, dotProduct, Pi.single_apply, mul_comm] using hdot
  · calc Gᵀ *ᵥ v = (d.H₁ * d.F₁ᵀ * G)ᵀ *ᵥ v := by rw [d.H₁_mul_F₁_transpose_mul_G]
      _ = Gᵀ *ᵥ (d.F₁ *ᵥ (d.H₁ᵀ *ᵥ v)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mulVec_mulVec]
      _ = 0 := by rw [hH₁, mulVec_zero, mulVec_zero]

/-- Pointwise least-squares optimality criterion for a given desired reference `Y_d`:
`untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d` holds if and only if
`(d.H₁ᵀ * d.H₂ * d.F₂ᵀ) *ᵥ Y_d = 0`. -/
theorem untrackableLearnedSet_eq_leastSquaresSet_iff {G : Matrix (Fin p) (Fin q) ℝ}
    {d : ColumnSpaceDecomp G m} {Khat : Matrix (Fin q) (Fin m) ℝ}
    (hK : HasSubsystemGainCondition d Khat) (Y_d : Fin p → ℝ) :
    untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d ↔
      (d.H₁ᵀ * d.H₂ * d.F₂ᵀ) *ᵥ Y_d = 0 := by
  have hproj_sub : Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d = (d.H₂ * d.F₂ᵀ) *ᵥ Y_d := by
    have h1 : (d.H₁ * d.F₁ᵀ + d.H₂ * d.F₂ᵀ) *ᵥ Y_d = Y_d := by
      rw [d.H₁_F₁_add_H₂_F₂, one_mulVec]
    rw [add_mulVec] at h1; exact sub_eq_of_eq_add' h1.symm
  let U₁ : Fin q → ℝ := untrackableInputLimit d Khat Y_d 0
  have hU₁_mem : U₁ ∈ untrackableLearnedSet d Khat Y_d := ⟨0, rfl⟩
  have hGU₁ : G *ᵥ U₁ = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d :=
    (mem_untrackableLearnedSet_iff_mulVec_eq hK).mp hU₁_mem
  refine ⟨fun heq ↦ ?_, fun horth ↦ ?_⟩
  · have hU₁_ls : U₁ ∈ leastSquaresSet G Y_d := heq ▸ hU₁_mem
    have hnorm := isLeastSquaresSolution_iff_normal_eq.mp (mem_leastSquaresSet_iff.mp hU₁_ls)
    have hGT_zero : Gᵀ *ᵥ ((d.H₂ * d.F₂ᵀ) *ᵥ Y_d) = 0 := by
      rw [← hproj_sub, mulVec_sub, ← hGU₁, mulVec_mulVec U₁ Gᵀ G, hnorm, sub_self]
    have hH₁_zero := (transpose_mulVec_eq_zero_iff_H₁_transpose d _).mp hGT_zero
    simpa only [mulVec_mulVec, Matrix.mul_assoc] using hH₁_zero
  · have hH₁_zero : d.H₁ᵀ *ᵥ ((d.H₂ * d.F₂ᵀ) *ᵥ Y_d) = 0 := by
      simpa only [mulVec_mulVec, Matrix.mul_assoc] using horth
    have hGT_zero : Gᵀ *ᵥ (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) = 0 := by
      rw [hproj_sub]; exact (transpose_mulVec_eq_zero_iff_H₁_transpose d _).mpr hH₁_zero
    have hGT_eq : Gᵀ *ᵥ Y_d = (Gᵀ * G) *ᵥ U₁ := by
      rw [← mulVec_mulVec U₁ Gᵀ G, hGU₁]; rw [mulVec_sub] at hGT_zero
      exact sub_eq_zero.mp hGT_zero
    ext U; rw [mem_untrackableLearnedSet_iff_mulVec_eq hK, mem_leastSquaresSet_iff,
      isLeastSquaresSolution_iff_normal_eq, hGT_eq, ← hGU₁]
    refine ⟨fun h ↦ by rw [← mulVec_mulVec U Gᵀ G, ← mulVec_mulVec U₁ Gᵀ G, h], fun h ↦ ?_⟩
    have hdiff : (Gᵀ * G) *ᵥ (U - U₁) = 0 := by rw [mulVec_sub, h, sub_self]
    have hdot : (G *ᵥ (U - U₁)) ⬝ᵥ (G *ᵥ (U - U₁)) = 0 := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec (U - U₁) Gᵀ G, hdiff,
        zero_dotProduct]
    have hsq0 := sq_eq_zero_iff.mp ((sq_euclideanNorm_eq_dotProduct _).trans hdot)
    have hGU_sub : G *ᵥ (U - U₁) = 0 := euclideanNorm_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp (by rwa [← mulVec_sub])

/-- Uniform untrackable-reference optimality criterion: under `HasSubsystemGainCondition d Khat`,
`untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d` holds for all untrackable `Y_d` if and
only if `d.H₁ᵀ * d.H₂ = 0`. -/
theorem forall_not_isTrackable_untrackableLearnedSet_eq_leastSquaresSet_iff
    {G : Matrix (Fin p) (Fin q) ℝ} {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemGainCondition d Khat) :
    (∀ Y_d : Fin p → ℝ, ¬ IsTrackable G Y_d →
      untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d) ↔
      d.H₁ᵀ * d.H₂ = 0 := by
  refine ⟨fun h ↦ ?_, fun horth Y_d _ ↦ ?_⟩
  · ext i j
    let e : Fin (p - m) → ℝ := Pi.single j (1 : ℝ)
    have he_ne : e ≠ 0 := fun h0 ↦ by
      have h1 : (1 : ℝ) = 0 := by simpa [e] using congr_fun h0 j
      exact one_ne_zero h1
    let Y_d : Fin p → ℝ := d.H₂ *ᵥ e
    have hF₂Y : d.F₂ᵀ *ᵥ Y_d = e := by rw [mulVec_mulVec, d.F₂_transpose_mul_H₂, one_mulVec]
    have hnot : ¬ IsTrackable G Y_d := by
      rw [isTrackable_iff_F₂_transpose_mulVec d, hF₂Y]; exact he_ne
    have hzero := (untrackableLearnedSet_eq_leastSquaresSet_iff hK Y_d).mp (h Y_d hnot)
    rw [← mulVec_mulVec Y_d (d.H₁ᵀ * d.H₂) d.F₂ᵀ, hF₂Y] at hzero
    simpa [e, mulVec, dotProduct, Pi.single_apply] using congr_fun hzero i
  · rw [untrackableLearnedSet_eq_leastSquaresSet_iff hK Y_d, horth, Matrix.zero_mul, zero_mulVec]

/-- When `d.H₁ᵀ * d.H₂ = 0`, every converged input `untrackableInputLimit d Khat Y_d U₀` minimizes
the Euclidean residual norm and achieves `euclideanNorm (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d)`. -/
theorem isLeastSquaresSolution_untrackableInputLimit_of_H₁_transpose_mul_H₂_eq_zero
    {G : Matrix (Fin p) (Fin q) ℝ} {d : ColumnSpaceDecomp G m}
    {Khat : Matrix (Fin q) (Fin m) ℝ} (hK : HasSubsystemGainCondition d Khat)
    (horth : d.H₁ᵀ * d.H₂ = 0) (Y_d : Fin p → ℝ) (U₀ : Fin q → ℝ) :
    IsLeastSquaresSolution G Y_d (untrackableInputLimit d Khat Y_d U₀) ∧
      ∀ U : Fin q → ℝ,
        euclideanNorm (Y_d - (d.H₁ * d.F₁ᵀ) *ᵥ Y_d) ≤ euclideanNorm (Y_d - G *ᵥ U) := by
  have heq : untrackableLearnedSet d Khat Y_d = leastSquaresSet G Y_d := by
    rw [untrackableLearnedSet_eq_leastSquaresSet_iff hK Y_d, horth, Matrix.zero_mul, zero_mulVec]
  have hmem : untrackableInputLimit d Khat Y_d U₀ ∈ untrackableLearnedSet d Khat Y_d := ⟨U₀, rfl⟩
  have hls : IsLeastSquaresSolution G Y_d (untrackableInputLimit d Khat Y_d U₀) :=
    mem_leastSquaresSet_iff.mp (heq ▸ hmem)
  have hGU : G *ᵥ untrackableInputLimit d Khat Y_d U₀ = (d.H₁ * d.F₁ᵀ) *ᵥ Y_d :=
    (mem_untrackableLearnedSet_iff_mulVec_eq hK).mp hmem
  exact ⟨hls, fun U ↦ hGU ▸ isLeastSquaresSolution_iff.mp hls U⟩

end UntrackableILCConvergence

end Papers.arxiv_2101_04345
