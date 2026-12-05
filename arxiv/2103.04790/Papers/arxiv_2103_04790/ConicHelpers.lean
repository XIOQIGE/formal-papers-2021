module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Gu, Yanjun Wang, "Distributionally
   Robust Joint Chance-Constrained Programming with Wasserstein Metric", arXiv:2103.04790,
   https://arxiv.org/abs/2103.04790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Convex.Function
import PaperLib.Optimization.WassersteinDRO.ConcaveDuality
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Quadratic Block LMI Helpers and Ellipsoid S-Lemma

Shared linear-matrix-inequality (LMI), quadratic-form convexity, uncertainty-support, and
ellipsoid S-lemma infrastructure supporting the conic reformulations in
`Papers.«arxiv-2103.04790».ConicReformulations` for Yining Gu and Yanjun Wang,
*Distributionally Robust Joint Chance-Constrained Programming with Wasserstein Metric*
(`arXiv:2103.04790`):

- Quadratic nonnegativity ↔ block LMI equivalence `quadLMIBlock_posSemidef_iff` for arbitrary
  (possibly singular or indefinite) symmetric matrices `Q`, together with its ellipsoidal
  specialization `quadLMIBlock_ellip_posSemidef_iff`.
- Quadratic-form convexity and concavity helpers for PSD matrices and affine functions.
- Polyhedral and ellipsoidal uncertainty support sets (`polyhedralSupport`, `ellipsoidalSupport`)
  and quadratic-in-uncertainty constraint functions (`quadConstraint`, `quadWeightedConstraint`,
  `quadWeightMat`, `quadWeightVec`, `quadWeightConst`).
- Unconditional ellipsoid S-lemma (`ellipsoid_s_lemma`) via spectral whitening, orthogonal
  diagonalization, and square-variable concave Slater duality.

## Main declarations

- `Papers.«arxiv-2103.04790».quadLMIBlock`, `Papers.«arxiv-2103.04790».quadLMIBlock_isHermitian`,
  `Papers.«arxiv-2103.04790».quadLMIBlock_quadForm`,
  `Papers.«arxiv-2103.04790».quadLMIBlock_posSemidef_iff`,
  `Papers.«arxiv-2103.04790».quadLMIBlock_ellip_posSemidef_iff`,
  `Papers.«arxiv-2103.04790».quadLMIBlock_add`, `Papers.«arxiv-2103.04790».quadLMIBlock_smul`
- `Papers.«arxiv-2103.04790».trace_mul_vecMulVec_eq_dotProduct`,
  `Papers.«arxiv-2103.04790».dotProduct_mulVec_symm`
- `Papers.«arxiv-2103.04790».convexOn_quadForm_of_posSemidef`,
  `Papers.«arxiv-2103.04790».convexOn_shifted_quadForm_of_posSemidef`,
  `Papers.«arxiv-2103.04790».concaveOn_linear_sub_quadForm`,
  `Papers.«arxiv-2103.04790».convexOn_dotProduct_sub_const`
- `Papers.«arxiv-2103.04790».polyhedralSupport`, `Papers.«arxiv-2103.04790».ellipsoidalSupport`,
  `Papers.«arxiv-2103.04790».quadConstraint`, `Papers.«arxiv-2103.04790».quadWeightedConstraint`,
  `Papers.«arxiv-2103.04790».quadWeightMat`, `Papers.«arxiv-2103.04790».quadWeightVec`,
  `Papers.«arxiv-2103.04790».quadWeightConst`, `Papers.«arxiv-2103.04790».quadWeightedConstraint_eq`
- `Papers.«arxiv-2103.04790».ellipsoid_s_lemma`

## Source correspondence

Anchored to `Manuscript.tex` (`arXiv:2103.04790`):
- Section 3 (Propositions 2–4, lines 451–520) & Appendix A (lines 991–1140):
  block LMI equivalence, polyhedral and ellipsoidal uncertainty supports, quadratic constraint
  decompositions, and the S-lemma duality step.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_04790

open Set Matrix
open scoped Matrix

/-! ### Quadratic nonnegativity and block LMI equivalence -/

section QuadLMIBlock

variable {m : ℕ}

/-- Symmetric `(m + 1) × (m + 1)` block matrix representing the quadratic inequality
`p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) ≤ c` via `Q` in the top-left block, `-(1 / 2) • p` in the off-diagonal
blocks, and `c` in the bottom-right `1 × 1` block. -/
def quadLMIBlock (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ) :
    Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ :=
  Matrix.fromBlocks Q
    (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ -(1 / 2 : ℝ) * p i)
    (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ -(1 / 2 : ℝ) * p j)
    (Matrix.of fun _ _ ↦ c)

theorem quadLMIBlock_def (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ) :
    quadLMIBlock Q p c =
      Matrix.fromBlocks Q
        (Matrix.of fun (i : Fin m) (_ : Fin 1) ↦ -(1 / 2 : ℝ) * p i)
        (Matrix.of fun (_ : Fin 1) (j : Fin m) ↦ -(1 / 2 : ℝ) * p j)
        (Matrix.of fun _ _ ↦ c) := by
  unfold quadLMIBlock; rfl

@[simp]
theorem quadLMIBlock_apply_inl_inl (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ)
    (i j : Fin m) :
    quadLMIBlock Q p c (Sum.inl i) (Sum.inl j) = Q i j := by
  simp [quadLMIBlock_def]

@[simp]
theorem quadLMIBlock_apply_inl_inr (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ)
    (i : Fin m) (j : Fin 1) :
    quadLMIBlock Q p c (Sum.inl i) (Sum.inr j) = -(1 / 2 : ℝ) * p i := by
  simp [quadLMIBlock_def]

@[simp]
theorem quadLMIBlock_apply_inr_inl (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ)
    (i : Fin 1) (j : Fin m) :
    quadLMIBlock Q p c (Sum.inr i) (Sum.inl j) = -(1 / 2 : ℝ) * p j := by
  simp [quadLMIBlock_def]

@[simp]
theorem quadLMIBlock_apply_inr_inr (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ)
    (i j : Fin 1) :
    quadLMIBlock Q p c (Sum.inr i) (Sum.inr j) = c := by
  simp [quadLMIBlock_def]

/-- `quadLMIBlock Q p c` is Hermitian (symmetric) whenever `Qᵀ = Q`. -/
theorem quadLMIBlock_isHermitian {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ = Q)
    (p : Fin m → ℝ) (c : ℝ) :
    (quadLMIBlock Q p c).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Matrix.transpose_apply, quadLMIBlock_apply_inl_inl]
      exact congrFun (congrFun hQ i) j
    | inr j => simp
  | inr i =>
    cases j with
    | inl j => simp
    | inr j => simp

/-- Exact quadratic-form evaluation of `quadLMIBlock Q p c` on `y : Fin m ⊕ Fin 1 → ℝ`. -/
theorem quadLMIBlock_quadForm (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ)
    (y : Fin m ⊕ Fin 1 → ℝ) :
    star y ⬝ᵥ (quadLMIBlock Q p c *ᵥ y) =
      (y ∘ Sum.inl) ⬝ᵥ (Q *ᵥ (y ∘ Sum.inl)) -
        y (Sum.inr 0) * (p ⬝ᵥ (y ∘ Sum.inl)) + c * (y (Sum.inr 0)) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Function.comp_apply, quadLMIBlock_apply_inl_inl, quadLMIBlock_apply_inl_inr,
    quadLMIBlock_apply_inr_inl, quadLMIBlock_apply_inr_inr]
  have h1 : ∑ i : Fin m, y (Sum.inl i) *
      ((∑ j : Fin m, Q i j * y (Sum.inl j)) + -(1 / 2 : ℝ) * p i * y (Sum.inr 0)) =
      (∑ i : Fin m, y (Sum.inl i) * ∑ j : Fin m, Q i j * y (Sum.inl j)) +
        -(1 / 2 : ℝ) * y (Sum.inr 0) * ∑ i : Fin m, p i * y (Sum.inl i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : y (Sum.inr 0) *
      ((∑ j : Fin m, -(1 / 2 : ℝ) * p j * y (Sum.inl j)) + c * y (Sum.inr 0)) =
      -(1 / 2 : ℝ) * y (Sum.inr 0) * (∑ j : Fin m, p j * y (Sum.inl j)) +
        c * (y (Sum.inr 0)) ^ 2 := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · ring
  rw [h1, h2]
  ring

/-- Equivalence between positive semidefiniteness of `quadLMIBlock Q p c` and the global
quadratic inequality `∀ ξ, p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) ≤ c`, valid for every symmetric matrix `Q`
(including singular and indefinite matrices). -/
theorem quadLMIBlock_posSemidef_iff {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ = Q)
    (p : Fin m → ℝ) (c : ℝ) :
    (quadLMIBlock Q p c).PosSemidef ↔ ∀ ξ : Fin m → ℝ, p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) ≤ c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hpsd ξ
    let y : Fin m ⊕ Fin 1 → ℝ := Sum.elim ξ (fun _ ↦ (1 : ℝ))
    have h0 : 0 ≤ star y ⬝ᵥ (quadLMIBlock Q p c *ᵥ y) := hpsd.2 y
    rw [quadLMIBlock_quadForm] at h0
    have hy_inl : y ∘ Sum.inl = ξ := by
      funext i; rfl
    have hy_inr : y (Sum.inr 0) = 1 := rfl
    rw [hy_inl, hy_inr] at h0
    linarith
  · intro h
    refine ⟨quadLMIBlock_isHermitian hQ p c, fun y ↦ ?_⟩
    rw [quadLMIBlock_quadForm]
    set ξ : Fin m → ℝ := y ∘ Sum.inl
    set t : ℝ := y (Sum.inr 0)
    by_cases ht : t = 0
    · rw [ht]
      simp only [zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero]
      by_contra hneg
      push Not at hneg
      set a : ℝ := -(ξ ⬝ᵥ (Q *ᵥ ξ))
      have ha : 0 < a := by linarith
      set s : ℝ := max 1 ((|p ⬝ᵥ ξ| + |c| + 1) / a)
      have hs1 : 1 ≤ s := le_max_left _ _
      have hs0 : 0 < s := by linarith
      have hsa : |p ⬝ᵥ ξ| + |c| + 1 ≤ s * a := by
        have hdiv : (|p ⬝ᵥ ξ| + |c| + 1) / a ≤ s := le_max_right _ _
        exact (div_le_iff₀ ha).mp hdiv
      have hEval := h (s • ξ)
      rw [dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hEval
      have hQuad : s * (p ⬝ᵥ ξ) + s ^ 2 * a ≤ c := by
        have : s * (s * (ξ ⬝ᵥ (Q *ᵥ ξ))) = -(s ^ 2 * a) := by
          dsimp only [a]; ring
        linarith
      have hLower : s * |p ⬝ᵥ ξ| + |c| + 1 ≤ s ^ 2 * a := by
        have h1 : s * (|p ⬝ᵥ ξ| + |c| + 1) ≤ s * (s * a) :=
          mul_le_mul_of_nonneg_left hsa hs0.le
        have h2 : |c| ≤ s * |c| := le_mul_of_one_le_left (abs_nonneg c) hs1
        nlinarith
      have hAbs1 : -(s * |p ⬝ᵥ ξ|) ≤ s * (p ⬝ᵥ ξ) := by
        have := neg_abs_le (p ⬝ᵥ ξ)
        nlinarith
      have hAbs2 : c ≤ |c| := le_abs_self c
      linarith
    · have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      have hEval := h (t⁻¹ • ξ)
      rw [dotProduct_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul] at hEval
      have hMul := mul_le_mul_of_nonneg_left hEval ht2.le
      have hsimp1 : t ^ 2 * (t⁻¹ * (p ⬝ᵥ ξ) - t⁻¹ * (t⁻¹ * (ξ ⬝ᵥ (Q *ᵥ ξ)))) =
          t * (p ⬝ᵥ ξ) - ξ ⬝ᵥ (Q *ᵥ ξ) := by
        field_simp [ht]
      rw [hsimp1] at hMul
      linarith

/-- Linearity of `quadLMIBlock` in `(Q, p, c)` under addition. -/
theorem quadLMIBlock_add (Q₁ Q₂ : Matrix (Fin m) (Fin m) ℝ) (p₁ p₂ : Fin m → ℝ) (c₁ c₂ : ℝ) :
    quadLMIBlock (Q₁ + Q₂) (p₁ + p₂) (c₁ + c₂) =
      quadLMIBlock Q₁ p₁ c₁ + quadLMIBlock Q₂ p₂ c₂ := by
  ext i j
  cases i <;> cases j <;> simp <;> ring

/-- Linearity of `quadLMIBlock` in `(Q, p, c)` under scalar multiplication. -/
theorem quadLMIBlock_smul (a : ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ) (c : ℝ) :
    quadLMIBlock (a • Q) (a • p) (a * c) = a • quadLMIBlock Q p c := by
  ext i j
  cases i <;> cases j <;> simp <;> ring

/-- Trace-quadratic-form identity `Matrix.trace (A * Matrix.vecMulVec ξ ξ) = ξ ⬝ᵥ (A *ᵥ ξ)`. -/
theorem trace_mul_vecMulVec_eq_dotProduct (A : Matrix (Fin m) (Fin m) ℝ) (ξ : Fin m → ℝ) :
    Matrix.trace (A * Matrix.vecMulVec ξ ξ) = ξ ⬝ᵥ (A *ᵥ ξ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Symmetry of the bilinear form `x ⬝ᵥ (Q *ᵥ y)` for a symmetric real matrix `Q`. -/
theorem dotProduct_mulVec_symm {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Qᵀ = Q)
    (x y : Fin m → ℝ) :
    x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  calc
    x ⬝ᵥ (Q *ᵥ y) = (x ᵥ* Q) ⬝ᵥ y := Matrix.dotProduct_mulVec x Q y
    _ = (Qᵀ *ᵥ x) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
    _ = (Q *ᵥ x) ⬝ᵥ y := by rw [hQ]
    _ = y ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _

/-- Equivalence between positive semidefiniteness of the ellipsoidal Lagrangian block LMI and the
global Lagrangian quadratic inequality. -/
theorem quadLMIBlock_ellip_posSemidef_iff {W Q : Matrix (Fin m) (Fin m) ℝ}
    (hWinv : (W⁻¹)ᵀ = W⁻¹) (hQ : Qᵀ = Q) (ξ₀ p : Fin m → ℝ) (u ν : ℝ) :
    (quadLMIBlock (Q + ν • W⁻¹) ((2 * ν) • (W⁻¹ *ᵥ ξ₀) + p)
        (u + ν * (ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) - ν)).PosSemidef ↔
      ∀ ξ : Fin m → ℝ,
        p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) - ν * ((ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1) ≤ u := by
  have hsymm : (Q + ν • W⁻¹)ᵀ = Q + ν • W⁻¹ := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, hQ, hWinv]
  rw [quadLMIBlock_posSemidef_iff hsymm]
  refine forall_congr' fun ξ ↦ ?_
  have hcross : ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ) = ξ ⬝ᵥ (W⁻¹ *ᵥ ξ₀) := dotProduct_mulVec_symm hWinv ξ₀ ξ
  have hcomm : (W⁻¹ *ᵥ ξ₀) ⬝ᵥ ξ = ξ ⬝ᵥ (W⁻¹ *ᵥ ξ₀) := dotProduct_comm _ _
  have hexp : (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) =
      ξ ⬝ᵥ (W⁻¹ *ᵥ ξ) - 2 * (ξ ⬝ᵥ (W⁻¹ *ᵥ ξ₀)) + ξ₀ ⬝ᵥ (W⁻¹ *ᵥ ξ₀) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hcross]
    ring
  rw [hexp, add_dotProduct, smul_dotProduct, smul_eq_mul, hcomm,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Convexity of the quadratic form `ξ ↦ ξ ⬝ᵥ (Q *ᵥ ξ)` on `Set.univ` for any PSD matrix `Q`. -/
theorem convexOn_quadForm_of_posSemidef {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) :
    ConvexOn ℝ Set.univ (fun ξ : Fin m → ℝ ↦ ξ ⬝ᵥ (Q *ᵥ ξ)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hQsymm : Qᵀ = Q := Matrix.isHermitian_iff_isSymm.mp hQ.isHermitian
  have hxy : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := dotProduct_mulVec_symm hQsymm x y
  have hdiff_nn : 0 ≤ (x - y) ⬝ᵥ (Q *ᵥ (x - y)) := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQ).2 (x - y)
  have hdiff_exp : (x - y) ⬝ᵥ (Q *ᵥ (x - y)) =
      x ⬝ᵥ (Q *ᵥ x) - 2 * (x ⬝ᵥ (Q *ᵥ y)) + y ⬝ᵥ (Q *ᵥ y) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, hxy]
    ring
  have hlhs : (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a ^ 2 * (x ⬝ᵥ (Q *ᵥ x)) + 2 * a * b * (x ⬝ᵥ (Q *ᵥ y)) + b ^ 2 * (y ⬝ᵥ (Q *ᵥ y)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hxy]
    ring
  have hid : a * (x ⬝ᵥ (Q *ᵥ x)) + b * (y ⬝ᵥ (Q *ᵥ y)) -
      (a • x + b • y) ⬝ᵥ (Q *ᵥ (a • x + b • y)) =
      a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) := by
    rw [hlhs, hdiff_exp]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hprod : 0 ≤ a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y))) :=
    mul_nonneg (mul_nonneg ha hb) hdiff_nn
  simp only [smul_eq_mul]
  linarith

/-- Convexity of the shifted quadratic form `ξ ↦ (ξ - ξ₀) ⬝ᵥ (Q *ᵥ (ξ - ξ₀)) - 1` on `Set.univ`
for any PSD matrix `Q`. -/
theorem convexOn_shifted_quadForm_of_posSemidef {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (ξ₀ : Fin m → ℝ) :
    ConvexOn ℝ Set.univ (fun ξ : Fin m → ℝ ↦ (ξ - ξ₀) ⬝ᵥ (Q *ᵥ (ξ - ξ₀)) - 1) := by
  have hbase := convexOn_quadForm_of_posSemidef hQ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcomb : a • x + b • y - ξ₀ = a • (x - ξ₀) + b • (y - ξ₀) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    ring
  have hle := hbase.2 (Set.mem_univ (x - ξ₀)) (Set.mem_univ (y - ξ₀)) ha hb hab
  dsimp only at hle ⊢
  rw [hcomb]
  simp only [smul_eq_mul] at hle ⊢
  linarith

/-- Concavity of `ξ ↦ p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ)` on `Set.univ` for any PSD matrix `Q`. -/
theorem concaveOn_linear_sub_quadForm {Q : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef)
    (p : Fin m → ℝ) :
    ConcaveOn ℝ Set.univ (fun ξ : Fin m → ℝ ↦ p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ)) := by
  have hq := (convexOn_quadForm_of_posSemidef hQ).neg
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hle := hq.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  dsimp only [Pi.neg_apply] at hle ⊢
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle ⊢
  linarith

/-- Convexity of the affine functional `ξ ↦ a ⬝ᵥ ξ - d` on `Set.univ`. -/
theorem convexOn_dotProduct_sub_const (a : Fin m → ℝ) (d : ℝ) :
    ConvexOn ℝ Set.univ (fun ξ : Fin m → ℝ ↦ a ⬝ᵥ ξ - d) := by
  refine ⟨convex_univ, fun x _ y _ r s hr hs hrs ↦ ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hs_eq : s = 1 - r := by linarith
  rw [hs_eq]
  linarith

end QuadLMIBlock

/-! ### Polyhedral and ellipsoidal uncertainty supports and quadratic constraints -/

section SupportAndConstraintDefs

variable {n m l T : ℕ}

/-- Polyhedral uncertainty support `{ξ ∈ ℝ^m | ∀ k, a_kᵀ ξ ≤ d_k}`. -/
def polyhedralSupport (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ) : Set (Fin m → ℝ) :=
  {ξ | ∀ k : Fin l, a k ⬝ᵥ ξ ≤ d k}

theorem polyhedralSupport_def (a : Fin l → Fin m → ℝ) (d : Fin l → ℝ) :
    polyhedralSupport a d = {ξ | ∀ k : Fin l, a k ⬝ᵥ ξ ≤ d k} := by
  unfold polyhedralSupport; rfl

@[simp]
theorem mem_polyhedralSupport_iff {a : Fin l → Fin m → ℝ} {d : Fin l → ℝ} {ξ : Fin m → ℝ} :
    ξ ∈ polyhedralSupport a d ↔ ∀ k : Fin l, a k ⬝ᵥ ξ ≤ d k := by
  rw [polyhedralSupport_def, Set.mem_ofPred_eq]

/-- Ellipsoidal uncertainty support `{ξ ∈ ℝ^m | (ξ - ξ₀)ᵀ W⁻¹ (ξ - ξ₀) ≤ 1}`. -/
def ellipsoidalSupport (W : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {ξ | (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) ≤ 1}

theorem ellipsoidalSupport_def (W : Matrix (Fin m) (Fin m) ℝ) (ξ₀ : Fin m → ℝ) :
    ellipsoidalSupport W ξ₀ = {ξ | (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) ≤ 1} := by
  unfold ellipsoidalSupport; rfl

@[simp]
theorem mem_ellipsoidalSupport_iff {W : Matrix (Fin m) (Fin m) ℝ} {ξ₀ ξ : Fin m → ℝ} :
    ξ ∈ ellipsoidalSupport W ξ₀ ↔ (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) ≤ 1 := by
  rw [ellipsoidalSupport_def, Set.mem_ofPred_eq]

/-- Quadratic-in-uncertainty, affine-in-decision constraint function
`f_t(x, ξ) = ξᵀ x + ⟨A^t, ξ ξᵀ⟩ + (b^t)ᵀ x + h^t`. -/
def quadConstraint (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (t : Fin T) (x ξ : Fin m → ℝ) : ℝ :=
  ξ ⬝ᵥ x + Matrix.trace (A t * Matrix.vecMulVec ξ ξ) + b t ⬝ᵥ x + h t

theorem quadConstraint_def (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (t : Fin T) (x ξ : Fin m → ℝ) :
    quadConstraint A b h t x ξ =
      ξ ⬝ᵥ x + Matrix.trace (A t * Matrix.vecMulVec ξ ξ) + b t ⬝ᵥ x + h t := by
  unfold quadConstraint; rfl

@[simp]
theorem quadConstraint_apply (A : Fin T → Matrix (Fin m) (Fin m) ℝ) (b : Fin T → Fin m → ℝ)
    (h : Fin T → ℝ) (t : Fin T) (x ξ : Fin m → ℝ) :
    quadConstraint A b h t x ξ =
      ξ ⬝ᵥ x + Matrix.trace (A t * Matrix.vecMulVec ξ ξ) + b t ⬝ᵥ x + h t :=
  quadConstraint_def ..

/-- Weighted quadratic-in-uncertainty, linear-in-decision constraint function
`f_t(x, ξ) = w_t(ξ)ᵀ x` with `w_{tj}(ξ) = ξᵀ W_{tj} ξ + r_{tj}ᵀ ξ + h_{tj}`. -/
def quadWeightedConstraint (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) : ℝ :=
  (fun j : Fin n ↦ ξ ⬝ᵥ (W_mat t j *ᵥ ξ) + r t j ⬝ᵥ ξ + h t j) ⬝ᵥ x

theorem quadWeightedConstraint_def (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    quadWeightedConstraint W_mat r h t x ξ =
      (fun j : Fin n ↦ ξ ⬝ᵥ (W_mat t j *ᵥ ξ) + r t j ⬝ᵥ ξ + h t j) ⬝ᵥ x := by
  unfold quadWeightedConstraint; rfl

@[simp]
theorem quadWeightedConstraint_apply (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    quadWeightedConstraint W_mat r h t x ξ =
      (fun j : Fin n ↦ ξ ⬝ᵥ (W_mat t j *ᵥ ξ) + r t j ⬝ᵥ ξ + h t j) ⬝ᵥ x :=
  quadWeightedConstraint_def ..

/-- Decision-weighted quadratic matrix `W_t(x) = ∑ j, x_j W_{tj}`. -/
def quadWeightMat (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (t : Fin T) (x : Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑ j : Fin n, x j • W_mat t j

theorem quadWeightMat_def (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (t : Fin T) (x : Fin n → ℝ) :
    quadWeightMat W_mat t x = ∑ j : Fin n, x j • W_mat t j := by
  unfold quadWeightMat; rfl

/-- Decision-weighted linear vector `R_t(x) = ∑ j, x_j r_{tj}`. -/
def quadWeightVec (r : Fin T → Fin n → Fin m → ℝ)
    (t : Fin T) (x : Fin n → ℝ) : Fin m → ℝ :=
  ∑ j : Fin n, x j • r t j

theorem quadWeightVec_def (r : Fin T → Fin n → Fin m → ℝ)
    (t : Fin T) (x : Fin n → ℝ) :
    quadWeightVec r t x = ∑ j : Fin n, x j • r t j := by
  unfold quadWeightVec; rfl

/-- Decision-weighted constant term `H_t(x) = ∑ j, x_j h_{tj}`. -/
def quadWeightConst (h : Fin T → Fin n → ℝ) (t : Fin T) (x : Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, x j * h t j

theorem quadWeightConst_def (h : Fin T → Fin n → ℝ) (t : Fin T) (x : Fin n → ℝ) :
    quadWeightConst h t x = ∑ j : Fin n, x j * h t j := by
  unfold quadWeightConst; rfl

/-- Expansion `f_t(x, ξ) = ξᵀ W_t(x) ξ + R_t(x)ᵀ ξ + H_t(x)`. -/
theorem quadWeightedConstraint_eq (W_mat : Fin T → Fin n → Matrix (Fin m) (Fin m) ℝ)
    (r : Fin T → Fin n → Fin m → ℝ) (h : Fin T → Fin n → ℝ)
    (t : Fin T) (x : Fin n → ℝ) (ξ : Fin m → ℝ) :
    quadWeightedConstraint W_mat r h t x ξ =
      ξ ⬝ᵥ (quadWeightMat W_mat t x *ᵥ ξ) + quadWeightVec r t x ⬝ᵥ ξ +
        quadWeightConst h t x := by
  rw [quadWeightedConstraint_apply, quadWeightMat_def, quadWeightVec_def, quadWeightConst_def,
    Matrix.sum_mulVec, dotProduct_sum, sum_dotProduct, dotProduct]
  have h1 : ∑ j : Fin n, ξ ⬝ᵥ ((x j • W_mat t j) *ᵥ ξ) =
      ∑ j : Fin n, ξ ⬝ᵥ (W_mat t j *ᵥ ξ) * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  have h2 : ∑ j : Fin n, (x j • r t j) ⬝ᵥ ξ = ∑ j : Fin n, r t j ⬝ᵥ ξ * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul, mul_comm]
  have h3 : ∑ j : Fin n, x j * h t j = ∑ j : Fin n, h t j * x j := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end SupportAndConstraintDefs

/-! ### Unconditional ellipsoid S-lemma -/

section EllipsoidSLemma

variable {m : ℕ}

private lemma dotProduct_mulVec_left_transpose (A : Matrix (Fin m) (Fin m) ℝ)
    (x y : Fin m → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (Aᵀ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma mulVec_dotProduct_mulVec (A B : Matrix (Fin m) (Fin m) ℝ) (y : Fin m → ℝ) :
    (A *ᵥ y) ⬝ᵥ (B *ᵥ (A *ᵥ y)) = y ⬝ᵥ ((Aᵀ * B * A) *ᵥ y) := by
  calc
    (A *ᵥ y) ⬝ᵥ (B *ᵥ (A *ᵥ y)) = (A *ᵥ y) ⬝ᵥ ((B * A) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = ((B * A) *ᵥ y) ⬝ᵥ (A *ᵥ y) := dotProduct_comm _ _
    _ = (Aᵀ *ᵥ ((B * A) *ᵥ y)) ⬝ᵥ y := dotProduct_mulVec_left_transpose A _ y
    _ = y ⬝ᵥ (Aᵀ *ᵥ ((B * A) *ᵥ y)) := dotProduct_comm _ _
    _ = y ⬝ᵥ ((Aᵀ * (B * A)) *ᵥ y) := by rw [Matrix.mulVec_mulVec]
    _ = y ⬝ᵥ ((Aᵀ * B * A) *ᵥ y) := by rw [Matrix.mul_assoc]

private lemma real_unitary_mul_transpose {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℝ) :
    U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h1 h2
  exact ⟨h1, h2⟩

private lemma real_spectral_eq {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) *
      Matrix.diagonal hA.eigenvalues *
      (hA.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
  have hspec := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hspec
  simpa [Function.comp_def] using hspec

/-- **Ellipsoid S-lemma**: for any positive definite matrix `W` and any symmetric (possibly
indefinite or singular) matrix `Q`, a quadratic function `pᵀ ξ - ξᵀ Q ξ` is bounded above by `u`
on the ellipsoid `{(ξ - ξ₀)ᵀ W⁻¹ (ξ - ξ₀) ≤ 1}` if and only if there exists `ν ≥ 0` certifying
the global Lagrangian upper bound on all of `ℝ^m`. -/
theorem ellipsoid_s_lemma {W Q : Matrix (Fin m) (Fin m) ℝ} (hW : W.PosDef) (hQ : Qᵀ = Q)
    (ξ₀ p : Fin m → ℝ) (u : ℝ) :
    (∀ ξ ∈ ellipsoidalSupport W ξ₀, p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) ≤ u) ↔
      ∃ ν : ℝ, 0 ≤ ν ∧
        ∀ ξ : Fin m → ℝ,
          p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) - ν * ((ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1) ≤ u := by
  constructor
  · intro h
    -- Step 1: Spectral whitening of `W ≻ 0` via `L = U diag(√μ)` so `Lᵀ W⁻¹ L = 1`.
    have hWherm : W.IsHermitian := hW.isHermitian
    set U : Matrix (Fin m) (Fin m) ℝ := (hWherm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    set μ : Fin m → ℝ := hWherm.eigenvalues
    have hU : U * Uᵀ = 1 ∧ Uᵀ * U = 1 := real_unitary_mul_transpose hWherm.eigenvectorUnitary.2
    have hμ : ∀ i : Fin m, 0 < μ i := fun i ↦ hW.eigenvalues_pos i
    have hWspec : W = U * Matrix.diagonal μ * Uᵀ := real_spectral_eq hWherm
    set L : Matrix (Fin m) (Fin m) ℝ := U * Matrix.diagonal (fun i ↦ √(μ i))
    set Linv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i ↦ (√(μ i))⁻¹) * Uᵀ
    have hL_LT : L * Lᵀ = W := by
      dsimp only [L]
      rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hsq : (fun i : Fin m ↦ √(μ i) * √(μ i)) = μ := by
        funext i
        exact Real.mul_self_sqrt (hμ i).le
      rw [hsq, ← Matrix.mul_assoc, hWspec]
    have hL_Linv : L * Linv = 1 := by
      dsimp only [L, Linv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin m ↦ √(μ i) * (√(μ i))⁻¹) = fun _ ↦ (1 : ℝ) := by
        funext i
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hμ i)).ne'
      rw [h1, Matrix.diagonal_one, Matrix.one_mul, hU.1]
    have hLinv_L : Linv * L = 1 := by
      dsimp only [L, Linv]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU.2, Matrix.one_mul,
        Matrix.diagonal_mul_diagonal]
      have h1 : (fun i : Fin m ↦ (√(μ i))⁻¹ * √(μ i)) = fun _ ↦ (1 : ℝ) := by
        funext i
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hμ i)).ne'
      rw [h1, Matrix.diagonal_one]
    have hWdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
    have hWinv_eq : W⁻¹ = Linvᵀ * Linv := by
      have hleft : (Linvᵀ * Linv) * W = 1 := by
        calc
          (Linvᵀ * Linv) * W = Linvᵀ * Linv * (L * Lᵀ) := by rw [hL_LT]
          _ = Linvᵀ * (Linv * L) * Lᵀ := by simp only [Matrix.mul_assoc]
          _ = Linvᵀ * Lᵀ := by rw [hLinv_L, Matrix.mul_one]
          _ = (L * Linv)ᵀ := (Matrix.transpose_mul L Linv).symm
          _ = 1 := by rw [hL_Linv, Matrix.transpose_one]
      calc
        W⁻¹ = 1 * W⁻¹ := (Matrix.one_mul _).symm
        _ = ((Linvᵀ * Linv) * W) * W⁻¹ := by rw [hleft]
        _ = (Linvᵀ * Linv) * (W * W⁻¹) := by rw [Matrix.mul_assoc]
        _ = Linvᵀ * Linv := by rw [Matrix.mul_nonsing_inv W hWdet, Matrix.mul_one]
    have hLT_Winv_L : Lᵀ * W⁻¹ * L = 1 := by
      calc
        Lᵀ * W⁻¹ * L = Lᵀ * (Linvᵀ * Linv) * L := by rw [hWinv_eq]
        _ = (Lᵀ * Linvᵀ) * (Linv * L) := by simp only [Matrix.mul_assoc]
        _ = (Linv * L)ᵀ * (Linv * L) := by rw [← Matrix.transpose_mul Linv L]
        _ = 1 := by rw [hLinv_L, Matrix.transpose_one, Matrix.one_mul]
    -- Step 2: Shift and whiten the quadratic form to `M = Lᵀ Q L`.
    set M : Matrix (Fin m) (Fin m) ℝ := Lᵀ * Q * L
    have hMsymm : Mᵀ = M := by
      dsimp only [M]
      rw [Matrix.transpose_mul (Lᵀ * Q) L, Matrix.transpose_mul Lᵀ Q,
        Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
    set p₁ : Fin m → ℝ := Lᵀ *ᵥ (p - (2 : ℝ) • (Q *ᵥ ξ₀))
    set c₁ : ℝ := p ⬝ᵥ ξ₀ - ξ₀ ⬝ᵥ (Q *ᵥ ξ₀)
    have hquad_y : ∀ y : Fin m → ℝ,
        p ⬝ᵥ (ξ₀ + L *ᵥ y) - (ξ₀ + L *ᵥ y) ⬝ᵥ (Q *ᵥ (ξ₀ + L *ᵥ y)) =
          p₁ ⬝ᵥ y - y ⬝ᵥ (M *ᵥ y) + c₁ := by
      intro y
      have hcross : ξ₀ ⬝ᵥ (Q *ᵥ (L *ᵥ y)) = (L *ᵥ y) ⬝ᵥ (Q *ᵥ ξ₀) :=
        dotProduct_mulVec_symm hQ ξ₀ (L *ᵥ y)
      have hcomm1 : (L *ᵥ y) ⬝ᵥ (Q *ᵥ ξ₀) = (Q *ᵥ ξ₀) ⬝ᵥ (L *ᵥ y) := dotProduct_comm _ _
      have hp1 : p₁ ⬝ᵥ y = p ⬝ᵥ (L *ᵥ y) - 2 * ((Q *ᵥ ξ₀) ⬝ᵥ (L *ᵥ y)) := by
        dsimp only [p₁]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
          ← dotProduct_mulVec_left_transpose, ← dotProduct_mulVec_left_transpose]
      have hMquad : y ⬝ᵥ (M *ᵥ y) = (L *ᵥ y) ⬝ᵥ (Q *ᵥ (L *ᵥ y)) :=
        (mulVec_dotProduct_mulVec L Q y).symm
      rw [hp1, hMquad]
      simp only [dotProduct_add, add_dotProduct, Matrix.mulVec_add, hcross, hcomm1]
      dsimp only [c₁]
      ring
    have hellip_y : ∀ y : Fin m → ℝ,
        (ξ₀ + L *ᵥ y - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ₀ + L *ᵥ y - ξ₀)) = y ⬝ᵥ y := by
      intro y
      rw [add_sub_cancel_left, mulVec_dotProduct_mulVec, hLT_Winv_L, Matrix.one_mulVec]
    -- Step 3: Orthogonal diagonalization of `M = V diag(lam) Vᵀ`.
    have hMherm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hMsymm
    set V : Matrix (Fin m) (Fin m) ℝ := (hMherm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ)
    set lam : Fin m → ℝ := hMherm.eigenvalues
    have hV : V * Vᵀ = 1 ∧ Vᵀ * V = 1 := real_unitary_mul_transpose hMherm.eigenvectorUnitary.2
    have hMspec : M = V * Matrix.diagonal lam * Vᵀ := real_spectral_eq hMherm
    have hVT_M_V : Vᵀ * M * V = Matrix.diagonal lam := by
      calc
        Vᵀ * M * V = Vᵀ * (V * Matrix.diagonal lam * Vᵀ) * V := by rw [hMspec]
        _ = (Vᵀ * V) * Matrix.diagonal lam * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal lam := by rw [hV.2, Matrix.one_mul, Matrix.mul_one]
    set d : Fin m → ℝ := Vᵀ *ᵥ p₁
    have hquad_z : ∀ z : Fin m → ℝ,
        p₁ ⬝ᵥ (V *ᵥ z) - (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) =
          ∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2) := by
      intro z
      have hlin : p₁ ⬝ᵥ (V *ᵥ z) = ∑ i : Fin m, d i * z i := by
        rw [dotProduct_mulVec_left_transpose V p₁ z]
        rfl
      have hq : (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) = ∑ i : Fin m, lam i * (z i) ^ 2 := by
        rw [mulVec_dotProduct_mulVec, hVT_M_V, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mulVec_diagonal]
        ring
      rw [hlin, hq, ← Finset.sum_sub_distrib]
    have hnorm_z : ∀ z : Fin m → ℝ, (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = ∑ i : Fin m, (z i) ^ 2 := by
      intro z
      calc
        (V *ᵥ z) ⬝ᵥ (V *ᵥ z) = (V *ᵥ z) ⬝ᵥ (1 *ᵥ (V *ᵥ z)) := by rw [Matrix.one_mulVec]
        _ = z ⬝ᵥ ((Vᵀ * 1 * V) *ᵥ z) := mulVec_dotProduct_mulVec V 1 z
        _ = z ⬝ᵥ z := by rw [Matrix.mul_one, hV.2, Matrix.one_mulVec]
        _ = ∑ i : Fin m, (z i) ^ 2 := by
          rw [dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ (sq (z i)).symm
    have hz_bound : ∀ z : Fin m → ℝ, (∑ i : Fin m, (z i) ^ 2) ≤ 1 →
        ∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2) ≤ u - c₁ := by
      intro z hz
      set y := V *ᵥ z
      set ξ := ξ₀ + L *ᵥ y
      have hξmem : ξ ∈ ellipsoidalSupport W ξ₀ := by
        rw [mem_ellipsoidalSupport_iff]
        dsimp only [ξ]
        rw [hellip_y, hnorm_z]
        exact hz
      have hle := h ξ hξmem
      dsimp only [ξ] at hle
      rw [hquad_y, hquad_z] at hle
      linarith
    -- Step 4: Square-variable concave Slater duality on `C = {s | ∀ i, 0 ≤ s i}`.
    let C : Set (Fin m → ℝ) := {s | ∀ i : Fin m, 0 ≤ s i}
    have hC : Convex ℝ C := by
      intro s hs t ht a b ha hb _ i
      exact add_nonneg (mul_nonneg ha (hs i)) (mul_nonneg hb (ht i))
    let h₀ : (Fin m → ℝ) → ℝ := fun s ↦ ∑ i : Fin m, (|d i| * √(s i) - lam i * s i)
    let g : (Fin m → ℝ) → ℝ := fun s ↦ (∑ i : Fin m, s i) - 1
    have hh₀ : ConcaveOn ℝ C h₀ := by
      refine ⟨hC, fun s hs t ht a b ha hb hab ↦ ?_⟩
      dsimp only [h₀]
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsqrt := Real.strictConcaveOn_sqrt.concaveOn.2
        (Set.mem_Ici.mpr (hs i)) (Set.mem_Ici.mpr (ht i)) ha hb hab
      simp only [smul_eq_mul] at hsqrt
      have hmul := mul_le_mul_of_nonneg_left hsqrt (abs_nonneg (d i))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    have hg : ConvexOn ℝ C g := by
      refine ⟨hC, fun s _ t _ a b _ _ hab ↦ ?_⟩
      dsimp only [g]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]
      linarith
    have hsl : ∃ s₀ ∈ C, g s₀ < 0 := by
      refine ⟨0, fun _ ↦ le_rfl, ?_⟩
      dsimp only [g]
      simp
    have hM_s : ∀ s ∈ C, g s ≤ 0 → h₀ s ≤ u - c₁ := by
      intro s hs hgs
      let z : Fin m → ℝ := fun i ↦ (if 0 ≤ d i then (1 : ℝ) else -1) * √(s i)
      have hz_sq : ∀ i : Fin m, (z i) ^ 2 = s i := by
        intro i
        dsimp only [z]
        split_ifs <;> simp [Real.sq_sqrt (hs i)]
      have hz_lin : ∀ i : Fin m, d i * z i = |d i| * √(s i) := by
        intro i
        dsimp only [z]
        split_ifs with hdi
        · rw [abs_of_nonneg hdi]; ring
        · push Not at hdi; rw [abs_of_neg hdi]; ring
      have hz_norm : (∑ i : Fin m, (z i) ^ 2) ≤ 1 := by
        have hsum : ∑ i : Fin m, (z i) ^ 2 = ∑ i : Fin m, s i :=
          Finset.sum_congr rfl fun i _ ↦ hz_sq i
        rw [hsum]
        dsimp only [g] at hgs
        linarith
      have hle := hz_bound z hz_norm
      have heq : h₀ s = ∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2) := by
        dsimp only [h₀]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hz_lin i, hz_sq i]
      rwa [heq]
    obtain ⟨ν, hν_nn, hν_le⟩ :=
      Optimization.exists_lagrangeMultiplier_single_sup hC hh₀ hg hsl hM_s
    -- Step 5: Map back to arbitrary `ξ : Fin m → ℝ`.
    refine ⟨ν, hν_nn, fun ξ ↦ ?_⟩
    set y : Fin m → ℝ := Linv *ᵥ (ξ - ξ₀)
    set z : Fin m → ℝ := Vᵀ *ᵥ y
    set s : Fin m → ℝ := fun i ↦ (z i) ^ 2
    have hξ_eq : ξ₀ + L *ᵥ y = ξ := by
      dsimp only [y]
      rw [Matrix.mulVec_mulVec, hL_Linv, Matrix.one_mulVec, add_sub_cancel]
    have hy_eq : V *ᵥ z = y := by
      dsimp only [z]
      rw [Matrix.mulVec_mulVec, hV.1, Matrix.one_mulVec]
    have hsC : s ∈ C := fun i ↦ sq_nonneg (z i)
    have hduality := hν_le s hsC
    dsimp only [h₀, g, s] at hduality
    have hdom : ∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2) ≤
        ∑ i : Fin m, (|d i| * √((z i) ^ 2) - lam i * (z i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.sqrt_sq_eq_abs]
      have h1 : d i * z i ≤ |d i| * |z i| := by
        rw [← abs_mul]
        exact le_abs_self _
      linarith
    have hquad_back : p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ) =
        (∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2)) + c₁ := by
      calc
        p ⬝ᵥ ξ - ξ ⬝ᵥ (Q *ᵥ ξ)
            = p ⬝ᵥ (ξ₀ + L *ᵥ y) - (ξ₀ + L *ᵥ y) ⬝ᵥ (Q *ᵥ (ξ₀ + L *ᵥ y)) := by rw [hξ_eq]
        _ = p₁ ⬝ᵥ y - y ⬝ᵥ (M *ᵥ y) + c₁ := hquad_y y
        _ = p₁ ⬝ᵥ (V *ᵥ z) - (V *ᵥ z) ⬝ᵥ (M *ᵥ (V *ᵥ z)) + c₁ := by rw [hy_eq]
        _ = (∑ i : Fin m, (d i * z i - lam i * (z i) ^ 2)) + c₁ := by rw [hquad_z]
    have hellip_back : (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) = ∑ i : Fin m, (z i) ^ 2 := by
      calc
        (ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀))
            = (ξ₀ + L *ᵥ y - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ₀ + L *ᵥ y - ξ₀)) := by rw [hξ_eq]
        _ = y ⬝ᵥ y := hellip_y y
        _ = (V *ᵥ z) ⬝ᵥ (V *ᵥ z) := by rw [hy_eq]
        _ = ∑ i : Fin m, (z i) ^ 2 := hnorm_z z
    rw [hquad_back, hellip_back]
    linarith
  · rintro ⟨ν, hν_nn, hν_le⟩ ξ hξ
    rw [mem_ellipsoidalSupport_iff] at hξ
    have hpt := hν_le ξ
    have hpen : ν * ((ξ - ξ₀) ⬝ᵥ (W⁻¹ *ᵥ (ξ - ξ₀)) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hν_nn (by linarith)
    linarith

end EllipsoidSLemma

end Papers.arxiv_2103_04790

end
