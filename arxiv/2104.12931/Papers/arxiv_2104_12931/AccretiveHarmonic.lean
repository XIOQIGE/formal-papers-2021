module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamid Reza Moradi, Shigeru Furuichi,
   Mohammad Sababheh, "Some Operator Inequalities via Convexity", arXiv:2104.12931,
   https://arxiv.org/abs/2104.12931. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Heinz
public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.Sectorial
public import PaperLib.Analysis.Matrix.WeightedGeometricMean
public import Papers.arxiv_2104_12931.ConvexityAndMeans
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Accretive and Sectorial Harmonic Mean Inequalities and Theorem 2.3

This module establishes the matrix-analytic foundations for strictly accretive and sectorial
weighted harmonic means together with Theorem 2.3 of *Some operator inequalities via convexity*
by Hamid Reza Moradi, Shigeru Furuichi, and Mohammad Sababheh (`arXiv:2104.12931v1`):

* **Cartesian inverse and Mathias convexity**: the congruence identity
  `C⁻¹.cartesianRe = C⁻¹ * C.cartesianRe * (Cᴴ)⁻¹`, the quadratic-over-linear representation
  `(C⁻¹.cartesianRe)⁻¹ = C.cartesianRe + Matrix.quadOverLin C.cartesianIm C.cartesianRe`, and
  Mathias's operator convexity theorem for `C ↦ (C⁻¹.cartesianRe)⁻¹` on strictly accretive
  matrices.
* **Accretive weighted harmonic mean**: strict accretivity, endpoint identities, the Raïssouli–
  Moslehian–Furuichi / Bedrani–Kittaneh–Sababheh inequality
  `(ℜ A) !_t (ℜ B) ≤ ℜ (A !_t B)`, and continuity of `t ↦ A !_t B` on `[0, 1]`.
* **Sectorial bounds**: invariance of sectoriality under inversion, convex combinations, and
  weighted harmonic means, the tangent-squared quadratic-over-linear bound, and the reverse
  secant-squared harmonic mean inequality `ℜ (A !_t B) ≤ sec²(α) ((ℜ A) !_t (ℜ B))`.
* **Theorem 2.3**: Dragomir's convexity refinement applied to `t ↦ (ℜ ((1 - t) A⁻¹ + t B⁻¹)⁻¹)⁻¹`,
  yielding the two-sided Loewner chain between `(ℜ A) !_t (ℜ B)` and `ℜ (A !_t B)`, together with
  positive definiteness and continuity of the interpolating matrix and a concrete non-commuting
  non-Hermitian `2 × 2` sectorial witness.

All proofs proceed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex InnerProductSpace Matrix Set Topology
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2104_12931

section BasicHelpers

variable {n : Type*}

private lemma real_smul_eq_complex_smul (a : ℝ) (C : Matrix n n ℂ) : a • C = (a : ℂ) • C := by
  ext i j; simp [Complex.real_smul]

private lemma conjTranspose_real_smul (a : ℝ) (C : Matrix n n ℂ) : (a • C)ᴴ = a • Cᴴ := by
  ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]

private lemma cartesianRe_real_smul (a : ℝ) (C : Matrix n n ℂ) :
    (a • C).cartesianRe = a • C.cartesianRe := by
  rw [Matrix.cartesianRe_def, Matrix.cartesianRe_def, conjTranspose_real_smul, ← smul_add,
    smul_comm]

private lemma cartesianIm_real_smul (a : ℝ) (C : Matrix n n ℂ) :
    (a • C).cartesianIm = a • C.cartesianIm := by
  rw [Matrix.cartesianIm_def, Matrix.cartesianIm_def, conjTranspose_real_smul, ← smul_sub,
    smul_comm]

private lemma isHermitian_real_smul {A : Matrix n n ℂ} (hA : A.IsHermitian) (a : ℝ) :
    (a • A).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_real_smul, hA.eq]

private lemma cartesianRe_eq_self_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    A.cartesianRe = A := by
  rw [Matrix.cartesianRe_def, hA.eq, ← two_smul ℂ, smul_smul,
    show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]

private lemma posDef_convex_comb {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((1 - t) • A + t • B).PosDef := by
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using hA
  · rcases eq_or_lt_of_le h1t with h1t0 | h1t_pos
    · have ht1 : t = 1 := by linarith
      subst ht1; simpa using hB
    · exact (hA.smul h1t_pos).add (hB.smul ht_pos)

private lemma posDef_of_le {A B : Matrix n n ℂ} (hA : A.PosDef) (hAB : A ≤ B) : B.PosDef := by
  have hB : B = A + (B - A) := by abel
  rw [hB]
  exact hA.add_posSemidef (Matrix.le_iff.mp hAB)

private lemma smul_le_smul_real {A B : Matrix n n ℂ} {c : ℝ} (hc : 0 ≤ c) (hAB : A ≤ B) :
    c • A ≤ c • B := by
  rw [Matrix.le_iff] at hAB ⊢
  rw [← smul_sub]
  exact hAB.smul hc

end BasicHelpers

section FiniteHelpers

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_of_isUnit {C : Matrix n n ℂ} (hC : IsUnit C) : C * C⁻¹ = 1 :=
  Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)

private lemma inv_mul_of_isUnit {C : Matrix n n ℂ} (hC : IsUnit C) : C⁻¹ * C = 1 :=
  Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det C).mp hC)

private lemma inv_inv_of_isUnit {C : Matrix n n ℂ} (hC : IsUnit C) : (C⁻¹)⁻¹ = C :=
  Matrix.nonsing_inv_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).mp hC)

private lemma isUnit_conjTranspose_of_isUnit {C : Matrix n n ℂ} (hC : IsUnit C) :
    IsUnit Cᴴ := by
  simpa [Matrix.star_eq_conjTranspose] using hC.star

private lemma real_smul_inv_eq {r : ℝ} (hr : r ≠ 0) {C : Matrix n n ℂ} (hC : IsUnit C) :
    (r • C)⁻¹ = r⁻¹ • C⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hr, one_smul,
    mul_inv_of_isUnit hC]

private lemma inner_toEuclideanLin_real_smul_add (a b : ℝ) (A B : Matrix n n ℂ)
    (x : EuclideanSpace ℂ n) :
    ⟪x, (a • A + b • B).toEuclideanLin x⟫_ℂ =
      (a : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ + (b : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ := by
  rw [real_smul_eq_complex_smul a A, real_smul_eq_complex_smul b B, map_add, map_smul, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, inner_smul_right]

private lemma re_inner_real_smul_add (a b : ℝ) (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, (a • A + b • B).toEuclideanLin x⟫_ℂ =
      a * RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ + b * RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ := by
  rw [inner_toEuclideanLin_real_smul_add]
  simp [Complex.mul_re]

private lemma le_of_re_inner_le {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ x : EuclideanSpace ℂ n,
      RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ) :
    A ≤ B := by
  rw [Matrix.le_iff, ← cartesianRe_eq_self_of_isHermitian (hB.sub hA),
    Matrix.posSemidef_cartesianRe_iff_isAccretive, Matrix.isAccretive_iff]
  intro x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub]
  exact sub_nonneg.mpr (h x)

private lemma re_inner_le_of_le {A B : Matrix n n ℂ} (hAB : A ≤ B) (x : EuclideanSpace ℂ n) :
    RCLike.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ RCLike.re ⟪x, B.toEuclideanLin x⟫_ℂ := by
  have hpsd : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  rw [← cartesianRe_eq_self_of_isHermitian hpsd.isHermitian,
    Matrix.posSemidef_cartesianRe_iff_isAccretive, Matrix.isAccretive_iff] at hpsd
  have hx := hpsd x
  rw [map_sub, LinearMap.sub_apply, inner_sub_right, map_sub] at hx
  linarith

private lemma continuousOn_matrix_inv {s : Set ℝ} {f : ℝ → Matrix n n ℂ}
    (hf : ContinuousOn f s) (hu : ∀ t ∈ s, IsUnit (f t)) :
    ContinuousOn (fun t ↦ (f t)⁻¹) s := by
  have hdet : ContinuousOn (fun t ↦ (f t).det) s :=
    (continuous_id.matrix_det (n := n) (R := ℂ)).comp_continuousOn hf
  have hadj : ContinuousOn (fun t ↦ (f t).adjugate) s :=
    (continuous_id.matrix_adjugate (n := n) (R := ℂ)).comp_continuousOn hf
  have hinv : ContinuousOn (fun t ↦ ((f t).det)⁻¹) s :=
    hdet.inv₀ fun t ht ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hu t ht)).ne_zero
  have heq : EqOn (fun t ↦ (f t)⁻¹) (fun t ↦ ((f t).det)⁻¹ • (f t).adjugate) s := fun t _ ↦ by
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (hinv.smul hadj).congr heq

end FiniteHelpers

/-! ### Section 1: Cartesian Inverse and Mathias Convexity -/

section MathiasConvexity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Congruence identity for the Cartesian real part of the inverse of a strictly accretive matrix:
$\Re(C^{-1}) = C^{-1} (\Re C) (C^*)^{-1}$. -/
theorem cartesianRe_inv_eq_mul_cartesianRe_mul {C : Matrix n n ℂ}
    (hC : C.IsStrictlyAccretive) :
    C⁻¹.cartesianRe = C⁻¹ * C.cartesianRe * (Cᴴ)⁻¹ := by
  have hu : IsUnit C := hC.isUnit
  have huH : IsUnit Cᴴ := isUnit_conjTranspose_of_isUnit hu
  have hmul : C⁻¹ * C.cartesianRe * (Cᴴ)⁻¹ = (1 / 2 : ℂ) • ((Cᴴ)⁻¹ + C⁻¹) := by
    rw [Matrix.cartesianRe_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc C⁻¹ C (Cᴴ)⁻¹, ← Matrix.mul_assoc C⁻¹ C, inv_mul_of_isUnit hu,
      Matrix.one_mul, Matrix.mul_assoc C⁻¹ Cᴴ (Cᴴ)⁻¹, mul_inv_of_isUnit huH, Matrix.mul_one]
  rw [hmul, add_comm, ← Matrix.conjTranspose_nonsing_inv, ← Matrix.cartesianRe_def]

/-- The Cartesian real part of the inverse of a strictly accretive matrix is positive definite. -/
theorem posDef_cartesianRe_inv {C : Matrix n n ℂ} (hC : C.IsStrictlyAccretive) :
    C⁻¹.cartesianRe.PosDef :=
  Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hC.inv

private lemma cartesianRe_inv_inv_eq_conjTranspose_mul {C : Matrix n n ℂ}
    (hC : C.IsStrictlyAccretive) :
    (C⁻¹.cartesianRe)⁻¹ = Cᴴ * C.cartesianRe⁻¹ * C := by
  have huC : IsUnit C := hC.isUnit
  have huH : IsUnit Cᴴ := isUnit_conjTranspose_of_isUnit huC
  have huRe : IsUnit C.cartesianRe :=
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hC).isUnit
  rw [cartesianRe_inv_eq_mul_cartesianRe_mul hC]
  apply Matrix.inv_eq_right_inv
  calc C⁻¹ * C.cartesianRe * (Cᴴ)⁻¹ * (Cᴴ * C.cartesianRe⁻¹ * C)
      = C⁻¹ * (C.cartesianRe * (((Cᴴ)⁻¹ * Cᴴ) * C.cartesianRe⁻¹)) * C := by
          simp only [Matrix.mul_assoc]
    _ = C⁻¹ * C := by
          rw [inv_mul_of_isUnit huH, Matrix.one_mul, mul_inv_of_isUnit huRe, Matrix.mul_one]
    _ = 1 := inv_mul_of_isUnit huC

/-- Quadratic-over-linear formula for the inverse of the Cartesian real part of `C⁻¹`:
$$(\Re(C^{-1}))^{-1} = \Re C + (\Im C)(\Re C)^{-1}(\Im C).$$ -/
theorem cartesianRe_inv_inv_eq_add_quadOverLin {C : Matrix n n ℂ}
    (hC : C.IsStrictlyAccretive) :
    (C⁻¹.cartesianRe)⁻¹ = C.cartesianRe + Matrix.quadOverLin C.cartesianIm C.cartesianRe := by
  have huRe : IsUnit C.cartesianRe :=
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hC).isUnit
  set H := C.cartesianRe
  set K := C.cartesianIm
  have hC_eq : C = H + Complex.I • K := C.cartesianRe_add_I_smul_cartesianIm.symm
  have hCH_eq : Cᴴ = H - Complex.I • K := by
    have h1 := congr_arg Matrix.conjTranspose hC_eq
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, C.isHermitian_cartesianRe.eq,
      C.isHermitian_cartesianIm.eq, Complex.star_def, Complex.conj_I, neg_smul,
      ← sub_eq_add_neg] at h1
    exact h1
  have hI2 : Complex.I • (Complex.I • (K * H⁻¹ * K)) = -(K * H⁻¹ * K) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [cartesianRe_inv_inv_eq_conjTranspose_mul hC, Matrix.quadOverLin_def,
    C.isHermitian_cartesianIm.eq]
  change Cᴴ * H⁻¹ * C = H + K * H⁻¹ * K
  rw [hCH_eq, hC_eq]
  calc (H - Complex.I • K) * H⁻¹ * (H + Complex.I • K)
      = (1 - Complex.I • (K * H⁻¹)) * (H + Complex.I • K) := by
          rw [Matrix.sub_mul, Matrix.smul_mul, mul_inv_of_isUnit huRe]
    _ = H + Complex.I • K - Complex.I • (K * H⁻¹ * H) -
          Complex.I • (Complex.I • (K * H⁻¹ * K)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_smul, sub_add_eq_sub_sub]
    _ = H + Complex.I • K - Complex.I • K - -(K * H⁻¹ * K) := by
          rw [Matrix.mul_assoc K H⁻¹ H, inv_mul_of_isUnit huRe, Matrix.mul_one, hI2]
    _ = H + K * H⁻¹ * K := by abel

/-- For any strictly accretive matrix `C`, `(ℜ(C⁻¹))⁻¹` is positive definite. -/
theorem posDef_cartesianRe_inv_inv {C : Matrix n n ℂ} (hC : C.IsStrictlyAccretive) :
    ((C⁻¹).cartesianRe)⁻¹.PosDef :=
  (posDef_cartesianRe_inv hC).inv

/-- Any convex combination of strictly accretive matrices is strictly accretive. -/
theorem isStrictlyAccretive_convex_comb {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B).IsStrictlyAccretive := by
  rw [Matrix.isStrictlyAccretive_iff] at hA hB ⊢
  intro x hx
  rw [re_inner_real_smul_add]
  have h1 := hA x hx
  have h2 := hB x hx
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using h1
  · nlinarith [ht.2]

/-- **Mathias's convexity theorem**: for strictly accretive matrices `A, B` and `t ∈ [0, 1]`,
$$(\Re(((1 - t) A + t B)^{-1}))^{-1} \le (1 - t) (\Re(A^{-1}))^{-1} + t (\Re(B^{-1}))^{-1}.$$ -/
theorem cartesianRe_inv_inv_convex {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((((1 - t) • A + t • B)⁻¹).cartesianRe)⁻¹ ≤
      (1 - t) • ((A⁻¹).cartesianRe)⁻¹ + t • ((B⁻¹).cartesianRe)⁻¹ := by
  have hC := isStrictlyAccretive_convex_comb hA hB ht
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  rw [cartesianRe_inv_inv_eq_add_quadOverLin hC, cartesianRe_inv_inv_eq_add_quadOverLin hA,
    cartesianRe_inv_inv_eq_add_quadOverLin hB, Matrix.cartesianRe_add, Matrix.cartesianIm_add,
    cartesianRe_real_smul, cartesianRe_real_smul, cartesianIm_real_smul, cartesianIm_real_smul]
  have hq := (Matrix.quadOverLin_one_sub_smul_add_smul_le A.cartesianIm B.cartesianIm
    hAre hBre ht).2
  have hle := add_le_add_right hq ((1 - t) • A.cartesianRe + t • B.cartesianRe)
  have hrhs : (1 - t) • A.cartesianRe + t • B.cartesianRe +
      ((1 - t) • Matrix.quadOverLin A.cartesianIm A.cartesianRe +
        t • Matrix.quadOverLin B.cartesianIm B.cartesianRe) =
      (1 - t) • (A.cartesianRe + Matrix.quadOverLin A.cartesianIm A.cartesianRe) +
        t • (B.cartesianRe + Matrix.quadOverLin B.cartesianIm B.cartesianRe) := by
    rw [smul_add, smul_add]; abel
  rwa [hrhs] at hle

/-- Mathias's theorem expressed as `ConvexOn` on the cone of strictly accretive matrices. -/
theorem convexOn_cartesianRe_inv_inv :
    ConvexOn ℝ {C : Matrix n n ℂ | C.IsStrictlyAccretive}
      (fun C ↦ (C⁻¹.cartesianRe)⁻¹) := by
  refine ⟨fun A hA B hB a b ha hb hab ↦ ?_, fun A hA B hB a b ha hb hab ↦ ?_⟩
  · have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; exact isStrictlyAccretive_convex_comb hA hB ⟨hb, by linarith⟩
  · have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]; exact cartesianRe_inv_inv_convex hA hB ⟨hb, by linarith⟩

end MathiasConvexity

/-! ### Section 2: Accretive Weighted Harmonic Mean Properties -/

section AccretiveHarmonicMean

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The weighted harmonic mean `A !_t B` of two strictly accretive matrices is strictly accretive
for all `t ∈ [0, 1]`. -/
theorem isStrictlyAccretive_weightedHarmonicMean {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Matrix.weightedHarmonicMean t A B).IsStrictlyAccretive := by
  rw [Matrix.weightedHarmonicMean_def]
  exact (isStrictlyAccretive_convex_comb hA.inv hB.inv ht).inv

/-- Endpoint identity `A !_0 B = A` for strictly accretive `A`. -/
theorem weightedHarmonicMean_zero_accretive {A : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (B : Matrix n n ℂ) :
    Matrix.weightedHarmonicMean 0 A B = A := by
  rw [Matrix.weightedHarmonicMean_def]
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  exact inv_inv_of_isUnit hA.isUnit

/-- Endpoint identity `A !_1 B = B` for strictly accretive `B`. -/
theorem weightedHarmonicMean_one_accretive (A : Matrix n n ℂ) {B : Matrix n n ℂ}
    (hB : B.IsStrictlyAccretive) :
    Matrix.weightedHarmonicMean 1 A B = B := by
  rw [Matrix.weightedHarmonicMean_def]
  simp only [sub_self, zero_smul, one_smul, zero_add]
  exact inv_inv_of_isUnit hB.isUnit

/-- The Raïssouli–Moslehian–Furuichi / Bedrani–Kittaneh–Sababheh inequality for the weighted
harmonic mean of strictly accretive matrices:
$$(\Re A) \,!_t\, (\Re B) \le \Re(A \,!_t\, B).$$ -/
theorem weightedHarmonicMean_cartesianRe_le_cartesianRe {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe ≤
      (Matrix.weightedHarmonicMean t A B).cartesianRe := by
  have hconv := cartesianRe_inv_inv_convex hA.inv hB.inv ht
  rw [inv_inv_of_isUnit hA.isUnit, inv_inv_of_isUnit hB.isUnit,
    ← Matrix.weightedHarmonicMean_def] at hconv
  have hW_pd := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr
    (isStrictlyAccretive_weightedHarmonicMean hA hB ht)
  have hinv := hW_pd.inv.inv_le_inv hconv
  rwa [inv_inv_of_isUnit hW_pd.isUnit, ← Matrix.weightedHarmonicMean_def] at hinv

/-- Continuity of the weighted harmonic mean path `t ↦ A !_t B` on `[0, 1]` for strictly accretive
matrices `A, B`. -/
theorem continuousOn_weightedHarmonicMean {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    ContinuousOn (fun t : ℝ ↦ Matrix.weightedHarmonicMean t A B) (Icc 0 1) := by
  have hlin : ContinuousOn (fun t : ℝ ↦ (1 - t) • A⁻¹ + t • B⁻¹) (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
      (continuousOn_id.smul continuousOn_const)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, IsUnit ((1 - t) • A⁻¹ + t • B⁻¹) := fun t ht ↦
    (isStrictlyAccretive_convex_comb hA.inv hB.inv ht).isUnit
  exact (continuousOn_matrix_inv hlin hu).congr fun t _ ↦ Matrix.weightedHarmonicMean_def t A B

end AccretiveHarmonicMean

/-! ### Section 3: Sectorial Inverse and Weighted Harmonic Mean Bounds -/

section SectorialBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Inversion preserves sectoriality in the right closed sector `S_α`. -/
theorem isSectorialIn_inv {α : ℝ} {C : Matrix n n ℂ} (hC : C.IsSectorialIn α) :
    C⁻¹.IsSectorialIn α := by
  have hC_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hC.posDef_cartesianRe
  rw [Matrix.isSectorialIn_iff] at hC ⊢
  intro z hz
  obtain ⟨x, hx_norm, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  set y : EuclideanSpace ℂ n := C⁻¹.toEuclideanLin x
  have hCy : C.toEuclideanLin y = x := by
    have hdet : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp hC_acc.isUnit).ne_zero
    simpa [y, Matrix.toEuclideanCLM_apply] using
      Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hdet x
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have hx0 : x = 0 := by rw [← hCy, hy0, map_zero]
    simp [hx0] at hx_norm
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  set u : EuclideanSpace ℂ n := ((‖y‖⁻¹ : ℝ) : ℂ) • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
      inv_mul_cancel₀ hy_pos.ne']
  have hw_mem := Complex.mem_rightClosedSector_iff.mp
    (hC (Matrix.mem_numericalRange_iff.mpr ⟨u, hu_norm, rfl⟩))
  have hscale : ⟪u, C.toEuclideanLin u⟫_ℂ =
      (((‖y‖ ^ 2)⁻¹ : ℝ) : ℂ) * star ⟪x, C⁻¹.toEuclideanLin x⟫_ℂ := by
    have hinner_y : ⟪y, C.toEuclideanLin y⟫_ℂ = star ⟪x, C⁻¹.toEuclideanLin x⟫_ℂ := by
      rw [hCy]
      exact (inner_conj_symm y x).symm
    calc ⟪u, C.toEuclideanLin u⟫_ℂ
        = ⟪((‖y‖⁻¹ : ℝ) : ℂ) • y, ((‖y‖⁻¹ : ℝ) : ℂ) • C.toEuclideanLin y⟫_ℂ := by
            rw [map_smul]
      _ = ((‖y‖⁻¹ : ℝ) : ℂ) * (((‖y‖⁻¹ : ℝ) : ℂ) * ⟪y, C.toEuclideanLin y⟫_ℂ) := by
            rw [inner_smul_left, inner_smul_right]; simp [Complex.conj_ofReal]
      _ = (((‖y‖ ^ 2)⁻¹ : ℝ) : ℂ) * star ⟪x, C⁻¹.toEuclideanLin x⟫_ℂ := by
            rw [hinner_y, ← mul_assoc, ← Complex.ofReal_mul]
            congr 2; field_simp [hy_pos.ne']
  have hc_pos : 0 < (‖y‖ ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hy_pos)
  have hre_eq : (⟪u, C.toEuclideanLin u⟫_ℂ).re =
      (‖y‖ ^ 2)⁻¹ * (⟪x, C⁻¹.toEuclideanLin x⟫_ℂ).re := by
    rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.star_def, Complex.conj_re]
  have him_eq : (⟪u, C.toEuclideanLin u⟫_ℂ).im =
      (‖y‖ ^ 2)⁻¹ * -(⟪x, C⁻¹.toEuclideanLin x⟫_ℂ).im := by
    rw [hscale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.star_def, Complex.conj_im]
  rw [hre_eq, him_eq, abs_mul, abs_of_pos hc_pos, abs_neg] at hw_mem
  rw [Complex.mem_rightClosedSector_iff]
  exact ⟨by nlinarith [hw_mem.1], by nlinarith [hw_mem.2]⟩

/-- Convex combinations preserve sectoriality in the right closed sector `S_α`. -/
theorem isSectorialIn_convex_comb {α : ℝ} {A B : Matrix n n ℂ}
    (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B).IsSectorialIn α := by
  rw [Matrix.isSectorialIn_iff] at hA hB ⊢
  intro z hz
  obtain ⟨x, hx_norm, rfl⟩ := Matrix.mem_numericalRange_iff.mp hz
  have hzA := Complex.mem_rightClosedSector_iff.mp
    (hA (Matrix.mem_numericalRange_iff.mpr ⟨x, hx_norm, rfl⟩))
  have hzB := Complex.mem_rightClosedSector_iff.mp
    (hB (Matrix.mem_numericalRange_iff.mpr ⟨x, hx_norm, rfl⟩))
  rw [Complex.mem_rightClosedSector_iff, inner_toEuclideanLin_real_smul_add]
  have hre : (((1 - t : ℝ) : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ +
      ((t : ℝ) : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ).re =
      (1 - t) * (⟪x, A.toEuclideanLin x⟫_ℂ).re + t * (⟪x, B.toEuclideanLin x⟫_ℂ).re := by
    simp [Complex.mul_re]
  have him : (((1 - t : ℝ) : ℂ) * ⟪x, A.toEuclideanLin x⟫_ℂ +
      ((t : ℝ) : ℂ) * ⟪x, B.toEuclideanLin x⟫_ℂ).im =
      (1 - t) * (⟪x, A.toEuclideanLin x⟫_ℂ).im + t * (⟪x, B.toEuclideanLin x⟫_ℂ).im := by
    simp [Complex.mul_im]
  rw [hre, him]
  have h1t : 0 ≤ 1 - t := by linarith [ht.2]
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hzA.1]
    · nlinarith [hzA.1, hzB.1]
  · calc |(1 - t) * (⟪x, A.toEuclideanLin x⟫_ℂ).im + t * (⟪x, B.toEuclideanLin x⟫_ℂ).im|
        ≤ |(1 - t) * (⟪x, A.toEuclideanLin x⟫_ℂ).im| +
            |t * (⟪x, B.toEuclideanLin x⟫_ℂ).im| := abs_add_le _ _
      _ = (1 - t) * |(⟪x, A.toEuclideanLin x⟫_ℂ).im| +
            t * |(⟪x, B.toEuclideanLin x⟫_ℂ).im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * (Real.tan α * (⟪x, A.toEuclideanLin x⟫_ℂ).re) +
            t * (Real.tan α * (⟪x, B.toEuclideanLin x⟫_ℂ).re) := by
            nlinarith [hzA.2, hzB.2, h1t, ht.1]
      _ = Real.tan α * ((1 - t) * (⟪x, A.toEuclideanLin x⟫_ℂ).re +
            t * (⟪x, B.toEuclideanLin x⟫_ℂ).re) := by ring

/-- Weighted harmonic means preserve sectoriality in `S_α` for all `t ∈ [0, 1]`. -/
theorem isSectorialIn_weightedHarmonicMean {α : ℝ} {A B : Matrix n n ℂ}
    (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Matrix.weightedHarmonicMean t A B).IsSectorialIn α := by
  rw [Matrix.weightedHarmonicMean_def]
  exact isSectorialIn_inv (isSectorialIn_convex_comb (isSectorialIn_inv hA)
    (isSectorialIn_inv hB) ht)

/-- For a sectorial matrix `C` of half-angle `α ∈ [0, π / 2)`,
$$(\Re(C^{-1}))^{-1} \le \sec^2(\alpha)\, \Re C.$$ -/
theorem cartesianRe_inv_inv_le_sec_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {C : Matrix n n ℂ} (hC : C.IsSectorialIn α) :
    ((C⁻¹).cartesianRe)⁻¹ ≤ ((Real.cos α) ^ 2)⁻¹ • C.cartesianRe := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hH_pd := hC.posDef_cartesianRe
  have hC_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hH_pd
  have hP_pd : (((Real.cos α)⁻¹ : ℝ) • C.cartesianRe).PosDef := hH_pd.smul (inv_pos.mpr hcos)
  have hq : Matrix.quadOverLin C (((Real.cos α)⁻¹ : ℝ) • C.cartesianRe) ≤
      ((Real.cos α)⁻¹ : ℝ) • C.cartesianRe :=
    (hP_pd.posSemidef_fromBlocks_iff_quadOverLin_le C _).mp
      (hC.posSemidef_fromBlocks_sec hα₀ hα)
  have hq_eq : Matrix.quadOverLin C (((Real.cos α)⁻¹ : ℝ) • C.cartesianRe) =
      (Real.cos α) • ((C⁻¹).cartesianRe)⁻¹ := by
    rw [Matrix.quadOverLin_def, real_smul_inv_eq (inv_ne_zero hcos.ne') hH_pd.isUnit, inv_inv,
      Matrix.mul_smul, Matrix.smul_mul, cartesianRe_inv_inv_eq_conjTranspose_mul hC_acc]
  rw [hq_eq] at hq
  have hmul := smul_le_smul_real (inv_nonneg.mpr hcos.le) hq
  rw [smul_smul, smul_smul, inv_mul_cancel₀ hcos.ne', one_smul] at hmul
  have hsec : (Real.cos α)⁻¹ * (Real.cos α)⁻¹ = ((Real.cos α) ^ 2)⁻¹ := by rw [sq, mul_inv]
  rwa [hsec] at hmul

/-- For a sectorial matrix `C` of half-angle `α ∈ [0, π / 2)`,
$$(\Im C) (\Re C)^{-1} (\Im C) \le \tan^2(\alpha)\, \Re C.$$ -/
theorem quadOverLin_cartesianIm_cartesianRe_le_tan_sq {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {C : Matrix n n ℂ} (hC : C.IsSectorialIn α) :
    Matrix.quadOverLin C.cartesianIm C.cartesianRe ≤ (Real.tan α ^ 2) • C.cartesianRe := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hC_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hC.posDef_cartesianRe
  have hle := cartesianRe_inv_inv_le_sec_sq hα₀ hα hC
  rw [cartesianRe_inv_inv_eq_add_quadOverLin hC_acc] at hle
  have htrig : ((Real.cos α) ^ 2)⁻¹ - 1 = Real.tan α ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, div_pow]
    have hsc := Real.sin_sq_add_cos_sq α
    field_simp [hcos.ne']; linarith
  rw [Matrix.le_iff] at hle ⊢
  have heq : (Real.tan α ^ 2) • C.cartesianRe - Matrix.quadOverLin C.cartesianIm C.cartesianRe =
      ((Real.cos α) ^ 2)⁻¹ • C.cartesianRe -
        (C.cartesianRe + Matrix.quadOverLin C.cartesianIm C.cartesianRe) := by
    rw [← htrig, sub_smul, one_smul]; abel
  rwa [heq]

/-- For a strictly accretive matrix `C`, $\Re(C^{-1}) \le (\Re C)^{-1}$. -/
theorem cartesianRe_inv_le_inv_cartesianRe {C : Matrix n n ℂ} (hC : C.IsStrictlyAccretive) :
    (C⁻¹).cartesianRe ≤ C.cartesianRe⁻¹ := by
  have hH_pd := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hC
  have hle : C.cartesianRe ≤ ((C⁻¹).cartesianRe)⁻¹ := by
    rw [cartesianRe_inv_inv_eq_add_quadOverLin hC, Matrix.le_iff]
    simpa [add_sub_cancel_left] using
      Matrix.posSemidef_quadOverLin C.cartesianIm hH_pd.posSemidef
  have hinv := hH_pd.inv_le_inv hle
  rwa [inv_inv_of_isUnit (posDef_cartesianRe_inv hC).isUnit] at hinv

/-- For a sectorial matrix `C` of half-angle `α ∈ [0, π / 2)`,
$$\cos^2(\alpha)\, (\Re C)^{-1} \le \Re(C^{-1}).$$ -/
theorem cos_sq_smul_cartesianRe_inv_le_cartesianRe_inv {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {C : Matrix n n ℂ} (hC : C.IsSectorialIn α) :
    ((Real.cos α) ^ 2) • C.cartesianRe⁻¹ ≤ (C⁻¹).cartesianRe := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hH_pd := hC.posDef_cartesianRe
  have hC_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hH_pd
  have hinv := (posDef_cartesianRe_inv_inv hC_acc).inv_le_inv
    (cartesianRe_inv_inv_le_sec_sq hα₀ hα hC)
  rwa [inv_inv_of_isUnit (posDef_cartesianRe_inv hC_acc).isUnit,
    real_smul_inv_eq (inv_ne_zero (sq_pos_of_pos hcos).ne') hH_pd.isUnit, inv_inv] at hinv

/-- Bedrani–Kittaneh–Sababheh reverse inequality for the weighted harmonic mean of sectorial
matrices of half-angle `α ∈ [0, π / 2)`:
$$\Re(A \,!_t\, B) \le \sec^2(\alpha)\, ((\Re A) \,!_t\, (\Re B)).$$ -/
theorem cartesianRe_weightedHarmonicMean_le_sec_sq {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {A B : Matrix n n ℂ} (hA : A.IsSectorialIn α) (hB : B.IsSectorialIn α)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Matrix.weightedHarmonicMean t A B).cartesianRe ≤
      ((Real.cos α) ^ 2)⁻¹ • Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe := by
  have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have hA_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hA.posDef_cartesianRe
  have hB_acc := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hB.posDef_cartesianRe
  set S : Matrix n n ℂ := (1 - t) • A⁻¹ + t • B⁻¹
  have h1 : (Matrix.weightedHarmonicMean t A B).cartesianRe ≤ S.cartesianRe⁻¹ := by
    rw [Matrix.weightedHarmonicMean_def]
    exact cartesianRe_inv_le_inv_cartesianRe
      (isStrictlyAccretive_convex_comb hA_acc.inv hB_acc.inv ht)
  set T : Matrix n n ℂ := (1 - t) • A.cartesianRe⁻¹ + t • B.cartesianRe⁻¹
  have hT_pd : T.PosDef :=
    posDef_convex_comb hA.posDef_cartesianRe.inv hB.posDef_cartesianRe.inv ht
  have hlow : ((Real.cos α) ^ 2) • T ≤ S.cartesianRe := by
    have hS_re : S.cartesianRe = (1 - t) • (A⁻¹).cartesianRe + t • (B⁻¹).cartesianRe := by
      rw [Matrix.cartesianRe_add, cartesianRe_real_smul, cartesianRe_real_smul]
    rw [hS_re]
    have hcomb := add_le_add
      (smul_le_smul_real (c := 1 - t) (by linarith [ht.2])
        (cos_sq_smul_cartesianRe_inv_le_cartesianRe_inv hα₀ hα hA))
      (smul_le_smul_real (c := t) ht.1
        (cos_sq_smul_cartesianRe_inv_le_cartesianRe_inv hα₀ hα hB))
    have hlhs : ((Real.cos α) ^ 2) • T =
        (1 - t) • (((Real.cos α) ^ 2) • A.cartesianRe⁻¹) +
          t • (((Real.cos α) ^ 2) • B.cartesianRe⁻¹) := by
      rw [smul_add, smul_comm, smul_comm (Real.cos α ^ 2) t]
    rwa [← hlhs] at hcomb
  have h2 := (hT_pd.smul (sq_pos_of_pos hcos)).inv_le_inv hlow
  rw [real_smul_inv_eq (sq_pos_of_pos hcos).ne' hT_pd.isUnit,
    ← Matrix.weightedHarmonicMean_def] at h2
  exact le_trans h1 h2

end SectorialBounds

/-! ### Section 4: Theorem 2.3 and Non-Vacuity Witness -/

section Theorem23

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of the interpolating matrix in Theorem 2.3:
$$M(t) = ((\Re A) \,!_t\, (\Re B))^{-1} - 2 \min\{t, 1 - t\}
  \left(((\Re A) \,!\, (\Re B))^{-1} - (\Re(A \,!\, B))^{-1}\right).$$ -/
def theorem_2_3_mid (t : ℝ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ -
    (2 * min t (1 - t)) •
      ((Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ -
        ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹)

/-- Definitional expansion of `theorem_2_3_mid`. -/
theorem theorem_2_3_mid_def (t : ℝ) (A B : Matrix n n ℂ) :
    theorem_2_3_mid t A B =
      (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ -
        (2 * min t (1 - t)) •
          ((Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ -
            ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹) := by
  rfl

private lemma weightedHarmonicMean_cartesianRe_inv_eq {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ =
      (1 - t) • A.cartesianRe⁻¹ + t • B.cartesianRe⁻¹ := by
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  rw [Matrix.weightedHarmonicMean_def]
  exact inv_inv_of_isUnit (posDef_convex_comb hAre.inv hBre.inv ht).isUnit

private lemma convexOn_re_inner_cartesianRe_inv_inv_segment {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) (x : EuclideanSpace ℂ n) :
    ConvexOn ℝ (Icc (0 : ℝ) 1)
      (fun s ↦ RCLike.re
        ⟪x, ((Matrix.weightedHarmonicMean s A B).cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ) := by
  refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab ↦ ?_⟩
  have hC1 := isStrictlyAccretive_convex_comb hA.inv hB.inv hs₁
  have hC2 := isStrictlyAccretive_convex_comb hA.inv hB.inv hs₂
  have ha_eq : a = 1 - b := by linarith
  have hcomb : (1 - (a * s₁ + b * s₂)) • A⁻¹ + (a * s₁ + b * s₂) • B⁻¹ =
      (1 - b) • ((1 - s₁) • A⁻¹ + s₁ • B⁻¹) + b • ((1 - s₂) • A⁻¹ + s₂ • B⁻¹) := by
    rw [ha_eq]
    simp only [smul_add, smul_smul]
    calc (1 - ((1 - b) * s₁ + b * s₂)) • A⁻¹ + ((1 - b) * s₁ + b * s₂) • B⁻¹
        = ((1 - b) * (1 - s₁) + b * (1 - s₂)) • A⁻¹ +
            ((1 - b) * s₁ + b * s₂) • B⁻¹ := by congr 2; ring
      _ = ((1 - b) * (1 - s₁)) • A⁻¹ + (b * (1 - s₂)) • A⁻¹ +
            (((1 - b) * s₁) • B⁻¹ + (b * s₂) • B⁻¹) := by rw [add_smul, add_smul]
      _ = ((1 - b) * (1 - s₁)) • A⁻¹ + ((1 - b) * s₁) • B⁻¹ +
            ((b * (1 - s₂)) • A⁻¹ + (b * s₂) • B⁻¹) := by abel
  have hre := re_inner_le_of_le (cartesianRe_inv_inv_convex hC1 hC2 ⟨hb, by linarith⟩) x
  rw [re_inner_real_smul_add] at hre
  simp only [smul_eq_mul]
  rw [Matrix.weightedHarmonicMean_def, Matrix.weightedHarmonicMean_def,
    Matrix.weightedHarmonicMean_def, hcomb, ha_eq]
  exact hre

private lemma inv_cartesianRe_weightedHarmonicMean_le_mid {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((Matrix.weightedHarmonicMean t A B).cartesianRe)⁻¹ ≤ theorem_2_3_mid t A B := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hW_pd := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr
    (isStrictlyAccretive_weightedHarmonicMean hA hB ht)
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  have hW_half_pd := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr
    (isStrictlyAccretive_weightedHarmonicMean hA hB hhalf)
  have hmid_herm : (theorem_2_3_mid t A B).IsHermitian := by
    rw [theorem_2_3_mid_def]
    exact (hAre.weightedHarmonicMean_posDef hBre ht).inv.isHermitian.sub
      (isHermitian_real_smul
        ((hAre.weightedHarmonicMean_posDef hBre hhalf).inv.isHermitian.sub
          hW_half_pd.inv.isHermitian) _)
  refine le_of_re_inner_le hW_pd.inv.isHermitian hmid_herm fun x ↦ ?_
  let g : ℝ → ℝ := fun s ↦ RCLike.re
    ⟪x, ((Matrix.weightedHarmonicMean s A B).cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ
  have hstep := lemma_1_1_lower (convexOn_re_inner_cartesianRe_inv_inv_segment hA hB x)
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) ht
  have ht_arg : (1 - t) * 0 + t * 1 = t := by ring
  have hhalf_arg : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  rw [ht_arg, hhalf_arg] at hstep
  have hg0 : g 0 = RCLike.re ⟪x, A.cartesianRe⁻¹.toEuclideanLin x⟫_ℂ := by
    simp [g, weightedHarmonicMean_zero_accretive hA B]
  have hg1 : g 1 = RCLike.re ⟪x, B.cartesianRe⁻¹.toEuclideanLin x⟫_ℂ := by
    simp [g, weightedHarmonicMean_one_accretive A hB]
  have hlin_t : RCLike.re
      ⟪x, (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ =
      (1 - t) * g 0 + t * g 1 := by
    rw [weightedHarmonicMean_cartesianRe_inv_eq hA hB ht, re_inner_real_smul_add, hg0, hg1]
  have hlin_half : RCLike.re
      ⟪x, (weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ =
      (g 0 + g 1) / 2 := by
    rw [weightedHarmonicMean_cartesianRe_inv_eq hA hB hhalf, re_inner_real_smul_add, hg0, hg1]
    ring
  have hmid_val : RCLike.re ⟪x, (theorem_2_3_mid t A B).toEuclideanLin x⟫_ℂ =
      (1 - t) * g 0 + t * g 1 - 2 * min t (1 - t) * ((g 0 + g 1) / 2 - g (1 / 2)) := by
    rw [theorem_2_3_mid_def, real_smul_eq_complex_smul, map_sub, map_smul, map_sub,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply, inner_sub_right,
      inner_smul_right, inner_sub_right, map_sub]
    simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
    change RCLike.re
        ⟪x, (weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ -
      2 * min t (1 - t) * (RCLike.re
        ⟪x, (weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹.toEuclideanLin x⟫_ℂ -
        g (1 / 2)) = _
    rw [hlin_t, hlin_half]
  rw [hmid_val]
  linarith

/-- The interpolating matrix `theorem_2_3_mid t A B` in Theorem 2.3 is positive definite for all
strictly accretive `A, B` and `t ∈ [0, 1]`. -/
theorem theorem_2_3_mid_posDef {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (theorem_2_3_mid t A B).PosDef :=
  posDef_of_le
    (Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr
      (isStrictlyAccretive_weightedHarmonicMean hA hB ht)).inv
    (inv_cartesianRe_weightedHarmonicMean_le_mid hA hB ht)

/-- Continuity of the inverse interpolating matrix `t ↦ (theorem_2_3_mid t A B)⁻¹` on `[0, 1]`. -/
theorem theorem_2_3_mid_continuousOn {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive) :
    ContinuousOn (fun t : ℝ ↦ (theorem_2_3_mid t A B)⁻¹) (Icc 0 1) := by
  let D : Matrix n n ℂ :=
    (Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ -
      ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹
  have hmid_cont : ContinuousOn (fun t : ℝ ↦ theorem_2_3_mid t A B) (Icc 0 1) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ (1 - t) • A.cartesianRe⁻¹ + t • B.cartesianRe⁻¹)
        (Icc 0 1) :=
      ((continuousOn_const.sub continuousOn_id).smul continuousOn_const).add
        (continuousOn_id.smul continuousOn_const)
    have h2 : ContinuousOn (fun t : ℝ ↦ (2 * min t (1 - t)) • D) (Icc 0 1) :=
      ((continuous_const.mul
        (continuous_id.min (continuous_const.sub continuous_id))).continuousOn).smul
        continuousOn_const
    exact (h1.sub h2).congr fun t ht ↦ by
      rw [theorem_2_3_mid_def, weightedHarmonicMean_cartesianRe_inv_eq hA hB ht]; rfl
  exact continuousOn_matrix_inv hmid_cont fun t ht ↦
    (theorem_2_3_mid_posDef hA hB ht).isUnit

/-- **Theorem 2.3** (`main.tex`, Theorem ``): for strictly accretive matrices
$A, B \in \mathcal{M}_n$ and $t \in [0, 1]$ with $r = \min\{t, 1 - t\}$,
$$(\Re A) \,!_t\, (\Re B) \le (M(t))^{-1} \le \Re(A \,!_t\, B),$$
where $M(t) = ((\Re A) \,!_t\, (\Re B))^{-1} - 2 r (((\Re A) \,!\, (\Re B))^{-1} -
(\Re(A \,!\, B))^{-1})$ is `theorem_2_3_mid t A B`. -/
theorem theorem_2_3 {A B : Matrix n n ℂ}
    (hA : A.IsStrictlyAccretive) (hB : B.IsStrictlyAccretive)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe ≤ (theorem_2_3_mid t A B)⁻¹ ∧
      (theorem_2_3_mid t A B)⁻¹ ≤ (Matrix.weightedHarmonicMean t A B).cartesianRe := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hAre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hA
  have hBre := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr hB
  have hW_pd := Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mpr
    (isStrictlyAccretive_weightedHarmonicMean hA hB ht)
  have hleft_inv := inv_cartesianRe_weightedHarmonicMean_le_mid hA hB ht
  have hmid_pd := theorem_2_3_mid_posDef hA hB ht
  have hhalf_le : ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹ ≤
      (Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ :=
    (hAre.weightedHarmonicMean_posDef hBre hhalf).inv_le_inv
      (weightedHarmonicMean_cartesianRe_le_cartesianRe hA hB hhalf)
  have hright_inv : theorem_2_3_mid t A B ≤
      (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ := by
    rw [theorem_2_3_mid_def, Matrix.le_iff]
    have hdiff : (Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ -
        ((Matrix.weightedHarmonicMean t A.cartesianRe B.cartesianRe)⁻¹ -
          (2 * min t (1 - t)) •
            ((Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ -
              ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹)) =
        (2 * min t (1 - t)) •
          ((Matrix.weightedHarmonicMean (1 / 2) A.cartesianRe B.cartesianRe)⁻¹ -
            ((Matrix.weightedHarmonicMean (1 / 2) A B).cartesianRe)⁻¹) := by abel
    have hr_nn : 0 ≤ 2 * min t (1 - t) := by
      have : 0 ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
      linarith
    rw [hdiff]
    exact (Matrix.le_iff.mp hhalf_le).smul hr_nn
  refine ⟨?_, ?_⟩
  · have h1 := hmid_pd.inv_le_inv hright_inv
    rwa [inv_inv_of_isUnit (hAre.weightedHarmonicMean_posDef hBre ht).isUnit] at h1
  · have h2 := hW_pd.inv.inv_le_inv hleft_inv
    rwa [inv_inv_of_isUnit hW_pd.isUnit] at h2

/-- Concrete non-vacuity witness: non-Hermitian, non-commuting `2 × 2` sectorial matrices of
half-angle `π / 4` satisfying all hypotheses of Theorem 2.3 and the secant-squared bound. -/
theorem exists_noncommuting_sectorial_witness_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧ A * B ≠ B * A ∧
        A.IsSectorialIn (Real.pi / 4) ∧ B.IsSectorialIn (Real.pi / 4) ∧
        A.IsStrictlyAccretive ∧ B.IsStrictlyAccretive := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ), Complex.I], ![Complex.I, (2 : ℂ)]]
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(3 : ℂ) + Complex.I, 0], ![0, (1 : ℂ)]]
  have hstar_mul : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  have hA_not_herm : ¬ A.IsHermitian := fun h ↦ by
    have h01 := congr_fun (congr_fun h.eq 0) 1
    simp [A, Matrix.conjTranspose_apply, Complex.ext_iff] at h01
    norm_num at h01
  have hB_not_herm : ¬ B.IsHermitian := fun h ↦ by
    have h00 := congr_fun (congr_fun h.eq 0) 0
    simp [B, Matrix.conjTranspose_apply, Complex.ext_iff] at h00
    norm_num at h00
  have hAB_ne : A * B ≠ B * A := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h01
  have hA_sec : A.IsSectorialIn (Real.pi / 4) := by
    rw [Matrix.isSectorialIn_iff]
    intro z hz
    obtain ⟨x, hx_norm, rfl⟩ := Matrix.mem_numericalRange_iff_exists_dotProduct.mp hz
    have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx_norm]; norm_num
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using hsq
    set c : ℂ := star (x.ofLp 0) * x.ofLp 1 + star (x.ofLp 1) * x.ofLp 0
    have hval : star x.ofLp ⬝ᵥ A *ᵥ x.ofLp = (2 : ℂ) + Complex.I * c := by
      have h1 : star x.ofLp ⬝ᵥ A *ᵥ x.ofLp =
          (2 : ℂ) * (star (x.ofLp 0) * x.ofLp 0 + star (x.ofLp 1) * x.ofLp 1) +
            Complex.I * c := by
        simp [A, c, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [h1, hstar_mul, hstar_mul, ← Complex.ofReal_add, hnorm_sq, Complex.ofReal_one, mul_one]
    have hc_im : c.im = 0 := by simp [c, Complex.mul_im]; ring
    have hc_re : |c.re| ≤ 1 := by
      have hbound : |(star (x.ofLp 0) * x.ofLp 1).re| ≤ ‖x.ofLp 0‖ * ‖x.ofLp 1‖ := by
        calc |(star (x.ofLp 0) * x.ofLp 1).re|
            ≤ ‖star (x.ofLp 0) * x.ofLp 1‖ := Complex.abs_re_le_norm _
          _ = ‖x.ofLp 0‖ * ‖x.ofLp 1‖ := by rw [norm_mul, norm_star]
      have hsymm : (star (x.ofLp 1) * x.ofLp 0).re = (star (x.ofLp 0) * x.ofLp 1).re := by
        simp [Complex.mul_re]; ring
      have hcre : c.re = 2 * (star (x.ofLp 0) * x.ofLp 1).re := by
        simp only [c, Complex.add_re, hsymm]; ring
      rw [hcre, abs_mul, abs_of_pos two_pos]
      nlinarith [sq_nonneg (‖x.ofLp 0‖ - ‖x.ofLp 1‖)]
    rw [Complex.mem_rightClosedSector_iff, hval, Real.tan_pi_div_four, one_mul]
    have hre : ((2 : ℂ) + Complex.I * c).re = 2 := by simp [Complex.mul_re, hc_im]
    have him : ((2 : ℂ) + Complex.I * c).im = c.re := by simp [Complex.mul_im]
    rw [hre, him]
    exact ⟨by norm_num, by linarith⟩
  have hB_sec : B.IsSectorialIn (Real.pi / 4) := by
    rw [Matrix.isSectorialIn_iff]
    intro z hz
    obtain ⟨x, hx_norm, rfl⟩ := Matrix.mem_numericalRange_iff_exists_dotProduct.mp hz
    have hnorm_sq : ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 = 1 := by
      have hsq : ‖x‖ ^ 2 = 1 := by rw [hx_norm]; norm_num
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using hsq
    set r0 : ℝ := ‖x.ofLp 0‖ ^ 2
    set r1 : ℝ := ‖x.ofLp 1‖ ^ 2
    have hval : star x.ofLp ⬝ᵥ B *ᵥ x.ofLp =
        ((3 * r0 + r1 : ℝ) : ℂ) + Complex.I * (r0 : ℂ) := by
      have h1 : star x.ofLp ⬝ᵥ B *ᵥ x.ofLp =
          ((3 : ℂ) + Complex.I) * (star (x.ofLp 0) * x.ofLp 0) +
            star (x.ofLp 1) * x.ofLp 1 := by
        simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [h1, hstar_mul, hstar_mul]
      push_cast [r0, r1]; ring
    rw [Complex.mem_rightClosedSector_iff, hval, Real.tan_pi_div_four, one_mul]
    have hre : (((3 * r0 + r1 : ℝ) : ℂ) + Complex.I * (r0 : ℂ)).re = 3 * r0 + r1 := by
      simp [Complex.mul_re]
    have him : (((3 * r0 + r1 : ℝ) : ℂ) + Complex.I * (r0 : ℂ)).im = r0 := by
      simp [Complex.mul_im]
    rw [hre, him, abs_of_nonneg (sq_nonneg _)]
    exact ⟨by nlinarith [sq_nonneg ‖x.ofLp 0‖],
      by nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]⟩
  exact ⟨A, B, hA_not_herm, hB_not_herm, hAB_ne, hA_sec, hB_sec,
    Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hA_sec.posDef_cartesianRe,
    Matrix.posDef_cartesianRe_iff_isStrictlyAccretive.mp hB_sec.posDef_cartesianRe⟩

end Theorem23

end Papers.arxiv_2104_12931
