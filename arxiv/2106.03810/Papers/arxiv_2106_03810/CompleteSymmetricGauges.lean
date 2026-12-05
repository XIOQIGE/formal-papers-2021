module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.Analysis.Matrix.SchurTriangular
public import PaperLib.Analysis.Matrix.SymmetricGauge
public import PaperLib.Analysis.Matrix.WeaklyUnitarilyInvariant
public import Papers.arxiv_2106_03810.SymmetricPolynomials

import PaperLib.Analysis.InnerProductSpace.SymmetricPowerMoments
import PaperLib.LinearAlgebra.SymmetricPower.CycleIndex
import PaperLib.MeasureTheory.Integral.ComplexSphereMoments
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Complete Homogeneous Symmetric Polynomials and Symmetric Gauge Functions

Section 3 formalization for `arXiv:2106.03810v1` under standard Lean axioms:

- Eigenvalue and diagonal Rayleigh integral identities for the normalized complete homogeneous
  symmetric polynomials `homogSymmPoly` and continuous symmetric functions `homogSymmFun`.
- Symmetric gauge seminorm structure and definiteness of `phiQSeminorm`
  (`Φ_q(x) = H_q(|x|)^{1/q}`) for `1 ≤ q`.
- Multiplicative Cauchy–Schwarz, Minkowski `p`-power, sub-`1` quasi-triangle, and weak
  submajorization monotonicity inequalities for `homogSymmFun`.
- Li–Tsing Hermitian Schur-convexity characterization of weakly unitarily invariant norms, and
  Schur-convexity of `calH2qSeminorm` and `calH2q`.
- Exponent interpolation inequality `H_q(x^p) ≤ H_p(x^q)` for `1 ≤ p ≤ q` and `0 ≤ x` via
  McCarthy's inequality on the unit sphere.
- Bhatia–Davis quotient symmetric gauge `homogQuotientGauge` (`H_{q,q'}`), sorted-cone formula,
  coordinate evaluation, symmetric-gauge inequalities, and `Fin 2` counterexamples to the three
  typographical/side-claim discrepancies in Section 3.

## Main declarations

- `integral_rayleighFn_pow_eq_eval_homogSymmPoly_of_isUpperTriangular`,
  `exists_isUpperTriangular_integral_rayleighFn_pow_eq_eval_homogSymmPoly`,
  `integral_rayleighFn_pow_eq_eval_homogSymmPoly_eigenvalues`,
  `eval_homogSymmPoly_eq_homogSymmFun`.
- `phiQSeminorm`, `isSymmetricGauge_phiQSeminorm`, `phiQSeminorm_eq_zero_iff`.
- `homogSymmFun_abs_mul_le`, `homogSymmFun_rpow_abs_add_le`,
  `homogSymmFun_rpow_abs_add_le_quasi`, `homogSymmFun_le_of_weaklySubmajorizedBy`.
- `liTsing_exists_isSchurConvex_norm`, `liTsing_exists_wui_norm_of_isSchurConvex`,
  `liTsing_wui_restriction_iff`, `calH2qSeminorm`, `isSchurConvex_calH2qSeminorm`,
  `isSchurConvex_calH2q`.
- `mccarthy_sphere_diagonal_rpow_le`, `homogSymmFun_rpow_le_homogSymmFun_rpow`.
- `homogQuotientGauge`, `isSymmetricGauge_homogQuotientGauge`,
  `homogQuotientGauge_eq_sSup_decSort`, `homogQuotientGauge_single_one`,
  `homogQuotientGauge_self_le`.
- `errata_cor3_1_n2_subscript_counterexample`, `errata_cor3_4_exponent_counterexample`,
  `errata_remark3_1_self_quotient_counterexample`.

## Source correspondence

Corresponds to `main.tex` lines 268–399 (`arXiv:2106.03810v1`, Theorem `\label{pt2}`, Corollary
3.1 `\label{n1}`–`\label{n2}`,
Corollary 3.2 `\label{n4}`, Corollary 3.3 `\label{n5}`, Lemma 3.1 `\label{n7}`, Corollary 3.4,
Theorem 3.2, and Remark 3.1).

## Formalization Notes

Documents and disproves on `Fin 2` three minor discrepancies recorded in
`README.md#formalization-notes`: the unbound `H_k` subscript in `\label{n2}`, the mismatched
intermediate display exponents in Corollary 3.4, and the `q = q'` self-quotient side claim in
Remark 3.1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Function Module
open scoped BigOperators InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule

namespace Papers.arxiv_2106_03810

/-! ### Eigenvalue and Diagonal Rayleigh Moment Representations -/

private lemma isHermitian_diagonal_real {n : ℕ} (x : Fin n → ℝ) :
    (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).IsHermitian := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij, hij.symm]

private lemma rayleighFn_diagonal_eq_ofReal_re {n : ℕ} (x : Fin n → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    rayleighFn n (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ξ =
      (RCLike.re ⟪ξ.val,
        (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ : ℂ) := by
  have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_diagonal_real x))
    ξ.val ξ.val
  have hconj : starRingEnd ℂ ⟪ξ.val,
      (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ =
      ⟪ξ.val, (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ := by
    rw [inner_conj_symm]
    exact hsym
  have him : (⟪ξ.val,
      (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  rw [rayleighFn_apply]
  exact Complex.ext rfl (by simp [him])

private lemma continuous_sum_mul_norm_sq_rpow {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin n, c i * ‖ξ.val i‖ ^ 2) ^ r) := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ (c i : ℂ)
  have heq : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin n, c i * ‖ξ.val i‖ ^ 2) ^ r) =
      fun ξ ↦ (RCLike.re ⟪ξ.val, D.toEuclideanLin ξ.val⟫_ℂ) ^ r := by
    ext ξ
    rw [re_inner_diagonal_eq_sum]
  rw [heq]
  exact (RCLike.continuous_re.comp (Continuous.inner continuous_subtype_val
    (D.toEuclideanLin.continuous_of_finiteDimensional.comp
      continuous_subtype_val))).rpow_const fun _ ↦ Or.inr hr

private lemma integrable_sum_mul_norm_sq_rpow {n : ℕ} (c : Fin n → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      (∑ i : Fin n, c i * ‖ξ.val i‖ ^ 2) ^ r) (complexSphereMeasure n) :=
  integrable_complexSphereMeasure_of_continuous (continuous_sum_mul_norm_sq_rpow c hr)

/-- For any unitary Schur upper-triangularization `T = star U * A * U` of `A`, the `k`-th
spherical Rayleigh moment equals `homogSymmPoly n k` evaluated at `Matrix.diag T`. -/
theorem integral_rayleighFn_pow_eq_eval_homogSymmPoly_of_isUpperTriangular
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ)
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hT : (star U * A * U).IsUpperTriangular) :
    ∫ ξ, rayleighFn n A ξ ^ k ∂(complexSphereMeasure n) =
      MvPolynomial.eval (Matrix.diag (star U * A * U)) (homogSymmPoly n k) := by
  have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦ rayleighFn n A ξ ^ k) =
      fun ξ ↦ ⟪ξ.val, A.toEuclideanLin ξ.val⟫_ℂ ^ k := by
    ext ξ
    rw [rayleighFn_apply]
  rw [hfun, integral_complexSphere_rayleigh_pow_eq_trace_symm hn A k,
    SymmetricPower.trace_map_toEuclideanLin_eq_eval_hsymm A k hU hT,
    homogSymmPoly_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    sphereNormConst_def]

/-- Every `n × n` complex matrix `A` admits an upper-triangular Schur form `T` whose diagonal
entries list the characteristic roots of `A` and evaluate `homogSymmPoly n k` to the `k`-th
spherical Rayleigh moment of `A`. -/
theorem exists_isUpperTriangular_integral_rayleighFn_pow_eq_eval_homogSymmPoly
    {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ∃ T : Matrix (Fin n) (Fin n) ℂ, T.IsUpperTriangular ∧
      A.charpoly.roots = Finset.univ.val.map (Matrix.diag T) ∧
      ∫ ξ, rayleighFn n A ξ ^ k ∂(complexSphereMeasure n) =
        MvPolynomial.eval (Matrix.diag T) (homogSymmPoly n k) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  exact ⟨star U * A * U, hT,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    integral_rayleighFn_pow_eq_eval_homogSymmPoly_of_isUpperTriangular hn A k hU hT⟩

/-- For a Hermitian matrix `A`, the `k`-th spherical Rayleigh moment equals `homogSymmPoly n k`
evaluated at the real eigenvalues `hA.eigenvalues` of `A`. -/
theorem integral_rayleighFn_pow_eq_eval_homogSymmPoly_eigenvalues
    {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (k : ℕ) :
    ∫ ξ, rayleighFn n A ξ ^ k ∂(complexSphereMeasure n) =
      MvPolynomial.eval (fun i : Fin n ↦ (hA.eigenvalues i : ℂ)) (homogSymmPoly n k) := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let d : Fin n → ℂ := fun i ↦ (hA.eigenvalues i : ℂ)
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hA.eigenvectorUnitary.prop
  have hspec : A = U * Matrix.diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hconj : star U * A * U = Matrix.diagonal d := by
    have hU_left : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    calc star U * A * U
        = star U * (U * Matrix.diagonal d * star U) * U := by rw [hspec]
      _ = (star U * U) * Matrix.diagonal d * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have hT : (star U * A * U).IsUpperTriangular := by
    rw [hconj]
    intro i j hij
    exact Matrix.diagonal_apply_ne d (ne_of_gt hij)
  rw [integral_rayleighFn_pow_eq_eval_homogSymmPoly_of_isUpperTriangular hn A k hU hT,
    hconj, Matrix.diag_diagonal]

/-- Diagonal Rayleigh moment representation of `homogSymmPoly n k` on `Fin n → ℝ`. -/
theorem eval_homogSymmPoly_eq_integral_rayleighFn
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i : Fin n ↦ (x i : ℂ)) (homogSymmPoly n k) =
      ∫ ξ, rayleighFn n (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ξ ^ k
        ∂(complexSphereMeasure n) := by
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ :=
    OneMemClass.one_mem _
  have hT : (star (1 : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i : Fin n ↦ (x i : ℂ)) * 1).IsUpperTriangular := by
    simp only [star_one, Matrix.one_mul, Matrix.mul_one]
    intro i j hij
    exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)
  symm
  simpa only [star_one, Matrix.one_mul, Matrix.mul_one, Matrix.diag_diagonal] using
    integral_rayleighFn_pow_eq_eval_homogSymmPoly_of_isUpperTriangular hn
      (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) k h1 hT

/-- Compatibility between polynomial evaluation of `homogSymmPoly n k` and the integral
symmetric function `homogSymmFun n (k : ℝ)` on `Fin n → ℝ`. -/
theorem eval_homogSymmPoly_eq_homogSymmFun
    {n : ℕ} (hn : 0 < n) (k : ℕ) (x : Fin n → ℝ) :
    MvPolynomial.eval (fun i : Fin n ↦ (x i : ℂ)) (homogSymmPoly n k) =
      (homogSymmFun n (k : ℝ) x : ℂ) := by
  rw [eval_homogSymmPoly_eq_integral_rayleighFn hn k x, homogSymmFun_def]
  have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      rayleighFn n (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ξ ^ k) =
      fun ξ ↦ (((RCLike.re ⟪ξ.val,
        (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ) ^ (k : ℝ) : ℝ) :
          ℂ) := by
    ext ξ
    rw [rayleighFn_diagonal_eq_ofReal_re, Real.rpow_natCast, Complex.ofReal_pow]
  rw [hfun, integral_complex_ofReal]

/-! ### Symmetric Gauge Structure of `Φ_q` -/

private lemma phiQFun_eq_phiPrime_diagonal_abs (n : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    phiQFun n q x =
      phiPrime n q (Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)) := by
  have hpsd : (Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
  have hr := congrArg (· ^ (1 / q)) (phiPrime_rpow_of_posSemidef n hq hpsd)
  rw [← Real.rpow_mul (phiPrime_nonneg n q _), mul_one_div_cancel hq.ne', Real.rpow_one] at hr
  rw [phiQFun_def, hr, homogSymmFun_def]
  rfl

/-- Value of `phiQFun` at `0` for `0 < q`. -/
@[simp]
theorem phiQFun_zero (n : ℕ) {q : ℝ} (hq : 0 < q) : phiQFun n q 0 = 0 := by
  rw [phiQFun_eq_normNq_diagonal n hq 0]
  have h0 : (Matrix.diagonal fun i : Fin n ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) = 0 := by
    ext i j
    simp
  rw [h0, normNq_zero n hq]

/-- Real scalar homogeneity of `phiQFun` for `0 < q`. -/
theorem phiQFun_smul (n : ℕ) {q : ℝ} (hq : 0 < q) (c : ℝ) (x : Fin n → ℝ) :
    phiQFun n q (c • x) = |c| * phiQFun n q x := by
  rw [phiQFun_eq_normNq_diagonal n hq, phiQFun_eq_normNq_diagonal n hq]
  have hsm : (Matrix.diagonal fun i : Fin n ↦ (((c • x) i : ℝ) : ℂ)) =
      (c : ℂ) • Matrix.diagonal fun i : Fin n ↦ (x i : ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  rw [hsm, normNq_smul n hq, Complex.norm_real, Real.norm_eq_abs]

/-- Negation invariance of `phiQFun`. -/
@[simp]
theorem phiQFun_neg (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : phiQFun n q (-x) = phiQFun n q x := by
  simp [phiQFun_def]

/-- Triangle inequality for `phiQFun` when `1 ≤ q`. -/
theorem phiQFun_add_le (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (x y : Fin n → ℝ) :
    phiQFun n q (x + y) ≤ phiQFun n q x + phiQFun n q y := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  let Dx : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)
  let Dy : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i : Fin n ↦ ((|y i| : ℝ) : ℂ)
  have hDsum : Dx + Dy = Matrix.diagonal fun i : Fin n ↦ (((|x i| + |y i|) : ℝ) : ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Dx, Dy]
    · simp [Dx, Dy, hij]
  have hpsd_sum : (Dx + Dy).PosSemidef := by
    rw [hDsum]
    refine Matrix.PosSemidef.diagonal fun i ↦ RCLike.nonneg_iff.mpr ⟨?_, by simp⟩
    simp only [RCLike.re_to_complex, Complex.ofReal_re]
    exact add_nonneg (abs_nonneg (x i)) (abs_nonneg (y i))
  have hint_le : homogSymmFun n q (fun i ↦ |x i + y i|) ≤
      homogSymmFun n q (fun i ↦ |x i| + |y i|) := by
    rw [homogSymmFun_eq_integral_sum, homogSymmFun_eq_integral_sum]
    refine integral_mono (integrable_sum_mul_norm_sq_rpow _ hq0.le)
      (integrable_sum_mul_norm_sq_rpow _ hq0.le) fun ξ ↦ Real.rpow_le_rpow
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
        (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (abs_add_le (x i) (y i))
          (sq_nonneg _)) hq0.le
  have hsum_eq : homogSymmFun n q (fun i ↦ |x i| + |y i|) ^ (1 / q) = phiPrime n q (Dx + Dy) := by
    have hr := congrArg (· ^ (1 / q)) (phiPrime_rpow_of_posSemidef n hq0 hpsd_sum)
    rw [← Real.rpow_mul (phiPrime_nonneg n q _), mul_one_div_cancel hq0.ne', Real.rpow_one] at hr
    rw [hr, hDsum, homogSymmFun_def]
    rfl
  calc phiQFun n q (x + y)
      = homogSymmFun n q (fun i ↦ |x i + y i|) ^ (1 / q) := phiQFun_def n q (x + y)
    _ ≤ homogSymmFun n q (fun i ↦ |x i| + |y i|) ^ (1 / q) :=
        Real.rpow_le_rpow (homogSymmFun_nonneg n q fun i ↦ abs_nonneg _) hint_le
          (one_div_nonneg.mpr hq0.le)
    _ = phiPrime n q (Dx + Dy) := hsum_eq
    _ ≤ phiPrime n q Dx + phiPrime n q Dy := phiPrime_add_le n hq Dx Dy
    _ = phiQFun n q x + phiQFun n q y := by
        rw [← phiQFun_eq_phiPrime_diagonal_abs n hq0 x,
          ← phiQFun_eq_phiPrime_diagonal_abs n hq0 y]

/-- The symmetric gauge seminorm `Φ_q(x) = H_q(|x|)^{1/q}` on `Fin n → ℝ` for `1 ≤ q`. -/
def phiQSeminorm (n : ℕ) (q : ℝ) (hq : 1 ≤ q) : Seminorm ℝ (Fin n → ℝ) where
  toFun := phiQFun n q
  map_zero' := phiQFun_zero n (zero_lt_one.trans_le hq)
  add_le' := phiQFun_add_le n hq
  neg' := phiQFun_neg n q
  smul' c x := by
    rw [phiQFun_smul n (zero_lt_one.trans_le hq) c x, Real.norm_eq_abs]

/-- Definitional expansion of `phiQSeminorm`. -/
theorem phiQSeminorm_def (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    phiQSeminorm n q hq x = phiQFun n q x := by
  rfl

/-- Evaluation of `phiQSeminorm` at `x`. -/
@[simp, grind =]
theorem phiQSeminorm_apply (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    phiQSeminorm n q hq x = phiQFun n q x := by
  rfl

/-- Bridge `Φ_q(x) = N_q(diag x)` for `phiQSeminorm`. -/
theorem phiQSeminorm_eq_normNq_diagonal (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    phiQSeminorm n q hq x = normNq n q (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) :=
  phiQFun_eq_normNq_diagonal n (zero_lt_one.trans_le hq) x

/-- Definiteness of `phiQSeminorm`: `Φ_q(x) = 0 ↔ x = 0`. -/
theorem phiQSeminorm_eq_zero_iff (n : ℕ) (q : ℝ) (hq : 1 ≤ q) {x : Fin n → ℝ} :
    phiQSeminorm n q hq x = 0 ↔ x = 0 := by
  rw [phiQSeminorm_eq_normNq_diagonal, normNq_eq_zero_iff (zero_lt_one.trans_le hq)]
  constructor
  · intro h
    ext i
    simpa using congrFun (congrFun h i) i
  · rintro rfl
    ext i j
    simp

/-- Nondegeneracy `phiQSeminorm n q hq ≠ 0` when `0 < n`. -/
theorem phiQSeminorm_ne_zero {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : 1 ≤ q) :
    phiQSeminorm n q hq ≠ 0 := fun h0 ↦ by
  have he1 : (Pi.single (⟨0, hn⟩ : Fin n) (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h ⟨0, hn⟩
    simp at h1
  exact he1 ((phiQSeminorm_eq_zero_iff n q hq).mp (by rw [h0]; rfl))

/-- For `1 ≤ q`, `phiQSeminorm n q hq` is a symmetric gauge function on `Fin n → ℝ`. -/
theorem isSymmetricGauge_phiQSeminorm (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (phiQSeminorm n q hq).IsSymmetricGauge where
  map_comp_perm σ x := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [phiQSeminorm_apply, phiQSeminorm_apply, phiQFun_def, phiQFun_def]
    congr 1
    rw [homogSymmFun_eq_integral_sum, homogSymmFun_eq_integral_sum]
    let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ σ
    let g : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 →
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Subtype.map U fun z hz ↦ by simpa using hz
    have hg_cont : Continuous g := U.continuous.subtype_map _
    have hmap : (complexSphereMeasure n).map g = complexSphereMeasure n :=
      map_linearIsometryEquiv_complexSphereMeasure U
    have hmeas : AEStronglyMeasurable
        (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
          (∑ i : Fin n, |x i| * ‖ξ.val i‖ ^ 2) ^ q)
        ((complexSphereMeasure n).map g) :=
      (continuous_sum_mul_norm_sq_rpow (fun i ↦ |x i|) hq0.le).measurable.aestronglyMeasurable
    have himg := integral_map hg_cont.aemeasurable hmeas
    rw [hmap] at himg
    rw [himg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    congr 1
    rw [← Equiv.sum_comp σ (fun j : Fin n ↦ |x j| * ‖(g ξ).val j‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgi : (g ξ).val (σ i) = ξ.val i := by
      simp [g, U, LinearIsometryEquiv.piLpCongrLeft_apply]
    rw [Function.comp_apply, hgi]
  map_update_neg x i₀ := by
    simp only [phiQSeminorm_apply, phiQFun_def]
    have habs : (fun i : Fin n ↦ |Function.update x i₀ (-x i₀) i|) = fun i ↦ |x i| := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp
      · simp [hi]
    rw [habs]

/-! ### Multiplicative, Minkowski, Quasi-Triangle, and Weak Majorization Inequalities -/

/-- Multiplicative Cauchy–Schwarz inequality `H_q(|xy|) ≤ H_q(x^2)^{1/2} H_q(y^2)^{1/2}`
for `1 ≤ q`. -/
theorem homogSymmFun_abs_mul_le (n : ℕ) {q : ℝ} (hq : 1 ≤ q) (x y : Fin n → ℝ) :
    homogSymmFun n q (fun i ↦ |x i * y i|) ≤
      homogSymmFun n q (fun i ↦ x i ^ 2) ^ (1 / 2 : ℝ) *
        homogSymmFun n q (fun i ↦ y i ^ 2) ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hcs := (isSymmetricGauge_phiQSeminorm n q hq).apply_mul_le_sqrt x y
  have hrpow := Real.rpow_le_rpow (apply_nonneg (phiQSeminorm n q hq) _) hcs hq0.le
  simp only [phiQSeminorm_apply] at hrpow
  rw [phiQFun_rpow_eq n hq0,
    Real.mul_rpow (Real.rpow_nonneg (phiQFun_nonneg n q _) _)
      (Real.rpow_nonneg (phiQFun_nonneg n q _) _)] at hrpow
  have hsq : ∀ z : Fin n → ℝ,
      (phiQFun n q (fun i ↦ z i ^ 2) ^ (1 / 2 : ℝ)) ^ q =
        homogSymmFun n q (fun i ↦ z i ^ 2) ^ (1 / 2 : ℝ) := fun z ↦ by
    rw [← Real.rpow_mul (phiQFun_nonneg n q _), mul_comm (1 / 2 : ℝ) q,
      Real.rpow_mul (phiQFun_nonneg n q _), phiQFun_rpow_eq n hq0]
    have habs : (fun i : Fin n ↦ |z i ^ 2|) = fun i ↦ z i ^ 2 := by
      ext i
      exact abs_of_nonneg (sq_nonneg _)
    rw [habs]
  rwa [hsq x, hsq y] at hrpow

/-- Fractional Minkowski inequality
`H_q(|x + y|^p)^{1/(qp)} ≤ H_q(|x|^p)^{1/(qp)} + H_q(|y|^p)^{1/(qp)}` for `1 ≤ q` and `1 ≤ p`. -/
theorem homogSymmFun_rpow_abs_add_le (n : ℕ) {q p : ℝ} (hq : 1 ≤ q) (hp : 1 ≤ p)
    (x y : Fin n → ℝ) :
    homogSymmFun n q (fun i ↦ |x i + y i| ^ p) ^ (1 / (q * p)) ≤
      homogSymmFun n q (fun i ↦ |x i| ^ p) ^ (1 / (q * p)) +
        homogSymmFun n q (fun i ↦ |y i| ^ p) ^ (1 / (q * p)) := by
  let Φp := Seminorm.IsSymmetricGauge.pNorm p hp (phiQSeminorm n q hq)
    (isSymmetricGauge_phiQSeminorm n q hq)
  have htri := map_add_le_add Φp x y
  have heval : ∀ z : Fin n → ℝ,
      Φp z = homogSymmFun n q (fun i ↦ |z i| ^ p) ^ (1 / (q * p)) := fun z ↦ by
    simp only [Φp, Seminorm.IsSymmetricGauge.pNorm_apply, phiQSeminorm_apply, phiQFun_def]
    have habs : (fun i : Fin n ↦ |(|z i| ^ p)|) = fun i ↦ |z i| ^ p := by
      ext i
      exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    rw [habs, ← Real.rpow_mul (homogSymmFun_nonneg n q fun i ↦
      Real.rpow_nonneg (abs_nonneg _) p)]
    congr 1
    ring
  rw [heval (x + y), heval x, heval y] at htri
  exact htri

/-- Sub-`1` quasi-triangle inequality
`H_q(|x + y|^p)^{1/(pq)} ≤ 2^{1/p - 1} (H_q(|x|^p)^{1/(pq)} + H_q(|y|^p)^{1/(pq)})`
for `1 ≤ q` and `0 < p < 1`. -/
theorem homogSymmFun_rpow_abs_add_le_quasi (n : ℕ) {q p : ℝ} (hq : 1 ≤ q)
    (hp0 : 0 < p) (hp1 : p < 1) (x y : Fin n → ℝ) :
    homogSymmFun n q (fun i ↦ |x i + y i| ^ p) ^ (1 / (p * q)) ≤
      (2 : ℝ) ^ (1 / p - 1) *
        (homogSymmFun n q (fun i ↦ |x i| ^ p) ^ (1 / (p * q)) +
          homogSymmFun n q (fun i ↦ |y i| ^ p) ^ (1 / (p * q))) := by
  have hquasi := (isSymmetricGauge_phiQSeminorm n q hq).rpow_add_le_quasi hp0 hp1 x y
  have heval : ∀ z : Fin n → ℝ,
      (phiQSeminorm n q hq (fun i ↦ |z i| ^ p)) ^ (1 / p) =
        homogSymmFun n q (fun i ↦ |z i| ^ p) ^ (1 / (p * q)) := fun z ↦ by
    rw [phiQSeminorm_apply, phiQFun_def]
    have habs : (fun i : Fin n ↦ |(|z i| ^ p)|) = fun i ↦ |z i| ^ p := by
      ext i
      exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    rw [habs, ← Real.rpow_mul (homogSymmFun_nonneg n q fun i ↦
      Real.rpow_nonneg (abs_nonneg _) p)]
    congr 1
    ring
  have hxy : (fun i : Fin n ↦ |x i + y i| ^ p) = fun i ↦ |(x + y) i| ^ p := rfl
  rw [hxy, ← heval (x + y), ← heval x, ← heval y]
  exact hquasi

/-- Strong isotonicity of `homogSymmFun n q` on the nonnegative orthant under weak
submajorization for `1 ≤ q`. -/
theorem homogSymmFun_le_of_weaklySubmajorizedBy (n : ℕ) {q : ℝ} (hq : 1 ≤ q)
    {x y : Fin n → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : TauCeti.WeaklySubmajorizedBy x y) :
    homogSymmFun n q x ≤ homogSymmFun n q y := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hle := (isSymmetricGauge_phiQSeminorm n q hq).apply_le_of_weaklySubmajorizedBy hx hy hxy
  have hrpow := Real.rpow_le_rpow (apply_nonneg (phiQSeminorm n q hq) x) hle hq0.le
  simp only [phiQSeminorm_apply, phiQFun_rpow_eq n hq0] at hrpow
  have hx_abs : (fun i : Fin n ↦ |x i|) = x := funext fun i ↦ abs_of_nonneg (hx i)
  have hy_abs : (fun i : Fin n ↦ |y i|) = y := funext fun i ↦ abs_of_nonneg (hy i)
  rwa [hx_abs, hy_abs] at hrpow

/-! ### Li–Tsing Characterization and Schur-Convexity of `ℋ_{2q}` -/

private lemma schurConvex_apply_eigenvalues_eq_eigenvalues₀ {n : ℕ}
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : TauCeti.IsSchurConvex Φ)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    Φ hA.eigenvalues = Φ (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) := by
  let τ : Equiv.Perm (Fin n) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans
      (finCongr (Fintype.card_fin n))
  have heq : hA.eigenvalues = (hA.eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm) ∘ τ := by
    ext i
    simp [τ, Matrix.IsHermitian.eigenvalues]
  have hperm := hΦ.isPermInvariant
  rw [TauCeti.isPermInvariant_iff] at hperm
  rw [heq, hperm]

private lemma eigenvalues₀_diagonal_real_eq_sortDesc {n : ℕ} (x : Fin n → ℝ) :
    (isHermitian_diagonal_real x).eigenvalues₀ ∘ finCongr (Fintype.card_fin n).symm =
      x ∘ Tuple.sortDesc x := by
  let A := Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)
  have hA : A.IsHermitian := isHermitian_diagonal_real x
  let T := A.toEuclideanLin
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let eC : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc x
  let b := (EuclideanSpace.basisFun (Fin n) ℂ).reindex (σ.symm.trans eC)
  let μ : Fin (Fintype.card (Fin n)) → ℝ := (x ∘ σ) ∘ eC.symm
  have hμ_anti : Antitone μ := fun i j hij ↦ by
    have hij' : eC.symm i ≤ eC.symm j := by
      simpa [eC] using hij
    exact Tuple.antitone_sortDesc x hij'
  have hb_eig : ∀ k : Fin (Fintype.card (Fin n)), T (b k) = (μ k : ℂ) • b k := fun k ↦ by
    set j : Fin n := σ (eC.symm k)
    have hbj : b k = EuclideanSpace.basisFun (Fin n) ℂ j := by
      simp [b, j]
    rw [hbj]
    ext i
    change (A *ᵥ (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp) i =
      (x j : ℂ) * (EuclideanSpace.basisFun (Fin n) ℂ j).ofLp i
    rw [Matrix.mulVec_diagonal]
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [EuclideanSpace.basisFun_apply, hij]
  have heig0 : hA.eigenvalues₀ = μ :=
    hT.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace b hμ_anti hb_eig
  ext i
  simp [heig0, μ, σ, eC]

/-- **Li–Tsing forward direction**: every subadditive, `ℝ`-homogeneous, Hermitian-definite,
unitarily conjugation-invariant functional `N` on `Matrix (Fin n) (Fin n) ℂ` induces a definite
Schur-convex norm `Φ` on `Fin n → ℝ` such that `N A = Φ (hA.eigenvalues)` for every Hermitian
matrix `A`. -/
theorem liTsing_exists_isSchurConvex_norm {n : ℕ} (N : Matrix (Fin n) (Fin n) ℂ → ℝ)
    (h_add : ∀ A B : Matrix (Fin n) (Fin n) ℂ, N (A + B) ≤ N A + N B)
    (h_smul : ∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ), N (c • A) = |c| * N A)
    (h_def : ∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄, A.IsHermitian → N A = 0 → A = 0)
    (h_inv : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
      N ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) = N A) :
    ∃ Φ : Seminorm ℝ (Fin n → ℝ),
      (∀ x : Fin n → ℝ, Φ x = 0 → x = 0) ∧
      TauCeti.IsSchurConvex Φ ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄ (hA : A.IsHermitian), N A = Φ hA.eigenvalues) := by
  obtain ⟨Φ, hΦ_def, hΦ_schur, hΦ_eig0⟩ :=
    Matrix.exists_isSchurConvex_norm_of_unitarilyConjugationInvariant (𝕜 := ℂ) N
      h_add h_smul h_def h_inv
  refine ⟨Φ, hΦ_def, hΦ_schur, fun A hA ↦ ?_⟩
  rw [hΦ_eig0 hA, ← schurConvex_apply_eigenvalues_eq_eigenvalues₀ hΦ_schur hA]

/-- **Li–Tsing converse direction**: every definite Schur-convex norm `Φ` on `Fin n → ℝ` extends
to a definite, unitarily conjugation-invariant complex norm `N` on `Matrix (Fin n) (Fin n) ℂ`
such that `N A = Φ (hA.eigenvalues)` for every Hermitian matrix `A`. -/
theorem liTsing_exists_wui_norm_of_isSchurConvex {n : ℕ} (Φ : Seminorm ℝ (Fin n → ℝ))
    (hΦ_def : ∀ x : Fin n → ℝ, Φ x = 0 → x = 0)
    (hΦ_schur : TauCeti.IsSchurConvex Φ) :
    ∃ N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, N A = 0 → A = 0) ∧
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
        N ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) = N A) ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄ (hA : A.IsHermitian), N A = Φ hA.eigenvalues) := by
  obtain ⟨N, hN_def, hN_inv, hN_eig0⟩ :=
    Matrix.exists_complex_unitarilyConjugationInvariant_norm_of_isSchurConvex_norm Φ
      hΦ_def hΦ_schur
  refine ⟨N, hN_def, hN_inv, fun A hA ↦ ?_⟩
  rw [hN_eig0 hA, ← schurConvex_apply_eigenvalues_eq_eigenvalues₀ hΦ_schur hA]

/-- **Li–Tsing Hermitian characterization of weakly unitarily invariant norms**: a real-valued
functional `N₀` on `Matrix (Fin n) (Fin n) ℂ` agrees on all Hermitian matrices with a definite,
unitarily conjugation-invariant complex norm `N` if and only if there exists a definite
Schur-convex norm `Φ` on `Fin n → ℝ` such that `N₀ A = Φ (hA.eigenvalues)` for every Hermitian
matrix `A`. -/
theorem liTsing_wui_restriction_iff {n : ℕ} (N₀ : Matrix (Fin n) (Fin n) ℂ → ℝ) :
    (∃ N : Seminorm ℂ (Matrix (Fin n) (Fin n) ℂ),
      (∀ A : Matrix (Fin n) (Fin n) ℂ, N A = 0 → A = 0) ∧
      (∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ),
        N ((U : Matrix (Fin n) (Fin n) ℂ) * A * (U : Matrix (Fin n) (Fin n) ℂ)ᴴ) = N A) ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄, A.IsHermitian → N₀ A = N A)) ↔
    (∃ Φ : Seminorm ℝ (Fin n → ℝ),
      (∀ x : Fin n → ℝ, Φ x = 0 → x = 0) ∧
      TauCeti.IsSchurConvex Φ ∧
      (∀ ⦃A : Matrix (Fin n) (Fin n) ℂ⦄ (hA : A.IsHermitian), N₀ A = Φ hA.eigenvalues)) := by
  constructor
  · rintro ⟨N, hN_def, hN_inv, hN_restr⟩
    have hN_smul : ∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ), N (c • A) = |c| * N A :=
      fun c A ↦ by
        have hc : (c • A : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • A := by
          ext i j
          simp
        rw [hc, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨Φ, hΦ_def, hΦ_schur, hΦ_eig⟩ :=
      liTsing_exists_isSchurConvex_norm N (map_add_le_add N) hN_smul
        (fun A _ h0 ↦ hN_def A h0) hN_inv
    exact ⟨Φ, hΦ_def, hΦ_schur, fun A hA ↦ (hN_restr hA).trans (hΦ_eig hA)⟩
  · rintro ⟨Φ, hΦ_def, hΦ_schur, hΦ_eig⟩
    obtain ⟨N, hN_def, hN_inv, hN_eig⟩ :=
      liTsing_exists_wui_norm_of_isSchurConvex Φ hΦ_def hΦ_schur
    exact ⟨N, hN_def, hN_inv, fun A hA ↦ (hΦ_eig hA).trans (hN_eig hA).symm⟩

private lemma calH2q_rpow_inv_eq_phiPrime_diagonal (n : ℕ) {q : ℝ} (hq : 0 < q)
    (x : Fin n → ℝ) :
    calH2q n q x ^ (1 / (2 * q)) =
      phiPrime n (2 * q) (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) := by
  rw [calH2q_eq_phiPrime_rpow n hq x, ← Real.rpow_mul (phiPrime_nonneg n (2 * q) _),
    mul_one_div_cancel (mul_pos two_pos hq).ne', Real.rpow_one]

/-- The Schur-convex norm `x ↦ ℋ_{2q}(x)^{1/(2q)}` on `Fin n → ℝ` induced by `Φ'_{2q}` on
diagonal matrices for `1 ≤ q`. -/
def calH2qSeminorm (n : ℕ) (q : ℝ) (hq : 1 ≤ q) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := calH2q n q x ^ (1 / (2 * q))
  map_zero' := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [calH2q_rpow_inv_eq_phiPrime_diagonal n hq0 0]
    have h0 : (Matrix.diagonal fun i : Fin n ↦ (((0 : Fin n → ℝ) i : ℝ) : ℂ)) = 0 := by
      ext i j
      simp
    rw [h0, phiPrime_zero n (mul_pos two_pos hq0)]
  add_le' x y := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [calH2q_rpow_inv_eq_phiPrime_diagonal n hq0, calH2q_rpow_inv_eq_phiPrime_diagonal n hq0,
      calH2q_rpow_inv_eq_phiPrime_diagonal n hq0]
    have hadd : (Matrix.diagonal fun i : Fin n ↦ (((x + y) i : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Fin n ↦ (x i : ℂ)) +
          Matrix.diagonal (fun i : Fin n ↦ (y i : ℂ)) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [hadd]
    exact phiPrime_add_le n (by linarith) _ _
  neg' x := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [calH2q_rpow_inv_eq_phiPrime_diagonal n hq0, calH2q_rpow_inv_eq_phiPrime_diagonal n hq0]
    have hneg : (Matrix.diagonal fun i : Fin n ↦ (((-x) i : ℝ) : ℂ)) =
        (-1 : ℂ) • Matrix.diagonal (fun i : Fin n ↦ (x i : ℂ)) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [hneg, phiPrime_smul n (mul_pos two_pos hq0), norm_neg, norm_one, one_mul]
  smul' c x := by
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    rw [calH2q_rpow_inv_eq_phiPrime_diagonal n hq0, calH2q_rpow_inv_eq_phiPrime_diagonal n hq0]
    have hsm : (Matrix.diagonal fun i : Fin n ↦ (((c • x) i : ℝ) : ℂ)) =
        (c : ℂ) • Matrix.diagonal (fun i : Fin n ↦ (x i : ℂ)) := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    rw [hsm, phiPrime_smul n (mul_pos two_pos hq0), Complex.norm_real]

/-- Definitional expansion of `calH2qSeminorm`. -/
theorem calH2qSeminorm_def (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    calH2qSeminorm n q hq x = calH2q n q x ^ (1 / (2 * q)) := by
  rfl

/-- Evaluation of `calH2qSeminorm` at `x`. -/
@[simp, grind =]
theorem calH2qSeminorm_apply (n : ℕ) (q : ℝ) (hq : 1 ≤ q) (x : Fin n → ℝ) :
    calH2qSeminorm n q hq x = calH2q n q x ^ (1 / (2 * q)) := by
  rfl

/-- Definiteness of `calH2qSeminorm`: `ℋ_{2q}(x)^{1/(2q)} = 0 ↔ x = 0`. -/
theorem calH2qSeminorm_eq_zero_iff (n : ℕ) (q : ℝ) (hq : 1 ≤ q) {x : Fin n → ℝ} :
    calH2qSeminorm n q hq x = 0 ↔ x = 0 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  rw [calH2qSeminorm_apply, calH2q_rpow_inv_eq_phiPrime_diagonal n hq0,
    phiPrime_eq_zero_iff (mul_pos two_pos hq0)]
  constructor
  · intro h
    ext i
    simpa using congrFun (congrFun h i) i
  · rintro rfl
    ext i j
    simp

/-- Schur-convexity of the norm `calH2qSeminorm n q hq` (`x ↦ ℋ_{2q}(x)^{1/(2q)}`) via the
Li–Tsing characterization applied to `phiPrime n (2 * q)`. -/
theorem isSchurConvex_calH2qSeminorm (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    TauCeti.IsSchurConvex (calH2qSeminorm n q hq) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hsmul : ∀ (c : ℝ) (A : Matrix (Fin n) (Fin n) ℂ),
      phiPrime n (2 * q) (c • A) = |c| * phiPrime n (2 * q) A := fun c A ↦ by
    have hc : (c • A : Matrix (Fin n) (Fin n) ℂ) = (c : ℂ) • A := by ext i j; simp
    rw [hc, phiPrime_smul n (mul_pos two_pos hq0), Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨Φ, _, hΦ_schur, hΦ_eig0⟩ :=
    Matrix.exists_isSchurConvex_norm_of_unitarilyConjugationInvariant (𝕜 := ℂ)
      (phiPrime n (2 * q)) (phiPrime_add_le n (by linarith)) hsmul
      (fun A _ h0 ↦ (phiPrime_eq_zero_iff (mul_pos two_pos hq0)).mp h0)
      (phiPrime_conj_unitary (2 * q))
  have hperm := hΦ_schur.isPermInvariant
  rw [TauCeti.isPermInvariant_iff] at hperm
  have heq : (calH2qSeminorm n q hq : (Fin n → ℝ) → ℝ) = Φ := by
    ext x
    rw [calH2qSeminorm_apply, calH2q_rpow_inv_eq_phiPrime_diagonal n hq0 x,
      hΦ_eig0 (isHermitian_diagonal_real x), eigenvalues₀_diagonal_real_eq_sortDesc x, hperm]
  rwa [heq]

/-- Schur-convexity of `calH2q n q` on `Fin n → ℝ` for `1 ≤ q`. -/
theorem isSchurConvex_calH2q (n : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    TauCeti.IsSchurConvex (calH2q n q) := by
  have h2q_pos : 0 < 2 * q := by linarith
  have hg_mono : MonotoneOn (fun t : ℝ ↦ t ^ (2 * q)) (Set.Ici 0) :=
    fun _ ha _ _ hab ↦ Real.rpow_le_rpow ha hab h2q_pos.le
  have hmaps : Set.MapsTo (calH2qSeminorm n q hq) Set.univ (Set.Ici 0) :=
    fun x _ ↦ apply_nonneg (calH2qSeminorm n q hq) x
  have hcomp : TauCeti.IsSchurConvexOn Set.univ
      ((fun t : ℝ ↦ t ^ (2 * q)) ∘ calH2qSeminorm n q hq) :=
    ((isSchurConvex_calH2qSeminorm n q hq).isSchurConvexOn Set.univ).comp_monotoneOn hg_mono hmaps
  have heq : ((fun t : ℝ ↦ t ^ (2 * q)) ∘ calH2qSeminorm n q hq) = calH2q n q := by
    ext x
    simp only [Function.comp_apply, calH2qSeminorm_apply, one_div]
    exact Real.rpow_inv_rpow (calH2q_nonneg n q x) h2q_pos.ne'
  rw [← heq]
  exact TauCeti.isSchurConvex_iff_isSchurConvexOn_univ.mpr hcomp

/-! ### Exponent Interpolation Inequality for `H_q` -/

/-- Pointwise spherical McCarthy inequality for diagonal positive semidefinite matrices:
`(∑ i, x_i^p ‖ξ_i‖^2)^{q/p} ≤ ∑ i, x_i^q ‖ξ_i‖^2` on the unit sphere for `1 ≤ p ≤ q`
and `0 ≤ x`. -/
theorem mccarthy_sphere_diagonal_rpow_le {n : ℕ} {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {x : Fin n → ℝ} (hx : 0 ≤ x) (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (∑ i : Fin n, x i ^ p * ‖ξ.val i‖ ^ 2) ^ (q / p) ≤
      ∑ i : Fin n, x i ^ q * ‖ξ.val i‖ ^ 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hqp : 1 ≤ q / p := (one_le_div hp_pos).mpr hpq
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun t : ℝ ↦ t ^ (q / p)) := convexOn_rpow hqp
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ‖ξ.val i‖ ^ 2 :=
    fun _ _ ↦ sq_nonneg _
  have hw_sum : ∑ i : Fin n, ‖ξ.val i‖ ^ 2 = 1 := by
    have hnorm : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ ℂ) ξ.val
    rw [hnorm, one_pow] at hsq
    exact hsq.symm
  have hjensen := hconv.map_sum_le hw_nn hw_sum (fun i _ ↦ Real.rpow_nonneg (hx i) p)
  have hlhs : (∑ i : Fin n, ‖ξ.val i‖ ^ 2 • (x i ^ p)) =
      ∑ i : Fin n, x i ^ p * ‖ξ.val i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have hrhs : (∑ i : Fin n, ‖ξ.val i‖ ^ 2 • ((x i ^ p) ^ (q / p))) =
      ∑ i : Fin n, x i ^ q * ‖ξ.val i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, ← Real.rpow_mul (hx i), mul_div_cancel₀ q hp_pos.ne', mul_comm]
  rwa [hlhs, hrhs] at hjensen

/-- Power interpolation inequality `H_q(x^p) ≤ H_p(x^q)` for `1 ≤ p ≤ q` and `0 ≤ x`. -/
theorem homogSymmFun_rpow_le_homogSymmFun_rpow (n : ℕ) {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    {x : Fin n → ℝ} (hx : 0 ≤ x) :
    homogSymmFun n q (fun i ↦ x i ^ p) ≤ homogSymmFun n p (fun i ↦ x i ^ q) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_pos : 0 < q := hp_pos.trans_le hpq
  rw [homogSymmFun_eq_integral_sum, homogSymmFun_eq_integral_sum]
  refine integral_mono (integrable_sum_mul_norm_sq_rpow _ hq_pos.le)
    (integrable_sum_mul_norm_sq_rpow _ hp_pos.le) fun ξ ↦ ?_
  have hmcc := mccarthy_sphere_diagonal_rpow_le hp hpq hx ξ
  have hsum_nn : 0 ≤ ∑ i : Fin n, x i ^ p * ‖ξ.val i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.rpow_nonneg (hx i) p) (sq_nonneg _)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn (q / p)) hmcc hp_pos.le
  rwa [← Real.rpow_mul hsum_nn, div_mul_cancel₀ q hp_pos.ne'] at hrpow

/-! ### Bhatia–Davis Quotient Symmetric Gauge `H_{q,q'}` -/

/-- The Bhatia–Davis quotient symmetric gauge `H_{q,q'} = Φ_q ÷ Φ_{q'}` on `Fin n → ℝ` for
`0 < n`, `1 ≤ q`, and `1 ≤ q'`. -/
def homogQuotientGauge (n : ℕ) (hn : 0 < n) (q q' : ℝ) (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    Seminorm ℝ (Fin n → ℝ) :=
  Seminorm.IsSymmetricGauge.quotientGauge
    (phiQSeminorm n q hq) (phiQSeminorm n q' hq')
    (isSymmetricGauge_phiQSeminorm n q hq)
    (isSymmetricGauge_phiQSeminorm n q' hq')
    (fun _ hy ↦ (isSymmetricGauge_phiQSeminorm n q' hq').pos_of_ne_zero
      (phiQSeminorm_ne_zero hn q' hq') hy)

/-- Definitional expansion of `homogQuotientGauge`. -/
theorem homogQuotientGauge_def (n : ℕ) (hn : 0 < n) (q q' : ℝ) (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    homogQuotientGauge n hn q q' hq hq' =
      Seminorm.IsSymmetricGauge.quotientGauge
        (phiQSeminorm n q hq) (phiQSeminorm n q' hq')
        (isSymmetricGauge_phiQSeminorm n q hq)
        (isSymmetricGauge_phiQSeminorm n q' hq')
        (fun _ hy ↦ (isSymmetricGauge_phiQSeminorm n q' hq').pos_of_ne_zero
          (phiQSeminorm_ne_zero hn q' hq') hy) := by
  rfl

/-- Evaluation of `homogQuotientGauge` as a supremum over nonzero multipliers. -/
@[simp, grind =]
theorem homogQuotientGauge_apply (n : ℕ) (hn : 0 < n) (q q' : ℝ) (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (x : Fin n → ℝ) :
    homogQuotientGauge n hn q q' hq hq' x =
      sSup { phiQFun n q (fun i ↦ y i * x i) / phiQFun n q' y |
        (y : Fin n → ℝ) (_ : y ≠ 0) } := by
  rfl

/-- `homogQuotientGauge` is a symmetric gauge function on `Fin n → ℝ`. -/
theorem isSymmetricGauge_homogQuotientGauge (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') :
    (homogQuotientGauge n hn q q' hq hq').IsSymmetricGauge :=
  Seminorm.IsSymmetricGauge.isSymmetricGauge_quotientGauge _ _ _ _ _

/-- Decreasing-cone representation of `homogQuotientGauge` over nonzero antitone nonnegative
tuples paired with `TauCeti.decSort |x|`. -/
theorem homogQuotientGauge_eq_sSup_decSort (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (x : Fin n → ℝ) :
    homogQuotientGauge n hn q q' hq hq' x =
      sSup { phiQFun n q (fun i ↦ y i * TauCeti.decSort (fun j ↦ |x j|) i) / phiQFun n q' y |
        (y : Fin n → ℝ) (_ : y ≠ 0 ∧ Antitone y ∧ 0 ≤ y) } := by
  rw [homogQuotientGauge_def]
  exact Seminorm.IsSymmetricGauge.quotientGauge_apply_eq_sSup_decSort _ _ _ _ _ x

/-- Exact value of `homogQuotientGauge` on a standard basis vector `Pi.single i₀ 1`. -/
theorem homogQuotientGauge_single_one (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (i₀ : Fin n) :
    homogQuotientGauge n hn q q' hq hq' (Pi.single i₀ 1) =
      phiQSeminorm n q hq (Pi.single i₀ 1) / phiQSeminorm n q' hq' (Pi.single i₀ 1) := by
  let u : Fin n → ℝ := Pi.single i₀ 1
  have hu_ne : u ≠ 0 := fun h ↦ by
    have h1 := congrFun h i₀
    simp [u] at h1
  have hgu_pos : 0 < phiQSeminorm n q' hq' u :=
    (isSymmetricGauge_phiQSeminorm n q' hq').pos_of_ne_zero
      (phiQSeminorm_ne_zero hn q' hq') hu_ne
  have hfu_nn : 0 ≤ phiQSeminorm n q hq u := apply_nonneg _ u
  have hterm_le : ∀ y : Fin n → ℝ, y ≠ 0 →
      phiQFun n q (fun i ↦ y i * u i) / phiQFun n q' y ≤
        phiQSeminorm n q hq u / phiQSeminorm n q' hq' u := fun y hy ↦ by
    have hgy_pos : 0 < phiQSeminorm n q' hq' y :=
      (isSymmetricGauge_phiQSeminorm n q' hq').pos_of_ne_zero
        (phiQSeminorm_ne_zero hn q' hq') hy
    have hmul_eq : (fun i : Fin n ↦ y i * u i) = y i₀ • u := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · simp [u]
      · simp [u, hi]
    have habs_le : |y i₀ • u| ≤ |y| := fun i ↦ by
      rcases eq_or_ne i i₀ with rfl | hi
      · simp [u]
      · simp [u, hi]
    have hgle : |y i₀| * phiQSeminorm n q' hq' u ≤ phiQSeminorm n q' hq' y := by
      calc |y i₀| * phiQSeminorm n q' hq' u
          = phiQSeminorm n q' hq' (y i₀ • u) := by
              rw [map_smul_eq_mul, Real.norm_eq_abs]
        _ ≤ phiQSeminorm n q' hq' y :=
              (isSymmetricGauge_phiQSeminorm n q' hq').apply_le_of_abs_le habs_le
    have hfle : phiQFun n q (fun i ↦ y i * u i) = |y i₀| * phiQSeminorm n q hq u := by
      rw [← phiQSeminorm_apply n q hq, hmul_eq, map_smul_eq_mul, Real.norm_eq_abs]
    rw [hfle, ← phiQSeminorm_apply n q' hq' y, div_le_div_iff₀ hgy_pos hgu_pos]
    have hmul_nn := mul_le_mul_of_nonneg_left hgle hfu_nn
    linarith
  rw [homogQuotientGauge_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, u, hu_ne, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hterm_le y hy
  · refine le_csSup ⟨phiQSeminorm n q hq u / phiQSeminorm n q' hq' u, ?_⟩ ⟨u, hu_ne, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hterm_le y hy
    · have huu : (fun i : Fin n ↦ u i * u i) = u := by
        ext i
        rcases eq_or_ne i i₀ with rfl | hi
        · simp [u]
        · simp [u, hi]
      rw [huu, phiQSeminorm_apply, phiQSeminorm_apply]

/-- Definiteness of `homogQuotientGauge` for `0 < n`. -/
theorem homogQuotientGauge_eq_zero_iff (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') {x : Fin n → ℝ} :
    homogQuotientGauge n hn q q' hq hq' x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ map_zero _⟩
  have hne : homogQuotientGauge n hn q q' hq hq' ≠ 0 := fun h0 ↦ by
    let e₀ : Fin n := ⟨0, hn⟩
    have he₀ : (Pi.single e₀ (1 : ℝ) : Fin n → ℝ) ≠ 0 := fun h ↦ by
      have h1 := congrFun h e₀
      simp at h1
    have hpos : 0 < homogQuotientGauge n hn q q' hq hq' (Pi.single e₀ 1) := by
      rw [homogQuotientGauge_single_one]
      exact div_pos
        ((isSymmetricGauge_phiQSeminorm n q hq).pos_of_ne_zero
          (phiQSeminorm_ne_zero hn q hq) he₀)
        ((isSymmetricGauge_phiQSeminorm n q' hq').pos_of_ne_zero
          (phiQSeminorm_ne_zero hn q' hq') he₀)
    have hval0 : homogQuotientGauge n hn q q' hq hq' (Pi.single e₀ 1) = 0 := by
      rw [h0]
      rfl
    exact hpos.ne' hval0
  exact (isSymmetricGauge_homogQuotientGauge n hn q q' hq hq').eq_zero_of_apply_eq_zero hne hx

/-- Multiplicative Cauchy–Schwarz inequality for `homogQuotientGauge`. -/
theorem homogQuotientGauge_mul_le_sqrt (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') (x y : Fin n → ℝ) :
    homogQuotientGauge n hn q q' hq hq' (fun i ↦ x i * y i) ≤
      (homogQuotientGauge n hn q q' hq hq' (fun i ↦ x i ^ 2)) ^ (1 / 2 : ℝ) *
        (homogQuotientGauge n hn q q' hq hq' (fun i ↦ y i ^ 2)) ^ (1 / 2 : ℝ) :=
  (isSymmetricGauge_homogQuotientGauge n hn q q' hq hq').apply_mul_le_sqrt x y

/-- Fractional Minkowski inequality for `homogQuotientGauge` when `1 ≤ p`. -/
theorem homogQuotientGauge_rpow_add_le (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    (homogQuotientGauge n hn q q' hq hq' (fun i ↦ |x i + y i| ^ p)) ^ (1 / p) ≤
      (homogQuotientGauge n hn q q' hq hq' (fun i ↦ |x i| ^ p)) ^ (1 / p) +
        (homogQuotientGauge n hn q q' hq hq' (fun i ↦ |y i| ^ p)) ^ (1 / p) := by
  let Gp := Seminorm.IsSymmetricGauge.pNorm p hp (homogQuotientGauge n hn q q' hq hq')
    (isSymmetricGauge_homogQuotientGauge n hn q q' hq hq')
  have htri := map_add_le_add Gp x y
  simp only [Gp, Seminorm.IsSymmetricGauge.pNorm_apply] at htri
  exact htri

/-- Sub-`1` quasi-triangle inequality for `homogQuotientGauge` when `0 < p < 1`. -/
theorem homogQuotientGauge_rpow_add_le_quasi (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : Fin n → ℝ) :
    (homogQuotientGauge n hn q q' hq hq' (fun i ↦ |x i + y i| ^ p)) ^ (1 / p) ≤
      (2 : ℝ) ^ (1 / p - 1) *
        ((homogQuotientGauge n hn q q' hq hq' (fun i ↦ |x i| ^ p)) ^ (1 / p) +
          (homogQuotientGauge n hn q q' hq hq' (fun i ↦ |y i| ^ p)) ^ (1 / p)) :=
  (isSymmetricGauge_homogQuotientGauge n hn q q' hq hq').rpow_add_le_quasi hp0 hp1 x y

/-- Weak submajorization monotonicity for `homogQuotientGauge` on the nonnegative orthant. -/
theorem homogQuotientGauge_le_of_weaklySubmajorizedBy (n : ℕ) (hn : 0 < n) (q q' : ℝ)
    (hq : 1 ≤ q) (hq' : 1 ≤ q') {x y : Fin n → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : TauCeti.WeaklySubmajorizedBy x y) :
    homogQuotientGauge n hn q q' hq hq' x ≤ homogQuotientGauge n hn q q' hq hq' y :=
  (isSymmetricGauge_homogQuotientGauge n hn q q' hq hq').apply_le_of_weaklySubmajorizedBy
    hx hy hxy

/-- General self-quotient upper bound `H_{q,q}(x) ≤ Φ_q(e_{i₀})⁻¹ * Φ_q(x)`. -/
theorem homogQuotientGauge_self_le (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : 1 ≤ q)
    (i₀ : Fin n) (x : Fin n → ℝ) :
    homogQuotientGauge n hn q q hq hq x ≤
      (phiQSeminorm n q hq (Pi.single i₀ 1))⁻¹ * phiQSeminorm n q hq x := by
  rw [homogQuotientGauge_def]
  exact Seminorm.IsSymmetricGauge.quotientGauge_self_le (phiQSeminorm n q hq)
    (isSymmetricGauge_phiQSeminorm n q hq)
    (fun _ hy ↦ (isSymmetricGauge_phiQSeminorm n q hq).pos_of_ne_zero
      (phiQSeminorm_ne_zero hn q hq) hy) i₀ x

/-! ### Explicit `Fin 2` Evaluations and Source Discrepancy Counterexamples -/

/-- Closed form `H_1(z_0, z_1) = (z_0 + z_1) / 2` on `Fin 2 → ℝ`. -/
theorem homogSymmFun_two_one (z : Fin 2 → ℝ) :
    homogSymmFun 2 1 z = (z 0 + z 1) / 2 := by
  have hc := eval_homogSymmPoly_eq_homogSymmFun (by decide : 0 < 2) 1 z
  rw [eval_homogSymmPoly_eq_integral_rayleighFn (by decide : 0 < 2) 1 z] at hc
  simp only [pow_one, Nat.cast_one] at hc
  rw [integral_rayleighFn_eq_trace_div (by decide : 0 < 2)] at hc
  have hre := congrArg Complex.re hc.symm
  simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hre

/-- Closed form `H_2(z_0, z_1) = (z_0^2 + z_1^2 + z_0 z_1) / 3` on `Fin 2 → ℝ`. -/
theorem homogSymmFun_two_two (z : Fin 2 → ℝ) :
    homogSymmFun 2 2 z = (z 0 ^ 2 + z 1 ^ 2 + z 0 * z 1) / 3 := by
  have hc := eval_homogSymmPoly_eq_homogSymmFun (by decide : 0 < 2) 2 z
  rw [eval_homogSymmPoly_eq_integral_rayleighFn (by decide : 0 < 2) 2 z] at hc
  have hsq : ∫ ξ, rayleighFn 2 (Matrix.diagonal fun i : Fin 2 ↦ (z i : ℂ)) ξ ^ 2
      ∂(complexSphereMeasure 2) =
      (((z 0 ^ 2 + z 1 ^ 2 + z 0 * z 1) / 3 : ℝ) : ℂ) := by
    have h2 := integral_complexSphere_fin_two_rayleigh_sq
      (Matrix.diagonal fun i : Fin 2 ↦ (z i : ℂ))
    have hfun : (fun ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ↦
        rayleighFn 2 (Matrix.diagonal fun i : Fin 2 ↦ (z i : ℂ)) ξ ^ 2) =
        fun ξ ↦ ⟪ξ.val, WithLp.toLp 2
          ((Matrix.diagonal fun i : Fin 2 ↦ (z i : ℂ)) *ᵥ ξ.val)⟫_ℂ ^ 2 := by
      ext ξ
      rfl
    have h01 : Matrix.diagonal (fun i : Fin 2 ↦ (z i : ℂ)) 0 1 = 0 :=
      Matrix.diagonal_apply_ne _ (by decide)
    rw [hfun, h2, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, h01, zero_mul, add_zero]
    push_cast
    ring
  rw [hsq, Nat.cast_ofNat] at hc
  exact Complex.ofReal_injective hc.symm

/-- Identity `ℋ_2(z) = H_2(z)` on `Fin n → ℝ`. -/
theorem calH2q_one_eq_homogSymmFun_two (n : ℕ) (z : Fin n → ℝ) :
    calH2q n 1 z = homogSymmFun n 2 z := by
  rw [calH2q_def, homogSymmFun_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [Real.rpow_one, ← Real.rpow_two]

/-- Strict non-vacuity witness for power interpolation on `Fin 2`: at `p = 1 < 2 = q` and
`x = ![1, 0]`, `H_2(x^1) = 1 / 3 < 1 / 2 = H_1(x^2)`. -/
theorem homogSymmFun_interpolation_strict_fin_two :
    homogSymmFun 2 2 (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (1 : ℝ)) = 1 / 3 ∧
      homogSymmFun 2 1 (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (2 : ℝ)) = 1 / 2 ∧
      homogSymmFun 2 2 (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (1 : ℝ)) <
        homogSymmFun 2 1 (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (2 : ℝ)) := by
  have hx1 : (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (1 : ℝ)) = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  have hx2 : (fun i : Fin 2 ↦ ![(1 : ℝ), 0] i ^ (2 : ℝ)) = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  rw [hx1, hx2, homogSymmFun_two_two, homogSymmFun_two_one]
  norm_num

/-- **Counterexample to the unbound `H_k` subscript**: at `n = 2`, `q = 1`, `p = 1`, `k = 2`,
`x = ![1, 0]`, and `y = ![0, 0]`, `H_1(|x + y|^1)^{1/1} = 1 / 2` exceeds
`H_2(|x|^1)^{1/1} + H_1(|y|^1)^{1/1} = 1 / 3`. -/
theorem errata_cor3_1_n2_subscript_counterexample :
    let x : Fin 2 → ℝ := ![1, 0]
    let y : Fin 2 → ℝ := ![0, 0]
    homogSymmFun 2 1 (fun i ↦ |x i + y i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1)) = 1 / 2 ∧
      homogSymmFun 2 2 (fun i ↦ |x i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1)) +
        homogSymmFun 2 1 (fun i ↦ |y i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1)) = 1 / 3 ∧
      ¬ (homogSymmFun 2 1 (fun i ↦ |x i + y i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1)) ≤
          homogSymmFun 2 2 (fun i ↦ |x i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1)) +
            homogSymmFun 2 1 (fun i ↦ |y i| ^ (1 : ℝ)) ^ (1 / ((1 : ℝ) * 1))) := by
  dsimp only
  have hxy : (fun i : Fin 2 ↦ |![(1 : ℝ), 0] i + ![(0 : ℝ), 0] i| ^ (1 : ℝ)) = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  have hx : (fun i : Fin 2 ↦ |![(1 : ℝ), 0] i| ^ (1 : ℝ)) = ![1, 0] := by
    ext i; fin_cases i <;> norm_num
  have hy : (fun i : Fin 2 ↦ |![(0 : ℝ), 0] i| ^ (1 : ℝ)) = ![0, 0] := by
    ext i; fin_cases i <;> norm_num
  rw [hxy, hx, hy, homogSymmFun_two_one, homogSymmFun_two_two, homogSymmFun_two_one]
  norm_num

/-- **Counterexample to the mismatched intermediate exponents**: on `Fin 2` at `q = 1`,
`x = ![1/2, 1/2]` satisfies `MajorizedBy x x` with `ℋ_2(x)^{1/2} = 1 / 2 > 1 / 4 = ℋ_2(x)`,
while `x' = ![2, 2]` satisfies `MajorizedBy x' x'` with `ℋ_2(x') = 4 > 2 = ℋ_2(x')^{1/2}`. -/
theorem errata_cor3_4_exponent_counterexample :
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let x' : Fin 2 → ℝ := ![2, 2]
    TauCeti.MajorizedBy x x ∧
      calH2q 2 1 x = 1 / 4 ∧
      calH2q 2 1 x ^ (1 / (2 * (1 : ℝ))) = 1 / 2 ∧
      ¬ (calH2q 2 1 x ^ (1 / (2 * (1 : ℝ))) ≤ calH2q 2 1 x) ∧
      TauCeti.MajorizedBy x' x' ∧
      calH2q 2 1 x' = 4 ∧
      calH2q 2 1 x' ^ (1 / (2 * (1 : ℝ))) = 2 ∧
      ¬ (calH2q 2 1 x' ≤ calH2q 2 1 x' ^ (1 / (2 * (1 : ℝ)))) := by
  dsimp only
  have hmaj1 : TauCeti.MajorizedBy ![(1 / 2 : ℝ), 1 / 2] ![(1 / 2 : ℝ), 1 / 2] :=
    TauCeti.majorizedBy_fin2_iff.mpr ⟨le_rfl, rfl⟩
  have hmaj2 : TauCeti.MajorizedBy ![(2 : ℝ), 2] ![(2 : ℝ), 2] :=
    TauCeti.majorizedBy_fin2_iff.mpr ⟨le_rfl, rfl⟩
  have hv1 : calH2q 2 1 ![(1 / 2 : ℝ), 1 / 2] = 1 / 4 := by
    rw [calH2q_one_eq_homogSymmFun_two, homogSymmFun_two_two]
    norm_num
  have hv2 : calH2q 2 1 ![(2 : ℝ), 2] = 4 := by
    rw [calH2q_one_eq_homogSymmFun_two, homogSymmFun_two_two]
    norm_num
  have hr1 : (1 / 4 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 1 / 2 := by
    have hsq : (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hr2 : (4 : ℝ) ^ (1 / (2 * (1 : ℝ))) = 2 := by
    have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨hmaj1, hv1, ?_, ?_, hmaj2, hv2, ?_, ?_⟩
  · rw [hv1, hr1]
  · rw [hv1, hr1]; norm_num
  · rw [hv2, hr2]
  · rw [hv2, hr2]; norm_num

/-- **Counterexample to the `q = q'` self-quotient side claim**: on `Fin 2` at `q = q' = 1`
and `x = ![1, 0]`, `H_{1,1}(1, 0) = 1` whereas `Φ_1(1, 0) = H_1(1, 0) = 1 / 2`, so
`homogQuotientGauge 2 _ 1 1 _ _ ≠ phiQSeminorm 2 1 _`. -/
theorem errata_remark3_1_self_quotient_counterexample :
    homogQuotientGauge 2 (by decide) 1 1 le_rfl le_rfl ![1, 0] = 1 ∧
      phiQSeminorm 2 1 le_rfl ![1, 0] = 1 / 2 ∧
      homogQuotientGauge 2 (by decide) 1 1 le_rfl le_rfl ≠ phiQSeminorm 2 1 le_rfl := by
  have hsingle : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) = ![1, 0] := by
    ext i
    fin_cases i <;> simp
  have hphi_e1 : phiQSeminorm 2 1 le_rfl ![1, 0] = 1 / 2 := by
    rw [phiQSeminorm_apply, phiQFun_def, div_self one_ne_zero, Real.rpow_one]
    have habs : (fun i : Fin 2 ↦ |![(1 : ℝ), 0] i|) = ![1, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [habs, homogSymmFun_two_one]
    norm_num
  have hquot_eq : homogQuotientGauge 2 (by decide) 1 1 le_rfl le_rfl ![1, 0] = 1 := by
    rw [← hsingle, homogQuotientGauge_single_one, hsingle, hphi_e1]
    norm_num
  refine ⟨hquot_eq, hphi_e1, fun h ↦ ?_⟩
  have heval := congrArg (fun f : Seminorm ℝ (Fin 2 → ℝ) ↦ f ![1, 0]) h
  rw [hquot_eq, hphi_e1] at heval
  norm_num at heval

end Papers.arxiv_2106_03810

end
