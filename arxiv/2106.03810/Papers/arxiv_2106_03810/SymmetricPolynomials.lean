module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. A. Issa, B. Mourad, H. Abbass, "New
   applications to combinatorics and invariant matrix norms of an integral representation of
   natural powers of the numerical values", arXiv:2106.03810 (v1),
   https://arxiv.org/abs/2106.03810. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_03810.MatrixNorms
public import Papers.arxiv_2106_03810.SphereRayleigh
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Symmetric Function Gauges and Modified Fourth-Order W.U.I. Norms (`arXiv:2106.03810v1`)

Core definitions and APIs for the normalized complete homogeneous symmetric polynomials `H_k`,
symmetric functions `H_q`, gauge functions `Φ_q`, Schur-convex functionals `ℋ_{2q}`, spherical
moments `(E, V, μ_4)`, and the modified weakly unitarily invariant norm families `N_Ψ`,
`N_{Ψ_0}`, and `N_{Ψ,α}` in `arXiv:2106.03810v1`.

## Main declarations

- `homogSymmPoly`, `homogSymmPoly_eval`, `homogSymmFun`, `phiQFun`, `calH2q`.
- `sphereExpectation`, `sphereVariance`, `sphereFourthCentralMoment`.
- `psiFunNorm`, `psiNorm`, `psiZeroFunNorm`, `psiZeroNorm`, `psiAlphaNorm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.03810v1`, Corollary 3.4,
and Corollary 4.2).

## Formalization Notes

None in these definitions; see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped InnerProductSpace Matrix ComplexOrder MatrixOrder ComplexStarModule ENNReal

namespace Papers.arxiv_2106_03810

/-! ### Complete Homogeneous Symmetric Functions and Schur-Convex Functions -/

/-- The normalized complete `k`-homogeneous symmetric polynomial `H_k = c_{n,k}^{-1} h_k` in
`MvPolynomial (Fin n) ℂ`. -/
def homogSymmPoly (n k : ℕ) : MvPolynomial (Fin n) ℂ :=
  ((sphereNormConst n k : ℂ)⁻¹) • MvPolynomial.hsymm (Fin n) ℂ k

/-- Definitional expansion of `homogSymmPoly`. -/
theorem homogSymmPoly_def (n k : ℕ) :
    homogSymmPoly n k =
      ((sphereNormConst n k : ℂ)⁻¹) • MvPolynomial.hsymm (Fin n) ℂ k :=
  rfl

/-- Evaluation of `homogSymmPoly` as a normalized sum of monomials of degree `k`. -/
theorem homogSymmPoly_eval {n : ℕ} (hn : 0 < n) (k : ℕ) (z : Fin n → ℂ) :
    MvPolynomial.eval z (homogSymmPoly n k) =
      ((Nat.factorial k * Nat.factorial (n - 1) : ℂ) / (Nat.factorial (n + k - 1) : ℂ)) *
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k, ∏ i : Fin n, z i ^ α i := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [homogSymmPoly_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
    TauCeti.hsymm_eq_sum_piAntidiag, map_sum]
  congr 1
  · have hcf : (sphereNormConst n k : ℂ) =
        (Nat.factorial (n + k - 1) : ℂ) /
          ((Nat.factorial k : ℂ) * (Nat.factorial (n - 1) : ℂ)) := by
      have hr := sphereNormConst_eq_factorial hn k
      have hnk : n - 1 + k = n + k - 1 := by omega
      rw [hnk] at hr
      have hc := congrArg Complex.ofReal hr
      push_cast at hc
      rw [hc]
      ring
    rw [hcf, inv_div]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [map_prod, map_pow]

/-- The `q`-homogeneous symmetric function `H_q(x) = ∫ (⟨X ξ, ξ⟩)^q dσ(ξ)` on `Fin n → ℝ`
where `X = diag(x)`. -/
def homogSymmFun (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ ξ, (RCLike.re ⟪ξ.val,
    (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ) ^ q
    ∂(complexSphereMeasure n)

/-- Definitional expansion of `homogSymmFun`. -/
theorem homogSymmFun_def (n : ℕ) (q : ℝ) (x : Fin n → ℝ) :
    homogSymmFun n q x =
      ∫ ξ, (RCLike.re ⟪ξ.val,
        (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ) ^ q
        ∂(complexSphereMeasure n) :=
  rfl

/-- Coordinate Rayleigh evaluation for diagonal matrices:
`Re ⟪ξ, diag(x) ξ⟫ = ∑ i, x i * ‖ξ i‖^2`. -/
theorem re_inner_diagonal_eq_sum (n : ℕ) (x : Fin n → ℝ)
    (ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    RCLike.re ⟪ξ.val, (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ =
      ∑ i : Fin n, x i * ‖ξ.val i‖ ^ 2 := by
  rw [PiLp.inner_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change RCLike.re (inner ℂ (ξ.val i)
    (((Matrix.diagonal fun j : Fin n ↦ (x j : ℂ)) *ᵥ ξ.val.ofLp) i)) = _
  rw [Matrix.mulVec_diagonal, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]

/-- Integral sum representation `H_q(x) = ∫ (∑ i, x_i |ξ_i|^2)^q dσ(ξ)`. -/
theorem homogSymmFun_eq_integral_sum (n : ℕ) (q : ℝ) (x : Fin n → ℝ) :
    homogSymmFun n q x =
      ∫ ξ, (∑ i : Fin n, x i * ‖ξ.val i‖ ^ 2) ^ q ∂(complexSphereMeasure n) := by
  rw [homogSymmFun_def]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [re_inner_diagonal_eq_sum]

/-- Nonnegativity of `homogSymmFun` for `0 ≤ x`. -/
theorem homogSymmFun_nonneg (n : ℕ) (q : ℝ) {x : Fin n → ℝ} (hx : 0 ≤ x) :
    0 ≤ homogSymmFun n q x := by
  rw [homogSymmFun_eq_integral_sum]
  refine integral_nonneg fun ξ ↦ Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (sq_nonneg _)) q

/-- Bridge `H_q(|x|) = N_q(diag x)^q` for `0 < q`. -/
theorem homogSymmFun_abs_eq_normNq_rpow (n : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    homogSymmFun n q (fun i ↦ |x i|) =
      normNq n q (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ^ q := by
  have habs_diag : CFC.abs (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) =
      Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ) := by
    have hD : (Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦
        RCLike.nonneg_iff.mpr ⟨by simp, by simp⟩
    have hsq : star (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) *
        (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) =
        (Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)) *
          (Matrix.diagonal fun i : Fin n ↦ ((|x i| : ℝ) : ℂ)) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
      rw [← sq, ← sq_abs, sq]
    rw [CFC.abs, hsq]
    exact CFC.sqrt_mul_self _ hD.nonneg
  have hr := congrArg (· ^ q)
    (normNq_eq_integral_re_inner n q (Matrix.diagonal fun i ↦ (x i : ℂ)))
  have hB : (CFC.abs (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ))).PosSemidef :=
    Matrix.posSemidef_abs _
  have hpos : LinearMap.IsPositive
      (CFC.abs (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ))).toEuclideanLin :=
    Matrix.isPositive_toEuclideanLin_iff.mpr hB
  have hnn : ∀ ξ : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      0 ≤ RCLike.re ⟪ξ.val,
        (CFC.abs (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ))).toEuclideanLin ξ.val⟫_ℂ :=
    fun ξ ↦ by
      rw [← inner_conj_symm, RCLike.conj_re]
      exact hpos.re_inner_nonneg_left ξ.val
  rw [one_div, Real.rpow_inv_rpow
    (integral_nonneg fun ξ ↦ Real.rpow_nonneg (hnn ξ) q) hq.ne', habs_diag] at hr
  rw [homogSymmFun_def, hr]

/-- The gauge function `Φ_q(x) = H_q^{1/q}(|x|)` on `Fin n → ℝ`. -/
def phiQFun (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  homogSymmFun n q (fun i ↦ |x i|) ^ (1 / q)

/-- Definitional expansion of `phiQFun`. -/
theorem phiQFun_def (n : ℕ) (q : ℝ) (x : Fin n → ℝ) :
    phiQFun n q x = homogSymmFun n q (fun i ↦ |x i|) ^ (1 / q) :=
  rfl

/-- Nonnegativity of `phiQFun`. -/
theorem phiQFun_nonneg (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : 0 ≤ phiQFun n q x :=
  Real.rpow_nonneg (homogSymmFun_nonneg n q fun i ↦ abs_nonneg (x i)) (1 / q)

/-- Bridge `Φ_q(x) = N_q(diag x)` for `0 < q`. -/
theorem phiQFun_eq_normNq_diagonal (n : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    phiQFun n q x = normNq n q (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) := by
  rw [phiQFun_def, homogSymmFun_abs_eq_normNq_rpow n hq x,
    ← Real.rpow_mul (normNq_nonneg n q _), mul_one_div_cancel hq.ne', Real.rpow_one]

/-- Power identity `Φ_q(x)^q = H_q(|x|)` for `0 < q`. -/
theorem phiQFun_rpow_eq (n : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    phiQFun n q x ^ q = homogSymmFun n q (fun i ↦ |x i|) := by
  rw [phiQFun_def, one_div]
  exact Real.rpow_inv_rpow (homogSymmFun_nonneg n q fun i ↦ abs_nonneg (x i)) hq.ne'

/-- Even-order complete symmetric function `ℋ_{2q}(x) = ∫ ((⟨X ξ, ξ⟩)^2)^q dσ(ξ)` on
`Fin n → ℝ` (`Corollary 3.4`). -/
def calH2q (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ ξ, (RCLike.re ⟪ξ.val,
    (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ ^ 2) ^ q
    ∂(complexSphereMeasure n)

/-- Definitional expansion of `calH2q`. -/
theorem calH2q_def (n : ℕ) (q : ℝ) (x : Fin n → ℝ) :
    calH2q n q x =
      ∫ ξ, (RCLike.re ⟪ξ.val,
        (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).toEuclideanLin ξ.val⟫_ℂ ^ 2) ^ q
        ∂(complexSphereMeasure n) :=
  rfl

/-- Nonnegativity of `calH2q`. -/
theorem calH2q_nonneg (n : ℕ) (q : ℝ) (x : Fin n → ℝ) : 0 ≤ calH2q n q x :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (sq_nonneg _) q

/-- Bridge `ℋ_{2q}(x) = (Φ'_{2q}(diag x))^{2q}` for `0 < q`. -/
theorem calH2q_eq_phiPrime_rpow (n : ℕ) {q : ℝ} (hq : 0 < q) (x : Fin n → ℝ) :
    calH2q n q x =
      phiPrime n (2 * q) (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ^ (2 * q) := by
  rw [calH2q_def, phiPrime_rpow_eq n (mul_pos two_pos hq)]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  set z : ℂ := rayleighFn n (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)) ξ
  have him : z.im = 0 := by
    have hdiag : (Matrix.diagonal fun i : Fin n ↦ (x i : ℂ)).IsHermitian := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hdiag) ξ.val ξ.val
    have hconj : starRingEnd ℂ z = z := by
      simp only [z, rayleighFn_apply]
      rw [inner_conj_symm]
      exact hsym
    exact Complex.conj_eq_iff_im.mp hconj
  have hreal : z = (RCLike.re z : ℂ) :=
    Complex.ext rfl (by simpa [RCLike.re_to_complex] using him)
  have hnorm_sq : ‖z‖ ^ 2 = RCLike.re z ^ 2 := by
    conv_lhs => rw [hreal]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change (RCLike.re z ^ 2) ^ q = ‖z‖ ^ (2 * q)
  rw [← hnorm_sq, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), Nat.cast_ofNat]

/-! ### Spherical Moments and Modified Fourth-Order W.U.I. Norms -/

/-- Spherical expectation `E(f_A) = ∫ ⟨ξ, Aξ⟩ dσ`. -/
def sphereExpectation (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n)

/-- Definitional expansion of `sphereExpectation`. -/
theorem sphereExpectation_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereExpectation n A = ∫ ξ, rayleighFn n A ξ ∂(complexSphereMeasure n) :=
  rfl

/-- Evaluation `E(f_A) = tr(A) / n` for `0 < n`. -/
theorem sphereExpectation_eq_trace_div {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereExpectation n A = A.trace / (n : ℂ) :=
  integral_rayleighFn_eq_trace_div hn A

/-- Spherical variance `V(f_A) = ∫ |f_A - E(f_A)|^2 dσ`. -/
def sphereVariance (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 2 ∂(complexSphereMeasure n)

/-- Definitional expansion of `sphereVariance`. -/
theorem sphereVariance_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereVariance n A =
      ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 2 ∂(complexSphereMeasure n) :=
  rfl

/-- Bridge `V(f_A) = (lpSphereNorm n 2 (centerOp n (rayleighFn n A))) ^ 2`. -/
theorem sphereVariance_eq_lpSphereNorm_sq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereVariance n A = lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 2 := by
  rw [sphereVariance_def]
  have h := lpSphereNorm_pow_nat_eq n (by norm_num : 0 < 2) (centerOp n (rayleighFn n A))
  simpa only [Nat.cast_ofNat] using h.symm

/-- Fourth central moment `μ_4(f_A) = (∫ |f_A - E(f_A)|^4 dσ)^{1/4}`. -/
def sphereFourthCentralMoment (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  lpSphereNorm n 4 (centerOp n (rayleighFn n A))

/-- Definitional expansion of `sphereFourthCentralMoment`. -/
theorem sphereFourthCentralMoment_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereFourthCentralMoment n A = lpSphereNorm n 4 (centerOp n (rayleighFn n A)) :=
  rfl

/-- Fourth-power identity `μ_4(f_A)^4 = ∫ |f_A - E(f_A)|^4 dσ`. -/
theorem sphereFourthCentralMoment_pow_four_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    sphereFourthCentralMoment n A ^ 4 =
      ∫ ξ, ‖centerOp n (rayleighFn n A) ξ‖ ^ 4 ∂(complexSphereMeasure n) := by
  rw [sphereFourthCentralMoment_def]
  have h := lpSphereNorm_pow_nat_eq n (by norm_num : 0 < 4) (centerOp n (rayleighFn n A))
  simpa only [Nat.cast_ofNat] using h

/-- Unitarily invariant function norm `Ψ` on `C(S^{2n-1}, ℂ)` defined by
`Ψ(f) = (3 d_n ‖f‖_4^4 + n d_n ‖Tf‖_4^4)^{1/4}`. -/
def psiFunNorm (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) : ℝ :=
  (3 * (dnConst n : ℝ) * lpSphereNorm n 4 f ^ 4 +
    (n : ℝ) * (dnConst n : ℝ) * lpSphereNorm n 4 (centerOp n f) ^ 4) ^ (1 / 4 : ℝ)

/-- Definitional expansion of `psiFunNorm`. -/
theorem psiFunNorm_def (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n f =
      (3 * (dnConst n : ℝ) * lpSphereNorm n 4 f ^ 4 +
        (n : ℝ) * (dnConst n : ℝ) * lpSphereNorm n 4 (centerOp n f) ^ 4) ^ (1 / 4 : ℝ) :=
  rfl

/-- Nonnegativity of `psiFunNorm`. -/
theorem psiFunNorm_nonneg (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    0 ≤ psiFunNorm n f :=
  Real.rpow_nonneg
    (by positivity [lpSphereNorm_nonneg n 4 f, lpSphereNorm_nonneg n 4 (centerOp n f)]) _

/-- Fourth power identity for `psiFunNorm`. -/
theorem psiFunNorm_pow_four (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiFunNorm n f ^ 4 =
      3 * (dnConst n : ℝ) * lpSphereNorm n 4 f ^ 4 +
        (n : ℝ) * (dnConst n : ℝ) * lpSphereNorm n 4 (centerOp n f) ^ 4 := by
  have hnn : 0 ≤ 3 * (dnConst n : ℝ) * lpSphereNorm n 4 f ^ 4 +
      (n : ℝ) * (dnConst n : ℝ) * lpSphereNorm n 4 (centerOp n f) ^ 4 := by
    positivity [lpSphereNorm_nonneg n 4 f, lpSphereNorm_nonneg n 4 (centerOp n f)]
  rw [psiFunNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Weakly unitarily invariant norm `N_Ψ(A) = Ψ(f_A)`. -/
def psiNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  psiFunNorm n (rayleighFn n A)

/-- Definitional expansion of `psiNorm`. -/
theorem psiNorm_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n A = psiFunNorm n (rayleighFn n A) :=
  rfl

/-- Fourth power identity for `psiNorm`. -/
theorem psiNorm_pow_four (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiNorm n A ^ 4 =
      3 * (dnConst n : ℝ) * phiPrime n 4 A ^ 4 +
        (n : ℝ) * (dnConst n : ℝ) * lpSphereNorm n 4 (centerOp n (rayleighFn n A)) ^ 4 :=
  psiFunNorm_pow_four n (rayleighFn n A)

/-- Unitarily invariant function norm `Ψ_0` on `C(S^{2n-1}, ℂ)` defined by
`Ψ_0(f) = (Ψ(f)^4 + 4 n^2 (n+1)^2 ‖Tf‖_2^4)^{1/4}`. -/
def psiZeroFunNorm (n : ℕ) (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) : ℝ :=
  (psiFunNorm n f ^ 4 +
    4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * lpSphereNorm n 2 (centerOp n f) ^ 4) ^ (1 / 4 : ℝ)

/-- Definitional expansion of `psiZeroFunNorm`. -/
theorem psiZeroFunNorm_def (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n f =
      (psiFunNorm n f ^ 4 +
        4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * lpSphereNorm n 2 (centerOp n f) ^ 4) ^
          (1 / 4 : ℝ) :=
  rfl

/-- Nonnegativity of `psiZeroFunNorm`. -/
theorem psiZeroFunNorm_nonneg (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    0 ≤ psiZeroFunNorm n f :=
  Real.rpow_nonneg
    (by positivity [psiFunNorm_nonneg n f, lpSphereNorm_nonneg n 2 (centerOp n f)]) _

/-- Fourth power identity for `psiZeroFunNorm`. -/
theorem psiZeroFunNorm_pow_four (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :
    psiZeroFunNorm n f ^ 4 =
      psiFunNorm n f ^ 4 +
        4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * lpSphereNorm n 2 (centerOp n f) ^ 4 := by
  have hnn : 0 ≤ psiFunNorm n f ^ 4 +
      4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * lpSphereNorm n 2 (centerOp n f) ^ 4 := by
    positivity [psiFunNorm_nonneg n f, lpSphereNorm_nonneg n 2 (centerOp n f)]
  rw [psiZeroFunNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Weakly unitarily invariant norm `N_{Ψ_0}(A) = Ψ_0(f_A)`. -/
def psiZeroNorm (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  psiZeroFunNorm n (rayleighFn n A)

/-- Definitional expansion of `psiZeroNorm`. -/
theorem psiZeroNorm_def (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n A = psiZeroFunNorm n (rayleighFn n A) :=
  rfl

/-- Fourth power identity for `psiZeroNorm`. -/
theorem psiZeroNorm_pow_four (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiZeroNorm n A ^ 4 =
      psiNorm n A ^ 4 +
        4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
          lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4 :=
  psiZeroFunNorm_pow_four n (rayleighFn n A)

/-- One-parameter family of weakly unitarily invariant norms interpolating `N_Ψ` (`α = 0`) and
`N_{Ψ_0}` (`α = 1`) via `(N_Ψ(A)^4 + α * 4 n^2 (n+1)^2 V(f_A)^2)^{1/4}`. -/
def psiAlphaNorm (n : ℕ) (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  (psiNorm n A ^ 4 +
    α * (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
      lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4)) ^ (1 / 4 : ℝ)

/-- Definitional expansion of `psiAlphaNorm`. -/
theorem psiAlphaNorm_def (n : ℕ) (α : ℝ) (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α A =
      (psiNorm n A ^ 4 +
        α * (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
          lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4)) ^ (1 / 4 : ℝ) :=
  rfl

/-- Fourth power identity for `psiAlphaNorm` when `0 ≤ α`. -/
theorem psiAlphaNorm_pow_four (n : ℕ) {α : ℝ} (hα : 0 ≤ α)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    psiAlphaNorm n α A ^ 4 =
      psiNorm n A ^ 4 +
        α * (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * sphereVariance n A ^ 2) := by
  have hnn : 0 ≤ psiNorm n A ^ 4 +
      α * (4 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 *
        lpSphereNorm n 2 (centerOp n (rayleighFn n A)) ^ 4) := by
    positivity [psiFunNorm_nonneg n (rayleighFn n A),
      lpSphereNorm_nonneg n 2 (centerOp n (rayleighFn n A))]
  rw [psiAlphaNorm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
    show (1 / 4 : ℝ) * (4 : ℕ) = 1 by norm_num, Real.rpow_one,
    sphereVariance_eq_lpSphereNorm_sq]
  ring

end Papers.arxiv_2106_03810

end
