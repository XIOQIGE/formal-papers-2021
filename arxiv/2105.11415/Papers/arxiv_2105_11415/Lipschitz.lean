module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anshu Mukherjee, Vaibhav Kumar, Eduard
   Jorswieck, Björn Ottersten, Le-Nam Tran, "On the Optimality of the Stationary Solution of
   Secrecy Rate Maximization for MIMO Wiretap Channel", arXiv:2105.11415 (v1),
   https://arxiv.org/abs/2105.11415. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_11415.UniqueKKT

/-!
# Maximum Eigenvalue Bounds and Lipschitz Constant of the Secrecy Rate Gradient

Formalization of the Appendix of *On the Optimality of the Stationary Solution of Secrecy Rate
Maximization for MIMO Wiretap Channel* (`arXiv:2105.11415v1`): maximum eigenvalue functional
$\sigma_{\max}$, Frobenius spectral product inequalities, spectral bounds on the resolvent and
information matrices $\boldsymbol{\Phi}(\mathbf{Q})$ and $\boldsymbol{\Psi}(\mathbf{Q})$, and the
Lipschitz constant $L = \sigma_{\max}^2(\mathbf{H}^\dagger \mathbf{H}) +
\sigma_{\max}^2(\mathbf{G}^\dagger \mathbf{G})$ of the secrecy rate gradient $\nabla C_s(\cdot)$.

## Main declarations

* `maxEigenvalue`, `IsHermitian.maxEigenvalue_eq`, `IsHermitian.maxEigenvalue_le_iff`,
  `IsHermitian.maxEigenvalue_mono`: maximum nonnegative eigenvalue $\sigma_{\max}(\mathbf{A})$ of
  a Hermitian matrix and its Loewner monotonicity.
* `frobenius_norm_sq_eq_trace_re`, `frobenius_norm_mul_le_sqrt_maxEigenvalue`,
  `frobenius_norm_mul_le_maxEigenvalue`, `frobenius_norm_mul_right_le_maxEigenvalue`: Frobenius
  spectral product inequalities $\|\mathbf{A}\mathbf{B}\|_F \le \lambda_{\max}(\mathbf{A})
  \|\mathbf{B}\|_F$ (Appendix Eq. 34).
* `posSemidef_one_sub_inv_one_add_mul_conjTranspose`,
  `maxEigenvalue_inv_one_add_mul_conjTranspose_le_one`, `maxEigenvalue_phiMatrix_le`,
  `maxEigenvalue_psiMatrix_le`: spectral bounds on $(\mathbf{I} +
  \mathbf{H}\mathbf{Q}\mathbf{H}^\dagger)^{-1}$, $\boldsymbol{\Phi}(\mathbf{Q})$, and
  $\boldsymbol{\Psi}(\mathbf{Q})$.
* `secrecyGradLipschitz`, `frobenius_norm_secrecyGrad_sub_le`,
  `frobenius_norm_secrecyGrad_sub_le_lipschitz`,
  `frobenius_norm_secrecyGrad_sub_le_on_feasibleSet`, `continuousOn_secrecyGrad`: Lipschitz
  continuity and continuity of $\nabla C_s(\cdot)$ on the positive semidefinite cone and on
  $\mathcal{Q}(P_T)$ (Appendix Eqs. 32–34).

## Source correspondence

Corresponds to `Letter_final_draft.tex`, Appendix (lines 663–687).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2105_11415

variable {Nt Nr Ne : Type*}

/-! ### 1. Maximum Eigenvalue $\sigma_{\max}$ and Frobenius Spectral Bounds -/

section MaxEigenvalueAndLipschitz

/-- Maximum nonnegative eigenvalue $\sigma_{\max}(\mathbf{A})$ of a complex matrix $\mathbf{A}$. -/
noncomputable def maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  @dite ℝ A.IsHermitian (Classical.propDecidable _)
    (fun hA ↦
      (((Finset.univ : Finset n).sup (fun i ↦ Real.toNNReal (hA.eigenvalues i)) : NNReal) : ℝ))
    (fun _ ↦ 0)

/-- Definitional equation for `maxEigenvalue`. -/
theorem maxEigenvalue_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    maxEigenvalue A =
      @dite ℝ A.IsHermitian (Classical.propDecidable _)
        (fun hA ↦
          (((Finset.univ : Finset n).sup (fun i ↦ Real.toNNReal (hA.eigenvalues i)) : NNReal) : ℝ))
        (fun _ ↦ 0) := rfl

/-- Formula for `maxEigenvalue A` when `A` is Hermitian. -/
theorem IsHermitian.maxEigenvalue_eq {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : maxEigenvalue A =
      (((Finset.univ : Finset n).sup (fun i ↦ Real.toNNReal (hA.eigenvalues i)) : NNReal) : ℝ) := by
  rw [maxEigenvalue_def, dite_eq_left_of_eq_true (eq_true hA)]

/-- `maxEigenvalue A` is always nonnegative. -/
theorem maxEigenvalue_nonneg {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    0 ≤ maxEigenvalue A := by
  classical
  rw [maxEigenvalue_def]
  split_ifs with hA
  · exact NNReal.coe_nonneg _
  · exact le_rfl

/-- Every eigenvalue of a Hermitian matrix $\mathbf{A}$ is bounded above by `maxEigenvalue A`. -/
theorem IsHermitian.eigenvalues_le_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (i : n) : hA.eigenvalues i ≤ maxEigenvalue A := by
  rw [IsHermitian.maxEigenvalue_eq hA]
  exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun j ↦ Real.toNNReal (hA.eigenvalues j)) (Finset.mem_univ i)))

/-- For Hermitian $\mathbf{A}$ and $c \ge 0$, `maxEigenvalue A ≤ c` iff all eigenvalues $\le c$. -/
theorem IsHermitian.maxEigenvalue_le_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) :
    maxEigenvalue A ≤ c ↔ ∀ i : n, hA.eigenvalues i ≤ c := by
  refine ⟨fun h i ↦ (IsHermitian.eigenvalues_le_maxEigenvalue hA i).trans h, fun h ↦ ?_⟩
  rw [IsHermitian.maxEigenvalue_eq hA, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe,
    Finset.sup_le_iff]
  exact fun i _ ↦ Real.toNNReal_le_toNNReal (h i)

/-- For PSD $\mathbf{A}$ on nonempty `n`, some eigenvalue attains `maxEigenvalue A`. -/
theorem PosSemidef.exists_eigenvalues_eq_maxEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ∃ i : n, hA.isHermitian.eigenvalues i = maxEigenvalue A := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset n) Finset.univ_nonempty
    (fun j ↦ Real.toNNReal (hA.isHermitian.eigenvalues j))
  exact ⟨i, by rw [IsHermitian.maxEigenvalue_eq hA.isHermitian, hi,
    Real.coe_toNNReal _ (hA.eigenvalues_nonneg i)]⟩

/-- If all eigenvalues of Hermitian $A$ are $\le c$, then $cI - A$ is positive semidefinite. -/
theorem IsHermitian.smul_one_sub_posSemidef_of_eigenvalues_le {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hc : ∀ i : n, hA.eigenvalues i ≤ c) : ((c : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U :=
    hA.spectral_theorem
  let D : Matrix n n ℂ := Matrix.diagonal (fun i : n ↦ ((c - hA.eigenvalues i : ℝ) : ℂ))
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    rw [RCLike.nonneg_iff]; exact ⟨sub_nonneg.mpr (hc i), by simp⟩
  have hD_sub : (c : ℂ) • (1 : Matrix n n ℂ) -
      Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) = D := by
    ext i j; by_cases hij : i = j <;> simp [D, hij, Matrix.one_apply_ne]
  have heq : (c : ℂ) • (1 : Matrix n n ℂ) - A = U * D * Uᴴ := by
    calc (c : ℂ) • (1 : Matrix n n ℂ) - A
        = (c : ℂ) • (U * 1 * star U) -
            U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
          rw [Matrix.mul_one, hU_mul, ← hA_spec]
      _ = U * ((c : ℂ) • 1 - Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) * star U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * D * Uᴴ := by rw [hD_sub, Matrix.star_eq_conjTranspose]
  rw [heq]; exact hD_psd.mul_mul_conjTranspose_same U

/-- If $cI - A$ is positive semidefinite, all eigenvalues of Hermitian $A$ are $\le c$. -/
theorem IsHermitian.eigenvalues_le_of_smul_one_sub_posSemidef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ}
    (hpsd : ((c : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef) (i : n) : hA.eigenvalues i ≤ c := by
  let u := hA.eigenvectorBasis i; let v : n → ℂ := ⇑u
  have hinner : inner ℂ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hA.eigenvectorBasis.orthonormal.1 i]; simp
  rw [PiLp.inner_apply] at hinner
  have hvv : star v ⬝ᵥ v = 1 := by
    rw [← hinner, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [v, u, Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hAv : A *ᵥ v = (hA.eigenvalues i : ℂ) • v := hA.mulVec_eigenvectorBasis i
  have hMv : (((c : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ v) =
      ((c - hA.eigenvalues i : ℝ) : ℂ) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv, ← sub_smul]; push_cast; rfl
  have hnonneg : 0 ≤ (star v ⬝ᵥ (((c : ℂ) • (1 : Matrix n n ℂ) - A) *ᵥ v)).re :=
    hpsd.re_dotProduct_nonneg v
  rw [hMv, dotProduct_smul, hvv, smul_eq_mul, mul_one, Complex.ofReal_re] at hnonneg; linarith

/-- If Hermitian $A$ satisfies $cI - A \succeq 0$ with $c \ge 0$, then `maxEigenvalue A ≤ c`. -/
theorem IsHermitian.maxEigenvalue_le_of_smul_one_sub_posSemidef {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c)
    (hpsd : ((c : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef) : maxEigenvalue A ≤ c :=
  (IsHermitian.maxEigenvalue_le_iff hA hc).mpr
    (IsHermitian.eigenvalues_le_of_smul_one_sub_posSemidef hA hpsd)

/-- For any Hermitian matrix $A$, $\sigma_{\max}(A)I - A$ is positive semidefinite. -/
theorem IsHermitian.maxEigenvalue_smul_one_sub_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    ((maxEigenvalue A : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef :=
  IsHermitian.smul_one_sub_posSemidef_of_eigenvalues_le hA
    (IsHermitian.eigenvalues_le_maxEigenvalue hA)

/-- For any positive semidefinite matrix $A$, $\sigma_{\max}(A)I - A$ is positive semidefinite. -/
theorem PosSemidef.maxEigenvalue_smul_one_sub {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    ((maxEigenvalue A : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef :=
  IsHermitian.maxEigenvalue_smul_one_sub_posSemidef hA.isHermitian

/-- Loewner monotonicity of `maxEigenvalue` on Hermitian matrices. -/
theorem IsHermitian.maxEigenvalue_mono {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hBA : (B - A).PosSemidef) :
    maxEigenvalue A ≤ maxEigenvalue B := by
  refine IsHermitian.maxEigenvalue_le_of_smul_one_sub_posSemidef hA (maxEigenvalue_nonneg B) ?_
  rw [← sub_add_sub_cancel ((maxEigenvalue B : ℂ) • (1 : Matrix n n ℂ)) B A]
  exact (IsHermitian.maxEigenvalue_smul_one_sub_posSemidef hB).add hBA

/-- For any positive semidefinite matrix $A$, $\sigma_{\max}(A)^2 I - A^2$ is PSD. -/
theorem PosSemidef.maxEigenvalue_sq_smul_one_sub_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) :
    (((maxEigenvalue A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A * A).PosSemidef := by
  let hAh := hA.isHermitian; let U : Matrix n n ℂ := hAh.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hAh.eigenvectorUnitary
  have hU_star_mul : star U * U = 1 := Unitary.coe_star_mul_self hAh.eigenvectorUnitary
  have hA_spec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues) * star U :=
    hAh.spectral_theorem
  let D_eig : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hAh.eigenvalues)
  have hAA : A * A = U * (D_eig * D_eig) * star U := by
    calc A * A = (U * D_eig * star U) * (U * D_eig * star U) := by rw [← hA_spec]
      _ = U * D_eig * (star U * U) * D_eig * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D_eig * D_eig) * star U := by
          rw [hU_star_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  let D : Matrix n n ℂ :=
    Matrix.diagonal (fun i : n ↦ ((maxEigenvalue A ^ 2 - hAh.eigenvalues i ^ 2 : ℝ) : ℂ))
  have hD_psd : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
    have hi_nonneg : 0 ≤ hAh.eigenvalues i := hA.eigenvalues_nonneg i
    have hi_le := IsHermitian.eigenvalues_le_maxEigenvalue hAh i
    have hsq : 0 ≤ maxEigenvalue A ^ 2 - hAh.eigenvalues i ^ 2 := by nlinarith
    exact_mod_cast hsq
  have hD_sub : ((maxEigenvalue A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - D_eig * D_eig = D := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [D, D_eig, sq]
    · simp [D, D_eig, hij, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]
  have heq : ((maxEigenvalue A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A * A = U * D * Uᴴ := by
    calc ((maxEigenvalue A ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A * A
        = ((maxEigenvalue A ^ 2 : ℝ) : ℂ) • (U * 1 * star U) - U * (D_eig * D_eig) * star U := by
          rw [Matrix.mul_one, hU_mul, hAA]
      _ = U * (((maxEigenvalue A ^ 2 : ℝ) : ℂ) • 1 - D_eig * D_eig) * star U := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * D * Uᴴ := by rw [hD_sub, Matrix.star_eq_conjTranspose]
  rw [heq]; exact hD_psd.mul_mul_conjTranspose_same U

/-- Squared Frobenius norm equals $\mathrm{Re}\,\mathrm{tr}(\mathbf{M}^\dagger\mathbf{M})$. -/
theorem frobenius_norm_sq_eq_trace_re {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    ‖M‖ ^ 2 = ((Mᴴ * M).trace).re := by
  have h1 : ((‖M‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  exact congrArg Complex.re h1

private theorem frobenius_norm_sq_eq_trace_mul_conjTranspose_re {m n : Type*} [Fintype m]
    [Fintype n] (M : Matrix m n ℂ) : ‖M‖ ^ 2 = ((M * Mᴴ).trace).re := by
  rw [frobenius_norm_sq_eq_trace_re, Matrix.trace_mul_comm]

/-- **General Frobenius spectral product inequality**: for any rectangular complex matrices
$\mathbf{A} \in \mathbb{C}^{m \times n}$ and $\mathbf{B} \in \mathbb{C}^{n \times k}$,
$\|\mathbf{A}\mathbf{B}\|_F \le \sqrt{\sigma_{\max}(\mathbf{A}^\dagger \mathbf{A})}\,
\|\mathbf{B}\|_F$ (where $\sqrt{\sigma_{\max}(\mathbf{A}^\dagger \mathbf{A})}$ is the maximum
singular value of $\mathbf{A}$). -/
theorem frobenius_norm_mul_le_sqrt_maxEigenvalue {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k] (A : Matrix m n ℂ) (B : Matrix n k ℂ) :
    ‖A * B‖ ≤ Real.sqrt (maxEigenvalue (Aᴴ * A)) * ‖B‖ := by
  have hAtA : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  have hinner := (PosSemidef.maxEigenvalue_smul_one_sub hAtA).hermTraceInner_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose B)
  rw [Matrix.hermTraceInner_def] at hinner
  have hAB_sq : ‖A * B‖ ^ 2 = (((Aᴴ * A) * (B * Bᴴ)).trace).re := by
    have hmul : (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [frobenius_norm_sq_eq_trace_re, hmul, Matrix.trace_mul_cycle Bᴴ (Aᴴ * A) B,
      Matrix.trace_mul_comm (B * Bᴴ) (Aᴴ * A)]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← hAB_sq, ← frobenius_norm_sq_eq_trace_mul_conjTranspose_re B] at hinner
  have hsq : ‖A * B‖ ^ 2 ≤ (Real.sqrt (maxEigenvalue (Aᴴ * A)) * ‖B‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (maxEigenvalue_nonneg _)]
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg B))] at hsqrt

/-- Left Frobenius spectral bound $\|AB\|_F \le \sigma_{\max}(A)\|B\|_F$ for PSD $A$. -/
theorem frobenius_norm_mul_le_maxEigenvalue {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix n m ℂ) :
    ‖A * B‖ ≤ maxEigenvalue A * ‖B‖ := by
  have hinner := (PosSemidef.maxEigenvalue_sq_smul_one_sub_sq hA).hermTraceInner_nonneg
    (Matrix.posSemidef_self_mul_conjTranspose B)
  rw [Matrix.hermTraceInner_def] at hinner
  have hAB_sq : ‖A * B‖ ^ 2 = (((A * A) * (B * Bᴴ)).trace).re := by
    have hmul : (A * B)ᴴ * (A * B) = Bᴴ * (A * A) * B := by
      rw [Matrix.conjTranspose_mul, hA.isHermitian.eq]; simp only [Matrix.mul_assoc]
    rw [frobenius_norm_sq_eq_trace_re, hmul, Matrix.trace_mul_cycle Bᴴ (A * A) B,
      Matrix.trace_mul_comm (B * Bᴴ) (A * A)]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← hAB_sq, ← frobenius_norm_sq_eq_trace_mul_conjTranspose_re B, ← mul_pow] at hinner
  have hsqrt := Real.sqrt_le_sqrt (sub_nonneg.mp hinner)
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (maxEigenvalue_nonneg A) (norm_nonneg B))] at hsqrt

/-- Right Frobenius spectral bound $\|BA\|_F \le \sigma_{\max}(A)\|B\|_F$ for PSD $A$. -/
theorem frobenius_norm_mul_right_le_maxEigenvalue {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix m n ℂ) :
    ‖B * A‖ ≤ maxEigenvalue A * ‖B‖ := by
  calc ‖B * A‖ = ‖(B * A)ᴴ‖ := (Matrix.frobenius_norm_conjTranspose _).symm
    _ = ‖A * Bᴴ‖ := by rw [Matrix.conjTranspose_mul, hA.isHermitian.eq]
    _ ≤ maxEigenvalue A * ‖Bᴴ‖ := frobenius_norm_mul_le_maxEigenvalue hA Bᴴ
    _ = maxEigenvalue A * ‖B‖ := by rw [Matrix.frobenius_norm_conjTranspose]

/-! ### 2. Spectral Bounds on Resolvents and Information Matrices, and Lipschitz Constant $L$ -/

variable [Fintype Nt] [Fintype Nr] [DecidableEq Nr] [Fintype Ne] [DecidableEq Ne]

/-- For PSD $Q$, $I - (I + HQH^\dagger)^{-1}$ is positive semidefinite. -/
theorem posSemidef_one_sub_inv_one_add_mul_conjTranspose (H : Matrix Nr Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    ((1 : Matrix Nr Nr ℂ) - (1 + H * Q * Hᴴ)⁻¹).PosSemidef := by
  classical
  let R : Matrix Nt Nt ℂ := CFC.sqrt Q
  have hR_herm : R.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian
  let A : Matrix Nr Nt ℂ := H * R
  have hAA : A * Aᴴ = H * Q * Hᴴ := by
    calc A * Aᴴ = H * R * (Rᴴ * Hᴴ) := by simp [A, Matrix.conjTranspose_mul]
      _ = H * (R * R) * Hᴴ := by rw [hR_herm.eq]; simp only [Matrix.mul_assoc]
      _ = H * Q * Hᴴ := by rw [CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  have hcap : ((1 : Matrix Nt Nt ℂ) + Aᴴ * A).PosDef :=
    Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self A)
  have hwood := Matrix.woodbury_inv_add_mul (A₁ := (1 : Matrix Nr Nr ℂ)) (A₂ := A) (A₄ := Aᴴ)
    isUnit_one (by simpa using hcap.isUnit)
  simp only [inv_one, Matrix.mul_one, Matrix.one_mul, hAA] at hwood
  rw [hwood, sub_sub_cancel]; exact hcap.inv.posSemidef.mul_mul_conjTranspose_same A

/-- For PSD $Q$, $\sigma_{\max}((I + HQH^\dagger)^{-1}) \le 1$. -/
theorem maxEigenvalue_inv_one_add_mul_conjTranspose_le_one (H : Matrix Nr Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) : maxEigenvalue ((1 + H * Q * Hᴴ)⁻¹) ≤ 1 := by
  refine IsHermitian.maxEigenvalue_le_of_smul_one_sub_posSemidef
    (posDef_one_add_mul_conjTranspose H hQ).inv.isHermitian zero_le_one ?_
  simpa using posSemidef_one_sub_inv_one_add_mul_conjTranspose H hQ

/-- For PSD $Q$, $I - (I + HQH^\dagger)^{-2}$ is positive semidefinite. -/
theorem posSemidef_one_sub_inv_sq_one_add_mul_conjTranspose (H : Matrix Nr Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    ((1 : Matrix Nr Nr ℂ) - (1 + H * Q * Hᴴ)⁻¹ * (1 + H * Q * Hᴴ)⁻¹).PosSemidef := by
  let M : Matrix Nr Nr ℂ := (1 + H * Q * Hᴴ)⁻¹
  have hM_psd : M.PosSemidef := (posDef_one_add_mul_conjTranspose H hQ).inv.posSemidef
  have hle : maxEigenvalue M ≤ 1 := maxEigenvalue_inv_one_add_mul_conjTranspose_le_one H hQ
  have hnonneg : 0 ≤ maxEigenvalue M := maxEigenvalue_nonneg M
  have h1 : (((1 - maxEigenvalue M ^ 2 : ℝ) : ℂ) • (1 : Matrix Nr Nr ℂ)).PosSemidef :=
    PosSemidef.ofReal_smul Matrix.PosSemidef.one (sub_nonneg.mpr (by nlinarith))
  have hsum : (((1 - maxEigenvalue M ^ 2 : ℝ) : ℂ) • (1 : Matrix Nr Nr ℂ)) +
      (((maxEigenvalue M ^ 2 : ℝ) : ℂ) • (1 : Matrix Nr Nr ℂ) - M * M) =
      (1 : Matrix Nr Nr ℂ) - M * M := by
    rw [← add_sub_assoc, ← add_smul]; push_cast; simp [sub_add_cancel]
  rw [← hsum]; exact h1.add (PosSemidef.maxEigenvalue_sq_smul_one_sub_sq hM_psd)

/-- For PSD $Q$, $H^\dagger H - \boldsymbol{\Phi}(Q)$ is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_self_sub_phiMatrix (H : Matrix Nr Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) : (Hᴴ * H - phiMatrix H Q).PosSemidef := by
  have hsub : Hᴴ * H - phiMatrix H Q = Hᴴ * ((1 : Matrix Nr Nr ℂ) - (1 + H * Q * Hᴴ)⁻¹) * H := by
    simp [phiMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact (posSemidef_one_sub_inv_one_add_mul_conjTranspose H hQ).conjTranspose_mul_mul_same H

/-- For PSD $Q$, $G^\dagger G - \boldsymbol{\Psi}(Q)$ is positive semidefinite. -/
theorem posSemidef_conjTranspose_mul_self_sub_psiMatrix (G : Matrix Ne Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) : (Gᴴ * G - psiMatrix G Q).PosSemidef :=
  posSemidef_conjTranspose_mul_self_sub_phiMatrix G hQ

/-- For PSD $Q$, $\sigma_{\max}(H^\dagger H)I - \boldsymbol{\Phi}(Q)$ is positive semidefinite. -/
theorem posSemidef_maxEigenvalue_smul_one_sub_phiMatrix [DecidableEq Nt] (H : Matrix Nr Nt ℂ)
    {Q : Matrix Nt Nt ℂ} (hQ : Q.PosSemidef) :
    ((maxEigenvalue (Hᴴ * H) : ℂ) • (1 : Matrix Nt Nt ℂ) - phiMatrix H Q).PosSemidef := by
  rw [← sub_add_sub_cancel ((maxEigenvalue (Hᴴ * H) : ℂ) • (1 : Matrix Nt Nt ℂ)) (Hᴴ * H)
    (phiMatrix H Q)]
  exact (PosSemidef.maxEigenvalue_smul_one_sub (Matrix.posSemidef_conjTranspose_mul_self H)).add
    (posSemidef_conjTranspose_mul_self_sub_phiMatrix H hQ)

/-- For PSD $Q$, $\sigma_{\max}(\boldsymbol{\Phi}(Q)) \le \sigma_{\max}(H^\dagger H)$. -/
theorem maxEigenvalue_phiMatrix_le [DecidableEq Nt] (H : Matrix Nr Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : maxEigenvalue (phiMatrix H Q) ≤ maxEigenvalue (Hᴴ * H) :=
  IsHermitian.maxEigenvalue_mono (isHermitian_phiMatrix H hQ)
    (Matrix.isHermitian_conjTranspose_mul_self H)
    (posSemidef_conjTranspose_mul_self_sub_phiMatrix H hQ)

/-- For PSD $Q$, $\sigma_{\max}(\boldsymbol{\Psi}(Q)) \le \sigma_{\max}(G^\dagger G)$. -/
theorem maxEigenvalue_psiMatrix_le [DecidableEq Nt] (G : Matrix Ne Nt ℂ) {Q : Matrix Nt Nt ℂ}
    (hQ : Q.PosSemidef) : maxEigenvalue (psiMatrix G Q) ≤ maxEigenvalue (Gᴴ * G) :=
  maxEigenvalue_phiMatrix_le G hQ

/-- Factored triangle inequality for $\|\nabla C_s(\mathbf{X}) - \nabla C_s(\mathbf{Y})\|_F$. -/
theorem frobenius_norm_secrecyGrad_sub_le (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {X Y : Matrix Nt Nt ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖secrecyGrad H G X - secrecyGrad H G Y‖ ≤
      ‖phiMatrix H X * (Y - X) * phiMatrix H Y‖ + ‖psiMatrix G X * (Y - X) * psiMatrix G Y‖ := by
  have hsub : secrecyGrad H G X - secrecyGrad H G Y =
      (phiMatrix H X - phiMatrix H Y) - (psiMatrix G X - psiMatrix G Y) := by
    simp only [secrecyGrad_def]; abel
  rw [hsub, phiMatrix_sub_phiMatrix H hX hY, psiMatrix_sub_psiMatrix G hX hY]; exact norm_sub_le _ _

variable [DecidableEq Nt]

omit [DecidableEq Nr] [DecidableEq Ne] in
/-- Lipschitz constant $L = \sigma_{\max}^2(H^\dagger H) + \sigma_{\max}^2(G^\dagger G)$. -/
noncomputable def secrecyGradLipschitz (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) : ℝ :=
  maxEigenvalue (Hᴴ * H) ^ 2 + maxEigenvalue (Gᴴ * G) ^ 2

omit [DecidableEq Nr] [DecidableEq Ne] in
/-- Definitional equation for `secrecyGradLipschitz`. -/
theorem secrecyGradLipschitz_def (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    secrecyGradLipschitz H G = maxEigenvalue (Hᴴ * H) ^ 2 + maxEigenvalue (Gᴴ * G) ^ 2 := rfl

omit [DecidableEq Nr] [DecidableEq Ne] in
/-- The Lipschitz constant `secrecyGradLipschitz H G` is nonnegative. -/
theorem secrecyGradLipschitz_nonneg (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    0 ≤ secrecyGradLipschitz H G := add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Spectral norm bound on $\boldsymbol{\Phi}(X)(Y - X)\boldsymbol{\Phi}(Y)$. -/
theorem frobenius_norm_phiMatrix_mul_sub_mul_phiMatrix_le (H : Matrix Nr Nt ℂ)
    {X Y : Matrix Nt Nt ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖phiMatrix H X * (Y - X) * phiMatrix H Y‖ ≤ maxEigenvalue (Hᴴ * H) ^ 2 * ‖X - Y‖ := by
  have h1 := frobenius_norm_mul_right_le_maxEigenvalue (posSemidef_phiMatrix H hY)
    (phiMatrix H X * (Y - X))
  have h2 := frobenius_norm_mul_le_maxEigenvalue (posSemidef_phiMatrix H hX) (Y - X)
  have hprod_le : maxEigenvalue (phiMatrix H Y) * maxEigenvalue (phiMatrix H X) ≤
      maxEigenvalue (Hᴴ * H) ^ 2 := by
    rw [sq]
    exact mul_le_mul (maxEigenvalue_phiMatrix_le H hY) (maxEigenvalue_phiMatrix_le H hX)
      (maxEigenvalue_nonneg _) (maxEigenvalue_nonneg _)
  calc ‖phiMatrix H X * (Y - X) * phiMatrix H Y‖
      ≤ maxEigenvalue (phiMatrix H Y) * (maxEigenvalue (phiMatrix H X) * ‖Y - X‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (maxEigenvalue_nonneg _))
    _ = (maxEigenvalue (phiMatrix H Y) * maxEigenvalue (phiMatrix H X)) * ‖X - Y‖ := by
        rw [norm_sub_rev Y X, mul_assoc]
    _ ≤ maxEigenvalue (Hᴴ * H) ^ 2 * ‖X - Y‖ := mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)

/-- Lipschitz continuity of the secrecy rate gradient $\nabla C_s(\cdot)$ on the PSD cone. -/
theorem frobenius_norm_secrecyGrad_sub_le_lipschitz (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {X Y : Matrix Nt Nt ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    ‖secrecyGrad H G X - secrecyGrad H G Y‖ ≤ secrecyGradLipschitz H G * ‖X - Y‖ := by
  calc ‖secrecyGrad H G X - secrecyGrad H G Y‖
      ≤ ‖phiMatrix H X * (Y - X) * phiMatrix H Y‖ +
          ‖psiMatrix G X * (Y - X) * psiMatrix G Y‖ :=
        frobenius_norm_secrecyGrad_sub_le H G hX hY
    _ ≤ maxEigenvalue (Hᴴ * H) ^ 2 * ‖X - Y‖ + maxEigenvalue (Gᴴ * G) ^ 2 * ‖X - Y‖ :=
        add_le_add (frobenius_norm_phiMatrix_mul_sub_mul_phiMatrix_le H hX hY)
          (frobenius_norm_phiMatrix_mul_sub_mul_phiMatrix_le G hX hY)
    _ = secrecyGradLipschitz H G * ‖X - Y‖ := by rw [secrecyGradLipschitz_def, add_mul]

/-- Lipschitz bound on $\nabla C_s(\cdot)$ restricted to the feasible set $\mathcal{Q}(P_T)$. -/
theorem frobenius_norm_secrecyGrad_sub_le_on_feasibleSet (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ)
    {P_T : ℝ} {X Y : Matrix Nt Nt ℂ} (hX : X ∈ feasibleSet P_T) (hY : Y ∈ feasibleSet P_T) :
    ‖secrecyGrad H G X - secrecyGrad H G Y‖ ≤ secrecyGradLipschitz H G * ‖X - Y‖ :=
  frobenius_norm_secrecyGrad_sub_le_lipschitz H G hX.1 hY.1

omit [DecidableEq Nt] in
/-- The secrecy rate gradient $\nabla C_s(\cdot)$ is continuous on the positive semidefinite
cone $\{\mathbf{Q} : \mathbf{Q} \succeq \mathbf{0}\}$. -/
theorem continuousOn_secrecyGrad (H : Matrix Nr Nt ℂ) (G : Matrix Ne Nt ℂ) :
    ContinuousOn (secrecyGrad H G) {Q : Matrix Nt Nt ℂ | Q.PosSemidef} := by
  classical
  let L : NNReal := Real.toNNReal (secrecyGradLipschitz H G)
  have hL : (L : ℝ) = secrecyGradLipschitz H G :=
    Real.coe_toNNReal _ (secrecyGradLipschitz_nonneg H G)
  have hlip : LipschitzOnWith L (secrecyGrad H G) {Q : Matrix Nt Nt ℂ | Q.PosSemidef} := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro X hX Y hY
    rw [dist_eq_norm, dist_eq_norm, hL]
    exact frobenius_norm_secrecyGrad_sub_le_lipschitz H G hX hY
  exact hlip.continuousOn

end MaxEigenvalueAndLipschitz

end Papers.arxiv_2105_11415
