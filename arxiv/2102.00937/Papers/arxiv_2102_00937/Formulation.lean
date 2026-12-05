module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Felipe Suarez, "Riemannian
   Perspective on Matrix Factorization", arXiv:2102.00937 (v1), https://arxiv.org/abs/2102.00937.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00937.DistancesGeodesics

/-!
# Matrix Factorization Formulations on $\mathrm{Gr}(m, r)$

This module formalizes Section 3 and Section 5.2 of Kwangjun Ahn and Felipe Suarez, *Riemannian
Perspective on Matrix Factorization* (`arXiv:2102.00937v1`), under standard Lean axioms:

## Main declarations

1. **Full-observation factorization reduction (`Section 3`)**: the factored objective
   $g_{\mathrm{full}}(X, Y) = \frac{1}{2} \|X Y^\top - M\|_F^2$, its $\mathrm{GL}(r)$ invariance,
   exact optimality and uniqueness of $Y_X = M^\top X$ on $\mathrm{St}(m, r)$, and the induced
   Grassmannian objective $f_{\mathrm{full}}([X]) = \frac{1}{2} \|(I_m - X X^\top) M\|_F^2$,
   including its rank-$1$ form.
2. **Principal alignment and weighted projection distance (`Section 3.1`)**: `GroundTruthSVD`
   (with equivalence to `Matrix.rank = r` and `Matrix.CompactSVD`), `PrincipalAlignment`
   for a ground-truth SVD $M = U \Sigma V^\top$ and $[X] \in \mathrm{Gr}(m, r)$, the positive
   semidefinite matrix $\Xi = Q^\top \Sigma^2 Q$ with $\sigma_{\min}^2 \le \xi_i \le
   \sigma_{\max}^2$, and the exact identity
   $f_{\mathrm{full}}([X]) = \frac{1}{2} \mathrm{Tr}[\sin^2(\Theta) \Xi]$.
3. **Partially observed formulation and discontinuity example (`Section 5`, Example 1)**:
   $g_\Omega(X, Y) = \frac{1}{2} \|X Y^\top - M\|_\Omega^2$, the induced Grassmannian cost
   $f([X]) = \frac{1}{p} \inf_Y g_\Omega(X, Y)$, and the rank-$1$ discontinuity witness
   $M = [0, 1, 1]^\top$ on $\Omega = \{2, 3\}$ at $x = [1, 0, 0]^\top$.

## Source correspondence

- `main.tex`, lines 290–389 (Section 3, eqs. (3.1)–(3.2),
  rank-one example, and Section 3.1 Principal Alignment weighted projection distance).
- `main.tex`, lines 610–623 and 703–719 (Section 5, eq. (5.1),
  and Example 1 discontinuity).

## Formalization notes

None in the scope of this module (the TeX typo `(\mathbf{I}_m-\mathbf{X}_{\sf p}
\mathbf{X}_{\sf p})^\top \mathbf{U}_{\sf p}` in line 370 is clearly
$(\mathbf{I}_m-\mathbf{X}_{\sf p}\mathbf{X}_{\sf p}^\top)\mathbf{U}_{\sf p}$).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_00937

/-! ### 1. Full-Observation Matrix Factorization and Reduction to $\mathrm{Gr}(m, r)$ -/

section FullFormulation

private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ^ 2 = (Aᵀ * A).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Full-observation factored matrix completion objective
$g_{\mathrm{full}}(X, Y) = \frac{1}{2} \|X Y^\top - M\|_F^2$. -/
noncomputable def gFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X * Yᵀ - M‖ ^ 2

theorem gFull_def {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) :
    gFull M X Y = (1 / 2 : ℝ) * ‖X * Yᵀ - M‖ ^ 2 := rfl

theorem gFull_nonneg {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ gFull M X Y := by
  rw [gFull_def]; positivity

/-- $\mathrm{GL}(r)$ gauge symmetry: $g_{\mathrm{full}}(X R, Y (R^{-1})^\top) =
g_{\mathrm{full}}(X, Y)$ whenever $R \in \mathbb{R}^{r \times r}$ is invertible. -/
theorem gFull_mul_inv {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m) (Fin r) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ)
    {R : Matrix (Fin r) (Fin r) ℝ} (hR : IsUnit R) :
    gFull M (X * R) (Y * R⁻¹ᵀ) = gFull M X Y := by
  rw [gFull_def, gFull_def]
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmul : (X * R) * (Y * R⁻¹ᵀ)ᵀ = X * Yᵀ := by
    calc (X * R) * (Y * R⁻¹ᵀ)ᵀ
        = X * (R * R⁻¹) * Yᵀ := by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp only [Matrix.mul_assoc]
      _ = X * Yᵀ := by rw [Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
  rw [hmul]

/-- Reduced Grassmannian cost function
$f_{\mathrm{full}}([X]) = \frac{1}{2} \|(I_m - X X^\top) M\|_F^2$. -/
noncomputable def fFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    GrassmannQuot m r → ℝ :=
  Quotient.lift (fun X : StiefelElem m r ↦ (1 / 2 : ℝ) * ‖(1 - X.1 * X.1ᵀ) * M‖ ^ 2)
    (fun X Y hXY ↦ by
      rcases hXY with ⟨Q, hQ, hY⟩
      have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
      have hproj : Y.1 * Y.1ᵀ = X.1 * X.1ᵀ := by
        calc Y.1 * Y.1ᵀ = (X.1 * Q) * (X.1 * Q)ᵀ := by rw [hY]
          _ = X.1 * (Q * Qᵀ) * X.1ᵀ := by
              rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
          _ = X.1 * X.1ᵀ := by rw [hQQt, Matrix.mul_one]
      rw [hproj])

@[simp, grind =]
theorem fFull_mk {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (X : StiefelElem m r) :
    fFull M ⟦X⟧ = (1 / 2 : ℝ) * ‖(1 - X.1 * X.1ᵀ) * M‖ ^ 2 := rfl

theorem fFull_nonneg {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (p : GrassmannQuot m r) :
    0 ≤ fFull M p :=
  Quotient.inductionOn p fun _ ↦ by rw [fFull_mk]; positivity

theorem fFull_eq_half_norm_sq_sub {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) :
    fFull M ⟦X⟧ = (1 / 2 : ℝ) * (‖M‖ ^ 2 - ‖X.1ᵀ * M‖ ^ 2) := by
  have hnorm : ‖(1 - X.1 * X.1ᵀ) * M‖ ^ 2 = ‖M‖ ^ 2 - ‖X.1ᵀ * M‖ ^ 2 := by
    have hidem : (1 - X.1 * X.1ᵀ)ᵀ * (1 - X.1 * X.1ᵀ) = 1 - X.1 * X.1ᵀ := by
      have hsym : (X.1 * X.1ᵀ)ᵀ = X.1 * X.1ᵀ := Matrix.isSymm_orthonormalProjMat X.1
      rw [Matrix.transpose_sub, Matrix.transpose_one, hsym, Matrix.sub_mul, Matrix.one_mul,
        Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc X.1ᵀ, X.2,
        Matrix.one_mul]
      abel
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    calc (((1 - X.1 * X.1ᵀ) * M)ᵀ * ((1 - X.1 * X.1ᵀ) * M)).trace
        = (Mᵀ * ((1 - X.1 * X.1ᵀ)ᵀ * (1 - X.1 * X.1ᵀ)) * M).trace := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Mᵀ * M - Mᵀ * (X.1 * X.1ᵀ) * M).trace := by
          rw [hidem, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      _ = (Mᵀ * M).trace - ((X.1ᵀ * M)ᵀ * (X.1ᵀ * M)).trace := by
          rw [Matrix.trace_sub]; congr 1
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [fFull_mk, hnorm]

/-- Exact quadratic decomposition of $g_{\mathrm{full}}(X, Y)$ around $Y_X = M^\top X$
when $X \in \mathrm{St}(m, r)$:
$g_{\mathrm{full}}(X, Y) = f_{\mathrm{full}}([X]) + \frac{1}{2} \|Y - M^\top X\|_F^2$. -/
theorem gFull_eq_fFull_add {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) (Y : Matrix (Fin n) (Fin r) ℝ) :
    gFull M X.1 Y = fFull M ⟦X⟧ + (1 / 2 : ℝ) * ‖Y - Mᵀ * X.1‖ ^ 2 := by
  let E : Matrix (Fin n) (Fin r) ℝ := Y - Mᵀ * X.1
  let A : Matrix (Fin m) (Fin n) ℝ := (X.1 * X.1ᵀ - 1) * M
  have hdiff : X.1 * Yᵀ - M = A + X.1 * Eᵀ := by
    calc X.1 * Yᵀ - M
        = X.1 * (E + Mᵀ * X.1)ᵀ - M := by simp [E]
      _ = X.1 * (Eᵀ + X.1ᵀ * M) - M := by
          rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (X.1 * X.1ᵀ * M - M) + X.1 * Eᵀ := by
          rw [Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = A + X.1 * Eᵀ := by
          simp [A, Matrix.sub_mul, Matrix.one_mul]
  have horth : ⟪A, X.1 * Eᵀ⟫_ℝ = 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAX : (Aᵀ * X.1) = 0 := by
      have hsym : (X.1 * X.1ᵀ)ᵀ = X.1 * X.1ᵀ := Matrix.isSymm_orthonormalProjMat X.1
      calc Aᵀ * X.1
          = Mᵀ * (X.1 * X.1ᵀ - 1) * X.1 := by
            simp only [A, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one, hsym]
        _ = Mᵀ * (X.1 * (X.1ᵀ * X.1) - X.1) := by
            rw [Matrix.mul_assoc Mᵀ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
        _ = 0 := by rw [X.2, Matrix.mul_one, sub_self, Matrix.mul_zero]
    rw [← Matrix.mul_assoc, hAX, Matrix.zero_mul, Matrix.trace_zero]
  have hXE : ‖X.1 * Eᵀ‖ ^ 2 = ‖E‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    calc ((X.1 * Eᵀ)ᵀ * (X.1 * Eᵀ)).trace
        = (E * (X.1ᵀ * X.1) * Eᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (E * Eᵀ).trace := by rw [X.2, Matrix.mul_one]
      _ = (Eᵀ * E).trace := Matrix.trace_mul_comm E Eᵀ
  have hA_norm : ‖A‖ ^ 2 = ‖(1 - X.1 * X.1ᵀ) * M‖ ^ 2 := by
    have hneg : A = -((1 - X.1 * X.1ᵀ) * M) := by
      simp [A, Matrix.sub_mul, Matrix.one_mul]
    rw [hneg, norm_neg]
  rw [gFull_def, fFull_mk, hdiff, norm_add_sq_real, horth, mul_zero, add_zero, hXE, hA_norm]
  ring

theorem gFull_opt_Y_le {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) (Y : Matrix (Fin n) (Fin r) ℝ) :
    gFull M X.1 (Mᵀ * X.1) ≤ gFull M X.1 Y := by
  rw [gFull_eq_fFull_add M X (Mᵀ * X.1), gFull_eq_fFull_add M X Y]
  simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
  linarith [sq_nonneg ‖Y - Mᵀ * X.1‖]

theorem gFull_opt_Y_eq_iff {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) (Y : Matrix (Fin n) (Fin r) ℝ) :
    gFull M X.1 Y = fFull M ⟦X⟧ ↔ Y = Mᵀ * X.1 := by
  rw [gFull_eq_fFull_add]
  constructor
  · intro h
    have h0 : ‖Y - Mᵀ * X.1‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  · intro h; subst h; simp

theorem fFull_eq_iInf_gFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : StiefelElem m r) :
    fFull M ⟦X⟧ = ⨅ Y : Matrix (Fin n) (Fin r) ℝ, gFull M X.1 Y := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun Y ↦ by
      rw [gFull_eq_fFull_add]; linarith [sq_nonneg ‖Y - Mᵀ * X.1‖]
  · calc ⨅ Y : Matrix (Fin n) (Fin r) ℝ, gFull M X.1 Y
        ≤ gFull M X.1 (Mᵀ * X.1) := ciInf_le ⟨0, Set.forall_mem_range.mpr (gFull_nonneg M X.1)⟩ _
      _ = fFull M ⟦X⟧ := (gFull_opt_Y_eq_iff M X (Mᵀ * X.1)).mpr rfl

/-- Rank-one specialization: for $M = \sigma u v^\top$ with $u \in \mathrm{St}(m, 1)$ and
$v \in \mathrm{St}(n, 1)$, $f_{\mathrm{full}}([x]) = \frac{\sigma^2}{2}
\|(I_m - x x^\top) u v^\top\|_F^2 = \frac{\sigma^2}{2} (1 - (x^\top u)_0^2)$. -/
theorem fFull_rankOne {m n : ℕ} (σ : ℝ) (u : StiefelElem m 1) (v : StiefelElem n 1)
    (x : StiefelElem m 1) :
    fFull (σ • (u.1 * v.1ᵀ)) ⟦x⟧ =
      (σ ^ 2 / 2) * (1 - (x.1ᵀ * u.1) 0 0 ^ 2) := by
  have hv : v.1ᵀ * v.1 = 1 := v.2
  have htr : ((u.1 * v.1ᵀ)ᵀ * (u.1 * v.1ᵀ)).trace = 1 := by
    calc ((u.1 * v.1ᵀ)ᵀ * (u.1 * v.1ᵀ)).trace
        = (v.1 * (u.1ᵀ * u.1) * v.1ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = (v.1 * v.1ᵀ).trace := by rw [u.2, Matrix.mul_one]
      _ = (v.1ᵀ * v.1).trace := Matrix.trace_mul_comm v.1 v.1ᵀ
      _ = 1 := by rw [hv, Matrix.trace_one]; simp
  have hnormM : ‖σ • (u.1 * v.1ᵀ)‖ ^ 2 = σ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_norm_sq_eq_trace, htr, mul_one]
  have hxtM : ‖x.1ᵀ * (σ • (u.1 * v.1ᵀ))‖ ^ 2 = σ ^ 2 * (x.1ᵀ * u.1) 0 0 ^ 2 := by
    rw [Matrix.mul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, frobenius_norm_sq_eq_trace]
    have htr2 : (((x.1ᵀ * (u.1 * v.1ᵀ))ᵀ * (x.1ᵀ * (u.1 * v.1ᵀ))).trace) =
        (x.1ᵀ * u.1) 0 0 ^ 2 := by
      calc ((x.1ᵀ * (u.1 * v.1ᵀ))ᵀ * (x.1ᵀ * (u.1 * v.1ᵀ))).trace
          = (v.1 * ((u.1ᵀ * x.1) * (x.1ᵀ * u.1) * v.1ᵀ)).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = ((u.1ᵀ * x.1) * (x.1ᵀ * u.1) * (v.1ᵀ * v.1)).trace := by
            rw [Matrix.trace_mul_comm v.1]; simp only [Matrix.mul_assoc]
        _ = ((x.1ᵀ * u.1)ᵀ * (x.1ᵀ * u.1)).trace := by
            rw [hv, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = (x.1ᵀ * u.1) 0 0 ^ 2 := by
            rw [Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
              sq]
    rw [htr2]
  rw [fFull_eq_half_norm_sq_sub, hnormM, hxtM]
  ring

end FullFormulation

/-! ### 2. Ground-Truth SVD, Principal Alignment, and Weighted Projection Distance -/

section PrincipalAlignmentWeightedProj

/-- Ground-truth rank-$r$ singular value decomposition $M = U \Sigma V^\top$ of
$M \in \mathbb{R}^{m \times n}$ with $U \in \mathrm{St}(m, r)$, $V \in \mathrm{St}(n, r)$, and
positive singular values $\sigma : \mathrm{Fin}\,r \to \mathbb{R}_{>0}$. -/
structure GroundTruthSVD (m n r : ℕ) where
  /-- Left singular-vector frame $U \in \mathrm{St}(m, r)$. -/
  U : StiefelElem m r
  /-- Right singular-vector frame $V \in \mathrm{St}(n, r)$. -/
  V : StiefelElem n r
  /-- Positive singular values $\sigma_1, \dots, \sigma_r > 0$. -/
  σ : Fin r → ℝ
  /-- Strict positivity $\sigma_i > 0$ of every singular value. -/
  σ_pos : ∀ i : Fin r, 0 < σ i

/-- The target matrix $M = U \mathrm{diag}(\sigma) V^\top$ associated with a `GroundTruthSVD`. -/
def GroundTruthSVD.matrix {m n r : ℕ} (G : GroundTruthSVD m n r) : Matrix (Fin m) (Fin n) ℝ :=
  G.U.1 * Matrix.diagonal G.σ * G.V.1ᵀ

theorem GroundTruthSVD.matrix_def {m n r : ℕ} (G : GroundTruthSVD m n r) :
    G.matrix = G.U.1 * Matrix.diagonal G.σ * G.V.1ᵀ := rfl

/-- Canonical `Matrix.CompactSVD` underlying a `GroundTruthSVD`. -/
def GroundTruthSVD.toCompactSVD {m n r : ℕ} (G : GroundTruthSVD m n r) :
    Matrix.CompactSVD m n r :=
  ⟨G.U.1, G.σ, G.V.1⟩

theorem GroundTruthSVD.isCompactSVD {m n r : ℕ} (G : GroundTruthSVD m n r) :
    G.toCompactSVD.IsCompactSVD G.matrix :=
  (Matrix.CompactSVD.isCompactSVD_iff G.toCompactSVD G.matrix).mpr
    ⟨G.U.2, G.V.2, fun i ↦ (G.σ_pos i).le, rfl⟩

/-- Every `GroundTruthSVD m n r` produces a matrix of exact rank $r$. -/
theorem GroundTruthSVD.rank_matrix {m n r : ℕ} (G : GroundTruthSVD m n r) :
    G.matrix.rank = r := by
  apply le_antisymm
  · calc G.matrix.rank
        = ((G.U.1 * Matrix.diagonal G.σ) * G.V.1ᵀ).rank := rfl
      _ ≤ (G.U.1 * Matrix.diagonal G.σ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (Matrix.diagonal G.σ).rank := Matrix.rank_mul_le_right _ _
      _ ≤ r := Matrix.rank_le_width _
  · have hid : ((G.U.1ᵀ * G.matrix) * G.V.1) * Matrix.diagonal (fun i ↦ (G.σ i)⁻¹) =
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
      calc ((G.U.1ᵀ * G.matrix) * G.V.1) * Matrix.diagonal (fun i ↦ (G.σ i)⁻¹)
          = (G.U.1ᵀ * G.U.1) * Matrix.diagonal G.σ * (G.V.1ᵀ * G.V.1) *
              Matrix.diagonal (fun i ↦ (G.σ i)⁻¹) := by
            rw [G.matrix_def]; simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal G.σ * Matrix.diagonal (fun i ↦ (G.σ i)⁻¹) := by
            rw [G.U.2, G.V.2, Matrix.one_mul, Matrix.mul_one]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal]
            ext i j; by_cases hij : i = j
            · subst hij; simp [mul_inv_cancel₀ (G.σ_pos i).ne']
            · simp [hij]
    calc r = Fintype.card (Fin r) := (Fintype.card_fin r).symm
      _ = (1 : Matrix (Fin r) (Fin r) ℝ).rank := Matrix.rank_one.symm
      _ = (((G.U.1ᵀ * G.matrix) * G.V.1) * Matrix.diagonal (fun i ↦ (G.σ i)⁻¹)).rank := by
          rw [hid]
      _ ≤ ((G.U.1ᵀ * G.matrix) * G.V.1).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (G.U.1ᵀ * G.matrix).rank := Matrix.rank_mul_le_left _ _
      _ ≤ G.matrix.rank := Matrix.rank_mul_le_right _ _

/-- Conversely, every real $m \times n$ matrix $M$ of rank $r$ admits an ordered `GroundTruthSVD`
whose singular values match the canonical singular values `M.singularValue`. -/
theorem exists_groundTruthSVD_of_rank_eq {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (hrank : M.rank = r) :
    ∃ G : GroundTruthSVD m n r,
      G.matrix = M ∧ Antitone G.σ ∧
      ∀ i : Fin r, G.σ i = M.singularValue i.1 := by
  let D := M.canonicalThinSVD
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD M
  obtain ⟨hD_comp, hD_anti⟩ := (Matrix.CompactSVD.isOrderedThinSVD_iff D M).mp hD
  obtain ⟨hDU, hDV, hDs_nn, hDeval⟩ := (Matrix.CompactSVD.isCompactSVD_iff D M).mp hD_comp
  have hcard : (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.s i).card = r :=
    hD.card_pos_eq_rank.trans hrank
  have hr : r ≤ min m n := by
    calc r = (Finset.univ.filter fun i : Fin (min m n) ↦ 0 < D.s i).card := hcard.symm
      _ ≤ (Finset.univ : Finset (Fin (min m n))).card := Finset.card_le_univ _
      _ = min m n := by simp
  let emb : Fin r ↪ Fin (min m n) := Fin.castLEEmb hr
  let U : StiefelElem m r := ⟨D.U.submatrix id emb, by
    ext i j
    have h := congrFun (congrFun hDU (emb i)) (emb j)
    simpa [Matrix.mul_apply, Matrix.one_apply, emb.injective.eq_iff] using h⟩
  let V : StiefelElem n r := ⟨D.V.submatrix id emb, by
    ext i j
    have h := congrFun (congrFun hDV (emb i)) (emb j)
    simpa [Matrix.mul_apply, Matrix.one_apply, emb.injective.eq_iff] using h⟩
  let G : GroundTruthSVD m n r :=
    { U := U
      V := V
      σ := D.s ∘ emb
      σ_pos := fun i ↦ (hD.singularValues_pos_iff_lt_rank (emb i)).mpr (by simp [emb, hrank]) }
  refine ⟨G, ?_, fun i j hij ↦ hD_anti (by simpa [emb] using hij), fun i ↦ ?_⟩
  · ext a b
    have hM := congrFun (congrFun hDeval a) b
    rw [hM, Matrix.CompactSVD.eval_apply, G.matrix_def]
    have hG_entry : (G.U.1 * Matrix.diagonal G.σ * G.V.1ᵀ) a b =
        ∑ i : Fin r, D.U a (emb i) * D.s (emb i) * D.V b (emb i) := by
      simp only [G, U, V, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.submatrix_apply, id_eq,
        Matrix.transpose_apply, Function.comp_apply, mul_ite, mul_zero]
      simp
    have hmap : ∑ i : Fin r, D.U a (emb i) * D.s (emb i) * D.V b (emb i) =
        ∑ k ∈ Finset.univ.map emb, D.U a k * D.s k * D.V b k :=
      (Finset.sum_map Finset.univ emb (fun k ↦ D.U a k * D.s k * D.V b k)).symm
    rw [hG_entry, hmap]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk_not ↦ ?_
    have hk_ge : r ≤ k.1 := by
      by_contra hk_lt
      push Not at hk_lt
      exact hk_not (Finset.mem_map.mpr ⟨⟨k.1, hk_lt⟩, Finset.mem_univ _, by ext; rfl⟩)
    have hsk0 : D.s k = 0 := by
      by_contra hne
      have hpos : 0 < D.s k := lt_of_le_of_ne (hDs_nn k) (Ne.symm hne)
      have hlt : k.1 < r := hrank ▸ (hD.singularValues_pos_iff_lt_rank k).mp hpos
      omega
    rw [hsk0, mul_zero, zero_mul]
  · have hsv := hD.singularValues_eq (emb i)
    simpa [G, emb, Matrix.singularValue_def, Nat.lt_min.mp (emb i).2] using hsv

theorem GroundTruthSVD.sigmaMax_eq_zero {m n r : ℕ} (G : GroundTruthSVD m n r)
    (hr : 0 < r) (hant : Antitone G.σ) :
    sigmaMax G.σ hr = G.σ ⟨0, hr⟩ :=
  le_antisymm ((Finset.sup'_le_iff _ _).mpr fun i _ ↦ hant (Nat.zero_le i.1))
    (le_sigmaMax G.σ hr ⟨0, hr⟩)

theorem GroundTruthSVD.sigmaMin_eq_last {m n r : ℕ} (G : GroundTruthSVD m n r)
    (hr : 0 < r) (hant : Antitone G.σ) :
    sigmaMin G.σ hr = G.σ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ :=
  le_antisymm (sigmaMin_le G.σ hr ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩)
    ((Finset.le_inf'_iff _ _).mpr fun i _ ↦ hant (Nat.le_sub_one_of_lt i.2))

theorem GroundTruthSVD.matrix_mul_transpose {m n r : ℕ} (G : GroundTruthSVD m n r) :
    G.matrix * G.matrixᵀ = G.U.1 * Matrix.diagonal (fun i ↦ G.σ i ^ 2) * G.U.1ᵀ := by
  have hsq : (fun i ↦ G.σ i * G.σ i) = fun i ↦ G.σ i ^ 2 := funext fun i ↦ (sq (G.σ i)).symm
  calc G.matrix * G.matrixᵀ
      = G.U.1 * Matrix.diagonal G.σ * (G.V.1ᵀ * G.V.1) * Matrix.diagonal G.σ * G.U.1ᵀ := by
        simp only [GroundTruthSVD.matrix_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
          Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = G.U.1 * (Matrix.diagonal G.σ * Matrix.diagonal G.σ) * G.U.1ᵀ := by
        rw [G.V.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = G.U.1 * Matrix.diagonal (fun i ↦ G.σ i ^ 2) * G.U.1ᵀ := by
        rw [Matrix.diagonal_mul_diagonal, hsq]

/-- Principal alignment frame for a point $p \in \mathrm{Gr}(m, r)$ relative to a reference
Stiefel basis $U \in \mathrm{St}(m, r)$, storing $X_{\mathrm{p}} \in p$,
$U_{\mathrm{p}} = U Q \in [U]$, and $\Delta_{\mathrm{p}}$ with
$(I_m - X_{\mathrm{p}} X_{\mathrm{p}}^\top) U_{\mathrm{p}} = \Delta_{\mathrm{p}} \sin\Theta$. -/
structure PrincipalAlignment {m r : ℕ} (U : StiefelElem m r) (p : GrassmannQuot m r) where
  /-- Underlying `GeodesicAlignment` joining $p$ to $[U]$. -/
  geo : GeodesicAlignment p ⟦U⟧
  /-- Orthogonal change-of-basis matrix $Q \in \mathrm{O}(r)$ with $U_{\mathrm{p}} = U Q$. -/
  Q : Matrix (Fin r) (Fin r) ℝ
  /-- Membership $Q \in \mathrm{O}(r)$. -/
  Q_mem : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ
  /-- Basis relation $U_{\mathrm{p}} = U Q$. -/
  Up_eq : geo.Yp.1 = U.1 * Q

/-- Aligned Stiefel representative $X_{\mathrm{p}} \in p$. -/
noncomputable def PrincipalAlignment.Xp {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : StiefelElem m r := P.geo.Xp

theorem PrincipalAlignment.Xp_def {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : P.Xp = P.geo.Xp := rfl

@[simp, grind =]
theorem PrincipalAlignment.mk_Xp {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : (⟦P.Xp⟧ : GrassmannQuot m r) = p := P.geo.mk_Xp

/-- Aligned Stiefel representative $U_{\mathrm{p}} = U Q \in [U]$. -/
noncomputable def PrincipalAlignment.Up {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : StiefelElem m r := P.geo.Yp

theorem PrincipalAlignment.Up_def {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : P.Up = P.geo.Yp := rfl

@[simp, grind =]
theorem PrincipalAlignment.mk_Up {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : (⟦P.Up⟧ : GrassmannQuot m r) = ⟦U⟧ := P.geo.mk_Yp

theorem PrincipalAlignment.Up_val_eq {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : P.Up.1 = U.1 * P.Q := P.Up_eq

theorem PrincipalAlignment.U_val_eq {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : U.1 = P.Up.1 * P.Qᵀ := by
  have hQQt : P.Q * P.Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp P.Q_mem
  calc U.1 = U.1 * (P.Q * P.Qᵀ) := by rw [hQQt, Matrix.mul_one]
    _ = (U.1 * P.Q) * P.Qᵀ := by rw [Matrix.mul_assoc]
    _ = P.Up.1 * P.Qᵀ := by rw [← P.Up_val_eq]

/-- Horizontal direction matrix $\Delta_{\mathrm{p}} \in T_{X_{\mathrm{p}}} \mathrm{Gr}(m, r)$. -/
noncomputable def PrincipalAlignment.Δp {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : Matrix (Fin m) (Fin r) ℝ := P.geo.Δp

theorem PrincipalAlignment.Δp_def {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : P.Δp = P.geo.Δp := rfl

theorem PrincipalAlignment.align {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) :
    P.Xp.1ᵀ * P.Up.1 = Matrix.diagonal (fun i ↦ Real.cos (principalAngle p ⟦U⟧ i)) :=
  P.geo.align

theorem PrincipalAlignment.tangent {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) : P.Xp.1ᵀ * P.Δp = 0 :=
  P.geo.tangent

theorem PrincipalAlignment.Δp_mem_tangentSubspace {m r : ℕ} {U : StiefelElem m r}
    {p : GrassmannQuot m r} (P : PrincipalAlignment U p) :
    P.Δp ∈ tangentSubspace P.Xp.1 :=
  P.geo.tangent

theorem PrincipalAlignment.residual {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) :
    (1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1 =
      P.Δp * Matrix.diagonal (fun i ↦ Real.sin (principalAngle p ⟦U⟧ i)) :=
  P.geo.residual

theorem PrincipalAlignment.gram_sin {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) :
    P.Δpᵀ * P.Δp * Matrix.diagonal (fun i ↦ Real.sin (principalAngle p ⟦U⟧ i)) =
      Matrix.diagonal (fun i ↦ Real.sin (principalAngle p ⟦U⟧ i)) :=
  P.geo.gram_sin

/-- Existence of a `PrincipalAlignment` frame for any $U \in \mathrm{St}(m, r)$ and
$p \in \mathrm{Gr}(m, r)$. -/
theorem PrincipalAlignment.nonempty {m r : ℕ} (U : StiefelElem m r) (p : GrassmannQuot m r) :
    Nonempty (PrincipalAlignment U p) := by
  obtain ⟨G⟩ := nonempty_geodesicAlignment p ⟦U⟧
  obtain ⟨Q, hQ, hUp⟩ : GrassmannRel U G.Yp := Quotient.exact G.mk_Yp.symm
  exact ⟨⟨G, Q, hQ, hUp⟩⟩

/-- When $2 r \le m$, an orthonormal `PrincipalAlignment` ($\Delta_{\mathrm{p}}^\top
\Delta_{\mathrm{p}} = I_r$) exists. -/
theorem PrincipalAlignment.exists_orthonormal {m r : ℕ} (hm : 2 * r ≤ m)
    (U : StiefelElem m r) (p : GrassmannQuot m r) :
    ∃ P : PrincipalAlignment U p, P.Δpᵀ * P.Δp = 1 := by
  obtain ⟨G, hG⟩ := exists_orthonormal_geodesicAlignment hm p ⟦U⟧
  obtain ⟨Q, hQ, hUp⟩ : GrassmannRel U G.Yp := Quotient.exact G.mk_Yp.symm
  exact ⟨⟨G, Q, hQ, hUp⟩, hG⟩

/-- Symmetric positive definite matrix $\Xi = Q^\top \Sigma^2 Q \in \mathbb{R}^{r \times r}$. -/
noncomputable def PrincipalAlignment.xi {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) (σ : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  P.Qᵀ * Matrix.diagonal (fun i ↦ σ i ^ 2) * P.Q

theorem PrincipalAlignment.xi_def {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) (σ : Fin r → ℝ) :
    P.xi σ = P.Qᵀ * Matrix.diagonal (fun i ↦ σ i ^ 2) * P.Q := rfl

theorem PrincipalAlignment.xi_isSymm {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) (σ : Fin r → ℝ) : (P.xi σ).IsSymm := by
  rw [Matrix.IsSymm, PrincipalAlignment.xi_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem PrincipalAlignment.xi_loewner_bounds {m r : ℕ} {U : StiefelElem m r}
    {p : GrassmannQuot m r} (P : PrincipalAlignment U p) (σ : Fin r → ℝ) (hr : 0 < r)
    (hσ : ∀ i, 0 ≤ σ i) (v : Fin r → ℝ) :
    sigmaMin σ hr ^ 2 * dotProduct v v ≤ dotProduct v (P.xi σ *ᵥ v) ∧
      dotProduct v (P.xi σ *ᵥ v) ≤ sigmaMax σ hr ^ 2 * dotProduct v v := by
  let w : Fin r → ℝ := P.Q *ᵥ v
  have hw_dot : dotProduct w w = dotProduct v v := by
    have hQtQ : P.Qᵀ * P.Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp P.Q_mem
    calc dotProduct (P.Q *ᵥ v) (P.Q *ᵥ v)
        = dotProduct (v ᵥ* P.Qᵀ) (P.Q *ᵥ v) := by rw [Matrix.vecMul_transpose]
      _ = dotProduct v (P.Qᵀ *ᵥ (P.Q *ᵥ v)) :=
          (Matrix.dotProduct_mulVec v P.Qᵀ (P.Q *ᵥ v)).symm
      _ = dotProduct v ((P.Qᵀ * P.Q) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct v v := by rw [hQtQ, Matrix.one_mulVec]
  have hform : dotProduct v (P.xi σ *ᵥ v) = ∑ i : Fin r, σ i ^ 2 * w i ^ 2 := by
    calc dotProduct v (P.xi σ *ᵥ v)
        = dotProduct v (P.Qᵀ *ᵥ (Matrix.diagonal (fun i ↦ σ i ^ 2) *ᵥ (P.Q *ᵥ v))) := by
          simp only [PrincipalAlignment.xi_def, ← Matrix.mulVec_mulVec]
      _ = dotProduct (v ᵥ* P.Qᵀ) (Matrix.diagonal (fun i ↦ σ i ^ 2) *ᵥ w) :=
          Matrix.dotProduct_mulVec v P.Qᵀ _
      _ = dotProduct w (Matrix.diagonal (fun i ↦ σ i ^ 2) *ᵥ w) := by
          rw [Matrix.vecMul_transpose]
      _ = ∑ i : Fin r, w i * (σ i ^ 2 * w i) := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
      _ = ∑ i : Fin r, σ i ^ 2 * w i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
  have hmin_nonneg : 0 ≤ sigmaMin σ hr :=
    (Finset.le_inf'_iff _ _).mpr fun i _ ↦ hσ i
  have hlow : sigmaMin σ hr ^ 2 * dotProduct v v ≤ dotProduct v (P.xi σ *ᵥ v) := by
    rw [← hw_dot, hform, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : sigmaMin σ hr ^ 2 ≤ σ i ^ 2 :=
      (sq_le_sq₀ hmin_nonneg (hσ i)).mpr (sigmaMin_le σ hr i)
    nlinarith [sq_nonneg (w i)]
  have hhigh : dotProduct v (P.xi σ *ᵥ v) ≤ sigmaMax σ hr ^ 2 * dotProduct v v := by
    rw [← hw_dot, hform, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : σ i ^ 2 ≤ sigmaMax σ hr ^ 2 :=
      (sq_le_sq₀ (hσ i) (hσ i |>.trans (le_sigmaMax σ hr i))).mpr (le_sigmaMax σ hr i)
    nlinarith [sq_nonneg (w i)]
  exact ⟨hlow, hhigh⟩

theorem PrincipalAlignment.xi_diag_bounds {m r : ℕ} {U : StiefelElem m r} {p : GrassmannQuot m r}
    (P : PrincipalAlignment U p) (σ : Fin r → ℝ) (hr : 0 < r) (hσ : ∀ i, 0 ≤ σ i) (i : Fin r) :
    sigmaMin σ hr ^ 2 ≤ P.xi σ i i ∧ P.xi σ i i ≤ sigmaMax σ hr ^ 2 := by
  have h := P.xi_loewner_bounds σ hr hσ (Pi.single i 1)
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

/-- Weighted projection distance identity:
$f_{\mathrm{full}}([X]) = \frac{1}{2} \mathrm{Tr}[\sin^2(\Theta) \Xi]$. -/
theorem fFull_eq_half_trace_sin_sq_mul_xi {m n r : ℕ} (G : GroundTruthSVD m n r)
    (p : GrassmannQuot m r) (P : PrincipalAlignment G.U p) :
    fFull G.matrix p =
      (1 / 2 : ℝ) *
        (Matrix.diagonal (fun i ↦ Real.sin (principalAngle p ⟦G.U⟧ i) ^ 2) * P.xi G.σ).trace := by
  let θ := principalAngle p ⟦G.U⟧
  have hmk : p = ⟦P.Xp⟧ := P.mk_Xp.symm
  have hres : (1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1 = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) :=
    P.residual
  have hproj_M : (1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix =
      P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ * Matrix.diagonal G.σ * G.V.1ᵀ := by
    calc (1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix
        = ((1 - P.Xp.1 * P.Xp.1ᵀ) * P.Up.1) * P.Qᵀ * Matrix.diagonal G.σ * G.V.1ᵀ := by
          rw [GroundTruthSVD.matrix_def, P.U_val_eq]; simp only [Matrix.mul_assoc]
      _ = P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
            Matrix.diagonal G.σ * G.V.1ᵀ := by rw [hres]
  have hgs : P.Δpᵀ * P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) := P.gram_sin
  have hsin_gram : Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * P.Δp) *
      Matrix.diagonal (fun i ↦ Real.sin (θ i)) =
      Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) := by
    rw [Matrix.mul_assoc, hgs, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; rw [sq]
  have hnorm : ‖(1 - P.Xp.1 * P.Xp.1ᵀ) * G.matrix‖ ^ 2 =
      (Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace := by
    rw [frobenius_norm_sq_eq_trace, hproj_M]
    calc ((P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
            Matrix.diagonal G.σ * G.V.1ᵀ)ᵀ *
          (P.Δp * Matrix.diagonal (fun i ↦ Real.sin (θ i)) * P.Qᵀ *
            Matrix.diagonal G.σ * G.V.1ᵀ)).trace
        = (G.V.1 * Matrix.diagonal G.σ * P.Q *
            (Matrix.diagonal (fun i ↦ Real.sin (θ i)) * (P.Δpᵀ * P.Δp) *
              Matrix.diagonal (fun i ↦ Real.sin (θ i))) *
            P.Qᵀ * Matrix.diagonal G.σ * G.V.1ᵀ).trace := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
            Matrix.mul_assoc]
      _ = ((P.Q * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.Qᵀ) *
            (Matrix.diagonal G.σ * (G.V.1ᵀ * G.V.1) * Matrix.diagonal G.σ)).trace := by
          rw [hsin_gram]
          have hc := Matrix.trace_mul_comm (G.V.1 * Matrix.diagonal G.σ)
            (P.Q * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.Qᵀ *
              Matrix.diagonal G.σ * G.V.1ᵀ)
          simpa only [Matrix.mul_assoc] using hc
      _ = (Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace := by
          rw [G.V.2, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have hsq : (fun i ↦ G.σ i * G.σ i) = fun i ↦ G.σ i ^ 2 :=
            funext fun i ↦ (sq (G.σ i)).symm
          rw [hsq]
          calc (P.Q * Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.Qᵀ *
                Matrix.diagonal (fun i ↦ G.σ i ^ 2)).trace
              = (P.Q * (Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.Qᵀ *
                  Matrix.diagonal (fun i ↦ G.σ i ^ 2))).trace := by
                simp only [Matrix.mul_assoc]
            _ = (Matrix.diagonal (fun i ↦ Real.sin (θ i) ^ 2) * P.xi G.σ).trace := by
                rw [Matrix.trace_mul_comm P.Q]
                simp only [Matrix.mul_assoc, PrincipalAlignment.xi_def]
  conv_lhs => rw [hmk, fFull_mk]
  rw [hnorm]

end PrincipalAlignmentWeightedProj

/-! ### 3. Partially Observed Formulation and Discontinuity Example (Section 5) -/

section PartialFormulation

/-- Partially observed factored objective
$g_\Omega(X, Y) = \frac{1}{2} \|X Y^\top - M\|_\Omega^2$. -/
noncomputable def gPartial {m n r : ℕ} (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * maskedNorm Ω (X * Yᵀ - M) ^ 2

theorem gPartial_def {m n r : ℕ} (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) :
    gPartial Ω M X Y = (1 / 2 : ℝ) * maskedNorm Ω (X * Yᵀ - M) ^ 2 := rfl

theorem gPartial_nonneg {m n r : ℕ} (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) :
    0 ≤ gPartial Ω M X Y := by
  rw [gPartial_def]; positivity

theorem gPartial_mul_orthogonal {m n r : ℕ} (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin m) (Fin r) ℝ)
    (Y : Matrix (Fin n) (Fin r) ℝ) {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    gPartial Ω M (X * Q) (Y * Q) = gPartial Ω M X Y := by
  rw [gPartial_def, gPartial_def]
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
  have hprod : (X * Q) * (Y * Q)ᵀ = X * Yᵀ := by
    calc (X * Q) * (Y * Q)ᵀ
        = X * (Q * Qᵀ) * Yᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = X * Yᵀ := by rw [hQQt, Matrix.mul_one]
  rw [hprod]

/-- Partially observed Grassmannian objective
$f([X]) = \frac{1}{p} \inf_{Y \in \mathbb{R}^{n \times r}} g_\Omega(X, Y)$. -/
noncomputable def fPartial {m n r : ℕ} (p : ℝ) (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) : GrassmannQuot m r → ℝ :=
  Quotient.lift (fun X : StiefelElem m r ↦ p⁻¹ * ⨅ Y : Matrix (Fin n) (Fin r) ℝ, gPartial Ω M X.1 Y)
    (fun X Y hXY ↦ by
      rcases hXY with ⟨Q, hQ, hY⟩
      congr 1
      have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin r) ℝ).mp hQ
      have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin r) ℝ).mp hQ
      let e : Matrix (Fin n) (Fin r) ℝ ≃ Matrix (Fin n) (Fin r) ℝ :=
        { toFun := fun Z ↦ Z * Q
          invFun := fun Z ↦ Z * Qᵀ
          left_inv := fun Z ↦ by dsimp only; rw [Matrix.mul_assoc, hQQt, Matrix.mul_one]
          right_inv := fun Z ↦ by dsimp only; rw [Matrix.mul_assoc, hQtQ, Matrix.mul_one] }
      refine Equiv.iInf_congr e fun Z ↦ ?_
      dsimp only [e]
      rw [hY]
      exact gPartial_mul_orthogonal Ω M X.1 Z hQ)

@[simp, grind =]
theorem fPartial_mk {m n r : ℕ} (p : ℝ) (Ω : Set (Fin m × Fin n))
    (M : Matrix (Fin m) (Fin n) ℝ) (X : StiefelElem m r) :
    fPartial p Ω M ⟦X⟧ = p⁻¹ * ⨅ Y : Matrix (Fin n) (Fin r) ℝ, gPartial Ω M X.1 Y := rfl

theorem fPartial_univ_eq_fFull {m n r : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (q : GrassmannQuot m r) :
    fPartial 1 Set.univ M q = fFull M q := by
  refine Quotient.inductionOn q fun X ↦ ?_
  rw [fPartial_mk, inv_one, one_mul, fFull_eq_iInf_gFull M X]
  congr 1; ext Y
  rw [gPartial_def, gFull_def, maskedNorm_univ]

/-- Dai–Milenkovic–Kerman partial-observation discontinuity witness:
for $M = [0, 1, 1]^\top$, $\Omega = \{(1, 0), (2, 0)\}$, and $p = 2 / 3$,
the family $x(\varepsilon) = [\sqrt{1 - 2\varepsilon^2}, \varepsilon, \varepsilon]^\top \in
\mathrm{St}(3, 1)$ satisfies $f([x(\varepsilon)]) = 0$ for $\varepsilon \in (0, 1/\sqrt{2}]$
and $f([x(0)]) = 3 / 2$, so $f$ is discontinuous at $[e_0]$. -/
theorem example_partial_discontinuity :
    let M : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
    let Ω : Set (Fin 3 × Fin 1) := {(1, 0), (2, 0)}
    let x : ℝ → Matrix (Fin 3) (Fin 1) ℝ := fun ε ↦
      Matrix.of fun i _ ↦ if i = 0 then Real.sqrt (1 - 2 * ε ^ 2) else ε
    (∀ ε ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2),
      ∃ X : StiefelElem 3 1, X.1 = x ε ∧
        fPartial (2 / 3) Ω M ⟦X⟧ = if ε = 0 then 3 / 2 else 0) ∧
      ¬ Continuous (fPartial (r := 1) (2 / 3) Ω M) := by
  intro M Ω x
  have hstief : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2), (x ε)ᵀ * x ε = 1 := fun ε hε ↦ by
    have h2e : 2 * ε ^ 2 ≤ 1 := by
      have hsq : ε ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 :=
        (sq_le_sq₀ hε.1 (by positivity)).mpr hε.2
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hsq
      linarith
    ext i j
    fin_cases i; fin_cases j
    simp only [x, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq]
    have h01 : (1 : Fin 3) ≠ 0 := by decide
    have h02 : (2 : Fin 3) ≠ 0 := by decide
    simp only [↓reduceIte, h01, h02]
    rw [← sq, Real.sq_sqrt (by linarith)]
    ring
  have hvals : ∀ ε ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2),
      ∀ X : StiefelElem 3 1, X.1 = x ε →
        fPartial (2 / 3) Ω M ⟦X⟧ = if ε = 0 then 3 / 2 else 0 := by
    intro ε _ X hX
    rw [fPartial_mk, hX]
    have hg_eval : ∀ Y : Matrix (Fin 1) (Fin 1) ℝ,
        gPartial Ω M (x ε) Y = (ε * Y 0 0 - 1) ^ 2 := fun Y ↦ by
      rw [gPartial_def, maskedNorm_sq, maskedInner_def, Matrix.trace_fin_one, Matrix.mul_apply,
        Fin.sum_univ_three]
      have hm0 : ((0 : Fin 3), (0 : Fin 1)) ∉ Ω := by simp [Ω]
      have hm1 : ((1 : Fin 3), (0 : Fin 1)) ∈ Ω := by simp [Ω]
      have hm2 : ((2 : Fin 3), (0 : Fin 1)) ∈ Ω := by simp [Ω]
      simp only [Matrix.transpose_apply, maskMatrix_apply_of_notMem _ hm0,
        maskMatrix_apply_of_mem _ hm1, maskMatrix_apply_of_mem _ hm2,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, x, M, Matrix.of_apply]
      have h01 : (1 : Fin 3) ≠ 0 := by decide
      have h02 : (2 : Fin 3) ≠ 0 := by decide
      simp only [h01, h02, ↓reduceIte]
      ring
    by_cases hε0 : ε = 0
    · subst hε0
      simp only [↓reduceIte]
      have hconst : (fun Y : Matrix (Fin 1) (Fin 1) ℝ ↦ gPartial Ω M (x 0) Y) = fun _ ↦ 1 := by
        ext Y; rw [hg_eval]; ring
      rw [hconst, ciInf_const]
      norm_num
    · simp only [hε0, ↓reduceIte]
      have hle0 : (⨅ Y : Matrix (Fin 1) (Fin 1) ℝ, gPartial Ω M (x ε) Y) ≤ 0 := by
        let Y0 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ε⁻¹
        have hY0 : gPartial Ω M (x ε) Y0 = 0 := by
          rw [hg_eval]; simp [Y0, mul_inv_cancel₀ hε0]
        calc ⨅ Y : Matrix (Fin 1) (Fin 1) ℝ, gPartial Ω M (x ε) Y
            ≤ gPartial Ω M (x ε) Y0 :=
              ciInf_le ⟨0, Set.forall_mem_range.mpr (gPartial_nonneg Ω M (x ε))⟩ Y0
          _ = 0 := hY0
      have hge0 : 0 ≤ ⨅ Y : Matrix (Fin 1) (Fin 1) ℝ, gPartial Ω M (x ε) Y :=
        le_ciInf (gPartial_nonneg Ω M (x ε))
      rw [le_antisymm hle0 hge0, mul_zero]
  refine ⟨fun ε hε ↦ ⟨⟨x ε, hstief ε hε⟩, rfl, hvals ε hε _ rfl⟩, fun hcont ↦ ?_⟩
  let seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hmem : ∀ k : ℕ, seq k ∈ Set.Icc (0 : ℝ) (1 / Real.sqrt 2) := fun k ↦ by
    refine ⟨by positivity, ?_⟩
    have h2 : Real.sqrt 2 < (k : ℝ) + 2 := by
      have hs : Real.sqrt 2 < 2 := by
        nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr zero_lt_two) h2.le
  let Xseq : ℕ → StiefelElem 3 1 := fun k ↦ ⟨x (seq k), hstief (seq k) (hmem k)⟩
  let X0 : StiefelElem 3 1 := ⟨x 0, hstief 0 ⟨le_rfl, by positivity⟩⟩
  have hseq_lim : Filter.Tendsto seq Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((↑(k + 1) : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
    refine h1.congr fun k ↦ ?_
    simp only [seq, Nat.cast_add, Nat.cast_one]
    ring
  have hx_lim : Filter.Tendsto (fun k ↦ (Xseq k).1) Filter.atTop (nhds X0.1) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    change Filter.Tendsto (fun k ↦ x (seq k) i j) Filter.atTop (nhds (x 0 i j))
    fin_cases i <;> fin_cases j <;> dsimp only [x]
    · have h0 : Filter.Tendsto (fun k ↦ Real.sqrt (1 - 2 * seq k ^ 2)) Filter.atTop
          (nhds (Real.sqrt (1 - 2 * 0 ^ 2))) :=
        Real.continuous_sqrt.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (tendsto_const_nhds.mul (hseq_lim.pow 2)))
      simpa using h0
    · simpa using hseq_lim
    · simpa using hseq_lim
  have hX_lim : Filter.Tendsto Xseq Filter.atTop (nhds X0) :=
    tendsto_subtype_rng.mpr hx_lim
  have hq_lim : Filter.Tendsto (fun k ↦ (⟦Xseq k⟧ : GrassmannQuot 3 1)) Filter.atTop (nhds ⟦X0⟧) :=
    continuous_quotient_mk'.continuousAt.tendsto.comp hX_lim
  have hf_lim : Filter.Tendsto (fun k ↦ fPartial (2 / 3) Ω M ⟦Xseq k⟧) Filter.atTop
      (nhds (fPartial (2 / 3) Ω M ⟦X0⟧)) :=
    hcont.continuousAt.tendsto.comp hq_lim
  have hf_zero : (fun k ↦ fPartial (2 / 3) Ω M ⟦Xseq k⟧) = fun _ ↦ 0 := funext fun k ↦ by
    have hne : seq k ≠ 0 := by dsimp only [seq]; positivity
    rw [hvals (seq k) (hmem k) (Xseq k) rfl]
    simp [hne]
  have hf_0 : fPartial (2 / 3) Ω M ⟦X0⟧ = 3 / 2 := by
    rw [hvals 0 ⟨le_rfl, by positivity⟩ X0 rfl]
    simp
  rw [hf_zero, hf_0] at hf_lim
  have heq : (3 / 2 : ℝ) = 0 := tendsto_nhds_unique hf_lim tendsto_const_nhds
  norm_num at heq

end PartialFormulation

end Papers.arxiv_2102_00937
