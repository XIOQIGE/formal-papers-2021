module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_12516.Notation

/-!
# Matrix Maximization Lemmas for Robust Regularized System Identification

This module formalizes Appendix B of Mohammad Khosravi and Roy S. Smith,
*On Robustness of Kernel-Based Regularized System Identification* (`arXiv:2105.12516`).
These two lemmas establish the Cauchy–Schwarz operator bound and exact equality characterization
in terms of the Frobenius norm (`Matrix.Norms.Frobenius`), and evaluate the worst-case Euclidean
norm maximization $\max_{\|\Delta R\|_{\mathrm{F}} \le \rho} \|\Delta a + b\|$ over matrix
perturbations $\Delta$, including uniqueness of the maximizer when $a \ne 0$ and $b \ne 0$.

## Main declarations

* `Papers.arxiv_2105_12516.norm_mulVec_sq_le_norm_sq_mul_norm_sq`,
  `Papers.arxiv_2105_12516.norm_mulVec_le_norm_mul_norm`,
  `Papers.arxiv_2105_12516.norm_toEuclideanLin_sq_le_norm_sq_mul_norm_sq`,
  `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff`,
  `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero`,
  `Papers.arxiv_2105_12516.norm_toEuclideanLin_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero`:
  Frobenius norm Cauchy–Schwarz bound $\|D a\|^2 \le \|D\|_{\mathrm{F}}^2 \|a\|^2$ and repaired
  equality characterization.
* `Papers.arxiv_2105_12516.erratum_lem_Cb_le_Cfb_counterexample`: concrete counterexample in
  $m = 1, n = 1$ showing that the equality characterization requires $a \ne 0$.
* `Papers.arxiv_2105_12516.frobBall`, `Papers.arxiv_2105_12516.frobBall_def`,
  `Papers.arxiv_2105_12516.mem_frobBall_iff`,
  `Papers.arxiv_2105_12516.pertNorm`, `Papers.arxiv_2105_12516.pertNorm_def`,
  `Papers.arxiv_2105_12516.pertNorm_eq_norm_toEuclideanLin_add`:
  Frobenius ellipsoid $\{\Delta \mid \|\Delta R\|_{\mathrm{F}} \le \rho\}$ and perturbed vector
  norm $\|\Delta a + b\|$.
* `Papers.arxiv_2105_12516.pertNorm_le_of_mem_frobBall`,
  `Papers.arxiv_2105_12516.zero_mem_frobBall`,
  `Papers.arxiv_2105_12516.pertNorm_zero_left_zero`,
  `Papers.arxiv_2105_12516.optMatrixPos`, `Papers.arxiv_2105_12516.optMatrixPos_def`,
  `Papers.arxiv_2105_12516.norm_optMatrixPos_mul`,
  `Papers.arxiv_2105_12516.optMatrixPos_mem_frobBall`,
  `Papers.arxiv_2105_12516.pertNorm_optMatrixPos`,
  `Papers.arxiv_2105_12516.pertNorm_optMatrixPos_eq_add_mul`,
  `Papers.arxiv_2105_12516.eq_optMatrixPos_of_pertNorm_eq`,
  `Papers.arxiv_2105_12516.optMatrixZero`, `Papers.arxiv_2105_12516.optMatrixZero_def`,
  `Papers.arxiv_2105_12516.norm_optMatrixZero_mul`,
  `Papers.arxiv_2105_12516.optMatrixZero_mem_frobBall`,
  `Papers.arxiv_2105_12516.pertNorm_optMatrixZero`,
  `Papers.arxiv_2105_12516.pertNorm_optMatrixZero_eq_mul`,
  `Papers.arxiv_2105_12516.isGreatest_pertNorm_image_frobBall`,
  `Papers.arxiv_2105_12516.sSup_pertNorm_image_frobBall`,
  `Papers.arxiv_2105_12516.sSup_pertNorm_image_frobBall_eq_add_mul`,
  `Papers.arxiv_2105_12516.isGreatest_norm_toEuclideanLin_add_image_frobBall`,
  `Papers.arxiv_2105_12516.sSup_norm_toEuclideanLin_add_image_frobBall`:
  upper bound, explicit maximizing matrices across all three cases ($a = 0$,
  $a \ne 0 \land b \ne 0$, and $a \ne 0 \land b = 0$), uniqueness of the maximizer for
  $a \ne 0 \land b \ne 0$, exact attainment (`IsGreatest`), and `sSup` equal to
  $\|b\| + \|\rho R^{-1} a\| = \|b\| + \rho \|R^{-1} a\|$.
* `Papers.arxiv_2105_12516.nonvacuity_inner_problem_two_by_two`: concrete $2 \times 2$ witness
  showing nonemptiness of the Frobenius ball and exact attainment strictly above $\|b\|$.

## Source correspondence

* `appendixB.tex`:
  * Lemma `\label{lem:Cb_le_Cfb}` (lines 1–21, Eq. `\label{eqn:lemma_app_1_1}`):
    `Papers.arxiv_2105_12516.norm_mulVec_sq_le_norm_sq_mul_norm_sq`,
    `Papers.arxiv_2105_12516.norm_mulVec_le_norm_mul_norm`,
    `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero`,
    `Papers.arxiv_2105_12516.norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff`.
  * Lemma `\label{lem:inner_problem_robust}` (lines 23–107, Eqs. `\label{eqn:lemma_app_2_1}`,
    `\label{eqn:lemma_app_2_4}`–`\label{eqn:lemma_app_2_2b_proof}`):
    `Papers.arxiv_2105_12516.frobBall`, `Papers.arxiv_2105_12516.pertNorm`,
    `Papers.arxiv_2105_12516.pertNorm_le_of_mem_frobBall`,
    `Papers.arxiv_2105_12516.optMatrixPos`,
    `Papers.arxiv_2105_12516.eq_optMatrixPos_of_pertNorm_eq`,
    `Papers.arxiv_2105_12516.optMatrixZero`,
    `Papers.arxiv_2105_12516.isGreatest_pertNorm_image_frobBall`,
    `Papers.arxiv_2105_12516.sSup_pertNorm_image_frobBall`.

## Formalization Notes

* `appendixB.tex:1-3` (and proof line 20), Lemma `\label{lem:Cb_le_Cfb}`: the equality
  characterization states "there exists vector $c \in \mathbb{R}^n$ such that $D = c a^\top$"
  without assuming $a \ne 0$. First, $D \in \mathbb{R}^{m \times n}$ and $a \in \mathbb{R}^n$
  require $c \in \mathbb{R}^m$ rather than $\mathbb{R}^n$ (as later written at line 57).
  Second, when $a = 0$, the norm equality $0 = 0$ holds for every matrix $D$, whereas
  $D = c a^\top = 0$ fails for any nonzero $D$ (see
  `Papers.arxiv_2105_12516.erratum_lem_Cb_le_Cfb_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace Matrix.Norms.Frobenius

section CauchySchwarzMatrix

private noncomputable def rowVec {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (D i)

private lemma rowVec_apply {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec D i j = D i j :=
  rfl

private lemma inner_rowVec_eq_mulVec {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪a, rowVec D i⟫_ℝ = (D *ᵥ a.ofLp) i := by
  simp [PiLp.inner_apply, rowVec_apply, Matrix.mulVec, dotProduct]

private lemma norm_sq_rowVec {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    ‖rowVec D i‖ ^ 2 = ∑ j : Fin n, D i j ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, rowVec_apply]

private lemma norm_mulVec_sq_eq_sum_inner_sq {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (D *ᵥ a.ofLp)‖ ^ 2 =
      ∑ i : Fin m, ⟪a, rowVec D i⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (D *ᵥ a.ofLp) i ^ 2 = ⟪a, rowVec D i⟫_ℝ ^ 2
  rw [← inner_rowVec_eq_mulVec D a i]

private lemma norm_sq_mul_norm_sq_eq_sum {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖D‖ ^ 2 * ‖a‖ ^ 2 = ∑ i : Fin m, (‖a‖ * ‖rowVec D i‖) ^ 2 := by
  rw [frobeniusNorm_sq_eq_sum_sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← norm_sq_rowVec D i]
  ring

private lemma inner_rowVec_sq_le {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ⟪a, rowVec D i⟫_ℝ ^ 2 ≤ (‖a‖ * ‖rowVec D i‖) ^ 2 := by
  rw [← sq_abs ⟪a, rowVec D i⟫_ℝ]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a (rowVec D i)) 2

/-- **Cauchy–Schwarz Frobenius bound** (Lemma `\label{lem:Cb_le_Cfb}`):
for any `a : EuclideanSpace ℝ (Fin n)` and `D : Matrix (Fin m) (Fin n) ℝ`,
`‖D a‖^2 ≤ ‖D‖_F^2 * ‖a‖^2`. -/
theorem norm_mulVec_sq_le_norm_sq_mul_norm_sq {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (D *ᵥ a.ofLp)‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_mulVec_sq_eq_sum_inner_sq, norm_sq_mul_norm_sq_eq_sum]
  exact Finset.sum_le_sum fun i _ ↦ inner_rowVec_sq_le D a i

/-- Unsquared Frobenius Cauchy–Schwarz bound: `‖D a‖ ≤ ‖D‖_F * ‖a‖`. -/
theorem norm_mulVec_le_norm_mul_norm {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (D *ᵥ a.ofLp)‖ ≤ ‖D‖ * ‖a‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg D) (norm_nonneg a)), mul_pow]
  exact norm_mulVec_sq_le_norm_sq_mul_norm_sq D a

/-- `Matrix.toEuclideanLin` form of the Frobenius Cauchy–Schwarz bound. -/
theorem norm_toEuclideanLin_sq_le_norm_sq_mul_norm_sq {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖D.toEuclideanLin a‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖a‖ ^ 2 :=
  norm_mulVec_sq_le_norm_sq_mul_norm_sq D a

/-- Unconditional equality characterization for the Frobenius Cauchy–Schwarz bound:
equality holds iff `a = 0` or `D = Matrix.vecMulVec c a.ofLp` for some `c : Fin m → ℝ`. -/
theorem norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) (a : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (D *ᵥ a.ofLp)‖ ^ 2 = ‖D‖ ^ 2 * ‖a‖ ^ 2 ↔
      a = 0 ∨ ∃ c : Fin m → ℝ, D = Matrix.vecMulVec c a.ofLp := by
  rw [norm_mulVec_sq_eq_sum_inner_sq, norm_sq_mul_norm_sq_eq_sum]
  rw [Finset.sum_eq_sum_iff_of_le fun i _ ↦ inner_rowVec_sq_le D a i]
  have hrow :
      (∀ i ∈ (Finset.univ : Finset (Fin m)),
        ⟪a, rowVec D i⟫_ℝ ^ 2 = (‖a‖ * ‖rowVec D i‖) ^ 2) ↔
      (∀ i : Fin m, a = 0 ∨ ∃ r : ℝ, rowVec D i = r • a) := by
    refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
    · have hi := h i (Finset.mem_univ i)
      rw [← sq_abs ⟪a, rowVec D i⟫_ℝ,
        sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← Real.norm_eq_abs] at hi
      exact ((norm_inner_eq_norm_tfae ℝ a (rowVec D i)).out 1 3).1 hi
    · have hi := ((norm_inner_eq_norm_tfae ℝ a (rowVec D i)).out 1 3).2 (h i)
      rw [← sq_abs ⟪a, rowVec D i⟫_ℝ,
        sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        ← Real.norm_eq_abs]
      exact hi
  rw [hrow]
  by_cases ha : a = 0
  · simp [ha]
  · simp only [ha, false_or]
    constructor
    · intro h
      refine ⟨fun i ↦ Classical.choose (h i), ?_⟩
      ext i j
      have hi := Classical.choose_spec (h i)
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) hi
      simpa [rowVec_apply, Matrix.vecMulVec_apply] using hj
    · rintro ⟨c, rfl⟩ i
      refine ⟨c i, ?_⟩
      ext j
      simp [rowVec_apply, Matrix.vecMulVec_apply]

/-- Repaired equality characterization for `\label{lem:Cb_le_Cfb}` when `a ≠ 0`:
equality `‖D a‖^2 = ‖D‖_F^2 * ‖a‖^2` holds iff `∃ c : Fin m → ℝ, D = Matrix.vecMulVec c a.ofLp`.
This repairs both the dimension `Fin m → ℝ` (written `ℝ^n` in the source) and the missing
`a ≠ 0` hypothesis. -/
theorem norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (D *ᵥ a.ofLp)‖ ^ 2 = ‖D‖ ^ 2 * ‖a‖ ^ 2 ↔
      ∃ c : Fin m → ℝ, D = Matrix.vecMulVec c a.ofLp := by
  rw [norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff D a, or_iff_right ha]

/-- `Matrix.toEuclideanLin` form of the repaired equality characterization when `a ≠ 0`. -/
theorem norm_toEuclideanLin_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero {m n : ℕ}
    (D : Matrix (Fin m) (Fin n) ℝ) {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) :
    ‖D.toEuclideanLin a‖ ^ 2 = ‖D‖ ^ 2 * ‖a‖ ^ 2 ↔
      ∃ c : Fin m → ℝ, D = Matrix.vecMulVec c a.ofLp :=
  norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero D ha

/-- Concrete counterexample showing that the equality characterization of `\label{lem:Cb_le_Cfb}`
fails without `a ≠ 0`: in positive dimensions `m = 1, n = 1`, taking `a = 0` and `D = 1` gives
norm equality `0 = 0`, yet `D` is not of the form `c * aᵀ`. -/
theorem erratum_lem_Cb_le_Cfb_counterexample :
    let a : EuclideanSpace ℝ (Fin 1) := 0
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (D *ᵥ a.ofLp)‖ ^ 2 = ‖D‖ ^ 2 * ‖a‖ ^ 2 ∧
      ¬ ∃ c : EuclideanSpace ℝ (Fin 1), D = Matrix.vecMulVec c.ofLp a.ofLp := by
  refine ⟨by simp, ?_⟩
  rintro ⟨c, hc⟩
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hc
  simp [Matrix.vecMulVec_apply] at h00

end CauchySchwarzMatrix

section MatrixMaximization

/-- The weighted Frobenius ball `{Δ : Matrix (Fin m) (Fin n) ℝ | ‖Δ * R‖ ≤ ρ}`. -/
def frobBall {m n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    Set (Matrix (Fin m) (Fin n) ℝ) :=
  {Δ | ‖Δ * R‖ ≤ ρ}

theorem frobBall_def {m n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) :
    frobBall (m := m) R ρ = {Δ | ‖Δ * R‖ ≤ ρ} :=
  rfl

@[simp, grind =]
theorem mem_frobBall_iff {m n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (Δ : Matrix (Fin m) (Fin n) ℝ) :
    Δ ∈ frobBall R ρ ↔ ‖Δ * R‖ ≤ ρ :=
  Iff.rfl

/-- Objective `‖Δ a + b‖` of the inner robust maximization problem. -/
noncomputable def pertNorm {m n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (Δ : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Δ *ᵥ a.ofLp) + b‖

theorem pertNorm_def {m n : ℕ} (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    (Δ : Matrix (Fin m) (Fin n) ℝ) :
    pertNorm a b Δ = ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Δ *ᵥ a.ofLp) + b‖ :=
  rfl

/-- `pertNorm a b Δ` equals `‖Δ.toEuclideanLin a + b‖`. -/
theorem pertNorm_eq_norm_toEuclideanLin_add {m n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (Δ : Matrix (Fin m) (Fin n) ℝ) :
    pertNorm a b Δ = ‖Δ.toEuclideanLin a + b‖ :=
  rfl

private lemma norm_smul_inv_mulVec {n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (R : Matrix (Fin n) (Fin n) ℝ)
    (a : EuclideanSpace ℝ (Fin n)) :
    ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ =
      ρ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)‖ := by
  rw [Matrix.smul_mulVec, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]

private lemma rInvA_ne_zero {n : ℕ} {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp) ≠ 0 := by
  intro hz
  have h1 : R⁻¹ *ᵥ a.ofLp = 0 := by
    have h2 := congrArg (EuclideanSpace.equiv (Fin n) ℝ) hz
    simpa using h2
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have ha0 : a.ofLp = 0 := by
    calc a.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a.ofLp := (Matrix.one_mulVec a.ofLp).symm
      _ = (R * R⁻¹) *ᵥ a.ofLp := by rw [Matrix.mul_nonsing_inv R hdet]
      _ = R *ᵥ (R⁻¹ *ᵥ a.ofLp) := (Matrix.mulVec_mulVec a.ofLp R R⁻¹).symm
      _ = 0 := by rw [h1, Matrix.mulVec_zero]
  exact ha (by ext i; exact congrFun ha0 i)

/-- **Upper bound** in `\label{lem:inner_problem_robust}`: for any invertible `R` and any
`Δ ∈ frobBall R ρ`, `‖Δ a + b‖ ≤ ‖b‖ + ‖(ρ • R⁻¹) a‖`. -/
theorem pertNorm_le_of_mem_frobBall {m n : ℕ} {ρ : ℝ} {a : EuclideanSpace ℝ (Fin n)}
    {b : EuclideanSpace ℝ (Fin m)} {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R)
    {Δ : Matrix (Fin m) (Fin n) ℝ} (hΔ : Δ ∈ frobBall R ρ) :
    pertNorm a b Δ ≤ ‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ := by
  have hρ : 0 ≤ ρ := (norm_nonneg (Δ * R)).trans (mem_frobBall_iff R ρ Δ |>.mp hΔ)
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  let rInvA : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  have hmul : Δ *ᵥ a.ofLp = (Δ * R) *ᵥ rInvA.ofLp := by
    change Δ *ᵥ a.ofLp = (Δ * R) *ᵥ (R⁻¹ *ᵥ a.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
  calc pertNorm a b Δ
      = ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Δ *ᵥ a.ofLp) + b‖ := rfl
    _ ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (Δ *ᵥ a.ofLp)‖ + ‖b‖ := norm_add_le _ _
    _ = ‖b‖ + ‖(EuclideanSpace.equiv (Fin m) ℝ).symm ((Δ * R) *ᵥ rInvA.ofLp)‖ := by
        rw [add_comm, hmul]
    _ ≤ ‖b‖ + ‖Δ * R‖ * ‖rInvA‖ :=
        add_le_add_right (norm_mulVec_le_norm_mul_norm (Δ * R) rInvA) ‖b‖
    _ ≤ ‖b‖ + ρ * ‖rInvA‖ :=
        add_le_add_right (mul_le_mul_of_nonneg_right (mem_frobBall_iff R ρ Δ |>.mp hΔ)
          (norm_nonneg rInvA)) ‖b‖
    _ = ‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ := by
        rw [norm_smul_inv_mulVec hρ R a]

/-- `0 ∈ frobBall R ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_frobBall {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ) (R : Matrix (Fin n) (Fin n) ℝ) :
    (0 : Matrix (Fin m) (Fin n) ℝ) ∈ frobBall R ρ := by
  simpa [mem_frobBall_iff] using hρ

/-- At `a = 0` and `Δ = 0`, `pertNorm 0 b 0 = ‖b‖`. -/
theorem pertNorm_zero_left_zero {m n : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    pertNorm (0 : EuclideanSpace ℝ (Fin n)) b (0 : Matrix (Fin m) (Fin n) ℝ) = ‖b‖ := by
  simp [pertNorm_def]

/-- Explicit maximizer `Δ* = (ρ / (‖b‖ * ‖R⁻¹ a‖)) • (b (R⁻¹ a)ᵀ) * R⁻¹` for `a ≠ 0` and
`b ≠ 0` (Eq. `\label{eqn:lemma_app_2_2_proof}`). -/
noncomputable def optMatrixPos {m n : ℕ} (ρ : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (R : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  (ρ / (‖b‖ * ‖rInvA‖)) • Matrix.vecMulVec b.ofLp rInvA.ofLp * R⁻¹

theorem optMatrixPos_def {m n : ℕ} (ρ : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin m)) (R : Matrix (Fin n) (Fin n) ℝ) :
    optMatrixPos ρ a b R =
      let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
      (ρ / (‖b‖ * ‖rInvA‖)) • Matrix.vecMulVec b.ofLp rInvA.ofLp * R⁻¹ :=
  rfl

/-- For `a ≠ 0`, `b ≠ 0`, `0 ≤ ρ`, and invertible `R`, the scaled Frobenius norm of `optMatrixPos`
equals `ρ`. -/
theorem norm_optMatrixPos_mul {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    ‖optMatrixPos ρ a b R * R‖ = ρ := by
  let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  have hrInvA : rInvA ≠ 0 := rInvA_ne_zero ha hR
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hnr : ‖rInvA‖ ≠ 0 := norm_ne_zero_iff.mpr hrInvA
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmul : optMatrixPos ρ a b R * R =
      (ρ / (‖b‖ * ‖rInvA‖)) • Matrix.vecMulVec b.ofLp rInvA.ofLp := by
    rw [optMatrixPos_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
  rw [hmul, norm_smul, frobeniusNorm_vecMulVec, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ (mul_nonneg (norm_nonneg b) (norm_nonneg rInvA)))]
  exact div_mul_cancel₀ ρ (mul_ne_zero hnb hnr)

/-- `optMatrixPos ρ a b R ∈ frobBall R ρ` when `0 ≤ ρ`, `a ≠ 0`, `b ≠ 0`, and `IsUnit R`. -/
theorem optMatrixPos_mem_frobBall {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    optMatrixPos ρ a b R ∈ frobBall R ρ := by
  rw [mem_frobBall_iff, norm_optMatrixPos_mul hρ ha hb hR]

/-- Attainment in the `a ≠ 0 ∧ b ≠ 0` case:
`pertNorm a b (optMatrixPos ρ a b R) = ‖b‖ + ‖(ρ • R⁻¹) a‖`. -/
theorem pertNorm_optMatrixPos {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    pertNorm a b (optMatrixPos ρ a b R) =
      ‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ := by
  let rInvA : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  have hrInvA : rInvA ≠ 0 := rInvA_ne_zero ha hR
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hnr : ‖rInvA‖ ≠ 0 := norm_ne_zero_iff.mpr hrInvA
  have hdot : rInvA.ofLp ⬝ᵥ rInvA.ofLp = ‖rInvA‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hmulVec : optMatrixPos ρ a b R *ᵥ a.ofLp = ((ρ * ‖rInvA‖ / ‖b‖)) • b.ofLp := by
    rw [optMatrixPos_def, ← Matrix.mulVec_mulVec]
    change ((ρ / (‖b‖ * ‖rInvA‖)) • Matrix.vecMulVec b.ofLp rInvA.ofLp) *ᵥ rInvA.ofLp = _
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hdot]
    congr 1
    field_simp
  have hvec : (EuclideanSpace.equiv (Fin m) ℝ).symm (optMatrixPos ρ a b R *ᵥ a.ofLp) + b =
      (ρ * ‖rInvA‖ / ‖b‖ + 1) • b := by
    rw [hmulVec, map_smul, add_smul, one_smul]
    rfl
  rw [pertNorm_def, hvec, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (div_nonneg (mul_nonneg hρ (norm_nonneg rInvA)) (norm_nonneg b))
      zero_le_one)]
  rw [norm_smul_inv_mulVec hρ R a]
  field_simp
  ring

/-- Explicit `‖b‖ + ρ * ‖R⁻¹ a‖` form of `pertNorm_optMatrixPos`. -/
theorem pertNorm_optMatrixPos_eq_add_mul {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    pertNorm a b (optMatrixPos ρ a b R) =
      ‖b‖ + ρ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)‖ := by
  rw [pertNorm_optMatrixPos hρ ha hb hR, norm_smul_inv_mulVec hρ R a]

/-- **Uniqueness of the maximizer** in `\label{lem:inner_problem_robust}`
(`appendixB.tex:82-86`, Eq. `\label{eqn:lemma_app_2_2_proof}`): when `0 < ρ`, `a ≠ 0`, `b ≠ 0`,
and `R` is invertible, any `Δ ∈ frobBall R ρ` attaining the maximum value
`‖b‖ + ‖(ρ • R⁻¹) a‖` must equal `optMatrixPos ρ a b R`. -/
theorem eq_optMatrixPos_of_pertNorm_eq {m n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {b : EuclideanSpace ℝ (Fin m)} (hb : b ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) {Δ : Matrix (Fin m) (Fin n) ℝ}
    (hΔ : Δ ∈ frobBall R ρ)
    (heq : pertNorm a b Δ = ‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖) :
    Δ = optMatrixPos ρ a b R := by
  let rInvA : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  let v : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm (Δ *ᵥ a.ofLp)
  have hrInvA : rInvA ≠ 0 := rInvA_ne_zero ha hR
  have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hnr : 0 < ‖rInvA‖ := norm_pos_iff.mpr hrInvA
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmul : Δ *ᵥ a.ofLp = (Δ * R) *ᵥ rInvA.ofLp := by
    change Δ *ᵥ a.ofLp = (Δ * R) *ᵥ (R⁻¹ *ᵥ a.ofLp)
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
  have h1 : ‖v + b‖ ≤ ‖v‖ + ‖b‖ := norm_add_le v b
  have h2 : ‖v‖ ≤ ‖Δ * R‖ * ‖rInvA‖ := by
    simpa only [v, hmul] using norm_mulVec_le_norm_mul_norm (Δ * R) rInvA
  have h3 : ‖Δ * R‖ * ‖rInvA‖ ≤ ρ * ‖rInvA‖ :=
    mul_le_mul_of_nonneg_right (mem_frobBall_iff R ρ Δ |>.mp hΔ) (norm_nonneg rInvA)
  have heq' : ‖v + b‖ = ‖b‖ + ρ * ‖rInvA‖ := by
    simpa only [pertNorm_def, v, norm_smul_inv_mulVec hρ.le R a] using heq
  have htri : ‖v + b‖ = ‖v‖ + ‖b‖ := by linarith
  have hcs_norm : ‖v‖ = ‖Δ * R‖ * ‖rInvA‖ := by linarith
  have hv_norm : ‖v‖ = ρ * ‖rInvA‖ := by linarith
  have hcs_sq :
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm ((Δ * R) *ᵥ rInvA.ofLp)‖ ^ 2 =
        ‖Δ * R‖ ^ 2 * ‖rInvA‖ ^ 2 := by
    have hv_eq_mul : v = (EuclideanSpace.equiv (Fin m) ℝ).symm ((Δ * R) *ᵥ rInvA.ofLp) := by
      simp only [v, hmul]
    rw [← hv_eq_mul, hcs_norm, mul_pow]
  obtain ⟨c, hΔR⟩ :=
    (norm_mulVec_sq_eq_norm_sq_mul_norm_sq_iff_of_ne_zero (Δ * R) hrInvA).mp hcs_sq
  let cVec : EuclideanSpace ℝ (Fin m) := (EuclideanSpace.equiv (Fin m) ℝ).symm c
  have hdot : rInvA.ofLp ⬝ᵥ rInvA.ofLp = ‖rInvA‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hv_eq : v = (‖rInvA‖ ^ 2) • cVec := by
    apply (EuclideanSpace.equiv (Fin m) ℝ).injective
    change Δ *ᵥ a.ofLp = (‖rInvA‖ ^ 2) • cVec.ofLp
    rw [hmul, hΔR, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hdot]
    rfl
  have hinner : ⟪v, b⟫_ℝ = ‖v‖ * ‖b‖ := by
    have hsq : ‖v + b‖ ^ 2 = (‖v‖ + ‖b‖) ^ 2 := by rw [htri]
    rw [norm_add_sq_real v b] at hsq
    linarith
  have hdiff_sq : ‖‖b‖ • v - ‖v‖ • b‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg b), abs_of_nonneg (norm_nonneg v),
      inner_smul_left, inner_smul_right, hinner]
    simp only [conj_trivial]
    ring
  have hcol : ‖b‖ • v = ‖v‖ • b :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  have hcVec : cVec = (ρ / (‖b‖ * ‖rInvA‖)) • b := by
    have hscale : (‖b‖ * ‖rInvA‖ ^ 2) • cVec = (ρ * ‖rInvA‖) • b := by
      rw [mul_smul, ← hv_eq, hcol, hv_norm]
    have hne : ‖b‖ * ‖rInvA‖ ^ 2 ≠ 0 := by positivity
    calc cVec = ((‖b‖ * ‖rInvA‖ ^ 2)⁻¹ * (‖b‖ * ‖rInvA‖ ^ 2)) • cVec := by
          rw [inv_mul_cancel₀ hne, one_smul]
      _ = (‖b‖ * ‖rInvA‖ ^ 2)⁻¹ • ((‖b‖ * ‖rInvA‖ ^ 2) • cVec) := by rw [mul_smul]
      _ = (‖b‖ * ‖rInvA‖ ^ 2)⁻¹ • ((ρ * ‖rInvA‖) • b) := by rw [hscale]
      _ = ((‖b‖ * ‖rInvA‖ ^ 2)⁻¹ * (ρ * ‖rInvA‖)) • b := by rw [smul_smul]
      _ = (ρ / (‖b‖ * ‖rInvA‖)) • b := by
          congr 1
          have hnb' : ‖b‖ ≠ 0 := hnb.ne'
          have hnr' : ‖rInvA‖ ≠ 0 := hnr.ne'
          field_simp
  have hΔR_eq :
      Δ * R = (ρ / (‖b‖ * ‖rInvA‖)) • Matrix.vecMulVec b.ofLp rInvA.ofLp := by
    rw [hΔR]
    ext i j
    have hci : c i = (ρ / (‖b‖ * ‖rInvA‖)) * b.ofLp i := by
      have hi := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u i) hcVec
      simpa [cVec] using hi
    simp [Matrix.vecMulVec_apply, hci, mul_assoc]
  calc Δ = Δ * 1 := (Matrix.mul_one Δ).symm
    _ = Δ * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv R hdet]
    _ = (Δ * R) * R⁻¹ := (Matrix.mul_assoc Δ R R⁻¹).symm
    _ = optMatrixPos ρ a b R := by rw [hΔR_eq, optMatrixPos_def]

/-- Explicit maximizer `Δ* = (ρ / ‖R⁻¹ a‖) • (u (R⁻¹ a)ᵀ) * R⁻¹` for `a ≠ 0` and `b = 0`
(Eq. `\label{eqn:lemma_app_2_2b_proof}`), with unit coordinate vector `u = e_0` in `ℝ^m`. -/
noncomputable def optMatrixZero {m n : ℕ} (hm : 0 < m) (ρ : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let u : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ)
  let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  (ρ / ‖rInvA‖) • Matrix.vecMulVec u.ofLp rInvA.ofLp * R⁻¹

theorem optMatrixZero_def {m n : ℕ} (hm : 0 < m) (ρ : ℝ) (a : EuclideanSpace ℝ (Fin n))
    (R : Matrix (Fin n) (Fin n) ℝ) :
    optMatrixZero hm ρ a R =
      let u : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ)
      let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
      (ρ / ‖rInvA‖) • Matrix.vecMulVec u.ofLp rInvA.ofLp * R⁻¹ :=
  rfl

/-- For `0 < m`, `a ≠ 0`, `0 ≤ ρ`, and invertible `R`, the scaled Frobenius norm of
`optMatrixZero` equals `ρ`. -/
theorem norm_optMatrixZero_mul {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    ‖optMatrixZero hm ρ a R * R‖ = ρ := by
  let u : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ)
  let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hrInvA : rInvA ≠ 0 := rInvA_ne_zero ha hR
  have hnr : ‖rInvA‖ ≠ 0 := norm_ne_zero_iff.mpr hrInvA
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  have hmul : optMatrixZero hm ρ a R * R =
      (ρ / ‖rInvA‖) • Matrix.vecMulVec u.ofLp rInvA.ofLp := by
    rw [optMatrixZero_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul R hdet, Matrix.mul_one]
  rw [hmul, norm_smul, frobeniusNorm_vecMulVec, hu, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hρ (norm_nonneg rInvA))]
  exact div_mul_cancel₀ ρ hnr

/-- `optMatrixZero hm ρ a R ∈ frobBall R ρ` when `0 < m`, `0 ≤ ρ`, `a ≠ 0`, and `IsUnit R`. -/
theorem optMatrixZero_mem_frobBall {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    optMatrixZero hm ρ a R ∈ frobBall R ρ := by
  rw [mem_frobBall_iff, norm_optMatrixZero_mul hm hρ ha hR]

/-- Attainment in the `a ≠ 0 ∧ b = 0` case:
`pertNorm a 0 (optMatrixZero hm ρ a R) = ‖(ρ • R⁻¹) a‖`. -/
theorem pertNorm_optMatrixZero {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    pertNorm a (0 : EuclideanSpace ℝ (Fin m)) (optMatrixZero hm ρ a R) =
      ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ := by
  let u : EuclideanSpace ℝ (Fin m) := PiLp.single 2 ⟨0, hm⟩ (1 : ℝ)
  let rInvA := (EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)
  have hu : ‖u‖ = 1 := by simp [u, PiLp.norm_single]
  have hrInvA : rInvA ≠ 0 := rInvA_ne_zero ha hR
  have hnr : ‖rInvA‖ ≠ 0 := norm_ne_zero_iff.mpr hrInvA
  have hdot : rInvA.ofLp ⬝ᵥ rInvA.ofLp = ‖rInvA‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have hmulVec : optMatrixZero hm ρ a R *ᵥ a.ofLp = (ρ * ‖rInvA‖) • u.ofLp := by
    rw [optMatrixZero_def, ← Matrix.mulVec_mulVec]
    change ((ρ / ‖rInvA‖) • Matrix.vecMulVec u.ofLp rInvA.ofLp) *ᵥ rInvA.ofLp = _
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul, hdot]
    congr 1
    field_simp
  rw [pertNorm_def, add_zero, hmulVec, map_smul]
  change ‖(ρ * ‖rInvA‖) • u‖ = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hρ (norm_nonneg rInvA)), hu, mul_one,
    norm_smul_inv_mulVec hρ R a]

/-- Explicit `ρ * ‖R⁻¹ a‖` form of `pertNorm_optMatrixZero`. -/
theorem pertNorm_optMatrixZero_eq_mul {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ≠ 0) {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    pertNorm a (0 : EuclideanSpace ℝ (Fin m)) (optMatrixZero hm ρ a R) =
      ρ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)‖ := by
  rw [pertNorm_optMatrixZero hm hρ ha hR, norm_smul_inv_mulVec hρ R a]

/-- **Exact attainment (`IsGreatest`)** for `\label{lem:inner_problem_robust}`:
when `0 < m`, `0 < ρ`, and `R` is invertible, the image `pertNorm a b '' frobBall R ρ` has
greatest element `‖b‖ + ‖(ρ • R⁻¹) a‖`. -/
theorem isGreatest_pertNorm_image_frobBall {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    IsGreatest (pertNorm a b '' frobBall R ρ)
      (‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖) := by
  refine ⟨?_, ?_⟩
  · by_cases ha : a = 0
    · subst ha
      refine ⟨0, zero_mem_frobBall hρ.le R, ?_⟩
      simp [pertNorm_zero_left_zero]
    · by_cases hb : b = 0
      · subst hb
        refine ⟨optMatrixZero hm ρ a R, optMatrixZero_mem_frobBall hm hρ.le ha hR, ?_⟩
        rw [pertNorm_optMatrixZero hm hρ.le ha hR, norm_zero, zero_add]
      · exact ⟨optMatrixPos ρ a b R, optMatrixPos_mem_frobBall hρ.le ha hb hR,
          pertNorm_optMatrixPos hρ.le ha hb hR⟩
  · rintro _ ⟨Δ, hΔ, rfl⟩
    exact pertNorm_le_of_mem_frobBall hR hΔ

/-- **Exact supremum** for `\label{lem:inner_problem_robust}`:
`sSup (pertNorm a b '' frobBall R ρ) = ‖b‖ + ‖(ρ • R⁻¹) a‖`. -/
theorem sSup_pertNorm_image_frobBall {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    sSup (pertNorm a b '' frobBall R ρ) =
      ‖b‖ + ‖(EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp)‖ :=
  (isGreatest_pertNorm_image_frobBall hm hρ a b hR).csSup_eq

/-- Explicit scalar-factored form of `\label{lem:inner_problem_robust}`:
`sSup (pertNorm a b '' frobBall R ρ) = ‖b‖ + ρ * ‖R⁻¹ a‖`. -/
theorem sSup_pertNorm_image_frobBall_eq_add_mul {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    sSup (pertNorm a b '' frobBall R ρ) =
      ‖b‖ + ρ * ‖(EuclideanSpace.equiv (Fin n) ℝ).symm (R⁻¹ *ᵥ a.ofLp)‖ := by
  rw [sSup_pertNorm_image_frobBall hm hρ a b hR, norm_smul_inv_mulVec hρ.le R a]

/-- `Matrix.toEuclideanLin` version of `isGreatest_pertNorm_image_frobBall`. -/
theorem isGreatest_norm_toEuclideanLin_add_image_frobBall {m n : ℕ} (hm : 0 < m) {ρ : ℝ}
    (hρ : 0 < ρ) (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    IsGreatest ((fun Δ : Matrix (Fin m) (Fin n) ℝ ↦ ‖Δ.toEuclideanLin a + b‖) '' frobBall R ρ)
      (‖b‖ + ‖(ρ • R⁻¹).toEuclideanLin a‖) := by
  have hfun : (fun Δ : Matrix (Fin m) (Fin n) ℝ ↦ ‖Δ.toEuclideanLin a + b‖) = pertNorm a b := by
    ext Δ
    exact (pertNorm_eq_norm_toEuclideanLin_add a b Δ).symm
  have hRinv : (Matrix.toEuclideanLin (ρ • R⁻¹)) a =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ((ρ • R⁻¹) *ᵥ a.ofLp) :=
    rfl
  rw [hfun, hRinv]
  exact isGreatest_pertNorm_image_frobBall hm hρ a b hR

/-- `Matrix.toEuclideanLin` version of `sSup_pertNorm_image_frobBall`. -/
theorem sSup_norm_toEuclideanLin_add_image_frobBall {m n : ℕ} (hm : 0 < m) {ρ : ℝ} (hρ : 0 < ρ)
    (a : EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin m))
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : IsUnit R) :
    sSup ((fun Δ : Matrix (Fin m) (Fin n) ℝ ↦ ‖Δ.toEuclideanLin a + b‖) '' frobBall R ρ) =
      ‖b‖ + ‖(ρ • R⁻¹).toEuclideanLin a‖ :=
  (isGreatest_norm_toEuclideanLin_add_image_frobBall hm hρ a b hR).csSup_eq

end MatrixMaximization

section NonVacuity

/-- Concrete `2 × 2` non-vacuity witness for `\label{lem:inner_problem_robust}`:
with `R = [[2, 1], [0, 1]]`, `a = (1, 0)`, `b = (3, 4)`, and `ρ = 2`, the Frobenius ball
`frobBall R 2` is nonempty, `Δ* = optMatrixPos 2 a b R` lies in `frobBall R 2`, and `Δ*`
attains the exact supremum `6`, strictly above `‖b‖ = 5`. -/
theorem nonvacuity_inner_problem_two_by_two :
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 2
      | 0, 1 => 1
      | 1, 0 => 0
      | 1, 1 => 1
    let a : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 4]
    IsUnit R ∧
      (frobBall (m := 2) R 2).Nonempty ∧
      optMatrixPos 2 a b R ∈ frobBall R 2 ∧
      pertNorm a b (optMatrixPos 2 a b R) = sSup (pertNorm a b '' frobBall R 2) ∧
      ‖b‖ < pertNorm a b (optMatrixPos 2 a b R) ∧
      pertNorm a b (optMatrixPos 2 a b R) = 6 := by
  intro R a b
  have hR : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    refine Ne.isUnit ?_
    norm_num [R]
  have hbNorm : ‖b‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two]
    norm_num [b]
  have ha : a ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [a] at h0
  have hb : b ≠ 0 := by
    intro h
    have h0 := hbNorm
    simp [h] at h0
  have hrInv : R⁻¹ *ᵥ a.ofLp = ![1 / 2, 0] := by
    have hmul : R *ᵥ ![1 / 2, 0] = a.ofLp := by
      ext i
      fin_cases i <;> norm_num [R, a, Matrix.mulVec, dotProduct]
    have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
    calc R⁻¹ *ᵥ a.ofLp
        = R⁻¹ *ᵥ (R *ᵥ ![1 / 2, 0]) := by rw [hmul]
      _ = (R⁻¹ * R) *ᵥ ![1 / 2, 0] := Matrix.mulVec_mulVec _ _ _
      _ = ![1 / 2, 0] := by rw [Matrix.nonsing_inv_mul R hdet, Matrix.one_mulVec]
  have hrInvNorm : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (R⁻¹ *ᵥ a.ofLp)‖ = 1 / 2 := by
    rw [hrInv, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    norm_num
  have hmem : optMatrixPos 2 a b R ∈ frobBall R 2 :=
    optMatrixPos_mem_frobBall (by norm_num) ha hb hR
  have hval : pertNorm a b (optMatrixPos 2 a b R) = 6 := by
    rw [pertNorm_optMatrixPos (by norm_num) ha hb hR,
      norm_smul_inv_mulVec (by norm_num) R a, hbNorm, hrInvNorm]
    norm_num
  have hsup : sSup (pertNorm a b '' frobBall R 2) = 6 := by
    rw [sSup_pertNorm_image_frobBall (by norm_num) (by norm_num) a b hR,
      norm_smul_inv_mulVec (by norm_num) R a, hbNorm, hrInvNorm]
    norm_num
  refine ⟨hR, ⟨0, zero_mem_frobBall (by norm_num) R⟩, hmem, ?_, ?_, hval⟩
  · rw [hval, hsup]
  · rw [hval, hbNorm]
    norm_num

end NonVacuity

end Papers.arxiv_2105_12516

end
