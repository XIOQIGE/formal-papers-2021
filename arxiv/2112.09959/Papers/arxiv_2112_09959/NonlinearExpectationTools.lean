module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v1),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09959.LinearRiskReduction
public import Papers.arxiv_2112_09959.SupportFunctions
public import PaperLib.Optimization.Conic.YakubovichSLemma

/-!
# Moment-Matrix, Quadratic-Majorant, and Weak-Duality Tools for Nonlinear Gelbrich Risk

Shared definitions and weak-duality / second-moment-matrix helpers supporting Section 5
(`sec:nonlinearportfolio`, `arxiv.tex:752–891, 1731–1893`) of Nguyen, Shafiee, Filipović, and
Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ellUpperDualSet`: quadratic majorant set `𝒴` (`theorem:WC-exp`).
- `expDualSet`: conic dual feasible value set for `worstCaseExpectation_gelbrich_eq_sInf_sdp`.
- `homogQuadMatrix_posSemidef_iff`, `homogQuad_fst_posSemidef`: PSD criteria for
  `Matrix.homogQuadMatrix`.
- `integrable_of_abs_le_quad`, `momentMat`, `momentMat_sub_eq_covMatrix`: `M2`-integrability and
  second-moment matrices.
- `gelbrich_dual_lmi_bound`, `weak_duality_expectation`: Gelbrich expectation weak duality.

## Source correspondence

- `theorem:WC-exp` (`arxiv.tex:755–769`): `ellUpperDualSet`, `expDualSet`,
  `weak_duality_expectation`.

## Formalization Notes

None in this helper module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section NonlinearExpectationTools

variable {n : ℕ}

/-- Set `𝒴` of symmetric quadratic majorants `(y₀, y, Y)` dominating `ℓ` pointwise
(`theorem:WC-exp`, `arxiv.tex:768`). -/
@[expose] def ellUpperDualSet (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (ℝ × EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ) :=
  {p | p.2.2.IsSymm ∧ ∀ ξ, ℓ ξ ≤ p.1 + 2 * ⟪p.2.1, ξ⟫ + ⟪ξ, p.2.2.toEuclideanLin ξ⟫}

/-- Definitional expansion of `ellUpperDualSet`. -/
lemma ellUpperDualSet_def (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellUpperDualSet ℓ =
      {p | p.2.2.IsSymm ∧ ∀ ξ, ℓ ξ ≤ p.1 + 2 * ⟪p.2.1, ξ⟫ + ⟪ξ, p.2.2.toEuclideanLin ξ⟫} :=
  rfl

/-- Membership characterization for `ellUpperDualSet`. -/
@[simp, grind =]
lemma mem_ellUpperDualSet_iff {ℓ : EuclideanSpace ℝ (Fin n) → ℝ}
    {y₀ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {Y : Matrix (Fin n) (Fin n) ℝ} :
    (y₀, y, Y) ∈ ellUpperDualSet ℓ ↔
      Y.IsSymm ∧ ∀ ξ, ℓ ξ ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ :=
  Iff.rfl

/-- Set of dual SDP objective values for worst-case expectation over `G_ρ(μHat, SHat)`
(`theorem:WC-exp`, `arxiv.tex:758–766`). -/
def expDualSet (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) : Set ℝ :=
  {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
    0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧ (y₀, y, Y) ∈ ellUpperDualSet ℓ ∧
      (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
      (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
      val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace}

/-- Definitional expansion of `expDualSet`. -/
lemma expDualSet_def (ρ : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    expDualSet ρ μHat SHat ℓ =
      {val : ℝ | ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧ (y₀, y, Y) ∈ ellUpperDualSet ℓ ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace} := by
  unfold expDualSet
  rfl

/-- Membership characterization for `expDualSet`. -/
lemma mem_expDualSet_iff {ρ : ℝ} {μHat : EuclideanSpace ℝ (Fin n)}
    {SHat : Matrix (Fin n) (Fin n) ℝ} {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} {val : ℝ} :
    val ∈ expDualSet ρ μHat SHat ℓ ↔
      ∃ (γ z y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y Z : Matrix (Fin n) (Fin n) ℝ),
        0 ≤ γ ∧ 0 ≤ z ∧ Z.PosSemidef ∧ (y₀, y, Y) ∈ ellUpperDualSet ℓ ∧
          (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat) (γ • CFC.sqrt SHat) Z).PosSemidef ∧
          (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef ∧
          val = y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace := by
  unfold expDualSet
  exact Iff.rfl

/-- Positive semidefiniteness characterization for `Matrix.homogQuadMatrix` on
`EuclideanSpace ℝ (Fin n)`. -/
lemma homogQuadMatrix_posSemidef_iff {Y : Matrix (Fin n) (Fin n) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {y₀ : ℝ} :
    (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ↔
      Y.IsSymm ∧
        ∀ ξ : EuclideanSpace ℝ (Fin n), 0 ≤ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫ := by
  have hneg : (Matrix.homogQuadMatrix Y y.ofLp y₀).PosSemidef ↔
      Matrix.homogQuadMatrix (-Y) (-y.ofLp) (-y₀) ≤ 0 := by
    rw [← Matrix.nonneg_iff_posSemidef, ← Left.neg_nonpos_iff,
      show -Matrix.homogQuadMatrix Y y.ofLp y₀ =
        Matrix.homogQuadMatrix (-Y) (-y.ofLp) (-y₀) by ext (i | u) (j | v) <;> simp]
  rw [hneg, Matrix.homogQuadMatrix_le_zero_iff]
  have hid (ξ : EuclideanSpace ℝ (Fin n)) :
      -(ξ.ofLp ⬝ᵥ Y *ᵥ ξ.ofLp) + 2 * -(y.ofLp ⬝ᵥ ξ.ofLp) + -y₀ =
        -(y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
    have h1 : ∑ i, y.ofLp i * ξ.ofLp i = ∑ i, ξ.ofLp i * y.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have h2 : ∑ i, ξ.ofLp i * (Y *ᵥ ξ.ofLp) i = ∑ i, (Y *ᵥ ξ.ofLp) i * ξ.ofLp i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  refine ⟨fun ⟨hYs, hle⟩ ↦ ⟨by simpa using hYs.neg, fun ξ ↦ ?_⟩,
      fun ⟨hYs, hge⟩ ↦ ⟨hYs.neg, fun x ↦ ?_⟩⟩
  · have h := hle ξ.ofLp
    simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct] at h
    linarith [hid ξ]
  · have h := hge (WithLp.toLp 2 x)
    simp only [Matrix.inhomogQuad_apply, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
    linarith [hid (WithLp.toLp 2 x)]

/-- Leading `(n × n)` block of a PSD `Matrix.homogQuadMatrix` is positive semidefinite. -/
lemma homogQuad_fst_posSemidef {Y : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} {y₀ : ℝ} (h : (Matrix.homogQuadMatrix Y y y₀).PosSemidef) :
    Y.PosSemidef := by
  convert h.submatrix Sum.inl; ext i j; simp

/-- Squared Gelbrich distance from a pair `(μHat, SHat)` to itself vanishes. -/
lemma gelbrichDistSq_self_eq_zero (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    gelbrichDistSq μHat μHat SHat SHat = 0 := by
  rw [← Real.sq_sqrt (gelbrichDistSq_nonneg hSHat hSHat), ← gelbrichDist_def,
    gelbrichDist_self μHat hSHat, zero_pow two_ne_zero]

/-- Every measurable function with at most quadratic norm growth is integrable under any
`Q ∈ M2 n`. -/
lemma integrable_of_abs_le_quad {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Measurable ℓ) {A B : ℝ}
    (hbd : ∀ ξ, |ℓ ξ| ≤ A + B * ‖ξ‖ ^ 2) :
    Integrable ℓ Q := by
  have _ := hQ.1
  have hsq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ‖ξ‖ ^ 2) Q :=
    (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hQ.2
  exact ((integrable_const A).add (hsq.const_mul B)).mono' hℓ.aestronglyMeasurable
    (.of_forall fun ξ ↦ by simpa only [Real.norm_eq_abs, Pi.add_apply] using hbd ξ)

/-- Coordinate product `ξ ↦ ξ i * ξ j` is integrable under any `Q ∈ M2 n`. -/
lemma integrable_coord_mul {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (i j : Fin n) : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ξ i * ξ j) Q :=
  (memLp_coord_of_mem_M2 hQ.2 i).integrable_mul (memLp_coord_of_mem_M2 hQ.2 j)

/-- Any inhomogeneous quadratic function is integrable under every `Q ∈ M2 n`. -/
lemma integrable_quad_of_mem_M2 {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    Integrable (fun ξ ↦ y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) Q := by
  let L := Y.toEuclideanLin.toContinuousLinearMap
  refine integrable_of_abs_le_quad hQ (by fun_prop) (A := |y₀| + ‖y‖ ^ 2) (B := 1 + ‖L‖) fun ξ ↦ ?_
  have h1 : |2 * ⟪y, ξ⟫| ≤ ‖y‖ ^ 2 + ‖ξ‖ ^ 2 := by
    rw [abs_mul, abs_of_pos two_pos]; nlinarith [abs_real_inner_le_norm y ξ, sq_nonneg (‖y‖ - ‖ξ‖)]
  have h2 : |⟪ξ, Y.toEuclideanLin ξ⟫| ≤ ‖L‖ * ‖ξ‖ ^ 2 :=
    (abs_real_inner_le_norm ξ _).trans
      ((mul_le_mul_of_nonneg_left (L.le_opNorm ξ) (norm_nonneg ξ)).trans_eq (by ring))
  have hring : (1 + ‖L‖) * ‖ξ‖ ^ 2 = ‖ξ‖ ^ 2 + ‖L‖ * ‖ξ‖ ^ 2 := by ring
  linarith [abs_add_le (y₀ + 2 * ⟪y, ξ⟫) ⟪ξ, Y.toEuclideanLin ξ⟫, abs_add_le y₀ (2 * ⟪y, ξ⟫)]

/-- Second-moment matrix `E_Q[ξ ξᵀ]` of a measure `Q`. -/
noncomputable def momentMat (Q : Measure (EuclideanSpace ℝ (Fin n))) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∫ x, x i * x j ∂Q

/-- Entrywise evaluation of `momentMat`. -/
@[simp, grind =]
lemma momentMat_apply (Q : Measure (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    momentMat Q i j = ∫ x, x i * x j ∂Q := by
  unfold momentMat
  rfl

/-- Covariance matrix identity `momentMat Q - (E_Q[ξ]) (E_Q[ξ])ᵀ = covMatrix Q` for `Q ∈ M2 n`. -/
lemma momentMat_sub_eq_covMatrix {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    momentMat Q - Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j) = TauCeti.covMatrix Q := by
  have _ := hQ.1
  have hcoord : ∀ i : Fin n, MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) 2 Q :=
    fun i ↦ memLp_coord_of_mem_M2 hQ.2 i
  have hmean (i : Fin n) : (∫ x, x ∂Q) i = ∫ z, z i ∂Q :=
    eval_integral_piLp (q := 2) (fun j ↦ (hcoord j).integrable one_le_two) i
  ext i j
  simp only [Matrix.sub_apply, momentMat, Matrix.of_apply, TauCeti.covMatrix_apply, hmean]
  exact (covariance_eq_sub (hcoord i) (hcoord j)).symm

/-- `momentMat Q` is positive semidefinite for any `Q ∈ M2 n`. -/
lemma posSemidef_momentMat {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n) :
    (momentMat Q).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [momentMat, mul_comm], fun x ↦ ?_⟩
  have hpt (z : EuclideanSpace ℝ (Fin n)) :
      (∑ i, x i * z i) ^ 2 = ∑ i, ∑ j, (x i * x j) * (z i * z j) := by
    rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum : (∑ i : Fin n, x i * ∑ j : Fin n, momentMat Q i j * x j) =
      ∫ z, (∑ i, x i * z i) ^ 2 ∂Q := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_coord_mul hQ i j).const_mul (x i * x j)]
    simp only [momentMat, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (integrable_coord_mul hQ i j).const_mul (x i * x j)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  simpa only [dotProduct, star_trivial, Matrix.mulVec, hsum] using
    integral_nonneg fun z : EuclideanSpace ℝ (Fin n) ↦ sq_nonneg (∑ i, x i * z i)

/-- Every `Q ∈ G_ρ(μHat, SHat)` has `(E_Q[ξ], E_Q[ξ ξᵀ]) ∈ V_ρ(μHat, SHat)`. -/
lemma mem_secondMomentBall_of_mem_G {ρ : ℝ} {μHat : EuclideanSpace ℝ (Fin n)}
    {SHat : Matrix (Fin n) (Fin n) ℝ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat) :
    (∫ x, x ∂Q, momentMat Q) ∈ secondMomentBall ρ μHat SHat := by
  refine ⟨posSemidef_momentMat hQ.1, ?_⟩
  change (∫ x, x ∂Q, momentMat Q - Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j)) ∈
    meanCovBall ρ μHat SHat
  rw [momentMat_sub_eq_covMatrix hQ.1]; exact hQ.2

/-- Expected value of an inhomogeneous quadratic form in terms of `momentMat Q`. -/
lemma integral_quad_eq_momentMat {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (y₀ : ℝ) (y : EuclideanSpace ℝ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ξ, (y₀ + 2 * ⟪y, ξ⟫ + ⟪ξ, Y.toEuclideanLin ξ⟫) ∂Q =
      y₀ + ⟪(2 : ℝ) • y, ∫ ξ, ξ ∂Q⟫ + Matrix.trace (Y * momentMat Q) := by
  have _ := hQ.1
  have hint1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ y₀) Q := integrable_const y₀
  have hint2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ 2 * ⟪y, ξ⟫) Q :=
    ((innerSL ℝ y).comp_memLp' hQ.2).integrable one_le_two |>.const_mul 2
  have hint12 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ y₀ + 2 * ⟪y, ξ⟫) Q :=
    hint1.add hint2
  have hint3 : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪ξ, Y.toEuclideanLin ξ⟫) Q := by
    simpa using integrable_quad_of_mem_M2 hQ 0 0 Y
  rw [integral_add hint12 hint3, integral_add hint1 hint2, integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul, integral_inner_eq_of_mem_M2 hQ y, inner_smul_left,
    conj_trivial]
  congr 1
  have hpt (ξ : EuclideanSpace ℝ (Fin n)) :
      ⟪ξ, Y.toEuclideanLin ξ⟫ = ∑ i : Fin n, ∑ j : Fin n, Y i j * (ξ i * ξ j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul hQ i j).const_mul (Y i j)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, momentMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (integrable_coord_mul hQ i j).const_mul (Y i j)]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [integral_const_mul]; congr 1; exact integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)

/-- Every `multivariateGaussian μ S` with `S ⪰ 0` lies in `M2 n`. -/
lemma multivariateGaussian_mem_M2 (μ : EuclideanSpace ℝ (Fin n))
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    multivariateGaussian μ S ∈ M2 n :=
  (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2
    (mem_gaussianAmbiguitySet_iff.mpr ⟨μ, S, hS, rfl⟩)

/-- The nominal Gaussian `multivariateGaussian μHat SHat` belongs to `G_ρ(μHat, SHat)` for
`0 ≤ ρ`. -/
lemma gelbrich_mem_gaussian {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) :
    multivariateGaussian μHat SHat ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat := by
  have hM2 := multivariateGaussian_mem_M2 μHat hSHat
  have _ := hM2.1
  refine ⟨hM2, mem_meanCovBall_iff.mpr ?_⟩
  rw [integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μHat hSHat, gelbrichDist_self μHat hSHat]
  exact ⟨hSHat, hρ⟩

/-- Key Schur/Frobenius trace inequality bounding `2⟪y, μ⟫ + ⟪μ, Y μ⟫ + Tr(Y S)` by the dual
Gelbrich LMI objective. -/
lemma gelbrich_dual_lmi_bound (ρ : ℝ) (μHat μ : EuclideanSpace ℝ (Fin n))
    {SHat S : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef) (hS : S.PosSemidef)
    {γ z : ℝ} {y : EuclideanSpace ℝ (Fin n)} {Y Z : Matrix (Fin n) (Fin n) ℝ}
    (hblkZ : (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
      (γ • CFC.sqrt SHat) Z).PosSemidef)
    (hblkz : (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef) :
    2 * ⟪y, μ⟫ + ⟪μ, Y.toEuclideanLin μ⟫ + (Y * S).trace +
        γ * (ρ ^ 2 - gelbrichDistSq μ μHat S SHat) ≤
      γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace := by
  have hmat := trace_mul_le_of_posSemidef_fromBlocks hS hSHat hblkZ
  have hvec_psd := hblkz.dotProduct_mulVec_nonneg ((-μ.ofLp) ⊕ᵥ fun _ : Unit ↦ (1 : ℝ))
  have ha : (-μ.ofLp) ⬝ᵥ (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Y) *ᵥ (-μ.ofLp) =
      γ * ‖μ‖ ^ 2 - ⟪μ, Y.toEuclideanLin μ⟫ := by
    rw [show (-μ.ofLp) ⬝ᵥ (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Y) *ᵥ (-μ.ofLp) =
        ⟪-μ, (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).toEuclideanLin (-μ)⟫ by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Matrix.toLpLin_apply, Pi.neg_apply, Matrix.mulVec]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    rw [map_neg, inner_neg_left, inner_neg_right, neg_neg, map_sub, LinearMap.sub_apply,
      map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq]
  have hb : (fun i ↦ (γ • μHat + y) i) ⬝ᵥ (-μ.ofLp) = -γ * ⟪μHat, μ⟫ - ⟪y, μ⟫ := by
    rw [show (fun i ↦ (γ • μHat + y) i) ⬝ᵥ (-μ.ofLp) = ⟪γ • μHat + y, -μ⟫ by
      simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
    rw [inner_neg_right, inner_add_left, inner_smul_left, conj_trivial]; ring
  rw [star_trivial, Matrix.sumElim_dotProduct_homogQuadMatrix_mulVec, ha, hb] at hvec_psd
  have hnorm_diff : ‖μ - μHat‖ ^ 2 = ‖μ‖ ^ 2 - 2 * ⟪μHat, μ⟫ + ‖μHat‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm μ μHat]; ring
  rw [gelbrichDistSq_def, hnorm_diff]; nlinarith

/-- Weak duality for worst-case expectation over `G_ρ(μHat, SHat)`. -/
lemma weak_duality_expectation {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat) (hIntQ : Integrable ℓ Q)
    {γ z y₀ : ℝ} {y : EuclideanSpace ℝ (Fin n)} {Y Z : Matrix (Fin n) (Fin n) ℝ}
    (hγ : 0 ≤ γ) (hy_mem : (y₀, y, Y) ∈ ellUpperDualSet ℓ)
    (hblkZ : (Matrix.fromBlocks (γ • 1 - Y) (γ • CFC.sqrt SHat)
      (γ • CFC.sqrt SHat) Z).PosSemidef)
    (hblkz : (Matrix.homogQuadMatrix (γ • 1 - Y) (fun i ↦ (γ • μHat + y) i) z).PosSemidef) :
    ∫ ξ, ℓ ξ ∂Q ≤ y₀ + γ * (ρ ^ 2 - ‖μHat‖ ^ 2 - SHat.trace) + z + Z.trace := by
  have hy_mem' := mem_ellUpperDualSet_iff.mp hy_mem
  have hle1 := integral_mono hIntQ (integrable_quad_of_mem_M2 hQ.1 y₀ y Y) hy_mem'.2
  rw [integral_quad_eq_momentMat hQ.1 y₀ y Y] at hle1
  have hV := mem_secondMomentBall_of_mem_G hQ
  obtain ⟨hS_psd, hG_le⟩ := (mem_meanCovBall_iff_sq hρ).mp ((mem_secondMomentBall_iff.mp hV).2)
  set S := momentMat Q - Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j)
  have hYM : (Y * momentMat Q).trace =
      (Y * S).trace + ⟪∫ x, x ∂Q, Y.toEuclideanLin (∫ x, x ∂Q)⟫ := by
    rw [show momentMat Q = S + Matrix.of (fun i j ↦ (∫ x, x ∂Q) i * (∫ x, x ∂Q) j) from
      (sub_add_cancel _ _).symm, Matrix.mul_add, Matrix.trace_add, trace_mul_outer hy_mem'.1]
  have hbd := gelbrich_dual_lmi_bound ρ μHat (∫ x, x ∂Q) hSHat hS_psd hblkZ hblkz
  have hγ_nn := mul_nonneg hγ (sub_nonneg.mpr hG_le)
  rw [hYM, inner_smul_left, conj_trivial] at hle1; linarith

end NonlinearExpectationTools

end Papers.arxiv_2112_09959

end
