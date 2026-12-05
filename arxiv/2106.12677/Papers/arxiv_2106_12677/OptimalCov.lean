module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2106_12677.OptimalityCriterion

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Kronecker Block-Covariance Algebra, Linear Contrasts, Derivative, and Cross-Moment Matrix

Formalization under standard Lean axioms of the Kronecker block-covariance inverse / generalized
inverse remark (`haart_infection_opt_arxiv.tex` p. 602, §6.4), linear time-varying SNMM feature
contrasts `\vec{\Delta}_m(k)`, expected derivative matrix `estGStarDerivMatrix`, and homoscedastic
cross second-moment identity (`Webapp_opt_arxiv.tex` Eq. `(\ref{derivative})`,
Eq. `(\ref{mix})`, L244–350, with true `+` sign fixing L346) of
Judith J. Lok (`arXiv:2106.12677`).

## Main declarations

* §1 (`KroneckerAndMatrixBounds`): `kronecker_one_mul_kronecker_one`, `kronecker_one_transpose`,
  `kronecker_one_mulVec`, `kronecker_one_genInv`, `kronecker_one_moorePenrose`,
  `isUnit_kronecker_one`, `kronecker_one_inv`, `kronecker_one_mulVec_genInv_sol`,
  `kronecker_one_mulVec_inv_sol`, `measurable_matrix_det`, `measurable_matrix_adjugate`,
  `measurable_matrix_inv`, `posDef_of_lower_eigenbound`, `abs_posDef_inv_apply_le`.
* §2 (`LinearSNMMFeatures`): `linearGamma`, `realizedLinearFeature`, `deltaVecLinearFn`.
* §3 (`BinaryConditioningAndDeriv`): `deltaVecLinearFn_bdd`, `estGStarDerivMatrix`,
  `hasFDerivAt_integral_estFnGStar`.
* §4 (`HomoscedasticCrossMoment`): `estGStarCrossMatrix`, `estGStarVarMatrix`,
  `memLp_estFnGStar_of_ae_bdd`, `estGStarCrossMatrix_eq`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix Kronecker

namespace Papers.arxiv_2106_12677

/-! ### 1. Kronecker Block-Covariance Inverse, Generalized Inverse, PosDef Bound, Measurability -/
section KroneckerAndMatrixBounds

lemma kronecker_one_mul_kronecker_one {l m n κ R : Type*} [Fintype m] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] (A : Matrix l m R) (B : Matrix m n R) :
    (A ⊗ₖ (1 : Matrix κ κ R)) * (B ⊗ₖ (1 : Matrix κ κ R)) = (A * B) ⊗ₖ (1 : Matrix κ κ R) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
lemma kronecker_one_transpose {l m κ R : Type*} [DecidableEq κ] [MulZeroOneClass R]
    (A : Matrix l m R) :
    (A ⊗ₖ (1 : Matrix κ κ R)).transpose = A.transpose ⊗ₖ (1 : Matrix κ κ R) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.one_apply, eq_comm]
lemma kronecker_one_mulVec {l m κ R : Type*} [Fintype m] [Fintype κ] [DecidableEq κ] [Semiring R]
    (A : Matrix l m R) (v : m × κ → R) (t : l) (i : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ R)) *ᵥ v) (t, i) = ∑ u : m, A t u * v (u, i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ by simp [mul_ite, mul_one, mul_zero]
lemma kronecker_one_genInv {l m κ R : Type*} [Fintype l] [Fintype m] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] {A : Matrix l m R} {G : Matrix m l R} (hAGA : A * G * A = A) :
    (A ⊗ₖ (1 : Matrix κ κ R)) * (G ⊗ₖ (1 : Matrix κ κ R)) * (A ⊗ₖ (1 : Matrix κ κ R)) =
      A ⊗ₖ (1 : Matrix κ κ R) := by
  rw [kronecker_one_mul_kronecker_one, kronecker_one_mul_kronecker_one, hAGA]
lemma kronecker_one_moorePenrose {l m κ R : Type*} [Fintype l] [Fintype m] [Fintype κ]
    [DecidableEq κ] [CommSemiring R] {A : Matrix l m R} {G : Matrix m l R}
    (h1 : A * G * A = A) (h2 : G * A * G = G) (h3 : (A * G).transpose = A * G)
    (h4 : (G * A).transpose = G * A) :
    (A ⊗ₖ (1 : Matrix κ κ R)) * (G ⊗ₖ (1 : Matrix κ κ R)) * (A ⊗ₖ (1 : Matrix κ κ R)) =
        A ⊗ₖ (1 : Matrix κ κ R) ∧ (G ⊗ₖ (1 : Matrix κ κ R)) * (A ⊗ₖ (1 : Matrix κ κ R)) *
        (G ⊗ₖ (1 : Matrix κ κ R)) = G ⊗ₖ (1 : Matrix κ κ R) ∧
      ((A ⊗ₖ (1 : Matrix κ κ R)) * (G ⊗ₖ (1 : Matrix κ κ R))).transpose =
        (A ⊗ₖ (1 : Matrix κ κ R)) * (G ⊗ₖ (1 : Matrix κ κ R)) ∧ ((G ⊗ₖ (1 : Matrix κ κ R)) *
        (A ⊗ₖ (1 : Matrix κ κ R))).transpose = (G ⊗ₖ (1 : Matrix κ κ R)) *
        (A ⊗ₖ (1 : Matrix κ κ R)) :=
  ⟨kronecker_one_genInv h1, kronecker_one_genInv h2,
    by rw [kronecker_one_mul_kronecker_one, kronecker_one_transpose, h3],
    by rw [kronecker_one_mul_kronecker_one, kronecker_one_transpose, h4]⟩
lemma isUnit_kronecker_one {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] {A : Matrix ι ι R} (hA : IsUnit A.det) :
    IsUnit (A ⊗ₖ (1 : Matrix κ κ R)).det := by
  rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]; exact hA.pow _
lemma kronecker_one_inv {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [CommRing R] {A : Matrix ι ι R} (hA : IsUnit A.det) :
    (A ⊗ₖ (1 : Matrix κ κ R))⁻¹ = A⁻¹ ⊗ₖ (1 : Matrix κ κ R) :=
  Matrix.inv_eq_left_inv <| by
    rw [kronecker_one_mul_kronecker_one, Matrix.nonsing_inv_mul _ hA, Matrix.one_kronecker_one]
lemma kronecker_one_mulVec_genInv_sol {l m κ R : Type*} [Fintype l] [Fintype m] [Fintype κ]
    [DecidableEq κ] [CommSemiring R] {A : Matrix l m R} {G : Matrix m l R} {v : l × κ → R}
    (hsol : ∀ i : κ, (A * G) *ᵥ (fun u ↦ v (u, i)) = fun u ↦ v (u, i)) :
    (A ⊗ₖ (1 : Matrix κ κ R)) *ᵥ ((G ⊗ₖ (1 : Matrix κ κ R)) *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, kronecker_one_mul_kronecker_one]
  ext ⟨t, i⟩; rw [kronecker_one_mulVec]; exact congrFun (hsol i) t
lemma kronecker_one_mulVec_inv_sol {ι κ R : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] [CommRing R] {A : Matrix ι ι R} (hA : IsUnit A.det) (v : ι × κ → R) :
    (A ⊗ₖ (1 : Matrix κ κ R)) *ᵥ ((A⁻¹ ⊗ₖ (1 : Matrix κ κ R)) *ᵥ v) = v :=
  kronecker_one_mulVec_genInv_sol fun _ ↦ by rw [Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]

lemma measurable_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Matrix.det : Matrix ι ι ℝ → ℝ) := by
  rw [show (Matrix.det : Matrix ι ι ℝ → ℝ) = fun A ↦ ∑ σ : Equiv.Perm ι,
    (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, A (σ i) i from funext Matrix.det_apply']
  exact Finset.measurable_sum _ fun _ _ ↦
    measurable_const.mul (Finset.measurable_prod _ fun _ _ ↦ Matrix.measurable_apply)
lemma measurable_matrix_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Matrix.adjugate : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_matrix_det.comp (Matrix.measurable_iff.mpr fun r c ↦ ?_)
    simp_rw [Matrix.updateRow_apply]
    split_ifs with hr <;> [subst hr; exact Matrix.measurable_apply]
    simp
lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) :=
  Matrix.measurable_iff.mpr fun i j ↦ by
    rw [show (fun A : Matrix ι ι ℝ ↦ A⁻¹ i j) = fun A ↦ A.det⁻¹ * A.adjugate i j from
      funext fun A ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
    exact measurable_matrix_det.inv.mul (Matrix.measurable_apply.comp measurable_matrix_adjugate)

lemma posDef_of_lower_eigenbound {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM_sym : M.transpose = M) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ v : ι → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v) : M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by change Mᴴ = M; rw [Matrix.conjTranspose_eq_transpose_of_trivial, hM_sym]) fun v hv ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact (mul_pos hε ((mul_self_pos.mpr hi).trans_le (Finset.single_le_sum
    (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)))).trans_le (hbound v)
lemma abs_posDef_inv_apply_le {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM_sym : M.transpose = M) {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ v : ι → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ M *ᵥ v) (i j : ι) : |M⁻¹ i j| ≤ ε⁻¹ := by
  have hM_pd := posDef_of_lower_eigenbound hM_sym hε hbound
  have hM_inv_pd := hM_pd.inv; have hM_unit : IsUnit M.det := hM_pd.det_pos.ne'.isUnit
  have hbasis : ∀ (A : Matrix ι ι ℝ) (r c : ι),
      (Pi.single r (1 : ℝ) : ι → ℝ) ⬝ᵥ (A *ᵥ (Pi.single c (1 : ℝ) : ι → ℝ)) = A r c :=
    fun A r c ↦ by rw [Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply]
  have hdiag : ∀ k : ι, 0 < M⁻¹ k k ∧ M⁻¹ k k ≤ ε⁻¹ := fun k ↦ by
    let v : ι → ℝ := M⁻¹ *ᵥ Pi.single k 1
    have hpos : 0 < M⁻¹ k k := by
      simpa [hbasis] using hM_inv_pd.dotProduct_mulVec_pos
        (x := Pi.single k 1) fun h ↦ by simpa using congrFun h k
    have hv_k : v k = M⁻¹ k k := by simp [v, Matrix.col_apply]
    have hε_sq : ε * (M⁻¹ k k) ^ 2 ≤ M⁻¹ k k := (mul_le_mul_of_nonneg_left (hv_k ▸ sq (v k) ▸
      Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (v r)) (Finset.mem_univ k)) hε.le).trans
      ((hbound v).trans_eq (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM_unit,
        Matrix.one_mulVec, dotProduct_single_one, hv_k]))
    rw [inv_eq_one_div ε, le_div_iff₀' hε]
    exact ⟨hpos, (mul_le_mul_iff_right₀ hpos).mp (by nlinarith)⟩
  obtain ⟨hii_pos, hii_le⟩ := hdiag i; obtain ⟨_, hjj_le⟩ := hdiag j
  have hsym : M⁻¹ j i = M⁻¹ i j := by
    have hH : M⁻¹ᴴ = M⁻¹ := hM_inv_pd.isHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    simpa [Matrix.transpose_apply] using congrFun (congrFun hH i) j
  have hcs : (M⁻¹ i j) ^ 2 ≤ M⁻¹ i i * M⁻¹ j j := by
    let t : ℝ := -(M⁻¹ i j) / M⁻¹ i i
    have hnn := hM_inv_pd.posSemidef.dotProduct_mulVec_nonneg (t • Pi.single i 1 + Pi.single j 1)
    simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hbasis, hsym] at hnn
    rw [show t * (t * M⁻¹ i i + M⁻¹ i j) + (t * M⁻¹ i j + M⁻¹ j j) =
        -((M⁻¹ i j) ^ 2 / M⁻¹ i i) + M⁻¹ j j from by dsimp [t]; field_simp [hii_pos.ne']; ring]
      at hnn
    exact (div_le_iff₀ hii_pos).mp (by linarith) |>.trans_eq (mul_comm _ _)
  exact abs_le_of_sq_le_sq (hcs.trans ((mul_le_mul hii_le hjj_le (hdiag j).1.le
    (inv_nonneg.mpr hε.le)).trans_eq (pow_two _).symm)) (inv_nonneg.mpr hε.le)
end KroneckerAndMatrixBounds

/-! ### 2. Linear Time-Varying SNMM Features and Optimal Score Contrast `\vec{\Delta}_m(k)` -/
section LinearSNMMFeatures

/-- General linear coarse SNMM `\gamma^m_{k,\psi}(\overline{l}_m) = \langle \psi, \phi \rangle`.
-/
def linearGamma {p : ℕ} {Cov : Type*}
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) : SNMMParamFn p Cov :=
  fun ψ m k hl ↦ ⟪ψ, ϕ m k hl⟫_ℝ
@[simp] lemma linearGamma_apply {p : ℕ} {Cov : Type*}
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    linearGamma ϕ ψ m k hl = ⟪ψ, ϕ m k hl⟫_ℝ := rfl
lemma measurable_linearGamma {K p : ℕ} {Cov : Type*} [MeasurableSpace Cov]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) (ψ : EuclideanSpace ℝ (Fin p)) :
    ∀ m ≤ K, ∀ k, Measurable (linearGamma ϕ ψ m k) :=
  fun m hm k ↦ (innerSL ℝ ψ).continuous.measurable.comp (hϕ m hm k)

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Realized treatment-effect feature vector `\phi(T, k, \overline{L}_T) 1_{T < k}`. -/
def realizedLinearFeature
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  if sys.initTime ω < k then ϕ (sys.initTime ω) k (sys.histL (sys.initTime ω) ω) else 0
lemma realizedLinearFeature_def
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    realizedLinearFeature sys ϕ k ω =
      if sys.initTime ω < k then ϕ (sys.initTime ω) k (sys.histL (sys.initTime ω) ω) else 0 := rfl
lemma realizedLinearFeature_eq_sum
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    {k : ℕ} (hk : k ≤ K + 1) (ω : Ω) :
    realizedLinearFeature sys ϕ k ω = ∑ m ∈ Finset.range (K + 1),
      if sys.initTime ω = m ∧ m < k then ϕ m k (sys.histL m ω) else 0 := by
  rw [realizedLinearFeature_def]; split_ifs with hTk
  · rw [Finset.sum_eq_single (sys.initTime ω) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp [hTk]
  · exact (Finset.sum_eq_zero fun m _ ↦ by
      split_ifs with h <;> [exact absurd (h.1 ▸ h.2) hTk; rfl]).symm
lemma measurable_realizedLinearFeature
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) {k : ℕ} (hk : k ≤ K + 1) :
    Measurable (realizedLinearFeature sys ϕ k) := by
  rw [show realizedLinearFeature sys ϕ k = _ from funext (realizedLinearFeature_eq_sum sys ϕ hk)]
  refine Finset.measurable_sum _ fun m hm ↦ ?_; by_cases hmk : m < k
  · have hset : MeasurableSet {ω : Ω | sys.initTime ω = m ∧ m < k} := by
      simp only [hmk, and_true]; exact sys.measurable_initTime (measurableSet_singleton m)
    exact Measurable.ite hset ((hϕ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) k).comp
      (sys.measurable_histL m)) measurable_const
  · simp [hmk]
lemma mimickingHParam_linear_eq
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    mimickingHParam sys (linearGamma ϕ) ψ k ω =
      sys.Y k ω - ⟪ψ, realizedLinearFeature sys ϕ k ω⟫_ℝ := by
  rw [mimickingHParam_def, mimickingH_def, realizedLinearFeature_def]; split_ifs <;> simp

lemma bdd_realizedLinearFeature_of_bdd {P : Measure Ω}
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    {k : ℕ} (hk : k ≤ K + 1) : ∃ C : ℝ, ∀ᵐ ω ∂P, ‖realizedLinearFeature sys ϕ k ω‖ ≤ C := by
  classical
  let C : ℕ → ℝ := fun m ↦ if h : m ≤ K ∧ m < k then max (hϕ_bdd m h.1 k h.2 hk).choose 0 else 0
  have hC_nn : ∀ m, 0 ≤ C m := fun m ↦ by dsimp [C]; split_ifs <;> [exact le_max_right _ _; rfl]
  have hm_ae : ∀ m ∈ Finset.range (K + 1), ∀ᵐ ω ∂P,
      m < k → ω ∈ sys.overlineAZero m → ‖ϕ m k (sys.histL m ω)‖ ≤ C m := fun m hm ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); by_cases hmk : m < k
    · exact ((ae_restrict_iff' (measurableSet_overlineAZero sys m)).mp
        (hϕ_bdd m hmK k hmk hk).choose_spec).mono fun ω hω _ hmem ↦
        (hω hmem).trans (by simp [C, hmK, hmk])
    · exact Eventually.of_forall fun _ hc ↦ absurd hc hmk
  refine ⟨∑ m ∈ Finset.range (K + 1), C m,
    ((Filter.eventually_all_finset (Finset.range (K + 1))).mpr hm_ae).mono fun ω hω ↦ ?_⟩
  rw [realizedLinearFeature_def]; split_ifs with hT
  · have hmK : sys.initTime ω ≤ K := by omega
    have hmem := Finset.mem_range.mpr (Nat.lt_succ_of_le hmK)
    exact (hω _ hmem hT ((sys.initTime_eq_iff_overlineAZero_and_A hmK).mp rfl).1).trans
      (Finset.single_le_sum (fun m _ ↦ hC_nn m) hmem)
  · rw [norm_zero]; exact Finset.sum_nonneg fun m _ ↦ hC_nn m
lemma memLp_realizedLinearFeature_of_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    {k : ℕ} (hk : k ≤ K + 1) : MemLp (realizedLinearFeature sys ϕ k) 2 P :=
  let ⟨C, hC⟩ := bdd_realizedLinearFeature_of_bdd sys hϕ_bdd hk
  MemLp.of_bound (measurable_realizedLinearFeature sys hϕ_meas hk).aestronglyMeasurable C hC
lemma integrable_realizedLinearFeature_of_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    {k : ℕ} (hk : k ≤ K + 1) : Integrable (realizedLinearFeature sys ϕ k) P :=
  (memLp_realizedLinearFeature_of_bdd sys hϕ_meas hϕ_bdd hk).integrable one_le_two
lemma memLp_mimickingHParam_linear {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hY_lp : ∀ k ≤ K + 1, MemLp (sys.Y k) 2 P) (ψ : EuclideanSpace ℝ (Fin p)) :
    ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψ k) 2 P := fun k hk ↦
  ((hY_lp k hk).sub ((innerSL ℝ ψ).comp_memLp'
      (memLp_realizedLinearFeature_of_bdd sys hϕ_meas hϕ_bdd hk))).ae_eq
    (Eventually.of_forall fun ω ↦ (mimickingHParam_linear_eq sys ϕ ψ k ω).symm)

/-- Optimal score contrast `\vec{\Delta}_m(k; \overline{l}_m)` for a general linear model
`\gamma^m_{k,\psi}(\overline{l}_m) = \langle \psi, \phi(m, k, \overline{l}_m) \rangle`. -/
def deltaVecLinearFn (P : Measure Ω)
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m k : ℕ) (hl : Fin (m + 1) → Cov) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun j ↦ ϕ m k hl j - (Measurable.exists_eq_measurable_comp
    (measurable_condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
        (fun ω ↦ realizedLinearFeature sys ϕ k ω j) :
      Measurable[MeasurableSpace.comap (sys.histL m) inferInstance] _)).choose hl
lemma measurable_deltaVecLinearFn (P : Measure Ω)
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {m k : ℕ} (hϕ : Measurable (ϕ m k)) : Measurable (deltaVecLinearFn sys P ϕ m k) :=
  (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hϕ).sub
      (Measurable.exists_eq_measurable_comp
        (measurable_condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
            (fun ω ↦ realizedLinearFeature sys ϕ k ω j) :
          Measurable[MeasurableSpace.comap (sys.histL m) inferInstance] _)).choose_spec.1)
lemma deltaVecLinearFn_apply (P : Measure Ω)
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m k : ℕ) (ω : Ω) (j : Fin p) :
    deltaVecLinearFn sys P ϕ m k (sys.histL m ω) j =
      ϕ m k (sys.histL m ω) j - condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeature sys ϕ k ω' j) ω := by
  simp only [deltaVecLinearFn, WithLp.ofLp_toLp]
  have hpt := congrFun (Measurable.exists_eq_measurable_comp
    (measurable_condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeature sys ϕ k ω' j) :
      Measurable[MeasurableSpace.comap (sys.histL m) inferInstance] _)).choose_spec.2 ω
  dsimp only [Function.comp_apply] at hpt; rw [← hpt]
end LinearSNMMFeatures

/-! ### 3. Binary Conditioning, Expected Derivative Matrix, and Fréchet Derivative -/
section BinaryConditioningAndDeriv

section PropensityClampHelpers
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

private lemma abs_boolInd_sub_clampUnit_le_one (b : Bool) (x : ℝ) :
    |boolInd b - clampUnit x| ≤ 1 := abs_le.mpr
  ⟨by linarith [boolInd_nonneg b, (clampUnit_mem_Icc x).2],
    by linarith [boolInd_le_one b, (clampUnit_mem_Icc x).1]⟩
private lemma norm_mul_boolInd_sub_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b x C : ℝ} {a : Bool} {v : E} (hv : ‖v‖ ≤ C) :
    ‖(b * (boolInd a - clampUnit x)) • v‖ ≤ C * ‖b‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_assoc, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_boolInd_sub_clampUnit_le_one a x) hv
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)) (abs_nonneg _)
private lemma measurable_clampUnit_propensity (P : Measure Ω) (m : ℕ) :
    Measurable[sys.sigmaL m] (fun ω ↦ clampUnit (propensityCondExp sys P m ω)) :=
  measurable_const.max (measurable_const.min (measurable_propensityCondExp sys P m))
private lemma clampUnit_propensity_ae_eq {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {pm : (Fin (m + 1) → Cov) → ℝ} (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict
      (sys.overlineAZero m)] propensityCondExp sys P m) :
    (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ clampUnit (propensityCondExp sys P m ω) :=
  hp.mp <| (propensityCondExp_mem_Icc_ae sys m).mono fun _ h2 h1 ↦
    h1.trans (clampUnit_eq_of_mem_Icc h2).symm
private lemma stronglyMeasurable_weight_coord {m : ℕ}
    {f : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)} (hf : Measurable f) (i : Fin p) :
    StronglyMeasurable[sys.sigmaL m] (fun ω ↦ f (sys.histL m ω) i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
    (hf.comp (Measurable.of_comap_le le_rfl))).stronglyMeasurable
private lemma ae_bdd_weight_coord {P : Measure Ω} {m : ℕ}
    {f : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hf : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖f (sys.histL m ω)‖ ≤ C)
    (i : Fin p) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), |f (sys.histL m ω) i| ≤ C :=
  let ⟨C, hC⟩ := hf; ⟨max C 0, le_max_right _ _, hC.mono fun _ hω ↦
    (PiLp.norm_apply_le _ i).trans (hω.trans (le_max_left _ _))⟩
end PropensityClampHelpers

namespace CoarseSNMMProcess
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

private lemma overlineAZero_split_A {m : ℕ} (hm : m ≤ K) {ω : Ω} (hω : ω ∈ sys.overlineAZero m) :
    (sys.A m ω = false ∧ ω ∈ sys.overlineAZero (m + 1) ∧ ω ∉ sys.initTimeEq m) ∨
      (sys.A m ω = true ∧ ω ∈ sys.initTimeEq m ∧ ω ∉ sys.overlineAZero (m + 1)) := by
  cases hA : sys.A m ω
  · refine Or.inl ⟨rfl, sys.overlineAZero_succ_eq m ▸ ⟨hω, hA⟩, fun h ↦ absurd hA ?_⟩
    rw [((sys.initTime_eq_iff_overlineAZero_and_A hm).mp (sys.mem_initTimeEq.mp h)).2]; decide
  · refine Or.inr ⟨rfl, (sys.initTime_eq_iff_overlineAZero_and_A hm).mpr ⟨hω, hA⟩, fun h ↦ ?_⟩
    rw [sys.overlineAZero_succ_eq] at h; exact absurd (h.2 ▸ hA) (by decide)

private lemma condExpOn_sub_event_mul {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {E B : Set Ω}
    (hB_sub : B ⊆ E) (hmB : MeasurableSet B) {Z : Ω → ℝ} (hZ_int : Integrable Z P) :
    (P.restrict E)[B.indicator Z | sys.sigmaL m] =ᵐ[P.restrict E] fun ω ↦
      condExpOn E (sys.sigmaL m) P (B.indicator fun _ ↦ (1 : ℝ)) ω *
        condExpOn B (sys.sigmaL m) P Z ω := by
  let μ := P.restrict E; let EB := condExpOn B (sys.sigmaL m) P Z
  have h_ind : (fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) = B.indicator EB := by
    ext ω; by_cases hω : ω ∈ B <;> simp [hω]
  have hBE : Integrable (fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [h_ind, integrable_indicator_iff hmB, IntegrableOn, Measure.restrict_restrict hmB,
      Set.inter_eq_self_of_subset_left hB_sub]; exact integrable_condExp
  have hce : μ[fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω | sys.sigmaL m] =ᵐ[μ] fun ω ↦
      condExpOn E (sys.sigmaL m) P (B.indicator fun _ ↦ (1 : ℝ)) ω * EB ω :=
    (condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExpOn B (sys.sigmaL m) P Z)
      hBE ((integrable_const 1).indicator hmB)).trans (Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply]; rw [← condExpOn_def (E := E), mul_comm])
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sys.sigmaL_le m)
    (hZ_int.integrableOn.indicator hmB)
    (fun _ _ _ ↦ ((integrable_condExp : Integrable _ μ).congr hce).integrableOn)
    (fun s hs _ ↦ by
      have hsΩ := sys.sigmaL_le m _ hs
      have hsBE : (s ∩ B) ∩ E = s ∩ B :=
        Set.inter_eq_left.mpr (Set.inter_subset_right.trans hB_sub)
      rw [setIntegral_congr_ae hsΩ ((ae_restrict_iff' hsΩ).mp (ae_restrict_of_ae hce.symm)),
        setIntegral_condExp (sys.sigmaL_le m) hBE hs, ← integral_indicator hsΩ, h_ind,
        Set.indicator_indicator, integral_indicator (hsΩ.inter hmB),
        Measure.restrict_restrict (hsΩ.inter hmB), hsBE, ← Measure.restrict_restrict hsΩ]
      dsimp only [EB]; rw [condExpOn_def, setIntegral_condExp (sys.sigmaL_le m)
        hZ_int.integrableOn hs, Measure.restrict_restrict hsΩ, hsBE.symm,
        ← Measure.restrict_restrict (hsΩ.inter hmB), ← integral_indicator (hsΩ.inter hmB),
        ← Set.indicator_indicator, integral_indicator hsΩ])
    ((stronglyMeasurable_condExpOn E (sys.sigmaL m) P _).mul
      (stronglyMeasurable_condExpOn B (sys.sigmaL m) P Z)).aestronglyMeasurable).symm

/-- Event-restricted conditional probabilities of initiating treatment at `m` and remaining
untreated through `m` given `\overline{L}_m` on `\overline{A}_{m-1} = \overline{0}`. -/
lemma condExpOn_overlineAZero_one_events {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) :
    let μ := P.restrict (sys.overlineAZero m); let p_m := propensityCondExp sys P m
    condExpOn (sys.overlineAZero m) (sys.sigmaL m) P
        ((sys.initTimeEq m).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] p_m ∧
      condExpOn (sys.overlineAZero m) (sys.sigmaL m) P
        ((sys.overlineAZero (m + 1)).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] fun ω ↦ 1 - p_m ω := by
  intro μ p_m; have hm_s := measurableSet_overlineAZero sys m; refine ⟨?_, ?_⟩
  · dsimp only [p_m]; rw [condExpOn_def, propensityCondExp_def, condExpOn_def]
    exact condExp_congr_ae (ae_restrict_of_forall_mem hm_s fun ω hω ↦ by
      rcases overlineAZero_split_A sys hm hω with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [*])
  · rw [condExpOn_def]
    filter_upwards [condExp_congr_ae (m := sys.sigmaL m) (ae_restrict_of_forall_mem hm_s
      fun ω hω ↦ show (sys.overlineAZero (m + 1)).indicator (fun _ ↦ (1 : ℝ)) ω =
        ((fun _ : Ω ↦ (1 : ℝ)) - fun ω ↦ boolInd (sys.A m ω)) ω by
          rcases overlineAZero_split_A sys hm hω with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [*]),
      condExp_sub (integrable_const (1 : ℝ)) (integrable_boolInd_A sys m).integrableOn
        (sys.sigmaL m)] with ω h1 h2
    simp only [Pi.sub_apply] at h2; rw [h1, h2, condExp_const (sys.sigmaL_le m)]; rfl

private lemma condExpOn_overlineAZero_A_sub_events {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) {Z : Ω → ℝ} (hZ_int : Integrable Z P) :
    let μ := P.restrict (sys.overlineAZero m); let p_m := propensityCondExp sys P m
    μ[(sys.initTimeEq m).indicator Z | sys.sigmaL m] =ᵐ[μ]
        (fun ω ↦ p_m ω * condExpOn (sys.initTimeEq m) (sys.sigmaL m) P Z ω) ∧
      μ[(sys.overlineAZero (m + 1)).indicator Z | sys.sigmaL m] =ᵐ[μ]
        (fun ω ↦ (1 - p_m ω) * condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Z ω) := by
  intro μ p_m; obtain ⟨hp1, hp0⟩ := condExpOn_overlineAZero_one_events sys (P := P) hm
  exact ⟨(condExpOn_sub_event_mul sys (fun _ hω ↦ ((sys.initTime_eq_iff_overlineAZero_and_A hm).mp
      (sys.mem_initTimeEq.mp hω)).1) (sys.sigmaH_le m _ (sys.measurableSet_initTimeEq_sigmaH hm))
      hZ_int).trans (hp1.mono fun ω h ↦ by dsimp only; rw [h]),
    (condExpOn_sub_event_mul sys (B := sys.overlineAZero (m + 1))
      (sys.overlineAZero_antitone (Nat.le_succ m)) (measurableSet_overlineAZero sys (m + 1))
      hZ_int).trans (hp0.mono fun ω h ↦ by dsimp only; rw [h])⟩

/-- Transfer a `σ(\overline{L}_m)`-measurable a.e. property from `\overline{A}_m = \overline{0}`
to `\overline{A}_{m-1} = \overline{0}` when `p(m) < 1` a.e. -/
theorem ae_restrict_overlineAZero_of_ae_restrict_succ {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (hm : m ≤ K)
    (hp_lt_one : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), propensityCondExp sys P m ω < 1)
    {S : Set Ω} (hS : MeasurableSet[sys.sigmaL m] S)
    (h_succ : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero (m + 1))), ω ∈ S) :
    ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ω ∈ S := by
  let μ := P.restrict (sys.overlineAZero m); have hm1_s := measurableSet_overlineAZero sys (m + 1)
  have hT_s := sys.sigmaL_le m _ hS.compl
  have hμ1 : P.restrict (sys.overlineAZero (m + 1)) = μ.restrict (sys.overlineAZero (m + 1)) := by
    rw [Measure.restrict_restrict hm1_s,
      Set.inter_eq_left.mpr (sys.overlineAZero_antitone (Nat.le_succ m))]
  have hind0 : ((sys.overlineAZero (m + 1)).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ.restrict Sᶜ] 0 :=
    (ae_restrict_iff' hT_s).mpr (((ae_restrict_iff' hm1_s).mp (hμ1 ▸ h_succ)).mono fun ω hω hT ↦
      by by_cases hmem : ω ∈ sys.overlineAZero (m + 1) <;>
        [exact absurd (hω hmem) hT; simp [hmem]])
  have h_ae_zero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_ae (hp_lt_one.mono fun _ hω ↦ sub_nonneg.mpr hω.le))
    ((integrable_const (1 : ℝ)).sub integrable_condExp).integrableOn).mp <| by
    rw [← setIntegral_congr_ae hT_s ((condExpOn_overlineAZero_one_events sys
        (P := P) hm).2.mono fun _ h _ ↦ h), condExpOn_def,
      setIntegral_condExp (sys.sigmaL_le m) ((integrable_const (1 : ℝ)).indicator hm1_s) hS.compl,
      integral_congr_ae hind0]; simp
  filter_upwards [hp_lt_one, (ae_restrict_iff' hT_s).mp h_ae_zero] with ω _ hz
  by_contra hnotS; have := hz hnotS; simp only [Pi.zero_apply] at this; linarith

/-- Propensity-weighted conditional equality replacing `E[Z | T=m, \overline{L}_m]` by
`\phi_m^k(\overline{L}_m)` without requiring `p(m) > 0`. -/
theorem prop_condExpOn_initTimeEq_eq_phi {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) {m k : ℕ} (hm : m ≤ K) (hmk : m < k)
    (hΦ_int : Integrable (realizedLinearFeature sys ϕ k) P) (j : Fin p) :
    (fun ω ↦ propensityCondExp sys P m ω * condExpOn (sys.initTimeEq m) (sys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeature sys ϕ k ω' j) ω)
      =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ propensityCondExp sys P m ω * ϕ m k (sys.histL m ω) j := by
  let μ := P.restrict (sys.overlineAZero m); let Z := fun ω ↦ realizedLinearFeature sys ϕ k ω j
  have hZ_int : Integrable Z P := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hΦ_int
  have h_ind : (sys.initTimeEq m).indicator Z =
      fun ω ↦ ϕ m k (sys.histL m ω) j * (sys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) ω := by
    have hϕ_eq : ∀ (ω : Ω) (n : ℕ), n = m →
        (if n < k then ϕ n k (sys.histL n ω) else 0) = ϕ m k (sys.histL m ω) := by
      rintro ω n rfl; exact ite_eq_left_iff.mpr fun hc ↦ absurd hmk hc
    ext ω; by_cases hmem : ω ∈ sys.initTimeEq m
    · simp [hmem, Z, realizedLinearFeature_def, hϕ_eq ω _ (sys.mem_initTimeEq.mp hmem)]
    · simp [hmem]
  have hTm_s := sys.sigmaH_le m _ (sys.measurableSet_initTimeEq_sigmaH hm)
  have h_prod_int : Integrable (fun ω ↦ ϕ m k (sys.histL m ω) j *
      (sys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [← h_ind]; exact hZ_int.integrableOn.indicator hTm_s
  filter_upwards [(condExpOn_overlineAZero_A_sub_events sys hm hZ_int).1,
    condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_weight_coord sys (hϕ_meas m hm k)
      j) h_prod_int ((integrable_const (1 : ℝ)).indicator hTm_s),
    (condExpOn_overlineAZero_one_events sys (P := P) hm).1] with ω h1 h2 hp1
  rw [← h1, h_ind]; change μ[(fun ω' ↦ ϕ m k (sys.histL m ω') j) *
    (sys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) | sys.sigmaL m] ω = _
  rw [h2]; simp only [Pi.mul_apply] at hp1 ⊢; rw [← condExpOn_def, hp1, mul_comm]

/-- Combining binary conditioning with propensity orthogonality on `\overline{A}_{m-1} = 0`. -/
theorem integral_overlineAZero_mul_A_sub_prop_mul_sub_condExp_eq {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (hm : m ≤ K) {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hpMod_m : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) {c Z : Ω → ℝ} (hcm : StronglyMeasurable[sys.sigmaL m] c)
    (hc_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), |c ω| ≤ C)
    (hZ_int : Integrable Z P) :
    ∫ ω in sys.overlineAZero m, c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) *
        (Z ω - condExpOn (sys.overlineAZero m) (sys.sigmaL m) P Z ω) ∂P =
      ∫ ω in sys.overlineAZero m, c ω * propensityCondExp sys P m ω *
        (1 - propensityCondExp sys P m ω) *
        (condExpOn (sys.initTimeEq m) (sys.sigmaL m) P Z ω -
          condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P Z ω) ∂P := by
  obtain ⟨Cc, hCc⟩ := hc_bdd; let μ := P.restrict (sys.overlineAZero m)
  let p_m := propensityCondExp sys P m; let p_c : Ω → ℝ := fun ω ↦ clampUnit (p_m ω)
  let E_all := μ[Z | sys.sigmaL m]; have hm_s := measurableSet_overlineAZero sys m
  have hp_c_m := (measurable_clampUnit_propensity sys P m).stronglyMeasurable
  have hc_mΩ : AEStronglyMeasurable c μ := (hcm.mono (sys.sigmaL_le m)).aestronglyMeasurable
  have hp_ae := clampUnit_propensity_ae_eq sys hpMod_m
  have hE0 : ∫ ω, c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * E_all ω ∂μ = 0 := by
    rw [integral_congr_ae (ae_restrict_of_forall_mem hm_s fun ω hω ↦ show _ =
      (sys.overlineAZero m).indicator (fun ω' ↦ c ω' * E_all ω') ω *
        (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) by simp [hω]; ring)]
    exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hpMod_m
      ((((hcm.mul stronglyMeasurable_condExp).mono le_sup_left).indicator
        (sys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable)
      ((integrable_indicator_iff hm_s).mpr ((integrable_condExp : Integrable E_all μ).bdd_mul
        hc_mΩ hCc))
  have h_bdd_prod : ∀ {g F : Ω → ℝ}, AEStronglyMeasurable g μ → (∀ ω, |g ω| ≤ 1) →
      Integrable F μ → Integrable (fun ω ↦ c ω * g ω * F ω) μ := fun hg hg1 hF ↦
    hF.bdd_mul (hc_mΩ.mul hg) (hCc.mono fun ω hcω ↦ (Real.norm_eq_abs _).trans_le <|
      (abs_mul _ _).trans_le ((mul_le_mul hcω (hg1 ω) (abs_nonneg _)
        ((abs_nonneg _).trans hcω)).trans_eq (mul_one _)))
  have h_mul_int : ∀ {F : Ω → ℝ}, Integrable F μ →
      Integrable (fun ω ↦ c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * F ω) μ :=
    fun hF ↦ (h_bdd_prod ((measurable_boolInd (sys.measurable_A m)).sub
      (hp_c_m.mono (sys.sigmaL_le m)).measurable).aestronglyMeasurable
      (fun ω ↦ abs_boolInd_sub_clampUnit_le_one (sys.A m ω) _) hF).congr
      (hp_ae.mono fun ω hω ↦ by simp only [Pi.sub_apply] at hω ⊢; rw [hω])
  change ∫ ω, c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * (Z ω - E_all ω) ∂μ = _
  rw [show (fun ω ↦ c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * (Z ω - E_all ω)) =
      fun ω ↦ c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * Z ω - c ω *
        (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * E_all ω from funext fun _ ↦ by ring,
    integral_sub (h_mul_int hZ_int.integrableOn) (h_mul_int integrable_condExp), hE0, sub_zero]
  have h_pull : ∀ {S : Set Ω} {g : Ω → ℝ}, MeasurableSet S → StronglyMeasurable[sys.sigmaL m] g →
      (∀ ω, |g ω| ≤ 1) → Integrable (fun ω ↦ c ω * g ω * S.indicator Z ω) μ ∧
        μ[fun ω ↦ c ω * g ω * S.indicator Z ω | sys.sigmaL m] =ᵐ[μ]
          fun ω ↦ c ω * g ω * μ[S.indicator Z | sys.sigmaL m] ω := fun {S g} hS hgm hg1 ↦
    have hint := h_bdd_prod (hgm.mono (sys.sigmaL_le m)).aestronglyMeasurable hg1
      (hZ_int.integrableOn.indicator hS)
    ⟨hint, (condExp_mul_of_stronglyMeasurable_left (hcm.mul hgm) hint
      (hZ_int.integrableOn.indicator hS)).trans (Eventually.of_forall fun _ ↦ rfl)⟩
  obtain ⟨hF1, hP1⟩ := h_pull (sys.sigmaH_le m _ (sys.measurableSet_initTimeEq_sigmaH hm))
    (g := fun ω ↦ 1 - p_c ω) (stronglyMeasurable_const.sub hp_c_m) fun ω ↦ abs_le.mpr
    ⟨by linarith [(clampUnit_mem_Icc (p_m ω)).2], by linarith [(clampUnit_mem_Icc (p_m ω)).1]⟩
  obtain ⟨hF0, hP0⟩ := h_pull (measurableSet_overlineAZero sys (m + 1)) hp_c_m fun ω ↦ abs_le.mpr
    ⟨by linarith [(clampUnit_mem_Icc (p_m ω)).1], (clampUnit_mem_Icc (p_m ω)).2⟩
  have hsplit : (fun ω ↦ c ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) * Z ω) =ᵐ[μ]
      fun ω ↦ c ω * (1 - p_c ω) * (sys.initTimeEq m).indicator Z ω -
        c ω * p_c ω * (sys.overlineAZero (m + 1)).indicator Z ω := by
    filter_upwards [hp_ae, ae_restrict_mem hm_s] with ω hω hm'
    rcases overlineAZero_split_A sys hm hm' with ⟨hA, hm1, hnot⟩ | ⟨hA, hTm, hnot⟩ <;>
      simp [p_c, p_m, *]
  obtain ⟨hce1, hce0⟩ := condExpOn_overlineAZero_A_sub_events sys hm hZ_int
  rw [integral_congr_ae hsplit, integral_sub hF1 hF0,
    ← integral_condExp (μ := μ) (sys.sigmaL_le m)
      (f := fun ω ↦ c ω * (1 - p_c ω) * (sys.initTimeEq m).indicator Z ω),
    ← integral_condExp (μ := μ) (sys.sigmaL_le m)
      (f := fun ω ↦ c ω * p_c ω * (sys.overlineAZero (m + 1)).indicator Z ω),
    ← integral_sub integrable_condExp integrable_condExp]
  refine integral_congr_ae ?_
  filter_upwards [hP1, hP0, hce1, hce0, propensityCondExp_mem_Icc_ae sys m] with ω hp1 hp0 h1 h0 hp
  rw [hp1, hp0, h1, h0]; dsimp only [p_c, p_m]; rw [clampUnit_eq_of_mem_Icc hp]; ring
end CoarseSNMMProcess

section DerivativeAndDeltaBound
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

private def gStarTerm (P : Measure Ω) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  (sys.overlineAZero m).indicator (fun ω' ↦
    ((mimickingHParam sys γ ψ k ω' - outcomeCondExpFn sys P γ ψ m k (sys.histL m ω')) *
      (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω
private lemma estFnGStar_eq_sum_gStarTerm (P : Measure Ω) (γ : SNMMParamFn p Cov)
    (pMod : PropensityFn Cov) (q : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) :
    estFnGStar sys P γ pMod q ψ = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), gStarTerm sys P γ pMod q ψ m k ω := by
  classical
  refine funext fun ω ↦ ?_; rw [estFnGStar_def, estFnGStarModel_def]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    by_cases hmem : ω ∈ sys.overlineAZero m <;> simp [gStarTerm, hmem]

/-- A.e. boundedness of the optimal contrast vector `\vec{\Delta}_m(k)` when `p(m) < 1` a.e.
and the treatment-effect features `\phi_m^k` are a.e. bounded. -/
theorem deltaVecLinearFn_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
        ‖deltaVecLinearFn sys P ϕ m k (sys.histL m ω)‖ ≤ C := fun m hm k hmk hk ↦ by
  obtain ⟨Cϕ, hCϕ⟩ := hϕ_bdd m hm k hmk hk
  obtain ⟨CΦ, hCΦ⟩ := bdd_realizedLinearFeature_of_bdd sys hϕ_bdd hk
  have hce_bdd : ∀ j : Fin p, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      |condExpOn (sys.overlineAZero (m + 1)) (sys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeature sys ϕ k ω' j) ω| ≤ max CΦ 0 := fun j ↦
    sys.ae_restrict_overlineAZero_of_ae_restrict_succ hm (hp_lt_one m hm)
      ((continuous_abs.measurable.comp (stronglyMeasurable_condExpOn _ _ _ _).measurable)
        measurableSet_Iic) (by
      rw [condExpOn_def]
      exact ae_bdd_abs_condExp_of_ae_bdd_abs (m := sys.sigmaL m) (ae_restrict_of_ae
        (hCΦ.mono fun _ hω ↦ (PiLp.norm_apply_le _ j).trans (hω.trans (le_max_left _ _)))))
  refine ⟨√((p : ℝ) * (max Cϕ 0 + max CΦ 0) ^ 2), ?_⟩
  filter_upwards [hCϕ, Filter.eventually_all.mpr hce_bdd] with ω hϕω hceω
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [Real.norm_eq_abs, deltaVecLinearFn_apply]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (ϕ m k (sys.histL m ω) j) _).trans
    (add_le_add ((PiLp.norm_apply_le _ j).trans (hϕω.trans (le_max_left _ _))) (hceω j))) 2

private lemma integrable_overlineAZero_prop_smul {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {B : Ω → ℝ} {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {q_mk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hp : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hBm : AEStronglyMeasurable B (P.restrict (sys.overlineAZero m)))
    (hB_int : Integrable B (P.restrict (sys.overlineAZero m))) (hq_m : Measurable q_mk)
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q_mk (sys.histL m ω)‖ ≤ C) :
    Integrable ((sys.overlineAZero m).indicator fun ω ↦
      (B ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) • q_mk (sys.histL m ω)) P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd; rw [integrable_indicator_iff (measurableSet_overlineAZero sys m)]
  have h_aesm : AEStronglyMeasurable (fun ω ↦ (B ω * (boolInd (sys.A m ω) -
      clampUnit (propensityCondExp sys P m ω))) • q_mk (sys.histL m ω))
      (P.restrict (sys.overlineAZero m)) :=
    (hBm.mul ((measurable_boolInd (sys.measurable_A m)).aestronglyMeasurable.sub
      ((measurable_clampUnit_propensity sys P m).mono (sys.sigmaL_le m)
        le_rfl).aestronglyMeasurable)).smul
      (hq_m.comp (sys.measurable_histL m)).aestronglyMeasurable
  exact ((hB_int.norm.const_mul (max Cq 0)).mono' h_aesm (hCq.mono fun _ hqω ↦
    norm_mul_boolInd_sub_smul_le (hqω.trans (le_max_left Cq 0)))).congr
    ((clampUnit_propensity_ae_eq sys hp).symm.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])

/-- Expected derivative matrix
`-E[\sum_m \sum_{k>m} 1_{\overline{A}_{m-1}=0} p(m)(1-p(m)) q_m^k \vec{\Delta}_m(k)^\top]`. -/
def estGStarDerivMatrix (P : Measure Ω) (ϕ q : WeightFn p Cov) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ -∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
    ∫ ω in sys.overlineAZero m, q m k (sys.histL m ω) i * propensityCondExp sys P m ω *
      (1 - propensityCondExp sys P m ω) * deltaVecLinearFn sys P ϕ m k (sys.histL m ω) j ∂P
lemma estGStarDerivMatrix_apply (P : Measure Ω) (ϕ q : WeightFn p Cov) (i j : Fin p) :
    estGStarDerivMatrix sys P ϕ q i j = -∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), ∫ ω in sys.overlineAZero m,
        q m k (sys.histL m ω) i * propensityCondExp sys P m ω *
          (1 - propensityCondExp sys P m ω) * deltaVecLinearFn sys P ϕ m k (sys.histL m ω) j ∂P :=
  rfl

/-- Global Fréchet derivative of `ψ ↦ E[G^*(ψ, pMod, q)]` for a linear time-varying SNMM
`\gamma^m_{k,\psi}(\overline{l}_m) = \langle \psi, \phi(m, k, \overline{l}_m) \rangle`. -/
theorem hasFDerivAt_integral_estFnGStar {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov}
    (hpMod : IsCorrectPropensityModel sys P pMod) (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hΦ_int : ∀ k ≤ K + 1, Integrable (realizedLinearFeature sys ϕ k) P)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hY_int : ∀ k ≤ K + 1, Integrable (sys.Y k) P) (ψ₀ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun ψ ↦ ∫ ω, estFnGStar sys P (linearGamma ϕ) pMod q ψ ω ∂P)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (estGStarDerivMatrix sys P ϕ q)) ψ₀ := by
  let Φc : Fin p → ℕ → Ω → ℝ := fun j k ω ↦ realizedLinearFeature sys ϕ k ω j
  have hΦc_m : ∀ j, ∀ k ≤ K + 1, Measurable (Φc j k) := fun j k hk ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_realizedLinearFeature sys hϕ_meas hk)
  have hΦc_int : ∀ j, ∀ k ≤ K + 1, Integrable (Φc j k) P :=
    fun j k hk ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hΦ_int k hk)
  let term : (ℕ → Ω → ℝ) → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun B m k ω ↦
    ((sys.overlineAZero m).indicator fun ω' ↦ ((B k ω' - condExpOn (sys.overlineAZero m)
      (sys.sigmaL m) P (B k) ω') * (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) •
      q m k (sys.histL m ω')) ω
  have hterm_int : ∀ {B : ℕ → Ω → ℝ}, (∀ k ≤ K + 1, Measurable (B k)) →
      (∀ k ≤ K + 1, Integrable (B k) P) → ∀ m ∈ Finset.range (K + 1),
      ∀ k ∈ Finset.Icc (m + 1) (K + 1), Integrable (term B m k) P := fun {B} hBm hBint m hm k hk ↦
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
    integrable_overlineAZero_prop_smul sys (hpMod m hmK)
      ((hBm k hk_i.2).aestronglyMeasurable.restrict.sub ((stronglyMeasurable_condExpOn _ _ _
        _).mono (sys.sigmaL_le m)).aestronglyMeasurable)
      ((hBint k hk_i.2).integrableOn.sub (by rw [condExpOn_def]; exact integrable_condExp))
      (hq_meas m hmK k hk_i.1 hk_i.2) (hq_bdd m hmK k hk_i.1 hk_i.2)
  have hD_coord : ∀ i j : Fin p, -(∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), (∫ ω, term (Φc j) m k ω ∂P) i) =
      estGStarDerivMatrix sys P ϕ q i j := fun i j ↦ by
    rw [estGStarDerivMatrix_apply]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
    have hm_s := measurableSet_overlineAZero sys m
    obtain ⟨_, _, hCqi⟩ := ae_bdd_weight_coord sys (hq_bdd m hmK k hk_i.1 hk_i.2) i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hterm_int (hΦc_m j) (hΦc_int j) m hm k hk)
    simp only [EuclideanSpace.coe_proj] at hproj
    rw [← hproj, show (fun ω ↦ term (Φc j) m k ω i) = (sys.overlineAZero m).indicator fun ω' ↦
        q m k (sys.histL m ω') i * (boolInd (sys.A m ω') - pMod m (sys.histL m ω')) *
          (Φc j k ω' - condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (Φc j k) ω') from
        funext fun ω ↦ by by_cases hmem : ω ∈ sys.overlineAZero m <;> simp [term, hmem]; ring,
      integral_indicator hm_s, sys.integral_overlineAZero_mul_A_sub_prop_mul_sub_condExp_eq hmK
        (hpMod m hmK) (stronglyMeasurable_weight_coord sys (hq_meas m hmK k hk_i.1 hk_i.2) i)
        ⟨_, hCqi⟩ (hΦc_int j k hk_i.2)]
    refine setIntegral_congr_ae hm_s (((ae_restrict_iff' hm_s).mp
      (sys.prop_condExpOn_initTimeEq_eq_phi hϕ_meas hmK hk_i.1 (hΦ_int k hk_i.2) j)).mono
      fun ω hω hmem ↦ ?_)
    have hω' := hω hmem; dsimp only [Φc] at *; simp only [deltaVecLinearFn_apply]
    linear_combination q m k (sys.histL m ω) i * (1 - propensityCondExp sys P m ω) * hω'
  let c₀ : EuclideanSpace ℝ (Fin p) :=
    ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1), ∫ ω, term sys.Y m k ω ∂P
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (estGStarDerivMatrix sys P ϕ q)
  have heval : (fun ψ ↦ ∫ ω, estFnGStar sys P (linearGamma ϕ) pMod q ψ ω ∂P) =
      fun ψ ↦ c₀ + D ψ := funext fun ψ ↦ by
    have hH_split : ∀ k ≤ K + 1, mimickingHParam sys (linearGamma ϕ) ψ k =
        sys.Y k - ∑ j : Fin p, ψ j • Φc j k := fun k _ ↦ funext fun ω ↦ by
      simp only [mimickingHParam_linear_eq, Φc, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hpt_mk : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        gStarTerm sys P (linearGamma ϕ) pMod q ψ m k =ᵐ[P]
          fun ω ↦ term sys.Y m k ω - ∑ j : Fin p, ψ j • term (Φc j) m k ω := fun m _ k hk ↦ by
      have hkK := (Finset.mem_Icc.mp hk).2; let μ := P.restrict (sys.overlineAZero m)
      have hsum_int : ∀ j ∈ Finset.univ, Integrable (ψ j • Φc j k) μ :=
        fun j _ ↦ (hΦc_int j k hkK).integrableOn.smul (ψ j)
      have hce_lin : outcomeCondExp sys P (linearGamma ϕ) ψ m k =ᵐ[μ] fun ω ↦
          condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (sys.Y k) ω - ∑ j : Fin p,
            ψ j * condExpOn (sys.overlineAZero m) (sys.sigmaL m) P (Φc j k) ω := by
        rw [outcomeCondExp_def, condExpOn_def, hH_split k hkK]
        refine (condExp_sub (hY_int k hkK).integrableOn (integrable_finsetSum' _ hsum_int)
          _).trans ?_
        filter_upwards [condExp_finsetSum hsum_int (sys.sigmaL m),
          (Filter.eventually_all_finset (Finset.univ : Finset (Fin p))).mpr fun j _ ↦
            condExp_smul (ψ j) (Φc j k) (sys.sigmaL m)] with ω hsum hsm
        simp only [Pi.sub_apply, condExpOn_def]; rw [hsum, Finset.sum_apply]
        exact congrArg (_ - ·) (Finset.sum_congr rfl fun j hj ↦ by
          rw [hsm j hj, Pi.smul_apply, smul_eq_mul])
      filter_upwards [(ae_restrict_iff' (measurableSet_overlineAZero sys m)).mp hce_lin] with ω hω
      by_cases hmem : ω ∈ sys.overlineAZero m
      · have hH_pt := congrFun (hH_split k hkK) ω
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hH_pt
        apply PiLp.ext fun i ↦ ?_
        simp only [gStarTerm, term, Set.indicator_of_mem hmem, PiLp.sub_apply, PiLp.smul_apply,
          WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, outcomeCondExpFn_apply, hω hmem, hH_pt]
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, sub_mul, Finset.sum_mul]; congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [gStarTerm, term, hmem]
    have hYt := hterm_int (fun k _ ↦ sys.measurable_Y k) hY_int
    have hterm : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        Integrable (gStarTerm sys P (linearGamma ϕ) pMod q ψ m k) P ∧
        ∫ ω, gStarTerm sys P (linearGamma ϕ) pMod q ψ m k ω ∂P =
          ∫ ω, term sys.Y m k ω ∂P - ∑ j : Fin p, ψ j • ∫ ω, term (Φc j) m k ω ∂P :=
      fun m hm k hk ↦
        have hΦt : ∀ j, Integrable (fun ω ↦ ψ j • term (Φc j) m k ω) P :=
          fun j ↦ (hterm_int (hΦc_m j) (hΦc_int j) m hm k hk).smul (ψ j)
        ⟨((hYt m hm k hk).sub (integrable_finsetSum _ fun j _ ↦ hΦt j)).congr
          (hpt_mk m hm k hk).symm, by
        rw [integral_congr_ae (hpt_mk m hm k hk), integral_sub (hYt m hm k hk)
          (integrable_finsetSum _ fun j _ ↦ hΦt j), integral_finsetSum _ fun j _ ↦ hΦt j]
        exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ integral_smul (ψ j) _)⟩
    rw [estFnGStar_eq_sum_gStarTerm,
      integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦ (hterm m hm k hk).1,
      Finset.sum_congr rfl fun m hm ↦ by
        rw [integral_finsetSum _ fun k hk ↦ (hterm m hm k hk).1,
          Finset.sum_congr rfl fun k hk ↦ (hterm m hm k hk).2, Finset.sum_sub_distrib,
          Finset.sum_comm], Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [← Finset.smul_sum]; apply PiLp.ext fun i ↦ ?_
    have hD_app : (D ψ) i = ∑ j : Fin p, estGStarDerivMatrix sys P ϕ q i j * ψ j := by
      simp [D, Matrix.mulVec, dotProduct]
    dsimp only [c₀]
    simp only [sub_eq_add_neg, WithLp.ofLp_add, WithLp.ofLp_neg, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hD_app, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [neg_mul_eq_mul_neg, hD_coord i j, mul_comm]
  rw [heval]; exact (D.hasFDerivAt (x := ψ₀)).const_add c₀
end DerivativeAndDeltaBound
end BinaryConditioningAndDeriv

/-! ### 4. Homoscedastic Cross-Second-Moment Identity (`Eq. (\ref{mix})`) -/
section HomoscedasticCrossMoment
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Cross second-moment matrix `E[G^*(\psi, q_1) G^*(\psi, q_2)^\top]`. -/
def estGStarCrossMatrix (P : Measure Ω) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q₁ q₂ : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ ∫ ω, estFnGStar sys P γ pMod q₁ ψ ω i * estFnGStar sys P γ pMod q₂ ψ ω j ∂P
lemma estGStarCrossMatrix_apply (P : Measure Ω) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q₁ q₂ : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    estGStarCrossMatrix sys P γ pMod q₁ q₂ ψ i j =
      ∫ ω, estFnGStar sys P γ pMod q₁ ψ ω i * estFnGStar sys P γ pMod q₂ ψ ω j ∂P := rfl

/-- Second-moment matrix `E[G^*(\psi, q) G^*(\psi, q)^\top]`. -/
def estGStarVarMatrix (P : Measure Ω) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  estGStarCrossMatrix sys P γ pMod q q ψ
lemma estGStarVarMatrix_apply (P : Measure Ω) (γ : SNMMParamFn p Cov) (pMod : PropensityFn Cov)
    (q : WeightFn p Cov) (ψ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    estGStarVarMatrix sys P γ pMod q ψ i j =
      ∫ ω, estFnGStar sys P γ pMod q ψ ω i * estFnGStar sys P γ pMod q ψ ω j ∂P := rfl

private lemma memLp_estFnGStar_term {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q : WeightFn p Cov}
    {ψ : EuclideanSpace ℝ (Fin p)} {m k : ℕ} (hk : k ≤ K + 1)
    (hp_m : (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hγ_m : ∀ j ≤ K, ∀ k', Measurable (γ ψ j k')) (hq_m : Measurable (q m k))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hH_lp : MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (gStarTerm sys P γ pMod q ψ m k) 2 P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd; let μ := P.restrict (sys.overlineAZero m)
  have hB_lp : MemLp (fun ω ↦ mimickingHParam sys γ ψ k ω -
      outcomeCondExpFn sys P γ ψ m k (sys.histL m ω)) 2 μ := by
    simp_rw [outcomeCondExpFn_apply]
    exact (hH_lp.restrict _).sub (MemLp.condExp one_le_two (hH_lp.restrict _))
  have h_aesm : AEStronglyMeasurable (fun ω ↦ ((mimickingHParam sys γ ψ k ω -
      outcomeCondExpFn sys P γ ψ m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω))) •
      q m k (sys.histL m ω)) μ :=
    ((((measurable_mimickingH sys hγ_m hk).sub ((measurable_outcomeCondExpFn sys P γ ψ m k).comp
      (sys.measurable_histL m))).mul ((measurable_boolInd (sys.measurable_A m)).sub
      ((measurable_clampUnit_propensity sys P m).mono (sys.sigmaL_le m) le_rfl))).smul
      (hq_m.comp (sys.measurable_histL m))).aestronglyMeasurable
  exact (memLp_indicator_iff_restrict (measurableSet_overlineAZero sys m).nullMeasurableSet).mpr
    (((hB_lp.norm.const_mul (max Cq 0)).mono' h_aesm (hCq.mono fun _ hω ↦
      norm_mul_boolInd_sub_smul_le (hω.trans (le_max_left Cq 0)))).ae_eq
      ((clampUnit_propensity_ae_eq sys hp_m).mono fun ω hω ↦ by dsimp only at hω ⊢; rw [← hω]))

/-- `L^2(P)` integrability of `estFnGStar` when `H_\psi(k) ∈ L^2(P)` and `q` is a.e. bounded. -/
lemma memLp_estFnGStar_of_ae_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q : WeightFn p Cov}
    {ψ : EuclideanSpace ℝ (Fin p)} (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (estFnGStar sys P γ pMod q ψ) 2 P := by
  rw [estFnGStar_eq_sum_gStarTerm]
  refine memLp_finsetSum _ fun m hm ↦ memLp_finsetSum _ fun k hk ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
  exact memLp_estFnGStar_term sys hk_i.2 (hpMod m hmK) hγ_meas
    (hq_meas m hmK k hk_i.1 hk_i.2) (hq_bdd m hmK k hk_i.1 hk_i.2) (hH_lp k hk_i.2)

private lemma integral_overlineAZero_mul_A_sub_prop_sq {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {g : Ω → ℝ} (hg_mL : StronglyMeasurable[sys.sigmaL m] g)
    (hg_int : Integrable g (P.restrict (sys.overlineAZero m))) :
    ∫ ω, g ω * (boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω)) ^ 2
        ∂(P.restrict (sys.overlineAZero m)) =
      ∫ ω, g ω * propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω)
        ∂(P.restrict (sys.overlineAZero m)) := by
  let μ := P.restrict (sys.overlineAZero m); let p_m := propensityCondExp sys P m
  let p_c : Ω → ℝ := fun ω ↦ clampUnit (p_m ω)
  have hpc_mL : StronglyMeasurable[sys.sigmaL m] p_c :=
    (measurable_clampUnit_propensity sys P m).stronglyMeasurable
  have hg1_mL : StronglyMeasurable[sys.sigmaL m] (fun ω ↦ g ω * (1 - 2 * p_c ω)) :=
    hg_mL.mul (stronglyMeasurable_const.sub (hpc_mL.const_mul 2))
  have h_bdd : ∀ {f : Ω → ℝ}, AEStronglyMeasurable f μ → (∀ ω, |f ω| ≤ 1) →
      Integrable (fun ω ↦ g ω * f ω) μ := fun hfm hf1 ↦
    (hg_int.bdd_mul (c := 1) hfm (Eventually.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le (hf1 ω))).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hg1A_int : Integrable (fun ω ↦ (g ω * (1 - 2 * p_c ω)) * boolInd (sys.A m ω)) μ := by
    simp_rw [mul_assoc]
    refine h_bdd ((((stronglyMeasurable_const (b := (1 : ℝ))).sub (hpc_mL.const_mul 2)).mono
      (sys.sigmaL_le m)).aestronglyMeasurable.mul
      (measurable_boolInd (sys.measurable_A m)).aestronglyMeasurable) fun ω ↦ ?_
    have hp := clampUnit_mem_Icc (p_m ω)
    exact (abs_mul _ _).trans_le ((mul_le_mul (abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩)
      (by rw [abs_of_nonneg (boolInd_nonneg _)]; exact boolInd_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  have hgp_int : Integrable (fun ω ↦ g ω * p_c ω ^ 2) μ :=
    h_bdd (((hpc_mL.mono (sys.sigmaL_le m)).measurable.pow_const 2).aestronglyMeasurable) fun ω ↦ by
      have hp := clampUnit_mem_Icc (p_m ω)
      rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hp.1, hp.2]
  have hceA := condExp_mul_of_stronglyMeasurable_left hg1_mL hg1A_int
    (integrable_boolInd_A sys m).integrableOn
  rw [show (fun ω ↦ g ω * (boolInd (sys.A m ω) - p_c ω) ^ 2) = fun ω ↦
      (g ω * (1 - 2 * p_c ω)) * boolInd (sys.A m ω) + g ω * p_c ω ^ 2 from
      funext fun ω ↦ by rw [boolInd_sub_sq]; ring, integral_add hg1A_int hgp_int,
    show (fun ω ↦ (g ω * (1 - 2 * p_c ω)) * boolInd (sys.A m ω)) =
      (fun ω ↦ g ω * (1 - 2 * p_c ω)) * (fun ω ↦ boolInd (sys.A m ω)) from rfl,
    ← integral_condExp (sys.sigmaL_le m), integral_congr_ae hceA,
    ← integral_add (integrable_condExp.congr hceA) hgp_int]
  refine integral_congr_ae ((propensityCondExp_mem_Icc_ae sys m).mono fun ω hp ↦ ?_)
  simp only [Pi.mul_apply]; change (g ω * (1 - 2 * p_c ω)) * p_m ω + g ω * p_c ω ^ 2 = _
  rw [show p_c ω = p_m ω from clampUnit_eq_of_mem_Icc hp]; ring

section CrossMomentLemmas
variable [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {γ : SNMMParamFn p Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
  (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
  (hmod : IsCorrectSNMMModel sys P γ ψStar)
  (hHH : IsHomoscedastic sys P (mimickingHParam sys γ ψStar))
  (hγ_meas : ∀ j ≤ K, ∀ k', Measurable (γ ψStar j k'))
  (hY0_int : ∀ k' ≤ K + 1, Integrable (sys.Y0 k') P)
  (hYm_int : ∀ m' k', m' < k' → k' ≤ K + 1 → Integrable (sys.Ym m' k') P)
  (hH_lp : ∀ k' ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k') 2 P)

include hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp in
private lemma condExp_mul_sigmaH_ae_eq_sigmaG {m k s : ℕ} (hm : m ≤ K) (hmk : m < k)
    (hk : k ≤ K + 1) (hms : m < s) (hs : s ≤ K + 1) :
    (sys.overlineAZero m).indicator (P[fun ω ↦ mimickingHParam sys γ ψStar k ω *
        mimickingHParam sys γ ψStar s ω | sys.sigmaH m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[fun ω ↦ mimickingHParam sys γ ψStar k ω *
        mimickingHParam sys γ ψStar s ω | sys.sigmaG m]) := by
  have hprod_int := (hH_lp k hk).integrable_mul (hH_lp s hs)
  rw [← ae_eq_restrict_iff_indicator_ae_eq (measurableSet_overlineAZero sys m)]
  exact (condExp_restrict_ae_eq_restrict (sys.sigmaH_le m)
      (sys.measurableSet_overlineAZero_sigmaH m) hprod_int).symm.trans
    (((isHomoscedastic_iff_condExp_mul_eq sys hcons hnuc hmod hγ_meas hY0_int hYm_int
        hH_lp).mp hHH m hm k hmk hk s hms hs).trans
      (condExp_restrict_ae_eq_restrict (sys.sigmaG_le m)
        (sys.measurableSet_overlineAZero_sigmaG m) hprod_int))

include hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp in
private lemma cross_term_eq_zero_of_lt {pMod : PropensityFn Cov} {q₁ q₂ : WeightFn p Cov}
    {m t k s : ℕ} (ht : t < m) (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1) (_hts : t < s)
    (hs : s ≤ K + 1)
    (hpMod_m : (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hpMod_t : (fun ω ↦ pMod t (sys.histL t ω)) =ᵐ[P.restrict (sys.overlineAZero t)]
      propensityCondExp sys P t)
    (hq₁_m : Measurable (q₁ m k))
    (hq₁_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q₁ m k (sys.histL m ω)‖ ≤ C)
    (hq₂_m : Measurable (q₂ t s))
    (hq₂_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero t)), ‖q₂ t s (sys.histL t ω)‖ ≤ C)
    (i j : Fin p) :
    ∫ ω, gStarTerm sys P γ pMod q₁ ψStar m k ω i *
        gStarTerm sys P γ pMod q₂ ψStar t s ω j ∂P = 0 := by
  let H := mimickingHParam sys γ ψStar; let μ := P.restrict (sys.overlineAZero m)
  let e_m := outcomeCondExp sys P γ ψStar m k; let e_t := outcomeCondExp sys P γ ψStar t s
  let p_c_m : Ω → ℝ := fun ω ↦ clampUnit (propensityCondExp sys P m ω)
  let p_c_t : Ω → ℝ := fun ω ↦ clampUnit (propensityCondExp sys P t ω)
  have hm_s := measurableSet_overlineAZero sys m; have hsub := sys.overlineAZero_antitone ht.le
  obtain ⟨C1, hC1_nn, hC1⟩ := ae_bdd_weight_coord sys hq₁_b i
  obtain ⟨C2, _, hC2⟩ := ae_bdd_weight_coord sys hq₂_b j
  have hres_t : ∀ {Q : Ω → Prop}, (∀ᵐ ω ∂(P.restrict (sys.overlineAZero t)), Q ω) →
      ∀ᵐ ω ∂μ, Q ω := fun hQ ↦ (ae_restrict_iff' hm_s).mpr
    (((ae_restrict_iff' (measurableSet_overlineAZero sys t)).mp hQ).mono fun _ h m' ↦ h (hsub m'))
  have hp_ae_m := clampUnit_propensity_ae_eq sys hpMod_m
  let W₁ : Ω → ℝ := fun ω ↦
    q₁ m k (sys.histL m ω) i * q₂ t s (sys.histL t ω) j * (boolInd (sys.A t ω) - p_c_t ω)
  have hLG : sys.sigmaL m ≤ sys.sigmaG m := sys.sigmaG_def m ▸ le_sup_left
  have hLtG : sys.sigmaL t ≤ sys.sigmaG m := (sys.sigmaL_mono ht.le).trans hLG
  have hW₁_mG : StronglyMeasurable[sys.sigmaG m] W₁ :=
    (((stronglyMeasurable_weight_coord sys hq₁_m i).mono hLG).mul
      ((stronglyMeasurable_weight_coord sys hq₂_m j).mono hLtG)).mul
      (((@measurable_boolInd Ω (sys.sigmaG m) (sys.A t) ((sys.measurable_A_sigmaABefore ht).mono
        (sys.sigmaG_def m ▸ le_sup_right) le_rfl)).sub
        ((measurable_clampUnit_propensity sys P t).mono hLtG le_rfl)).stronglyMeasurable)
  have hW₁_bdd : ∀ᵐ ω ∂μ, ‖W₁ ω‖ ≤ C1 * C2 := hC1.mp <| (hres_t hC2).mono fun ω h2 h1 ↦
    (Real.norm_eq_abs _).trans_le <| (abs_mul _ _).trans_le <|
      (mul_le_mul ((abs_mul _ _).trans_le (mul_le_mul h1 h2 (abs_nonneg _) hC1_nn))
        (abs_boolInd_sub_clampUnit_le_one _ _) (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  let W_H := (sys.overlineAZero m).indicator fun ω ↦ W₁ ω * (boolInd (sys.A m ω) - p_c_m ω)
  have hW_H_mH : StronglyMeasurable[sys.sigmaH m] W_H :=
    ((hW₁_mG.mono (sys.sigmaG_le_sigmaH m)).mul ((sys.measurable_boolInd_A_sigmaH m).sub
      ((measurable_clampUnit_propensity sys P m).mono (hLG.trans (sys.sigmaG_le_sigmaH m))
        le_rfl)).stronglyMeasurable).indicator (sys.measurableSet_overlineAZero_sigmaH m)
  have hW_H_bdd : ∀ᵐ ω ∂P, ‖W_H ω‖ ≤ C1 * C2 :=
    ((ae_restrict_iff' hm_s).mp hW₁_bdd).mono fun ω hω ↦ by
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [W_H, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hω hmem)
          (abs_boolInd_sub_clampUnit_le_one _ _) (abs_nonneg _) (by positivity)).trans_eq
            (mul_one _)
      · simp only [W_H, Set.indicator_of_notMem hmem, norm_zero]; positivity
  let D := (sys.overlineAZero m).indicator fun ω ↦ (H k ω - e_m ω) * (H s ω - e_t ω)
  have he_m_lp : MemLp e_m 2 μ := MemLp.condExp one_le_two ((hH_lp k hk).restrict _)
  have he_t_lp : MemLp e_t 2 μ := (MemLp.condExp one_le_two ((hH_lp s hs).restrict
    (sys.overlineAZero t))).mono_measure (Measure.restrict_mono hsub le_rfl)
  have hLHS : (fun ω ↦ gStarTerm sys P γ pMod q₁ ψStar m k ω i *
      gStarTerm sys P γ pMod q₂ ψStar t s ω j) =ᵐ[P] fun ω ↦ W_H ω * D ω := by
    filter_upwards [(ae_restrict_iff' hm_s).mp hp_ae_m,
      (ae_restrict_iff' hm_s).mp (hres_t (clampUnit_propensity_ae_eq sys hpMod_t))] with ω hm' ht'
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [gStarTerm, Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub hmem), W_H, W₁,
        D, PiLp.smul_apply, smul_eq_mul, outcomeCondExpFn_apply, hm' hmem, ht' hmem]; ring
    · simp [gStarTerm, Set.indicator_of_notMem hmem, W_H, D]
  have he_m_mG : StronglyMeasurable[sys.sigmaG m] e_m := stronglyMeasurable_condExp.mono hLG
  have he_t_mG : StronglyMeasurable[sys.sigmaG m] e_t := stronglyMeasurable_condExp.mono hLtG
  have mSG := sys.measurableSet_overlineAZero_sigmaG m
  have hWT_int : ∀ {T : Ω → ℝ}, Integrable T P → Integrable (fun ω ↦ W_H ω * T ω) P :=
    fun hT ↦ hT.bdd_mul (hW_H_mH.mono (sys.sigmaH_le m)).aestronglyMeasurable hW_H_bdd
  have hzero_term : ∀ {T S_G : Ω → ℝ}, Integrable T P → StronglyMeasurable[sys.sigmaG m] S_G →
      Integrable S_G P → P[T | sys.sigmaH m] =ᵐ[P] S_G → ∫ ω, W_H ω * T ω ∂P = 0 := by
    intro T S_G hT hSG_m hSG_int hce
    have hrew : (fun ω ↦ W_H ω * P[T | sys.sigmaH m] ω) =ᵐ[P] (sys.overlineAZero m).indicator
        fun ω ↦ (sys.overlineAZero m).indicator (fun ω' ↦ W₁ ω' * S_G ω') ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) := by
      filter_upwards [hce, (ae_restrict_iff' hm_s).mp hp_ae_m] with ω h1 h2
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem, W_H, p_c_m] at h1 ⊢; rw [h1, h2 hmem]; ring
      · simp [W_H, Set.indicator_of_notMem hmem]
    rw [show (fun ω ↦ W_H ω * T ω) = W_H * T from rfl, ← integral_condExp (sys.sigmaH_le m),
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW_H_mH
        (hT.bdd_mul (hW_H_mH.mono (sys.sigmaH_le m)).aestronglyMeasurable hW_H_bdd) hT),
      integral_congr_ae (hrew.mono fun ω hω ↦ by simpa only [Pi.mul_apply] using hω),
      integral_indicator hm_s]
    exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hpMod_m
      ((hW₁_mG.mul hSG_m).indicator mSG).aestronglyMeasurable ((integrable_indicator_iff hm_s).mpr
        (hSG_int.integrableOn.bdd_mul
          (hW₁_mG.mono (sys.sigmaG_le m)).aestronglyMeasurable.restrict hW₁_bdd))
  have hzero_indG : ∀ {F : Ω → ℝ}, StronglyMeasurable[sys.sigmaG m] F →
      Integrable ((sys.overlineAZero m).indicator F) P →
      ∫ ω, W_H ω * (sys.overlineAZero m).indicator F ω ∂P = 0 := fun hFm hFint ↦
    hzero_term hFint (hFm.indicator mSG) hFint (EventuallyEq.of_eq (condExp_of_stronglyMeasurable
      (sys.sigmaH_le m) ((hFm.indicator mSG).mono (sys.sigmaG_le_sigmaH m)) hFint))
  have hzero_FH : ∀ {F : Ω → ℝ} {k' : ℕ}, StronglyMeasurable[sys.sigmaG m] F → MemLp F 2 μ →
      m < k' → k' ≤ K + 1 → Integrable ((sys.overlineAZero m).indicator F * H k') P ∧
        ∫ ω, W_H ω * ((sys.overlineAZero m).indicator F * H k') ω ∂P = 0 := by
    intro F k' hFm hFlp hmk' hk'
    have hFint : Integrable ((sys.overlineAZero m).indicator F * H k') P := by
      rw [show (sys.overlineAZero m).indicator F * H k' = (sys.overlineAZero m).indicator
          fun ω ↦ F ω * H k' ω from funext fun ω ↦ by by_cases h : ω ∈ sys.overlineAZero m <;>
        simp [h]]
      exact (integrable_indicator_iff hm_s).mpr (hFlp.integrable_mul ((hH_lp k' hk').restrict _))
    have hHk'_int := (hH_lp k' hk').integrable one_le_two
    have hmim := mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae sys hcons hnuc hmod hγ_meas hm hmk' hk'
      (hY0_int k' hk') (fun j' _ hjk ↦ hYm_int j' k' hjk hk') hHk'_int
    have hce : P[(sys.overlineAZero m).indicator F * H k' | sys.sigmaH m] =ᵐ[P]
        (sys.overlineAZero m).indicator F * P[sys.Y0 k' | sys.sigmaG m] := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left
        ((hFm.indicator mSG).mono (sys.sigmaG_le_sigmaH m)) hFint hHk'_int, hmim] with ω h1 h2
      simp only [Pi.mul_apply] at h1 ⊢; rw [h1]
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem] at h2 ⊢; rw [h2]
      · simp [hmem]
    exact ⟨hFint, hzero_term hFint ((hFm.indicator mSG).mul stronglyMeasurable_condExp)
      (integrable_condExp.congr hce) hce⟩
  rw [integral_congr_ae hLHS]; by_cases hms : m < s
  · have hD₁_int : Integrable ((sys.overlineAZero m).indicator fun ω ↦ H k ω * H s ω) P :=
      ((hH_lp k hk).integrable_mul (hH_lp s hs)).indicator hm_s
    have hD₁_ce := (condExp_indicator ((hH_lp k hk).integrable_mul (hH_lp s hs))
      (sys.measurableSet_overlineAZero_sigmaH m)).trans (condExp_mul_sigmaH_ae_eq_sigmaG sys hcons
        hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp hm hmk hk hms hs)
    have hD₁_z := hzero_term hD₁_int (stronglyMeasurable_condExp.indicator mSG)
      (integrable_condExp.congr hD₁_ce) hD₁_ce
    obtain ⟨hFk_int, hFk_z⟩ := hzero_FH he_t_mG he_t_lp hmk hk
    obtain ⟨hFs_int, hFs_z⟩ := hzero_FH he_m_mG he_m_lp hms hs
    have hD₃_int : Integrable ((sys.overlineAZero m).indicator (e_m * e_t)) P :=
      (integrable_indicator_iff hm_s).mpr (he_m_lp.integrable_mul he_t_lp)
    have hD₃_z := hzero_indG (he_m_mG.mul he_t_mG) hD₃_int
    have hL1 : Integrable (fun ω ↦ W_H ω * ((sys.overlineAZero m).indicator fun ω ↦
        H k ω * H s ω) ω - W_H ω * ((sys.overlineAZero m).indicator e_t * H k) ω) P :=
      (hWT_int hD₁_int).sub (hWT_int hFk_int)
    have hL2 : Integrable (fun ω ↦ W_H ω * ((sys.overlineAZero m).indicator e_m * H s) ω -
        W_H ω * (sys.overlineAZero m).indicator (e_m * e_t) ω) P :=
      (hWT_int hFs_int).sub (hWT_int hD₃_int)
    rw [show (fun ω ↦ W_H ω * D ω) = fun ω ↦
        (W_H ω * ((sys.overlineAZero m).indicator fun ω ↦ H k ω * H s ω) ω -
          W_H ω * ((sys.overlineAZero m).indicator e_t * H k) ω) -
        (W_H ω * ((sys.overlineAZero m).indicator e_m * H s) ω -
          W_H ω * (sys.overlineAZero m).indicator (e_m * e_t) ω) from funext fun ω ↦ by
      by_cases hmem : ω ∈ sys.overlineAZero m <;> simp [D, hmem]; ring,
      integral_sub hL1 hL2, integral_sub (hWT_int hD₁_int) (hWT_int hFk_int),
      integral_sub (hWT_int hFs_int) (hWT_int hD₃_int), hD₁_z, hFk_z, hFs_z, hD₃_z]
    ring
  · have hYs_mem : ∀ ω ∈ sys.overlineAZero m, mimickingHParam sys γ ψStar s ω = sys.Y s ω :=
      fun ω hmem ↦ mimickingH_of_initTime_ge sys (γ ψStar) ((Nat.le_of_not_lt hms).trans
        ((sys.mem_overlineAZero_iff_le_initTime (hm.trans (Nat.le_succ K))).mp hmem))
    have hYs_mG : StronglyMeasurable[sys.sigmaG m] (sys.Y s) :=
      ((sys.measurable_Y_sigmaL (Nat.le_of_not_lt hms)).mono hLG le_rfl).stronglyMeasurable
    have hdiff_ae : (fun ω ↦ sys.Y s ω - e_t ω) =ᵐ[μ] fun ω ↦ H s ω - e_t ω :=
      (ae_restrict_iff' hm_s).mpr (Eventually.of_forall fun ω hm' ↦ by simp [H, hYs_mem ω hm'])
    obtain ⟨hFk_int, hFk_z⟩ := hzero_FH (hYs_mG.sub he_t_mG)
      ((((hH_lp s hs).restrict _).sub he_t_lp).ae_eq hdiff_ae.symm) hmk hk
    have hFe_int : Integrable ((sys.overlineAZero m).indicator ((sys.Y s - e_t) * e_m)) P :=
      (integrable_indicator_iff hm_s).mpr
        (((((hH_lp s hs).restrict _).sub he_t_lp).integrable_mul he_m_lp).congr
          (hdiff_ae.symm.mono fun ω hω ↦ by
            simp only [Pi.mul_apply, Pi.sub_apply] at hω ⊢; rw [hω]))
    have hFe_z := hzero_indG ((hYs_mG.sub he_t_mG).mul he_m_mG) hFe_int
    rw [show (fun ω ↦ W_H ω * D ω) = fun ω ↦
        W_H ω * ((sys.overlineAZero m).indicator (sys.Y s - e_t) * H k) ω -
        W_H ω * (sys.overlineAZero m).indicator ((sys.Y s - e_t) * e_m) ω from funext fun ω ↦
      (by by_cases hmem : ω ∈ sys.overlineAZero m; · simp [D, H, hmem, hYs_mem]; ring
          · simp [D, hmem]),
      integral_sub (hWT_int hFk_int) (hWT_int hFe_int), hFk_z, hFe_z, sub_zero]

include hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp in
private lemma diag_term_eq {pMod : PropensityFn Cov} {q₁ q₂ : WeightFn p Cov} {m k s : ℕ}
    (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1) (hms : m < s) (hs : s ≤ K + 1)
    (hpMod_m : (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hq₁_m : Measurable (q₁ m k))
    (hq₁_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q₁ m k (sys.histL m ω)‖ ≤ C)
    (hq₂_m : Measurable (q₂ m s))
    (hq₂_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q₂ m s (sys.histL m ω)‖ ≤ C)
    (i j : Fin p) :
    ∫ ω, gStarTerm sys P γ pMod q₁ ψStar m k ω i *
        gStarTerm sys P γ pMod q₂ ψStar m s ω j ∂P =
      ∫ ω in sys.overlineAZero m, q₁ m k (sys.histL m ω) i * q₂ m s (sys.histL m ω) j *
        propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
        condCovH sys P (mimickingHParam sys γ ψStar) m k s ω ∂P := by
  let H := mimickingHParam sys γ ψStar; let μ := P.restrict (sys.overlineAZero m)
  let e_mk := outcomeCondExp sys P γ ψStar m k; let e_ms := outcomeCondExp sys P γ ψStar m s
  let p_c : Ω → ℝ := fun ω ↦ clampUnit (propensityCondExp sys P m ω)
  have hm_s := measurableSet_overlineAZero sys m
  have hmLA_le : sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance ≤
      ‹MeasurableSpace Ω› := sup_le (sys.sigmaL_le m) (sys.measurable_A m).comap_le
  obtain ⟨C1, hC1_nn, hC1⟩ := ae_bdd_weight_coord sys hq₁_b i
  obtain ⟨C2, _, hC2⟩ := ae_bdd_weight_coord sys hq₂_b j
  let c : Ω → ℝ := fun ω ↦ q₁ m k (sys.histL m ω) i * q₂ m s (sys.histL m ω) j
  have hc_mL : StronglyMeasurable[sys.sigmaL m] c :=
    (stronglyMeasurable_weight_coord sys hq₁_m i).mul (stronglyMeasurable_weight_coord sys hq₂_m j)
  have hc_bdd : ∀ᵐ ω ∂μ, |c ω| ≤ C1 * C2 :=
    hC1.mp (hC2.mono fun ω h2 h1 ↦ (abs_mul _ _).trans_le (mul_le_mul h1 h2 (abs_nonneg _) hC1_nn))
  let W : Ω → ℝ := fun ω ↦ c ω * (boolInd (sys.A m ω) - p_c ω) ^ 2
  have hc_mLA : StronglyMeasurable[sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance]
      c := hc_mL.mono le_sup_left
  have hW_mLA : StronglyMeasurable[sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance]
      W := hc_mLA.mul (((@measurable_boolInd Ω
    (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) (sys.A m)
    (Measurable.of_comap_le le_sup_right)).sub
      ((measurable_clampUnit_propensity sys P m).mono le_sup_left le_rfl)).pow_const
        2).stronglyMeasurable
  have hW_bdd : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ C1 * C2 := hc_bdd.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have hab := abs_le.mp (abs_boolInd_sub_clampUnit_le_one (sys.A m ω)
      (propensityCondExp sys P m ω))
    exact (mul_le_mul hω (by nlinarith) (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hLHS : (fun ω ↦ gStarTerm sys P γ pMod q₁ ψStar m k ω i *
      gStarTerm sys P γ pMod q₂ ψStar m s ω j) =ᵐ[P]
      (sys.overlineAZero m).indicator fun ω ↦ W ω * ((H k ω - e_mk ω) * (H s ω - e_ms ω)) := by
    filter_upwards [(ae_restrict_iff' hm_s).mp (clampUnit_propensity_ae_eq sys hpMod_m)] with ω hω
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [gStarTerm, Set.indicator_of_mem hmem, W, c, PiLp.smul_apply, smul_eq_mul,
        outcomeCondExpFn_apply, hω hmem]; ring
    · simp [gStarTerm, Set.indicator_of_notMem hmem]
  have hprod_int : Integrable (fun ω ↦ (H k ω - e_mk ω) * (H s ω - e_ms ω)) μ :=
    (((hH_lp k hk).restrict _).sub (MemLp.condExp one_le_two ((hH_lp k hk).restrict
      _))).integrable_mul (((hH_lp s hs).restrict _).sub (MemLp.condExp one_le_two
        ((hH_lp s hs).restrict _)))
  have hce_mean : ∀ {k' : ℕ}, m < k' → k' ≤ K + 1 →
      μ[H k' | sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance] =ᵐ[μ]
        outcomeCondExp sys P γ ψStar m k' := fun {k'} hmk' hk' ↦
    have hHk'_int := (hH_lp k' hk').integrable one_le_two
    ((ae_eq_restrict_iff_indicator_ae_eq hm_s).mpr
      (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq sys (P := P) m hHk'_int)).trans
      (outcomeCondExp_ae_eq_condExp_sigmaH sys hcons hnuc hmod hγ_meas hm hmk' hk'
        (hY0_int k' hk') (fun j' _ hjk' ↦ hYm_int j' k' hjk' hk') hHk'_int).symm
  have hce_mul : μ[H k * H s |
        sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance] =ᵐ[μ]
      μ[H k * H s | sys.sigmaL m] :=
    have hmul_int := (hH_lp k hk).integrable_mul (hH_lp s hs)
    ((ae_eq_restrict_iff_indicator_ae_eq hm_s).mpr
        (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq sys (P := P) m hmul_int)).trans
      (((ae_eq_restrict_iff_indicator_ae_eq hm_s).mpr (condExp_mul_sigmaH_ae_eq_sigmaG sys hcons
          hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp hm hmk hk hms hs)).trans
        ((ae_eq_restrict_iff_indicator_ae_eq hm_s).mpr
          (condExpOn_overlineAZero_sigmaL_indicator_ae_eq sys (P := P) m hmul_int)).symm)
  have hce_cov : μ[fun ω ↦ (H k ω - e_mk ω) * (H s ω - e_ms ω) |
        sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance] =ᵐ[μ]
      condCovH sys P H m k s := by
    have hHk_m := (hH_lp k hk).restrict (sys.overlineAZero m)
    have hHs_m := (hH_lp s hs).restrict (sys.overlineAZero m)
    refine (show μ[fun ω ↦ (H k ω - e_mk ω) * (H s ω - e_ms ω) |
        sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance] =ᵐ[μ]
      cov[H k, H s; μ | sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance] from by
      rw [condCov_def]; refine condExp_congr_ae ?_
      filter_upwards [hce_mean hmk hk, hce_mean hms hs] with ω hkω hsω
      simp only [Pi.mul_apply, Pi.sub_apply, hkω, hsω]; rfl).trans ?_
    filter_upwards [condCov_ae_eq_condExp_mul_sub_mul_condExp hmLA_le hHk_m hHs_m,
      condCov_ae_eq_condExp_mul_sub_mul_condExp (sys.sigmaL_le m) hHk_m hHs_m,
      hce_mul, hce_mean hmk hk, hce_mean hms hs] with ω hL hR hmul hkω hsω
    simp only [condCovH_def, Pi.sub_apply, Pi.mul_apply] at hL hR ⊢
    change μ[H k * H s | _] ω = μ[H k * H s | _] ω at hmul
    rw [hL, hR, hmul]; change _ - μ[H k | _] ω * μ[H s | _] ω = _ - e_mk ω * e_ms ω
    rw [hkω, hsω]
  have hstep1 : ∫ ω, W ω * ((H k ω - e_mk ω) * (H s ω - e_ms ω)) ∂μ =
      ∫ ω, (c ω * condCovH sys P H m k s ω) * (boolInd (sys.A m ω) - p_c ω) ^ 2 ∂μ := by
    rw [show (fun ω ↦ W ω * ((H k ω - e_mk ω) * (H s ω - e_ms ω))) =
        W * fun ω ↦ (H k ω - e_mk ω) * (H s ω - e_ms ω) from rfl, ← integral_condExp hmLA_le,
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW_mLA
        (hprod_int.bdd_mul (hW_mLA.mono hmLA_le).aestronglyMeasurable hW_bdd) hprod_int)]
    exact integral_congr_ae (hce_cov.mono fun ω hω ↦ by simp only [Pi.mul_apply, W, hω]; ring)
  have hstep2 := integral_overlineAZero_mul_A_sub_prop_sq sys
    (hc_mL.mul (stronglyMeasurable_condCov (X := H k) (Y := H s)))
    ((integrable_condCov (X := H k) (Y := H s)).bdd_mul
      (hc_mL.mono (sys.sigmaL_le m)).aestronglyMeasurable
      (hc_bdd.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω))
  rw [integral_congr_ae hLHS, integral_indicator hm_s]
  change ∫ ω, W ω * ((H k ω - e_mk ω) * (H s ω - e_ms ω)) ∂μ = _
  exact hstep1.trans (hstep2.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ by
    simp only [Pi.mul_apply, condCovH_def]; dsimp only [c, H]; ring)))

end CrossMomentLemmas

/-- Cross second-moment identity (`Webapp_opt_arxiv.tex` Eq. `(\ref{mix})`, L294–350, fixing
the spurious minus sign in L346) under homoscedasticity, consistency, no unmeasured confounding,
and correct model specification. -/
theorem estGStarCrossMatrix_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q₁ q₂ : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys γ ψStar))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq₁_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₁ m k))
    (hq₁_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q₁ m k (sys.histL m ω)‖ ≤ C)
    (hq₂_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q₂ m k))
    (hq₂_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q₂ m k (sys.histL m ω)‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) (i j : Fin p) :
    estGStarCrossMatrix sys P γ pMod q₁ q₂ ψStar i j =
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        ∑ s ∈ Finset.Icc (m + 1) (K + 1), ∫ ω in sys.overlineAZero m,
          q₁ m k (sys.histL m ω) i * q₂ m s (sys.histL m ω) j *
            propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
            condCovH sys P (mimickingHParam sys γ ψStar) m k s ω ∂P := by
  have hterm_lp : ∀ q' : WeightFn p Cov,
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q' m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q' m k (sys.histL m ω)‖ ≤ C) →
      ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        MemLp (gStarTerm sys P γ pMod q' ψStar m k) 2 P := fun q' hqm hqb m hm k hk ↦
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
    memLp_estFnGStar_term sys hk_i.2 (hpMod m hmK) hγ_meas (hqm m hmK k hk_i.1 hk_i.2)
      (hqb m hmK k hk_i.1 hk_i.2) (hH_lp k hk_i.2)
  have hprod_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      ∀ t ∈ Finset.range (K + 1), ∀ s ∈ Finset.Icc (t + 1) (K + 1), Integrable (fun ω ↦
        gStarTerm sys P γ pMod q₁ ψStar m k ω i * gStarTerm sys P γ pMod q₂ ψStar t s ω j) P :=
    fun m hm k hk t ht s hs ↦ (memLp_coord (hterm_lp q₁ hq₁_meas hq₁_bdd m hm k hk)
      i).integrable_mul (memLp_coord (hterm_lp q₂ hq₂_meas hq₂_bdd t ht s hs) j)
  rw [estGStarCrossMatrix_apply, show (fun ω ↦ estFnGStar sys P γ pMod q₁ ψStar ω i *
      estFnGStar sys P γ pMod q₂ ψStar ω j) = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), ∑ t ∈ Finset.range (K + 1),
      ∑ s ∈ Finset.Icc (t + 1) (K + 1), gStarTerm sys P γ pMod q₁ ψStar m k ω i *
        gStarTerm sys P γ pMod q₂ ψStar t s ω j from funext fun ω ↦ by
    simp only [estFnGStar_eq_sum_gStarTerm, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ Finset.mul_sum _ _ _,
    integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦
      integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ (hprod_int m hm k hk t ht)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ fun t ht ↦
    integrable_finsetSum _ (hprod_int m hm k hk t ht)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; have hk_i := Finset.mem_Icc.mp hk
  rw [integral_finsetSum _ fun t ht ↦ integrable_finsetSum _ (hprod_int m hm k hk t ht),
    Finset.sum_eq_single m (fun t ht hne ↦ ?_) (fun hnot ↦ absurd hm hnot)]
  · rw [integral_finsetSum _ (hprod_int m hm k hk m hm)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_; have hs_i := Finset.mem_Icc.mp hs
    exact diag_term_eq sys hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp hmK hk_i.1 hk_i.2
      hs_i.1 hs_i.2 (hpMod m hmK) (hq₁_meas m hmK k hk_i.1 hk_i.2)
      (hq₁_bdd m hmK k hk_i.1 hk_i.2) (hq₂_meas m hmK s hs_i.1 hs_i.2)
      (hq₂_bdd m hmK s hs_i.1 hs_i.2) i j
  · have htK := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [integral_finsetSum _ (hprod_int m hm k hk t ht)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_; have hs_i := Finset.mem_Icc.mp hs
    rcases lt_or_gt_of_ne hne with htm | hmt
    · exact cross_term_eq_zero_of_lt sys hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp htm hmK
        hk_i.1 hk_i.2 hs_i.1 hs_i.2 (hpMod m hmK) (hpMod t htK) (hq₁_meas m hmK k hk_i.1 hk_i.2)
        (hq₁_bdd m hmK k hk_i.1 hk_i.2) (hq₂_meas t htK s hs_i.1 hs_i.2)
        (hq₂_bdd t htK s hs_i.1 hs_i.2) i j
    · simp_rw [mul_comm (gStarTerm sys P γ pMod q₁ ψStar m k _ i)]
      exact cross_term_eq_zero_of_lt sys hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp hmt htK
        hs_i.1 hs_i.2 hk_i.1 hk_i.2 (hpMod t htK) (hpMod m hmK) (hq₂_meas t htK s hs_i.1 hs_i.2)
        (hq₂_bdd t htK s hs_i.1 hs_i.2) (hq₁_meas m hmK k hk_i.1 hk_i.2)
        (hq₁_bdd m hmK k hk_i.1 hk_i.2) j i

end HomoscedasticCrossMoment

end Papers.arxiv_2106_12677

end
