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

public import Papers.arxiv_2106_12677.OptimalCov
public import Papers.arxiv_2106_12677.TwoStepNuisance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Optimal Estimating Equations for Longitudinal Coarse SNMMs (`Theorem \ref{qoptHH2}`)

Formalization under standard Lean axioms of §6.2–§6.4 (`Theorem \ref{qoptHH2}`, Kronecker
block-covariance inverse and generalized inverse on p. 602, and row-deletion submodels) and
Web-Appendix A (`Webapp_opt_arxiv.tex` Eq. `(\ref{opteq})`, lines 352–366) of Judith J. Lok,
*Optimal estimation of coarse structural nested mean models with application to initiating ART in
HIV infected patients* (`arXiv:2106.12677`).

## Main declarations

* §1 (`CovarianceMatrixAndQOpt`): `gammaCovMatrix`, `blockCovMatrix`, `blockCovMatrix_genInv`,
  `blockCovMatrix_inv`, `deltaBlockVec`, `qOptLinear`, `qOptLinear_bdd`, `qOptLinear_solves_ae`.
* §2 (`GeneralOptimalEstimators`, Theorem `\ref{qoptHH2}`): `integral_estFnGStar_eq_zero_of_ae_bdd`,
  `qoptHH2_optimality_eq_of_eq`, `qoptHH2_sandwichVar_le_of_eq`,
  `qoptHH2_kronecker_genInv_optimality`, `qoptHH2_optimality_eq`, `qoptHH2_sandwichVar_le`,
  `deltaVecLinearFn_submodel`, `qOptLinear_submodel`, `qoptHH2_submodel`.

## Formalization Notes

See `Webapp_opt_arxiv.tex` L342–350 (spurious leading minus sign in cross-moment derivation
following Eq. `(\ref{mix})`) recorded in `README.md#formalization-notes` and demonstrated on
`sysW` in `WitnessErrata.lean` (`erratum_webapp_mix_sign_longitudinal`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix Kronecker

namespace Papers.arxiv_2106_12677

/-! ### 1. Conditional Covariance Matrix `\Gamma^m`, Kronecker Block Form, and `qOptLinear` -/
section CovarianceMatrixAndQOpt
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- `(K + 1 - m) × (K + 1 - m)` conditional covariance matrix `\Gamma^m_{k,s}` indexed by
`Fin (K + 1 - m)` corresponding to `k, s ∈ {m + 1, ..., K + 1}`. -/
def gammaCovMatrix (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    Matrix (Fin (K + 1 - m)) (Fin (K + 1 - m)) ℝ :=
  fun t u ↦ condCovHFn sys P H m (m + 1 + t.1) (m + 1 + u.1) hl

lemma gammaCovMatrix_apply (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov)
    (t u : Fin (K + 1 - m)) :
    gammaCovMatrix sys P H m hl t u = condCovHFn sys P H m (m + 1 + t.1) (m + 1 + u.1) hl := rfl

lemma measurable_gammaCovMatrix (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) :
    Measurable (gammaCovMatrix sys P H m) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ measurable_condCovHFn sys P H m _ _

lemma gammaCovMatrix_eq_condCovH (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω)
    (t u : Fin (K + 1 - m)) :
    gammaCovMatrix sys P H m (sys.histL m ω) t u =
      condCovH sys P H m (m + 1 + t.1) (m + 1 + u.1) ω :=
  (congrFun (condCovH_eq_comp sys P H m _ _).symm ω : _)

lemma gammaCovMatrix_transpose_histL (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    (gammaCovMatrix sys P H m (sys.histL m ω)).transpose =
      gammaCovMatrix sys P H m (sys.histL m ω) := by
  ext t u
  rw [Matrix.transpose_apply, gammaCovMatrix_eq_condCovH, gammaCovMatrix_eq_condCovH,
    condCovH_def, condCovH_def, condCov_comm]

/-- Kronecker block covariance matrix `\Gamma^m ⊗ I_p = cov_m[H I_p | \overline{L}_m,
\overline{A}_{m-1} = 0]` (`Theorem \ref{qoptHH}`). -/
def blockCovMatrix (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    Matrix (Fin (K + 1 - m) × Fin p) (Fin (K + 1 - m) × Fin p) ℝ :=
  gammaCovMatrix sys P H m hl ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)

lemma blockCovMatrix_def (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    blockCovMatrix sys P H m hl =
      gammaCovMatrix sys P H m hl ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) := rfl

/-- Generalized-inverse identity on p. 602: `(Γ^m ⊗ I_p)(G^m ⊗ I_p)(Γ^m ⊗ I_p) = Γ^m ⊗ I_p`
whenever `Γ^m G^m Γ^m = Γ^m`. -/
lemma blockCovMatrix_genInv (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov)
    {G : Matrix (Fin (K + 1 - m)) (Fin (K + 1 - m)) ℝ}
    (hAGA : gammaCovMatrix sys P H m hl * G * gammaCovMatrix sys P H m hl =
      gammaCovMatrix sys P H m hl) :
    blockCovMatrix sys P H m hl * (G ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
        blockCovMatrix sys P H m hl = blockCovMatrix sys P H m hl :=
  kronecker_one_genInv hAGA

/-- Block inverse identity on p. 602: `(Γ^m ⊗ I_p)^{-1} = (Γ^m)^{-1} ⊗ I_p`. -/
lemma blockCovMatrix_inv (P : Measure Ω) (H : ℕ → Ω → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov)
    (hDet : IsUnit (gammaCovMatrix sys P H m hl).det) :
    (blockCovMatrix sys P H m hl)⁻¹ =
      (gammaCovMatrix sys P H m hl)⁻¹ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ) :=
  kronecker_one_inv hDet

/-- Stacked optimal score contrast vector `(\vec{\Delta}_m(m+1), ..., \vec{\Delta}_m(K+1))`. -/
def deltaBlockVec (P : Measure Ω) (ϕ : WeightFn p Cov) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    Fin (K + 1 - m) × Fin p → ℝ :=
  fun ti ↦ deltaVecLinearFn sys P ϕ m (m + 1 + ti.1.1) hl ti.2

/-- Explicit optimal estimating-equation weight `qOptLinear = (Γ^m)^{-1} Δ^m` defined via the
matrix inverse of `gammaCovMatrix`. -/
def qOptLinear (P : Measure Ω) (H : ℕ → Ω → ℝ) (ϕ : WeightFn p Cov) : WeightFn p Cov :=
  fun m k hl ↦ if h : m < k ∧ k ≤ K + 1 then
    let t : Fin (K + 1 - m) := ⟨k - (m + 1), by omega⟩
    WithLp.toLp 2 fun i : Fin p ↦ ∑ u : Fin (K + 1 - m),
      (gammaCovMatrix sys P H m hl)⁻¹ t u * deltaVecLinearFn sys P ϕ m (m + 1 + u.1) hl i
  else 0

lemma qOptLinear_apply (P : Measure Ω) (H : ℕ → Ω → ℝ) (ϕ : WeightFn p Cov) {m k : ℕ}
    (hmk : m < k) (hk : k ≤ K + 1) (hl : Fin (m + 1) → Cov) (i : Fin p) :
    qOptLinear sys P H ϕ m k hl i = ∑ u : Fin (K + 1 - m),
      (gammaCovMatrix sys P H m hl)⁻¹ ⟨k - (m + 1), by omega⟩ u *
        deltaVecLinearFn sys P ϕ m (m + 1 + u.1) hl i := by
  dsimp only [qOptLinear]
  split_ifs with hc
  · rfl
  · exact absurd ⟨hmk, hk⟩ hc

lemma measurable_qOptLinear (P : Measure Ω) (H : ℕ → Ω → ℝ) {ϕ : WeightFn p Cov}
    (hϕ : ∀ m ≤ K, ∀ k, Measurable (ϕ m k)) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOptLinear sys P H ϕ m k) :=
  fun m _ k hmk hk ↦ by
    have hfn : qOptLinear sys P H ϕ m k = fun hl ↦ WithLp.toLp 2 fun i : Fin p ↦
        ∑ u : Fin (K + 1 - m), (gammaCovMatrix sys P H m hl)⁻¹ ⟨k - (m + 1), by omega⟩ u *
          deltaVecLinearFn sys P ϕ m (m + 1 + u.1) hl i := by
      funext hl; dsimp only [qOptLinear]; split_ifs with hc
      · rfl
      · exact absurd ⟨hmk, hk⟩ hc
    rw [hfn]
    refine (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum _ fun u _ ↦ ?_)
    have hinv_ij := ((Matrix.measurable_iff.mp
      (measurable_matrix_inv.comp (measurable_gammaCovMatrix sys P H m)))
      ⟨k - (m + 1), by omega⟩ u)
    have hdel_i := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (measurable_deltaVecLinearFn sys P (hϕ m (by omega) (m + 1 + u.1)))
    exact hinv_ij.mul hdel_i

lemma kronecker_blockCovMatrix_mulVec_qOptLinear (P : Measure Ω) (H : ℕ → Ω → ℝ)
    (ϕ : WeightFn p Cov) (m : ℕ) (hl : Fin (m + 1) → Cov)
    (hDet : IsUnit (gammaCovMatrix sys P H m hl).det) :
    (blockCovMatrix sys P H m hl) *ᵥ
        (fun ti ↦ qOptLinear sys P H ϕ m (m + 1 + ti.1.1) hl ti.2) =
      deltaBlockVec sys P ϕ m hl := by
  have hv : (fun ti : Fin (K + 1 - m) × Fin p ↦
      qOptLinear sys P H ϕ m (m + 1 + ti.1.1) hl ti.2) =
      ((gammaCovMatrix sys P H m hl)⁻¹ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
        deltaBlockVec sys P ϕ m hl := by
    ext ⟨t, i⟩; dsimp only; rw [kronecker_one_mulVec]
    have ht := t.2
    rw [qOptLinear_apply sys P H ϕ (by omega) (by omega)]
    exact Finset.sum_congr rfl fun u _ ↦ by
      simp only [Nat.add_sub_cancel_left, Fin.eta, deltaBlockVec]
  rw [hv, blockCovMatrix_def]; exact kronecker_one_mulVec_inv_sol hDet _

lemma qOptLinear_solves_ae {P : Measure Ω} (H : ℕ → Ω → ℝ)
    (ϕ : WeightFn p Cov) (m : ℕ) (_hm : m ≤ K) (hpos : ∃ ε > 0, ∀ᵐ ω ∂(P.restrict
      (sys.overlineAZero m)), ∀ v : Fin (K + 1 - m) → ℝ,
      ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P H m (sys.histL m ω) *ᵥ v) :
    ∀ k ∈ Finset.Icc (m + 1) (K + 1), ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      (∑ s ∈ Finset.Icc (m + 1) (K + 1), condCovH sys P H m k s ω •
          qOptLinear sys P H ϕ m s (sys.histL m ω)) =
        deltaVecLinearFn sys P ϕ m k (sys.histL m ω) := by
  obtain ⟨ε, hε, hbound⟩ := hpos
  intro k hk; have hki := Finset.mem_Icc.mp hk
  filter_upwards [hbound] with ω hω
  have hDet : IsUnit (gammaCovMatrix sys P H m (sys.histL m ω)).det :=
    (posDef_of_lower_eigenbound (gammaCovMatrix_transpose_histL sys P H m ω) hε
      hω).det_pos.ne'.isUnit
  have hsol := kronecker_blockCovMatrix_mulVec_qOptLinear sys P H ϕ m (sys.histL m ω) hDet
  let t0 : Fin (K + 1 - m) := ⟨k - (m + 1), by omega⟩
  apply PiLp.ext fun i ↦ ?_
  have hcoord := congrFun hsol (t0, i)
  rw [blockCovMatrix_def, kronecker_one_mulVec] at hcoord
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  let e : Fin (K + 1 - m) ↪ ℕ :=
    ⟨fun u ↦ m + 1 + u.1, (add_right_injective (m + 1)).comp Fin.val_injective⟩
  have hmap : Finset.Icc (m + 1) (K + 1) = Finset.univ.map e := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, e]
    exact ⟨fun hs ↦ ⟨⟨s - (m + 1), by omega⟩, by dsimp; omega⟩,
      fun ⟨u, hu⟩ ↦ by have := u.2; omega⟩
  rw [hmap, Finset.sum_map]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hcoord |>.trans ?_
  · simp only [Function.Embedding.coeFn_mk, e]
    rw [show k = m + 1 + t0.1 from by dsimp only [t0]; omega,
      gammaCovMatrix_eq_condCovH sys P H m ω t0 u]
  · simp [deltaBlockVec, show m + 1 + t0.1 = k from by dsimp only [t0]; omega]

theorem qOptLinear_bdd {P : Measure Ω} [IsFiniteMeasure P] (H : ℕ → Ω → ℝ)
    {ϕ : WeightFn p Cov}
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ,
        ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P H m (sys.histL m ω) *ᵥ v) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ‖qOptLinear sys P H ϕ m k (sys.histL m ω)‖ ≤ C := fun m hm k hmk hk ↦ by
  classical
  obtain ⟨ε, hε, hpos_ae⟩ := hgamma_pos m hm
  have hΔ_ex : ∀ u : Fin (K + 1 - m), ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ‖deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω)‖ ≤ C := fun u ↦
    deltaVecLinearFn_bdd sys hϕ_bdd hp_lt_one m hm (m + 1 + u.1) (by omega) (by omega)
  let Cu : Fin (K + 1 - m) → ℝ := fun u ↦ max (hΔ_ex u).choose 0
  let B : ℝ := ε⁻¹ * ∑ u : Fin (K + 1 - m), Cu u
  have hΔ_all : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ∀ u : Fin (K + 1 - m),
      ‖deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω)‖ ≤ Cu u :=
    Filter.eventually_all.mpr fun u ↦ (hΔ_ex u).choose_spec.mono fun ω hω ↦
      hω.trans (le_max_left _ _)
  refine ⟨√((p : ℝ) * B ^ 2), hpos_ae.mp (hΔ_all.mono fun ω hΔω hposω ↦ ?_)⟩
  have hinv_le : ∀ t u : Fin (K + 1 - m),
      |(gammaCovMatrix sys P H m (sys.histL m ω))⁻¹ t u| ≤ ε⁻¹ :=
    abs_posDef_inv_apply_le (gammaCovMatrix_transpose_histL sys P H m ω) hε hposω
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  rw [Real.norm_eq_abs, sq_abs, qOptLinear_apply sys P H ϕ hmk hk]
  have hab : |∑ u : Fin (K + 1 - m), (gammaCovMatrix sys P H m (sys.histL m ω))⁻¹
      ⟨k - (m + 1), by omega⟩ u * deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω) i| ≤
      B := (Finset.abs_sum_le_sum_abs _ _).trans <| by
    rw [show B = ∑ u : Fin (K + 1 - m), ε⁻¹ * Cu u from Finset.mul_sum _ _ _]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (hinv_le _ u) ((PiLp.norm_apply_le _ i).trans (hΔω u))
      (abs_nonneg _) (inv_nonneg.mpr hε.le)
  have h_ab := abs_le.mp hab; nlinarith

end CovarianceMatrixAndQOpt

/-! ### 2. General Optimal Estimators (`Theorem \ref{qoptHH2}`) and Submodels -/
section GeneralOptimalEstimators
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Unbiasedness of `estFnGStar` when `q` is measurable and a.e. bounded on
`\overline{A}_{m-1}=0` (clamping `q` outside its a.e. bound). -/
lemma integral_estFnGStar_eq_zero_of_ae_bdd [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov} {q : WeightFn p Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGStar sys P γ pMod q ψStar ω ∂P = 0 := by
  classical
  let qClamp : WeightFn p Cov := fun m k hl ↦
    if h : m ≤ K ∧ m < k ∧ k ≤ K + 1 then
      if ‖q m k hl‖ ≤ (hq_bdd m h.1 k h.2.1 h.2.2).choose then q m k hl else 0
    else 0
  have hqC_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qClamp m k) :=
    fun m hm k hmk hk ↦ by
      have hfn : qClamp m k = fun hl ↦
          if ‖q m k hl‖ ≤ (hq_bdd m hm k hmk hk).choose then q m k hl else 0 := by
        funext hl; dsimp only [qClamp]
        exact dite_eq_left_of_eq_true (eq_true ⟨hm, hmk, hk⟩)
      rw [hfn]
      exact Measurable.ite
        ((continuous_norm.measurable.comp (hq_meas m hm k hmk hk)) measurableSet_Iic)
        (hq_meas m hm k hmk hk) measurable_const
  have hqC_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qClamp m k x‖ ≤ C :=
    fun m hm k hmk hk ↦ ⟨max (hq_bdd m hm k hmk hk).choose 0, fun hl ↦ by
      dsimp only [qClamp]
      split_ifs with h1 h2
      · exact h2.trans (le_max_left _ _)
      · rw [norm_zero]; exact le_max_right _ _
      · exact absurd ⟨hm, hmk, hk⟩ h1⟩
  have hae : estFnGStar sys P γ pMod q ψStar =ᵐ[P] estFnGStar sys P γ pMod qClamp ψStar := by
    have hterm : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
        ∀ᵐ ω ∂P, ω ∈ sys.overlineAZero m → q m k (sys.histL m ω) = qClamp m k (sys.histL m ω) :=
      fun m hm k hk ↦ by
        have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_i := Finset.mem_Icc.mp hk
        exact ((ae_restrict_iff' (measurableSet_overlineAZero sys m)).mp
          (hq_bdd m hmK k hk_i.1 hk_i.2).choose_spec).mono fun ω hω hmem ↦ by
          dsimp only [qClamp]
          split_ifs with h1 h2
          · rfl
          · exact absurd (hω hmem) h2
          · exact absurd ⟨hmK, hk_i.1, hk_i.2⟩ h1
    filter_upwards [ae_all_finset (Finset.range (K + 1)) fun m hm ↦
      ae_all_finset (Finset.Icc (m + 1) (K + 1)) (hterm m hm)] with ω hall
    rw [estFnGStar_def, estFnGStar_def, estFnGStarModel_def, estFnGStarModel_def]
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [ite_eq_left_iff.mpr (fun hc ↦ absurd hmem hc), hall m hm k hk hmem]
    · simp [hmem]
  rw [integral_congr_ae hae]
  exact integral_estFnGStar_eq_zero sys hcons hnuc hmod hpMod hγ_meas hqC_meas hqC_bdd hY0_int
    hYm_int hH_int

/-- General `Eq. (\ref{opteq})` optimality criterion: **any** measurable a.e.-bounded weight `qOpt`
solving `∑_{s > m} Γ^m_{k,s} qOpt_m^s = \vec{\Delta}_m(k)` a.e. on `\overline{A}_{m-1}=0`
satisfies `E[G^*(q) G^*(-qOpt)^⊤] = E[\partial_\psi G^*(q)]`. Applies both to invertible
`Γ^m` and to generalized inverses (`haart_infection_opt_arxiv.tex` p. 602). -/
theorem qoptHH2_optimality_eq_of_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ q qOpt : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hqOpt_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOpt m k))
    (hqOpt_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖qOpt m k (sys.histL m ω)‖ ≤ C)
    (hsol : ∀ m ≤ K, ∀ k ∈ Finset.Icc (m + 1) (K + 1), ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      (∑ s ∈ Finset.Icc (m + 1) (K + 1),
        condCovH sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m k s ω •
          qOpt m s (sys.histL m ω)) = deltaVecLinearFn sys P ϕ m k (sys.histL m ω))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P) :
    estGStarCrossMatrix sys P (linearGamma ϕ) pMod q (fun m k hl ↦ -qOpt m k hl) ψStar =
      estGStarDerivMatrix sys P ϕ q := by
  let H := mimickingHParam sys (linearGamma ϕ) ψStar
  have hneg_m : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (fun hl ↦ -qOpt m k hl) :=
    fun m hm k hmk hk ↦ (hqOpt_meas m hm k hmk hk).neg
  have hneg_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖-qOpt m k (sys.histL m ω)‖ ≤ C :=
    fun m hm k hmk hk ↦ let ⟨C, hC⟩ := hqOpt_bdd m hm k hmk hk
      ⟨C, hC.mono fun _ hω ↦ (norm_neg _).trans_le hω⟩
  ext i j
  rw [estGStarCrossMatrix_eq sys hcons hnuc hmod hpMod hHH
    (measurable_linearGamma hϕ_meas ψStar) hq_meas hq_bdd hneg_m hneg_b hY0_int hYm_int hH_lp i j,
    estGStarDerivMatrix_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_s := measurableSet_overlineAZero sys m
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_i := Finset.mem_Icc.mp hk
  let μ := P.restrict (sys.overlineAZero m)
  obtain ⟨Cq, hCq⟩ := hq_bdd m hmK k hk_i.1 hk_i.2
  have hp_clamp_m : Measurable (fun ω ↦ clampUnit (propensityCondExp sys P m ω)) :=
    (measurable_const.max (measurable_const.min (measurable_propensityCondExp sys P m))).mono
      (sys.sigmaL_le m) le_rfl
  have h_prod_int : ∀ s ∈ Finset.Icc (m + 1) (K + 1), Integrable (fun ω ↦
      q m k (sys.histL m ω) i * (-qOpt m s (sys.histL m ω) j) *
        propensityCondExp sys P m ω * (1 - propensityCondExp sys P m ω) *
        condCovH sys P H m k s ω) μ := fun s hs ↦ by
    have hs_i := Finset.mem_Icc.mp hs
    obtain ⟨Cs, hCs⟩ := hqOpt_bdd m hmK s hs_i.1 hs_i.2
    have hcov_int : Integrable (condCovH sys P H m k s) μ := integrable_condCov
    have hcoeff_m : AEStronglyMeasurable (fun ω ↦ q m k (sys.histL m ω) i *
        (-qOpt m s (sys.histL m ω) j) * clampUnit (propensityCondExp sys P m ω) *
        (1 - clampUnit (propensityCondExp sys P m ω))) μ :=
      ((((((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hq_meas m hmK k hk_i.1 hk_i.2)).comp (sys.measurable_histL m)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
          (hqOpt_meas m hmK s hs_i.1 hs_i.2)).comp (sys.measurable_histL m)).neg).mul
        hp_clamp_m).mul ((measurable_const (a := (1 : ℝ))).sub hp_clamp_m)).aestronglyMeasurable
    have hcoeff_b : ∀ᵐ ω ∂μ, ‖q m k (sys.histL m ω) i * (-qOpt m s (sys.histL m ω) j) *
        clampUnit (propensityCondExp sys P m ω) *
        (1 - clampUnit (propensityCondExp sys P m ω))‖ ≤ max Cq 0 * max Cs 0 :=
      hCq.mp (hCs.mono fun ω hsω hqω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg]
        have hp := clampUnit_mem_Icc (propensityCondExp sys P m ω)
        have h1 : |clampUnit (propensityCondExp sys P m ω)| ≤ 1 :=
          abs_of_nonneg hp.1 |>.trans_le hp.2
        have h2 : |1 - clampUnit (propensityCondExp sys P m ω)| ≤ 1 :=
          abs_of_nonneg (sub_nonneg.mpr hp.2) |>.trans_le (by linarith [hp.1])
        exact ((mul_le_mul ((mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans
          (hqω.trans (le_max_left _ _))) ((PiLp.norm_apply_le _ j).trans
          (hsω.trans (le_max_left _ _))) (abs_nonneg _) (le_max_right _ _))
          h1 (abs_nonneg _) (by positivity)).trans_eq (mul_one _)) h2 (abs_nonneg _)
          (by positivity)).trans_eq (mul_one _)))
    refine ((hcov_int.bdd_mul hcoeff_m hcoeff_b).congr ?_)
    filter_upwards [propensityCondExp_mem_Icc_ae sys m] with ω hpω
    simp only [clampUnit_eq_of_mem_Icc hpω]
  change (∑ s ∈ Finset.Icc (m + 1) (K + 1), ∫ ω, q m k (sys.histL m ω) i *
      (-qOpt m s (sys.histL m ω) j) * propensityCondExp sys P m ω *
      (1 - propensityCondExp sys P m ω) * condCovH sys P H m k s ω ∂μ) = -_
  rw [← integral_finsetSum _ h_prod_int, ← integral_neg]
  refine setIntegral_congr_ae hm_s (((ae_restrict_iff' hm_s).mp (hsol m hmK k hk)).mono
    fun ω hω hmem ↦ ?_)
  have hj_sol := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v j) (hω hmem)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] at hj_sol
  have hsum : ∑ s ∈ Finset.Icc (m + 1) (K + 1), q m k (sys.histL m ω) i *
      (-qOpt m s (sys.histL m ω) j) * propensityCondExp sys P m ω *
      (1 - propensityCondExp sys P m ω) * condCovH sys P H m k s ω =
      -(q m k (sys.histL m ω) i * propensityCondExp sys P m ω *
        (1 - propensityCondExp sys P m ω) * ∑ s ∈ Finset.Icc (m + 1) (K + 1),
        condCovH sys P H m k s ω * qOpt m s (sys.histL m ω) j) := by
    rw [← neg_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring
  change (∑ s ∈ Finset.Icc (m + 1) (K + 1), _) = -_; rw [hsum, hj_sol]

private lemma crossMat_of_estGStarCrossMatrix_neg {P : Measure Ω}
    {ϕ q qOpt : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hopt : estGStarCrossMatrix sys P (linearGamma ϕ) pMod q (fun m k hl ↦ -qOpt m k hl) ψStar =
      estGStarDerivMatrix sys P ϕ q) :
    estGStarDerivMatrix sys P ϕ q = (-1 : ℝ) • crossSecondMomentMatrix P
      (estFnGStar sys P (linearGamma ϕ) pMod q ψStar)
      (estFnGStar sys P (linearGamma ϕ) pMod qOpt ψStar) := by
  have hneg : estFnGStar sys P (linearGamma ϕ) pMod (fun m k hl ↦ -qOpt m k hl) ψStar =
      fun ω ↦ -estFnGStar sys P (linearGamma ϕ) pMod qOpt ψStar ω := funext fun ω ↦ by
    simpa only [neg_one_smul] using estFnGStar_smul sys P (linearGamma ϕ) pMod qOpt (-1) ψStar ω
  rw [← hopt]; ext i j
  simp only [estGStarCrossMatrix_apply, crossSecondMomentMatrix_apply, Matrix.smul_apply,
    smul_eq_mul, hneg, PiLp.neg_apply, mul_neg, integral_neg, neg_one_mul]

/-- General asymptotic sandwich-variance Loewner optimality (`Theorem \ref{qoptHH2}`) for any
bounded measurable solution `qOpt` of `∑_{s > m} Γ^m_{k,s} qOpt_m^s = \vec{\Delta}_m(k)`. -/
theorem qoptHH2_sandwichVar_le_of_eq [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ϕ q qOpt : WeightFn p Cov} {pMod : PropensityFn Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hqOpt_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOpt m k))
    (hqOpt_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖qOpt m k (sys.histL m ω)‖ ≤ C)
    (hsol : ∀ m ≤ K, ∀ k ∈ Finset.Icc (m + 1) (K + 1), ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      (∑ s ∈ Finset.Icc (m + 1) (K + 1),
        condCovH sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m k s ω •
          qOpt m s (sys.histL m ω)) = deltaVecLinearFn sys P ϕ m k (sys.histL m ω))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P)
    (hDq : IsUnit (estGStarDerivMatrix sys P ϕ q).det)
    (hDopt : IsUnit (estGStarDerivMatrix sys P ϕ qOpt).det) :
    let Gq := estFnGStar sys P (linearGamma ϕ) pMod q ψStar
    let Gopt := estFnGStar sys P (linearGamma ϕ) pMod qOpt ψStar
    sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt) =
        (estFnCovMatrix P Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sys P ϕ q) (estFnCovMatrix P Gq) -
        sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt)).PosSemidef := by
  intro Gq Gopt
  have hγ_m : ∀ m ≤ K, ∀ k, Measurable (linearGamma ϕ ψStar m k) :=
    measurable_linearGamma hϕ_meas ψStar
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hq_lp := memLp_estFnGStar_of_ae_bdd sys hpMod hγ_m hq_meas hq_bdd hH_lp
  have hopt_lp := memLp_estFnGStar_of_ae_bdd sys hpMod hγ_m hqOpt_meas hqOpt_bdd hH_lp
  have hq0 := integral_estFnGStar_eq_zero_of_ae_bdd sys hcons hnuc hmod hpMod hγ_m hq_meas hq_bdd
    hY0_int hYm_int hH_int
  have hopt0 := integral_estFnGStar_eq_zero_of_ae_bdd sys hcons hnuc hmod hpMod hγ_m hqOpt_meas
    hqOpt_bdd hY0_int hYm_int hH_int
  have hDq_eq := crossMat_of_estGStarCrossMatrix_neg sys (qoptHH2_optimality_eq_of_eq sys hcons hnuc
    hmod hpMod hHH hϕ_meas hq_meas hq_bdd hqOpt_meas hqOpt_bdd hsol hY0_int hYm_int hH_lp)
  have hDopt_eq := crossMat_of_estGStarCrossMatrix_neg sys (qoptHH2_optimality_eq_of_eq sys hcons
    hnuc hmod hpMod hHH hϕ_meas hqOpt_meas hqOpt_bdd hqOpt_meas hqOpt_bdd hsol hY0_int hYm_int
    hH_lp)
  change sandwichVar _ (estFnCovMatrix P Gopt) = _ ∧ _
  rw [estFnCovMatrix_eq_secondMomentMatrix hq_lp hq0,
    estFnCovMatrix_eq_secondMomentMatrix hopt_lp hopt0]
  have hmat := theorem_optprop_matrix hq_lp hopt_lp (c := (-1 : ℝ)) (by norm_num) hDq_eq
    (by simpa [secondMomentMatrix_def] using hDopt_eq) hDq hDopt
  simpa only [show ((-1 : ℝ) * -1)⁻¹ = (1 : ℝ) from by norm_num, one_smul] using hmat

/-- Kronecker generalized-inverse optimality (`haart_infection_opt_arxiv.tex` p. 602): if `G_m`
is a generalized inverse of `Γ^m` (`(Γ^m ⊗ I_p)(G_m ⊗ I_p)(Γ^m ⊗ I_p) = Γ^m ⊗ I_p`) and
`Δ_m ∈ range(Γ^m)` a.e. on `\overline{A}_{m-1}=0`, then `qOptGen = (G_m ⊗ I_p) Δ_m` solves
`Eq. (\ref{opteq})` and achieves the minimal asymptotic sandwich variance. -/
theorem qoptHH2_kronecker_genInv_optimality [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (G : ∀ m : ℕ, (Fin (m + 1) → Cov) → Matrix (Fin (K + 1 - m)) (Fin (K + 1 - m)) ℝ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hG_meas : ∀ m ≤ K, Measurable (G m))
    (hG_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ t u, |G m (sys.histL m ω) t u| ≤ C)
    (hgen : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      gammaCovMatrix sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *
          G m (sys.histL m ω) *
          gammaCovMatrix sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) =
        gammaCovMatrix sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω))
    (hrange : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ∃ w,
      blockCovMatrix sys P (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *ᵥ w =
        deltaBlockVec sys P ϕ m (sys.histL m ω))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P) :
    let qGen : WeightFn p Cov := fun m k hl ↦
      if h : m < k ∧ k ≤ K + 1 then
        WithLp.toLp 2 fun i ↦ ∑ u : Fin (K + 1 - m),
          G m hl ⟨k - (m + 1), by omega⟩ u * deltaVecLinearFn sys P ϕ m (m + 1 + u.1) hl i
      else 0
    (estGStarCrossMatrix sys P (linearGamma ϕ) pMod q (fun m k hl ↦ -qGen m k hl) ψStar =
        estGStarDerivMatrix sys P ϕ q) ∧
      (IsUnit (estGStarDerivMatrix sys P ϕ q).det →
        IsUnit (estGStarDerivMatrix sys P ϕ qGen).det →
        (sandwichVar (estGStarDerivMatrix sys P ϕ q)
            (estFnCovMatrix P (estFnGStar sys P (linearGamma ϕ) pMod q ψStar)) -
          sandwichVar (estGStarDerivMatrix sys P ϕ qGen)
            (estFnCovMatrix P
              (estFnGStar sys P (linearGamma ϕ) pMod qGen ψStar))).PosSemidef) := by
  classical
  intro qGen
  let H := mimickingHParam sys (linearGamma ϕ) ψStar
  have hqGen_m : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qGen m k) :=
    fun m hm k hmk hk ↦ by
      have hfn : qGen m k = fun hl ↦ WithLp.toLp 2 fun i : Fin p ↦ ∑ u : Fin (K + 1 - m),
          G m hl ⟨k - (m + 1), by omega⟩ u * deltaVecLinearFn sys P ϕ m (m + 1 + u.1) hl i := by
        funext hl; dsimp only [qGen]; split_ifs with hc
        · rfl
        · exact absurd ⟨hmk, hk⟩ hc
      rw [hfn]
      exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
        Finset.measurable_sum _ fun u _ ↦
          ((Matrix.measurable_iff.mp (hG_meas m hm)) ⟨k - (m + 1), by omega⟩ u).mul
            ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
              (measurable_deltaVecLinearFn sys P (hϕ_meas m hm (m + 1 + u.1)))))
  have hqGen_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖qGen m k (sys.histL m ω)‖ ≤ C :=
    fun m hm k hmk hk ↦ by
      obtain ⟨CG0, hCG⟩ := hG_bdd m hm; let CG := max CG0 0
      have hΔ_ex : ∀ u : Fin (K + 1 - m), ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
          ‖deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω)‖ ≤ C := fun u ↦
        deltaVecLinearFn_bdd sys hϕ_bdd hp_lt_one m hm (m + 1 + u.1) (by omega) (by omega)
      let Cu : Fin (K + 1 - m) → ℝ := fun u ↦ max (hΔ_ex u).choose 0
      let B : ℝ := CG * ∑ u : Fin (K + 1 - m), Cu u
      have hΔ_all : ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ∀ u : Fin (K + 1 - m),
          ‖deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω)‖ ≤ Cu u :=
        Filter.eventually_all.mpr fun u ↦ (hΔ_ex u).choose_spec.mono fun ω hω ↦
          hω.trans (le_max_left _ _)
      refine ⟨√((p : ℝ) * B ^ 2), hCG.mp (hΔ_all.mono fun ω hΔω hGω ↦ ?_)⟩
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [Real.norm_eq_abs, sq_abs]
      have hq_val : qGen m k (sys.histL m ω) i = ∑ u : Fin (K + 1 - m),
          G m (sys.histL m ω) ⟨k - (m + 1), by omega⟩ u *
            deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω) i := by
        dsimp only [qGen]; split_ifs with hc
        · rfl
        · exact absurd ⟨hmk, hk⟩ hc
      rw [hq_val]
      have hab : |∑ u : Fin (K + 1 - m), G m (sys.histL m ω) ⟨k - (m + 1), by omega⟩ u *
          deltaVecLinearFn sys P ϕ m (m + 1 + u.1) (sys.histL m ω) i| ≤ B :=
        (Finset.abs_sum_le_sum_abs _ _).trans <| by
          rw [show B = ∑ u : Fin (K + 1 - m), CG * Cu u from Finset.mul_sum _ _ _]
          refine Finset.sum_le_sum fun u _ ↦ (abs_mul _ _).trans_le ?_
          have hdu := (PiLp.norm_apply_le (deltaVecLinearFn sys P ϕ m (m + 1 + u.1)
            (sys.histL m ω)) i).trans (hΔω u)
          rw [Real.norm_eq_abs] at hdu
          exact mul_le_mul ((hGω _ u).trans (le_max_left _ _)) hdu
            (abs_nonneg _) (le_max_right _ _)
      have h_ab := abs_le.mp hab; nlinarith
  have hsol : ∀ m ≤ K, ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), (∑ s ∈ Finset.Icc (m + 1) (K + 1),
        condCovH sys P H m k s ω • qGen m s (sys.histL m ω)) =
        deltaVecLinearFn sys P ϕ m k (sys.histL m ω) := fun m hm k hk ↦ by
    have hki := Finset.mem_Icc.mp hk
    filter_upwards [hgen m hm, hrange m hm] with ω hAGA ⟨w, hw⟩
    have hblock : (blockCovMatrix sys P H m (sys.histL m ω)) *ᵥ
        ((G m (sys.histL m ω) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
          deltaBlockVec sys P ϕ m (sys.histL m ω)) = deltaBlockVec sys P ϕ m (sys.histL m ω) := by
      calc blockCovMatrix sys P H m (sys.histL m ω) *ᵥ
            ((G m (sys.histL m ω) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
              deltaBlockVec sys P ϕ m (sys.histL m ω))
          = (blockCovMatrix sys P H m (sys.histL m ω) *
              (G m (sys.histL m ω) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *
              blockCovMatrix sys P H m (sys.histL m ω)) *ᵥ w := by
              rw [← hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = blockCovMatrix sys P H m (sys.histL m ω) *ᵥ w := by
              rw [blockCovMatrix_genInv sys P H m _ hAGA]
        _ = deltaBlockVec sys P ϕ m (sys.histL m ω) := hw
    have hv : (fun ti : Fin (K + 1 - m) × Fin p ↦
        qGen m (m + 1 + ti.1.1) (sys.histL m ω) ti.2) =
        (G m (sys.histL m ω) ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ
          deltaBlockVec sys P ϕ m (sys.histL m ω) := by
      ext ⟨t, i⟩; dsimp only; rw [kronecker_one_mulVec]
      have ht := t.2
      have hcond : m < m + 1 + t.1 ∧ m + 1 + t.1 ≤ K + 1 := ⟨by omega, by omega⟩
      dsimp only [qGen]; split_ifs
      simp only [Nat.add_sub_cancel_left, Fin.eta, deltaBlockVec]
    rw [← hv] at hblock
    let t0 : Fin (K + 1 - m) := ⟨k - (m + 1), by omega⟩
    apply PiLp.ext fun i ↦ ?_
    have hcoord := congrFun hblock (t0, i)
    rw [blockCovMatrix_def, kronecker_one_mulVec] at hcoord
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    let e : Fin (K + 1 - m) ↪ ℕ :=
      ⟨fun u ↦ m + 1 + u.1, (add_right_injective (m + 1)).comp Fin.val_injective⟩
    have hmap : Finset.Icc (m + 1) (K + 1) = Finset.univ.map e := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, e]
      exact ⟨fun hs ↦ ⟨⟨s - (m + 1), by omega⟩, by dsimp; omega⟩,
        fun ⟨u, hu⟩ ↦ by have := u.2; omega⟩
    rw [hmap, Finset.sum_map]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans hcoord |>.trans ?_
    · simp only [Function.Embedding.coeFn_mk, e]
      rw [show k = m + 1 + t0.1 from by dsimp only [t0]; omega,
        gammaCovMatrix_eq_condCovH sys P H m ω t0 u]
    · simp [deltaBlockVec, show m + 1 + t0.1 = k from by dsimp only [t0]; omega]
  exact ⟨qoptHH2_optimality_eq_of_eq sys hcons hnuc hmod hpMod hHH hϕ_meas hq_meas hq_bdd
      hqGen_m hqGen_b hsol hY0_int hYm_int hH_lp, fun hDq hDgen ↦
    (qoptHH2_sandwichVar_le_of_eq sys hcons hnuc hmod hpMod hHH hϕ_meas hq_meas hq_bdd
      hqGen_m hqGen_b hsol hY0_int hYm_int hH_lp hDq hDgen).2⟩

/-- Explicit optimality orthogonality for `qOptLinear` (`Theorem \ref{qoptHH2}`). -/
theorem qoptHH2_optimality_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P) :
    let H := mimickingHParam sys (linearGamma ϕ) ψStar
    estGStarCrossMatrix sys P (linearGamma ϕ) pMod q
        (fun m k hl ↦ -qOptLinear sys P H ϕ m k hl) ψStar =
      estGStarDerivMatrix sys P ϕ q := by
  intro H
  exact qoptHH2_optimality_eq_of_eq sys hcons hnuc hmod hpMod hHH hϕ_meas hq_meas hq_bdd
    (measurable_qOptLinear sys P H hϕ_meas) (qOptLinear_bdd sys H hϕ_bdd hp_lt_one hgamma_pos)
    (fun m hm ↦ qOptLinear_solves_ae sys H ϕ m hm (hgamma_pos m hm)) hY0_int hYm_int hH_lp

/-- Asymptotic sandwich-variance Loewner optimality for `qOptLinear` (`Theorem \ref{qoptHH2}`). -/
theorem qoptHH2_sandwichVar_le [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ϕ q : WeightFn p Cov} {pMod : PropensityFn Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P (linearGamma ϕ) ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys (linearGamma ϕ) ψStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P
        (mimickingHParam sys (linearGamma ϕ) ψStar) m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys (linearGamma ϕ) ψStar k) 2 P)
    (hDq : IsUnit (estGStarDerivMatrix sys P ϕ q).det)
    (hDopt : IsUnit (estGStarDerivMatrix sys P ϕ
      (qOptLinear sys P (mimickingHParam sys (linearGamma ϕ) ψStar) ϕ)).det) :
    let H := mimickingHParam sys (linearGamma ϕ) ψStar
    let qOpt := qOptLinear sys P H ϕ
    let Gq := estFnGStar sys P (linearGamma ϕ) pMod q ψStar
    let Gopt := estFnGStar sys P (linearGamma ϕ) pMod qOpt ψStar
    sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt) =
        (estFnCovMatrix P Gopt)⁻¹ ∧
      (sandwichVar (estGStarDerivMatrix sys P ϕ q) (estFnCovMatrix P Gq) -
        sandwichVar (estGStarDerivMatrix sys P ϕ qOpt) (estFnCovMatrix P Gopt)).PosSemidef := by
  intro H qOpt Gq Gopt
  exact qoptHH2_sandwichVar_le_of_eq sys hcons hnuc hmod hpMod hHH hϕ_meas hq_meas hq_bdd
    (measurable_qOptLinear sys P H hϕ_meas) (qOptLinear_bdd sys H hϕ_bdd hp_lt_one hgamma_pos)
    (fun m hm ↦ qOptLinear_solves_ae sys H ϕ m hm (hgamma_pos m hm))
    hY0_int hYm_int hH_lp hDq hDopt

/-- Coordinate selection commutes with the optimal score contrast `deltaVecLinearFn`. -/
lemma deltaVecLinearFn_submodel {r : ℕ} (P : Measure Ω) (ϕ : WeightFn p Cov) (ι : Fin r → Fin p)
    (m k : ℕ) (ω : Ω) (i : Fin r) :
    deltaVecLinearFn sys P (fun m' k' hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m' k' hl (ι j))
        m k (sys.histL m ω) i =
      deltaVecLinearFn sys P ϕ m k (sys.histL m ω) (ι i) := by
  have hreal : (fun ω' ↦ realizedLinearFeature sys
      (fun m' k' hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m' k' hl (ι j)) k ω' i) =
      fun ω' ↦ realizedLinearFeature sys ϕ k ω' (ι i) := by
    ext ω'; rw [realizedLinearFeature_def, realizedLinearFeature_def]
    split_ifs <;> simp
  simp only [deltaVecLinearFn_apply, hreal]

/-- Coordinate selection commutes with the optimal estimating weight `qOptLinear`. -/
lemma qOptLinear_submodel {r : ℕ} (P : Measure Ω) (H : ℕ → Ω → ℝ) (ϕ : WeightFn p Cov)
    (ι : Fin r → Fin p) {m k : ℕ} (hmk : m < k) (hk : k ≤ K + 1) (ω : Ω) (i : Fin r) :
    qOptLinear sys P H (fun m' k' hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m' k' hl (ι j))
        m k (sys.histL m ω) i =
      qOptLinear sys P H ϕ m k (sys.histL m ω) (ι i) := by
  simp only [qOptLinear_apply sys P H _ hmk hk, deltaVecLinearFn_submodel]

/-- Submodel optimality by deleting rows of `\vec{\Delta}_m(k)` (`Theorem \ref{qoptHH2}`). -/
theorem qoptHH2_submodel [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ}
    (ϕ : WeightFn p Cov) (ι : Fin r → Fin p) {pMod : PropensityFn Cov}
    {ψSubStar : EuclideanSpace ℝ (Fin r)} (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P
      (linearGamma (fun m k hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m k hl (ι j))) ψSubStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hHH : IsHomoscedastic sys P (mimickingHParam sys
      (linearGamma (fun m k hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m k hl (ι j))) ψSubStar))
    (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hϕ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕ m k (sys.histL m ω)‖ ≤ C)
    (hp_lt_one : ∀ m ≤ K, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω < 1)
    (hgamma_pos : ∀ m ≤ K, ∃ ε > 0, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      ∀ v : Fin (K + 1 - m) → ℝ, ε * (v ⬝ᵥ v) ≤ v ⬝ᵥ gammaCovMatrix sys P (mimickingHParam sys
        (linearGamma (fun m k hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m k hl (ι j))) ψSubStar)
        m (sys.histL m ω) *ᵥ v)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys
      (linearGamma (fun m k hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m k hl (ι j))) ψSubStar k) 2 P) :
    let ϕSub : WeightFn r Cov := fun m k hl ↦ WithLp.toLp 2 fun j : Fin r ↦ ϕ m k hl (ι j)
    let H := mimickingHParam sys (linearGamma ϕSub) ψSubStar
    let qOptSub : WeightFn r Cov := fun m k hl ↦
      WithLp.toLp 2 fun j : Fin r ↦ qOptLinear sys P H ϕ m k hl (ι j)
    (∀ m k, m < k → k ≤ K + 1 → ∀ ω,
      qOptSub m k (sys.histL m ω) = qOptLinear sys P H ϕSub m k (sys.histL m ω)) ∧
    (∀ q : WeightFn r Cov, (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k)) →
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖q m k (sys.histL m ω)‖ ≤ C) →
      estGStarCrossMatrix sys P (linearGamma ϕSub) pMod q (fun m k hl ↦ -qOptSub m k hl)
          ψSubStar = estGStarDerivMatrix sys P ϕSub q ∧
      (IsUnit (estGStarDerivMatrix sys P ϕSub q).det →
        IsUnit (estGStarDerivMatrix sys P ϕSub qOptSub).det →
        (sandwichVar (estGStarDerivMatrix sys P ϕSub q)
            (estFnCovMatrix P (estFnGStar sys P (linearGamma ϕSub) pMod q ψSubStar)) -
          sandwichVar (estGStarDerivMatrix sys P ϕSub qOptSub)
            (estFnCovMatrix P
              (estFnGStar sys P (linearGamma ϕSub) pMod qOptSub ψSubStar))).PosSemidef)) := by
  intro ϕSub H qOptSub
  have hsub_eq : ∀ m k, m < k → k ≤ K + 1 → ∀ ω,
      qOptSub m k (sys.histL m ω) = qOptLinear sys P H ϕSub m k (sys.histL m ω) :=
    fun m k hmk hk ω ↦ PiLp.ext fun i ↦ (qOptLinear_submodel sys P H ϕ ι hmk hk ω i).symm
  have hϕSub_m : ∀ m ≤ K, ∀ k, Measurable (ϕSub m k) := fun m hm k ↦
    (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (ι j)).continuous.measurable.comp (hϕ_meas m hm k))
  have hϕSub_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖ϕSub m k (sys.histL m ω)‖ ≤ C :=
    fun m hm k hmk hk ↦ by
      obtain ⟨C, hC⟩ := hϕ_bdd m hm k hmk hk
      refine ⟨√((r : ℝ) * (max C 0) ^ 2), hC.mono fun ω hω ↦ ?_⟩
      rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
      calc ∑ j : Fin r, ‖ϕSub m k (sys.histL m ω) j‖ ^ 2
          ≤ ∑ _j : Fin r, (max C 0) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            simp only [ϕSub, Real.norm_eq_abs, sq_abs]
            have hle := (PiLp.norm_apply_le (ϕ m k (sys.histL m ω)) (ι j)).trans
              (hω.trans (le_max_left C 0))
            rw [Real.norm_eq_abs] at hle; have h_ab := abs_le.mp hle; nlinarith
        _ = (r : ℝ) * (max C 0) ^ 2 := by simp
  have hqOptSub_m : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qOptSub m k) :=
    fun m hm k hmk hk ↦ (WithLp.measurable_toLp 2 (Fin r → ℝ)).comp
      (measurable_pi_iff.mpr fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι j)).continuous.measurable.comp
        (measurable_qOptLinear sys P H hϕ_meas m hm k hmk hk))
  have hqOptSub_b : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)), ‖qOptSub m k (sys.histL m ω)‖ ≤ C :=
    fun m hm k hmk hk ↦ by
      obtain ⟨C, hC⟩ := qOptLinear_bdd sys H hϕSub_b hp_lt_one hgamma_pos m hm k hmk hk
      exact ⟨C, hC.mono fun ω hω ↦ (hsub_eq m k hmk hk ω).symm ▸ hω⟩
  have hsol : ∀ m ≤ K, ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
        (∑ s ∈ Finset.Icc (m + 1) (K + 1),
          condCovH sys P H m k s ω • qOptSub m s (sys.histL m ω)) =
          deltaVecLinearFn sys P ϕSub m k (sys.histL m ω) := fun m hm k hk ↦ by
    filter_upwards [qOptLinear_solves_ae sys H ϕSub m hm (hgamma_pos m hm) k hk] with ω hω
    rw [← hω]
    exact Finset.sum_congr rfl fun s hs ↦ by
      have hs_i := Finset.mem_Icc.mp hs
      rw [hsub_eq m s hs_i.1 hs_i.2 ω]
  refine ⟨hsub_eq, fun q hq_m hq_b ↦ ⟨?_, fun hDq hDopt ↦ ?_⟩⟩
  · exact qoptHH2_optimality_eq_of_eq sys hcons hnuc hmod hpMod hHH hϕSub_m hq_m hq_b
      hqOptSub_m hqOptSub_b hsol hY0_int hYm_int hH_lp
  · exact (qoptHH2_sandwichVar_le_of_eq sys hcons hnuc hmod hpMod hHH hϕSub_m hq_m hq_b
      hqOptSub_m hqOptSub_b hsol hY0_int hYm_int hH_lp hDq hDopt).2

end GeneralOptimalEstimators

end Papers.arxiv_2106_12677

end
