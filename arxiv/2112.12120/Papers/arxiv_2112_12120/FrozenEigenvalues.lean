module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2112_12120.Lyapunov
public import Papers.arxiv_2112_12120.Singularity
public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Optimization.Control.Controllability.Gramian

import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Frozen-Time Eigenvalues, Scalar Theorem 3, and Switched-System Witnesses

This module formalizes the sound Lyapunov/scalar parts of Section 3 and the
switched-system ODE and Problem 1–2 () witness/sufficiency
results in Amir Shakouri, *"On the prescribed-time attractivity and frozen-time eigenvalues of
linear time-varying systems"* (`arXiv:2112.12120v1`), proved under standard Lean axioms:

1. **Algebraic Lyapunov Hurwitz criterion, Eqs. (17)–(18), and matrix exponential action**:
   `isHurwitzStable_of_posDef_of_neg_transpose_mul_add_mul_posDef`,
   `spectralAbscissa_transpose_mul_add_mul_lt_neg_minEigenvalueRe`,
   `tendsto_spectralAbscissa_transpose_mul_add_mul_atBot`, and
   `exp_smul_mulVec_of_mulVec_eq_smul`.
2. **Unconditional scalar (`n = 1`) Theorem 3**:
   `exists_spectralAbscissa_neg_on_Ico_of_isPTAAt_of_unique` proves Theorem 3 unconditionally for
   scalar (`Unique κ`) prescribed-time attractive systems.
3. **Switched LTV systems, state-switched ODE solutions, and Problem 1–2 witnesses**:
   `switchedMatrix`, `switchedGain`, `stateSwitchedMatrix`, `stateSwitchedGain`,
   `add_mul_stateSwitchedGain_eq_stateSwitchedMatrix`, `switchedTrajectory`,
   `continuousOn_switchedTrajectory`, `hasDerivWithinAt_switchedTrajectory_of_lt`,
   `hasDerivAt_switchedTrajectory_of_gt`, `switchedTrajectory_is_stateSwitched_solution`,
   `switchedTrajectory_is_stateSwitchedGain_solution`, `isNonsingularAt_switchedMatrix`,
   `isNonsingularAt_switchedGain`, `not_tendsto_abs_switchedGain_atTop`,
   `switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable`,
   `switched_feedback_stabilizes_and_bounded_input`,
   `switched_feedback_solves_problem2_of_isHurwitzStable`, `exists_positive_witness_problem1`, and
   `exists_positive_witness_problem2`.

## Main declarations

* `Papers.arxiv_2112_12120.isHurwitzStable_of_posDef_of_neg_transpose_mul_add_mul_posDef`,
  `Papers.arxiv_2112_12120.spectralAbscissa_transpose_mul_add_mul_lt_neg_minEigenvalueRe`,
  `Papers.arxiv_2112_12120.tendsto_spectralAbscissa_transpose_mul_add_mul_atBot`,
  `Papers.arxiv_2112_12120.exists_spectralAbscissa_neg_on_Ico_of_isPTAAt_of_unique`,
  `Papers.arxiv_2112_12120.exp_smul_mulVec_of_mulVec_eq_smul`.
* `Papers.arxiv_2112_12120.switchedMatrix`, `Papers.arxiv_2112_12120.switchedGain`,
  `Papers.arxiv_2112_12120.stateSwitchedMatrix`, `Papers.arxiv_2112_12120.stateSwitchedGain`,
  `Papers.arxiv_2112_12120.add_mul_stateSwitchedGain_eq_stateSwitchedMatrix`,
  `Papers.arxiv_2112_12120.switchedTrajectory`,
  `Papers.arxiv_2112_12120.continuousOn_switchedTrajectory`,
  `Papers.arxiv_2112_12120.hasDerivWithinAt_switchedTrajectory_of_lt`,
  `Papers.arxiv_2112_12120.hasDerivAt_switchedTrajectory_of_gt`,
  `Papers.arxiv_2112_12120.switchedTrajectory_is_stateSwitched_solution`,
  `Papers.arxiv_2112_12120.switchedTrajectory_is_stateSwitchedGain_solution`,
  `Papers.arxiv_2112_12120.isNonsingularAt_switchedMatrix`,
  `Papers.arxiv_2112_12120.isNonsingularAt_switchedGain`,
  `Papers.arxiv_2112_12120.not_tendsto_abs_switchedGain_atTop`,
  `Papers.arxiv_2112_12120.switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable`,
  `Papers.arxiv_2112_12120.switched_feedback_stabilizes_and_bounded_input`,
  `Papers.arxiv_2112_12120.switched_feedback_solves_problem2_of_isHurwitzStable`,
  `Papers.arxiv_2112_12120.exists_positive_witness_problem1`,
  `Papers.arxiv_2112_12120.exists_positive_witness_problem2`.

## Source correspondence

* Source paper: `arXiv:2112.12120v1`, `root.tex`.
*  (`root.tex:112-115`): `exists_positive_witness_problem1`.
*  (`root.tex:117-120`): `exists_positive_witness_problem2`,
  `switched_feedback_solves_problem2_of_isHurwitzStable`.
*  (`root.tex:256-281`): `exists_spectralAbscissa_neg_on_Ico_of_isPTAAt_of_unique`
  (scalar `n = 1` case; general-dimension `n = 2` refutations of Theorem 3 and Corollaries 2–3
  are formalized in `Papers.arxiv_2112_12120.Refutation`).
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Function Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.Operator NNReal Topology

/-! ### Algebraic Lyapunov Hurwitz Criterion and Scalar (`n = 1`) Theorem 3 -/

section LyapunovHurwitzAndScalar

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Continuous-time algebraic Lyapunov Hurwitz criterion**: if `P > 0` and
`-(Aᵀ * P + P * A) > 0`, then `A` is Hurwitz stable. -/
theorem isHurwitzStable_of_posDef_of_neg_transpose_mul_add_mul_posDef
    {A P : Matrix ι ι ℝ} (hP : P.PosDef) (hQ : (-(Aᵀ * P + P * A)).PosDef) : A.IsHurwitzStable :=
  Matrix.isHurwitzStable_of_posDef_lyapunov hP hQ

omit [DecidableEq ι] in
private lemma isSymm_transpose_mul_add_mul {A P : Matrix ι ι ℝ} (hP : P.IsSymm) :
    (Aᵀ * P + P * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hP.eq, add_comm]

/-- **Equation (17) (`\eqref{eq:th:3-3}`)**: upper bound on `(Aᵀ * P + P * A).spectralAbscissa`
under strict Lyapunov decrease `-(P' + Aᵀ * P + P * A) > 0`. -/
theorem spectralAbscissa_transpose_mul_add_mul_lt_neg_minEigenvalueRe [Nonempty ι]
    {A P P' : Matrix ι ι ℝ} (hP : P.IsSymm) (hP' : P'.IsSymm)
    (hLyap : (-(lyapunovDeriv A P P')).PosDef) :
    (Aᵀ * P + P * A).spectralAbscissa < -minEigenvalueRe P' := by
  have hLyap' : (-(P' + (Aᵀ * P + P * A))).PosDef := by
    have heq : -(P' + (Aᵀ * P + P * A)) = -(lyapunovDeriv A P P') := by
      rw [lyapunovDeriv_def, add_assoc]
    rwa [heq]
  linarith [minEigenvalueRe_add_spectralAbscissa_neg_of_neg_add_posDef
    hP' (isSymm_transpose_mul_add_mul hP) hLyap']

/-- **Equation (18) (`\eqref{eq:th:3-4}`)**: if `-(lyapunovDeriv (A t τ) (P t) (P' t)) > 0` on
`[τ - ε, τ)` and `minEigenvalueRe (P' t) → +∞`, then
`((A t τ)ᵀ * P t + P t * A t τ).spectralAbscissa → -∞`. -/
theorem tendsto_spectralAbscissa_transpose_mul_add_mul_atBot [Nonempty ι]
    {A : ℝ → ℝ → Matrix ι ι ℝ} {P P' : ℝ → Matrix ι ι ℝ} {τ ε : ℝ} (hε : 0 < ε)
    (hP_symm : ∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm) (hP'_symm : ∀ t ∈ Ico (τ - ε) τ, (P' t).IsSymm)
    (hLyap : ∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef)
    (hP'_lim : Tendsto (fun t ↦ minEigenvalueRe (P' t)) (𝓝[<] τ) atTop) :
    Tendsto (fun t ↦ ((A t τ)ᵀ * P t + P t * A t τ).spectralAbscissa) (𝓝[<] τ) atBot := by
  refine tendsto_atBot_mono' _ ?_ (tendsto_neg_atTop_atBot.comp hP'_lim)
  filter_upwards [Ico_mem_nhdsLT (sub_lt_self τ hε)] with t ht
  exact (spectralAbscissa_transpose_mul_add_mul_lt_neg_minEigenvalueRe
    (hP_symm t ht) (hP'_symm t ht) (hLyap t ht)).le

/-- **Frozen-time Hurwitz stability near `τ` under eventual positive semidefiniteness of `P'(t)`**:
sharp general-dimension repair of Theorem 3, proving that if `P(t)` solves
`\eqref{eq:th:2-1}`–`\eqref{eq:th:2-2}` and `0 ≤ minEigenvalueRe (P' t)` eventually as `t → τ⁻`,
then `A(t, τ)` is Hurwitz stable on `[τ - ε', τ)` for some `ε' ∈ (0, τ)`. -/
theorem exists_spectralAbscissa_neg_on_Ico_of_lyapunov [Nonempty ι]
    {A : ℝ → ℝ → Matrix ι ι ℝ} {P P' : ℝ → Matrix ι ι ℝ} {τ ε : ℝ} (hε : ε ∈ Ioo 0 τ)
    (hP_symm : ∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm) (hP'_symm : ∀ t ∈ Ico (τ - ε) τ, (P' t).IsSymm)
    (hLyap : ∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef)
    (hP_lim : Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop)
    (hP'_nonneg : ∀ᶠ t in 𝓝[<] τ, 0 ≤ minEigenvalueRe (P' t)) :
    ∃ ε' ∈ Ioo 0 τ, ∀ t ∈ Ico (τ - ε') τ,
      (A t τ).IsHurwitzStable ∧ (A t τ).spectralAbscissa < 0 := by
  have hev : ∀ᶠ t in 𝓝[<] τ, (A t τ).IsHurwitzStable := by
    filter_upwards [Ico_mem_nhdsLT (sub_lt_self τ hε.1), hP_lim.eventually_gt_atTop 0,
      hP'_nonneg] with t ht hPt_pos hP't_nn
    have hPH : (P t).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact hP_symm t ht
    have hPt_posDef : (P t).PosDef := by
      rw [hPH.posDef_iff_minEigenvalue_pos, ← minEigenvalueRe_eq_minEigenvalue_of_isHermitian hPH]
      exact hPt_pos
    have hQH : ((A t τ)ᵀ * P t + P t * A t τ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact isSymm_transpose_mul_add_mul (hP_symm t ht)
    have hlt := spectralAbscissa_transpose_mul_add_mul_lt_neg_minEigenvalueRe
      (hP_symm t ht) (hP'_symm t ht) (hLyap t ht)
    have hnegQ_posDef : (-((A t τ)ᵀ * P t + P t * A t τ)).PosDef := by
      rw [hQH.neg.posDef_iff_minEigenvalue_pos, hQH.minEigenvalue_neg,
        ← spectralAbscissa_eq_maxEigenvalue_of_isHermitian hQH]
      linarith
    exact isHurwitzStable_of_posDef_of_neg_transpose_mul_add_mul_posDef
      hPt_posDef hnegQ_posDef
  obtain ⟨l, hlτ, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hev
  rw [mem_Iio] at hlτ
  let ε' : ℝ := min (τ / 2) ((τ - l) / 2)
  have hτ : 0 < τ := hε.1.trans hε.2
  refine ⟨ε', ⟨lt_min (half_pos hτ) (half_pos (sub_pos.mpr hlτ)),
    (min_le_left _ _).trans_lt (half_lt_self hτ)⟩, fun t ht ↦ ?_⟩
  have hle : ε' ≤ (τ - l) / 2 := min_le_right _ _
  have hH : (A t τ).IsHurwitzStable := hsub ⟨by linarith [ht.1], ht.2⟩
  exact ⟨hH, (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero (A t τ)).mp hH⟩

/-- **Frozen-time Hurwitz stability near `τ` when `minEigenvalueRe (P' t) → +∞`**. -/
theorem exists_spectralAbscissa_neg_on_Ico_of_lyapunov_tendsto [Nonempty ι]
    {A : ℝ → ℝ → Matrix ι ι ℝ} {P P' : ℝ → Matrix ι ι ℝ} {τ ε : ℝ} (hε : ε ∈ Ioo 0 τ)
    (hP_symm : ∀ t ∈ Ico (τ - ε) τ, (P t).IsSymm) (hP'_symm : ∀ t ∈ Ico (τ - ε) τ, (P' t).IsSymm)
    (hLyap : ∀ t ∈ Ico (τ - ε) τ, (-(lyapunovDeriv (A t τ) (P t) (P' t))).PosDef)
    (hP_lim : Tendsto (fun t ↦ minEigenvalueRe (P t)) (𝓝[<] τ) atTop)
    (hP'_lim : Tendsto (fun t ↦ minEigenvalueRe (P' t)) (𝓝[<] τ) atTop) :
    ∃ ε' ∈ Ioo 0 τ, ∀ t ∈ Ico (τ - ε') τ, (A t τ).IsHurwitzStable ∧ (A t τ).spectralAbscissa < 0 :=
  exists_spectralAbscissa_neg_on_Ico_of_lyapunov hε hP_symm hP'_symm hLyap hP_lim
    (hP'_lim.eventually_ge_atTop 0)

/-- **Unconditional scalar (`n = 1`) Theorem 3**: for any `1 × 1` (`Unique κ`) continuous PTA
system satisfying `HasEntryAbsLimitsAt A τ`, the frozen-time spectral abscissa diverges to `-∞`
and `A(t, τ)` is Hurwitz stable on `[τ - ε, τ)` for some `ε ∈ (0, τ)`. -/
theorem exists_spectralAbscissa_neg_on_Ico_of_isPTAAt_of_unique {κ : Type*} [Unique κ]
    {A : ℝ → ℝ → Matrix κ κ ℝ} {τ : ℝ} (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ))
    (hPTA : IsPTAAt A τ) (hlim : HasEntryAbsLimitsAt A τ) :
    Tendsto (fun t ↦ (A t τ).spectralAbscissa) (𝓝[<] τ) atBot ∧
      ∃ ε ∈ Ioo 0 τ, ∀ t ∈ Ico (τ - ε) τ,
        (A t τ).IsHurwitzStable ∧ (A t τ).spectralAbscissa < 0 := by
  have hτ : 0 < τ := (isPTAAt_iff.mp hPTA).1
  obtain ⟨i₀, hdiag⟩ := exists_diag_tendsto_atBot_of_isPTAAt hA hPTA hlim
  have hAt_eq : ∀ t, A t τ = Matrix.diagonal (fun _ ↦ A t τ i₀ i₀) := fun t ↦ by
    ext i j; rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, Matrix.diagonal_apply_eq]
  have hHurwitz_iff : ∀ t, (A t τ).IsHurwitzStable ↔ A t τ i₀ i₀ < 0 := fun t ↦ by
    conv_lhs => rw [hAt_eq t]
    rw [Matrix.isHurwitzStable_diagonal_iff]; exact ⟨fun h ↦ h i₀, fun h _ ↦ h⟩
  have hmax_eq : ∀ t, (A t τ).spectralAbscissa = A t τ i₀ i₀ := fun t ↦ by
    have hH : (A t τ).IsHermitian := by
      rw [hAt_eq t, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.diagonal_transpose]
    rw [spectralAbscissa_eq_maxEigenvalue_of_isHermitian hH]
    obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    rw [← hj]; have hv := hH.mulVec_eigenvectorBasis j
    have hne : (hH.eigenvectorBasis j).ofLp ≠ 0 := fun h0 ↦ by
      have hn := hH.eigenvectorBasis.norm_eq_one j
      rw [show hH.eigenvectorBasis j = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hn
      exact zero_ne_one hn
    have hmv : A t τ *ᵥ (hH.eigenvectorBasis j).ofLp =
        A t τ i₀ i₀ • (hH.eigenvectorBasis j).ofLp := by
      ext k; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Fintype.sum_unique, Subsingleton.elim k i₀, Subsingleton.elim (default : κ) i₀]
    rw [hmv] at hv; exact (smul_left_injective ℝ hne hv).symm
  refine ⟨by simpa only [hmax_eq] using hdiag, ?_⟩
  obtain ⟨l, hlτ, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hdiag.eventually_lt_atBot 0)
  rw [mem_Iio] at hlτ
  let ε : ℝ := min (τ / 2) ((τ - l) / 2)
  refine ⟨ε, ⟨lt_min (half_pos hτ) (half_pos (sub_pos.mpr hlτ)),
    (min_le_left _ _).trans_lt (half_lt_self hτ)⟩, fun t ht ↦ ?_⟩
  have hle : ε ≤ (τ - l) / 2 := min_le_right _ _
  have hneg : A t τ i₀ i₀ < 0 := hsub ⟨by linarith [ht.1], ht.2⟩
  exact ⟨(hHurwitz_iff t).mpr hneg, by rwa [hmax_eq t]⟩

end LyapunovHurwitzAndScalar

/-- Action of the matrix exponential `exp (r • M)` on a real eigenvector `M *ᵥ v = μ • v`. -/
theorem exp_smul_mulVec_of_mulVec_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {v : ι → ℝ} {μ : ℝ} (hv : M *ᵥ v = μ • v) (r : ℝ) :
    NormedSpace.exp (r • M) *ᵥ v = Real.exp (r * μ) • v := by
  let g : ℝ → ι → ℝ := fun s ↦ NormedSpace.exp ((-s) • M) *ᵥ (Real.exp (s * μ) • v)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hE : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • M))
        (-(NormedSpace.exp ((-s) • M) * M)) s := by
      have hd := (hasDerivAt_exp_smul_const M (-s)).scomp s (hasDerivAt_id' s).neg
      exact hd.congr_deriv (neg_one_smul ℝ _)
    have hS : HasDerivAt (fun u : ℝ ↦ Real.exp (u * μ)) (μ * Real.exp (s * μ)) s := by
      have hd := ((hasDerivAt_id' s).mul_const μ).exp
      refine hd.congr_deriv ?_; ring
    have hcomp : ∀ i : ι, HasDerivAt (fun u ↦ g u i) 0 s := fun i ↦ by
      have hfun : (fun u ↦ g u i) =
          fun u ↦ Real.exp (u * μ) * (NormedSpace.exp ((-u) • M) *ᵥ v) i := by
        ext u; simp [g, Matrix.mulVec_smul]
      rw [hfun]
      have hMv : HasDerivAt (fun u ↦ (NormedSpace.exp ((-u) • M) *ᵥ v) i)
          ((-(NormedSpace.exp ((-s) • M) * M) *ᵥ v) i) s := by
        let fCLM : Matrix ι ι ℝ →L[ℝ] ℝ :=
          { toFun := fun B ↦ (B *ᵥ v) i
            map_add' := fun B C ↦ by simp [Matrix.add_mulVec]
            map_smul' := fun c B ↦ by simp [Matrix.smul_mulVec]
            cont := (continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const) }
        exact fCLM.hasFDerivAt.comp_hasDerivAt s hE
      refine (hS.mul hMv).congr_deriv ?_
      have hneg_mul : (-(NormedSpace.exp ((-s) • M) * M) *ᵥ v) i =
          -(μ * (NormedSpace.exp ((-s) • M) *ᵥ v) i) := by
        rw [Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul,
          Pi.smul_apply, smul_eq_mul]
      rw [hneg_mul]; ring
    exact hasDerivAt_pi.mpr hcomp
  have hg_const : g r = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) r 0
  have hg0 : g 0 = v := by
    simp [g, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  rw [hg0] at hg_const
  have hmul : NormedSpace.exp (r • M) * NormedSpace.exp ((-r) • M) = 1 := by
    let p : ℝ → Matrix ι ι ℝ := fun s ↦
      NormedSpace.exp (s • M) * NormedSpace.exp ((-s) • M)
    have hp : ∀ s : ℝ, HasDerivAt p 0 s := fun s ↦ by
      have h1 := hasDerivAt_exp_smul_const M s
      have h2 := (hasDerivAt_exp_smul_const' M (-s)).scomp s (hasDerivAt_id' s).neg
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [Function.comp_apply]
      rw [neg_one_smul, mul_neg, Matrix.mul_assoc, add_neg_cancel]
    have hp_const := is_const_of_deriv_eq_zero (fun s ↦ (hp s).differentiableAt)
      (fun s ↦ (hp s).deriv) r 0
    simpa [p, zero_smul, NormedSpace.exp_zero] using hp_const
  calc NormedSpace.exp (r • M) *ᵥ v = NormedSpace.exp (r • M) *ᵥ g r := by rw [hg_const]
    _ = (NormedSpace.exp (r • M) * NormedSpace.exp ((-r) • M)) *ᵥ (Real.exp (r * μ) • v) := by
        dsimp [g]; rw [Matrix.mulVec_mulVec]
    _ = Real.exp (r * μ) • v := by rw [hmul, Matrix.one_mulVec]

/-! ### Switched LTV Systems, State-Switched ODE Solutions, and Problem 1–2 Witnesses -/

section SwitchedSystems

variable {ι κ : Type*}

/-- Time-switched LTV system matrix that follows `A(t, τ)` for `t < t_s` and freezes at the LTI
matrix `A(t_s, τ)` for `t ≥ t_s`. -/
noncomputable def switchedMatrix (A : ℝ → ℝ → Matrix ι ι ℝ) (t_s t τ : ℝ) : Matrix ι ι ℝ :=
  if t < t_s then A t τ else A t_s τ

/-- Definitional unfolding of `switchedMatrix`. -/
theorem switchedMatrix_def (A : ℝ → ℝ → Matrix ι ι ℝ) (t_s t τ : ℝ) :
    switchedMatrix A t_s t τ = if t < t_s then A t τ else A t_s τ := by rfl

/-- Entrywise evaluation of `switchedMatrix`. -/
@[simp, grind =]
theorem switchedMatrix_apply (A : ℝ → ℝ → Matrix ι ι ℝ) (t_s t τ : ℝ) (i j : ι) :
    switchedMatrix A t_s t τ i j = if t < t_s then A t τ i j else A t_s τ i j := by
  dsimp [switchedMatrix]; split_ifs <;> rfl

/-- Before the switching instant (`t < t_s`), `switchedMatrix` equals `A t τ`. -/
@[simp, grind =]
theorem switchedMatrix_of_lt (A : ℝ → ℝ → Matrix ι ι ℝ) {t_s t τ : ℝ} (h : t < t_s) :
    switchedMatrix A t_s t τ = A t τ := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- At and after the switching instant (`t_s ≤ t`), `switchedMatrix` equals `A t_s τ`. -/
@[simp, grind =]
theorem switchedMatrix_of_le (A : ℝ → ℝ → Matrix ι ι ℝ) {t_s t τ : ℝ} (h : t_s ≤ t) :
    switchedMatrix A t_s t τ = A t_s τ := ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim

/-- For any switching time `t_s < τ`, `switchedMatrix A t_s` is nonsingular at `τ`. -/
theorem isNonsingularAt_switchedMatrix (A : ℝ → ℝ → Matrix ι ι ℝ) {t_s τ : ℝ} (ht_s : t_s < τ) :
    IsNonsingularAt (switchedMatrix A t_s) τ := by
  rw [isNonsingularAt_iff, isSingularAt_iff]; push Not; intro i j htop
  have hconst : Tendsto (fun t ↦ |switchedMatrix A t_s t τ i j|) (𝓝[<] τ) (𝓝 |A t_s τ i j|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht_s] with t ht using by rw [switchedMatrix_of_le A ht.1.le]
  exact not_tendsto_atTop_of_tendsto_nhds hconst htop

/-- Time-switched state-feedback gain matrix that follows `K(t, τ)` for `t < t_s` and freezes at
`K(t_s, τ)` for `t ≥ t_s`. -/
noncomputable def switchedGain (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ : ℝ) : Matrix κ ι ℝ :=
  if t < t_s then K t τ else K t_s τ

/-- Definitional unfolding of `switchedGain`. -/
theorem switchedGain_def (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ : ℝ) :
    switchedGain K t_s t τ = if t < t_s then K t τ else K t_s τ := by rfl

/-- Entrywise evaluation of `switchedGain`. -/
@[simp, grind =]
theorem switchedGain_apply (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ : ℝ) (i : κ) (j : ι) :
    switchedGain K t_s t τ i j = if t < t_s then K t τ i j else K t_s τ i j := by
  dsimp [switchedGain]; split_ifs <;> rfl

/-- Before the switching instant (`t < t_s`), `switchedGain` equals `K t τ`. -/
@[simp, grind =]
theorem switchedGain_of_lt (K : ℝ → ℝ → Matrix κ ι ℝ) {t_s t τ : ℝ} (h : t < t_s) :
    switchedGain K t_s t τ = K t τ := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- At and after the switching instant (`t_s ≤ t`), `switchedGain` equals `K t_s τ`. -/
@[simp, grind =]
theorem switchedGain_of_le (K : ℝ → ℝ → Matrix κ ι ℝ) {t_s t τ : ℝ} (h : t_s ≤ t) :
    switchedGain K t_s t τ = K t_s τ := ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim

/-- The closed-loop matrix `F + G * switchedGain K t_s t τ` coincides with
`switchedMatrix (fun r τ' ↦ F + G * K r τ') t_s t τ`. -/
@[simp, grind =]
theorem add_mul_switchedGain_eq_switchedMatrix [Fintype κ] (F : Matrix ι ι ℝ) (G : Matrix ι κ ℝ)
    (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ : ℝ) :
    F + G * switchedGain K t_s t τ = switchedMatrix (fun r τ' ↦ F + G * K r τ') t_s t τ := by
  dsimp [switchedGain, switchedMatrix]; split_ifs <;> rfl

/-- For any switching time `t_s < τ`, a square switched gain `switchedGain K t_s` is nonsingular
at `τ`. -/
theorem isNonsingularAt_switchedGain (K : ℝ → ℝ → Matrix ι ι ℝ) {t_s τ : ℝ} (ht_s : t_s < τ) :
    IsNonsingularAt (switchedGain K t_s) τ :=
  isNonsingularAt_switchedMatrix K ht_s

/-- For any switching time `t_s < τ`, every entry `(i, j)` of `switchedGain K t_s t τ` stays
bounded near `τ` and therefore does not diverge to `+∞` as `t → τ⁻`. -/
theorem not_tendsto_abs_switchedGain_atTop (K : ℝ → ℝ → Matrix κ ι ℝ) {t_s τ : ℝ}
    (ht_s : t_s < τ) (i : κ) (j : ι) :
    ¬ Tendsto (fun t ↦ |switchedGain K t_s t τ i j|) (𝓝[<] τ) atTop := by
  intro htop
  have hconst : Tendsto (fun t ↦ |switchedGain K t_s t τ i j|) (𝓝[<] τ) (𝓝 |K t_s τ i j|) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht_s] with t ht using by rw [switchedGain_of_le K ht.1.le]
  exact not_tendsto_atTop_of_tendsto_nhds hconst htop

variable [Fintype ι]

/-- State-norm-switched LTV system matrix `\eqref{eq:cor:2-1}` that equals `A(t, τ)` when
`σ < ‖x‖₂` and freezes at `A(t_s, τ)` when `‖x‖₂ ≤ σ`. -/
noncomputable def stateSwitchedMatrix (A : ℝ → ℝ → Matrix ι ι ℝ) (t_s t τ σ : ℝ)
    (x : ι → ℝ) : Matrix ι ι ℝ :=
  if σ < ‖WithLp.toLp 2 x‖ then A t τ else A t_s τ

/-- Definitional unfolding of `stateSwitchedMatrix`. -/
theorem stateSwitchedMatrix_def (A : ℝ → ℝ → Matrix ι ι ℝ) (t_s t τ σ : ℝ) (x : ι → ℝ) :
    stateSwitchedMatrix A t_s t τ σ x = if σ < ‖WithLp.toLp 2 x‖ then A t τ else A t_s τ := by rfl

/-- When `σ < ‖x‖₂`, `stateSwitchedMatrix` follows `A t τ`. -/
@[simp, grind =]
theorem stateSwitchedMatrix_of_gt (A : ℝ → ℝ → Matrix ι ι ℝ) {t_s t τ σ : ℝ} {x : ι → ℝ}
    (h : σ < ‖WithLp.toLp 2 x‖) :
    stateSwitchedMatrix A t_s t τ σ x = A t τ := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- When `‖x‖₂ ≤ σ`, `stateSwitchedMatrix` freezes at `A t_s τ`. -/
@[simp, grind =]
theorem stateSwitchedMatrix_of_le (A : ℝ → ℝ → Matrix ι ι ℝ) {t_s t τ σ : ℝ} {x : ι → ℝ}
    (h : ‖WithLp.toLp 2 x‖ ≤ σ) :
    stateSwitchedMatrix A t_s t τ σ x = A t_s τ :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim

/-- State-norm-switched state-feedback gain matrix `\eqref{eq:cor:2-1}` (Corollary 3). -/
noncomputable def stateSwitchedGain (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ σ : ℝ)
    (x : ι → ℝ) : Matrix κ ι ℝ :=
  if σ < ‖WithLp.toLp 2 x‖ then K t τ else K t_s τ

/-- Definitional unfolding of `stateSwitchedGain`. -/
theorem stateSwitchedGain_def (K : ℝ → ℝ → Matrix κ ι ℝ) (t_s t τ σ : ℝ) (x : ι → ℝ) :
    stateSwitchedGain K t_s t τ σ x = if σ < ‖WithLp.toLp 2 x‖ then K t τ else K t_s τ := by rfl

/-- When `σ < ‖x‖₂`, `stateSwitchedGain` follows `K t τ`. -/
@[simp, grind =]
theorem stateSwitchedGain_of_gt (K : ℝ → ℝ → Matrix κ ι ℝ) {t_s t τ σ : ℝ} {x : ι → ℝ}
    (h : σ < ‖WithLp.toLp 2 x‖) :
    stateSwitchedGain K t_s t τ σ x = K t τ := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- When `‖x‖₂ ≤ σ`, `stateSwitchedGain` freezes at `K t_s τ`. -/
@[simp, grind =]
theorem stateSwitchedGain_of_le (K : ℝ → ℝ → Matrix κ ι ℝ) {t_s t τ σ : ℝ} {x : ι → ℝ}
    (h : ‖WithLp.toLp 2 x‖ ≤ σ) :
    stateSwitchedGain K t_s t τ σ x = K t_s τ :=
  ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr h hlt).elim

/-- The closed-loop matrix `F + G * stateSwitchedGain K t_s t τ σ x` coincides with
`stateSwitchedMatrix (fun r τ' ↦ F + G * K r τ') t_s t τ σ x`. -/
@[simp, grind =]
theorem add_mul_stateSwitchedGain_eq_stateSwitchedMatrix [Fintype κ]
    (F : Matrix ι ι ℝ) (G : Matrix ι κ ℝ) (K : ℝ → ℝ → Matrix κ ι ℝ)
    (t_s t τ σ : ℝ) (x : ι → ℝ) :
    F + G * stateSwitchedGain K t_s t τ σ x =
      stateSwitchedMatrix (fun r τ' ↦ F + G * K r τ') t_s t τ σ x := by
  dsimp [stateSwitchedGain, stateSwitchedMatrix]; split_ifs <;> rfl

private lemma continuousOn_Icc_of_isLTVSolutionOn {A : ℝ → ℝ → Matrix ι ι ℝ} {x₀ : ℝ → ι → ℝ}
    {t_s τ : ℝ} (ht_s : t_s < τ) (hx₀ : IsLTVSolutionOn A τ x₀) :
    ContinuousOn x₀ (Icc 0 t_s) :=
  ContinuousOn.mono (fun t ht ↦ (isLTVSolutionOn_iff.mp hx₀ t ht).continuousWithinAt)
    fun _ ht ↦ ⟨ht.1, ht.2.trans_lt ht_s⟩

private lemma exists_firstHittingTime_of_isPTAAt {A : ℝ → ℝ → Matrix ι ι ℝ} {τ σ : ℝ}
    (hτ : 0 < τ) (hσ : 0 < σ) (hPTA : IsPTAAt A τ) {x₀ : ℝ → ι → ℝ}
    (hx₀ : IsLTVSolutionOn A τ x₀) :
    ∃ t_s ∈ Ico 0 τ,
      (∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) ∧
      ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ := by
  by_cases h0 : ‖WithLp.toLp 2 (x₀ 0)‖ ≤ σ
  · refine ⟨0, ⟨le_rfl, hτ⟩, fun t ht ↦ absurd ht.2 (not_lt.mpr ht.1), h0⟩
  · have hlim : Tendsto (fun t ↦ ‖WithLp.toLp 2 (x₀ t)‖) (𝓝[<] τ) (𝓝 0) :=
      (isPTAAt_iff.mp hPTA).2 x₀ hx₀
    have hev_Ioo : ∀ᶠ t in 𝓝[<] τ, t ∈ Ioo 0 τ := Ioo_mem_nhdsLT hτ
    obtain ⟨b, hb_Ioo, hb_lt⟩ := (hev_Ioo.and (hlim.eventually (Iio_mem_nhds hσ))).exists
    let S : Set ℝ := {t ∈ Icc 0 b | ‖WithLp.toLp 2 (x₀ t)‖ ≤ σ}
    have hb_mem : b ∈ S := ⟨⟨hb_Ioo.1.le, le_rfl⟩, hb_lt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    let t_s : ℝ := sInf S
    have ht_s_ge : 0 ≤ t_s := le_csInf ⟨b, hb_mem⟩ fun t ht ↦ ht.1.1
    have ht_s_le : t_s ≤ b := csInf_le hS_bdd hb_mem
    refine ⟨t_s, ⟨ht_s_ge, ht_s_le.trans_lt hb_Ioo.2⟩, fun t ht ↦ ?_, ?_⟩
    · by_contra! hle
      exact absurd (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_s_le⟩, hle⟩) (not_le.mpr ht.2)
    · by_contra! hts_gt
      have ht_s_lt_b : t_s < b := lt_of_le_of_ne ht_s_le fun heq ↦ by
        rw [heq] at hts_gt; exact absurd hb_lt (not_lt.mpr hts_gt.le)
      let f : ℝ → ℝ := fun t ↦ ‖WithLp.toLp 2 (x₀ t)‖
      have hx₀_cont : ContinuousOn x₀ (Icc 0 b) :=
        continuousOn_Icc_of_isLTVSolutionOn hb_Ioo.2 hx₀
      have hf_cont : ContinuousOn f (Icc 0 b) :=
        continuous_norm.comp_continuousOn ((PiLp.continuous_toLp 2 _).comp_continuousOn hx₀_cont)
      obtain ⟨δ, _, hδ⟩ := Metric.continuousWithinAt_iff.mp
        (hf_cont t_s ⟨ht_s_ge, ht_s_le⟩) (f t_s - σ) (sub_pos.mpr hts_gt)
      let m : ℝ := min b (t_s + δ / 2)
      have ht_s_lt_m : t_s < m := lt_min ht_s_lt_b (by linarith)
      have hm_lb : ∀ t ∈ S, m ≤ t := fun t ht ↦ by
        by_contra! htm
        have hts_le_t : t_s ≤ t := csInf_le hS_bdd ht
        have hdist : dist t t_s < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts_le_t)]
          linarith [lt_of_lt_of_le htm (min_le_right b (t_s + δ / 2))]
        have hfdist := hδ ht.1 hdist
        rw [Real.dist_eq, abs_sub_comm] at hfdist
        linarith [le_abs_self (f t_s - f t), ht.2]
      exact absurd (le_csInf ⟨b, hb_mem⟩ hm_lb) (not_le.mpr ht_s_lt_m)

variable [DecidableEq ι]

/-- Trajectory of the switched LTV system that follows `x₀(t)` for `t ≤ t_s` and evolves under the
frozen LTI semigroup `exp((t - t_s) • A(t_s, τ)) *ᵥ x₀(t_s)` for `t > t_s`. -/
noncomputable def switchedTrajectory (A : ℝ → ℝ → Matrix ι ι ℝ) (x₀ : ℝ → ι → ℝ)
    (t_s τ t : ℝ) : ι → ℝ :=
  if t ≤ t_s then x₀ t else NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s

/-- Definitional unfolding of `switchedTrajectory`. -/
theorem switchedTrajectory_def (A : ℝ → ℝ → Matrix ι ι ℝ) (x₀ : ℝ → ι → ℝ) (t_s τ t : ℝ) :
    switchedTrajectory A x₀ t_s τ t =
      if t ≤ t_s then x₀ t else NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s := by rfl

/-- Up to the switching instant (`t ≤ t_s`), `switchedTrajectory` agrees with `x₀ t`. -/
@[simp, grind =]
theorem switchedTrajectory_of_le (A : ℝ → ℝ → Matrix ι ι ℝ) (x₀ : ℝ → ι → ℝ) (t_s τ t : ℝ)
    (h : t ≤ t_s) :
    switchedTrajectory A x₀ t_s τ t = x₀ t := ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- After the switching instant (`t_s < t`), `switchedTrajectory` evolves via
`exp((t - t_s) • A t_s τ) *ᵥ x₀ t_s`. -/
@[simp, grind =]
theorem switchedTrajectory_of_gt (A : ℝ → ℝ → Matrix ι ι ℝ) (x₀ : ℝ → ι → ℝ) (t_s τ t : ℝ)
    (h : t_s < t) :
    switchedTrajectory A x₀ t_s τ t = NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s :=
  ite_eq_right_iff.mpr fun hle ↦ (not_le.mpr h hle).elim

/-- Continuity of `switchedTrajectory` on `[0, ∞)` whenever `x₀` is continuous on `[0, t_s]`. -/
theorem continuousOn_switchedTrajectory {A : ℝ → ℝ → Matrix ι ι ℝ} {x₀ : ℝ → ι → ℝ}
    {t_s τ : ℝ} (ht_s : 0 ≤ t_s) (hx₀ : ContinuousOn x₀ (Icc 0 t_s)) :
    ContinuousOn (switchedTrajectory A x₀ t_s τ) (Ici 0) := by
  let g : ℝ → ι → ℝ := fun t ↦ NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s
  have hg_cont : Continuous g := by
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp ((t - t_s) • A t_s τ)) := by
      refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hd := (hasDerivAt_exp_smul_const (A t_s τ) (t - t_s)).scomp t
        ((hasDerivAt_id' t).sub_const t_s)
      exact hd.continuousAt
    exact hexp.matrix_mulVec continuous_const
  have hg_ts : g t_s = x₀ t_s := by
    simp [g, sub_self, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  intro t ht
  rcases lt_trichotomy t t_s with hlt | rfl | hgt
  · have hmem : Icc 0 t_s ∈ 𝓝[Ici (0 : ℝ)] t := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with r hr1 hr2
      exact ⟨hr2, hr1.le⟩
    have hcont_at : ContinuousWithinAt x₀ (Ici 0) t :=
      (hx₀ t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem
    refine hcont_at.congr_of_eventuallyEq ?_ (switchedTrajectory_of_le A x₀ t_s τ t hlt.le)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with r hr
    exact switchedTrajectory_of_le A x₀ t_s τ r hr.le
  · rw [ContinuousWithinAt, switchedTrajectory_of_le A x₀ t τ t le_rfl]
    have hleft : Tendsto (switchedTrajectory A x₀ t τ) (𝓝[Icc 0 t] t) (𝓝 (x₀ t)) := by
      refine (hx₀ t ⟨ht, le_rfl⟩).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (switchedTrajectory_of_le A x₀ t τ r hr.2).symm
    have hright : Tendsto (switchedTrajectory A x₀ t τ) (𝓝[Ici t] t) (𝓝 (x₀ t)) := by
      have hg_t : Tendsto g (𝓝[Ici t] t) (𝓝 (x₀ t)) := by
        rw [← hg_ts]
        exact (hg_cont.tendsto t).mono_left nhdsWithin_le_nhds
      refine hg_t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : t ≤ r)
      rcases eq_or_lt_of_le hr with rfl | hlt'
      · rw [switchedTrajectory_of_le A x₀ t τ t le_rfl, hg_ts]
      · rw [switchedTrajectory_of_gt A x₀ t τ r hlt']
    have hunion : Icc (0 : ℝ) t ∪ Ici t = Ici (0 : ℝ) := by
      ext r; simp only [mem_union, mem_Icc, mem_Ici]
      constructor
      · rintro (⟨h0, _⟩ | htr)
        · exact h0
        · exact ht.trans htr
      · intro h0; rcases le_or_gt r t with hrt | htr
        · exact Or.inl ⟨h0, hrt⟩
        · exact Or.inr htr.le
    rw [← hunion, nhdsWithin_union, tendsto_sup]
    exact ⟨hleft, hright⟩
  · refine (hg_cont.continuousAt.continuousWithinAt).congr_of_eventuallyEq ?_
      (switchedTrajectory_of_gt A x₀ t_s τ t hgt)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with r hr
    exact switchedTrajectory_of_gt A x₀ t_s τ r hr

/-- Before switching (`0 ≤ t < t_s < τ`), `switchedTrajectory` solves `x'(t) = A(t, τ) x(t)`. -/
theorem hasDerivWithinAt_switchedTrajectory_of_lt {A : ℝ → ℝ → Matrix ι ι ℝ} {x₀ : ℝ → ι → ℝ}
    {t_s τ t : ℝ} (ht_s : t_s < τ) (hx₀ : IsLTVSolutionOn A τ x₀) (ht : t ∈ Ico 0 t_s) :
    HasDerivWithinAt (switchedTrajectory A x₀ t_s τ)
      (A t τ *ᵥ switchedTrajectory A x₀ t_s τ t) (Ico 0 t_s) t := by
  have hsub : Ico 0 t_s ⊆ Ico 0 τ := fun r hr ↦ ⟨hr.1, hr.2.trans ht_s⟩
  have hd : HasDerivWithinAt x₀ (A t τ *ᵥ x₀ t) (Ico 0 t_s) t :=
    (isLTVSolutionOn_iff.mp hx₀ t (hsub ht)).mono hsub
  rw [switchedTrajectory_of_le A x₀ t_s τ t ht.2.le]
  refine hd.congr (fun r hr ↦ switchedTrajectory_of_le A x₀ t_s τ r hr.2.le)
    (switchedTrajectory_of_le A x₀ t_s τ t ht.2.le)

/-- After switching (`t > t_s`), `switchedTrajectory` solves the frozen-time LTI ODE
`x'(t) = A(t_s, τ) x(t)`. -/
theorem hasDerivAt_switchedTrajectory_of_gt {A : ℝ → ℝ → Matrix ι ι ℝ} {x₀ : ℝ → ι → ℝ}
    {t_s τ t : ℝ} (ht : t_s < t) :
    HasDerivAt (switchedTrajectory A x₀ t_s τ)
      (A t_s τ *ᵥ switchedTrajectory A x₀ t_s τ t) t := by
  have hexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t_s) • A t_s τ))
      (A t_s τ * NormedSpace.exp ((t - t_s) • A t_s τ)) t := by
    have hd := (hasDerivAt_exp_smul_const' (A t_s τ) (t - t_s)).scomp t
      ((hasDerivAt_id' t).sub_const t_s)
    exact hd.congr_deriv (one_smul ℝ _)
  let mvCLM : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) :=
    { toFun := fun M ↦ M *ᵥ x₀ t_s
      map_add' := fun M N ↦ Matrix.add_mulVec M N (x₀ t_s)
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M (x₀ t_s)
      cont := continuous_id.matrix_mulVec continuous_const }
  have hd_g : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((r - t_s) • A t_s τ) *ᵥ x₀ t_s)
      (A t_s τ *ᵥ (NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s)) t :=
    (mvCLM.hasFDerivAt.comp_hasDerivAt t hexp).congr_deriv
      (Matrix.mulVec_mulVec (x₀ t_s) (A t_s τ) (NormedSpace.exp ((t - t_s) • A t_s τ))).symm
  rw [switchedTrajectory_of_gt A x₀ t_s τ t ht]
  refine hd_g.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact switchedTrajectory_of_gt A x₀ t_s τ r hr

/-- **Post-switch asymptotic stability and uniform transient bound** at a Hurwitz switching instant
`t_s`. -/
theorem switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable
    {A : ℝ → ℝ → Matrix ι ι ℝ} (x₀ : ℝ → ι → ℝ) {t_s τ : ℝ} (hH : (A t_s τ).IsHurwitzStable) :
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖) atTop (𝓝 0) ∧
      ∃ C > 0, ∀ t ≥ t_s,
        ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖ ≤ C * ‖WithLp.toLp 2 (x₀ t_s)‖ := by
  have hexp_zero : Tendsto (fun s : ℝ ↦ NormedSpace.exp (s • A t_s τ)) atTop (𝓝 0) :=
    hH.tendsto_exp_smul_atTop_zero
  have hshift : Tendsto (fun t : ℝ ↦ t - t_s) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-t_s) tendsto_id
  have hmv_cont : Continuous (fun M : Matrix ι ι ℝ ↦ ‖WithLp.toLp 2 (M *ᵥ x₀ t_s)‖) :=
    continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_id.matrix_mulVec continuous_const))
  have hpost_zero :
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (NormedSpace.exp ((t - t_s) • A t_s τ) *ᵥ x₀ t_s)‖)
        atTop (𝓝 0) := by
    have h0 : ‖WithLp.toLp 2 ((0 : Matrix ι ι ℝ) *ᵥ x₀ t_s)‖ = 0 := by simp
    rw [← h0]; exact (hmv_cont.tendsto 0).comp (hexp_zero.comp hshift)
  have htraj_zero :
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖) atTop (𝓝 0) := by
    refine hpost_zero.congr' ?_
    filter_upwards [eventually_gt_atTop t_s] with t ht
    rw [switchedTrajectory_of_gt A x₀ t_s τ t ht]
  refine ⟨htraj_zero, ?_⟩
  let f : ℝ → ℝ := fun s ↦ ‖Matrix.toLpCLM (2 : ℝ≥0∞) (NormedSpace.exp (s • A t_s τ))‖
  have hf_cont : Continuous f := continuous_norm.comp ((Matrix.continuous_toLpCLM (2 : ℝ≥0∞)).comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_exp_smul_const (A t_s τ) s).continuousAt))
  have hf_zero : Tendsto f atTop (𝓝 0) := by
    have h0 : ‖Matrix.toLpCLM (2 : ℝ≥0∞) (0 : Matrix ι ι ℝ)‖ = 0 := by simp
    rw [← h0]
    exact (continuous_norm.comp (Matrix.continuous_toLpCLM (2 : ℝ≥0∞))).tendsto 0 |>.comp hexp_zero
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hf_zero.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := max 0 R)).bddAbove_image hf_cont.continuousOn
  let C : ℝ := max 1 M₀
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hf_le : ∀ s ≥ 0, f s ≤ C := fun s hs ↦ by
    by_cases hsR : s ≤ max 0 R
    · exact (hM₀ ⟨s, ⟨hs, hsR⟩, rfl⟩).trans (le_max_right 1 M₀)
    · push Not at hsR
      exact (hR s ((le_max_right 0 R).trans hsR.le)).le.trans (le_max_left 1 M₀)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with ht_eq | hlt
  · subst ht_eq; rw [switchedTrajectory_of_le A x₀ t_s τ t_s le_rfl]
    nlinarith [le_max_left (1 : ℝ) M₀, norm_nonneg (WithLp.toLp 2 (x₀ t_s))]
  · rw [switchedTrajectory_of_gt A x₀ t_s τ t hlt]
    have h1 := (Matrix.toLpCLM (2 : ℝ≥0∞) (NormedSpace.exp ((t - t_s) • A t_s τ))).le_opNorm
      (WithLp.toLp 2 (x₀ t_s))
    rw [Matrix.toLpCLM_apply] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hf_le (t - t_s) (sub_nonneg.mpr ht))
      (norm_nonneg _))

/-- **Switched state-feedback nonsingularity, asymptotic stabilization, and global control-input
boundedness** at a Hurwitz switching instant `t_s ∈ [0, τ)`. -/
theorem switched_feedback_stabilizes_and_bounded_input [Fintype κ]
    {F : Matrix ι ι ℝ} {G : Matrix ι κ ℝ} {K : ℝ → ℝ → Matrix κ ι ℝ} {x₀ : ℝ → ι → ℝ} {t_s τ M : ℝ}
    (ht_s : t_s ∈ Ico 0 τ) (hH : (F + G * K t_s τ).IsHurwitzStable) (hM_nn : 0 ≤ M)
    (hu₀_le : ∀ t ∈ Ico 0 t_s, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ M) :
    let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
    IsNonsingularAt (fun t τ' ↦ F + G * switchedGain K t_s t τ') τ ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedGain K t_s t τ *ᵥ x t)‖) atTop (𝓝 0) ∧
      ∃ B ≥ 0, ∀ t ∈ Ici 0, ‖WithLp.toLp 2 (switchedGain K t_s t τ *ᵥ x t)‖ ≤ B := by
  intro x
  have hns : IsNonsingularAt (fun t τ' ↦ F + G * switchedGain K t_s t τ') τ := by
    have heq : (fun t τ' ↦ F + G * switchedGain K t_s t τ') =
        switchedMatrix (fun t τ' ↦ F + G * K t τ') t_s := by
      ext t τ' i j; rw [add_mul_switchedGain_eq_switchedMatrix]
    rw [heq]; exact isNonsingularAt_switchedMatrix _ ht_s.2
  obtain ⟨hx_zero, C, _, hx_le⟩ := switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable
      (A := fun t τ' ↦ F + G * K t τ') x₀ hH
  let K_clm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (Matrix.toLpLin 2 2 (K t_s τ)).toContinuousLinearMap
  have hK_apply : ∀ v : ι → ℝ,
      ‖WithLp.toLp 2 (K t_s τ *ᵥ v)‖ ≤ ‖K_clm‖ * ‖WithLp.toLp 2 v‖ := fun v ↦
    K_clm.le_opNorm (WithLp.toLp 2 v)
  have hu_post_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (K t_s τ *ᵥ x t)‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ ‖K_clm‖ * ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hx_zero
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ hK_apply (x t)) hmul
  have hu_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedGain K t_s t τ *ᵥ x t)‖) atTop (𝓝 0) := by
    refine hu_post_zero.congr' ?_
    filter_upwards [eventually_gt_atTop t_s] with t ht using by rw [switchedGain_of_le K ht.le]
  let B : ℝ := max M (‖K_clm‖ * (C * ‖WithLp.toLp 2 (x₀ t_s)‖))
  refine ⟨hns, hx_zero, hu_zero, B, hM_nn.trans (le_max_left _ _), fun t (ht : 0 ≤ t) ↦ ?_⟩
  by_cases hlt : t < t_s
  · rw [switchedGain_of_lt K hlt]; dsimp [x]; rw [switchedTrajectory_of_le _ _ _ _ _ hlt.le]
    exact (hu₀_le t ⟨ht, hlt⟩).trans (le_max_left _ _)
  · push Not at hlt; rw [switchedGain_of_le K hlt]
    exact ((hK_apply (x t)).trans
      (mul_le_mul_of_nonneg_left (hx_le t hlt) (norm_nonneg K_clm))).trans (le_max_right _ _)

/-- If `t_s ∈ [0, τ)`, `x₀` solves `x'(t) = A(t, τ) x(t)` on `[0, τ)`, `σ < ‖x₀(t)‖₂` on
`[0, t_s)`, and `‖x(t)‖₂ ≤ σ` on `[t_s, ∞)`, then `x := switchedTrajectory A x₀ t_s τ` is
continuous on `[0, ∞)` and solves the state-norm-switched ODE
`x'(t) = stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x(t)` on both `[0, t_s)` and `(t_s, ∞)`. -/
theorem switchedTrajectory_is_stateSwitched_solution
    {A : ℝ → ℝ → Matrix ι ι ℝ} {x₀ : ℝ → ι → ℝ} {t_s τ σ : ℝ}
    (ht_s : t_s ∈ Ico 0 τ) (hx₀ : IsLTVSolutionOn A τ x₀)
    (hgt : ∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖)
    (hle : ∀ t ∈ Ici t_s, ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖ ≤ σ) :
    let x := switchedTrajectory A x₀ t_s τ
    ContinuousOn x (Ici 0) ∧
      (∀ t ∈ Ico 0 t_s,
        HasDerivWithinAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t) (Ico 0 t_s) t) ∧
      (∀ t > t_s, HasDerivAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t) t) := by
  intro x
  have hx₀_cont : ContinuousOn x₀ (Icc 0 t_s) :=
    continuousOn_Icc_of_isLTVSolutionOn ht_s.2 hx₀
  refine ⟨continuousOn_switchedTrajectory ht_s.1 hx₀_cont, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hx_eq : x t = x₀ t := switchedTrajectory_of_le A x₀ t_s τ t ht.2.le
    rw [stateSwitchedMatrix_of_gt A (hx_eq ▸ hgt t ht)]
    exact hasDerivWithinAt_switchedTrajectory_of_lt ht_s.2 hx₀ ht
  · rw [stateSwitchedMatrix_of_le A (hle t ht.le)]
    exact hasDerivAt_switchedTrajectory_of_gt ht

/-- Feedback version of `switchedTrajectory_is_stateSwitched_solution`: under the same pre-switch
strict norm condition and post-switch invariant bound for `A(t, τ) = F + G * K(t, τ)`, the
switched trajectory is continuous on `[0, ∞)` and solves the state-norm-switched feedback ODE
`x'(t) = (F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x(t)` on `[0, t_s)` and
`(t_s, ∞)`. -/
theorem switchedTrajectory_is_stateSwitchedGain_solution [Fintype κ]
    {F : Matrix ι ι ℝ} {G : Matrix ι κ ℝ} {K : ℝ → ℝ → Matrix κ ι ℝ}
    {x₀ : ℝ → ι → ℝ} {t_s τ σ : ℝ}
    (ht_s : t_s ∈ Ico 0 τ)
    (hx₀ : IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀)
    (hgt : ∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖)
    (hle : ∀ t ∈ Ici t_s,
      ‖WithLp.toLp 2 (switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ t)‖ ≤ σ) :
    let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
    ContinuousOn x (Ici 0) ∧
      (∀ t ∈ Ico 0 t_s,
        HasDerivWithinAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t)
          (Ico 0 t_s) t) ∧
      (∀ t > t_s,
        HasDerivAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t) t) := by
  intro x
  simpa only [add_mul_stateSwitchedGain_eq_stateSwitchedMatrix] using
    switchedTrajectory_is_stateSwitched_solution ht_s hx₀ hgt hle

private lemma stateSwitchedGain_eq_switchedGain_of_Ici
    {A : ℝ → ℝ → Matrix ι ι ℝ} {K : ℝ → ℝ → Matrix κ ι ℝ}
    {x₀ : ℝ → ι → ℝ} {t_s τ σ : ℝ}
    (hgt : ∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖)
    (hle : ∀ t ∈ Ici t_s, ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖ ≤ σ)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    stateSwitchedGain K t_s t τ σ (switchedTrajectory A x₀ t_s τ t) = switchedGain K t_s t τ := by
  by_cases hlt : t < t_s
  · rw [switchedGain_of_lt K hlt, switchedTrajectory_of_le A x₀ t_s τ t hlt.le]
    exact stateSwitchedGain_of_gt K (hgt t ⟨ht, hlt⟩)
  · push Not at hlt
    rw [switchedGain_of_le K hlt]
    exact stateSwitchedGain_of_le K (hle t hlt)

/-- **Sufficiency of Hurwitz switching for Problem 2**: if
`(F + G * K t_s τ).IsHurwitzStable` at `t_s ∈ [0, τ)`, `x₀` solves the pre-switch closed-loop
LTV ODE on `[0, τ)`, and `C > 0` is a post-switch transient constant (`‖x(t)‖₂ ≤ C * ‖x₀(t_s)‖₂`
for all `t ≥ t_s`) satisfying `C * ‖x₀(t_s)‖₂ ≤ σ`, then the switched feedback gain is
nonsingular at `τ`, `x` is continuous on `[0, ∞)`, `‖x(t)‖₂ ≤ σ` for all `t ∈ [τ, ∞)`,
`‖x(t)‖₂ → 0` and `‖stateSwitchedGain K t_s t τ σ (x t) *ᵥ x(t)‖₂ → 0` as `t → +∞`, and
whenever `σ < ‖x₀(t)‖₂` on `[0, t_s)`, `x` solves the literal `stateSwitchedGain` ODE on both
`[0, t_s)` and `(t_s, ∞)`. -/
theorem switched_feedback_solves_problem2_of_isHurwitzStable [Fintype κ]
    {F : Matrix ι ι ℝ} {G : Matrix ι κ ℝ} {K : ℝ → ℝ → Matrix κ ι ℝ}
    {x₀ : ℝ → ι → ℝ} {t_s τ σ C : ℝ}
    (ht_s : t_s ∈ Ico 0 τ) (hH : (F + G * K t_s τ).IsHurwitzStable)
    (hx₀ : IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀)
    (hx_le : ∀ t ≥ t_s,
      ‖WithLp.toLp 2 (switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ t)‖ ≤
        C * ‖WithLp.toLp 2 (x₀ t_s)‖)
    (hCσ : C * ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ) :
    let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
    IsNonsingularAt (fun t τ' ↦ F + G * switchedGain K t_s t τ') τ ∧
      (∀ (i : κ) (j : ι),
        ¬ Tendsto (fun t ↦ |switchedGain K t_s t τ i j|) (𝓝[<] τ) atTop) ∧
      ContinuousOn x (Ici 0) ∧
      (∀ t ∈ Ici τ, ‖WithLp.toLp 2 (x t)‖ ≤ σ) ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖)
        atTop (𝓝 0) ∧
      ((∀ t ∈ Ico 0 t_s, σ < ‖WithLp.toLp 2 (x₀ t)‖) →
        (∀ t ∈ Ico 0 t_s,
          HasDerivWithinAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t)
            (Ico 0 t_s) t) ∧
        (∀ t > t_s,
          HasDerivAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t) t)) := by
  intro x
  have hns : IsNonsingularAt (fun t τ' ↦ F + G * switchedGain K t_s t τ') τ := by
    have heq : (fun t τ' ↦ F + G * switchedGain K t_s t τ') =
        switchedMatrix (fun t τ' ↦ F + G * K t τ') t_s := by
      ext t τ' i j; rw [add_mul_switchedGain_eq_switchedMatrix]
    rw [heq]; exact isNonsingularAt_switchedMatrix _ ht_s.2
  have hx₀_cont : ContinuousOn x₀ (Icc 0 t_s) :=
    continuousOn_Icc_of_isLTVSolutionOn ht_s.2 hx₀
  have hle_post : ∀ t ∈ Ici t_s, ‖WithLp.toLp 2 (x t)‖ ≤ σ :=
    fun t (ht : t_s ≤ t) ↦ (hx_le t ht).trans hCσ
  have hx_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) :=
    (switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable x₀ hH).1
  let K_clm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (Matrix.toLpLin 2 2 (K t_s τ)).toContinuousLinearMap
  have hu_post_zero : Tendsto (fun t ↦ ‖WithLp.toLp 2 (K t_s τ *ᵥ x t)‖) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t ↦ ‖K_clm‖ * ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hx_zero
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun t ↦ K_clm.le_opNorm (WithLp.toLp 2 (x t))) hmul
  have hu_zero :
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖)
        atTop (𝓝 0) := by
    refine hu_post_zero.congr' ?_
    filter_upwards [eventually_ge_atTop t_s] with t ht
    rw [stateSwitchedGain_of_le K (hle_post t ht)]
  refine ⟨hns, not_tendsto_abs_switchedGain_atTop K ht_s.2,
    continuousOn_switchedTrajectory ht_s.1 hx₀_cont,
    fun t (ht : τ ≤ t) ↦ hle_post t (ht_s.2.le.trans ht), hx_zero, hu_zero, fun hgt ↦ ?_⟩
  exact (switchedTrajectory_is_stateSwitchedGain_solution ht_s hx₀ hgt hle_post).2

private lemma isPrescribedTimeAttractive_neg_inv_sub_smul_one :
    IsPrescribedTimeAttractive
      (fun t τ ↦ (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t τ ↦ (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hA_eq : A = fun t τ ↦ Matrix.diagonal fun _ : Fin 2 ↦ -1 / (τ - t) := by
    ext t τ i j; by_cases hij : i = j <;> simp [A, hij]
  rw [isPrescribedTimeAttractive_iff]; intro τ hτ
  have hA_cont : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ) := by
    have hsub : ContinuousOn (fun t : ℝ ↦ τ - t) (Ico 0 τ) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Ico 0 τ, τ - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
    exact (continuousOn_const.div hsub hne).smul continuousOn_const
  refine isPTAAt_of_tendsto_integral_lpLogNorm_atBot 2 hτ hA_cont ?_
  have hlog : ∀ s, Matrix.lpLogNorm 2 (A s τ) = -1 / (τ - s) := fun s ↦ by
    rw [hA_eq]; simp [Matrix.lpLogNorm_diagonal]
  change Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Matrix.lpLogNorm 2 (A s τ)) (𝓝[<] τ) atBot
  simp only [hlog]
  have hftc : ∀ t ∈ Ico 0 τ, ∫ s in (0 : ℝ)..t, (-1 / (τ - s)) = Real.log (τ - t) - Real.log τ :=
    fun t ht ↦ by
      have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun r ↦ Real.log (τ - r)) (-1 / (τ - s)) s :=
        fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          have hne : τ - s ≠ 0 := sub_ne_zero.mpr (hs.2.trans_lt ht.2).ne'
          exact (((hasDerivAt_id' s).const_sub τ).log hne).congr_deriv (by ring)
      have hint : IntervalIntegrable (fun s ↦ -1 / (τ - s)) MeasureTheory.volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun s hs ↦ sub_ne_zero.mpr (hs.2.trans_lt ht.2).ne').integrableOn_Icc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, sub_zero]
  have hsub_t : Tendsto (fun t : ℝ ↦ τ - t) (𝓝 τ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := τ)).sub (tendsto_id (x := 𝓝 τ))
  have hsub_pos : Tendsto (fun t ↦ τ - t) (𝓝[<] τ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hsub_t.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < τ) ↦ sub_pos.mpr ht⟩
  have hlim : Tendsto (fun t ↦ Real.log (τ - t) - Real.log τ) (𝓝[<] τ) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hsub_pos).atBot_add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht using (hftc t ht).symm

private lemma isHurwitzStable_neg_inv_sub_smul_one {t_s τ : ℝ} (ht_s : t_s < τ) :
    ((-1 / (τ - t_s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).IsHurwitzStable := by
  have heq : (-1 / (τ - t_s)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal fun _ : Fin 2 ↦ -1 / (τ - t_s) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [heq, Matrix.isHurwitzStable_diagonal_iff]
  intro _; rw [neg_div]; exact neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr ht_s))

private lemma switchedTrajectory_neg_inv_sub_smul_one_norm_le {τ t_s : ℝ} (ht_s : t_s < τ)
    (x₀ : ℝ → Fin 2 → ℝ) {t : ℝ} (ht : t_s ≤ t) :
    ‖WithLp.toLp 2 (switchedTrajectory
      (fun r τ' ↦ (-1 / (τ' - r)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) x₀ t_s τ t)‖ ≤
      ‖WithLp.toLp 2 (x₀ t_s)‖ := by
  let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun r τ' ↦ (-1 / (τ' - r)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [switchedTrajectory_of_le A x₀ t_s τ t_s le_rfl]
  · rw [switchedTrajectory_of_gt A x₀ t_s τ t hlt]
    have heig : A t_s τ *ᵥ x₀ t_s = (-1 / (τ - t_s)) • x₀ t_s := by
      dsimp [A]; rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [exp_smul_mulVec_of_mulVec_eq_smul heig (t - t_s), WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp ((t - t_s) * (-1 / (τ - t_s))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlt.le)
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) (sub_pos.mpr ht_s).le)
    calc Real.exp ((t - t_s) * (-1 / (τ - t_s))) * ‖WithLp.toLp 2 (x₀ t_s)‖
        ≤ 1 * ‖WithLp.toLp 2 (x₀ t_s)‖ :=
          mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)
      _ = ‖WithLp.toLp 2 (x₀ t_s)‖ := one_mul _

/-- **Positive witness for Problem 1 (`root.tex:112-115`)**: using the symmetric
diagonal PTA system `A(t, τ) = -(1 / (τ - t)) I₂`, for every `τ > 0`, `σ > 0`, and trajectory `x₀`
on `[0, τ)`, choosing `t_s = 0` when `‖x₀(0)‖₂ ≤ σ` and otherwise the first hitting time
`t_s = inf {t ∈ [0, b] | ‖x₀(t)‖₂ ≤ σ}` yields `t_s ∈ [0, τ)` such that `switchedMatrix A t_s`
is nonsingular at `τ`, the switched trajectory `x` solves the literal `stateSwitchedMatrix` ODE on
`[0, t_s)` and `(t_s, ∞)`, `‖x(t)‖₂ ≤ σ` for all `t ∈ [τ, ∞)`, and `‖x(t)‖₂ → 0` as `t → +∞`. -/
theorem exists_positive_witness_problem1 :
    ∃ A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsPrescribedTimeAttractive A ∧
      ∀ τ > 0, ∀ σ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ, IsLTVSolutionOn A τ x₀ →
        ∃ t_s ∈ Ico 0 τ, IsNonsingularAt (switchedMatrix A t_s) τ ∧
          (let x := switchedTrajectory A x₀ t_s τ
          ContinuousOn x (Ici 0) ∧
          (∀ t ∈ Ico 0 t_s,
            HasDerivWithinAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t) (Ico 0 t_s) t) ∧
          (∀ t > t_s, HasDerivAt x (stateSwitchedMatrix A t_s t τ σ (x t) *ᵥ x t) t) ∧
          (∀ t ∈ Ici τ, ‖WithLp.toLp 2 (x t)‖ ≤ σ) ∧
          Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0)) := by
  let A : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t τ ↦ (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hPTA : IsPrescribedTimeAttractive A := isPrescribedTimeAttractive_neg_inv_sub_smul_one
  refine ⟨A, hPTA, fun τ hτ σ hσ x₀ hx₀ ↦ ?_⟩
  obtain ⟨t_s, ht_s, hgt, hts_le⟩ :=
    exists_firstHittingTime_of_isPTAAt hτ hσ (isPrescribedTimeAttractive_iff.mp hPTA τ hτ) hx₀
  have hle_post : ∀ t ∈ Ici t_s, ‖WithLp.toLp 2 (switchedTrajectory A x₀ t_s τ t)‖ ≤ σ :=
    fun t ht ↦ (switchedTrajectory_neg_inv_sub_smul_one_norm_le ht_s.2 x₀ ht).trans hts_le
  obtain ⟨hcont, hderiv_lt, hderiv_gt⟩ :=
    switchedTrajectory_is_stateSwitched_solution ht_s hx₀ hgt hle_post
  have hH := isHurwitzStable_neg_inv_sub_smul_one ht_s.2
  refine ⟨t_s, ht_s, isNonsingularAt_switchedMatrix A ht_s.2, hcont, hderiv_lt, hderiv_gt,
    fun t (ht : τ ≤ t) ↦ hle_post t (ht_s.2.le.trans ht),
    (switchedTrajectory_norm_le_and_tendsto_zero_of_isHurwitzStable x₀ hH).1⟩

/-- **Positive witness for Problem 2 (`root.tex:117-120`)**: for the controllable
LTI plant `(F, G) = (0, I₂)` and singular prescribed-time feedback gain
`K(t, τ) = -(1 / (τ - t)) I₂`, for every `τ > 0`, `σ > 0`, and pre-switch closed-loop trajectory
`x₀` on `[0, τ)`, switching at the first hitting time `t_s ∈ [0, τ)` yields nonsingular switched
gain and closed-loop matrices at `τ`, a Hurwitz frozen closed-loop matrix `F + G * K(t_s, τ)`,
a continuous trajectory `x` solving the literal `stateSwitchedGain` closed-loop ODE on `[0, t_s)`
and `(t_s, ∞)` with `‖x(t)‖₂ ≤ σ` on `[τ, ∞)`, `‖x(t)‖₂ → 0` and `‖u(t)‖₂ → 0` as `t → +∞`, and
uniformly bounded control input `u(t) = stateSwitchedGain K t_s t τ σ (x t) *ᵥ x(t)` on
`[0, ∞)`. -/
theorem exists_positive_witness_problem2 :
    ∃ (F G : Matrix (Fin 2) (Fin 2) ℝ) (K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Matrix.IsControllable F G ∧
      (∀ τ > 0, IsSingularAt K τ) ∧
      IsPrescribedTimeAttractive (fun t τ ↦ F + G * K t τ) ∧
      ∀ τ > 0, ∀ σ > 0, ∀ x₀ : ℝ → Fin 2 → ℝ,
        IsLTVSolutionOn (fun t τ' ↦ F + G * K t τ') τ x₀ →
        ∃ t_s ∈ Ico 0 τ,
          IsNonsingularAt (switchedGain K t_s) τ ∧
          IsNonsingularAt (fun t τ' ↦ F + G * switchedGain K t_s t τ') τ ∧
          (F + G * K t_s τ).IsHurwitzStable ∧
          (let x := switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ
          ContinuousOn x (Ici 0) ∧
          (∀ t ∈ Ico 0 t_s,
            HasDerivWithinAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t)
              (Ico 0 t_s) t) ∧
          (∀ t > t_s,
            HasDerivAt x ((F + G * stateSwitchedGain K t_s t τ σ (x t)) *ᵥ x t) t) ∧
          (∀ t ∈ Ici τ, ‖WithLp.toLp 2 (x t)‖ ≤ σ) ∧
          Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) ∧
          Tendsto (fun t ↦ ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖)
            atTop (𝓝 0) ∧
          ∃ B ≥ 0, ∀ t ∈ Ici 0,
            ‖WithLp.toLp 2 (stateSwitchedGain K t_s t τ σ (x t) *ᵥ x t)‖ ≤ B) := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := 0
  let G : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t τ ↦ (-1 / (τ - t)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hcl : (fun t τ ↦ F + G * K t τ) = K := by ext t τ i j; simp [F, G]
  have hctrl : Matrix.IsControllable F G := by
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
    intro v hv; simpa [F, G, pow_zero] using hv ⟨0, by decide⟩
  have hsing : ∀ τ > 0, IsSingularAt K τ := fun τ _ ↦ by
    rw [isSingularAt_iff]; refine ⟨0, 0, ?_⟩
    have hsub_t : Tendsto (fun t : ℝ ↦ τ - t) (𝓝 τ) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := τ)).sub (tendsto_id (x := 𝓝 τ))
    have hsub_pos : Tendsto (fun t ↦ τ - t) (𝓝[<] τ) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hsub_t.mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t (ht : t < τ) ↦ sub_pos.mpr ht⟩
    refine (tendsto_inv_nhdsGT_zero.comp hsub_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
    have hpos : 0 < τ - t := sub_pos.mpr ht
    simp [K, neg_div, one_div, abs_of_pos (inv_pos.mpr hpos)]
  have hPTA : IsPrescribedTimeAttractive (fun t τ ↦ F + G * K t τ) := by
    rw [hcl]; exact isPrescribedTimeAttractive_neg_inv_sub_smul_one
  refine ⟨F, G, K, hctrl, hsing, hPTA, fun τ hτ σ hσ x₀ hx₀ ↦ ?_⟩
  obtain ⟨t_s, ht_s, hgt, hts_le⟩ :=
    exists_firstHittingTime_of_isPTAAt hτ hσ (isPrescribedTimeAttractive_iff.mp hPTA τ hτ) hx₀
  have hH : (F + G * K t_s τ).IsHurwitzStable := by
    rw [show F + G * K t_s τ = K t_s τ by simp [F, G]]
    exact isHurwitzStable_neg_inv_sub_smul_one ht_s.2
  have hx_le : ∀ t ≥ t_s,
      ‖WithLp.toLp 2 (switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ t)‖ ≤
        1 * ‖WithLp.toLp 2 (x₀ t_s)‖ := fun t ht ↦ by
    rw [one_mul]
    simpa only [hcl] using switchedTrajectory_neg_inv_sub_smul_one_norm_le ht_s.2 x₀ ht
  have hCσ : 1 * ‖WithLp.toLp 2 (x₀ t_s)‖ ≤ σ := by simpa only [one_mul] using hts_le
  obtain ⟨hns_cl, _, hcont, hle_τ, hx_zero, hu_zero, hode⟩ :=
    switched_feedback_solves_problem2_of_isHurwitzStable ht_s hH hx₀ hx_le hCσ
  obtain ⟨hderiv_lt, hderiv_gt⟩ := hode hgt
  have hx₀_cont : ContinuousOn x₀ (Icc 0 t_s) :=
    continuousOn_Icc_of_isLTVSolutionOn ht_s.2 hx₀
  have hK_cont : ContinuousOn (fun t ↦ K t τ) (Icc 0 t_s) := by
    have hsub_t : ContinuousOn (fun t : ℝ ↦ τ - t) (Icc 0 t_s) :=
      continuousOn_const.sub continuousOn_id
    have hne : ∀ t ∈ Icc 0 t_s, τ - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr (ht.2.trans_lt ht_s.2).ne'
    exact (continuousOn_const.div hsub_t hne).smul continuousOn_const
  have hu_cont : ContinuousOn (fun t ↦ ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖) (Icc 0 t_s) :=
    continuous_norm.comp_continuousOn
      ((PiLp.continuous_toLp 2 _).comp_continuousOn
        ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
          (hK_cont.prodMk hx₀_cont)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := 0) (b := t_s)).bddAbove_image hu_cont
  have hu₀_le : ∀ t ∈ Ico 0 t_s, ‖WithLp.toLp 2 (K t τ *ᵥ x₀ t)‖ ≤ max 0 M₀ := fun t ht ↦
    (hM₀ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).trans (le_max_right 0 M₀)
  obtain ⟨_, _, _, B, hB_nn, hB_le⟩ :=
    switched_feedback_stabilizes_and_bounded_input ht_s hH (le_max_left 0 M₀) hu₀_le
  have hle_post : ∀ t ∈ Ici t_s,
      ‖WithLp.toLp 2 (switchedTrajectory (fun t τ' ↦ F + G * K t τ') x₀ t_s τ t)‖ ≤ σ :=
    fun t (ht : t_s ≤ t) ↦ (hx_le t ht).trans hCσ
  refine ⟨t_s, ht_s, isNonsingularAt_switchedGain K ht_s.2, hns_cl, hH, hcont,
    hderiv_lt, hderiv_gt, hle_τ, hx_zero, hu_zero, B, hB_nn, fun t ht ↦ ?_⟩
  rw [stateSwitchedGain_eq_switchedGain_of_Ici hgt hle_post ht]
  exact hB_le t ht

end SwitchedSystems

end Papers.arxiv_2112_12120
