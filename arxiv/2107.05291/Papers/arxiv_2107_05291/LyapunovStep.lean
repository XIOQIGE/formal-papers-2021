module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.KLInequality

import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Lyapunov Function `Φ`, Quadratic Lower Bound (`prop:boundu`), and One-Step Drift (`prop:Phip`)

Formalization of the Lyapunov function `Φ(u) = H̃_ε(u) exp(H̃_ε(u))`, quadratic coercivity
(`prop:boundu`), and the conditional one-step Lyapunov drift inequality (`prop:Phip`) for
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`):

1. **Lyapunov calculus & functional bounds (`exp_le_one_add_mul_exp`, `gradLyapPhi`,
   `hessLyapPhi`, `inner_gradLyapPhi_mul_gradHTilde_ge`, `eigMax_hessLyapPhi_le`,
   `lyapPhi_add_le_of_hess_le`)**: `\eqref{eq:Phi0}`, `\eqref{eq:outil-Phip2}`,
   `\eqref{eq:outil-Phip3}` with exact constant `2 * (6 + ε⁻¹)`, and segment Taylor upper bound.
2. **Quadratic lower bound (`norm_sub_uStar_sq_le_lyapPhi`)**: Proposition `prop:boundu`
   (`\eqref{eq:boundu}`), `‖u - u*‖² ≤ d_ε Φ(u)` for all `u ∈ ⟨v_J⟩ᗮ`.
3. **`L¹` propagation & one-step conditional drift (`integrable_lyapPhi_sgnV`,
   `condExp_lyapPhi_sgnV_succ_le_proj`, `condExp_lyapPhi_sgnV_succ_le`)**: propagates
   `Φ(G_*^{1/2} V̂_n) ∈ L¹(μProb)` from `Φ(G_*^{1/2} V₀) ∈ L¹(μProb)` via bounded step increments
   `‖V̂_{k+1} - V̂_k‖ ≤ 2 k^α`, and proves both the sharp projected-inverse drift inequality (with
   `eigMax (P_J S_n⁻¹ P_J)`) and the exact statement `prop:Phip` (`\eqref{eq:Phipi}`).

## Source correspondence

* Section 6.4 (`\eqref{def:Phip}`, `\eqref{eq:Phi0}`, `\eqref{eq:outil-Phip2}`,
  `\eqref{eq:outil-Phip3}`, `prop:boundu`, `\eqref{eq:boundu}`, `prop:Phip`, `\eqref{eq:Phipi}`)
  and Appendix B (`Appendix-KL`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Lyapunov Function `Φ`: Derivatives, Bounds & `prop:boundu` -/

section LyapunovProperties

private lemma toEuclideanLin_mul_apply_lyap {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ)
    (v : EuclideanSpace ℝ (Fin J)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma posSemidef_inner_nonneg_lyap {J : ℕ} {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) (v : EuclideanSpace ℝ (Fin J)) :
    0 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hA.re_dotProduct_nonneg v.ofLp

/-- `\eqref{eq:Phi0}`: `exp x ≤ 1 + x * exp x` for all `x : ℝ`. -/
theorem exp_le_one_add_mul_exp (x : ℝ) : Real.exp x ≤ 1 + x * Real.exp x := by
  have h1 : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  linarith

/-- `\eqref{eq:Phi0}` specialized to `Φ(u) = lyapPhi (hTilde c ε μ ν vStar) u`:
`exp(H̃_ε(u)) ≤ 1 + Φ(u)`. -/
theorem exp_hTilde_le_one_add_lyapPhi {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ)
    (vStar u : EuclideanSpace ℝ (Fin J)) :
    Real.exp (hTilde c ε μ ν vStar u) ≤ 1 + lyapPhi (hTilde c ε μ ν vStar) u := by
  rw [lyapPhi_def]
  exact exp_le_one_add_mul_exp _

/-- Gradient of `Φ(u) = H̃_ε(u) exp(H̃_ε(u))`, valid everywhere including `u = u*`. -/
noncomputable def gradLyapPhi {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    EuclideanSpace ℝ (Fin J) :=
  ((hTilde c ε μ ν vStar u + 1) * Real.exp (hTilde c ε μ ν vStar u)) •
    gradHTilde c ε μ ν vStar u

/-- Hessian of `Φ(u) = H̃_ε(u) exp(H̃_ε(u))`, valid everywhere including `u = u*`. -/
noncomputable def hessLyapPhi {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    Matrix (Fin J) (Fin J) ℝ :=
  let t := hTilde c ε μ ν vStar u
  let g := gradHTilde c ε μ ν vStar u
  let H := hessHTilde c ε μ ν vStar u
  ((t + 2) * Real.exp t) • Matrix.vecMulVec g.ofLp g.ofLp + ((t + 1) * Real.exp t) • H

theorem gradLyapPhi_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    gradLyapPhi c ε μ ν vStar u =
      ((hTilde c ε μ ν vStar u + 1) * Real.exp (hTilde c ε μ ν vStar u)) •
        gradHTilde c ε μ ν vStar u := rfl

theorem hessLyapPhi_def {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    hessLyapPhi c ε μ ν vStar u =
      ((hTilde c ε μ ν vStar u + 2) * Real.exp (hTilde c ε μ ν vStar u)) •
        Matrix.vecMulVec (gradHTilde c ε μ ν vStar u).ofLp (gradHTilde c ε μ ν vStar u).ofLp +
      ((hTilde c ε μ ν vStar u + 1) * Real.exp (hTilde c ε μ ν vStar u)) •
        hessHTilde c ε μ ν vStar u := rfl

theorem hessLyapPhi_isHermitian {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    (ε : ℝ) (μ : Measure X) (ν : Fin J → ℝ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    (hessLyapPhi c ε μ ν vStar u).IsHermitian := by
  rw [hessLyapPhi_def]
  have hvec : (Matrix.vecMulVec (gradHTilde c ε μ ν vStar u).ofLp
      (gradHTilde c ε μ ν vStar u).ofLp).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian
  exact (hvec.smul (star_trivial _)).add
    ((hessHTilde_isHermitian c ε μ ν vStar u).smul (star_trivial _))

theorem hasGradientAt_lyapPhi_hTilde {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    HasGradientAt (lyapPhi (hTilde c ε μ ν vStar)) (gradLyapPhi c ε μ ν vStar u) u := by
  let f := hTilde c ε μ ν vStar
  have hf := (hasGradientAt_hTilde c hε μ hν hν_sum hc_int vStar u).hasFDerivAt
  have hphi : HasDerivAt (fun t : ℝ ↦ t * Real.exp t) ((f u + 1) * Real.exp (f u)) (f u) := by
    have hmul := (hasDerivAt_id (f u)).mul (hasDerivAt_id (f u)).exp
    exact hmul.congr_deriv (by simp only [id_eq, one_mul]; ring)
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hphi.comp_hasFDerivAt u hf
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply,
    gradLyapPhi_def, inner_smul_left, conj_trivial, smul_eq_mul, f]

theorem hasFDerivAt_gradLyapPhi_hTilde {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) (vStar u : EuclideanSpace ℝ (Fin J)) :
    HasFDerivAt (gradLyapPhi c ε μ ν vStar)
      ((hessLyapPhi c ε μ ν vStar u).toEuclideanLin.toContinuousLinearMap) u := by
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let f := hTilde c ε μ ν vStar
  let g := gradHTilde c ε μ ν vStar
  have hf := (hasGradientAt_hTilde c hε μ hν hν_sum hc_int vStar u).hasFDerivAt
  have hg := hasFDerivAt_gradHTilde c hε μ hν hν_sum hc_aem vStar u
  have hsc : HasDerivAt (fun t : ℝ ↦ (t + 1) * Real.exp t) ((f u + 2) * Real.exp (f u)) (f u) := by
    have h1 := ((hasDerivAt_id (f u)).add_const (1 : ℝ)).mul (hasDerivAt_id (f u)).exp
    exact h1.congr_deriv (by simp only [id_eq, one_mul]; ring)
  have hsc_f := hsc.comp_hasFDerivAt u hf
  have hprod := hsc_f.smul hg
  refine hprod.congr_fderiv ?_
  ext h i
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    hessLyapPhi_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
    Matrix.smul_mulVec, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, f]
  have h1 : ((hTilde c ε μ ν vStar u + 2) * Real.exp (hTilde c ε μ ν vStar u)) *
      ⟪gradHTilde c ε μ ν vStar u, h⟫_ℝ * (gradHTilde c ε μ ν vStar u).ofLp i =
      (hTilde c ε μ ν vStar u + 2) * Real.exp (hTilde c ε μ ν vStar u) *
        ∑ j : Fin J, (gradHTilde c ε μ ν vStar u).ofLp i *
          (gradHTilde c ε μ ν vStar u).ofLp j * h.ofLp j := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [h1]

/-- `\eqref{eq:outil-Phip2}`: for any PSD matrix `M` and `u ∈ ⟨v_J⟩ᗮ`,
`m * orthLambdaMin M * Φ(u) ≤ ⟪∇Φ(u), M ∇H̃_ε(u)⟫` whenever `m` satisfies the KL lower bound
`m ≤ ‖∇H̃_ε(u)‖² + ‖∇H̃_ε(u)‖² / H̃_ε(u)` on `⟨v_J⟩ᗮ \ {u*}`. -/
theorem inner_gradLyapPhi_mul_gradHTilde_ge {X : Type*} [MeasurableSpace X] {J : ℕ}
    (_hJ2 : 2 ≤ J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    {m : ℝ} (_hm_nn : 0 ≤ m)
    (hm_kl : ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
      m ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u)
    {M : Matrix (Fin J) (Fin J) ℝ} (hM : M.PosSemidef)
    {u : EuclideanSpace ℝ (Fin J)} (hu : u ∈ vJOrth J) :
    m * orthLambdaMin M * lyapPhi (hTilde c ε μ ν vStar) u ≤
      ⟪gradLyapPhi c ε μ ν vStar u, M.toEuclideanLin (gradHTilde c ε μ ν vStar u)⟫_ℝ := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let uStar := (CFC.sqrt G).toEuclideanLin vStar
  let t := hTilde c ε μ ν vStar u
  let g := gradHTilde c ε μ ν vStar u
  have hg_orth : g ∈ vJOrth J := by
    dsimp only [g, gradHTilde_def]
    refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
    rw [← toEuclideanLin_mul_apply_lyap,
      projJ_mul_cfc_sqrt_covariancePseudoInverse (gradCov_isHermitian c ε μ ν vStar)
        (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar)]
  have hM_ray : orthLambdaMin M * ‖g‖ ^ 2 ≤ ⟪g, M.toEuclideanLin g⟫_ℝ :=
    orthLambdaMin_mul_norm_sq_le M hg_orth
  have hM_orth_nn : 0 ≤ orthLambdaMin M := by
    refine le_orthLambdaMin_of_forall_vJOrth hJ2 M fun w _ ↦ ?_
    rw [zero_mul]
    exact posSemidef_inner_nonneg_lyap hM w
  have ht_nn : 0 ≤ t := hTilde_nonneg c ε μ ν hvStar_min u
  have hexp_nn : 0 ≤ (t + 1) * Real.exp t := mul_nonneg (by linarith) (Real.exp_pos t).le
  have hinner_eq : ⟪gradLyapPhi c ε μ ν vStar u, M.toEuclideanLin g⟫_ℝ =
      (t + 1) * Real.exp t * ⟪g, M.toEuclideanLin g⟫_ℝ := by
    rw [gradLyapPhi_def, inner_smul_left, conj_trivial]
  by_cases hu_eq : u = uStar
  · subst hu_eq
    have ht0 : hTilde c ε μ ν vStar uStar = 0 :=
      hTilde_at_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos
    have hPhi0 : lyapPhi (hTilde c ε μ ν vStar) uStar = 0 := by
      rw [lyapPhi_def, ht0, zero_mul]
    rw [hPhi0, mul_zero, hinner_eq]
    exact mul_nonneg hexp_nn (posSemidef_inner_nonneg_lyap hM g)
  · have ht_pos : 0 < t := by
      have hv_orth : S.toEuclideanLin u ∈ vJOrth J :=
        cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth hJ c ε μ hν hν_sum hc_aem vStar u
      have hv_ne : S.toEuclideanLin u ≠ vStar := by
        intro heq; apply hu_eq
        have h1 := congrArg (CFC.sqrt G).toEuclideanLin heq
        rw [← toEuclideanLin_mul_apply_lyap,
          cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
            (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
            (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos,
          (projJ_mulVec_eq_self_iff hJ u).mpr hu] at h1
        exact h1
      have hlH := orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
      by_cases hnear : ‖S.toEuclideanLin u - vStar‖ ≤ ε / Real.sqrt 2
      · have h1 := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
          hv_orth hnear
        have hp : 0 < (1 / 8 : ℝ) * orthLambdaMin (hessHEps c ε μ ν vStar) *
            ‖S.toEuclideanLin u - vStar‖ ^ 2 :=
          mul_pos (mul_pos (by norm_num) hlH)
            (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne)))
        exact hp.trans_le (by simpa [t, hTilde_def] using h1)
      · push Not at hnear
        have h1 := HEps_sub_min_ge_far hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
          hv_orth hnear.le
        have hp : 0 < (ε ^ 2 / 16) * orthLambdaMin (hessHEps c ε μ ν vStar) := by positivity
        exact hp.trans_le (by simpa [t, hTilde_def] using h1)
    have hid : (t + 1) * Real.exp t * ‖g‖ ^ 2 =
        lyapPhi (hTilde c ε μ ν vStar) u * (‖g‖ ^ 2 + ‖g‖ ^ 2 / t) := by
      rw [lyapPhi_def]
      change (t + 1) * Real.exp t * ‖g‖ ^ 2 = t * Real.exp t * (‖g‖ ^ 2 + ‖g‖ ^ 2 / t)
      field_simp [ht_pos.ne']
    have hPhi_nn : 0 ≤ lyapPhi (hTilde c ε μ ν vStar) u := mul_nonneg ht_nn (Real.exp_pos t).le
    have hkl := hm_kl u hu hu_eq
    calc m * orthLambdaMin M * lyapPhi (hTilde c ε μ ν vStar) u
        = orthLambdaMin M * (lyapPhi (hTilde c ε μ ν vStar) u * m) := by ring
      _ ≤ orthLambdaMin M * (lyapPhi (hTilde c ε μ ν vStar) u * (‖g‖ ^ 2 + ‖g‖ ^ 2 / t)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkl hPhi_nn) hM_orth_nn
      _ = orthLambdaMin M * ((t + 1) * Real.exp t * ‖g‖ ^ 2) := by rw [hid]
      _ = (t + 1) * Real.exp t * (orthLambdaMin M * ‖g‖ ^ 2) := by ring
      _ ≤ (t + 1) * Real.exp t * ⟪g, M.toEuclideanLin g⟫_ℝ :=
          mul_le_mul_of_nonneg_left hM_ray hexp_nn
      _ = ⟪gradLyapPhi c ε μ ν vStar u, M.toEuclideanLin g⟫_ℝ := hinner_eq.symm

/-- `\eqref{eq:outil-Phip3}`: for ALL `u` (including `u = u*`),
`eigMax (hessLyapPhi c ε μ ν vStar u) ≤ 2 * (6 + ε⁻¹) * eigMax G_*⁻ * (1 + Φ(u))`. -/
theorem eigMax_hessLyapPhi_le {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_meas : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (u : EuclideanSpace ℝ (Fin J)) :
    eigMax (hessLyapPhi c ε μ ν vStar u) ≤
      2 * (6 + ε⁻¹) * eigMax (gradCov c ε μ ν vStar).covariancePseudoInverse *
        (1 + lyapPhi (hTilde c ε μ ν vStar) u) := by
  let G := gradCov c ε μ ν vStar
  let t := hTilde c ε μ ν vStar u
  let g := gradHTilde c ε μ ν vStar u
  let H := hessHTilde c ε μ ν vStar u
  let Φu := lyapPhi (hTilde c ε μ ν vStar) u
  have ht_nn : 0 ≤ t := hTilde_nonneg c ε μ ν hvStar_min u
  have hΦ_nn : 0 ≤ Φu := mul_nonneg ht_nn (Real.exp_pos t).le
  have hexp_ub : Real.exp t ≤ 1 + Φu := exp_hTilde_le_one_add_lyapPhi c ε μ ν vStar u
  have hcoeff1 : (t + 2) * Real.exp t ≤ 3 * (1 + Φu) := by
    have heq : (t + 2) * Real.exp t = Φu + 2 * Real.exp t := by
      dsimp only [Φu, t, lyapPhi_def]; ring
    linarith [hexp_ub, hΦ_nn]
  have hcoeff2 : (t + 1) * Real.exp t ≤ 2 * (1 + Φu) := by
    have heq : (t + 1) * Real.exp t = Φu + Real.exp t := by
      dsimp only [Φu, t, lyapPhi_def]; ring
    linarith [hexp_ub, hΦ_nn]
  have hg_sq : ‖g‖ ^ 2 ≤ 4 * eigMax G.covariancePseudoInverse := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      (norm_gradHTilde_le hJ c ε μ hν hν_sum vStar u) 2
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num,
      eigMax_cfc_sqrt_sq hJ (posSemidef_covariancePseudoInverse G)] at h1
  have hH_ub : eigMax H ≤ ε⁻¹ * eigMax G.covariancePseudoInverse :=
    eigMax_hessHTilde_le hJ c hε μ hν hc_meas vStar u
  have hGinv_nn : 0 ≤ eigMax G.covariancePseudoInverse :=
    eigMax_nonneg_of_posSemidef hJ (posSemidef_covariancePseudoInverse G)
  refine eigMax_le_of_forall hJ _ fun w ↦ ?_
  have hvec_ray : ⟪w, (Matrix.vecMulVec g.ofLp g.ofLp).toEuclideanLin w⟫_ℝ ≤
      ‖g‖ ^ 2 * ‖w‖ ^ 2 := by
    have hid : ⟪w, (Matrix.vecMulVec g.ofLp g.ofLp).toEuclideanLin w⟫_ℝ = ⟪g, w⟫_ℝ ^ 2 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hid]
    have hcs : |⟪g, w⟫_ℝ| ≤ ‖g‖ * ‖w‖ := abs_real_inner_le_norm g w
    have hsq : ⟪g, w⟫_ℝ ^ 2 ≤ (‖g‖ * ‖w‖) ^ 2 := by
      rw [← sq_abs ⟪g, w⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
    simpa [mul_pow] using hsq
  have hH_ray : ⟪w, H.toEuclideanLin w⟫_ℝ ≤ eigMax H * ‖w‖ ^ 2 := rayleigh_le_eigMax H w
  have hexp_nn1 : 0 ≤ (t + 2) * Real.exp t := mul_nonneg (by linarith) (Real.exp_pos t).le
  have hexp_nn2 : 0 ≤ (t + 1) * Real.exp t := mul_nonneg (by linarith) (Real.exp_pos t).le
  have hquad_exp : ⟪w, (hessLyapPhi c ε μ ν vStar u).toEuclideanLin w⟫_ℝ =
      ((t + 2) * Real.exp t) * ⟪w, (Matrix.vecMulVec g.ofLp g.ofLp).toEuclideanLin w⟫_ℝ +
        ((t + 1) * Real.exp t) * ⟪w, H.toEuclideanLin w⟫_ℝ := by
    rw [hessLyapPhi_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, inner_add_right, inner_smul_right, inner_smul_right]
  rw [hquad_exp]
  have hterm1 : ((t + 2) * Real.exp t) *
      ⟪w, (Matrix.vecMulVec g.ofLp g.ofLp).toEuclideanLin w⟫_ℝ ≤
      12 * eigMax G.covariancePseudoInverse * (1 + Φu) * ‖w‖ ^ 2 := by
    calc ((t + 2) * Real.exp t) *
          ⟪w, (Matrix.vecMulVec g.ofLp g.ofLp).toEuclideanLin w⟫_ℝ
        ≤ ((t + 2) * Real.exp t) * (‖g‖ ^ 2 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hvec_ray hexp_nn1
      _ ≤ (3 * (1 + Φu)) * (4 * eigMax G.covariancePseudoInverse * ‖w‖ ^ 2) :=
          mul_le_mul hcoeff1 (mul_le_mul_of_nonneg_right hg_sq (sq_nonneg _))
            (by positivity) (by positivity)
      _ = 12 * eigMax G.covariancePseudoInverse * (1 + Φu) * ‖w‖ ^ 2 := by ring
  have hH_nn : 0 ≤ eigMax H :=
    eigMax_nonneg_of_posSemidef hJ (hessHTilde_posSemidef hJ c hε.le μ hν hc_meas vStar u)
  have hterm2 : ((t + 1) * Real.exp t) * ⟪w, H.toEuclideanLin w⟫_ℝ ≤
      2 * ε⁻¹ * eigMax G.covariancePseudoInverse * (1 + Φu) * ‖w‖ ^ 2 := by
    calc ((t + 1) * Real.exp t) * ⟪w, H.toEuclideanLin w⟫_ℝ
        ≤ ((t + 1) * Real.exp t) * (eigMax H * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hH_ray hexp_nn2
      _ ≤ (2 * (1 + Φu)) * (ε⁻¹ * eigMax G.covariancePseudoInverse * ‖w‖ ^ 2) :=
          mul_le_mul hcoeff2 (mul_le_mul_of_nonneg_right hH_ub (sq_nonneg _))
            (mul_nonneg hH_nn (sq_nonneg _)) (by positivity)
      _ = 2 * ε⁻¹ * eigMax G.covariancePseudoInverse * (1 + Φu) * ‖w‖ ^ 2 := by ring
  linarith

/-- Second-order segment bound for `lyapPhi (hTilde c ε μ ν vStar)`:
if `⟪w, (hessLyapPhi ... (u + t • w)).toEuclideanLin w⟫ ≤ M` for all `t ∈ [0, 1]`, then
`Φ(u + w) ≤ Φ(u) + ⟪gradLyapPhi ... u, w⟫ + M / 2`. -/
theorem lyapPhi_add_le_of_hess_le {X : Type*} [MeasurableSpace X] {J : ℕ} (c : X → Fin J → ℝ)
    {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsFiniteMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (vStar u w : EuclideanSpace ℝ (Fin J)) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪w, (hessLyapPhi c ε μ ν vStar (u + t • w)).toEuclideanLin w⟫_ℝ ≤ M) :
    lyapPhi (hTilde c ε μ ν vStar) (u + w) ≤
      lyapPhi (hTilde c ε μ ν vStar) u + ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ + M / 2 := by
  let φ : ℝ → ℝ := fun t ↦ lyapPhi (hTilde c ε μ ν vStar) (u + t • w)
  let g : ℝ → ℝ := fun t ↦ ⟪gradLyapPhi c ε μ ν vStar (u + t • w), w⟫_ℝ -
    ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ - M * t
  let h : ℝ → ℝ := fun t ↦ φ t - φ 0 - ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ * t - (M / 2) * t ^ 2
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ u + s • w) w t := fun t ↦
    (((hasDerivAt_id t).smul_const w).const_add u).congr_deriv (by simp)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ ⟪gradLyapPhi c ε μ ν vStar (u + t • w), w⟫_ℝ t :=
    fun t ↦ by
      have hgrad := (hasGradientAt_lyapPhi_hTilde c hε μ hν hν_sum hc_int vStar
        (u + t • w)).hasFDerivAt
      exact (hgrad.comp_hasDerivAt t (hline t)).congr_deriv
        InnerProductSpace.toDual_apply_apply
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (⟪w, (hessLyapPhi c ε μ ν vStar (u + t • w)).toEuclideanLin w⟫_ℝ - M) t :=
    fun t ↦ by
      have hgrad_d := (hasFDerivAt_gradLyapPhi_hTilde c hε μ hν hν_sum hc_int vStar
        (u + t • w)).comp_hasDerivAt t (hline t)
      have hinner_d : HasDerivAt (fun s : ℝ ↦ ⟪gradLyapPhi c ε μ ν vStar (u + s • w), w⟫_ℝ)
          ⟪w, (hessLyapPhi c ε μ ν vStar (u + t • w)).toEuclideanLin w⟫_ℝ t := by
        have heq : (fun s : ℝ ↦ ⟪gradLyapPhi c ε μ ν vStar (u + s • w), w⟫_ℝ) =
            (innerSL ℝ w) ∘ gradLyapPhi c ε μ ν vStar ∘ fun s : ℝ ↦ u + s • w :=
          funext fun _ ↦ real_inner_comm _ _
        rw [heq]
        exact (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt t hgrad_d
      have hlin_d : HasDerivAt (fun s : ℝ ↦ M * s) M t := by
        simpa using (hasDerivAt_id t).const_mul M
      exact (hinner_d.sub_const _).sub hlin_d
  have hg_anti : AntitoneOn g (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [(hg_deriv t).deriv]
    exact sub_nonpos.mpr (hM t (interior_subset ht))
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (g t) t := fun t ↦ by
    have hlin1 : HasDerivAt (fun s : ℝ ↦ ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ * s)
        ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ t := by
      simpa using (hasDerivAt_id t).const_mul ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ
    have hquad2 : HasDerivAt (fun s : ℝ ↦ (M / 2) * s ^ 2) (M * t) t := by
      have hp := (hasDerivAt_pow 2 t).const_mul (M / 2)
      exact hp.congr_deriv (by ring)
    exact (((hφ_deriv t).sub_const (φ 0)).sub hlin1).sub hquad2
  have hh_anti : AntitoneOn h (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
    rw [(hh_deriv t).deriv]
    have hg0 : g 0 = 0 := by simp [g]
    exact (hg_anti (Set.left_mem_Icc.mpr zero_le_one) (interior_subset ht)
      (interior_subset ht).1).trans_eq hg0
  have h10 := hh_anti (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0val : h 0 = 0 := by simp [h]
  have h1val : h 1 = lyapPhi (hTilde c ε μ ν vStar) (u + w) -
      lyapPhi (hTilde c ε μ ν vStar) u - ⟪gradLyapPhi c ε μ ν vStar u, w⟫_ℝ - M / 2 := by
    simp [h, φ]
  linarith

/-- **Proposition `prop:boundu` (`\eqref{eq:boundu}`)**:
there exists `d_ε > 0` such that `‖u - u*‖² ≤ d_ε Φ(u)` for all `u ∈ ⟨v_J⟩ᗮ`, where
`u* = G_*^{1/2} v*`. -/
theorem norm_sub_uStar_sq_le_lyapPhi {X : Type*} [MeasurableSpace X] {J : ℕ}
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_orth : vStar ∈ vJOrth J) (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar)) :
    ∃ d > 0, ∀ u ∈ vJOrth J,
      ‖u - (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar‖ ^ 2 ≤
        d * lyapPhi (hTilde c ε μ ν vStar) u := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let S := CFC.sqrt G.covariancePseudoInverse
  let S₁ := CFC.sqrt G
  let uStar := S₁.toEuclideanLin vStar
  obtain ⟨α, hα, C, hcoerc⟩ := HEps_linear_coercive_vJOrth c hε μ hν hν_sum hc_int
  let lH := orthLambdaMin (hessHEps c ε μ ν vStar)
  have hlH_pos : 0 < lH := orthLambdaMin_hessHEps_pos hJ2 c hε μ hν hc_aem vStar
  let K0 : ℝ := C + α * ‖vStar‖ + HEps c ε μ ν vStar
  let B : ℝ := max (ε / Real.sqrt 2 + 1) (2 * K0 / α)
  have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let d₁ : ℝ := 8 / lH
  let d₂ : ℝ := B ^ 2 / ((ε ^ 2 / 16) * lH)
  let d₃ : ℝ := 4 / α ^ 2
  let dv : ℝ := max d₁ (max d₂ d₃)
  have hdv_pos : 0 < dv := lt_of_lt_of_le (by positivity : 0 < d₁) (le_max_left _ _)
  have hG_pos : 0 < eigMax G := lt_of_lt_of_le hGpos (orthLambdaMin_le_eigMax hJ2 G)
  refine ⟨eigMax G * dv, mul_pos hG_pos hdv_pos, fun u hu_orth ↦ ?_⟩
  let v := S.toEuclideanLin u
  have hv_orth : v ∈ vJOrth J :=
    cfc_sqrt_pinv_toEuclideanLin_mem_vJOrth hJ c ε μ hν hν_sum hc_aem vStar u
  have hSuStar : S.toEuclideanLin uStar = vStar :=
    cfc_sqrt_pinv_toEuclideanLin_uStar c ε μ hν hν_sum hc_aem hvStar_orth hGpos
  have hu_rec : u - uStar = S₁.toEuclideanLin (v - vStar) := by
    have hdiff : v - vStar = S.toEuclideanLin (u - uStar) := by
      dsimp only [v]; rw [map_sub, hSuStar]
    rw [hdiff, ← toEuclideanLin_mul_apply_lyap,
      cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse
        (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
        (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar) hGpos]
    have huStar_orth : uStar ∈ vJOrth J := by
      refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
      rw [← toEuclideanLin_mul_apply_lyap,
        projJ_mul_cfc_sqrt (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar)]
    exact ((projJ_mulVec_eq_self_iff hJ _).mpr ((vJOrth J).sub_mem hu_orth huStar_orth)).symm
  have hu_sq : ‖u - uStar‖ ^ 2 ≤ eigMax G * ‖v - vStar‖ ^ 2 := by
    rw [hu_rec]
    have hmul : ‖S₁.toEuclideanLin (v - vStar)‖ ≤ eigMax S₁ * ‖v - vStar‖ :=
      norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) (v - vStar)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
    rwa [mul_pow, eigMax_cfc_sqrt_sq hJ (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)] at h1
  let Δ := hTilde c ε μ ν vStar u
  have hΔ_eq : Δ = HEps c ε μ ν v - HEps c ε μ ν vStar := rfl
  have hΔ_nn : 0 ≤ Δ := hTilde_nonneg c ε μ ν hvStar_min u
  have hPhi_ge_Δ : Δ ≤ lyapPhi (hTilde c ε μ ν vStar) u := by
    rw [lyapPhi_def]
    exact le_mul_of_one_le_right hΔ_nn (Real.one_le_exp hΔ_nn)
  have hv_sq_le : ‖v - vStar‖ ^ 2 ≤ dv * lyapPhi (hTilde c ε μ ν vStar) u := by
    by_cases h1 : ‖v - vStar‖ ≤ ε / Real.sqrt 2
    · have hnear := HEps_sub_min_ge_near hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
        hv_orth h1
      have hle_d1 : ‖v - vStar‖ ^ 2 ≤ d₁ * Δ := by
        have hid : ‖v - vStar‖ ^ 2 = d₁ * ((1 / 8 : ℝ) * lH * ‖v - vStar‖ ^ 2) := by
          dsimp only [d₁]; field_simp [hlH_pos.ne']
        rw [hid]
        exact mul_le_mul_of_nonneg_left hnear (by positivity)
      exact hle_d1.trans (mul_le_mul (le_max_left _ _) hPhi_ge_Δ hΔ_nn hdv_pos.le)
    · push Not at h1
      by_cases h2 : ‖v - vStar‖ ≤ B
      · have hfar := HEps_sub_min_ge_far hJ2 c hε μ hν hν_sum hc_int hvStar_orth hvStar_min
          hv_orth h1.le
        have hB_sq : ‖v - vStar‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have hle_d2 : ‖v - vStar‖ ^ 2 ≤ d₂ * Δ := by
          have hid : B ^ 2 = d₂ * ((ε ^ 2 / 16) * lH) := by
            dsimp only [d₂]; field_simp [hε.ne', hlH_pos.ne']
          exact hB_sq.trans (hid ▸ mul_le_mul_of_nonneg_left hfar (by positivity))
        exact hle_d2.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _))
          hPhi_ge_Δ hΔ_nn hdv_pos.le)
      · push Not at h2
        have hco := hcoerc v hv_orth
        have htri : ‖v - vStar‖ ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
        have hΔ_lin : (α / 2) * ‖v - vStar‖ ≤ Δ := by
          have hK0_le : K0 ≤ (α / 2) * B := by
            have := le_max_right (ε / Real.sqrt 2 + 1) (2 * K0 / α)
            have hmul := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ α / 2)
            have hid : (α / 2) * (2 * K0 / α) = K0 := by field_simp [hα.ne']
            linarith
          have hdiff : α * ‖v - vStar‖ - K0 ≤ Δ := by
            rw [hΔ_eq]
            have := mul_le_mul_of_nonneg_left htri hα.le
            dsimp only [K0]; linarith
          linarith [mul_lt_mul_of_pos_left h2 (half_pos hα)]
        have hΦ_ge_sq : Δ ^ 2 ≤ lyapPhi (hTilde c ε μ ν vStar) u := by
          rw [lyapPhi_def, sq]
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp Δ]) hΔ_nn
        have hsq_lin : ‖v - vStar‖ ^ 2 ≤ d₃ * Δ ^ 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hΔ_lin 2
          have hid : ‖v - vStar‖ ^ 2 = d₃ * ((α / 2) * ‖v - vStar‖) ^ 2 := by
            dsimp only [d₃]; field_simp [hα.ne']; ring
          rw [hid]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
        exact hsq_lin.trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
          hΦ_ge_sq (sq_nonneg _) hdv_pos.le)
  calc ‖u - uStar‖ ^ 2 ≤ eigMax G * ‖v - vStar‖ ^ 2 := hu_sq
    _ ≤ eigMax G * (dv * lyapPhi (hTilde c ε μ ν vStar) u) :=
        mul_le_mul_of_nonneg_left hv_sq_le hG_pos.le
    _ = (eigMax G * dv) * lyapPhi (hTilde c ε μ ν vStar) u := by ring

end LyapunovProperties

/-! ### 2. `L¹` Propagation & Conditional One-Step Drift (`prop:Phip`) -/

section LyapunovDrift

/-- Auxiliary perturbation bound `\eqref{eq:borne_Phi_p}`:
for any `u, w` with `‖w‖ ≤ R` and `vStar` a global minimizer of `HEps`,
`Φ(u + w) ≤ exp(K) * (K + (1 + K) * Φ(u))` where `K = 2 * eigMax (CFC.sqrt G_*⁻) * R`. -/
theorem lyapPhi_add_le_exp_mul {X : Type*} [MeasurableSpace X] {J : ℕ} (hJ : 0 < J)
    (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ) {vStar : EuclideanSpace ℝ (Fin J)}
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (u w : EuclideanSpace ℝ (Fin J)) {R : ℝ} (hR : ‖w‖ ≤ R) :
    let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
    let K := 2 * eigMax S * R
    lyapPhi (hTilde c ε μ ν vStar) (u + w) ≤
      Real.exp K * (K + (1 + K) * lyapPhi (hTilde c ε μ ν vStar) u) := by
  dsimp only
  let S := CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse
  let K := 2 * eigMax S * R
  have hR_nn : 0 ≤ R := (norm_nonneg w).trans hR
  have hS_nn : 0 ≤ eigMax S := eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _)
  have hK_nn : 0 ≤ K := by positivity
  have hH_step : hTilde c ε μ ν vStar (u + w) ≤ hTilde c ε μ ν vStar u + K := by
    rw [hTilde_def, hTilde_def, map_add]
    have habs := abs_HEps_sub_le c hε μ hν hν_sum hc_int (S.toEuclideanLin u)
      (S.toEuclideanLin u + S.toEuclideanLin w)
    rw [add_sub_cancel_left] at habs
    have h1 : HEps c ε μ ν (S.toEuclideanLin u + S.toEuclideanLin w) -
        HEps c ε μ ν (S.toEuclideanLin u) ≤ 2 * ‖S.toEuclideanLin w‖ := (abs_le.mp habs).2
    have h2 : 2 * ‖S.toEuclideanLin w‖ ≤ K := by
      calc 2 * ‖S.toEuclideanLin w‖ ≤ 2 * (eigMax S * ‖w‖) :=
            mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef _) w)
              (by norm_num)
        _ ≤ 2 * (eigMax S * R) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR hS_nn) (by norm_num)
        _ = K := by ring
    linarith
  have ht_nn : 0 ≤ hTilde c ε μ ν vStar (u + w) := hTilde_nonneg c ε μ ν hvStar_min (u + w)
  have hu_nn : 0 ≤ hTilde c ε μ ν vStar u := hTilde_nonneg c ε μ ν hvStar_min u
  have hexp_ub := exp_hTilde_le_one_add_lyapPhi c ε μ ν vStar u
  calc lyapPhi (hTilde c ε μ ν vStar) (u + w)
      = hTilde c ε μ ν vStar (u + w) * Real.exp (hTilde c ε μ ν vStar (u + w)) := rfl
    _ ≤ (hTilde c ε μ ν vStar u + K) * Real.exp (hTilde c ε μ ν vStar u + K) :=
        mul_le_mul hH_step (Real.exp_le_exp.mpr hH_step) (Real.exp_pos _).le (by linarith)
    _ = Real.exp K * (lyapPhi (hTilde c ε μ ν vStar) u +
          K * Real.exp (hTilde c ε μ ν vStar u)) := by
        rw [Real.exp_add, lyapPhi_def]; ring
    _ ≤ Real.exp K * (lyapPhi (hTilde c ε μ ν vStar) u +
          K * (1 + lyapPhi (hTilde c ε μ ν vStar) u)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left hexp_ub hK_nn) _) (Real.exp_pos K).le
    _ = Real.exp K * (K + (1 + K) * lyapPhi (hTilde c ε μ ν vStar) u) := by ring

/-- `L¹` integrability of `Φ(G_*^{1/2} V̂_n)` for every `n : ℕ` whenever
`Φ(G_*^{1/2} V₀) ∈ L¹(μProb)`. -/
theorem integrable_lyapPhi_sgnV {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0} (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (β : ℝ)
    (hc_meas : ∀ j, Measurable (fun x ↦ c x j)) (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) (n : ℕ) :
    Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
        (sgnV c ε ν Xseq V₀ α γ β n ω))) μProb := by
  have hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  let S := CFC.sqrt G.covariancePseudoInverse
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hcont_Phi : Continuous (lyapPhi (hTilde c ε μ ν vStar)) := by
    have hcH := continuous_hTilde c hε μ hν hν_sum hc_int vStar
    exact hcH.mul (Real.continuous_exp.comp hcH)
  have hcont_U : Continuous (fun v : EuclideanSpace ℝ (Fin J) ↦ S₁.toEuclideanLin v) :=
    S₁.toEuclideanLin.toContinuousLinearMap.continuous
  induction n with
  | zero => exact hPhi0_int
  | succ k ih =>
    let R : ℝ := 2 * eigMax S₁ * (k : ℝ) ^ α
    let K : ℝ := 2 * eigMax S * R
    have hsm : StronglyMeasurable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
        (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω))) :=
      (hcont_Phi.comp hcont_U).comp_stronglyMeasurable ((hadpV (k + 1)).mono (ℱ.le (k + 1)))
    have hdom_int : Integrable (fun ω ↦ Real.exp K *
        (K + (1 + K) * lyapPhi (hTilde c ε μ ν vStar)
          (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β k ω)))) μProb :=
      ((integrable_const K).add (ih.const_mul (1 + K))).const_mul (Real.exp K)
    refine hdom_int.mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ lyapPhi (hTilde c ε μ ν vStar)
        (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω)) := by
      rw [lyapPhi_def]
      exact mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min
        (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω)))
        (Real.exp_pos (hTilde c ε μ ν vStar
          (S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω)))).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    let Uk := S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β k ω)
    let Ukp1 := S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (k + 1) ω)
    have hdiff_U : Ukp1 - Uk = -((k : ℝ) ^ α •
        (S₁ * (sgnS c ε ν Xseq V₀ α γ β k ω)⁻¹).toEuclideanLin
          (gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω))) := by
      dsimp only [Ukp1, Uk, S₁, G]
      rw [sgnV_succ, precondNext_def, ← toEuclideanLin_mul_apply_lyap,
        cfc_sqrt_mul_projJ (gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar)
          (gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar),
        map_sub, map_smul, sub_sub_cancel_left, ← toEuclideanLin_mul_apply_lyap]
    have hnorm_diff : ‖Ukp1 - Uk‖ ≤ R := by
      rw [hdiff_U, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) α), toEuclideanLin_mul_apply_lyap]
      let Sk := sgnS c ε ν Xseq V₀ α γ β k ω
      let gk := gradhEps c ε ν (Xseq (k + 1) ω) (sgnV c ε ν Xseq V₀ α γ β k ω)
      have hSk_psd := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β k ω).inv.posSemidef
      have h1 : ‖S₁.toEuclideanLin (Sk⁻¹.toEuclideanLin gk)‖ ≤
          eigMax S₁ * (eigMax Sk⁻¹ * ‖gk‖) :=
        (norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) _).trans
          (mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ hSk_psd gk)
            (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G)))
      have h2 : eigMax Sk⁻¹ * ‖gk‖ ≤ 2 := by
        calc eigMax Sk⁻¹ * ‖gk‖ ≤ 1 * 2 :=
              mul_le_mul (eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ β k ω)
                (norm_gradhEps_le c ε hν hν_sum _ _) (norm_nonneg _) zero_le_one
          _ = 2 := one_mul 2
      have h3 : ‖S₁.toEuclideanLin (Sk⁻¹.toEuclideanLin gk)‖ ≤ 2 * eigMax S₁ := by
        linarith [h1, mul_le_mul_of_nonneg_left h2
          (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G))]
      calc (k : ℝ) ^ α * ‖S₁.toEuclideanLin (Sk⁻¹.toEuclideanLin gk)‖
          ≤ (k : ℝ) ^ α * (2 * eigMax S₁) :=
            mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (Nat.cast_nonneg k) α)
        _ = R := by dsimp only [R]; ring
    change lyapPhi (hTilde c ε μ ν vStar) Ukp1 ≤
      Real.exp K * (K + (1 + K) * lyapPhi (hTilde c ε μ ν vStar) Uk)
    rw [show Ukp1 = Uk + (Ukp1 - Uk) from (add_sub_cancel Uk Ukp1).symm]
    exact lyapPhi_add_le_exp_mul hJ c hε μ hν hν_sum hc_int hvStar_min Uk (Ukp1 - Uk) hnorm_diff

/-- Bounded-initialization criterion: if `‖V₀ ω‖ ≤ R₀` almost everywhere (e.g. deterministic `V₀`),
then `Φ(G_*^{1/2} V₀) ∈ L¹(μProb)`. -/
theorem integrable_lyapPhi_of_norm_le {X Ω : Type*} [MeasurableSpace X] [m0 : MeasurableSpace Ω]
    {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μProb : Measure Ω)
    [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ] {ν : Fin J → ℝ}
    (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hV0_meas : StronglyMeasurable V₀)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    {R₀ : ℝ} (hV0_bdd : ∀ᵐ ω ∂μProb, ‖V₀ ω‖ ≤ R₀) :
    Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb := by
  have hJ : 0 < J := Nat.pos_of_ne_zero fun hz ↦ by subst hz; simp at hν_sum
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  let S := CFC.sqrt G.covariancePseudoInverse
  have hcont_Phi : Continuous (lyapPhi (hTilde c ε μ ν vStar)) := by
    have hcH := continuous_hTilde c hε μ hν hν_sum hc_int vStar
    exact hcH.mul (Real.continuous_exp.comp hcH)
  have hsm : StronglyMeasurable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      (S₁.toEuclideanLin (V₀ ω))) :=
    (hcont_Phi.comp S₁.toEuclideanLin.toContinuousLinearMap.continuous).comp_stronglyMeasurable
      hV0_meas
  let R : ℝ := eigMax S₁ * max R₀ 0
  let K : ℝ := 2 * eigMax S * R
  let B : ℝ := Real.exp K * (K + (1 + K) * lyapPhi (hTilde c ε μ ν vStar) 0)
  refine Integrable.of_bound hsm.aestronglyMeasurable B ?_
  filter_upwards [hV0_bdd] with ω hω
  have hnn : 0 ≤ lyapPhi (hTilde c ε μ ν vStar) (S₁.toEuclideanLin (V₀ ω)) := by
    rw [lyapPhi_def]
    exact mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min (S₁.toEuclideanLin (V₀ ω)))
      (Real.exp_pos (hTilde c ε μ ν vStar (S₁.toEuclideanLin (V₀ ω)))).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hnorm_U : ‖S₁.toEuclideanLin (V₀ ω)‖ ≤ R := by
    calc ‖S₁.toEuclideanLin (V₀ ω)‖ ≤ eigMax S₁ * ‖V₀ ω‖ :=
          norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) (V₀ ω)
      _ ≤ eigMax S₁ * max R₀ 0 :=
          mul_le_mul_of_nonneg_left (hω.trans (le_max_left R₀ 0))
            (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G))
      _ = R := rfl
  simpa only [zero_add] using
    lyapPhi_add_le_exp_mul hJ c hε μ hν hν_sum hc_int hvStar_min 0 (S₁.toEuclideanLin (V₀ ω))
      hnorm_U

/-- Projected inverse eigenvalue domination: `eigMax (P_J A P_J) ≤ eigMax A` for any PSD `A`. -/
theorem eigMax_projJ_conj_le {J : ℕ} (hJ : 0 < J) {A : Matrix (Fin J) (Fin J) ℝ}
    (hA : A.PosSemidef) :
    eigMax (projJ J * A * projJ J) ≤ eigMax A := by
  refine eigMax_le_of_forall hJ _ fun v ↦ ?_
  have h1 := inner_conj_toEuclideanLin_eq (isHermitian_projJ (J := J)) A v
  rw [← h1]
  calc ⟪(projJ J).toEuclideanLin v, A.toEuclideanLin ((projJ J).toEuclideanLin v)⟫_ℝ
      ≤ eigMax A * ‖(projJ J).toEuclideanLin v‖ ^ 2 := rayleigh_le_eigMax A _
    _ ≤ eigMax A * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_projJ_toEuclideanLin_le J v) 2)
          (eigMax_nonneg_of_posSemidef hJ hA)

/-- Asymptotic power bound `eigMax (sgnS ... n ω)⁻¹ ≤ K * n^{-(1 - β)}` for all `n ≥ N₀`. -/
theorem exists_eigMax_sgnS_inv_le_rpow {X Ω : Type*} {J : ℕ} (hJ : 0 < J) (c : X → Fin J → ℝ)
    (ε : ℝ) {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (Xseq : ℕ → Ω → X)
    (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ β : ℝ} (hγ : 0 < γ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    ∃ (N₀ : ℕ) (K : ℝ), J ≤ N₀ ∧ 1 ≤ N₀ ∧ 0 < K ∧
      ∀ n ≥ N₀, ∀ ω : Ω,
        eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ ≤ K * (n : ℝ) ^ (-(1 - β)) := by
  have h1mβ : 0 < 1 - β := sub_pos.mpr hβ1
  set mν := Finset.univ.inf' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hmν : 0 < mν := (Finset.lt_inf'_iff _).mpr fun j _ ↦ hν j
  have hJ_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ
  have hpow_top : Tendsto (fun n : ℕ ↦ ((n : ℝ) / J + 1) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop h1mβ).comp
      (((tendsto_natCast_atTop_atTop.atTop_div_const hJ_pos).atTop_add tendsto_const_nhds))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hpow_top.eventually_ge_atTop (2 * (2 : ℝ) ^ (1 - β)))
  let N₀ : ℕ := max (max N₁ J) 1
  let c_den : ℝ := γ * mν / (2 * (J : ℝ) ^ (1 - β))
  have hc_den : 0 < c_den := by positivity
  let K : ℝ := (1 - β) / c_den
  refine ⟨N₀, K, (le_max_right N₁ J).trans (le_max_left _ 1), le_max_right _ 1, by positivity,
    fun n hn ω ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := ((le_max_left N₁ J).trans (le_max_left _ 1)).trans hn
  have hn_J : J ≤ n := ((le_max_right N₁ J).trans (le_max_left _ 1)).trans hn
  have hn_1 : 1 ≤ n := (le_max_right (max N₁ J) 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
  have hsharp := eigMax_sgnS_inv_le_sharp hJ c ε (fun j ↦ (hν j).le) Xseq V₀ α hγ.le hβ0 hβ1
    hn_J ω
  have hpow_ge : ((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β) ≥
      (1 / 2) * ((n : ℝ) / J) ^ (1 - β) := by
    have h1 : (2 : ℝ) ^ (1 - β) ≤ (1 / 2) * ((n : ℝ) / J + 1) ^ (1 - β) := by
      linarith [hN₁ n hn_N1]
    have h2 : ((n : ℝ) / J) ^ (1 - β) ≤ ((n : ℝ) / J + 1) ^ (1 - β) :=
      Real.rpow_le_rpow (by positivity) (by linarith) h1mβ.le
    linarith
  have hden_ge : c_den * (n : ℝ) ^ (1 - β) ≤
      1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β)) := by
    have hmul_eq : γ * mν * ((1 / 2) * ((n : ℝ) / J) ^ (1 - β)) = c_den * (n : ℝ) ^ (1 - β) := by
      rw [Real.div_rpow hn_pos.le hJ_pos.le]
      dsimp only [c_den]; ring
    linarith [mul_le_mul_of_nonneg_left hpow_ge (mul_nonneg hγ.le hmν.le)]
  have hcd_pos : 0 < c_den * (n : ℝ) ^ (1 - β) := by positivity
  calc eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹
      ≤ (1 - β) / (1 - β + γ * mν * (((n : ℝ) / J + 1) ^ (1 - β) - (2 : ℝ) ^ (1 - β))) := hsharp
    _ ≤ (1 - β) / (c_den * (n : ℝ) ^ (1 - β)) :=
        div_le_div_of_nonneg_left h1mβ.le hcd_pos hden_ge
    _ = K * (n : ℝ) ^ (-(1 - β)) := by
        rw [Real.rpow_neg hn_pos.le]; dsimp only [K]; ring

private lemma orthLambdaMin_sqrt_conj_ge {J : ℕ} (hJ2 : 2 ≤ J)
    {G B : Matrix (Fin J) (Fin J) ℝ} (hG : G.PosSemidef) (_hGv : G.mulVec (vJ J).ofLp = 0)
    (_hGpos : 0 < orthLambdaMin G) (hB : B.PosSemidef) :
    orthLambdaMin G * eigMin B ≤ orthLambdaMin (CFC.sqrt G * B * CFC.sqrt G) := by
  have hJ : 0 < J := by omega
  let S₁ := CFC.sqrt G
  have hS1_herm : S₁.IsHermitian := cfc_sqrt_isHermitian G
  refine le_orthLambdaMin_of_forall_vJOrth hJ2 _ fun w hw ↦ ?_
  have hconj := inner_conj_toEuclideanLin_eq hS1_herm B w
  have hB_ray := eigMin_mul_norm_sq_le B (S₁.toEuclideanLin w)
  have hnorm_S1 : ‖S₁.toEuclideanLin w‖ ^ 2 = ⟪w, G.toEuclideanLin w⟫_ℝ := by
    have h1 := inner_conj_toEuclideanLin_eq hS1_herm (1 : Matrix (Fin J) (Fin J) ℝ) w
    have hsq : S₁ * 1 * S₁ = G := by
      rw [Matrix.mul_one]; exact CFC.sqrt_mul_sqrt_self G hG.nonneg
    rw [hsq] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  have hG_ray := orthLambdaMin_mul_norm_sq_le G hw
  have hB_nn : 0 ≤ eigMin B :=
    le_eigMin_of_forall hJ B fun u ↦ by rw [zero_mul]; exact posSemidef_inner_nonneg_lyap hB u
  calc orthLambdaMin G * eigMin B * ‖w‖ ^ 2
      = eigMin B * (orthLambdaMin G * ‖w‖ ^ 2) := by ring
    _ ≤ eigMin B * ⟪w, G.toEuclideanLin w⟫_ℝ := mul_le_mul_of_nonneg_left hG_ray hB_nn
    _ = eigMin B * ‖S₁.toEuclideanLin w‖ ^ 2 := by rw [hnorm_S1]
    _ ≤ ⟪S₁.toEuclideanLin w, B.toEuclideanLin (S₁.toEuclideanLin w)⟫_ℝ := hB_ray
    _ = ⟪w, (S₁ * B * S₁).toEuclideanLin w⟫_ℝ := hconj

private lemma measurable_mat_mul_lyap {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A B : Ω → Matrix (Fin J) (Fin J) ℝ} (hA : Measurable[m] A) (hB : Measurable[m] B) :
    Measurable[m] (fun ω ↦ A ω * B ω) :=
  Measurable.of_eval_matrix _ fun i j ↦
    Finset.measurable_sum Finset.univ fun k _ ↦
      (hA.eval_matrix (i := i) (j := k)).mul (hB.eval_matrix (i := k) (j := j))

private lemma measurable_mat_toEuclideanLin_lyap {Ω : Type*} {m : MeasurableSpace Ω} {J : ℕ}
    {A : Ω → Matrix (Fin J) (Fin J) ℝ} {v : Ω → EuclideanSpace ℝ (Fin J)}
    (hA : Measurable[m] A) (hv : Measurable[m] v) :
    Measurable[m] (fun ω ↦ (A ω).toEuclideanLin (v ω)) := by
  have hcomp : ∀ i : Fin J, Measurable[m] (fun ω ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) :=
    fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      (hA.eval_matrix (i := i) (j := j)).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin J ↦ ℝ) j).measurable.comp hv)
  have heq : (fun ω ↦ (A ω).toEuclideanLin (v ω)) =
      fun ω ↦ WithLp.toLp 2 (fun i ↦ ∑ j : Fin J, A ω i j * (v ω).ofLp j) := by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin J ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr hcomp)

private lemma lyapPhi_sgnV_step_bound {X Ω : Type*} [MeasurableSpace X] {J : ℕ}
    (hJ2 : 2 ≤ J) (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε) (μ : Measure X)
    [IsProbabilityMeasure μ] {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1)
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J)) (α : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (β : ℝ) {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    {K_S : ℝ} (hKS_pos : 0 < K_S) {n : ℕ} (hn_1 : 1 ≤ n) (ω : Ω)
    (hstep_KS : (n : ℝ) ^ α *
      eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J) ≤ K_S) :
    let G := gradCov c ε μ ν vStar
    let S₁ := CFC.sqrt G
    let S := CFC.sqrt G.covariancePseudoInverse
    let K₀ := 4 * eigMax S * eigMax S₁ * K_S
    let c0Tilde := Real.exp K₀ * (1 + K₀)
    let c_ε := 2 * (2 * (6 + ε⁻¹)) * (eigMax G / orthLambdaMin G) * (1 + c0Tilde)
    let Pn := projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J
    let Vn := sgnV c ε ν Xseq V₀ α γ β n ω
    let Un := S₁.toEuclideanLin Vn
    let Unp1 := S₁.toEuclideanLin (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)
    let un_vec := (Pn * S₁).toEuclideanLin (gradLyapPhi c ε μ ν vStar Un)
    lyapPhi (hTilde c ε μ ν vStar) Unp1 ≤
      lyapPhi (hTilde c ε μ ν vStar) Un -
        (n : ℝ) ^ α * ⟪un_vec, gradhEps c ε ν (Xseq (n + 1) ω) Vn⟫_ℝ +
        c_ε * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2 * (1 + lyapPhi (hTilde c ε μ ν vStar) Un) := by
  have hJ : 0 < J := by omega
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
  dsimp only
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  let S := CFC.sqrt G.covariancePseudoInverse
  let K₀ : ℝ := 4 * eigMax S * eigMax S₁ * K_S
  let c0Tilde : ℝ := Real.exp K₀ * (1 + K₀)
  let δ_ε : ℝ := 2 * (6 + ε⁻¹)
  let c_ε : ℝ := 2 * δ_ε * (eigMax G / orthLambdaMin G) * (1 + c0Tilde)
  let Sn := sgnS c ε ν Xseq V₀ α γ β n ω
  let Pn := projJ J * Sn⁻¹ * projJ J
  let Vn := sgnV c ε ν Xseq V₀ α γ β n ω
  let Vnp1 := sgnV c ε ν Xseq V₀ α γ β (n + 1) ω
  let Un := S₁.toEuclideanLin Vn
  let Unp1 := S₁.toEuclideanLin Vnp1
  let Φf := lyapPhi (hTilde c ε μ ν vStar)
  let gk := gradhEps c ε ν (Xseq (n + 1) ω) Vn
  let w := Unp1 - Un
  let un_vec := (Pn * S₁).toEuclideanLin (gradLyapPhi c ε μ ν vStar Un)
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hG_vJ : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hG_max_pos : 0 < eigMax G := lt_of_lt_of_le hGpos (orthLambdaMin_le_eigMax hJ2 G)
  have hS1_sq : (eigMax S₁) ^ 2 = eigMax G := eigMax_cfc_sqrt_sq hJ hG_psd
  have hGinv_eq : eigMax G.covariancePseudoInverse = (orthLambdaMin G)⁻¹ :=
    eigMax_covariancePseudoInverse hJ2 hG_psd hG_vJ hGpos
  have hS1_nn : 0 ≤ eigMax S₁ := eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G)
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _))) hS1_nn) hKS_pos.le
  have hc0Tilde_pos : 0 < c0Tilde := by positivity
  have hc_ε_pos : 0 < c_ε := by positivity
  have hgk_P : (projJ J).toEuclideanLin gk = gk :=
    (projJ_mulVec_eq_self_iff hJ _).mpr (gradhEps_mem_vJOrth c ε hJ hν hν_sum _ _)
  have hw_eq : w = -((n : ℝ) ^ α • (S₁ * Pn).toEuclideanLin gk) := by
    dsimp only [w, Unp1, Un, Vnp1, Vn, Pn, S₁]
    rw [sgnV_succ, precondNext_def, ← toEuclideanLin_mul_apply_lyap,
      cfc_sqrt_mul_projJ hG_psd hG_vJ, map_sub, map_smul, sub_sub_cancel_left]
    congr 2
    calc (CFC.sqrt G).toEuclideanLin (Sn⁻¹.toEuclideanLin gk)
        = (CFC.sqrt G * projJ J).toEuclideanLin (Sn⁻¹.toEuclideanLin
            ((projJ J).toEuclideanLin gk)) := by rw [cfc_sqrt_mul_projJ hG_psd hG_vJ, hgk_P]
      _ = (CFC.sqrt G * (projJ J * Sn⁻¹ * projJ J)).toEuclideanLin gk := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.mul_assoc]
  have hPn_psd : Pn.PosSemidef := by
    have hP_herm : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
    have h1 := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.posSemidef
      |>.conjTranspose_mul_mul_same (projJ J)
    rwa [hP_herm] at h1
  have hw_norm : ‖w‖ ≤ 2 * eigMax S₁ * (n : ℝ) ^ α * eigMax Pn := by
    rw [hw_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le α),
      toEuclideanLin_mul_apply_lyap]
    have h1 : ‖S₁.toEuclideanLin (Pn.toEuclideanLin gk)‖ ≤
        eigMax S₁ * (eigMax Pn * ‖gk‖) :=
      (norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) _).trans
        (mul_le_mul_of_nonneg_left (norm_mulVec_le_eigMax_mul hJ hPn_psd gk) hS1_nn)
    have h2 : eigMax Pn * ‖gk‖ ≤ 2 * eigMax Pn := by
      have hg_le : ‖gk‖ ≤ 2 := norm_gradhEps_le c ε hν hν_sum (Xseq (n + 1) ω) Vn
      linarith [mul_le_mul_of_nonneg_left hg_le (eigMax_nonneg_of_posSemidef hJ hPn_psd)]
    have h3 : ‖S₁.toEuclideanLin (Pn.toEuclideanLin gk)‖ ≤ 2 * eigMax S₁ * eigMax Pn := by
      calc ‖S₁.toEuclideanLin (Pn.toEuclideanLin gk)‖
          ≤ eigMax S₁ * (2 * eigMax Pn) := h1.trans (mul_le_mul_of_nonneg_left h2 hS1_nn)
        _ = 2 * eigMax S₁ * eigMax Pn := by ring
    calc (n : ℝ) ^ α * ‖S₁.toEuclideanLin (Pn.toEuclideanLin gk)‖
        ≤ (n : ℝ) ^ α * (2 * eigMax S₁ * eigMax Pn) :=
          mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hn_pos.le α)
      _ = 2 * eigMax S₁ * (n : ℝ) ^ α * eigMax Pn := by ring
  have hw_R : ‖w‖ ≤ 2 * eigMax S₁ * K_S := by
    calc ‖w‖ ≤ 2 * eigMax S₁ * ((n : ℝ) ^ α * eigMax Pn) := by linarith [hw_norm]
      _ ≤ 2 * eigMax S₁ * K_S :=
          mul_le_mul_of_nonneg_left hstep_KS (mul_nonneg (by norm_num) hS1_nn)
  have hΦ_Un_nn : 0 ≤ Φf Un :=
    mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min Un) (Real.exp_pos (hTilde c ε μ ν vStar Un)).le
  have hPhi_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + Φf (Un + t • w) ≤
      (1 + c0Tilde) * (1 + Φf Un) := fun t ht ↦ by
    have htw_R : ‖t • w‖ ≤ 2 * eigMax S₁ * K_S := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖w‖ ≤ 1 * (2 * eigMax S₁ * K_S) :=
            mul_le_mul ht.2 hw_R (norm_nonneg _) zero_le_one
        _ = 2 * eigMax S₁ * K_S := one_mul _
    have hstep : Φf (Un + t • w) ≤ Real.exp K₀ * (K₀ + (1 + K₀) * Φf Un) := by
      have hs := lyapPhi_add_le_exp_mul hJ c hε μ hν hν_sum hc_int hvStar_min Un (t • w) htw_R
      dsimp only at hs
      have hK_eq : 2 * eigMax (CFC.sqrt (gradCov c ε μ ν vStar).covariancePseudoInverse) *
          (2 * eigMax S₁ * K_S) = K₀ := by dsimp only [K₀, S, G]; ring
      change lyapPhi (hTilde c ε μ ν vStar) (Un + t • w) ≤ _
      rwa [hK_eq] at hs
    have h1 : Real.exp K₀ * (K₀ + (1 + K₀) * Φf Un) ≤ c0Tilde * (1 + Φf Un) := by
      dsimp only [c0Tilde]
      nlinarith [Real.exp_pos K₀, hΦ_Un_nn]
    linarith [hstep, h1, hΦ_Un_nn]
  let M_seg : ℝ := 2 * c_ε * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2 * (1 + Φf Un)
  have hhess_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪w, (hessLyapPhi c ε μ ν vStar (Un + t • w)).toEuclideanLin w⟫_ℝ ≤ M_seg :=
    fun t ht ↦ by
      have hray := rayleigh_le_eigMax (hessLyapPhi c ε μ ν vStar (Un + t • w)) w
      have heig := eigMax_hessLyapPhi_le hJ c hε μ hν hν_sum hc_aem hvStar_min (Un + t • w)
      have hw_sq : ‖w‖ ^ 2 ≤ 4 * eigMax G * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2 := by
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        have hrp : ((n : ℝ) ^ α) ^ 2 = (n : ℝ) ^ (2 * α) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ α) 2, ← Real.rpow_mul hn_pos.le]
          congr 1; ring
        calc ‖w‖ ^ 2 ≤ (2 * eigMax S₁ * (n : ℝ) ^ α * eigMax Pn) ^ 2 := hpow
          _ = 4 * (eigMax S₁) ^ 2 * ((n : ℝ) ^ α) ^ 2 * (eigMax Pn) ^ 2 := by ring
          _ = 4 * eigMax G * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2 := by rw [hS1_sq, hrp]
      have heig_seg : eigMax (hessLyapPhi c ε μ ν vStar (Un + t • w)) ≤
          δ_ε * (orthLambdaMin G)⁻¹ * (1 + c0Tilde) * (1 + Φf Un) := by
        calc eigMax (hessLyapPhi c ε μ ν vStar (Un + t • w))
            ≤ δ_ε * eigMax G.covariancePseudoInverse * (1 + Φf (Un + t • w)) := heig
          _ = δ_ε * (orthLambdaMin G)⁻¹ * (1 + Φf (Un + t • w)) := by rw [hGinv_eq]
          _ ≤ δ_ε * (orthLambdaMin G)⁻¹ * ((1 + c0Tilde) * (1 + Φf Un)) :=
              mul_le_mul_of_nonneg_left (hPhi_seg t ht) (by positivity)
          _ = δ_ε * (orthLambdaMin G)⁻¹ * (1 + c0Tilde) * (1 + Φf Un) := by ring
      have h1Φ_nn : 0 ≤ 1 + Φf Un := by linarith [hΦ_Un_nn]
      calc ⟪w, (hessLyapPhi c ε μ ν vStar (Un + t • w)).toEuclideanLin w⟫_ℝ
          ≤ eigMax (hessLyapPhi c ε μ ν vStar (Un + t • w)) * ‖w‖ ^ 2 := hray
        _ ≤ (δ_ε * (orthLambdaMin G)⁻¹ * (1 + c0Tilde) * (1 + Φf Un)) *
              (4 * eigMax G * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2) := by
            by_cases hw0 : ‖w‖ ^ 2 = 0
            · rw [hw0, mul_zero]; positivity
            · have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
              exact mul_le_mul heig_seg hw_sq hw_pos.le (by positivity)
        _ = M_seg := by
            dsimp only [M_seg, c_ε]
            field_simp [hGpos.ne']; ring
  have htaylor := lyapPhi_add_le_of_hess_le c hε μ hν hν_sum hc_int vStar Un w hhess_seg
  have hUnp1_eq : Un + w = Unp1 := add_sub_cancel Un Unp1
  rw [hUnp1_eq] at htaylor
  have hlin : ⟪gradLyapPhi c ε μ ν vStar Un, w⟫_ℝ = -(n : ℝ) ^ α * ⟪un_vec, gk⟫_ℝ := by
    rw [hw_eq, inner_neg_right, inner_smul_right]
    have hsym_Pn : Pnᵀ = Pn := by
      have hSinv_sym : (Sn⁻¹)ᵀ = Sn⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ β n ω).inv.isHermitian.eq]
      dsimp only [Pn]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, projJ_transpose, hSinv_sym,
        Matrix.mul_assoc]
    have htr_PS : (Pn * S₁)ᵀ = S₁ * Pn := by
      rw [Matrix.transpose_mul, cfc_sqrt_transpose, hsym_Pn]
    have hadj := inner_toEuclideanLin_transpose (Pn * S₁) (gradLyapPhi c ε μ ν vStar Un) gk
    rw [htr_PS] at hadj
    dsimp only [un_vec]
    linarith [congrArg ((n : ℝ) ^ α * ·) hadj]
  have hM_half : M_seg / 2 = c_ε * (n : ℝ) ^ (2 * α) * (eigMax Pn) ^ 2 * (1 + Φf Un) := by
    dsimp only [M_seg]; ring
  linarith [htaylor, hlin, hM_half]

/-- **Sharp projected-inverse conditional Lyapunov drift**:
under any valid KL lower constant `m > 0` for `hTilde`, for `0 ≤ α < 1/2`, `0 ≤ β`,
`α + β < 1/2`, and `0 < γ`, there exist `n₀ ≥ J` and `c_ε > 0` such that for all `n ≥ n₀`,
`E[Φ(Û_{n+1}) | ℱ_n] ≤ (1 - m * n^α * orthLambdaMin G_* * eigMin S_n⁻¹ / 2) Φ(Û_n) +
  c_ε * n^{2α} * eigMax (P_J * S_n⁻¹ * P_J)²` almost surely. -/
theorem condExp_lyapPhi_sgnV_succ_le_proj {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ : α + β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (_hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb)
    {m : ℝ} (hm_pos : 0 < m)
    (hm_kl : ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
      m ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u) :
    ∃ (n₀ : ℕ) (c_ε : ℝ), J ≤ n₀ ∧ 0 < c_ε ∧
      ∀ n ≥ n₀,
        μProb[fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)) | ℱ n] ≤ᵐ[μProb]
        fun ω ↦
          (1 - (m * (n : ℝ) ^ α * orthLambdaMin (gradCov c ε μ ν vStar) *
              eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2) *
            lyapPhi (hTilde c ε μ ν vStar)
              ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
                (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c_ε * (n : ℝ) ^ (2 * α) *
            (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  have hβ1 : β < 1 := by linarith
  have hc_aem : ∀ j, AEStronglyMeasurable (fun x ↦ c x j) μ :=
    fun j ↦ (hc_int j).aestronglyMeasurable
  let G := gradCov c ε μ ν vStar
  let S₁ := CFC.sqrt G
  let S := CFC.sqrt G.covariancePseudoInverse
  have hG_psd : G.PosSemidef := gradCov_posSemidef c ε μ hν hν_sum hc_aem vStar
  have hG_vJ : G.mulVec (vJ J).ofLp = 0 := gradCov_mulVec_vJ c ε μ hν hν_sum hc_aem vStar
  have hG_max_pos : 0 < eigMax G := lt_of_lt_of_le hGpos (orthLambdaMin_le_eigMax hJ2 G)
  obtain ⟨N₁, K_S, hJN₁, h1N₁, hKS_pos, hKS_le⟩ :=
    exists_eigMax_sgnS_inv_le_rpow hJ c ε hν Xseq V₀ α hγ hβ0 hβ1
  let K₀ : ℝ := 4 * eigMax S * eigMax S₁ * K_S
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _)))
      (eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef _))) hKS_pos.le
  let c0Tilde : ℝ := Real.exp K₀ * (1 + K₀)
  have hc0Tilde_pos : 0 < c0Tilde := by positivity
  let δ_ε : ℝ := 2 * (6 + ε⁻¹)
  let c_ε : ℝ := 2 * δ_ε * (eigMax G / orthLambdaMin G) * (1 + c0Tilde)
  have hc_ε_pos : 0 < c_ε := by positivity
  set Mν := Finset.univ.sup' ⟨⟨0, hJ⟩, Finset.mem_univ _⟩ ν
  have hMν_nn : 0 ≤ Mν := (hν ⟨0, hJ⟩).le.trans (Finset.le_sup' ν (Finset.mem_univ ⟨0, hJ⟩))
  let C_min : ℝ := 1 + (4 + 2 * γ * Mν)
  have hC_min_pos : 0 < C_min := by positivity
  have htend_zero : Tendsto (fun n : ℕ ↦
      2 * c_ε * K_S ^ 2 * (n : ℝ) ^ (α + 2 * β - 1)) atTop (𝓝 0) := by
    have hrp0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - α - 2 * β))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α - 2 * β)).comp tendsto_natCast_atTop_atTop
    have hm0 := hrp0.const_mul (2 * c_ε * K_S ^ 2)
    rw [mul_zero] at hm0
    refine hm0.congr fun n ↦ ?_
    have hexp_eq : -(1 - α - 2 * β) = α + 2 * β - 1 := by ring
    rw [hexp_eq]
  have htarget_pos : 0 < m * orthLambdaMin G / C_min := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (htend_zero.eventually (gt_mem_nhds htarget_pos))
  let n₀ : ℕ := max N₁ N₂
  refine ⟨n₀, c_ε, hJN₁.trans (le_max_left _ _), hc_ε_pos, fun n hn ↦ ?_⟩
  have hn_N1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn_N2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  have hn_1 : 1 ≤ n := h1N₁.trans hn_N1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_1
  have hadpV := stronglyAdapted_sgnV c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  have hadpS := adapted_sgnS c ε ν Xseq V₀ α γ β hc_meas hX_meas hV0_meas
  let Vn : Ω → EuclideanSpace ℝ (Fin J) := sgnV c ε ν Xseq V₀ α γ β n
  let Vnp1 : Ω → EuclideanSpace ℝ (Fin J) := sgnV c ε ν Xseq V₀ α γ β (n + 1)
  let Sn : Ω → Matrix (Fin J) (Fin J) ℝ := sgnS c ε ν Xseq V₀ α γ β n
  let Pn : Ω → Matrix (Fin J) (Fin J) ℝ := fun ω ↦ projJ J * (Sn ω)⁻¹ * projJ J
  let Un : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ S₁.toEuclideanLin (Vn ω)
  let Unp1 : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦ S₁.toEuclideanLin (Vnp1 ω)
  let Φf := lyapPhi (hTilde c ε μ ν vStar)
  have hcont_Phi : Continuous Φf := by
    have hcH := continuous_hTilde c hε μ hν hν_sum hc_int vStar
    exact hcH.mul (Real.continuous_exp.comp hcH)
  have hcont_gradPhi : Continuous (gradLyapPhi c ε μ ν vStar) := continuous_iff_continuousAt.mpr
    fun u ↦ (hasFDerivAt_gradLyapPhi_hTilde c hε μ hν hν_sum hc_int vStar
      u).differentiableAt.continuousAt
  have hstep_KS : ∀ ω, (n : ℝ) ^ α * eigMax (Pn ω) ≤ K_S := fun ω ↦ by
    have hP_le : eigMax (Pn ω) ≤ eigMax (Sn ω)⁻¹ :=
      eigMax_projJ_conj_le hJ (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
    have hS_le := hKS_le n hn_N1 ω
    have hpow_le : (n : ℝ) ^ α * (n : ℝ) ^ (-(1 - β)) ≤ 1 := by
      rw [← Real.rpow_add hn_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (by linarith)
    calc (n : ℝ) ^ α * eigMax (Pn ω)
        ≤ (n : ℝ) ^ α * (K_S * (n : ℝ) ^ (-(1 - β))) :=
          mul_le_mul_of_nonneg_left (hP_le.trans hS_le) (Real.rpow_nonneg hn_pos.le α)
      _ = K_S * ((n : ℝ) ^ α * (n : ℝ) ^ (-(1 - β))) := by ring
      _ ≤ K_S * 1 := mul_le_mul_of_nonneg_left hpow_le hKS_pos.le
      _ = K_S := mul_one K_S
  let un_vec : Ω → EuclideanSpace ℝ (Fin J) := fun ω ↦
    (Pn ω * S₁).toEuclideanLin (gradLyapPhi c ε μ ν vStar (Un ω))
  let F : X → EuclideanSpace ℝ (Fin J) × EuclideanSpace ℝ (Fin J) → ℝ :=
    fun x p ↦ ⟪p.2, gradhEps c ε ν x p.1⟫_ℝ
  have hpt : ∀ ω, Φf (Unp1 ω) ≤ Φf (Un ω) - (n : ℝ) ^ α * F (Xseq (n + 1) ω) (Vn ω, un_vec ω) +
      c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 * (1 + Φf (Un ω)) := fun ω ↦
    lyapPhi_sgnV_step_bound hJ2 c hε μ hν hν_sum hc_int Xseq V₀ α hγ.le β hvStar_min hGpos
      hKS_pos hn_1 ω (hstep_KS ω)
  have hPhi_int_n := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas
    hc_int hX_meas hV0_meas hvStar_min hPhi0_int n
  have hPhi_int_np1 := integrable_lyapPhi_sgnV c hε μProb μ hν hν_sum Xseq V₀ α hγ.le β hc_meas
    hc_int hX_meas hV0_meas hvStar_min hPhi0_int (n + 1)
  have hUn_meas : StronglyMeasurable[ℱ n] Un :=
    S₁.toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable (hadpV n)
  have hinvm_meas : Measurable (fun M : Matrix (Fin J) (Fin J) ℝ ↦ M⁻¹) :=
    TauCeti.measurable_matrix_inv
  have hPn_meas : Measurable[ℱ n] Pn :=
    measurable_mat_mul_lyap (measurable_mat_mul_lyap measurable_const (hinvm_meas.comp (hadpS n)))
      measurable_const
  have hun_meas : Measurable[ℱ n] un_vec :=
    measurable_mat_toEuclideanLin_lyap (measurable_mat_mul_lyap hPn_meas measurable_const)
      (hcont_gradPhi.measurable.comp hUn_meas.measurable)
  have hF_meas : Measurable (Function.uncurry F) :=
    measurable_inner_comp (measurable_snd.comp measurable_snd)
      (measurable_gradhEps_comp c ε ν hc_meas measurable_fst (measurable_fst.comp measurable_snd))
  have hun_int : Integrable un_vec μProb := by
    have hsm : AEStronglyMeasurable un_vec μProb :=
      (hun_meas.mono (ℱ.le n) le_rfl).stronglyMeasurable.aestronglyMeasurable
    let C_u : ℝ := 2 * eigMax S * eigMax S₁
    have hdom : Integrable (fun ω ↦ C_u * (1 + 2 * Φf (Un ω))) μProb :=
      ((integrable_const (1 : ℝ)).add (hPhi_int_n.const_mul 2)).const_mul C_u
    refine hdom.mono' hsm (ae_of_all _ fun ω ↦ ?_)
    have hPn_le1 : eigMax (Pn ω) ≤ 1 :=
      (eigMax_projJ_conj_le hJ
        (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef).trans
        (eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ.le β n ω)
    have hPn_psd : (Pn ω).PosSemidef := by
      have hP_herm : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
      have h1 := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
        |>.conjTranspose_mul_mul_same (projJ J)
      rwa [hP_herm] at h1
    have hS1_nn : 0 ≤ eigMax S₁ := eigMax_nonneg_of_posSemidef hJ (cfc_sqrt_posSemidef G)
    have hg_norm : ‖gradLyapPhi c ε μ ν vStar (Un ω)‖ ≤ 2 * eigMax S * (1 + 2 * Φf (Un ω)) := by
      rw [gradLyapPhi_def, norm_smul, Real.norm_eq_abs]
      have ht_nn := hTilde_nonneg c ε μ ν hvStar_min (Un ω)
      have hΦ_nn : 0 ≤ Φf (Un ω) :=
        mul_nonneg ht_nn (Real.exp_pos (hTilde c ε μ ν vStar (Un ω))).le
      have hexp := exp_hTilde_le_one_add_lyapPhi c ε μ ν vStar (Un ω)
      have hsc_nn : 0 ≤ (hTilde c ε μ ν vStar (Un ω) + 1) *
          Real.exp (hTilde c ε μ ν vStar (Un ω)) :=
        mul_nonneg (by linarith) (Real.exp_pos (hTilde c ε μ ν vStar (Un ω))).le
      have hsc_ub : (hTilde c ε μ ν vStar (Un ω) + 1) *
          Real.exp (hTilde c ε μ ν vStar (Un ω)) ≤ 1 + 2 * Φf (Un ω) := by
        have heq : (hTilde c ε μ ν vStar (Un ω) + 1) *
            Real.exp (hTilde c ε μ ν vStar (Un ω)) =
            Φf (Un ω) + Real.exp (hTilde c ε μ ν vStar (Un ω)) := by
          dsimp only [Φf, lyapPhi_def]; ring
        linarith [hexp, hΦ_nn]
      rw [abs_of_nonneg hsc_nn]
      calc (hTilde c ε μ ν vStar (Un ω) + 1) * Real.exp (hTilde c ε μ ν vStar (Un ω)) *
            ‖gradHTilde c ε μ ν vStar (Un ω)‖
          ≤ (1 + 2 * Φf (Un ω)) * (2 * eigMax S) :=
            mul_le_mul hsc_ub (norm_gradHTilde_le hJ c ε μ hν hν_sum vStar (Un ω))
              (norm_nonneg _) (by linarith)
        _ = 2 * eigMax S * (1 + 2 * Φf (Un ω)) := by ring
    dsimp only [un_vec]
    rw [toEuclideanLin_mul_apply_lyap]
    calc ‖(Pn ω).toEuclideanLin (S₁.toEuclideanLin (gradLyapPhi c ε μ ν vStar (Un ω)))‖
        ≤ eigMax (Pn ω) * (eigMax S₁ * ‖gradLyapPhi c ε μ ν vStar (Un ω)‖) :=
          (norm_mulVec_le_eigMax_mul hJ hPn_psd _).trans
            (mul_le_mul_of_nonneg_left
              (norm_mulVec_le_eigMax_mul hJ (cfc_sqrt_posSemidef G) _)
              (eigMax_nonneg_of_posSemidef hJ hPn_psd))
      _ ≤ 1 * (eigMax S₁ * (2 * eigMax S * (1 + 2 * Φf (Un ω)))) :=
          mul_le_mul hPn_le1
            (mul_le_mul_of_nonneg_left hg_norm hS1_nn)
            (mul_nonneg hS1_nn (norm_nonneg _)) zero_le_one
      _ = C_u * (1 + 2 * Φf (Un ω)) := by dsimp only [C_u]; ring
  have hF_int : Integrable (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un_vec ω)) μProb := by
    have hg_m : Measurable (fun ω ↦ gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)) :=
      measurable_gradhEps_comp c ε ν hc_meas ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl)
        ((hadpV n).measurable.mono (ℱ.le n) le_rfl)
    have hsm : AEStronglyMeasurable (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un_vec ω)) μProb :=
      (measurable_inner_comp (hun_meas.mono (ℱ.le n) le_rfl)
        hg_m).stronglyMeasurable.aestronglyMeasurable
    refine (hun_int.norm.const_mul 2).mono' hsm (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |⟪un_vec ω, gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)⟫_ℝ|
        ≤ ‖un_vec ω‖ * ‖gradhEps c ε ν (Xseq (n + 1) ω) (Vn ω)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖un_vec ω‖ * 2 := mul_le_mul_of_nonneg_left (norm_gradhEps_le c ε hν hν_sum _ _)
          (norm_nonneg _)
      _ = 2 * ‖un_vec ω‖ := by ring
  have hcond_F := condExp_comp_of_indep (ℱ.le n) ((hX_meas n).mono (ℱ.le (n + 1)) le_rfl)
    (hX_law n) (hX_indep n) ((hadpV n).measurable.prodMk hun_meas) hF_meas hF_int
  let T1 : Ω → ℝ := fun ω ↦ Φf (Un ω)
  let T2 : Ω → ℝ := fun ω ↦ (n : ℝ) ^ α * F (Xseq (n + 1) ω) (Vn ω, un_vec ω)
  let T3 : Ω → ℝ := fun ω ↦ c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 * (1 + Φf (Un ω))
  have hT1_sm : StronglyMeasurable[ℱ n] T1 := hcont_Phi.comp_stronglyMeasurable hUn_meas
  have hT2_int : Integrable T2 μProb := hF_int.const_mul ((n : ℝ) ^ α)
  have hT3_sm : StronglyMeasurable[ℱ n] T3 := by
    have heig_sm : StronglyMeasurable[ℱ n]
        (fun ω ↦ c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2) :=
      (((continuous_eigMax.pow 2).const_mul
        (c_ε * (n : ℝ) ^ (2 * α))).measurable.comp hPn_meas).stronglyMeasurable
    exact heig_sm.mul (stronglyMeasurable_const.add hT1_sm)
  have hT3_int : Integrable T3 μProb := by
    refine (((integrable_const (1 : ℝ)).add hPhi_int_n).const_mul
      (c_ε * (n : ℝ) ^ (2 * α))).mono'
      (hT3_sm.mono (ℱ.le n)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have hPn_psd : (Pn ω).PosSemidef := by
      have hP_herm : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
      have h1 := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
        |>.conjTranspose_mul_mul_same (projJ J)
      rwa [hP_herm] at h1
    have hPn_le1 : eigMax (Pn ω) ≤ 1 :=
      (eigMax_projJ_conj_le hJ
        (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef).trans
        (eigMax_sgnS_inv_le_one hJ c ε ν Xseq V₀ α hγ.le β n ω)
    have hsq1 : (eigMax (Pn ω)) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (eigMax_nonneg_of_posSemidef hJ hPn_psd) hPn_le1 2
    have hΦ_nn : 0 ≤ Φf (Un ω) :=
      mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min (Un ω))
        (Real.exp_pos (hTilde c ε μ ν vStar (Un ω))).le
    have h1Φ_nn : 0 ≤ 1 + Φf (Un ω) := by linarith [hΦ_nn]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 * (1 + Φf (Un ω))
        ≤ c_ε * (n : ℝ) ^ (2 * α) * 1 * (1 + Φf (Un ω)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq1 (by positivity)) h1Φ_nn
      _ = c_ε * (n : ℝ) ^ (2 * α) * (1 + Φf (Un ω)) := by ring
  have hmono := condExp_mono (m := ℱ n) hPhi_int_np1 ((hPhi_int_n.sub hT2_int).add hT3_int)
    (ae_of_all _ hpt)
  have hcond_T1 : μProb[T1 | ℱ n] = T1 := condExp_of_stronglyMeasurable (ℱ.le n) hT1_sm hPhi_int_n
  have hcond_T3 : μProb[T3 | ℱ n] = T3 := condExp_of_stronglyMeasurable (ℱ.le n) hT3_sm hT3_int
  have hcond_T2 : μProb[T2 | ℱ n] =ᵐ[μProb]
      fun ω ↦ (n : ℝ) ^ α * ∫ x, F x (Vn ω, un_vec ω) ∂μ := by
    refine (condExp_smul (μ := μProb) ((n : ℝ) ^ α)
      (fun ω ↦ F (Xseq (n + 1) ω) (Vn ω, un_vec ω)) (ℱ n)).trans ?_
    filter_upwards [hcond_F] with ω hω
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg ((n : ℝ) ^ α * ·) hω
  have hint_F : ∀ ω, ∫ x, F x (Vn ω, un_vec ω) ∂μ =
      ⟪gradLyapPhi c ε μ ν vStar (Un ω),
        (S₁ * (Sn ω)⁻¹ * S₁).toEuclideanLin (gradHTilde c ε μ ν vStar (Un ω))⟫_ℝ := fun ω ↦ by
    have hgrad_int := integrable_gradhEps c ε μ hν hν_sum hc_aem (Vn ω)
    have hcomm := (innerSL ℝ (un_vec ω)).integral_comp_comm hgrad_int
    have h1 : ∫ x, F x (Vn ω, un_vec ω) ∂μ = ⟪un_vec ω, gradHEps c ε μ ν (Vn ω)⟫_ℝ := by
      simpa only [F, innerSL_apply_apply, gradHEps_def] using hcomm
    rw [h1]
    have hVn_orth : Vn ω ∈ vJOrth J := sgnV_mem_vJOrth hJ c ε ν Xseq V₀ α γ β _hV0_orth n ω
    have hSUn : S.toEuclideanLin (Un ω) = Vn ω := by
      dsimp only [Un]
      rw [← toEuclideanLin_mul_apply_lyap,
        cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG_psd hG_vJ hGpos,
        (projJ_mulVec_eq_self_iff hJ (Vn ω)).mpr hVn_orth]
    have hg_orth : gradHEps c ε μ ν (Vn ω) ∈ vJOrth J :=
      gradHEps_mem_vJOrth hJ c ε μ hν hν_sum hc_aem (Vn ω)
    have hg_rel : gradHEps c ε μ ν (Vn ω) =
        S₁.toEuclideanLin (gradHTilde c ε μ ν vStar (Un ω)) := by
      rw [gradHTilde_def, hSUn, ← toEuclideanLin_mul_apply_lyap,
        cfc_sqrt_mul_cfc_sqrt_covariancePseudoInverse hG_psd hG_vJ hGpos,
        (projJ_mulVec_eq_self_iff hJ _).mpr hg_orth]
    have hsym_Pn : (Pn ω)ᵀ = Pn ω := by
      have hSinv_sym : ((Sn ω)⁻¹)ᵀ = (Sn ω)⁻¹ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
          (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.isHermitian.eq]
      dsimp only [Pn]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, projJ_transpose, hSinv_sym, Matrix.mul_assoc]
    have hadj := inner_toEuclideanLin_transpose (Pn ω * S₁)
      (gradLyapPhi c ε μ ν vStar (Un ω)) (gradHEps c ε μ ν (Vn ω))
    have htr : (Pn ω * S₁)ᵀ = S₁ * Pn ω := by
      rw [Matrix.transpose_mul, cfc_sqrt_transpose, hsym_Pn]
    have hSPnS : S₁ * Pn ω * S₁ = S₁ * (Sn ω)⁻¹ * S₁ := by
      dsimp only [Pn]
      calc S₁ * (projJ J * (Sn ω)⁻¹ * projJ J) * S₁
          = (S₁ * projJ J) * (Sn ω)⁻¹ * (projJ J * S₁) := by simp only [Matrix.mul_assoc]
        _ = S₁ * (Sn ω)⁻¹ * S₁ := by
            rw [cfc_sqrt_mul_projJ hG_psd hG_vJ, projJ_mul_cfc_sqrt hG_psd hG_vJ]
    rw [htr] at hadj
    rw [hadj, hg_rel, ← toEuclideanLin_mul_apply_lyap, hSPnS]
  have habsorb : ∀ ω,
      Φf (Un ω) - (n : ℝ) ^ α * ⟪gradLyapPhi c ε μ ν vStar (Un ω),
          (S₁ * (Sn ω)⁻¹ * S₁).toEuclideanLin (gradHTilde c ε μ ν vStar (Un ω))⟫_ℝ +
        c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 * (1 + Φf (Un ω)) ≤
      (1 - (m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (Sn ω)⁻¹) / 2) * Φf (Un ω) +
        c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 := fun ω ↦ by
    have hUn_orth : Un ω ∈ vJOrth J := by
      refine (projJ_mulVec_eq_self_iff hJ _).mp ?_
      dsimp only [Un]
      rw [← toEuclideanLin_mul_apply_lyap, projJ_mul_cfc_sqrt hG_psd hG_vJ]
    have hSn_inv_psd := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
    have hM_psd : (S₁ * (Sn ω)⁻¹ * S₁).PosSemidef := by
      have hS1_herm : S₁ᴴ = S₁ := (cfc_sqrt_isHermitian G).eq
      have h1 := hSn_inv_psd.conjTranspose_mul_mul_same S₁
      rwa [hS1_herm] at h1
    have hkl_step := inner_gradLyapPhi_mul_gradHTilde_ge hJ2 c hε μ hν hν_sum hc_int hvStar_orth
      hvStar_min hGpos hm_pos.le hm_kl hM_psd hUn_orth
    have hlM_ge : orthLambdaMin G * eigMin (Sn ω)⁻¹ ≤ orthLambdaMin (S₁ * (Sn ω)⁻¹ * S₁) :=
      orthLambdaMin_sqrt_conj_ge hJ2 hG_psd hG_vJ hGpos hSn_inv_psd
    have hΦ_nn : 0 ≤ Φf (Un ω) :=
      mul_nonneg (hTilde_nonneg c ε μ ν hvStar_min (Un ω))
        (Real.exp_pos (hTilde c ε μ ν vStar (Un ω))).le
    have hinner_ge : m * (orthLambdaMin G * eigMin (Sn ω)⁻¹) * Φf (Un ω) ≤
        ⟪gradLyapPhi c ε μ ν vStar (Un ω),
          (S₁ * (Sn ω)⁻¹ * S₁).toEuclideanLin (gradHTilde c ε μ ν vStar (Un ω))⟫_ℝ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlM_ge hm_pos.le) hΦ_nn).trans
        hkl_step
    have hPn_le_Sn : eigMax (Pn ω) ≤ K_S * (n : ℝ) ^ (-(1 - β)) :=
      (eigMax_projJ_conj_le hJ hSn_inv_psd).trans (hKS_le n hn_N1 ω)
    have hPn_nn : 0 ≤ eigMax (Pn ω) := by
      have hP_herm : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
      have h1 := hSn_inv_psd.conjTranspose_mul_mul_same (projJ J)
      rw [hP_herm] at h1
      exact eigMax_nonneg_of_posSemidef hJ h1
    have hPn_sq : (eigMax (Pn ω)) ^ 2 ≤ K_S ^ 2 * (n : ℝ) ^ (-2 * (1 - β)) := by
      refine (pow_le_pow_left₀ hPn_nn hPn_le_Sn 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 - β))) 2, ← Real.rpow_mul hn_pos.le]
      congr 2; ring
    have hmin_ge : (C_min * (n : ℝ))⁻¹ ≤ eigMin (Sn ω)⁻¹ := by
      have h1 := eigMin_sgnS_inv_ge hJ c ε hν hν_sum Xseq V₀ α hγ.le β hβ0 n ω
      have hden_le : 1 + (4 + 2 * γ * Mν) * (n : ℝ) ≤ C_min * (n : ℝ) := by
        dsimp only [C_min]; nlinarith [hn_ge1]
      exact (inv_anti₀ (by positivity) hden_le).trans h1
    have hN2_le : 2 * c_ε * K_S ^ 2 * (n : ℝ) ^ (α + 2 * β - 1) ≤
        m * orthLambdaMin G / C_min := (hN₂ n hn_N2).le
    have hquad_le_lin : 2 * c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 ≤
        m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (Sn ω)⁻¹ := by
      have hrp_split : (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β)) =
          (n : ℝ) ^ (α + 2 * β - 1) * (n : ℝ) ^ (α - 1) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
        congr 1; ring
      have h1 : 2 * c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2 ≤
          (2 * c_ε * K_S ^ 2 * (n : ℝ) ^ (α + 2 * β - 1)) * (n : ℝ) ^ (α - 1) := by
        calc 2 * c_ε * (n : ℝ) ^ (2 * α) * (eigMax (Pn ω)) ^ 2
            ≤ 2 * c_ε * (n : ℝ) ^ (2 * α) * (K_S ^ 2 * (n : ℝ) ^ (-2 * (1 - β))) :=
              mul_le_mul_of_nonneg_left hPn_sq (by positivity)
          _ = 2 * c_ε * K_S ^ 2 * ((n : ℝ) ^ (2 * α) * (n : ℝ) ^ (-2 * (1 - β))) := by ring
          _ = 2 * c_ε * K_S ^ 2 * ((n : ℝ) ^ (α + 2 * β - 1) * (n : ℝ) ^ (α - 1)) := by
              rw [hrp_split]
          _ = (2 * c_ε * K_S ^ 2 * (n : ℝ) ^ (α + 2 * β - 1)) * (n : ℝ) ^ (α - 1) := by ring
      have h2 : (m * orthLambdaMin G / C_min) * (n : ℝ) ^ (α - 1) ≤
          m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (Sn ω)⁻¹ := by
        have hrp : (n : ℝ) ^ (α - 1) = (n : ℝ) ^ α * (n : ℝ)⁻¹ := by
          rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]
        rw [hrp]
        calc (m * orthLambdaMin G / C_min) * ((n : ℝ) ^ α * (n : ℝ)⁻¹)
            = m * (n : ℝ) ^ α * orthLambdaMin G * (C_min * (n : ℝ))⁻¹ := by
              field_simp [hC_min_pos.ne', hn_pos.ne']
          _ ≤ m * (n : ℝ) ^ α * orthLambdaMin G * eigMin (Sn ω)⁻¹ :=
              mul_le_mul_of_nonneg_left hmin_ge (by positivity)
      exact h1.trans ((mul_le_mul_of_nonneg_right hN2_le (Real.rpow_nonneg hn_pos.le _)).trans h2)
    have hlin_mul := mul_le_mul_of_nonneg_left hinner_ge (Real.rpow_nonneg hn_pos.le α)
    have hquad_mul := mul_le_mul_of_nonneg_right hquad_le_lin hΦ_nn
    nlinarith [hlin_mul, hquad_mul, hΦ_nn]
  filter_upwards [hmono, condExp_add (hPhi_int_n.sub hT2_int) hT3_int (ℱ n),
    condExp_sub hPhi_int_n hT2_int (ℱ n), hcond_T2] with ω hm ha hs ht2
  simp only [Pi.add_apply, Pi.sub_apply] at hm ha hs ⊢
  rw [ha, hs, hcond_T1, hcond_T3, ht2, hint_F ω] at hm
  exact hm.trans (habsorb ω)

/-- **Proposition `prop:Phip` (`\eqref{eq:Phipi}`)**:
conditional one-step Lyapunov drift with `eigMax (sgnS ... n ω)⁻¹ ^ 2`, under any valid KL lower
constant `m > 0` for `hTilde`. -/
theorem condExp_lyapPhi_sgnV_succ_le {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ : α + β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb)
    {m : ℝ} (hm_pos : 0 < m)
    (hm_kl : ∀ u ∈ vJOrth J, u ≠ (CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin vStar →
      m ≤ ‖gradHTilde c ε μ ν vStar u‖ ^ 2 +
        ‖gradHTilde c ε μ ν vStar u‖ ^ 2 / hTilde c ε μ ν vStar u) :
    ∃ (n₀ : ℕ) (c_ε : ℝ), J ≤ n₀ ∧ 0 < c_ε ∧
      ∀ n ≥ n₀,
        μProb[fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)) | ℱ n] ≤ᵐ[μProb]
        fun ω ↦
          (1 - (m * (n : ℝ) ^ α * orthLambdaMin (gradCov c ε μ ν vStar) *
              eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2) *
            lyapPhi (hTilde c ε μ ν vStar)
              ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
                (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c_ε * (n : ℝ) ^ (2 * α) *
            (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  have hJ : 0 < J := by omega
  obtain ⟨n₀, c_ε, hJn₀, hc_ε_pos, hstep⟩ := condExp_lyapPhi_sgnV_succ_le_proj c hε μProb μ hν
    hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ hγ hc_meas hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth
    hvStar_orth hvStar_min hGpos hPhi0_int hm_pos hm_kl
  refine ⟨n₀, c_ε, hJn₀, hc_ε_pos, fun n hn ↦ ?_⟩
  filter_upwards [hstep n hn] with ω hω
  have hSn_inv_psd := (sgnS_posDef c ε (ν := ν) Xseq V₀ α hγ.le β n ω).inv.posSemidef
  have hPn_psd : (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J).PosSemidef := by
    have hP_herm : (projJ J)ᴴ = projJ J := (isHermitian_projJ (J := J)).eq
    have h1 := hSn_inv_psd.conjTranspose_mul_mul_same (projJ J)
    rwa [hP_herm] at h1
  have hsq : (eigMax (projJ J * (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹ * projJ J)) ^ 2 ≤
      (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (eigMax_nonneg_of_posSemidef hJ hPn_psd)
      (eigMax_projJ_conj_le hJ hSn_inv_psd) 2
  have hmul := mul_le_mul_of_nonneg_left hsq
    (mul_nonneg hc_ε_pos.le (Real.rpow_nonneg (Nat.cast_nonneg n) (2 * α)))
  linarith [hω, hmul]

/-- **Proposition `prop:Phip` (`\eqref{eq:Phipi}`) with explicit `klLowerConst`** under
`1 ≤ orthLambdaMin (gammaMatrix G_* H_*)`. -/
theorem condExp_lyapPhi_sgnV_succ_le_of_one_le_gamma {X Ω : Type*} [MeasurableSpace X]
    [m0 : MeasurableSpace Ω] {J : ℕ} (c : X → Fin J → ℝ) {ε : ℝ} (hε : 0 < ε)
    (μProb : Measure Ω) [IsProbabilityMeasure μProb] (μ : Measure X) [IsProbabilityMeasure μ]
    {ν : Fin J → ℝ} (hν : ∀ j, 0 < ν j) (hν_sum : ∑ j, ν j = 1) {ℱ : Filtration ℕ m0}
    (Xseq : ℕ → Ω → X) (V₀ : Ω → EuclideanSpace ℝ (Fin J))
    {α γ β : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hβ0 : 0 ≤ β) (hαβ : α + β < 1 / 2)
    (hγ : 0 < γ) (hc_meas : ∀ j, Measurable (fun x ↦ c x j))
    (hc_int : ∀ j, Integrable (fun x ↦ c x j) μ)
    (hX_meas : ∀ k, Measurable[ℱ (k + 1)] (Xseq (k + 1)))
    (hX_law : ∀ k, Measure.map (Xseq (k + 1)) μProb = μ)
    (hX_indep : ∀ k, Indep (MeasurableSpace.comap (Xseq (k + 1)) inferInstance) (ℱ k) μProb)
    (hV0_meas : StronglyMeasurable[ℱ 0] V₀) (hV0_orth : ∀ ω, V₀ ω ∈ vJOrth J)
    {vStar : EuclideanSpace ℝ (Fin J)} (hvStar_orth : vStar ∈ vJOrth J)
    (hvStar_min : IsMinOn (HEps c ε μ ν) Set.univ vStar)
    (hGpos : 0 < orthLambdaMin (gradCov c ε μ ν vStar))
    (hΓ : 1 ≤ orthLambdaMin (gammaMatrix (gradCov c ε μ ν vStar) (hessHEps c ε μ ν vStar)))
    (hPhi0_int : Integrable (fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
      ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin (V₀ ω))) μProb) :
    let m_ε := klLowerConst c ε μ ν vStar
    ∃ (n₀ : ℕ) (c_ε : ℝ), J ≤ n₀ ∧ 0 < c_ε ∧
      ∀ n ≥ n₀,
        μProb[fun ω ↦ lyapPhi (hTilde c ε μ ν vStar)
          ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
            (sgnV c ε ν Xseq V₀ α γ β (n + 1) ω)) | ℱ n] ≤ᵐ[μProb]
        fun ω ↦
          (1 - (m_ε * (n : ℝ) ^ α * orthLambdaMin (gradCov c ε μ ν vStar) *
              eigMin (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) / 2) *
            lyapPhi (hTilde c ε μ ν vStar)
              ((CFC.sqrt (gradCov c ε μ ν vStar)).toEuclideanLin
                (sgnV c ε ν Xseq V₀ α γ β n ω)) +
          c_ε * (n : ℝ) ^ (2 * α) *
            (eigMax (sgnS c ε ν Xseq V₀ α γ β n ω)⁻¹) ^ 2 := by
  dsimp only
  obtain ⟨_, _, hkl⟩ := kl_inequality_of_one_le_gamma c hε μ hν hν_sum hc_int hvStar_orth
    hvStar_min hGpos hΓ
  have hm_pos := klLowerConst_pos c hε μ ν vStar hGpos
  exact condExp_lyapPhi_sgnV_succ_le c hε μProb μ hν hν_sum Xseq V₀ hα0 hα1 hβ0 hαβ hγ hc_meas
    hc_int hX_meas hX_law hX_indep hV0_meas hV0_orth hvStar_orth hvStar_min hGpos hPhi0_int
    hm_pos fun u hu hne ↦ (hkl u hu hne).1

end LyapunovDrift

end Papers.arxiv_2107_05291

