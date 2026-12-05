module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.GaussNewtonModel

import PaperLib.Optimization.TrustRegion.QuadraticModel

/-!
# Full Linearity of Subspace Gauss-Newton Models

Formalization of the `Q`-full-linearity error bounds (``) for
interpolating subspace Gauss-Newton models in Section 3 (``) of Cartis and
Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization*
(`arXiv:2102.12016`), establishing explicit `O((p + 1)² Λ²)` constants in both global and local
convex-domain forms.

## Main declarations

- **Full-linearity error and Hessian constants**: `gnKappaEf`, `gnKappaEf_def`, `gnKappaEg`,
  `gnKappaEg_def`, `gnKappaH`, `gnKappaH_def`, `gnKappaEfLocal`, `gnKappaEfLocal_def`,
  `gnKappaEgLocal`, `gnKappaEgLocal_def`, `gnKappaEf_nonneg`, `gnKappaEg_nonneg`,
  `gnKappaEfLocal_nonneg`, `gnKappaEgLocal_nonneg`, `gnKappaEf_le_sq`, `gnKappaEg_le_sq`,
  `gnKappaEf_le_p_sq`, `gnKappaEg_le_p_sq`.
- **Full-linearity theorems (``)**:
  `lem_ls_interp_fully_linear`, `lem_ls_interp_fully_linear_local`.

## Source correspondence

`dfbgn.tex` (``, lines 1025–1040):
`` (`gnKappaEf`, `gnKappaEg`, `gnKappaH`, `gnKappaEf_le_p_sq`,
`gnKappaEg_le_p_sq`, `lem_ls_interp_fully_linear`) and its local convex-domain tightening
(`gnKappaEfLocal`, `gnKappaEgLocal`, `lem_ls_interp_fully_linear_local`).

## Formalization Notes

Under `` (`dfbgn.tex` lines 1029–1034), when `1 < Qmax`, the
image ball `x + Q(B(0, Δ))` can exit `B(x, Δmax)`. This is handled globally via global
Lipschitzness of `fderiv ℝ r` (`lem_ls_interp_fully_linear`) and locally on any convex domain
`Ω ⊇ B(x, max 1 Qmax * Δ)` (`lem_ls_interp_fully_linear_local`).
-/

open scoped InnerProductSpace Matrix.Norms.L2Operator
namespace Papers.arxiv_2102_12016

/-! ### 4. Full Linearity of Gauss-Newton Models (`lem_ls_interp_fully_linear`) -/
section GaussNewtonFullLinearity
@[expose] public section

/-- Objective-error constant `κef_gn = O((p + 1)² Λ²)` for ``
under global Lipschitz Jacobian and `B(x, Δmax)` bounds. -/
noncomputable def gnKappaEf (p : ℕ) (Λ LJ Qmax rMax Δmax : ℝ) : ℝ :=
  (p + 1 : ℝ) * Λ * rMax * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ +
    (1 / 2 : ℝ) * (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 * LJ ^ 2 * Δmax ^ 2
theorem gnKappaEf_def (p : ℕ) (Λ LJ Qmax rMax Δmax : ℝ) :
    gnKappaEf p Λ LJ Qmax rMax Δmax =
      (p + 1 : ℝ) * Λ * rMax * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ +
        (1 / 2 : ℝ) * (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 * LJ ^ 2 * Δmax ^ 2 := rfl
/-- Gradient-error constant `κeg_gn = O((p + 1)² Λ²)` for ``
under global Lipschitz Jacobian and `B(x, Δmax)` bounds. -/
noncomputable def gnKappaEg (p : ℕ) (Λ LJ Qmax rMax JMax Δmax : ℝ) : ℝ :=
  ((JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + (p + 1 : ℝ) * Λ * rMax) *
    (Qmax ^ 2 + (p : ℝ) * Λ) * LJ
theorem gnKappaEg_def (p : ℕ) (Λ LJ Qmax rMax JMax Δmax : ℝ) :
    gnKappaEg p Λ LJ Qmax rMax JMax Δmax =
      ((JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + (p + 1 : ℝ) * Λ * rMax) *
        (Qmax ^ 2 + (p : ℝ) * Λ) * LJ := rfl
/-- Hessian operator-norm bound `κH_gn = (JMax * Qmax + p * Λ * LJ * Δmax)²` for Gauss-Newton
models. -/
noncomputable def gnKappaH (p : ℕ) (Λ LJ Qmax JMax Δmax : ℝ) : ℝ :=
  (JMax * Qmax + (p : ℝ) * Λ * LJ * Δmax) ^ 2
theorem gnKappaH_def (p : ℕ) (Λ LJ Qmax JMax Δmax : ℝ) :
    gnKappaH p Λ LJ Qmax JMax Δmax = (JMax * Qmax + (p : ℝ) * Λ * LJ * Δmax) ^ 2 := rfl
/-- Tighter local objective-error constant `κef_gn = O((p + 1)² Λ²)` when `r` and `fderiv ℝ r`
are bounded on a convex domain `Ω ⊇ B(x, max 1 Qmax * Δ)`. -/
noncomputable def gnKappaEfLocal (p : ℕ) (Λ LJ Qmax rMax : ℝ) : ℝ :=
  (p + 1 : ℝ) * Λ * rMax * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ
theorem gnKappaEfLocal_def (p : ℕ) (Λ LJ Qmax rMax : ℝ) : gnKappaEfLocal p Λ LJ Qmax rMax =
    (p + 1 : ℝ) * Λ * rMax * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ := rfl
/-- Tighter local gradient-error constant `κeg_gn = O((p + 1)² Λ²)` when `r` and `fderiv ℝ r`
are bounded on a convex domain `Ω ⊇ B(x, max 1 Qmax * Δ)`. -/
noncomputable def gnKappaEgLocal (p : ℕ) (Λ LJ Qmax rMax JMax Δmax : ℝ) : ℝ :=
  (JMax * Qmax * Δmax + (p + 1 : ℝ) * Λ * rMax) * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ
theorem gnKappaEgLocal_def (p : ℕ) (Λ LJ Qmax rMax JMax Δmax : ℝ) :
    gnKappaEgLocal p Λ LJ Qmax rMax JMax Δmax =
      (JMax * Qmax * Δmax + (p + 1 : ℝ) * Λ * rMax) * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ := rfl
theorem gnKappaEf_nonneg {p : ℕ} {Λ LJ Qmax rMax Δmax : ℝ} (hΛ : 0 ≤ Λ) (hLJ : 0 ≤ LJ)
    (hrMax : 0 ≤ rMax) : 0 ≤ gnKappaEf p Λ LJ Qmax rMax Δmax := by rw [gnKappaEf_def]; positivity
theorem gnKappaEg_nonneg {p : ℕ} {Λ LJ Qmax rMax JMax Δmax : ℝ} (hΛ : 0 ≤ Λ) (hLJ : 0 ≤ LJ)
    (hQmax : 0 ≤ Qmax) (hrMax : 0 ≤ rMax) (hJMax : 0 ≤ JMax) (hΔmax : 0 ≤ Δmax) :
    0 ≤ gnKappaEg p Λ LJ Qmax rMax JMax Δmax := by rw [gnKappaEg_def]; positivity
theorem gnKappaEfLocal_nonneg {p : ℕ} {Λ LJ Qmax rMax : ℝ} (hΛ : 0 ≤ Λ) (hLJ : 0 ≤ LJ)
    (hrMax : 0 ≤ rMax) : 0 ≤ gnKappaEfLocal p Λ LJ Qmax rMax := by
  rw [gnKappaEfLocal_def]; positivity
theorem gnKappaEgLocal_nonneg {p : ℕ} {Λ LJ Qmax rMax JMax Δmax : ℝ} (hΛ : 0 ≤ Λ) (hLJ : 0 ≤ LJ)
    (hQmax : 0 ≤ Qmax) (hrMax : 0 ≤ rMax) (hJMax : 0 ≤ JMax) (hΔmax : 0 ≤ Δmax) :
    0 ≤ gnKappaEgLocal p Λ LJ Qmax rMax JMax Δmax := by rw [gnKappaEgLocal_def]; positivity

/-- Explicit `O((p + 1)² Λ²)` growth bound for `gnKappaEf`. -/
theorem gnKappaEf_le_sq {p : ℕ} {Λ LJ Qmax rMax Δmax : ℝ}
    (hΛ : 1 ≤ Λ) (hLJ : 0 ≤ LJ) (hrMax : 0 ≤ rMax) :
    gnKappaEf p Λ LJ Qmax rMax Δmax ≤
      (rMax * LJ * (Qmax ^ 2 + 1) + (1 / 2 : ℝ) * (Qmax ^ 2 + 1) ^ 2 * LJ ^ 2 * Δmax ^ 2) *
        ((p + 1 : ℝ) ^ 2 * Λ ^ 2) := by
  have hp1 : (1 : ℝ) ≤ (p + 1 : ℝ) := by exact_mod_cast Nat.succ_pos p
  have hM : 1 ≤ (p + 1 : ℝ) * Λ := one_le_mul_of_one_le_of_one_le hp1 hΛ
  have hqp : Qmax ^ 2 + (p : ℝ) * Λ ≤ (Qmax ^ 2 + 1) * ((p + 1 : ℝ) * Λ) := by
    have : (p : ℝ) * Λ ≤ (p + 1 : ℝ) * Λ := by nlinarith [hΛ]
    nlinarith [sq_nonneg Qmax]
  have hqp_sq : (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 ≤ (Qmax ^ 2 + 1) ^ 2 * ((p + 1 : ℝ) * Λ) ^ 2 :=
    (pow_le_pow_left₀ (by positivity) hqp 2).trans_eq (by ring)
  rw [gnKappaEf_def]
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqp
    (by positivity : 0 ≤ (p + 1 : ℝ) * Λ * rMax)) hLJ
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hqp_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)) (sq_nonneg LJ))
    (sq_nonneg Δmax)
  linarith [show (p + 1 : ℝ) * Λ * rMax * ((Qmax ^ 2 + 1) * ((p + 1 : ℝ) * Λ)) * LJ +
      (1 / 2 : ℝ) * ((Qmax ^ 2 + 1) ^ 2 * ((p + 1 : ℝ) * Λ) ^ 2) * LJ ^ 2 * Δmax ^ 2 =
      (rMax * LJ * (Qmax ^ 2 + 1) + (1 / 2 : ℝ) * (Qmax ^ 2 + 1) ^ 2 * LJ ^ 2 * Δmax ^ 2) *
        ((p + 1 : ℝ) ^ 2 * Λ ^ 2) by ring]

/-- Explicit `O((p + 1)² Λ²)` growth bound for `gnKappaEg`. -/
theorem gnKappaEg_le_sq {p : ℕ} {Λ LJ Qmax rMax JMax Δmax : ℝ}
    (hΛ : 1 ≤ Λ) (hLJ : 0 ≤ LJ) (hQmax : 0 ≤ Qmax) (hrMax : 0 ≤ rMax)
    (hJMax : 0 ≤ JMax) (hΔmax : 0 ≤ Δmax) :
    gnKappaEg p Λ LJ Qmax rMax JMax Δmax ≤
      ((JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + rMax) * (Qmax ^ 2 + 1) * LJ *
        ((p + 1 : ℝ) ^ 2 * Λ ^ 2) := by
  have hp1 : (1 : ℝ) ≤ (p + 1 : ℝ) := by exact_mod_cast Nat.succ_pos p
  have hM : 1 ≤ (p + 1 : ℝ) * Λ := one_le_mul_of_one_le_of_one_le hp1 hΛ
  have hqp : Qmax ^ 2 + (p : ℝ) * Λ ≤ (Qmax ^ 2 + 1) * ((p + 1 : ℝ) * Λ) := by
    have : (p : ℝ) * Λ ≤ (p + 1 : ℝ) * Λ := by nlinarith [hΛ]
    nlinarith [sq_nonneg Qmax]
  have hleft : (JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + (p + 1 : ℝ) * Λ * rMax ≤
      ((JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + rMax) * ((p + 1 : ℝ) * Λ) := by
    nlinarith [mul_nonneg (mul_nonneg hJMax hQmax) hΔmax,
      mul_nonneg (mul_nonneg hLJ (sq_nonneg Qmax)) (sq_nonneg Δmax)]
  rw [gnKappaEg_def]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hleft hqp (by positivity) (by positivity))
    hLJ).trans_eq (by ring)
private lemma succ_sq_mul_le_four_mul_sq {p : ℕ} (hp : 1 ≤ p) (Λ : ℝ) :
    (p + 1 : ℝ) ^ 2 * Λ ^ 2 ≤ 4 * ((p : ℝ) ^ 2 * Λ ^ 2) := by
  have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  exact (mul_le_mul_of_nonneg_right (by nlinarith : (p + 1 : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 2)
    (sq_nonneg Λ)).trans_eq (by ring)

/-- Explicit `O(p² Λ²)` bound for `gnKappaEf` when `1 ≤ p`. -/
theorem gnKappaEf_le_p_sq {p : ℕ} (hp : 1 ≤ p) {Λ LJ Qmax rMax Δmax : ℝ}
    (hΛ : 1 ≤ Λ) (hLJ : 0 ≤ LJ) (hrMax : 0 ≤ rMax) :
    gnKappaEf p Λ LJ Qmax rMax Δmax ≤
      4 * (rMax * LJ * (Qmax ^ 2 + 1) + (1 / 2 : ℝ) * (Qmax ^ 2 + 1) ^ 2 * LJ ^ 2 * Δmax ^ 2) *
        ((p : ℝ) ^ 2 * Λ ^ 2) :=
  (gnKappaEf_le_sq hΛ hLJ hrMax).trans ((mul_le_mul_of_nonneg_left
    (succ_sq_mul_le_four_mul_sq hp Λ) (by positivity)).trans_eq (by ring))

/-- Explicit `O(p² Λ²)` bound for `gnKappaEg` when `1 ≤ p`. -/
theorem gnKappaEg_le_p_sq {p : ℕ} (hp : 1 ≤ p) {Λ LJ Qmax rMax JMax Δmax : ℝ}
    (hΛ : 1 ≤ Λ) (hLJ : 0 ≤ LJ) (hQmax : 0 ≤ Qmax) (hrMax : 0 ≤ rMax)
    (hJMax : 0 ≤ JMax) (hΔmax : 0 ≤ Δmax) :
    gnKappaEg p Λ LJ Qmax rMax JMax Δmax ≤
      4 * (((JMax * Qmax + LJ * Qmax ^ 2 * Δmax) * Δmax + rMax) * (Qmax ^ 2 + 1) * LJ) *
        ((p : ℝ) ^ 2 * Λ ^ 2) :=
  (gnKappaEg_le_sq hΛ hLJ hQmax hrMax hJMax hΔmax).trans ((mul_le_mul_of_nonneg_left
    (succ_sq_mul_le_four_mul_sq hp Λ) (by positivity)).trans_eq (by ring))
end
private lemma norm_sub_fderiv_le_of_convex {n m : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (hr_diff : ∀ z ∈ Ω, DifferentiableAt ℝ r z)
    {LJ : ℝ} (hLJ : 0 ≤ LJ) (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ω)
    {z₀ z₁ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ Ω) (hz₁ : z₁ ∈ Ω) :
    ‖r z₁ - r z₀ - fderiv ℝ r z₀ (z₁ - z₀)‖ ≤ LJ * ‖z₁ - z₀‖ ^ 2 := by
  let d := z₁ - z₀
  have hzd : z₀ + d ∈ Ω := by simpa [d] using hz₁
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasFDerivAt r (fderiv ℝ r (z₀ + τ • d)) (z₀ + τ • d) := fun τ hτ ↦
    (hr_diff _ (by
      rw [show z₀ + τ • d = (1 - τ) • z₀ + τ • z₁ by
        dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel]
      exact hΩ hz₀ hz₁ (sub_nonneg.mpr hτ.2) hτ.1 (sub_add_cancel 1 τ))).hasFDerivAt
  have h1 := Optimization.norm_sub_fderiv_le_segmentOscillation hΩ hz₀ hzd hJ_lip.continuousOn hseg
  have h2 := Optimization.segmentOscillation_le_of_lipschitzOnWith hΩ hz₀ hzd hJ_lip
  rw [Real.coe_toNNReal _ hLJ] at h2
  exact (show ‖r z₁ - r z₀ - fderiv ℝ r z₀ d‖ ≤ Optimization.segmentOscillation (fderiv ℝ r) z₀ d *
    ‖d‖ by simpa [d] using h1).trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg d)).trans_eq
    (by ring))
private lemma toEuclideanLin_transpose_eq_adjoint {m p : ℕ}
    (A : Matrix (Fin m) (Fin p) ℝ) (w : EuclideanSpace ℝ (Fin m)) :
    A.transpose.toEuclideanLin w = A.toEuclideanLin.toContinuousLinearMap.adjoint w := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ← inner_toEuclideanLin_eq_transpose]; rfl
private lemma gnInterpModel_isQFullyLinear_core {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Δmax Qmax rMax JMax JMaxEval LJ Λ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΔ_pos : 0 < Δ) (hΔ_max : Δ ≤ Δmax)
    (hQ : ‖Q‖ ≤ Qmax) (hQmax : 0 ≤ Qmax) (hJMax : 0 ≤ JMax) (hJMaxEval : JMax ≤ JMaxEval)
    (hLJ : 0 ≤ LJ) (hΩ : Convex ℝ Ω) (hxΩ : x ∈ Ω)
    (htΩ : ∀ t : Fin p, x + Q.toEuclideanLin (sHat t) ∈ Ω)
    (hsΩ : ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ → x + Q.toEuclideanLin s ∈ Ω)
    (hr_diff : ∀ z ∈ Ω, DifferentiableAt ℝ r z)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ω) (hrx_bdd : ‖r x‖ ≤ rMax)
    (hrt_bdd : ∀ t : Fin p, ‖r (x + Q.toEuclideanLin (sHat t))‖ ≤ rMax)
    (hJx_bdd : ‖fderiv ℝ r x‖ ≤ JMax) (hJz_bdd : ∀ s : EuclideanSpace ℝ (Fin p),
      ‖s‖ ≤ Δ → ‖fderiv ℝ r (x + Q.toEuclideanLin s)‖ ≤ JMaxEval)
    (hpoised : IsPoisedInBall Q sHat Δ Λ) :
    let JHat := gnSubspaceJacobian r Q x sHat
    let mHat := gnReducedModel r x JHat
    ‖mHat.hessHat‖ ≤ gnKappaH p Λ LJ Qmax JMax Δmax ∧
      (∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ →
        ‖r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s)‖ ≤
          (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2 ∧
        ‖r x + JHat.toEuclideanLin s‖ ≤ (p + 1 : ℝ) * Λ * rMax ∧
        ‖Q.transpose.toEuclideanLin (gradient (lsObjective r) (x + Q.toEuclideanLin s)) -
          (mHat.gradHat + mHat.hessHat.toEuclideanLin s)‖ ≤
          (JMaxEval * Qmax * Δmax + (p + 1 : ℝ) * Λ * rMax) *
            (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ) := by
  intro JHat mHat
  have hW := hpoised.2.isUnit; have hΛ := one_le_of_isLambdaPoised hΔ_pos.le hpoised.2
  have hΛ_pos : 0 < Λ := lt_of_lt_of_le zero_lt_one hΛ
  let TQ := Q.toEuclideanLin.toContinuousLinearMap; let Jx := fderiv ℝ r x
  let JHatCLM := JHat.toEuclideanLin.toContinuousLinearMap
  have hTQ_norm : ‖TQ‖ ≤ Qmax := ContinuousLinearMap.opNorm_le_bound _ hQmax fun v ↦
    (norm_toEuclideanLin_le Q v).trans (mul_le_mul_of_nonneg_right hQ (norm_nonneg v))
  have hJHat_err : ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ →
      ‖JHat.toEuclideanLin s - Jx (Q.toEuclideanLin s)‖ ≤ (p : ℝ) * Λ * LJ * Δ ^ 2 := by
    intro s hs
    have hsum : JHat.toEuclideanLin s - Jx (Q.toEuclideanLin s) = ∑ t : Fin p,
        lagrangePolySucc sHat t s •
          (r (x + Q.toEuclideanLin (sHat t)) - r x - Jx (Q.toEuclideanLin (sHat t))) := by
      conv_lhs => rw [← sum_lagrangePolySucc_smul_eq sHat hW s]
      simp only [map_sum, map_smul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← smul_sub, ← gnSubspaceJacobian_interp r Q x sHat hW t, add_sub_cancel_left]
    rw [hsum]
    calc _ ≤ ∑ t : Fin p, ‖lagrangePolySucc sHat t s •
            (r (x + Q.toEuclideanLin (sHat t)) - r x - Jx (Q.toEuclideanLin (sHat t)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _t : Fin p, Λ * (LJ * Δ ^ 2) := Finset.sum_le_sum fun t _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have hraw := norm_sub_fderiv_le_of_convex hΩ hr_diff hLJ hJ_lip hxΩ (htΩ t)
          rw [add_sub_cancel_left] at hraw
          exact mul_le_mul (hpoised.2.abs_succ_le hs t) (hraw.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (hpoised.1 t) 2) hLJ)) (norm_nonneg _) hΛ_pos.le
      _ = (p : ℝ) * Λ * LJ * Δ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hDiff_op : ‖JHatCLM - Jx.comp TQ‖ ≤ (p : ℝ) * Λ * LJ * Δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let s := (Δ / ‖v‖) • v
      have hs_norm : ‖s‖ = Δ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ Δ hv_pos.ne']
      calc ‖(JHatCLM - Jx.comp TQ) v‖
          = (‖v‖ / Δ) * ‖(JHatCLM - Jx.comp TQ) s‖ := by
              conv_lhs => rw [show v = (‖v‖ / Δ) • s by
                rw [smul_smul]; field_simp [hv_pos.ne', hΔ_pos.ne']; simp]
              rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        _ ≤ (‖v‖ / Δ) * ((p : ℝ) * Λ * LJ * Δ ^ 2) :=
            mul_le_mul_of_nonneg_left (hJHat_err s hs_norm.le) (by positivity)
        _ = (p : ℝ) * Λ * LJ * Δ * ‖v‖ := by field_simp [hΔ_pos.ne']
  have hJHat_norm : ‖JHat‖ ≤ JMax * Qmax + (p : ℝ) * Λ * LJ * Δmax := by
    rw [Matrix.l2_opNorm_def]
    have htri : ‖JHatCLM‖ ≤ ‖Jx.comp TQ‖ + ‖JHatCLM - Jx.comp TQ‖ := by
      simpa using norm_add_le (Jx.comp TQ) (JHatCLM - Jx.comp TQ)
    have hcomp : ‖Jx.comp TQ‖ ≤ JMax * Qmax := (ContinuousLinearMap.opNorm_comp_le Jx TQ).trans
      (mul_le_mul hJx_bdd hTQ_norm (ContinuousLinearMap.opNorm_nonneg _) hJMax)
    have hDmax := mul_le_mul_of_nonneg_left hΔ_max (by positivity : 0 ≤ (p : ℝ) * Λ * LJ)
    change ‖JHatCLM‖ ≤ JMax * Qmax + (p : ℝ) * Λ * LJ * Δmax
    linarith
  refine ⟨(norm_gnReducedModel_hessHat_le r x JHat).trans ((pow_le_pow_left₀ (norm_nonneg _)
    hJHat_norm 2).trans_eq (gnKappaH_def ..).symm), fun s hs ↦ ?_⟩
  have hz := hsΩ s hs
  have hQ_s : ‖Q.toEuclideanLin s‖ ≤ Qmax * Δ :=
    (norm_toEuclideanLin_le Q s).trans (mul_le_mul hQ hs (norm_nonneg s) hQmax)
  have hr_err : ‖r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s)‖ ≤
      (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2 := by
    have hrem := norm_sub_fderiv_le_of_convex hΩ hr_diff hLJ hJ_lip hxΩ hz
    rw [add_sub_cancel_left] at hrem
    have hrem' : ‖r (x + Q.toEuclideanLin s) - r x - Jx (Q.toEuclideanLin s)‖ ≤
        Qmax ^ 2 * LJ * Δ ^ 2 := hrem.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hQ_s 2) hLJ).trans_eq (by ring))
    rw [show r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s) =
      (r (x + Q.toEuclideanLin s) - r x - Jx (Q.toEuclideanLin s)) -
        (JHat.toEuclideanLin s - Jx (Q.toEuclideanLin s)) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hrem' (hJHat_err s hs)).trans_eq (by ring))
  have hb_norm : ‖r x + JHat.toEuclideanLin s‖ ≤ (p + 1 : ℝ) * Λ * rMax := by
    rw [r_add_gnSubspaceJacobian_eq_sum_lagrange r Q x hW s]
    have h0 : ‖lagrangePolyZero sHat s • r x‖ ≤ Λ * rMax := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hpoised.2.abs_zero_le hs) hrx_bdd (norm_nonneg _) hΛ_pos.le
    have h1 : ‖∑ t : Fin p, lagrangePolySucc sHat t s • r (x + Q.toEuclideanLin (sHat t))‖ ≤
        (p : ℝ) * Λ * rMax :=
      calc _ ≤ ∑ t : Fin p, ‖lagrangePolySucc sHat t s • r (x + Q.toEuclideanLin (sHat t))‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _t : Fin p, Λ * rMax := Finset.sum_le_sum fun t _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul (hpoised.2.abs_succ_le hs t) (hrt_bdd t) (norm_nonneg _) hΛ_pos.le
        _ = (p : ℝ) * Λ * rMax := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    exact (norm_add_le _ _).trans (by linarith)
  have hg_err : ‖Q.transpose.toEuclideanLin
        (gradient (lsObjective r) (x + Q.toEuclideanLin s)) -
      (mHat.gradHat + mHat.hessHat.toEuclideanLin s)‖ ≤
      (JMaxEval * Qmax * Δmax + (p + 1 : ℝ) * Λ * rMax) *
        (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ := by
    let Jz := fderiv ℝ r (x + Q.toEuclideanLin s)
    have hgrad_z : Q.transpose.toEuclideanLin
          (gradient (lsObjective r) (x + Q.toEuclideanLin s)) =
        (Jz.comp TQ).adjoint (r (x + Q.toEuclideanLin s)) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      rw [← inner_toEuclideanLin_eq_transpose, gradient_lsObjective_eq_adjoint (hr_diff _ hz),
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [hgrad_z, gnReducedModel_gradHat_add_hessHat, toEuclideanLin_transpose_eq_adjoint]
    rw [show (Jz.comp TQ).adjoint (r (x + Q.toEuclideanLin s)) -
        JHatCLM.adjoint (r x + JHat.toEuclideanLin s) =
      (Jz.comp TQ).adjoint (r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s)) +
        (Jz.comp TQ - JHatCLM).adjoint (r x + JHat.toEuclideanLin s) by
      simp only [map_sub, sub_apply]; abel]
    have hJMaxEval_nn : 0 ≤ JMaxEval := le_trans hJMax hJMaxEval
    have hcomp_z : ‖(Jz.comp TQ).adjoint‖ ≤ JMaxEval * Qmax := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact (ContinuousLinearMap.opNorm_comp_le Jz TQ).trans
        (mul_le_mul (hJz_bdd s hs) hTQ_norm (ContinuousLinearMap.opNorm_nonneg _) hJMaxEval_nn)
    have hterm1 : ‖(Jz.comp TQ).adjoint
        (r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s))‖ ≤
        JMaxEval * Qmax * Δmax * ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ) := by
      have : Δ ^ 2 ≤ Δmax * Δ := by nlinarith [hΔ_pos, hΔ_max]
      calc _ ≤ ‖(Jz.comp TQ).adjoint‖ *
              ‖r (x + Q.toEuclideanLin s) - (r x + JHat.toEuclideanLin s)‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (JMaxEval * Qmax) * ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2) :=
            mul_le_mul hcomp_z hr_err (norm_nonneg _) (mul_nonneg hJMaxEval_nn hQmax)
        _ ≤ (JMaxEval * Qmax) * ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * (Δmax * Δ)) := by gcongr
        _ = _ := by ring
    have hJ_op : ‖Jz.comp TQ - JHatCLM‖ ≤ (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ := by
      have hJx_diff : ‖Jz - Jx‖ ≤ LJ * (Qmax * Δ) := by
        have hd := hJ_lip.dist_le_mul (x + Q.toEuclideanLin s) hz x hxΩ
        rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Real.coe_toNNReal _ hLJ] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left hQ_s hLJ)
      have hcomp_diff : ‖(Jz - Jx).comp TQ‖ ≤ Qmax ^ 2 * LJ * Δ :=
        (ContinuousLinearMap.opNorm_comp_le (Jz - Jx) TQ).trans ((mul_le_mul hJx_diff hTQ_norm
          (ContinuousLinearMap.opNorm_nonneg _) (by positivity)).trans_eq (by ring))
      rw [show Jz.comp TQ - JHatCLM = (Jz - Jx).comp TQ - (JHatCLM - Jx.comp TQ) by ext; simp]
      exact (norm_sub_le _ _).trans ((add_le_add hcomp_diff hDiff_op).trans_eq (by ring))
    have hterm2 : ‖(Jz.comp TQ - JHatCLM).adjoint (r x + JHat.toEuclideanLin s)‖ ≤
        ((p + 1 : ℝ) * Λ * rMax) * ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ) := by
      calc _ ≤ ‖(Jz.comp TQ - JHatCLM).adjoint‖ * ‖r x + JHat.toEuclideanLin s‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖Jz.comp TQ - JHatCLM‖ * ‖r x + JHat.toEuclideanLin s‖ := by
            rw [ContinuousLinearMap.adjoint.norm_map]
        _ ≤ ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ) * ((p + 1 : ℝ) * Λ * rMax) :=
            mul_le_mul hJ_op hb_norm (norm_nonneg _) (by positivity)
        _ = _ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))
  exact ⟨hr_err, hb_norm, hg_err⟩
public section

/-- **Full linearity of subspace Gauss-Newton models (``)**:
if `r` is globally `C¹` with globally `LJ`-Lipschitz Jacobian, `r` and `fderiv ℝ r` are bounded by
`rMax` and `JMax` on `B(x, Δmax)`, `‖Q‖ ≤ Qmax`, `0 < Δ ≤ Δmax`, `‖Q (sHat t)‖ ≤ Δ`, and
`IsLambdaPoised sHat Δ Λ`, then `gnInterpModel r Q x sHat` is `Q`-fully linear for `lsObjective r`
with explicit `O((p + 1)² Λ²)` constants `gnKappaEf`, `gnKappaEg` and bounded Hessian `gnKappaH`. -/
theorem lem_ls_interp_fully_linear {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Δmax Qmax rMax JMax LJ Λ : ℝ}
    (hΔ_pos : 0 < Δ) (hΔ_max : Δ ≤ Δmax) (hQ : ‖Q‖ ≤ Qmax) (hQmax : 0 < Qmax)
    (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ) (hr_c1 : ContDiff ℝ 1 r)
    (hJ_lip : LipschitzWith (Real.toNNReal LJ) (fderiv ℝ r))
    (hr_bdd : ∀ z ∈ Metric.closedBall x Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ Metric.closedBall x Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hpoised : IsPoisedInBall Q sHat Δ Λ) :
    IsQFullyLinear (lsObjective r) Q x Δ (gnKappaEf p Λ LJ Qmax rMax Δmax)
        (gnKappaEg p Λ LJ Qmax rMax JMax Δmax) (gnInterpModel r Q x sHat) ∧
      ‖(gnInterpModel r Q x sHat).hessHat‖ ≤ gnKappaH p Λ LJ Qmax JMax Δmax := by
  have hr_diff : Differentiable ℝ r := hr_c1.differentiable one_ne_zero
  have hΔmax_nn : 0 ≤ Δmax := le_trans hΔ_pos.le hΔ_max
  have hx_mem : x ∈ Metric.closedBall x Δmax := Metric.mem_closedBall_self hΔmax_nn
  have ht_mem : ∀ t : Fin p, x + Q.toEuclideanLin (sHat t) ∈ Metric.closedBall x Δmax := fun t ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact (hpoised.1 t).trans hΔ_max
  have hJz_bdd : ∀ s : EuclideanSpace ℝ (Fin p),
      ‖s‖ ≤ Δ → ‖fderiv ℝ r (x + Q.toEuclideanLin s)‖ ≤ JMax + LJ * Qmax * Δmax := fun s hs ↦ by
    have hd := hJ_lip.dist_le_mul (x + Q.toEuclideanLin s) x
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Real.coe_toNNReal _ hLJ] at hd
    have hQs := (norm_toEuclideanLin_le Q s).trans
      (mul_le_mul hQ (hs.trans hΔ_max) (norm_nonneg s) hQmax.le)
    linarith [norm_le_norm_sub_add (fderiv ℝ r (x + Q.toEuclideanLin s)) (fderiv ℝ r x),
      hJ_bdd x hx_mem, hd.trans (mul_le_mul_of_nonneg_left hQs hLJ)]
  have hcore := gnInterpModel_isQFullyLinear_core (Ω := Set.univ) hΔ_pos hΔ_max hQ hQmax.le
    hJMax (by linarith [mul_nonneg hLJ (mul_nonneg hQmax.le hΔmax_nn)]) hLJ convex_univ
    (Set.mem_univ _) (fun _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) (fun z _ ↦ hr_diff z)
    (lipschitzOnWith_univ.mpr hJ_lip) (hr_bdd x hx_mem) (fun t ↦ hr_bdd _ (ht_mem t))
    (hJ_bdd x hx_mem) hJz_bdd hpoised
  refine ⟨fun s hs ↦ ?_, hcore.1⟩
  rcases hcore.2 s hs with ⟨hr_err, hb_norm, hg_err⟩
  refine ⟨?_, hg_err.trans_eq (by simp only [gnKappaEg_def]; ring)⟩
  let a := r (x + Q.toEuclideanLin s)
  let b := r x + (gnSubspaceJacobian r Q x sHat).toEuclideanLin s
  have hdiff_eq : lsObjective r (x + Q.toEuclideanLin s) - (gnInterpModel r Q x sHat).eval s =
      ⟪a - b, b⟫_ℝ + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
    rw [lsObjective_def, gnInterpModel_def, gnReducedModel_eval_eq]
    have ha : ‖a‖ ^ 2 = ‖b‖ ^ 2 + 2 * ⟪b, a - b⟫_ℝ + ‖a - b‖ ^ 2 := by
      simpa [add_sub_cancel] using norm_add_sq_real b (a - b)
    rw [ha, real_inner_comm b (a - b)]; ring
  have hΛ := one_le_of_isLambdaPoised hΔ_pos.le hpoised.2
  have hterm1 : ‖a - b‖ * ‖b‖ ≤ (p + 1 : ℝ) * Λ * rMax * (Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2 :=
    (mul_le_mul hr_err hb_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hΔsq : (Δ ^ 2) ^ 2 ≤ Δmax ^ 2 * Δ ^ 2 := by
    have := pow_le_pow_left₀ hΔ_pos.le hΔ_max 2; nlinarith [sq_nonneg Δ]
  have hterm2 : (1 / 2 : ℝ) * ‖a - b‖ ^ 2 ≤
      (1 / 2 : ℝ) * (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 * LJ ^ 2 * Δmax ^ 2 * Δ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hr_err 2
    have h2 : ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2) ^ 2 ≤
        (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 * LJ ^ 2 * (Δmax ^ 2 * Δ ^ 2) := by
      rw [show ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2) ^ 2 =
        (Qmax ^ 2 + (p : ℝ) * Λ) ^ 2 * LJ ^ 2 * (Δ ^ 2) ^ 2 by ring]; gcongr
    exact (mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)).trans_eq (by ring)
  rw [hdiff_eq, gnKappaEf_def]
  have h05 : |((1 / 2 : ℝ) * ‖a - b‖ ^ 2)| = (1 / 2 : ℝ) * ‖a - b‖ ^ 2 :=
    abs_of_nonneg (by positivity)
  calc |⟪a - b, b⟫_ℝ + (1 / 2 : ℝ) * ‖a - b‖ ^ 2|
      ≤ |⟪a - b, b⟫_ℝ| + |(1 / 2 : ℝ) * ‖a - b‖ ^ 2| := abs_add_le _ _
    _ = |⟪a - b, b⟫_ℝ| + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 := by rw [h05]
    _ ≤ ‖a - b‖ * ‖b‖ + (1 / 2 : ℝ) * ‖a - b‖ ^ 2 :=
        add_le_add (abs_real_inner_le_norm (a - b) b) le_rfl
    _ ≤ _ := by linarith

/-- Local-`Ω` version of ``: when `Ω` is convex and contains
`B(x, max 1 Qmax * Δ)`, `r` is differentiable on `Ω` with `LJ`-Lipschitz `fderiv ℝ r` on `Ω` and
uniform bounds `rMax, JMax` on `Ω`, `gnInterpModel r Q x sHat` is `Q`-fully linear with tighter
constants `gnKappaEfLocal`, `gnKappaEgLocal` and Hessian bound `gnKappaH`. -/
theorem lem_ls_interp_fully_linear_local {m n p : ℕ}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {Q : Matrix (Fin n) (Fin p) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {sHat : Fin p → EuclideanSpace ℝ (Fin p)} {Δ Δmax Qmax rMax JMax LJ Λ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ω)
    (hball : Metric.closedBall x (max 1 Qmax * Δ) ⊆ Ω)
    (hΔ_pos : 0 < Δ) (hΔ_max : Δ ≤ Δmax) (hQ : ‖Q‖ ≤ Qmax) (hQmax : 0 ≤ Qmax)
    (hrMax : 0 ≤ rMax) (hJMax : 0 ≤ JMax) (hLJ : 0 ≤ LJ)
    (hr_diff : ∀ z ∈ Ω, DifferentiableAt ℝ r z)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ω)
    (hr_bdd : ∀ z ∈ Ω, ‖r z‖ ≤ rMax) (hJ_bdd : ∀ z ∈ Ω, ‖fderiv ℝ r z‖ ≤ JMax)
    (hpoised : IsPoisedInBall Q sHat Δ Λ) :
    IsQFullyLinear (lsObjective r) Q x Δ (gnKappaEfLocal p Λ LJ Qmax rMax)
        (gnKappaEgLocal p Λ LJ Qmax rMax JMax Δmax) (gnInterpModel r Q x sHat) ∧
      ‖(gnInterpModel r Q x sHat).hessHat‖ ≤ gnKappaH p Λ LJ Qmax JMax Δmax := by
  have hx_mem : x ∈ Ω := hball (Metric.mem_closedBall_self
    (mul_nonneg (le_trans zero_le_one (le_max_left 1 Qmax)) hΔ_pos.le))
  have ht_mem : ∀ t : Fin p, x + Q.toEuclideanLin (sHat t) ∈ Ω := fun t ↦ hball (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact (hpoised.1 t).trans (le_mul_of_one_le_left hΔ_pos.le (le_max_left 1 Qmax)))
  have hs_mem : ∀ s : EuclideanSpace ℝ (Fin p), ‖s‖ ≤ Δ → x + Q.toEuclideanLin s ∈ Ω :=
    fun s hs ↦ hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (norm_toEuclideanLin_le Q s).trans (mul_le_mul (hQ.trans (le_max_right 1 Qmax)) hs
        (norm_nonneg s) (le_trans zero_le_one (le_max_left 1 Qmax))))
  have hcore := gnInterpModel_isQFullyLinear_core hΔ_pos hΔ_max hQ hQmax hJMax le_rfl hLJ
    hΩ hx_mem ht_mem hs_mem hr_diff hJ_lip (hr_bdd x hx_mem) (fun t ↦ hr_bdd _ (ht_mem t))
    (hJ_bdd x hx_mem) (fun s hs ↦ hJ_bdd _ (hs_mem s hs)) hpoised
  refine ⟨fun s hs ↦ ?_, hcore.1⟩
  rcases hcore.2 s hs with ⟨hr_err, hb_norm, hg_err⟩
  refine ⟨?_, hg_err.trans_eq (by simp only [gnKappaEgLocal_def])⟩
  let a := r (x + Q.toEuclideanLin s)
  let b := r x + (gnSubspaceJacobian r Q x sHat).toEuclideanLin s
  have hdiff_eq : lsObjective r (x + Q.toEuclideanLin s) - (gnInterpModel r Q x sHat).eval s =
      (1 / 2 : ℝ) * (‖a‖ - ‖b‖) * (‖a‖ + ‖b‖) := by
    rw [lsObjective_def, gnInterpModel_def, gnReducedModel_eval_eq]; ring
  have hΛ := one_le_of_isLambdaPoised hΔ_pos.le hpoised.2
  have h1M : 1 ≤ (p + 1 : ℝ) * Λ :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos p) hΛ
  have hsum_bdd : ‖a‖ + ‖b‖ ≤ 2 * ((p + 1 : ℝ) * Λ * rMax) := by
    linarith [hr_bdd _ (hs_mem s hs), le_mul_of_one_le_left hrMax h1M]
  rw [hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b)), gnKappaEfLocal_def]
  calc (1 / 2 : ℝ) * |‖a‖ - ‖b‖| * (‖a‖ + ‖b‖)
      ≤ (1 / 2 : ℝ) * ((Qmax ^ 2 + (p : ℝ) * Λ) * LJ * Δ ^ 2) *
          (2 * ((p + 1 : ℝ) * Λ * rMax)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left ((abs_norm_sub_norm_le a b).trans hr_err)
          (by norm_num)) hsum_bdd (add_nonneg (norm_nonneg a) (norm_nonneg b)) (by positivity)
    _ = _ := by ring
end
end GaussNewtonFullLinearity

end Papers.arxiv_2102_12016
