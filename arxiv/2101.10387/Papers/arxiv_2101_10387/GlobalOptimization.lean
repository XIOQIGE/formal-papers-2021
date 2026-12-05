module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjeeva Balasuriya, Erik Bollt, "Globally
   optimal stretching foliations of dynamical systems reveal the organizing skeleton of
   intensive instabilities", arXiv:2101.10387 (v1), https://arxiv.org/abs/2101.10387. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_10387.DynamicalExamples
public import Papers.arxiv_2101_10387.RestrictedFoliations
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Cauchy–Green Spectral Theory and Global Stretching Optimization

Formalization of pointwise extremal stretching fields $\Lambda^\pm$, the operator-norm identity
$\Lambda^+(p) = \|DF(p)\|$, Cauchy--Green eigenvectors and eigenvalues, continuity and
integrability of the stretching integrands, the global stretching functional $\Sigma_f$ (both
`ℝ≥0∞`-valued Lebesgue and `ℝ`-valued Bochner forms), the isotropic Frobenius identity with the
exact $1/\sqrt{2}$ prefactor, global maximization (`Theorem 1`) and minimization (`Theorem 2`) by
$\mathrm{SORF}_{\max}$ and $\mathrm{SORF}_{\min}$ together with Appendix C pointwise uniqueness,
leafwise orthogonality, and joint non-vacuity on `rightHandedModelMap` and `unitSquareOpens` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_10387.lambdaPlus`, `Papers.arxiv_2101_10387.lambdaMinus`,
  `Papers.arxiv_2101_10387.lambdaPlus_eq_opNorm_fderiv`,
  `Papers.arxiv_2101_10387.opNorm_cauchyGreen_eq_lambdaPlus_sq`,
  `Papers.arxiv_2101_10387.lambdaPlus_eq_l2OpNorm_deformationMatrix`,
  `Papers.arxiv_2101_10387.opNorm_cauchyGreen_eq_l2OpNorm_rightCauchyGreen`.
* `Papers.arxiv_2101_10387.cauchyGreen_eigenvecPlus`,
  `Papers.arxiv_2101_10387.cauchyGreen_eigenvecMinus`,
  `Papers.arxiv_2101_10387.cauchyGreen_unnormalized_eigenvecPlus`,
  `Papers.arxiv_2101_10387.mem_isotropicSet_iff_cauchyGreen_repeated`.
* `Papers.arxiv_2101_10387.globalStretchingENNReal`,
  `Papers.arxiv_2101_10387.maxStretchingValueENNReal`,
  `Papers.arxiv_2101_10387.minStretchingValueENNReal`,
  `Papers.arxiv_2101_10387.globalStretching`,
  `Papers.arxiv_2101_10387.maxStretchingValue`,
  `Papers.arxiv_2101_10387.minStretchingValue`.
* `Papers.arxiv_2101_10387.setLIntegral_localStretching_isotropicSet_eq_frobenius`,
  `Papers.arxiv_2101_10387.setIntegral_localStretching_isotropicSet_eq_frobenius`,
  `Papers.arxiv_2101_10387.integrableOn_lambdaPlus_of_bounded`.
* `Papers.arxiv_2101_10387.globalStretching_le_maxStretchingValue`,
  `Papers.arxiv_2101_10387.globalStretching_maxRestrictedFoliation`,
  `Papers.arxiv_2101_10387.unique_max_theta_of_globalStretching_eq`,
  `Papers.arxiv_2101_10387.unique_maxRestrictedFoliation_of_globalStretching_eq`,
  `Papers.arxiv_2101_10387.minStretchingValue_le_globalStretching`,
  `Papers.arxiv_2101_10387.globalStretching_minRestrictedFoliation`,
  `Papers.arxiv_2101_10387.unique_min_theta_of_globalStretching_eq`,
  `Papers.arxiv_2101_10387.unique_minRestrictedFoliation_of_globalStretching_eq`.
* `Papers.arxiv_2101_10387.cauchyGreen_eigenvec_along_maxLeaf_curve`,
  `Papers.arxiv_2101_10387.cauchyGreen_eigenvec_along_minLeaf_curve`,
  `Papers.arxiv_2101_10387.orthogonal_max_min_leaves`,
  `Papers.arxiv_2101_10387.globalOptimization_nonvacuous_rightHandedModelMap`.

## Source correspondence

Corresponds to `optimize_stretching_012531.tex`
(`arXiv:2101.10387v1`): Section 3 (``, ``,
``, ``, ``,
``, ``, lines 304--319 and 435--548),
Appendix C (``, lines 1357--1430), and Appendix D (``,
lines 1433--1579).

## Formalization Notes

* In Remark (``, lines 475--484), the isotropic-set integral
  $\int_I \bigl[\frac{|\nabla u|^2 + |\nabla v|^2}{2}\bigr]^{1/2}$ equals
  $\frac{1}{\sqrt{2}} \int_I \|DF\|_{\mathrm{Frob}} = \frac{1}{\sqrt{2}} \int_I
  \{\mathrm{Tr}[C]\}^{1/2}$ rather than $\frac{1}{2} \int_I \|DF\|_{\mathrm{Frob}}$; proved in
  both `ℝ≥0∞` and `ℝ` with the exact factor $1/\sqrt{2}$ in
  `setLIntegral_localStretching_isotropicSet_eq_frobenius` and
  `setIntegral_localStretching_isotropicSet_eq_frobenius`.
-/

public section

open Filter MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal EuclideanGeometry InnerProductSpace Real

namespace Papers.arxiv_2101_10387

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma planar_ext {u v : ℝ²} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_fin_two (u v : ℝ²) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]; ring

private lemma planarPoint_eq_smul_add_smul (x y : ℝ) : EuclideanGeometry.planarPoint x y =
    x • EuclideanGeometry.planarPoint 1 0 + y • EuclideanGeometry.planarPoint 0 1 := by
  apply planar_ext <;> simp

private lemma unitDir_eq_smul_add_smul (θ : ℝ) : EuclideanGeometry.unitDir θ =
    Real.cos θ • EuclideanGeometry.planarPoint 1 0 +
      Real.sin θ • EuclideanGeometry.planarPoint 0 1 := by
  rw [EuclideanGeometry.unitDir_def, planarPoint_eq_smul_add_smul]

private lemma eq_inner_smul_unitDir_of_lineAngle_eq {v : ℝ²} (hv : v ≠ 0) {θ : ℝ}
    (hθ : θ ∈ Set.Ico (-Real.pi / 2) (Real.pi / 2)) (hla : lineAngle v = θ) :
    v = ⟪v, EuclideanGeometry.unitDir θ⟫_ℝ • EuclideanGeometry.unitDir θ := by
  have hzero := (lineAngle_eq_iff_sin_mul_sub_cos_mul_eq_zero hv hθ).mp hla
  have hsc := Real.cos_sq_add_sin_sq θ
  apply planar_ext <;> simp only [inner_fin_two, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]
  · linear_combination -v 0 * hsc + Real.sin θ * hzero
  · linear_combination -v 1 * hsc - Real.cos θ * hzero

/-! ### Section 1: Pointwise Extremal Stretching and Cauchy–Green Spectral Theory -/

section LocalAndSpectral

section
variable (F : ℝ² → ℝ²) (p : ℝ²)

/-- The maximal local stretching field
$\Lambda^+(p) = \sqrt{\frac{|\nabla u|^2 + |\nabla v|^2}{2} + \sqrt{\phi(p)^2 + \psi(p)^2}}$.
-/
noncomputable def lambdaPlus : ℝ :=
  Real.sqrt (stretchingTraceHalf F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `lambdaPlus`. -/
theorem lambdaPlus_def : lambdaPlus F p = Real.sqrt (stretchingTraceHalf F p +
    Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- `lambdaPlus F p` is always nonnegative. -/
@[simp]
theorem lambdaPlus_nonneg : 0 ≤ lambdaPlus F p := by rw [lambdaPlus_def]; exact Real.sqrt_nonneg _

/-- The minimal local stretching field
$\Lambda^-(p) = \sqrt{\frac{|\nabla u|^2 + |\nabla v|^2}{2} - \sqrt{\phi(p)^2 + \psi(p)^2}}$.
-/
noncomputable def lambdaMinus : ℝ :=
  Real.sqrt (stretchingTraceHalf F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2))

/-- Definitional unfolding of `lambdaMinus`. -/
theorem lambdaMinus_def : lambdaMinus F p = Real.sqrt (stretchingTraceHalf F p -
    Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)) := by rfl

/-- `lambdaMinus F p` is always nonnegative. -/
@[simp]
theorem lambdaMinus_nonneg : 0 ≤ lambdaMinus F p := by
  rw [lambdaMinus_def]; exact Real.sqrt_nonneg _

/-- Squared maximal local stretching `lambdaPlus F p ^ 2`. -/
theorem lambdaPlus_sq : lambdaPlus F p ^ 2 =
    stretchingTraceHalf F p + Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [lambdaPlus_def]
  exact Real.sq_sqrt (add_nonneg (stretchingTraceHalf_nonneg F p) (Real.sqrt_nonneg _))

/-- Squared minimal local stretching `lambdaMinus F p ^ 2`. -/
theorem lambdaMinus_sq : lambdaMinus F p ^ 2 =
    stretchingTraceHalf F p - Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
  rw [lambdaMinus_def]; exact Real.sq_sqrt (stretchingTraceHalf_sub_sqrt_nonneg F p)

/-- Ordering `lambdaMinus F p ≤ lambdaPlus F p`. -/
theorem lambdaMinus_le_lambdaPlus : lambdaMinus F p ≤ lambdaPlus F p := by
  rw [lambdaMinus_def, lambdaPlus_def]
  have hsqrt : 0 ≤ Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
    Real.sqrt_nonneg _
  exact Real.sqrt_le_sqrt (by linarith)

/-- Product of squared extremal stretchings equals `(det DF(p)) ^ 2`. -/
theorem lambdaPlus_sq_mul_lambdaMinus_sq :
    lambdaPlus F p ^ 2 * lambdaMinus F p ^ 2 = detFDeriv F p ^ 2 := by
  rw [lambdaPlus_sq, lambdaMinus_sq, detFDeriv_sq_eq_traceHalf_sq_sub]
  have hsq : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) ^ 2 =
      stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  linear_combination -hsq

end

section
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {p : ℝ²}

/-- On `remainingSet Ω F`, `lambdaMinus F p < lambdaPlus F p` strictly. -/
theorem lambdaMinus_lt_lambdaPlus_of_mem_remainingSet (hp : p ∈ remainingSet Ω F) :
    lambdaMinus F p < lambdaPlus F p := by
  have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  have hsq : lambdaMinus F p ^ 2 < lambdaPlus F p ^ 2 := by
    rw [lambdaMinus_sq, lambdaPlus_sq]; linarith
  by_contra hle
  have hge : lambdaPlus F p ≤ lambdaMinus F p := not_lt.mp hle
  have hsq_ge : lambdaPlus F p ^ 2 ≤ lambdaMinus F p ^ 2 := by
    nlinarith [lambdaPlus_nonneg F p, lambdaMinus_nonneg F p]
  linarith

/-- On `isotropicSet Ω F`, `localStretching F p θ = lambdaPlus F p` for every angle `θ`. -/
theorem localStretching_eq_lambdaPlus_of_mem_isotropicSet (hp : p ∈ isotropicSet Ω F) (θ : ℝ) :
    localStretching F p θ = lambdaPlus F p := by
  rcases (mem_isotropicSet_iff Ω F p).mp hp with ⟨_, hφ, hψ⟩
  rw [localStretching_eq_of_mem_isotropicSet hp θ, lambdaPlus_def, hφ, hψ, zero_pow two_ne_zero,
    add_zero, Real.sqrt_zero, add_zero]

/-- On `isotropicSet Ω F`, `localStretching F p θ = lambdaMinus F p` for every angle `θ`. -/
theorem localStretching_eq_lambdaMinus_of_mem_isotropicSet (hp : p ∈ isotropicSet Ω F) (θ : ℝ) :
    localStretching F p θ = lambdaMinus F p := by
  rcases (mem_isotropicSet_iff Ω F p).mp hp with ⟨_, hφ, hψ⟩
  rw [localStretching_eq_of_mem_isotropicSet hp θ, lambdaMinus_def, hφ, hψ, zero_pow two_ne_zero,
    add_zero, Real.sqrt_zero, sub_zero]

/-- Relative-angle identity on $\Omega_0$:
$\Lambda(p, \theta)^2 = \sqrt{\phi^2 + \psi^2}\cos(2(\theta^+ - \theta)) +
\frac{|\nabla u|^2 + |\nabla v|^2}{2}$. -/
theorem localStretching_sq_eq_cos_sub (hp : p ∈ remainingSet Ω F) (θ : ℝ) :
    localStretching F p θ ^ 2 =
      Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) *
          Real.cos (2 * (thetaPlus F p - θ)) +
        stretchingTraceHalf F p := by
  have hcos : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) *
      Real.cos (2 * thetaPlus F p) = stretchingPhi F p := by
    rw [cos_two_mul_thetaPlus hp, mul_div_cancel₀]
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  have hsin : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) *
      Real.sin (2 * thetaPlus F p) = stretchingPsi F p := by
    rw [sin_two_mul_thetaPlus F p, mul_div_cancel₀]
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  rw [localStretching_sq_eq, show 2 * (thetaPlus F p - θ) = 2 * thetaPlus F p - 2 * θ by ring,
    Real.cos_sub, mul_add, ← mul_assoc, ← mul_assoc, hcos, hsin]

/-- Pointwise sandwich inequality $\Lambda^-(p) \le \Lambda(p, \theta) \le \Lambda^+(p)$. -/
theorem lambdaMinus_le_localStretching_le_lambdaPlus (F : ℝ² → ℝ²) (p : ℝ²) (θ : ℝ) :
    lambdaMinus F p ≤ localStretching F p θ ∧ localStretching F p θ ≤ lambdaPlus F p := by
  have hsq : |stretchingPhi F p * Real.cos (2 * θ) + stretchingPsi F p * Real.sin (2 * θ)| ≤
      Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hcs :
        0 ≤ (stretchingPhi F p * Real.sin (2 * θ) - stretchingPsi F p * Real.cos (2 * θ)) ^ 2 :=
      sq_nonneg _
    have htrig : Real.cos (2 * θ) ^ 2 + Real.sin (2 * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (2 * θ)
    nlinarith [hcs, htrig]
  rcases abs_le.mp hsq with ⟨hlo, hhi⟩
  have hlsq : localStretching F p θ ^ 2 = stretchingPhi F p * Real.cos (2 * θ) +
      stretchingPsi F p * Real.sin (2 * θ) + stretchingTraceHalf F p :=
    localStretching_sq_eq F p θ
  refine ⟨?_, ?_⟩
  · rw [lambdaMinus_def, ← Real.sqrt_sq (localStretching_nonneg F p θ)]
    exact Real.sqrt_le_sqrt (by linarith)
  · rw [lambdaPlus_def, ← Real.sqrt_sq (localStretching_nonneg F p θ)]
    exact Real.sqrt_le_sqrt (by linarith)

/-- At $p \in \Omega_0$, $\Lambda(p, \theta^+(p)) = \Lambda^+(p)$. -/
theorem localStretching_thetaPlus (hp : p ∈ remainingSet Ω F) :
    localStretching F p (thetaPlus F p) = lambdaPlus F p := by
  rw [← Real.sqrt_sq (localStretching_nonneg F p (thetaPlus F p)),
    localStretching_sq_eq_cos_sub hp, sub_self, mul_zero, Real.cos_zero, mul_one, add_comm,
    lambdaPlus_def]

/-- At $p \in \Omega_0$, $\Lambda(p, \theta^-(p)) = \Lambda^-(p)$. -/
theorem localStretching_thetaMinus (hp : p ∈ remainingSet Ω F) :
    localStretching F p (thetaMinus F p) = lambdaMinus F p := by
  have hcos : Real.cos (2 * (thetaPlus F p - thetaMinus F p)) = -1 := by
    rcases lt_or_ge (thetaPlus F p) 0 with hneg | hnonneg
    · rw [thetaPlus_sub_thetaMinus_of_neg hneg, show 2 * -(Real.pi / 2) = -Real.pi by ring,
        Real.cos_neg, Real.cos_pi]
    · rw [thetaPlus_sub_thetaMinus_of_nonneg hnonneg, show 2 * (Real.pi / 2) = Real.pi by ring,
        Real.cos_pi]
  rw [← Real.sqrt_sq (localStretching_nonneg F p (thetaMinus F p)),
    localStretching_sq_eq_cos_sub hp, hcos, mul_neg_one, add_comm, ← sub_eq_add_neg,
    lambdaMinus_def]

/-- Unique local maximization at $\theta^+(p)$ on $\Omega_0$:
`localStretching F p θ = lambdaPlus F p` if and only if
`unitDir (2 * θ) = unitDir (2 * thetaPlus F p)`. -/
theorem localStretching_eq_lambdaPlus_iff (hp : p ∈ remainingSet Ω F) (θ : ℝ) :
    localStretching F p θ = lambdaPlus F p ↔
      EuclideanGeometry.unitDir (2 * θ) = EuclideanGeometry.unitDir (2 * thetaPlus F p) := by
  have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  constructor
  · intro heq
    have hsq : localStretching F p θ ^ 2 = lambdaPlus F p ^ 2 := by rw [heq]
    rw [localStretching_sq_eq_cos_sub hp, lambdaPlus_sq] at hsq
    have hcos : Real.cos (2 * (thetaPlus F p - θ)) = 1 := by nlinarith [hrpos.ne']
    have hdiff : Real.cos (2 * thetaPlus F p - 2 * θ) = 1 := by
      rwa [show 2 * thetaPlus F p - 2 * θ = 2 * (thetaPlus F p - θ) by ring]
    have hsin : Real.sin (2 * thetaPlus F p - 2 * θ) = 0 := by
      have h1 := Real.cos_sq_add_sin_sq (2 * thetaPlus F p - 2 * θ)
      rw [hdiff, one_pow] at h1
      exact sq_eq_zero_iff.mp (by linarith)
    apply planar_ext
    · rw [EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_zero,
        show 2 * θ = 2 * thetaPlus F p - (2 * thetaPlus F p - 2 * θ) by ring, Real.cos_sub,
        hdiff, hsin]; ring
    · rw [EuclideanGeometry.unitDir_apply_one, EuclideanGeometry.unitDir_apply_one,
        show 2 * θ = 2 * thetaPlus F p - (2 * thetaPlus F p - 2 * θ) by ring, Real.sin_sub,
        hdiff, hsin]; ring
  · intro hdir
    have hcos : Real.cos (2 * θ) = Real.cos (2 * thetaPlus F p) := by
      simpa using congrArg (· 0) hdir
    have hsin : Real.sin (2 * θ) = Real.sin (2 * thetaPlus F p) := by
      simpa using congrArg (· 1) hdir
    have hsq : localStretching F p θ ^ 2 = localStretching F p (thetaPlus F p) ^ 2 := by
      rw [localStretching_sq_eq, localStretching_sq_eq, hcos, hsin]
    rw [← Real.sqrt_sq (localStretching_nonneg F p θ), hsq,
      Real.sqrt_sq (localStretching_nonneg F p (thetaPlus F p)), localStretching_thetaPlus hp]

/-- Unique local minimization at $\theta^-(p)$ on $\Omega_0$:
`localStretching F p θ = lambdaMinus F p` if and only if
`unitDir (2 * θ) = unitDir (2 * thetaMinus F p)`. -/
theorem localStretching_eq_lambdaMinus_iff (hp : p ∈ remainingSet Ω F) (θ : ℝ) :
    localStretching F p θ = lambdaMinus F p ↔
      EuclideanGeometry.unitDir (2 * θ) = EuclideanGeometry.unitDir (2 * thetaMinus F p) := by
  have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  constructor
  · intro heq
    have hsq : localStretching F p θ ^ 2 = lambdaMinus F p ^ 2 := by rw [heq]
    rw [localStretching_sq_eq_cos_sub hp, lambdaMinus_sq] at hsq
    have hcos : Real.cos (2 * (thetaPlus F p - θ)) = -1 := by nlinarith [hrpos.ne']
    have hdiff : Real.cos (2 * thetaPlus F p - 2 * θ) = -1 := by
      rwa [show 2 * thetaPlus F p - 2 * θ = 2 * (thetaPlus F p - θ) by ring]
    have hsin : Real.sin (2 * thetaPlus F p - 2 * θ) = 0 := by
      have h1 := Real.cos_sq_add_sin_sq (2 * thetaPlus F p - 2 * θ)
      rw [hdiff] at h1
      exact sq_eq_zero_iff.mp (by linarith)
    rw [unitDir_two_mul_thetaMinus]
    apply planar_ext
    · simp only [EuclideanGeometry.unitDir_apply_zero, PiLp.neg_apply]
      rw [show 2 * θ = 2 * thetaPlus F p - (2 * thetaPlus F p - 2 * θ) by ring, Real.cos_sub,
        hdiff, hsin]; ring
    · simp only [EuclideanGeometry.unitDir_apply_one, PiLp.neg_apply]
      rw [show 2 * θ = 2 * thetaPlus F p - (2 * thetaPlus F p - 2 * θ) by ring, Real.sin_sub,
        hdiff, hsin]; ring
  · intro hdir
    have hcos : Real.cos (2 * θ) = Real.cos (2 * thetaMinus F p) := by
      simpa using congrArg (· 0) hdir
    have hsin : Real.sin (2 * θ) = Real.sin (2 * thetaMinus F p) := by
      simpa using congrArg (· 1) hdir
    have hsq : localStretching F p θ ^ 2 = localStretching F p (thetaMinus F p) ^ 2 := by
      rw [localStretching_sq_eq, localStretching_sq_eq, hcos, hsin]
    rw [← Real.sqrt_sq (localStretching_nonneg F p θ), hsq,
      Real.sqrt_sq (localStretching_nonneg F p (thetaMinus F p)), localStretching_thetaMinus hp]

end

private lemma exists_unitDir_of_norm_eq_one {v : ℝ²} (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, EuclideanGeometry.unitDir θ = v := by
  have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by
    have hsq := norm_sq_fin_two v
    rw [hv, one_pow] at hsq
    exact hsq.symm
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_add_mul_I, h1, Real.sqrt_one]
  have hzne : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hz; exact one_ne_zero hz.symm
  refine ⟨Complex.arg z, planar_ext ?_ ?_⟩
  · simp [EuclideanGeometry.unitDir_apply_zero, Complex.cos_arg hzne, hz, z]
  · simp [EuclideanGeometry.unitDir_apply_one, Complex.sin_arg, hz, z]

/-- Remark 3 / Appendix D: At every point `p`, the operator norm `‖fderiv ℝ F p‖` equals the
maximal local stretching `lambdaPlus F p` (on both $\Omega_0$ and $I$). -/
theorem lambdaPlus_eq_opNorm_fderiv (F : ℝ² → ℝ²) (p : ℝ²) :
    lambdaPlus F p = ‖fderiv ℝ F p‖ := by
  refine le_antisymm ?_ ?_
  · have hbound : ∀ θ : ℝ, localStretching F p θ ≤ ‖fderiv ℝ F p‖ := fun θ ↦ by
      rw [localStretching_def]
      simpa [EuclideanGeometry.norm_unitDir] using
        (fderiv ℝ F p).le_opNorm (EuclideanGeometry.unitDir θ)
    by_cases hphi : stretchingPhi F p = 0 ∧ stretchingPsi F p = 0
    · rw [lambdaPlus_def, hphi.1, hphi.2, zero_pow two_ne_zero, add_zero, Real.sqrt_zero,
        add_zero]
      have h0 : localStretching F p 0 = Real.sqrt (stretchingTraceHalf F p) := by
        rw [← Real.sqrt_sq (localStretching_nonneg F p 0), localStretching_sq_eq, hphi.1, hphi.2]
        ring_nf
      rw [← h0]; exact hbound 0
    · let θp : ℝ := atan2HalfOpen (stretchingPsi F p) (stretchingPhi F p) / 2
      have hne : stretchingPhi F p ≠ 0 ∨ stretchingPsi F p ≠ 0 := not_and_or.mp hphi
      have hsq : localStretching F p θp ^ 2 = lambdaPlus F p ^ 2 := by
        have hcos : Real.cos (2 * θp) =
            stretchingPhi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
          dsimp [θp]; rw [mul_div_cancel₀ _ two_ne_zero]; exact cos_atan2HalfOpen hne
        have hsin : Real.sin (2 * θp) =
            stretchingPsi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
          dsimp [θp]; rw [mul_div_cancel₀ _ two_ne_zero]; exact sin_atan2HalfOpen _ _
        have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
          rcases hne with h | h <;> positivity
        have hr2 : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) ^ 2 =
            stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [localStretching_sq_eq, hcos, hsin, lambdaPlus_sq]
        field_simp [hrpos.ne']
        linear_combination -hr2
      have heq : localStretching F p θp = lambdaPlus F p := by
        rw [← Real.sqrt_sq (localStretching_nonneg F p θp), hsq,
          Real.sqrt_sq (lambdaPlus_nonneg F p)]
      rw [← heq]; exact hbound θp
  · refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ F p) (lambdaPlus_nonneg F p) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      obtain ⟨θ, hθ⟩ := exists_unitDir_of_norm_eq_one (v := ‖v‖⁻¹ • v) (by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hv_norm, inv_mul_cancel₀ hv_norm.ne'])
      have hv_eq : v = ‖v‖ • EuclideanGeometry.unitDir θ := by
        rw [hθ, smul_smul, mul_inv_cancel₀ hv_norm.ne', one_smul]
      calc ‖fderiv ℝ F p v‖
          = ‖v‖ * localStretching F p θ := by
              conv_lhs => rw [hv_eq]
              rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v),
                localStretching_def]
        _ ≤ ‖v‖ * lambdaPlus F p :=
            mul_le_mul_of_nonneg_left (lambdaMinus_le_localStretching_le_lambdaPlus F p θ).2
              (norm_nonneg v)
        _ = lambdaPlus F p * ‖v‖ := mul_comm _ _

/-- Appendix D: The operator norm `‖cauchyGreen F p‖` equals `lambdaPlus F p ^ 2`. -/
theorem opNorm_cauchyGreen_eq_lambdaPlus_sq (F : ℝ² → ℝ²) (p : ℝ²) :
    ‖cauchyGreen F p‖ = lambdaPlus F p ^ 2 := by
  refine le_antisymm ?_ ?_
  · calc ‖cauchyGreen F p‖
        = ‖(ContinuousLinearMap.adjoint (fderiv ℝ F p)).comp (fderiv ℝ F p)‖ := by
            rw [cauchyGreen_def]
      _ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ F p)‖ * ‖fderiv ℝ F p‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖fderiv ℝ F p‖ * ‖fderiv ℝ F p‖ := by rw [LinearIsometryEquiv.norm_map]
      _ = lambdaPlus F p ^ 2 := by rw [lambdaPlus_eq_opNorm_fderiv, sq]
  · have hle : lambdaPlus F p ≤ Real.sqrt ‖cauchyGreen F p‖ := by
      rw [lambdaPlus_eq_opNorm_fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
      have hsq : ‖fderiv ℝ F p v‖ ^ 2 ≤ ‖cauchyGreen F p‖ * ‖v‖ ^ 2 := by
        have h1 : ‖fderiv ℝ F p v‖ ^ 2 = ⟪v, cauchyGreen F p v⟫_ℝ := by
          rw [cauchyGreen_apply, ContinuousLinearMap.adjoint_inner_right,
            real_inner_self_eq_norm_sq]
        calc ‖fderiv ℝ F p v‖ ^ 2
            = ⟪v, cauchyGreen F p v⟫_ℝ := h1
          _ ≤ ‖v‖ * ‖cauchyGreen F p v‖ := real_inner_le_norm _ _
          _ ≤ ‖v‖ * (‖cauchyGreen F p‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left ((cauchyGreen F p).le_opNorm v) (norm_nonneg v)
          _ = ‖cauchyGreen F p‖ * ‖v‖ ^ 2 := by ring
      rw [← Real.sqrt_sq (norm_nonneg (fderiv ℝ F p v)),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg v)), mul_pow,
        Real.sq_sqrt (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    calc lambdaPlus F p ^ 2
        ≤ Real.sqrt ‖cauchyGreen F p‖ ^ 2 := by
            nlinarith [lambdaPlus_nonneg F p, Real.sqrt_nonneg ‖cauchyGreen F p‖]
      _ = ‖cauchyGreen F p‖ := Real.sq_sqrt (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- Remark (``) / Appendix D: `lambdaPlus F p` equals the canonical
`Matrix.Norms.L2Operator` norm of `Matrix.deformationMatrix F p`. -/
theorem lambdaPlus_eq_l2OpNorm_deformationMatrix (F : ℝ² → ℝ²) (p : ℝ²) :
    lambdaPlus F p = ‖Matrix.deformationMatrix F p‖ := by
  rw [lambdaPlus_eq_opNorm_fderiv, Matrix.l2_opNorm_deformationMatrix]

open scoped Matrix.Norms.L2Operator in
/-- Appendix D: `‖cauchyGreen F p‖` equals the `Matrix.Norms.L2Operator` norm of
`Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)`. -/
theorem opNorm_cauchyGreen_eq_l2OpNorm_rightCauchyGreen (F : ℝ² → ℝ²) (p : ℝ²) :
    ‖cauchyGreen F p‖ = ‖Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)‖ := by
  rw [opNorm_cauchyGreen_eq_lambdaPlus_sq, lambdaPlus_eq_l2OpNorm_deformationMatrix,
    Matrix.l2_opNorm_rightCauchyGreen]

/-- Pointwise maximal unit vector `unitDir (thetaPlus F p)` is an eigenvector of `cauchyGreen F p`
with eigenvalue `lambdaPlus F p ^ 2`. -/
theorem cauchyGreen_eigenvecPlus {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {p : ℝ²}
    (hp : p ∈ remainingSet Ω F) :
    cauchyGreen F p (EuclideanGeometry.unitDir (thetaPlus F p)) =
      (lambdaPlus F p ^ 2) • EuclideanGeometry.unitDir (thetaPlus F p) := by
  have hc : Real.cos (2 * thetaPlus F p) =
      stretchingPhi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
    cos_two_mul_thetaPlus hp
  have hs : Real.sin (2 * thetaPlus F p) =
      stretchingPsi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
    sin_two_mul_thetaPlus F p
  have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  set r := Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)
  have hsin2 : 2 * Real.sin (thetaPlus F p) * Real.cos (thetaPlus F p) =
      stretchingPsi F p / r := by
    rw [← Real.sin_two_mul]; exact hs
  have hcos2 : Real.cos (thetaPlus F p) ^ 2 - Real.sin (thetaPlus F p) ^ 2 =
      stretchingPhi F p / r := by
    rw [← Real.cos_two_mul']; exact hc
  have hsc : Real.cos (thetaPlus F p) ^ 2 + Real.sin (thetaPlus F p) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [unitDir_eq_smul_add_smul, (cauchyGreen F p).map_add, (cauchyGreen F p).map_smul,
    (cauchyGreen F p).map_smul, cauchyGreen_apply_basis_zero, cauchyGreen_apply_basis_one,
    lambdaPlus_sq]
  apply planar_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  · calc Real.cos (thetaPlus F p) * (stretchingTraceHalf F p + stretchingPhi F p) +
          Real.sin (thetaPlus F p) * stretchingPsi F p
        = stretchingTraceHalf F p * Real.cos (thetaPlus F p) +
            r * ((Real.cos (thetaPlus F p) ^ 2 - Real.sin (thetaPlus F p) ^ 2) *
                Real.cos (thetaPlus F p) +
              (2 * Real.sin (thetaPlus F p) * Real.cos (thetaPlus F p)) *
                Real.sin (thetaPlus F p)) := by
          rw [hcos2, hsin2]; field_simp [hrpos.ne']; ring
      _ = (stretchingTraceHalf F p + r) * Real.cos (thetaPlus F p) := by
          linear_combination r * Real.cos (thetaPlus F p) * hsc
  · calc Real.cos (thetaPlus F p) * stretchingPsi F p +
          Real.sin (thetaPlus F p) * (stretchingTraceHalf F p - stretchingPhi F p)
        = stretchingTraceHalf F p * Real.sin (thetaPlus F p) +
            r * ((2 * Real.sin (thetaPlus F p) * Real.cos (thetaPlus F p)) *
                Real.cos (thetaPlus F p) -
              (Real.cos (thetaPlus F p) ^ 2 - Real.sin (thetaPlus F p) ^ 2) *
                Real.sin (thetaPlus F p)) := by
          rw [hcos2, hsin2]; field_simp [hrpos.ne']; ring
      _ = (stretchingTraceHalf F p + r) * Real.sin (thetaPlus F p) := by
          linear_combination r * Real.sin (thetaPlus F p) * hsc

/-- Pointwise minimal unit vector `unitDir (thetaMinus F p)` is an eigenvector of `cauchyGreen F p`
with eigenvalue `lambdaMinus F p ^ 2`. -/
theorem cauchyGreen_eigenvecMinus {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {p : ℝ²}
    (hp : p ∈ remainingSet Ω F) :
    cauchyGreen F p (EuclideanGeometry.unitDir (thetaMinus F p)) =
      (lambdaMinus F p ^ 2) • EuclideanGeometry.unitDir (thetaMinus F p) := by
  have hc : Real.cos (2 * thetaMinus F p) =
      -stretchingPhi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
    cos_two_mul_thetaMinus hp
  have hs : Real.sin (2 * thetaMinus F p) =
      -stretchingPsi F p / Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) :=
    sin_two_mul_thetaMinus F p
  have hrpos : 0 < Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) := by
    rcases ((mem_remainingSet_iff Ω F p).mp hp).2 with h | h <;> positivity
  set r := Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)
  have hsin2 : 2 * Real.sin (thetaMinus F p) * Real.cos (thetaMinus F p) =
      -stretchingPsi F p / r := by
    rw [← Real.sin_two_mul]; exact hs
  have hcos2 : Real.cos (thetaMinus F p) ^ 2 - Real.sin (thetaMinus F p) ^ 2 =
      -stretchingPhi F p / r := by
    rw [← Real.cos_two_mul']; exact hc
  have hsc : Real.cos (thetaMinus F p) ^ 2 + Real.sin (thetaMinus F p) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  rw [unitDir_eq_smul_add_smul, (cauchyGreen F p).map_add, (cauchyGreen F p).map_smul,
    (cauchyGreen F p).map_smul, cauchyGreen_apply_basis_zero, cauchyGreen_apply_basis_one,
    lambdaMinus_sq]
  apply planar_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  · calc Real.cos (thetaMinus F p) * (stretchingTraceHalf F p + stretchingPhi F p) +
          Real.sin (thetaMinus F p) * stretchingPsi F p
        = stretchingTraceHalf F p * Real.cos (thetaMinus F p) -
            r * ((Real.cos (thetaMinus F p) ^ 2 - Real.sin (thetaMinus F p) ^ 2) *
                Real.cos (thetaMinus F p) +
              (2 * Real.sin (thetaMinus F p) * Real.cos (thetaMinus F p)) *
                Real.sin (thetaMinus F p)) := by
          rw [hcos2, hsin2]; field_simp [hrpos.ne']; ring
      _ = (stretchingTraceHalf F p - r) * Real.cos (thetaMinus F p) := by
          linear_combination -r * Real.cos (thetaMinus F p) * hsc
  · calc Real.cos (thetaMinus F p) * stretchingPsi F p +
          Real.sin (thetaMinus F p) * (stretchingTraceHalf F p - stretchingPhi F p)
        = stretchingTraceHalf F p * Real.sin (thetaMinus F p) -
            r * ((2 * Real.sin (thetaMinus F p) * Real.cos (thetaMinus F p)) *
                Real.cos (thetaMinus F p) -
              (Real.cos (thetaMinus F p) ^ 2 - Real.sin (thetaMinus F p) ^ 2) *
                Real.sin (thetaMinus F p)) := by
          rw [hcos2, hsin2]; field_simp [hrpos.ne']; ring
      _ = (stretchingTraceHalf F p - r) * Real.sin (thetaMinus F p) := by
          linear_combination -r * Real.sin (thetaMinus F p) * hsc

/-- Algebraic Appendix D check: the unnormalized vector `(ψ, -φ + √(φ² + ψ²))` satisfies
`cauchyGreen F p w = (lambdaPlus F p ^ 2) • w`. -/
theorem cauchyGreen_unnormalized_eigenvecPlus (F : ℝ² → ℝ²) (p : ℝ²) :
    let r := Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)
    let w := EuclideanGeometry.planarPoint (stretchingPsi F p) (-stretchingPhi F p + r)
    cauchyGreen F p w = (lambdaPlus F p ^ 2) • w := by
  intro r w
  have hr2 : r ^ 2 = stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [show w = stretchingPsi F p • EuclideanGeometry.planarPoint 1 0 +
      (-stretchingPhi F p + r) • EuclideanGeometry.planarPoint 0 1 from
    planarPoint_eq_smul_add_smul _ _,
    (cauchyGreen F p).map_add, (cauchyGreen F p).map_smul,
    (cauchyGreen F p).map_smul, cauchyGreen_apply_basis_zero, cauchyGreen_apply_basis_one,
    lambdaPlus_sq]
  apply planar_ext <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
    mul_one, mul_zero, add_zero, zero_add]
  · ring
  · linear_combination -hr2

/-- Remark 3(g): `p ∈ isotropicSet Ω F` if and only if `p ∈ Ω` and the two Cauchy--Green
eigenvalues `lambdaPlus F p ^ 2` and `lambdaMinus F p ^ 2` coincide. -/
theorem mem_isotropicSet_iff_cauchyGreen_repeated {Ω : Opens ℝ²} {F : ℝ² → ℝ²} {p : ℝ²} :
    p ∈ isotropicSet Ω F ↔ p ∈ Ω ∧ lambdaPlus F p ^ 2 = lambdaMinus F p ^ 2 := by
  rw [mem_isotropicSet_iff, lambdaPlus_sq, lambdaMinus_sq]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hφ, hψ⟩; rw [hφ, hψ]; simp
  · intro heq
    have hsqrt : Real.sqrt (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2) = 0 := by linarith
    have hsum : stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2 = 0 := by
      rw [← Real.sq_sqrt (add_nonneg (sq_nonneg (stretchingPhi F p))
        (sq_nonneg (stretchingPsi F p))), hsqrt, zero_pow two_ne_zero]
    have hφ0 : stretchingPhi F p ^ 2 = 0 := by
      linarith [sq_nonneg (stretchingPhi F p), sq_nonneg (stretchingPsi F p)]
    have hψ0 : stretchingPsi F p ^ 2 = 0 := by
      linarith [sq_nonneg (stretchingPhi F p), sq_nonneg (stretchingPsi F p)]
    exact ⟨sq_eq_zero_iff.mp hφ0, sq_eq_zero_iff.mp hψ0⟩

end LocalAndSpectral

/-! ### Section 2: Global Stretching Functional, Optimization Theorems, and Orthogonality -/

section GlobalStretchingAndOptimization

section ContinuityAndMeasurability
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²}

/-- Doubled-angle formula for `localStretching` in terms of `unitDir (2 * θ)`. -/
theorem localStretching_eq_of_unitDir_two_mul (F : ℝ² → ℝ²) (p : ℝ²) (θ : ℝ) :
    localStretching F p θ =
      Real.sqrt (stretchingPhi F p * (EuclideanGeometry.unitDir (2 * θ)) 0 +
        stretchingPsi F p * (EuclideanGeometry.unitDir (2 * θ)) 1 +
        stretchingTraceHalf F p) := by
  rw [← Real.sqrt_sq (localStretching_nonneg F p θ), localStretching_sq_eq,
    EuclideanGeometry.unitDir_apply_zero, EuclideanGeometry.unitDir_apply_one]

/-- When `ContDiffOn ℝ 1 F Ω`, `p ↦ localStretching F p (f.thetaField p)` is continuous on
`remainingSet Ω F` for every restricted foliation `f`. -/
theorem continuousOn_localStretching_thetaField (hF : ContDiffOn ℝ 1 F Ω)
    (f : RestrictedFoliation Ω F) :
    ContinuousOn (fun p ↦ localStretching F p (f.thetaField p)) (remainingSet Ω F) := by
  have hphi := (continuousOn_stretchingPhi hF).mono (remainingSet_subset Ω F)
  have hpsi := (continuousOn_stretchingPsi hF).mono (remainingSet_subset Ω F)
  have htr := (continuousOn_stretchingTraceHalf hF).mono (remainingSet_subset Ω F)
  have hdir0 : ContinuousOn (fun p ↦ (EuclideanGeometry.unitDir (2 * f.thetaField p)) 0)
      (remainingSet Ω F) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp_continuousOn
      f.contDiffOn_unitDir.continuousOn
  have hdir1 : ContinuousOn (fun p ↦ (EuclideanGeometry.unitDir (2 * f.thetaField p)) 1)
      (remainingSet Ω F) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp_continuousOn
      f.contDiffOn_unitDir.continuousOn
  refine ContinuousOn.sqrt (((hphi.mul hdir0).add (hpsi.mul hdir1)).add htr) |>.congr ?_
  intro p _; exact localStretching_eq_of_unitDir_two_mul F p (f.thetaField p)

/-- `p ↦ localStretching F p (f.thetaField p)` is strongly measurable a.e. on `remainingSet Ω F`.
-/
theorem aestronglyMeasurable_localStretching_thetaField (hF : ContDiffOn ℝ 1 F Ω)
    (f : RestrictedFoliation Ω F) :
    AEStronglyMeasurable (fun p ↦ localStretching F p (f.thetaField p))
      (volume.restrict (remainingSet Ω F)) :=
  (continuousOn_localStretching_thetaField hF f).aestronglyMeasurable
    (measurableSet_remainingSet Ω F)

/-- Under `ContDiffOn ℝ 1 F Ω`, `lambdaPlus F` is continuous on `Ω`. -/
theorem continuousOn_lambdaPlus (hF : ContDiffOn ℝ 1 F Ω) : ContinuousOn (lambdaPlus F) Ω := by
  refine ContinuousOn.sqrt ((continuousOn_stretchingTraceHalf hF).add
    (ContinuousOn.sqrt (((continuousOn_stretchingPhi hF).pow 2).add
      ((continuousOn_stretchingPsi hF).pow 2)))) |>.congr ?_
  intro p _; exact lambdaPlus_def F p

/-- Under `ContDiffOn ℝ 1 F Ω`, `lambdaMinus F` is continuous on `Ω`. -/
theorem continuousOn_lambdaMinus (hF : ContDiffOn ℝ 1 F Ω) : ContinuousOn (lambdaMinus F) Ω := by
  refine ContinuousOn.sqrt ((continuousOn_stretchingTraceHalf hF).sub
    (ContinuousOn.sqrt (((continuousOn_stretchingPhi hF).pow 2).add
      ((continuousOn_stretchingPsi hF).pow 2)))) |>.congr ?_
  intro p _; exact lambdaMinus_def F p

/-- Under `ContDiffOn ℝ 1 F Ω`, `frobeniusNorm F` is continuous on `Ω`. -/
theorem continuousOn_frobeniusNorm (hF : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (frobeniusNorm F) Ω := by
  have hc2 : ContinuousOn (fun _ : ℝ² ↦ (2 : ℝ)) Ω := continuousOn_const
  refine ContinuousOn.sqrt (hc2.mul (continuousOn_stretchingTraceHalf hF)) |>.congr fun p _ ↦ ?_
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg F p), frobeniusNorm_sq_eq_two_mul_traceHalf]; rfl

/-- Under `ContDiffOn ℝ 1 F Ω`, `p ↦ localStretching F p θ₀` is continuous on `Ω` for any fixed
angle `θ₀`. -/
theorem continuousOn_localStretching_const (hF : ContDiffOn ℝ 1 F Ω) (θ₀ : ℝ) :
    ContinuousOn (fun p ↦ localStretching F p θ₀) Ω := by
  have hc0 : ContinuousOn (fun _ : ℝ² ↦ (EuclideanGeometry.unitDir (2 * θ₀)) 0) Ω :=
    continuousOn_const
  have hc1 : ContinuousOn (fun _ : ℝ² ↦ (EuclideanGeometry.unitDir (2 * θ₀)) 1) Ω :=
    continuousOn_const
  refine ContinuousOn.sqrt ((((continuousOn_stretchingPhi hF).mul hc0).add
    ((continuousOn_stretchingPsi hF).mul hc1)).add
    (continuousOn_stretchingTraceHalf hF)) |>.congr fun p _ ↦ ?_
  exact localStretching_eq_of_unitDir_two_mul F p θ₀

/-- Under `ContDiffOn ℝ 1 F Ω`, `lambdaPlus F` is strongly measurable a.e. on `Ω`. -/
theorem aestronglyMeasurable_lambdaPlus (hF : ContDiffOn ℝ 1 F Ω) :
    AEStronglyMeasurable (lambdaPlus F) (volume.restrict Ω) :=
  (continuousOn_lambdaPlus hF).aestronglyMeasurable Ω.isOpen.measurableSet

/-- Under `ContDiffOn ℝ 1 F Ω`, `lambdaMinus F` is strongly measurable a.e. on `Ω`. -/
theorem aestronglyMeasurable_lambdaMinus (hF : ContDiffOn ℝ 1 F Ω) :
    AEStronglyMeasurable (lambdaMinus F) (volume.restrict Ω) :=
  (continuousOn_lambdaMinus hF).aestronglyMeasurable Ω.isOpen.measurableSet

/-- Under `ContDiffOn ℝ 1 F Ω`, `p ↦ localStretching F p θ₀` is strongly measurable a.e. on
`isotropicSet Ω F`. -/
theorem aestronglyMeasurable_localStretching_const (hF : ContDiffOn ℝ 1 F Ω) (θ₀ : ℝ) :
    AEStronglyMeasurable (fun p ↦ localStretching F p θ₀)
      (volume.restrict (isotropicSet Ω F)) :=
  ((continuousOn_localStretching_const hF θ₀).mono (isotropicSet_subset Ω F)).aestronglyMeasurable
    (measurableSet_isotropicSet Ω F)

end ContinuityAndMeasurability

section FunctionalsAndFrobenius

/-- Extended-nonnegative global stretching functional $\Sigma_f \in [0, \infty]$ of a restricted
foliation `f` (Definition ``), defined without requiring integrability.
-/
noncomputable def globalStretchingENNReal (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (f : RestrictedFoliation Ω F) : ℝ≥0∞ :=
  (∫⁻ p in remainingSet Ω F, ENNReal.ofReal (localStretching F p (f.thetaField p))) +
    (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p 0))

/-- Definitional unfolding of `globalStretchingENNReal`. -/
theorem globalStretchingENNReal_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (f : RestrictedFoliation Ω F) :
    globalStretchingENNReal Ω F f =
      (∫⁻ p in remainingSet Ω F, ENNReal.ofReal (localStretching F p (f.thetaField p))) +
        (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p 0)) := by rfl

/-- Direction independence on the isotropic set in `globalStretchingENNReal`: the second term
equals the integral of `localStretching F p θ₀` for any angle `θ₀`. -/
theorem globalStretchingENNReal_eq_theta (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (f : RestrictedFoliation Ω F) (θ₀ : ℝ) :
    globalStretchingENNReal Ω F f =
      (∫⁻ p in remainingSet Ω F, ENNReal.ofReal (localStretching F p (f.thetaField p))) +
        (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) := by
  rw [globalStretchingENNReal_def]
  congr 1
  refine setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
  rw [((mem_isotropicSet_iff_forall_localStretching_eq Ω F p).mp hp).2 0 θ₀]

/-- Extended-nonnegative maximal global stretching $\Sigma^+ = \int_\Omega \Lambda^+ \, dp$. -/
noncomputable def maxStretchingValueENNReal (Ω : Opens ℝ²) (F : ℝ² → ℝ²) : ℝ≥0∞ :=
  ∫⁻ p in Ω, ENNReal.ofReal (lambdaPlus F p)

/-- Definitional unfolding of `maxStretchingValueENNReal`. -/
theorem maxStretchingValueENNReal_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    maxStretchingValueENNReal Ω F = ∫⁻ p in Ω, ENNReal.ofReal (lambdaPlus F p) := by rfl

/-- Extended-nonnegative minimal global stretching $\Sigma^- = \int_\Omega \Lambda^- \, dp$. -/
noncomputable def minStretchingValueENNReal (Ω : Opens ℝ²) (F : ℝ² → ℝ²) : ℝ≥0∞ :=
  ∫⁻ p in Ω, ENNReal.ofReal (lambdaMinus F p)

/-- Definitional unfolding of `minStretchingValueENNReal`. -/
theorem minStretchingValueENNReal_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    minStretchingValueENNReal Ω F = ∫⁻ p in Ω, ENNReal.ofReal (lambdaMinus F p) := by rfl

/-- Real-valued global stretching functional $\Sigma_f$ (Definition ``)
of a restricted foliation `f`. -/
noncomputable def globalStretching (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (f : RestrictedFoliation Ω F) : ℝ :=
  (∫ p in remainingSet Ω F, localStretching F p (f.thetaField p)) +
    (∫ p in isotropicSet Ω F, localStretching F p 0)

/-- Definitional unfolding of `globalStretching`. -/
theorem globalStretching_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (f : RestrictedFoliation Ω F) :
    globalStretching Ω F f =
      (∫ p in remainingSet Ω F, localStretching F p (f.thetaField p)) +
        (∫ p in isotropicSet Ω F, localStretching F p 0) := by rfl

/-- Direction independence on the isotropic set in `globalStretching`: the second term equals the
integral of `localStretching F p θ₀` for any angle `θ₀`. -/
theorem globalStretching_eq_theta (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (f : RestrictedFoliation Ω F)
    (θ₀ : ℝ) :
    globalStretching Ω F f =
      (∫ p in remainingSet Ω F, localStretching F p (f.thetaField p)) +
        (∫ p in isotropicSet Ω F, localStretching F p θ₀) := by
  rw [globalStretching_def]
  congr 1
  refine setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
  exact ((mem_isotropicSet_iff_forall_localStretching_eq Ω F p).mp hp).2 0 θ₀

/-- Real-valued maximal global stretching $\Sigma^+ = \int_\Omega \Lambda^+ \, dp$. -/
noncomputable def maxStretchingValue (Ω : Opens ℝ²) (F : ℝ² → ℝ²) : ℝ :=
  ∫ p in Ω, lambdaPlus F p

/-- Definitional unfolding of `maxStretchingValue`. -/
theorem maxStretchingValue_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    maxStretchingValue Ω F = ∫ p in Ω, lambdaPlus F p := by rfl

/-- Real-valued minimal global stretching $\Sigma^- = \int_\Omega \Lambda^- \, dp$. -/
noncomputable def minStretchingValue (Ω : Opens ℝ²) (F : ℝ² → ℝ²) : ℝ :=
  ∫ p in Ω, lambdaMinus F p

/-- Definitional unfolding of `minStretchingValue`. -/
theorem minStretchingValue_def (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    minStretchingValue Ω F = ∫ p in Ω, lambdaMinus F p := by rfl

/-- `globalStretching Ω F f` is always nonnegative. -/
@[simp]
theorem globalStretching_nonneg (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (f : RestrictedFoliation Ω F) :
    0 ≤ globalStretching Ω F f := by
  rw [globalStretching_def]
  exact add_nonneg (setIntegral_nonneg (measurableSet_remainingSet Ω F) fun p _ ↦
      localStretching_nonneg F p (f.thetaField p))
    (setIntegral_nonneg (measurableSet_isotropicSet Ω F) fun p _ ↦
      localStretching_nonneg F p 0)

/-- `maxStretchingValue Ω F` is always nonnegative. -/
@[simp]
theorem maxStretchingValue_nonneg (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    0 ≤ maxStretchingValue Ω F := by
  rw [maxStretchingValue_def]
  exact setIntegral_nonneg Ω.isOpen.measurableSet fun p _ ↦ lambdaPlus_nonneg F p

/-- `minStretchingValue Ω F` is always nonnegative. -/
@[simp]
theorem minStretchingValue_nonneg (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    0 ≤ minStretchingValue Ω F := by
  rw [minStretchingValue_def]
  exact setIntegral_nonneg Ω.isOpen.measurableSet fun p _ ↦ lambdaMinus_nonneg F p

/-- Repaired Remark (``) in `ℝ≥0∞`: on the isotropic set `I`, the local
stretching Lebesgue integral equals $\frac{1}{\sqrt{2}}$ times the Frobenius norm and trace
integrals. -/
theorem setLIntegral_localStretching_isotropicSet_eq_frobenius (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (θ₀ : ℝ) :
    (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        ENNReal.ofReal (1 / Real.sqrt 2) *
          (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (frobeniusNorm F p)) ∧
      (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        ENNReal.ofReal (1 / Real.sqrt 2) *
          (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (Real.sqrt (cauchyGreenTrace F p))) := by
  have hc : 0 ≤ (1 : ℝ) / Real.sqrt 2 := by positivity
  refine ⟨?_, ?_⟩
  · have h1 : (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        (∫⁻ p in isotropicSet Ω F,
          ENNReal.ofReal (1 / Real.sqrt 2) * ENNReal.ofReal (frobeniusNorm F p)) := by
      refine setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
      rw [(localStretching_eq_frobenius_of_mem_isotropicSet hp θ₀).1, ENNReal.ofReal_mul hc]
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · have h2 : (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        (∫⁻ p in isotropicSet Ω F,
          ENNReal.ofReal (1 / Real.sqrt 2) *
            ENNReal.ofReal (Real.sqrt (cauchyGreenTrace F p))) := by
      refine setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
      rw [(localStretching_eq_frobenius_of_mem_isotropicSet hp θ₀).2, ENNReal.ofReal_mul hc]
    rw [h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Repaired Remark (``) in `ℝ`: on the isotropic set `I`, the Bochner set
integral of `localStretching` equals $\frac{1}{\sqrt{2}}$ times the Frobenius norm and trace
integrals. -/
theorem setIntegral_localStretching_isotropicSet_eq_frobenius (Ω : Opens ℝ²) (F : ℝ² → ℝ²)
    (θ₀ : ℝ) :
    (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet Ω F, frobeniusNorm F p) ∧
      (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet Ω F, Real.sqrt (cauchyGreenTrace F p)) := by
  refine ⟨?_, ?_⟩
  · have h1 : (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        ∫ p in isotropicSet Ω F, (1 / Real.sqrt 2) * frobeniusNorm F p :=
      setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦
        (localStretching_eq_frobenius_of_mem_isotropicSet hp θ₀).1
    rw [h1]; simp only [← smul_eq_mul, integral_smul]
  · have h2 : (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        ∫ p in isotropicSet Ω F, (1 / Real.sqrt 2) * Real.sqrt (cauchyGreenTrace F p) :=
      setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦
        (localStretching_eq_frobenius_of_mem_isotropicSet hp θ₀).2
    rw [h2]; simp only [← smul_eq_mul, integral_smul]

open scoped Matrix.Norms.Frobenius in
/-- Repaired Remark (``) in `ℝ≥0∞` stated directly on canonical
`Matrix.deformationMatrix` and `Matrix.rightCauchyGreen`: on `I`, the Lebesgue integral of
`localStretching` equals $\frac{1}{\sqrt{2}}$ times the `Matrix.Norms.Frobenius` norm integral and
both trace integrals. -/
theorem setLIntegral_localStretching_isotropicSet_eq_frobenius_norm_deformationMatrix
    (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (θ₀ : ℝ) :
    (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        ENNReal.ofReal (1 / Real.sqrt 2) *
          (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal ‖Matrix.deformationMatrix F p‖) ∧
      (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        ENNReal.ofReal (1 / Real.sqrt 2) * (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (Real.sqrt
          (Matrix.deformationMatrix F p * Matrix.transpose (Matrix.deformationMatrix F p)).trace)) ∧
      (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (localStretching F p θ₀)) =
        ENNReal.ofReal (1 / Real.sqrt 2) * (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal
          (Real.sqrt (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)).trace)) := by
  rcases setLIntegral_localStretching_isotropicSet_eq_frobenius Ω F θ₀ with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine h1.trans (congrArg (ENNReal.ofReal (1 / Real.sqrt 2) * ·)
      (setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [frobeniusNorm_eq_norm_deformationMatrix]
  · refine h2.trans (congrArg (ENNReal.ofReal (1 / Real.sqrt 2) * ·)
      (setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [trace_deformationMatrix_mul_transpose_eq_cauchyGreenTrace]
  · refine h2.trans (congrArg (ENNReal.ofReal (1 / Real.sqrt 2) * ·)
      (setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [cauchyGreenTrace_eq_trace_rightCauchyGreen]

open scoped Matrix.Norms.Frobenius in
/-- Repaired Remark (``) in `ℝ` stated directly on canonical
`Matrix.deformationMatrix` and `Matrix.rightCauchyGreen`. -/
theorem setIntegral_localStretching_isotropicSet_eq_frobenius_norm_deformationMatrix
    (Ω : Opens ℝ²) (F : ℝ² → ℝ²) (θ₀ : ℝ) :
    (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet Ω F, ‖Matrix.deformationMatrix F p‖) ∧
      (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet Ω F, Real.sqrt
          (Matrix.deformationMatrix F p * Matrix.transpose (Matrix.deformationMatrix F p)).trace) ∧
      (∫ p in isotropicSet Ω F, localStretching F p θ₀) =
        (1 / Real.sqrt 2) * (∫ p in isotropicSet Ω F,
          Real.sqrt (Matrix.rightCauchyGreen (Matrix.deformationMatrix F p)).trace) := by
  rcases setIntegral_localStretching_isotropicSet_eq_frobenius Ω F θ₀ with ⟨h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · refine h1.trans (congrArg ((1 / Real.sqrt 2) * ·)
      (setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [frobeniusNorm_eq_norm_deformationMatrix]
  · refine h2.trans (congrArg ((1 / Real.sqrt 2) * ·)
      (setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [trace_deformationMatrix_mul_transpose_eq_cauchyGreenTrace]
  · refine h2.trans (congrArg ((1 / Real.sqrt 2) * ·)
      (setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p _ ↦ ?_))
    rw [cauchyGreenTrace_eq_trace_rightCauchyGreen]

end FunctionalsAndFrobenius

section IntegrabilityBridge
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²}

/-- Integrability of `p ↦ localStretching F p (f.thetaField p)` on `remainingSet Ω F`. -/
theorem integrableOn_localStretching_thetaField (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F) :
    IntegrableOn (fun p ↦ localStretching F p (f.thetaField p)) (remainingSet Ω F) := by
  refine (hint.mono_set (remainingSet_subset Ω F)).mono'
    (aestronglyMeasurable_localStretching_thetaField hF f) ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (localStretching_nonneg F p (f.thetaField p))]
  exact (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).2

/-- Integrability of `lambdaMinus F` on `Ω` from integrability of `lambdaPlus F` on `Ω`. -/
theorem integrableOn_lambdaMinus (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) : IntegrableOn (lambdaMinus F) Ω := by
  refine hint.mono' (aestronglyMeasurable_lambdaMinus hF) ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (lambdaMinus_nonneg F p)]
  exact lambdaMinus_le_lambdaPlus F p

/-- Integrability of `p ↦ localStretching F p θ₀` on `isotropicSet Ω F`. -/
theorem integrableOn_localStretching_const_isotropicSet (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (θ₀ : ℝ) :
    IntegrableOn (fun p ↦ localStretching F p θ₀) (isotropicSet Ω F) := by
  refine (hint.mono_set (isotropicSet_subset Ω F)).mono'
    (aestronglyMeasurable_localStretching_const hF θ₀) ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (localStretching_nonneg F p θ₀)]
  exact (lambdaMinus_le_localStretching_le_lambdaPlus F p θ₀).2

/-- Integrability of `frobeniusNorm F` on `isotropicSet Ω F`. -/
theorem integrableOn_frobeniusNorm_isotropicSet (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) :
    IntegrableOn (frobeniusNorm F) (isotropicSet Ω F) := by
  have hm : AEStronglyMeasurable (frobeniusNorm F) (volume.restrict (isotropicSet Ω F)) :=
    ((continuousOn_frobeniusNorm hF).mono (isotropicSet_subset Ω F)).aestronglyMeasurable
      (measurableSet_isotropicSet Ω F)
  refine ((hint.mono_set (isotropicSet_subset Ω F)).const_mul (Real.sqrt 2)).mono' hm ?_
  refine Filter.Eventually.of_forall fun p ↦ ?_
  rw [Real.norm_of_nonneg (frobeniusNorm_nonneg F p)]
  have hsq : frobeniusNorm F p ^ 2 ≤ (Real.sqrt 2 * lambdaPlus F p) ^ 2 := by
    rw [frobeniusNorm_sq_eq_two_mul_traceHalf, mul_pow, Real.sq_sqrt (by positivity),
      lambdaPlus_sq]
    nlinarith [Real.sqrt_nonneg (stretchingPhi F p ^ 2 + stretchingPsi F p ^ 2)]
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg F p),
    ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (lambdaPlus_nonneg F p))]
  exact Real.sqrt_le_sqrt hsq

/-- Integrability of `lambdaPlus F` on any bounded open domain `Ω` on which `‖fderiv ℝ F p‖` is
bounded. -/
theorem integrableOn_lambdaPlus_of_bounded (hF : ContDiffOn ℝ 1 F Ω)
    (hbdd : Bornology.IsBounded (Ω : Set ℝ²)) (hM : ∃ M : ℝ, ∀ p ∈ Ω, ‖fderiv ℝ F p‖ ≤ M) :
    IntegrableOn (lambdaPlus F) Ω := by
  rcases hM with ⟨M, hMp⟩
  refine IntegrableOn.of_bound hbdd.measure_lt_top (aestronglyMeasurable_lambdaPlus hF) M ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with p hp
  rw [Real.norm_of_nonneg (lambdaPlus_nonneg F p), lambdaPlus_eq_opNorm_fderiv]
  exact hMp p hp

/-- Convenience integrability lemma: if `F` is $C^1$ on all of `ℝ²` and `Ω` is bounded, then
`lambdaPlus F` is integrable on `Ω`. -/
theorem integrableOn_lambdaPlus_of_contDiff_of_isBounded (hF : ContDiff ℝ 1 F)
    (hbdd : Bornology.IsBounded (Ω : Set ℝ²)) : IntegrableOn (lambdaPlus F) Ω := by
  obtain ⟨r, hr⟩ := hbdd.subset_closedBall (0 : ℝ²)
  have hcont : ContinuousOn (lambdaPlus F) (Metric.closedBall (0 : ℝ²) r) :=
    (continuousOn_lambdaPlus (Ω := ⊤) hF.contDiffOn).mono (Set.subset_univ _)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ²) r).exists_bound_of_continuousOn hcont
  refine integrableOn_lambdaPlus_of_bounded hF.contDiffOn hbdd ⟨M, fun p hp ↦ ?_⟩
  rw [← lambdaPlus_eq_opNorm_fderiv, ← Real.norm_of_nonneg (lambdaPlus_nonneg F p)]
  exact hM p (hr hp)

end IntegrabilityBridge

section OptimizationTheorems
variable {Ω : Opens ℝ²} {F : ℝ² → ℝ²}

/-- `maxStretchingValueENNReal Ω F` splits over `remainingSet Ω F` and `isotropicSet Ω F`. -/
private lemma maxStretchingValueENNReal_eq_add (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    maxStretchingValueENNReal Ω F =
      (∫⁻ p in remainingSet Ω F, ENNReal.ofReal (lambdaPlus F p)) +
        (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (lambdaPlus F p)) := by
  rw [maxStretchingValueENNReal_def, ← remainingSet_union_isotropicSet Ω F,
    lintegral_union (measurableSet_isotropicSet Ω F) (disjoint_remainingSet_isotropicSet Ω F)]

/-- `minStretchingValueENNReal Ω F` splits over `remainingSet Ω F` and `isotropicSet Ω F`. -/
private lemma minStretchingValueENNReal_eq_add (Ω : Opens ℝ²) (F : ℝ² → ℝ²) :
    minStretchingValueENNReal Ω F =
      (∫⁻ p in remainingSet Ω F, ENNReal.ofReal (lambdaMinus F p)) +
        (∫⁻ p in isotropicSet Ω F, ENNReal.ofReal (lambdaMinus F p)) := by
  rw [minStretchingValueENNReal_def, ← remainingSet_union_isotropicSet Ω F,
    lintegral_union (measurableSet_isotropicSet Ω F) (disjoint_remainingSet_isotropicSet Ω F)]

/-- **Theorem 1 (``), upper bound in `ℝ≥0∞`**: every restricted foliation `f`
satisfies `globalStretchingENNReal Ω F f ≤ maxStretchingValueENNReal Ω F`. -/
theorem globalStretchingENNReal_le_maxStretchingValueENNReal (f : RestrictedFoliation Ω F) :
    globalStretchingENNReal Ω F f ≤ maxStretchingValueENNReal Ω F := by
  rw [globalStretchingENNReal_def, maxStretchingValueENNReal_eq_add]
  refine add_le_add ?_ ?_
  · refine setLIntegral_mono' (measurableSet_remainingSet Ω F) fun p _ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).2
  · refine setLIntegral_mono' (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    rw [localStretching_eq_lambdaPlus_of_mem_isotropicSet hp 0]

/-- **Theorem 1 (``), attainment in `ℝ≥0∞`**: `maxRestrictedFoliation` attains
`maxStretchingValueENNReal Ω F`. -/
theorem globalStretchingENNReal_maxRestrictedFoliation (hF : ContDiffOn ℝ 2 F Ω) :
    globalStretchingENNReal Ω F (maxRestrictedFoliation Ω F hF) =
      maxStretchingValueENNReal Ω F := by
  rw [globalStretchingENNReal_def, maxStretchingValueENNReal_eq_add]
  congr 1
  · refine setLIntegral_congr_fun (measurableSet_remainingSet Ω F) fun p hp ↦ ?_
    rw [maxRestrictedFoliation_thetaField_of_mem hF hp, localStretching_thetaPlus hp]
  · refine setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    rw [localStretching_eq_lambdaPlus_of_mem_isotropicSet hp 0]

/-- **Theorem 2 (``), lower bound in `ℝ≥0∞`**: every restricted foliation `f`
satisfies `minStretchingValueENNReal Ω F ≤ globalStretchingENNReal Ω F f`. -/
theorem minStretchingValueENNReal_le_globalStretchingENNReal (f : RestrictedFoliation Ω F) :
    minStretchingValueENNReal Ω F ≤ globalStretchingENNReal Ω F f := by
  rw [minStretchingValueENNReal_eq_add, globalStretchingENNReal_def]
  refine add_le_add ?_ ?_
  · refine setLIntegral_mono' (measurableSet_remainingSet Ω F) fun p _ ↦ ENNReal.ofReal_le_ofReal ?_
    exact (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).1
  · refine setLIntegral_mono' (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    rw [localStretching_eq_lambdaMinus_of_mem_isotropicSet hp 0]

/-- **Theorem 2 (``), attainment in `ℝ≥0∞`**: `minRestrictedFoliation` attains
`minStretchingValueENNReal Ω F`. -/
theorem globalStretchingENNReal_minRestrictedFoliation (hF : ContDiffOn ℝ 2 F Ω) :
    globalStretchingENNReal Ω F (minRestrictedFoliation Ω F hF) =
      minStretchingValueENNReal Ω F := by
  rw [globalStretchingENNReal_def, minStretchingValueENNReal_eq_add]
  congr 1
  · refine setLIntegral_congr_fun (measurableSet_remainingSet Ω F) fun p hp ↦ ?_
    rw [minRestrictedFoliation_thetaField_of_mem hF hp, localStretching_thetaMinus hp]
  · refine setLIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    rw [localStretching_eq_lambdaMinus_of_mem_isotropicSet hp 0]

private lemma maxStretchingValue_eq_add (hint : IntegrableOn (lambdaPlus F) Ω) :
    maxStretchingValue Ω F =
      (∫ p in remainingSet Ω F, lambdaPlus F p) +
        (∫ p in isotropicSet Ω F, lambdaPlus F p) := by
  rw [maxStretchingValue_def, ← remainingSet_union_isotropicSet Ω F,
    setIntegral_union (disjoint_remainingSet_isotropicSet Ω F) (measurableSet_isotropicSet Ω F)
      (hint.mono_set (remainingSet_subset Ω F)) (hint.mono_set (isotropicSet_subset Ω F))]

private lemma minStretchingValue_eq_add (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) :
    minStretchingValue Ω F =
      (∫ p in remainingSet Ω F, lambdaMinus F p) +
        (∫ p in isotropicSet Ω F, lambdaMinus F p) := by
  have hint_m := integrableOn_lambdaMinus hF hint
  rw [minStretchingValue_def, ← remainingSet_union_isotropicSet Ω F,
    setIntegral_union (disjoint_remainingSet_isotropicSet Ω F) (measurableSet_isotropicSet Ω F)
      (hint_m.mono_set (remainingSet_subset Ω F)) (hint_m.mono_set (isotropicSet_subset Ω F))]

/-- **Theorem 1 (``), upper bound in `ℝ`**: for any restricted foliation `f`,
$\Sigma_f \le \Sigma^+$. -/
theorem globalStretching_le_maxStretchingValue (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F) :
    globalStretching Ω F f ≤ maxStretchingValue Ω F := by
  rw [globalStretching_def, maxStretchingValue_eq_add hint]
  refine add_le_add ?_ ?_
  · refine setIntegral_mono_on (integrableOn_localStretching_thetaField hF hint f)
      (hint.mono_set (remainingSet_subset Ω F)) (measurableSet_remainingSet Ω F) fun p _ ↦ ?_
    exact (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).2
  · refine le_of_eq (setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_)
    exact localStretching_eq_lambdaPlus_of_mem_isotropicSet hp 0

/-- **Theorem 1 (``), attainment in `ℝ`**: $\mathrm{SORF}_{\max}$ attains
`maxStretchingValue Ω F`. -/
theorem globalStretching_maxRestrictedFoliation (hF : ContDiffOn ℝ 2 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) :
    globalStretching Ω F (maxRestrictedFoliation Ω F hF) = maxStretchingValue Ω F := by
  rw [globalStretching_def, maxStretchingValue_eq_add hint]
  congr 1
  · refine setIntegral_congr_fun (measurableSet_remainingSet Ω F) fun p hp ↦ ?_
    rw [maxRestrictedFoliation_thetaField_of_mem hF hp, localStretching_thetaPlus hp]
  · refine setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    exact localStretching_eq_lambdaPlus_of_mem_isotropicSet hp 0

/-- **Theorem 2 (``), lower bound in `ℝ`**: for any restricted foliation `f`,
$\Sigma^- \le \Sigma_f$. -/
theorem minStretchingValue_le_globalStretching (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F) :
    minStretchingValue Ω F ≤ globalStretching Ω F f := by
  rw [minStretchingValue_eq_add hF hint, globalStretching_def]
  refine add_le_add ?_ ?_
  · refine setIntegral_mono_on
      ((integrableOn_lambdaMinus hF hint).mono_set (remainingSet_subset Ω F))
      (integrableOn_localStretching_thetaField hF hint f) (measurableSet_remainingSet Ω F)
      fun p _ ↦ ?_
    exact (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).1
  · refine le_of_eq (setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_)
    exact (localStretching_eq_lambdaMinus_of_mem_isotropicSet hp 0).symm

/-- **Theorem 2 (``), attainment in `ℝ`**: $\mathrm{SORF}_{\min}$ attains
`minStretchingValue Ω F`. -/
theorem globalStretching_minRestrictedFoliation (hF : ContDiffOn ℝ 2 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) :
    globalStretching Ω F (minRestrictedFoliation Ω F hF) = minStretchingValue Ω F := by
  rw [globalStretching_def, minStretchingValue_eq_add (hF.of_le one_le_two) hint]
  congr 1
  · refine setIntegral_congr_fun (measurableSet_remainingSet Ω F) fun p hp ↦ ?_
    rw [minRestrictedFoliation_thetaField_of_mem hF hp, localStretching_thetaMinus hp]
  · refine setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun p hp ↦ ?_
    exact localStretching_eq_lambdaMinus_of_mem_isotropicSet hp 0

private lemma setIntegral_pos_of_continuousOn_of_exists_pos {U : Set ℝ²} (hU : IsOpen U)
    {g : ℝ² → ℝ} (hg_cont : ContinuousOn g U) (hg_int : IntegrableOn g U)
    (hg_nonneg : ∀ q ∈ U, 0 ≤ g q) {p : ℝ²} (hp : p ∈ U) (hp_pos : 0 < g p) :
    0 < ∫ q in U, g q := by
  have hg_at : ContinuousAt g p := (hg_cont.continuousWithinAt hp).continuousAt (hU.mem_nhds hp)
  have hnhds : U ∩ g ⁻¹' Set.Ioi 0 ∈ 𝓝 p :=
    Filter.inter_mem (hU.mem_nhds hp) (hg_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hp_pos))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  set B := Metric.ball p r
  have hBU : B ⊆ U := fun q hq ↦ (hr_sub hq).1
  have hBg : ∀ q ∈ B, 0 < g q := fun q hq ↦ (hr_sub hq).2
  have hsplit : U = B ∪ (U \ B) := (Set.union_sdiff_cancel hBU).symm
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint B (U \ B) := disjoint_sdiff_self_right
  have hint_B : IntegrableOn g B := hg_int.mono_set hBU
  have hint_rest : IntegrableOn g (U \ B) := hg_int.mono_set Set.sdiff_subset
  have hB_pos : 0 < ∫ q in B, g q := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hB_meas fun q hq ↦ (hBg q hq).le) hint_B).mpr ?_
    have hsupp : Function.support g ∩ B = B := by
      ext q; exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hBg q h).ne', h⟩⟩
    rw [hsupp]
    exact Metric.measure_ball_pos volume p hr_pos
  have hrest_nonneg : 0 ≤ ∫ q in U \ B, g q :=
    setIntegral_nonneg (hU.measurableSet.diff hB_meas) fun q hq ↦ hg_nonneg q hq.1
  calc 0 < (∫ q in B, g q) + (∫ q in U \ B, g q) := by linarith
    _ = ∫ q in U, g q := by
          conv_rhs => rw [hsplit]
          exact (setIntegral_union hdisj (hU.measurableSet.diff hB_meas) hint_B hint_rest).symm

/-- **Appendix C Uniqueness (``)**: if `globalStretching Ω F f` equals
`maxStretchingValue Ω F`, then `f.thetaField` agrees pointwise with `thetaPlus F` on every point of
`remainingSet Ω F`. -/
theorem unique_max_theta_of_globalStretching_eq (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F)
    (heq : globalStretching Ω F f = maxStretchingValue Ω F) :
    ∀ p ∈ remainingSet Ω F, f.thetaField p = thetaPlus F p := by
  intro p hp
  by_contra hne
  have hdir : EuclideanGeometry.unitDir (2 * f.thetaField p) ≠
      EuclideanGeometry.unitDir (2 * thetaPlus F p) := fun hd ↦
    hne (eq_of_unitDir_two_mul_eq (f.thetaField_mem_Ico p) (thetaPlus_mem_Ico F p) hd)
  have hlt : localStretching F p (f.thetaField p) < lambdaPlus F p := lt_of_le_of_ne
    (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).2
    ((localStretching_eq_lambdaPlus_iff hp (f.thetaField p)).not.mpr hdir)
  set g : ℝ² → ℝ := fun q ↦ lambdaPlus F q - localStretching F q (f.thetaField q)
  have hg_cont : ContinuousOn g (remainingSet Ω F) :=
    ((continuousOn_lambdaPlus hF).mono (remainingSet_subset Ω F)).sub
      (continuousOn_localStretching_thetaField hF f)
  have hg_int : IntegrableOn g (remainingSet Ω F) :=
    (hint.mono_set (remainingSet_subset Ω F)).sub
      (integrableOn_localStretching_thetaField hF hint f)
  have hpos : 0 < ∫ q in remainingSet Ω F, g q :=
    setIntegral_pos_of_continuousOn_of_exists_pos (isOpen_remainingSet Ω F hF) hg_cont hg_int
      (fun q _ ↦ sub_nonneg.mpr
        (lambdaMinus_le_localStretching_le_lambdaPlus F q (f.thetaField q)).2)
      hp (sub_pos.mpr hlt)
  have hiso : (∫ q in isotropicSet Ω F, lambdaPlus F q) =
      ∫ q in isotropicSet Ω F, localStretching F q 0 :=
    setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun q hq ↦
      (localStretching_eq_lambdaPlus_of_mem_isotropicSet hq 0).symm
  have hdiff : ∫ q in remainingSet Ω F, g q =
      maxStretchingValue Ω F - globalStretching Ω F f := by
    rw [integral_sub (hint.mono_set (remainingSet_subset Ω F))
      (integrableOn_localStretching_thetaField hF hint f),
      maxStretchingValue_eq_add hint, globalStretching_def, hiso]
    ring
  linarith [heq, hpos, hdiff]

/-- **Theorem 1 (``), full foliation uniqueness**: if
`globalStretching Ω F f` equals `maxStretchingValue Ω F`, then `f` equals
`maxRestrictedFoliation Ω F hF` (both its angle field and all of its leaves). -/
theorem unique_maxRestrictedFoliation_of_globalStretching_eq (hF : ContDiffOn ℝ 2 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F)
    (heq : globalStretching Ω F f = maxStretchingValue Ω F) :
    f = maxRestrictedFoliation Ω F hF :=
  RestrictedFoliation.ext_thetaField fun p hp ↦
    (unique_max_theta_of_globalStretching_eq (hF.of_le one_le_two) hint f heq p hp).trans
      (maxRestrictedFoliation_thetaField_of_mem hF hp).symm

/-- **Appendix C Uniqueness (``)**: if `globalStretching Ω F f` equals
`minStretchingValue Ω F`, then `f.thetaField` agrees pointwise with `thetaMinus F` on every point
of `remainingSet Ω F`. -/
theorem unique_min_theta_of_globalStretching_eq (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F)
    (heq : globalStretching Ω F f = minStretchingValue Ω F) :
    ∀ p ∈ remainingSet Ω F, f.thetaField p = thetaMinus F p := by
  intro p hp
  by_contra hne
  have hdir : EuclideanGeometry.unitDir (2 * f.thetaField p) ≠
      EuclideanGeometry.unitDir (2 * thetaMinus F p) := fun hd ↦
    hne (eq_of_unitDir_two_mul_eq (f.thetaField_mem_Ico p) (thetaMinus_mem_Ico F p) hd)
  have hlt : lambdaMinus F p < localStretching F p (f.thetaField p) := lt_of_le_of_ne
    (lambdaMinus_le_localStretching_le_lambdaPlus F p (f.thetaField p)).1
    (Ne.symm ((localStretching_eq_lambdaMinus_iff hp (f.thetaField p)).not.mpr hdir))
  set g : ℝ² → ℝ := fun q ↦ localStretching F q (f.thetaField q) - lambdaMinus F q
  have hg_cont : ContinuousOn g (remainingSet Ω F) :=
    (continuousOn_localStretching_thetaField hF f).sub
      ((continuousOn_lambdaMinus hF).mono (remainingSet_subset Ω F))
  have hg_int : IntegrableOn g (remainingSet Ω F) :=
    (integrableOn_localStretching_thetaField hF hint f).sub
      ((integrableOn_lambdaMinus hF hint).mono_set (remainingSet_subset Ω F))
  have hpos : 0 < ∫ q in remainingSet Ω F, g q :=
    setIntegral_pos_of_continuousOn_of_exists_pos (isOpen_remainingSet Ω F hF) hg_cont hg_int
      (fun q _ ↦ sub_nonneg.mpr
        (lambdaMinus_le_localStretching_le_lambdaPlus F q (f.thetaField q)).1)
      hp (sub_pos.mpr hlt)
  have hiso : (∫ q in isotropicSet Ω F, lambdaMinus F q) =
      ∫ q in isotropicSet Ω F, localStretching F q 0 :=
    setIntegral_congr_fun (measurableSet_isotropicSet Ω F) fun q hq ↦
      (localStretching_eq_lambdaMinus_of_mem_isotropicSet hq 0).symm
  have hdiff : ∫ q in remainingSet Ω F, g q =
      globalStretching Ω F f - minStretchingValue Ω F := by
    rw [integral_sub (integrableOn_localStretching_thetaField hF hint f)
      ((integrableOn_lambdaMinus hF hint).mono_set (remainingSet_subset Ω F)),
      globalStretching_def, minStretchingValue_eq_add hF hint, hiso]
    ring
  linarith [heq, hpos, hdiff]

/-- **Theorem 2 (``), full foliation uniqueness**: if
`globalStretching Ω F f` equals `minStretchingValue Ω F`, then `f` equals
`minRestrictedFoliation Ω F hF` (both its angle field and all of its leaves). -/
theorem unique_minRestrictedFoliation_of_globalStretching_eq (hF : ContDiffOn ℝ 2 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (f : RestrictedFoliation Ω F)
    (heq : globalStretching Ω F f = minStretchingValue Ω F) :
    f = minRestrictedFoliation Ω F hF :=
  RestrictedFoliation.ext_thetaField fun p hp ↦
    (unique_min_theta_of_globalStretching_eq (hF.of_le one_le_two) hint f heq p hp).trans
      (minRestrictedFoliation_thetaField_of_mem hF hp).symm

/-- Strict gap `minStretchingValue Ω F < maxStretchingValue Ω F` whenever `remainingSet Ω F` is
nonempty. -/
theorem minStretchingValue_lt_maxStretchingValue (hF : ContDiffOn ℝ 1 F Ω)
    (hint : IntegrableOn (lambdaPlus F) Ω) (hne : (remainingSet Ω F).Nonempty) :
    minStretchingValue Ω F < maxStretchingValue Ω F := by
  obtain ⟨p, hp⟩ := hne
  have hpos : 0 < ∫ q in Ω, (lambdaPlus F q - lambdaMinus F q) :=
    setIntegral_pos_of_continuousOn_of_exists_pos Ω.isOpen
      ((continuousOn_lambdaPlus hF).sub (continuousOn_lambdaMinus hF))
      (hint.sub (integrableOn_lambdaMinus hF hint))
      (fun q _ ↦ sub_nonneg.mpr (lambdaMinus_le_lambdaPlus F q))
      (remainingSet_subset Ω F hp)
      (sub_pos.mpr (lambdaMinus_lt_lambdaPlus_of_mem_remainingSet hp))
  rw [integral_sub hint (integrableOn_lambdaMinus hF hint)] at hpos
  rw [minStretchingValue_def, maxStretchingValue_def]
  linarith

end OptimizationTheorems

section SpectralLeavesAndNonVacuity

/-- Remark (``)(d): along any regular curve tangent to `maxRestrictedFoliation`,
the velocity vector `deriv γ t` is an eigenvector of `cauchyGreen F (γ t)` with eigenvalue
`lambdaPlus F (γ t) ^ 2`. -/
theorem cauchyGreen_eigenvec_along_maxLeaf_curve {Ω : Opens ℝ²} {F : ℝ² → ℝ²}
    (hF : ContDiffOn ℝ 2 F Ω) {γ : ℝ → ℝ²} {t : ℝ} (ht : γ t ∈ remainingSet Ω F)
    (hd : deriv γ t ≠ 0)
    (hla : lineAngle (deriv γ t) = (maxRestrictedFoliation Ω F hF).thetaField (γ t)) :
    cauchyGreen F (γ t) (deriv γ t) = (lambdaPlus F (γ t) ^ 2) • deriv γ t := by
  rw [maxRestrictedFoliation_thetaField_of_mem hF ht] at hla
  have hv := eq_inner_smul_unitDir_of_lineAngle_eq hd (thetaPlus_mem_Ico F (γ t)) hla
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_smul, cauchyGreen_eigenvecPlus ht, smul_comm]

/-- Remark (``)(f): along any regular curve tangent to `minRestrictedFoliation`,
the velocity vector `deriv γ t` is an eigenvector of `cauchyGreen F (γ t)` with eigenvalue
`lambdaMinus F (γ t) ^ 2`. -/
theorem cauchyGreen_eigenvec_along_minLeaf_curve {Ω : Opens ℝ²} {F : ℝ² → ℝ²}
    (hF : ContDiffOn ℝ 2 F Ω) {γ : ℝ → ℝ²} {t : ℝ} (ht : γ t ∈ remainingSet Ω F)
    (hd : deriv γ t ≠ 0)
    (hla : lineAngle (deriv γ t) = (minRestrictedFoliation Ω F hF).thetaField (γ t)) :
    cauchyGreen F (γ t) (deriv γ t) = (lambdaMinus F (γ t) ^ 2) • deriv γ t := by
  rw [minRestrictedFoliation_thetaField_of_mem hF ht] at hla
  have hv := eq_inner_smul_unitDir_of_lineAngle_eq hd (thetaMinus_mem_Ico F (γ t)) hla
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_smul, cauchyGreen_eigenvecMinus ht, smul_comm]

/-- **Corollary 1 (``)**: if a leaf of `maxRestrictedFoliation` and a
leaf of `minRestrictedFoliation` intersect at `p`, there exist $C^1$ regular curves inside those
leaves passing through `p` that meet orthogonally at `p`. -/
theorem orthogonal_max_min_leaves {Ω : Opens ℝ²} {F : ℝ² → ℝ²} (hF : ContDiffOn ℝ 2 F Ω)
    {p₀ q₀ p : ℝ²} (hp₀ : p₀ ∈ remainingSet Ω F) (hq₀ : q₀ ∈ remainingSet Ω F)
    (hp : p ∈ (maxRestrictedFoliation Ω F hF).leafOf p₀ ∩
      (minRestrictedFoliation Ω F hF).leafOf q₀) :
    ∃ (ε₁ ε₂ : ℝ) (γ₁ γ₂ : ℝ → ℝ²), 0 < ε₁ ∧ 0 < ε₂ ∧ γ₁ 0 = p ∧ γ₂ 0 = p ∧
      ContDiffOn ℝ 1 γ₁ (Set.Ioo (-ε₁) ε₁) ∧ ContDiffOn ℝ 1 γ₂ (Set.Ioo (-ε₂) ε₂) ∧
      (∀ t ∈ Set.Ioo (-ε₁) ε₁, γ₁ t ∈ (maxRestrictedFoliation Ω F hF).leafOf p₀) ∧
      (∀ t ∈ Set.Ioo (-ε₂) ε₂, γ₂ t ∈ (minRestrictedFoliation Ω F hF).leafOf q₀) ∧
      deriv γ₁ 0 ≠ 0 ∧ deriv γ₂ 0 ≠ 0 ∧ ⟪deriv γ₁ 0, deriv γ₂ 0⟫_ℝ = 0 := by
  have hp_rem : p ∈ remainingSet Ω F :=
    (maxRestrictedFoliation Ω F hF).leafOf_subset hp₀ hp.1
  obtain ⟨ε₁, γ₁, hε₁, hγ₁0, hγ₁c, hγ₁⟩ :=
    (maxRestrictedFoliation Ω F hF).exists_leaf_curve hp_rem
  obtain ⟨ε₂, γ₂, hε₂, hγ₂0, hγ₂c, hγ₂⟩ :=
    (minRestrictedFoliation Ω F hF).exists_leaf_curve hp_rem
  have h0₁ : (0 : ℝ) ∈ Set.Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁⟩
  have h0₂ : (0 : ℝ) ∈ Set.Ioo (-ε₂) ε₂ := ⟨by linarith, hε₂⟩
  have hleaf₁ : (maxRestrictedFoliation Ω F hF).leafOf p =
      (maxRestrictedFoliation Ω F hF).leafOf p₀ :=
    (maxRestrictedFoliation Ω F hF).leafOf_eq_of_mem hp₀ hp.1
  have hleaf₂ : (minRestrictedFoliation Ω F hF).leafOf p =
      (minRestrictedFoliation Ω F hF).leafOf q₀ :=
    (minRestrictedFoliation Ω F hF).leafOf_eq_of_mem hq₀ hp.2
  refine ⟨ε₁, ε₂, γ₁, γ₂, hε₁, hε₂, hγ₁0, hγ₂0, hγ₁c, hγ₂c,
    fun t ht ↦ hleaf₁ ▸ (hγ₁ t ht).1, fun t ht ↦ hleaf₂ ▸ (hγ₂ t ht).1,
    (hγ₁ 0 h0₁).2.1, (hγ₂ 0 h0₂).2.1, ?_⟩
  exact orthogonal_max_min_curves hF hp_rem hγ₁0 hγ₂0 (hγ₁ 0 h0₁).2.1 (hγ₂ 0 h0₂).2.1
    (hγ₁ 0 h0₁).2.2 (hγ₂ 0 h0₂).2.2

/-- Joint non-vacuity of the global stretching optimization hypotheses and strict gap
$\Sigma^- < \Sigma^+$ for `rightHandedModelMap` on `unitSquareOpens`. -/
theorem globalOptimization_nonvacuous_rightHandedModelMap :
    ∃ hF : ContDiffOn ℝ 2 rightHandedModelMap unitSquareOpens,
      IntegrableOn (lambdaPlus rightHandedModelMap) unitSquareOpens ∧
        (remainingSet unitSquareOpens rightHandedModelMap).Nonempty ∧
        globalStretching unitSquareOpens rightHandedModelMap
          (maxRestrictedFoliation unitSquareOpens rightHandedModelMap hF) =
            maxStretchingValue unitSquareOpens rightHandedModelMap ∧
        globalStretching unitSquareOpens rightHandedModelMap
          (minRestrictedFoliation unitSquareOpens rightHandedModelMap hF) =
            minStretchingValue unitSquareOpens rightHandedModelMap ∧
        minStretchingValue unitSquareOpens rightHandedModelMap <
          maxStretchingValue unitSquareOpens rightHandedModelMap := by
  have hF : ContDiffOn ℝ 2 rightHandedModelMap unitSquareOpens :=
    contDiff_rightHandedModelMap.contDiffOn
  have hbdd : Bornology.IsBounded (unitSquareOpens : Set ℝ²) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : ℝ²) |>.mpr ⟨2, fun p hp ↦ ?_⟩
    rcases (mem_unitSquareOpens_iff p).mp hp with ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 < 2 ^ 2 := by
      rw [norm_sq_fin_two]
      nlinarith
    nlinarith [norm_nonneg p]
  have hint : IntegrableOn (lambdaPlus rightHandedModelMap) unitSquareOpens :=
    integrableOn_lambdaPlus_of_contDiff_of_isBounded
      (contDiff_rightHandedModelMap.of_le one_le_two) hbdd
  have hne : (remainingSet unitSquareOpens rightHandedModelMap).Nonempty := by
    refine ⟨EuclideanGeometry.planarPoint (1 / 2) (1 / 2), ?_⟩
    rw [mem_remainingSet_iff, mem_unitSquareOpens_iff, stretchingPsi_rightHandedModelMap]
    simp only [EuclideanGeometry.planarPoint_apply_zero, EuclideanGeometry.planarPoint_apply_one,
      Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num⟩, Or.inr (by norm_num)⟩
  exact ⟨hF, hint, hne, globalStretching_maxRestrictedFoliation hF hint,
    globalStretching_minRestrictedFoliation hF hint,
    minStretchingValue_lt_maxStretchingValue (hF.of_le one_le_two) hint hne⟩

end SpectralLeavesAndNonVacuity

end GlobalStretchingAndOptimization

end Papers.arxiv_2101_10387

end
