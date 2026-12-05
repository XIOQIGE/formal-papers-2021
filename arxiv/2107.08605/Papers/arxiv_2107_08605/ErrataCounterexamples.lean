module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Zwierzyński, "The Singular Evolutoids
   Set and the Extended Evolutoids Front", arXiv:2107.08605, https://arxiv.org/abs/2107.08605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08605.Evolutoids
public import Papers.arxiv_2107_08605.SingularEvolutoidsSet
public import Papers.arxiv_2107_08605.ExtendedFront
public import Papers.arxiv_2107_08605.GaussBonnetIdentity
public import Papers.arxiv_2107_08605.WhitneyDensity

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Errata Counterexamples and Non-Circular Generic Oval Witnesses

This module proves under standard Lean axioms:

1. A concrete non-circular generic $1$-hedgehog `witnessOvalSupport`
   ($p(\theta) = 5 + \frac{1}{10}\cos(2\theta)$), verifying `IsGenericHedgehog 2`, non-circularity,
   four distinct ordinary cusps of its singular evolutoids set in $[0, 2\pi)$, its smooth closed
   curve lift `witnessOvalClosedCurve` satisfying both `HasGenericAlphaEvolutoid (Real.pi / 4)` and
   `HasGenericSES`, and joint non-vacuity instantiations of the main theorems from Sections 2–4.
2. **Disproof 1** (`errata_lemma_4_4_literal_eq_4_7_false`,
   `errata_lemma_4_4_literal_eq_4_8_false`): the literal formulas in Lemma 4.4 eqs. (4.7) and (4.8)
   fail on `witnessOvalSupport` at $\theta = 0$ (an $A_2$-point of a generic $1$-hedgehog).
3. **Disproof 2** (`errata_corollary_4_7_literal_neg_two_false`): the literal $-2$ sign on the
   right-hand side of Corollary 4.7 fails on `witnessOvalSupport`.
4. **Disproof 3** (`errata_thm_3_2_i_flat_undulation_unbounded`): an explicit $C^\infty$ unit-speed
   nowhere-locally-linear planar curve `flatUndulationCurve` with an infinite-order flat undulation
   point at $s = 0$ whose singular evolutoids set parameterization `sesParam` is unbounded in every
   punctured neighborhood of $0$, refuting Theorem 3.2(i) without finite-order curvature vanishing.
5. **Disproof 4** (`errata_eq_3_2_literal_denom_false`): the literal denominator
   $4 + 81 t^2 + 324 t^2$ in proof eq. (3.2) of Theorem 3.2(iii) fails for `cuspModel` at $t = 2$.
-/

public section

open Filter Topology MeasureTheory Set Polynomial
open scoped ContDiff Manifold Real InnerProductSpace EuclideanSpace

namespace Papers.arxiv_2107_08605

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  contDiff_infty.mpr fun n ↦ by
    have h := hf.of_le (by simp : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv] at h; exact h.2.2

/-! ### Section 1: Concrete Non-Circular Generic Oval Witness and Joint Non-Vacuity -/

section GenericOvalWitness

/-- Support function $p(\theta) = 5 + \frac{1}{10}\cos(2\theta)$ of a non-circular generic
$1$-hedgehog (oval). -/
noncomputable def witnessOvalSupport (θ : ℝ) : ℝ :=
  5 + (1 / 10 : ℝ) * Real.cos (2 * θ)

/-- Definitional unfolding of `witnessOvalSupport`. -/
theorem witnessOvalSupport_def (θ : ℝ) :
    witnessOvalSupport θ = 5 + (1 / 10 : ℝ) * Real.cos (2 * θ) := by rfl

private lemma hasDerivAt_cos_two (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-2 * Real.sin (2 * θ)) θ :=
  ((Real.hasDerivAt_cos (2 * θ)).comp θ
    (by simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ))).congr_deriv (by ring)

private lemma hasDerivAt_sin_two (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (2 * Real.cos (2 * θ)) θ :=
  ((Real.hasDerivAt_sin (2 * θ)).comp θ
    (by simpa using (hasDerivAt_id' θ).const_mul (2 : ℝ))).congr_deriv (by ring)

private lemma contDiff_witnessOvalSupport : ContDiff ℝ ∞ witnessOvalSupport := by
  rw [show witnessOvalSupport = fun θ ↦ (5 : ℝ) + (1 / 10 : ℝ) * Real.cos (2 * θ)
    from funext witnessOvalSupport_def]
  exact contDiff_const.add
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)))

private lemma hasDerivAt_witnessOvalSupport (θ : ℝ) :
    HasDerivAt witnessOvalSupport (-(1 / 5 : ℝ) * Real.sin (2 * θ)) θ := by
  rw [show witnessOvalSupport = fun t ↦ (5 : ℝ) + (1 / 10 : ℝ) * Real.cos (2 * t)
    from funext witnessOvalSupport_def]
  exact ((hasDerivAt_const θ (5 : ℝ)).fun_add
    ((hasDerivAt_cos_two θ).const_mul (1 / 10 : ℝ))).congr_deriv (by ring)

private lemma deriv_witnessOvalSupport (θ : ℝ) :
    deriv witnessOvalSupport θ = -(1 / 5 : ℝ) * Real.sin (2 * θ) :=
  (hasDerivAt_witnessOvalSupport θ).deriv

private lemma hasDerivAt_deriv_witnessOvalSupport (θ : ℝ) :
    HasDerivAt (deriv witnessOvalSupport) (-(2 / 5 : ℝ) * Real.cos (2 * θ)) θ := by
  rw [show deriv witnessOvalSupport = fun t ↦ -(1 / 5 : ℝ) * Real.sin (2 * t)
    from funext deriv_witnessOvalSupport]
  exact ((hasDerivAt_sin_two θ).const_mul (-(1 / 5 : ℝ))).congr_deriv (by ring)

/-- Exact radius of curvature $\rho(\theta) = 5 - \frac{3}{10}\cos(2\theta)$ of
`witnessOvalSupport`. -/
theorem hedgehogRadius_witnessOvalSupport (θ : ℝ) :
    hedgehogRadius witnessOvalSupport θ = 5 - (3 / 10 : ℝ) * Real.cos (2 * θ) := by
  rw [hedgehogRadius_def, witnessOvalSupport_def,
    (hasDerivAt_deriv_witnessOvalSupport θ).deriv]; ring

private lemma hasDerivAt_rho (θ : ℝ) :
    HasDerivAt (hedgehogRadius witnessOvalSupport) ((3 / 5 : ℝ) * Real.sin (2 * θ)) θ := by
  rw [show hedgehogRadius witnessOvalSupport = fun t ↦ (5 : ℝ) - (3 / 10 : ℝ) * Real.cos (2 * t)
    from funext hedgehogRadius_witnessOvalSupport]
  exact ((hasDerivAt_const θ (5 : ℝ)).fun_sub
    ((hasDerivAt_cos_two θ).const_mul (3 / 10 : ℝ))).congr_deriv (by ring)

private lemma deriv_rho (θ : ℝ) :
    deriv (hedgehogRadius witnessOvalSupport) θ = (3 / 5 : ℝ) * Real.sin (2 * θ) :=
  (hasDerivAt_rho θ).deriv

private lemma hasDerivAt_deriv_rho (θ : ℝ) :
    HasDerivAt (deriv (hedgehogRadius witnessOvalSupport)) ((6 / 5 : ℝ) * Real.cos (2 * θ)) θ := by
  rw [show deriv (hedgehogRadius witnessOvalSupport) = fun t ↦ (3 / 5 : ℝ) * Real.sin (2 * t)
    from funext deriv_rho]
  exact ((hasDerivAt_sin_two θ).const_mul (3 / 5 : ℝ)).congr_deriv (by ring)

private lemma deriv2_rho (θ : ℝ) :
    deriv (deriv (hedgehogRadius witnessOvalSupport)) θ = (6 / 5 : ℝ) * Real.cos (2 * θ) :=
  (hasDerivAt_deriv_rho θ).deriv

private lemma iteratedDeriv3_rho (θ : ℝ) :
    iteratedDeriv 3 (hedgehogRadius witnessOvalSupport) θ = -(12 / 5 : ℝ) * Real.sin (2 * θ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (deriv (hedgehogRadius witnessOvalSupport)) =
      fun t ↦ (6 / 5 : ℝ) * Real.cos (2 * t) from funext deriv2_rho]
  exact (((hasDerivAt_cos_two θ).const_mul (6 / 5 : ℝ)).congr_deriv (by ring)).deriv

private lemma rho_ge (θ : ℝ) : (47 / 10 : ℝ) ≤ hedgehogRadius witnessOvalSupport θ := by
  rw [hedgehogRadius_witnessOvalSupport]; linarith [Real.cos_le_one (2 * θ)]

private lemma rho_pos (θ : ℝ) : 0 < hedgehogRadius witnessOvalSupport θ :=
  lt_of_lt_of_le (by norm_num) (rho_ge θ)

private lemma peak_expr_witness (θ : ℝ) :
    hedgehogRadius witnessOvalSupport θ * deriv (deriv (hedgehogRadius witnessOvalSupport)) θ -
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 = 6 * Real.cos (2 * θ) - 9 / 25 := by
  rw [hedgehogRadius_witnessOvalSupport, deriv_rho, deriv2_rho]
  nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]

private lemma peak_deriv_expr_witness (θ : ℝ) :
    hedgehogRadius witnessOvalSupport θ * iteratedDeriv 3 (hedgehogRadius witnessOvalSupport) θ -
      deriv (hedgehogRadius witnessOvalSupport) θ *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ = -12 * Real.sin (2 * θ) := by
  rw [hedgehogRadius_witnessOvalSupport, deriv_rho, deriv2_rho, iteratedDeriv3_rho]; ring

private lemma inflection_expr_pos_witness (θ : ℝ) :
    0 < hedgehogRadius witnessOvalSupport θ ^ 2 -
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 +
      2 * hedgehogRadius witnessOvalSupport θ *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ := by
  rw [hedgehogRadius_witnessOvalSupport, deriv_rho, deriv2_rho]
  nlinarith [Real.sin_sq_add_cos_sq (2 * θ), Real.cos_le_one (2 * θ),
    Real.neg_one_le_cos (2 * θ), sq_nonneg (Real.cos (2 * θ))]

/-- `witnessOvalSupport` is a smooth generic $1$-hedgehog (`IsGenericHedgehog 2`). -/
theorem isGenericHedgehog_witnessOvalSupport : IsGenericHedgehog 2 witnessOvalSupport := by
  rw [isGenericHedgehog_def, isKHedgehog_def]
  refine ⟨⟨by norm_num, contDiff_witnessOvalSupport, fun θ ↦ ?_⟩, ?_, ?_, ?_⟩
  · simp only [witnessOvalSupport_def, Nat.cast_ofNat]
    have hpow : (-1 : ℝ) ^ (2 : ℕ) = 1 := by norm_num
    rw [hpow, one_mul, show 2 * (θ + 2 * Real.pi) = 2 * θ + (2 : ℕ) * (2 * Real.pi)
      by push_cast; ring, Real.cos_add_nat_mul_two_pi]
  · intro θ h0; exact absurd h0 (rho_pos θ).ne'
  · intro θ; dsimp only; intro _ hpeak
    rw [hpeak, mul_zero, sub_zero, peak_deriv_expr_witness]
    have hcos : Real.cos (2 * θ) = 3 / 50 := by linarith [peak_expr_witness θ]
    have hsin_ne : Real.sin (2 * θ) ≠ 0 := fun h0 ↦ by
      have hsc := Real.sin_sq_add_cos_sq (2 * θ); rw [h0, hcos] at hsc; norm_num at hsc
    exact mul_ne_zero (rho_pos θ).ne' (mul_ne_zero (by norm_num) hsin_ne)
  · intro θ; dsimp only; intro _ hinf; exact absurd hinf (inflection_expr_pos_witness θ).ne'

/-- `witnessOvalSupport` is not the support function of any circle. -/
theorem not_isCircle_witnessOvalSupport :
    ¬ ∃ c a b : ℝ, ∀ θ : ℝ, witnessOvalSupport θ = c + a * Real.cos θ + b * Real.sin θ := by
  rintro ⟨c, a, b, h⟩
  have h0 := h 0; have hpi := h Real.pi
  have hpi2 := h (Real.pi / 2); have hnpi2 := h (-(Real.pi / 2))
  simp only [witnessOvalSupport_def, mul_zero, Real.cos_zero, Real.sin_zero,
    Real.cos_pi, Real.sin_pi, Real.cos_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_neg, Real.sin_neg, show 2 * (Real.pi / 2) = Real.pi by ring,
    show 2 * -(Real.pi / 2) = -Real.pi by ring] at h0 hpi hpi2 hnpi2
  linarith

private lemma hasDerivAt_toLp2 {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![a s, b s] : EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![a', b']) t := by
  have hfun : (fun s ↦ (WithLp.toLp 2 ![a s, b s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ a s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        b s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  have hval : (WithLp.toLp 2 ![a', b'] : EuclideanSpace ℝ (Fin 2)) =
      a' • EuclideanSpace.basisFun (Fin 2) ℝ 0 + b' • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun, hval]; exact (ha.smul_const _).fun_add (hb.smul_const _)

private lemma contDiff_toLp2 {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun s ↦ (WithLp.toLp 2 ![a s, b s] : EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun s ↦ (WithLp.toLp 2 ![a s, b s] : EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ a s • EuclideanSpace.basisFun (Fin 2) ℝ 0 +
        b s • EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
    ext s i; fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hfun]; exact (ha.smul contDiff_const).add (hb.smul contDiff_const)

private lemma inner_hedgehogTangent_normal (θ : ℝ) :
    inner ℝ (hedgehogTangent θ) (hedgehogNormal θ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, hedgehogTangent_zero_coord, hedgehogTangent_one_coord,
    hedgehogNormal_zero_coord, hedgehogNormal_one_coord]; ring

private lemma planarCross_hedgehogTangent_normal (θ : ℝ) :
    EuclideanGeometry.planarCross (hedgehogTangent θ) (hedgehogNormal θ) = 1 := by
  rw [EuclideanGeometry.planarCross_def, hedgehogTangent_zero_coord, hedgehogTangent_one_coord,
    hedgehogNormal_zero_coord, hedgehogNormal_one_coord]
  linarith [Real.sin_sq_add_cos_sq θ]

private lemma hedgehogTangent_add (α θ : ℝ) :
    hedgehogTangent (θ + α) =
      Real.cos α • hedgehogTangent θ + Real.sin α • hedgehogNormal θ := by
  ext i; fin_cases i
  · change hedgehogTangent (θ + α) 0 = _
    simp [hedgehogTangent_zero_coord, hedgehogNormal_zero_coord, Real.sin_add]; ring
  · change hedgehogTangent (θ + α) 1 = _
    simp [hedgehogTangent_one_coord, hedgehogNormal_one_coord, Real.cos_add]; ring

private lemma hedgehogTangent_sub_add (α θ : ℝ) :
    hedgehogTangent θ =
      Real.cos α • hedgehogTangent (θ + α) - Real.sin α • hedgehogNormal (θ + α) := by
  have h := hedgehogTangent_add (-α) (θ + α)
  simp only [Real.cos_neg, Real.sin_neg, neg_smul, ← sub_eq_add_neg, add_sub_cancel_right] at h
  exact h

private lemma hedgehogCurve_witness_contDiff :
    ContDiff ℝ ∞ (hedgehogCurve witnessOvalSupport) := by
  rw [show hedgehogCurve witnessOvalSupport = fun θ ↦ WithLp.toLp 2
      ![hedgehogCurve witnessOvalSupport θ 0, hedgehogCurve witnessOvalSupport θ 1]
    from funext fun θ ↦ by ext i; fin_cases i <;> rfl]
  have hp' : ContDiff ℝ ∞ (deriv witnessOvalSupport) := by
    rw [show deriv witnessOvalSupport = fun t ↦ -(1 / 5 : ℝ) * Real.sin (2 * t)
      from funext deriv_witnessOvalSupport]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  refine contDiff_toLp2 ?_ ?_
  · simp_rw [hedgehogCurve_zero_coord]
    exact (contDiff_witnessOvalSupport.mul Real.contDiff_cos).sub (hp'.mul Real.contDiff_sin)
  · simp_rw [hedgehogCurve_one_coord]
    exact (contDiff_witnessOvalSupport.mul Real.contDiff_sin).add (hp'.mul Real.contDiff_cos)

private lemma hasDerivAt_hedgehogCurve_witness (θ : ℝ) :
    HasDerivAt (hedgehogCurve witnessOvalSupport)
      (hedgehogRadius witnessOvalSupport θ • hedgehogTangent θ) θ :=
  hasDerivAt_hedgehogCurve (hasDerivAt_witnessOvalSupport θ).differentiableAt
    (hasDerivAt_deriv_witnessOvalSupport θ).differentiableAt

private lemma deriv_hedgehogCurve_witness (θ : ℝ) :
    deriv (hedgehogCurve witnessOvalSupport) θ =
      hedgehogRadius witnessOvalSupport θ • hedgehogTangent θ :=
  (hasDerivAt_hedgehogCurve_witness θ).deriv

private lemma iteratedDeriv2_hedgehogCurve_witness (θ : ℝ) :
    iteratedDeriv 2 (hedgehogCurve witnessOvalSupport) θ =
      deriv (hedgehogRadius witnessOvalSupport) θ • hedgehogTangent θ +
        hedgehogRadius witnessOvalSupport θ • hedgehogNormal θ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (hedgehogCurve witnessOvalSupport) =
      fun t ↦ hedgehogRadius witnessOvalSupport t • hedgehogTangent t
      from funext deriv_hedgehogCurve_witness]
  exact (((hasDerivAt_rho θ).fun_smul (hasDerivAt_hedgehogTangent θ)).congr_deriv
    (by rw [deriv_rho, add_comm])).deriv

private lemma iteratedDeriv3_hedgehogCurve_witness (θ : ℝ) :
    iteratedDeriv 3 (hedgehogCurve witnessOvalSupport) θ =
      (deriv (deriv (hedgehogRadius witnessOvalSupport)) θ -
          hedgehogRadius witnessOvalSupport θ) • hedgehogTangent θ +
        (2 * deriv (hedgehogRadius witnessOvalSupport) θ) • hedgehogNormal θ := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 (hedgehogCurve witnessOvalSupport) =
      fun t ↦ deriv (hedgehogRadius witnessOvalSupport) t • hedgehogTangent t +
        hedgehogRadius witnessOvalSupport t • hedgehogNormal t
      from funext iteratedDeriv2_hedgehogCurve_witness]
  have hd := ((hasDerivAt_deriv_rho θ).fun_smul (hasDerivAt_hedgehogTangent θ)).fun_add
    ((hasDerivAt_rho θ).fun_smul (hasDerivAt_hedgehogNormal θ))
  rw [hd.deriv]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply,
    PiLp.neg_apply, smul_eq_mul, deriv_rho, deriv2_rho]; ring

private lemma sesParamRational_witness_eq_eefSing (θ : ℝ) :
    sesParamRational (hedgehogCurve witnessOvalSupport) θ =
      hedgehogEvolutoid witnessOvalSupport (eefSingAlpha witnessOvalSupport θ) θ := by
  set p := witnessOvalSupport
  set r := hedgehogRadius p θ; set r' := deriv (hedgehogRadius p) θ
  set r'' := deriv (deriv (hedgehogRadius p)) θ
  set T := hedgehogTangent θ; set N := hedgehogNormal θ
  have hr_pos : 0 < r := rho_pos θ; have hr_ne : r ≠ 0 := hr_pos.ne'
  have hD_pos : 0 < r ^ 2 + r' ^ 2 := by positivity
  rw [sesParamRational_def, deriv_hedgehogCurve_witness, iteratedDeriv2_hedgehogCurve_witness,
    iteratedDeriv3_hedgehogCurve_witness]
  have hv : ‖r • T‖ ^ 2 = r ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_hedgehogTangent, mul_one, sq_abs]
  have hD : EuclideanGeometry.planarCross (r • T) (r' • T + r • N) = r ^ 2 := by
    rw [EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      planarCross_hedgehogTangent_normal]; ring
  have hv' : 2 * inner ℝ (r • T) (r' • T + r • N) = 2 * r * r' := by
    rw [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_hedgehogTangent, real_inner_smul_left, real_inner_smul_right,
      inner_hedgehogTangent_normal]; ring
  have hD' : EuclideanGeometry.planarCross (r • T) ((r'' - r) • T + (2 * r') • N) =
      2 * r * r' := by
    rw [EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      EuclideanGeometry.planarCross_smul_left, EuclideanGeometry.planarCross_smul_right,
      planarCross_hedgehogTangent_normal]; ring
  have hrot : EuclideanGeometry.rot90 (r • T) = r • N := by
    rw [EuclideanGeometry.rot90_smul, rot90_hedgehogTangent]
  dsimp only
  rw [hv, hD, hv', hD', hrot, hedgehogEvolutoid_def, hedgehogTangent_add]
  have hsin := sin_eefSingAlpha (p := p) hr_ne
  rw [abs_of_pos hr_pos] at hsin
  have hcos := cos_eefSingAlpha p θ
  have hsqrt_ne : Real.sqrt (r ^ 2 + r' ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
  have hden_eq : (r ^ 2) ^ 4 + (3 / 2 * (2 * r * r') * r ^ 2 - r ^ 2 * (2 * r * r')) ^ 2 =
      r ^ 6 * (r ^ 2 + r' ^ 2) := by ring
  congr 1; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hden_eq, hcos, hsin]
  change r ^ 2 * r ^ 2 / (r ^ 6 * (r ^ 2 + r' ^ 2)) *
      (-(3 / 2 * (2 * r * r') * r ^ 2 - r ^ 2 * (2 * r * r')) * (r * T i) +
        (r ^ 2) ^ 2 * (r * N i)) =
    r * (r / Real.sqrt (r ^ 2 + r' ^ 2)) *
      (-(r' / r) * (r / Real.sqrt (r ^ 2 + r' ^ 2)) * T i +
        r / Real.sqrt (r ^ 2 + r' ^ 2) * N i)
  field_simp [hr_ne, hD_pos.ne', hsqrt_ne]
  rw [Real.sq_sqrt hD_pos.le]; ring

private lemma contDiff_eefSingAlpha_witness : ContDiff ℝ ∞ (eefSingAlpha witnessOvalSupport) := by
  have hρ := contDiff_hedgehogRadius contDiff_witnessOvalSupport
  have hρ' : ContDiff ℝ ∞ (deriv (hedgehogRadius witnessOvalSupport)) := by
    rw [show deriv (hedgehogRadius witnessOvalSupport) = fun t ↦ (3 / 5 : ℝ) * Real.sin (2 * t)
      from funext deriv_rho]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  rw [show eefSingAlpha witnessOvalSupport = fun t ↦ Real.pi / 2 -
      Real.arctan (-(deriv (hedgehogRadius witnessOvalSupport) t /
        hedgehogRadius witnessOvalSupport t)) from funext (eefSingAlpha_def witnessOvalSupport)]
  exact contDiff_const.sub (Real.contDiff_arctan.comp ((hρ'.div hρ fun t ↦ (rho_pos t).ne').neg))

private lemma contDiff_ses_witness :
    ContDiff ℝ ∞ (sesParamRational (hedgehogCurve witnessOvalSupport)) := by
  rw [show sesParamRational (hedgehogCurve witnessOvalSupport) =
      fun θ ↦ hedgehogCurve witnessOvalSupport θ +
        (hedgehogRadius witnessOvalSupport θ * Real.sin (eefSingAlpha witnessOvalSupport θ)) •
          hedgehogTangent (θ + eefSingAlpha witnessOvalSupport θ)
    from funext fun θ ↦ by rw [sesParamRational_witness_eq_eefSing, hedgehogEvolutoid_def]]
  have hα := contDiff_eefSingAlpha_witness
  have hT : ContDiff ℝ ∞ (fun t ↦ hedgehogTangent (t + eefSingAlpha witnessOvalSupport t)) := by
    have hfun : (fun t ↦ hedgehogTangent (t + eefSingAlpha witnessOvalSupport t)) =
        fun t ↦ WithLp.toLp 2 ![-Real.sin (t + eefSingAlpha witnessOvalSupport t),
          Real.cos (t + eefSingAlpha witnessOvalSupport t)] := by
      ext t i; fin_cases i
      · change hedgehogTangent _ 0 = _; simp [hedgehogTangent_zero_coord]
      · change hedgehogTangent _ 1 = _; simp [hedgehogTangent_one_coord]
    rw [hfun]
    exact contDiff_toLp2 ((Real.contDiff_sin.comp (contDiff_id.add hα)).neg)
      (Real.contDiff_cos.comp (contDiff_id.add hα))
  exact hedgehogCurve_witness_contDiff.add
    (((contDiff_hedgehogRadius contDiff_witnessOvalSupport).mul
      (Real.contDiff_sin.comp hα)).smul hT)

private lemma periodic_hedgehogCurve_witness :
    Function.Periodic (hedgehogCurve witnessOvalSupport) (2 * Real.pi) := fun θ ↦ by
  have hcos : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    convert Real.cos_add_nat_mul_two_pi (2 * θ) 2 using 2; ring
  have hsin : Real.sin (2 * (θ + 2 * Real.pi)) = Real.sin (2 * θ) := by
    convert Real.sin_add_nat_mul_two_pi (2 * θ) 2 using 2; ring
  ext i; fin_cases i
  · change hedgehogCurve witnessOvalSupport _ 0 = hedgehogCurve witnessOvalSupport _ 0
    simp [hedgehogCurve_zero_coord, witnessOvalSupport_def, deriv_witnessOvalSupport,
      hcos, hsin, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · change hedgehogCurve witnessOvalSupport _ 1 = hedgehogCurve witnessOvalSupport _ 1
    simp [hedgehogCurve_one_coord, witnessOvalSupport_def, deriv_witnessOvalSupport,
      hcos, hsin, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma periodic_ses_witness :
    Function.Periodic (sesParamRational (hedgehogCurve witnessOvalSupport)) (2 * Real.pi) := by
  intro θ
  rw [sesParamRational_witness_eq_eefSing, sesParamRational_witness_eq_eefSing,
    hedgehogEvolutoid_def, hedgehogEvolutoid_def, periodic_hedgehogCurve_witness θ]
  have hcos : Real.cos (2 * (θ + 2 * Real.pi)) = Real.cos (2 * θ) := by
    convert Real.cos_add_nat_mul_two_pi (2 * θ) 2 using 2; ring
  have hsin : Real.sin (2 * (θ + 2 * Real.pi)) = Real.sin (2 * θ) := by
    convert Real.sin_add_nat_mul_two_pi (2 * θ) 2 using 2; ring
  have hρ : hedgehogRadius witnessOvalSupport (θ + 2 * Real.pi) =
      hedgehogRadius witnessOvalSupport θ := by simp [hedgehogRadius_witnessOvalSupport, hcos]
  have hα : eefSingAlpha witnessOvalSupport (θ + 2 * Real.pi) =
      eefSingAlpha witnessOvalSupport θ := by simp [eefSingAlpha_def, hρ, deriv_rho, hsin]
  rw [hρ, hα]; congr 1; congr 1; ext i; fin_cases i
  · change hedgehogTangent _ 0 = hedgehogTangent _ 0
    simp [hedgehogTangent_zero_coord, show θ + 2 * Real.pi + eefSingAlpha witnessOvalSupport θ =
      θ + eefSingAlpha witnessOvalSupport θ + 2 * Real.pi by ring, Real.sin_add_two_pi]
  · change hedgehogTangent _ 1 = hedgehogTangent _ 1
    simp [hedgehogTangent_one_coord, show θ + 2 * Real.pi + eefSingAlpha witnessOvalSupport θ =
      θ + eefSingAlpha witnessOvalSupport θ + 2 * Real.pi by ring, Real.cos_add_two_pi]

private noncomputable def witnessSESLambda (θ : ℝ) : ℝ :=
  deriv (eefSingAlpha witnessOvalSupport) θ * hedgehogRadius witnessOvalSupport θ

private noncomputable def witnessSESPhi (θ : ℝ) : ℝ :=
  θ + 2 * eefSingAlpha witnessOvalSupport θ

private lemma witnessSESLambda_eq (θ : ℝ) :
    witnessSESLambda θ =
      (6 * Real.cos (2 * θ) - 9 / 25) * hedgehogRadius witnessOvalSupport θ /
        (hedgehogRadius witnessOvalSupport θ ^ 2 +
          deriv (hedgehogRadius witnessOvalSupport) θ ^ 2) := by
  rw [witnessSESLambda, deriv_eefSingAlpha contDiff_witnessOvalSupport (rho_pos θ).ne',
    peak_expr_witness]; ring

private lemma hasDerivAt_ses_witness (θ : ℝ) :
    HasDerivAt (sesParamRational (hedgehogCurve witnessOvalSupport))
      (witnessSESLambda θ • hedgehogTangent (witnessSESPhi θ)) θ := by
  rw [show sesParamRational (hedgehogCurve witnessOvalSupport) =
      fun t ↦ hedgehogCurve witnessOvalSupport t +
        (hedgehogRadius witnessOvalSupport t * Real.sin (eefSingAlpha witnessOvalSupport t)) •
          hedgehogTangent (t + eefSingAlpha witnessOvalSupport t)
    from funext fun t ↦ by rw [sesParamRational_witness_eq_eefSing, hedgehogEvolutoid_def]]
  set α := eefSingAlpha witnessOvalSupport
  have hαd : HasDerivAt α (deriv α θ) θ :=
    (hasDerivAt_eefSingAlpha contDiff_witnessOvalSupport (rho_pos θ).ne').congr_deriv
      (deriv_eefSingAlpha contDiff_witnessOvalSupport (rho_pos θ).ne').symm
  have hcoef := (hasDerivAt_rho θ).fun_mul ((Real.hasDerivAt_sin (α θ)).comp θ hαd)
  have hT : HasDerivAt (fun t ↦ hedgehogTangent (t + α t))
      ((1 + deriv α θ) • hedgehogNormal (θ + α θ)) θ := by
    simpa only [Function.comp_def] using
      (hasDerivAt_hedgehogTangent (θ + α θ)).scomp θ ((hasDerivAt_id' θ).fun_add hαd)
  refine ((hasDerivAt_hedgehogCurve_witness θ).fun_add (hcoef.fun_smul hT)).congr_deriv ?_
  have hzero : hedgehogRadius witnessOvalSupport θ * Real.cos (α θ) +
      deriv (hedgehogRadius witnessOvalSupport) θ * Real.sin (α θ) = 0 := by
    rw [cos_eefSingAlpha]; field_simp [(rho_pos θ).ne']; ring
  have hphi_eq : θ + 2 * α θ = (θ + α θ) + α θ := by ring
  rw [hedgehogTangent_sub_add (α θ) θ, witnessSESLambda, witnessSESPhi, hphi_eq,
    hedgehogTangent_add (α θ) (θ + α θ)]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Function.comp_apply,
    ← deriv_rho]
  linear_combination hedgehogTangent (θ + α θ) i * hzero

private lemma deriv_ses_witness (θ : ℝ) :
    deriv (sesParamRational (hedgehogCurve witnessOvalSupport)) θ =
      witnessSESLambda θ • hedgehogTangent (witnessSESPhi θ) :=
  (hasDerivAt_ses_witness θ).deriv

private lemma hasDerivAt_witnessSESPhi (θ : ℝ) :
    HasDerivAt witnessSESPhi
      ((hedgehogRadius witnessOvalSupport θ ^ 2 -
          deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 +
          2 * hedgehogRadius witnessOvalSupport θ *
            deriv (deriv (hedgehogRadius witnessOvalSupport)) θ) /
        (hedgehogRadius witnessOvalSupport θ ^ 2 +
          deriv (hedgehogRadius witnessOvalSupport) θ ^ 2)) θ := by
  have hα := hasDerivAt_eefSingAlpha contDiff_witnessOvalSupport (rho_pos θ).ne'
  have hD_ne : hedgehogRadius witnessOvalSupport θ ^ 2 +
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 ≠ 0 := by have := rho_pos θ; positivity
  exact ((hasDerivAt_id' θ).fun_add (hα.const_mul (2 : ℝ))).congr_deriv
    (by field_simp [hD_ne]; ring)

private lemma deriv_witnessSESPhi_pos (θ : ℝ) : 0 < deriv witnessSESPhi θ := by
  rw [(hasDerivAt_witnessSESPhi θ).deriv]
  exact div_pos (inflection_expr_pos_witness θ) (by have := rho_pos θ; positivity)

private lemma contDiff_witnessSESLambda : ContDiff ℝ ∞ witnessSESLambda := by
  rw [show witnessSESLambda = fun θ ↦ (6 * Real.cos (2 * θ) - 9 / 25) *
      hedgehogRadius witnessOvalSupport θ /
      (hedgehogRadius witnessOvalSupport θ ^ 2 + deriv (hedgehogRadius witnessOvalSupport) θ ^ 2)
    from funext witnessSESLambda_eq]
  have hρ := contDiff_hedgehogRadius contDiff_witnessOvalSupport
  have hρ' : ContDiff ℝ ∞ (deriv (hedgehogRadius witnessOvalSupport)) := by
    rw [show deriv (hedgehogRadius witnessOvalSupport) = fun t ↦ (3 / 5 : ℝ) * Real.sin (2 * t)
      from funext deriv_rho]
    exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  exact (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).sub
    contDiff_const).mul hρ).div ((hρ.pow 2).add (hρ'.pow 2))
      (fun θ ↦ by have := rho_pos θ; positivity)

private lemma deriv_witnessSESLambda_ne_zero_of_zero {θ : ℝ} (h0 : witnessSESLambda θ = 0) :
    deriv witnessSESLambda θ ≠ 0 := by
  have hr := rho_pos θ
  have hD : 0 < hedgehogRadius witnessOvalSupport θ ^ 2 +
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 := by positivity
  rw [witnessSESLambda_eq, div_eq_zero_iff] at h0
  have hcos : 6 * Real.cos (2 * θ) - 9 / 25 = 0 :=
    (mul_eq_zero.mp (h0.resolve_right hD.ne')).resolve_right hr.ne'
  have hsin_ne : Real.sin (2 * θ) ≠ 0 := fun hs ↦ by
    nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
  let num : ℝ → ℝ := fun t ↦ (6 * Real.cos (2 * t) - 9 / 25) * hedgehogRadius witnessOvalSupport t
  let den : ℝ → ℝ := fun t ↦ hedgehogRadius witnessOvalSupport t ^ 2 +
    deriv (hedgehogRadius witnessOvalSupport) t ^ 2
  have h1 : HasDerivAt (fun t ↦ 6 * Real.cos (2 * t) - 9 / 25) (-12 * Real.sin (2 * θ)) θ :=
    (((hasDerivAt_cos_two θ).const_mul (6 : ℝ)).sub_const (9 / 25 : ℝ)).congr_deriv (by ring)
  have hnum : HasDerivAt num (-12 * Real.sin (2 * θ) * hedgehogRadius witnessOvalSupport θ) θ := by
    have hm := h1.fun_mul (hasDerivAt_rho θ)
    rw [hcos, zero_mul, add_zero] at hm; exact hm
  have hden : DifferentiableAt ℝ den θ :=
    (((hasDerivAt_rho θ).pow 2).fun_add ((hasDerivAt_deriv_rho θ).pow 2)).differentiableAt
  have hq : HasDerivAt witnessSESLambda
      ((-12 * Real.sin (2 * θ) * hedgehogRadius witnessOvalSupport θ) / den θ) θ := by
    rw [show witnessSESLambda = fun t ↦ num t / den t from funext witnessSESLambda_eq]
    have hdiv := hnum.fun_div hden.hasDerivAt hD.ne'
    have hnum0 : num θ = 0 := by simp [num, hcos]
    rw [hnum0, zero_mul, sub_zero] at hdiv
    exact hdiv.congr_deriv (by field_simp [hD.ne'])
  rw [hq.deriv]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hsin_ne) hr.ne') hD.ne'

private lemma iteratedDeriv2_ses_witness (θ : ℝ) :
    iteratedDeriv 2 (sesParamRational (hedgehogCurve witnessOvalSupport)) θ =
      deriv witnessSESLambda θ • hedgehogTangent (witnessSESPhi θ) +
        (witnessSESLambda θ * deriv witnessSESPhi θ) • hedgehogNormal (witnessSESPhi θ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (sesParamRational (hedgehogCurve witnessOvalSupport)) =
      fun t ↦ witnessSESLambda t • hedgehogTangent (witnessSESPhi t)
      from funext deriv_ses_witness]
  have hlam := (contDiff_witnessSESLambda.differentiable (by simp) θ).hasDerivAt
  have hphi := (hasDerivAt_witnessSESPhi θ).congr_deriv (hasDerivAt_witnessSESPhi θ).deriv.symm
  have hT : HasDerivAt (fun t ↦ hedgehogTangent (witnessSESPhi t))
      (deriv witnessSESPhi θ • hedgehogNormal (witnessSESPhi θ)) θ := by
    simpa only [Function.comp_def] using (hasDerivAt_hedgehogTangent (witnessSESPhi θ)).scomp θ hphi
  exact ((hlam.fun_smul hT).congr_deriv (by rw [smul_smul, add_comm])).deriv

private lemma planarSignedCurvature_ses_witness_pos {θ : ℝ}
    (hreg : IsRegularAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ) :
    0 < EuclideanGeometry.planarSignedCurvature
      (sesParamRational (hedgehogCurve witnessOvalSupport)) θ := by
  rw [isRegularAt_iff, deriv_ses_witness] at hreg
  have hlam : witnessSESLambda θ ≠ 0 := fun h ↦ hreg (by rw [h, zero_smul])
  rw [EuclideanGeometry.planarSignedCurvature_def,
    show deriv (deriv (sesParamRational (hedgehogCurve witnessOvalSupport))) θ =
      iteratedDeriv 2 (sesParamRational (hedgehogCurve witnessOvalSupport)) θ by
      rw [iteratedDeriv_succ, iteratedDeriv_one],
    deriv_ses_witness, iteratedDeriv2_ses_witness,
    EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
    mul_zero, mul_zero, zero_add, EuclideanGeometry.planarCross_smul_left,
    EuclideanGeometry.planarCross_smul_right, planarCross_hedgehogTangent_normal, mul_one,
    norm_smul, norm_hedgehogTangent, mul_one, Real.norm_eq_abs]
  have hnum : 0 < witnessSESLambda θ * (witnessSESLambda θ * deriv witnessSESPhi θ) := by
    rw [show witnessSESLambda θ * (witnessSESLambda θ * deriv witnessSESPhi θ) =
      witnessSESLambda θ ^ 2 * deriv witnessSESPhi θ by ring]
    exact mul_pos (sq_pos_of_ne_zero hlam) (deriv_witnessSESPhi_pos θ)
  exact div_pos hnum (pow_pos (abs_pos.mpr hlam) 3)

private lemma ses_witness_isCuspAt_iff (θ : ℝ) :
    IsCuspAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ ↔
      Real.cos (2 * θ) = 3 / 50 := by
  have hr := rho_pos θ
  have hD : 0 < hedgehogRadius witnessOvalSupport θ ^ 2 +
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 := by positivity
  have hlam0 : witnessSESLambda θ = 0 ↔ Real.cos (2 * θ) = 3 / 50 := by
    rw [witnessSESLambda_eq, div_eq_zero_iff]
    simp only [hD.ne', or_false, mul_eq_zero, hr.ne', or_false]
    constructor <;> intro h <;> linarith
  have hT_ne : hedgehogTangent (witnessSESPhi θ) ≠ 0 := fun h0 ↦ by
    have := norm_hedgehogTangent (witnessSESPhi θ); rw [h0, norm_zero] at this; norm_num at this
  constructor
  · intro hcusp
    have hd0 := ((isCuspAt_iff _ _).mp hcusp).1
    rw [deriv_ses_witness, smul_eq_zero, or_iff_left hT_ne] at hd0
    exact hlam0.mp hd0
  · intro hcos
    have hl0 : witnessSESLambda θ = 0 := hlam0.mpr hcos
    rw [isCuspAt_iff]
    refine ⟨by rw [deriv_ses_witness, hl0, zero_smul], ?_⟩
    have h2 : iteratedDeriv 2 (sesParamRational (hedgehogCurve witnessOvalSupport)) θ =
        deriv witnessSESLambda θ • hedgehogTangent (witnessSESPhi θ) := by
      rw [iteratedDeriv2_ses_witness, hl0, zero_mul, zero_smul, add_zero]
    have hlam' := ((contDiff_deriv_infty contDiff_witnessSESLambda).differentiable
      (by simp) θ).hasDerivAt
    have hlam := (contDiff_witnessSESLambda.differentiable (by simp) θ).hasDerivAt
    have hphi := (hasDerivAt_witnessSESPhi θ).congr_deriv (hasDerivAt_witnessSESPhi θ).deriv.symm
    have hphi_cd : ContDiff ℝ ∞ witnessSESPhi :=
      contDiff_id.add (contDiff_const.mul contDiff_eefSingAlpha_witness)
    have hphi' := ((contDiff_deriv_infty hphi_cd).differentiable (by simp) θ).hasDerivAt
    have hT : HasDerivAt (fun t ↦ hedgehogTangent (witnessSESPhi t))
        (deriv witnessSESPhi θ • hedgehogNormal (witnessSESPhi θ)) θ := by
      simpa only [Function.comp_def] using
        (hasDerivAt_hedgehogTangent (witnessSESPhi θ)).scomp θ hphi
    have hN : HasDerivAt (fun t ↦ hedgehogNormal (witnessSESPhi t))
        (deriv witnessSESPhi θ • (-hedgehogTangent (witnessSESPhi θ))) θ := by
      simpa only [Function.comp_def] using
        (hasDerivAt_hedgehogNormal (witnessSESPhi θ)).scomp θ hphi
    have h3 : iteratedDeriv 3 (sesParamRational (hedgehogCurve witnessOvalSupport)) θ =
        deriv (deriv witnessSESLambda) θ • hedgehogTangent (witnessSESPhi θ) +
          (2 * deriv witnessSESLambda θ * deriv witnessSESPhi θ) •
            hedgehogNormal (witnessSESPhi θ) := by
      rw [iteratedDeriv_succ,
        show iteratedDeriv 2 (sesParamRational (hedgehogCurve witnessOvalSupport)) =
          fun t ↦ deriv witnessSESLambda t • hedgehogTangent (witnessSESPhi t) +
            (witnessSESLambda t * deriv witnessSESPhi t) • hedgehogNormal (witnessSESPhi t)
        from funext iteratedDeriv2_ses_witness]
      have hd := (hlam'.fun_smul hT).fun_add ((hlam.fun_mul hphi').fun_smul hN)
      rw [hd.deriv, hl0]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rw [h2, h3, EuclideanGeometry.planarCross_add_right, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right, EuclideanGeometry.planarCross_self,
      mul_zero, mul_zero, zero_add, EuclideanGeometry.planarCross_smul_left,
      EuclideanGeometry.planarCross_smul_right, planarCross_hedgehogTangent_normal, mul_one]
    have hval : deriv witnessSESLambda θ * (2 * deriv witnessSESLambda θ * deriv witnessSESPhi θ) =
        2 * deriv witnessSESLambda θ ^ 2 * deriv witnessSESPhi θ := by ring
    rw [hval]
    exact (mul_pos (mul_pos (by norm_num)
      (sq_pos_of_ne_zero (deriv_witnessSESLambda_ne_zero_of_zero hl0)))
      (deriv_witnessSESPhi_pos θ)).ne'

/-- The singular evolutoids set of `witnessOvalSupport` genuinely has four distinct ordinary cusps
in `[0, 2π)` (at the four solutions of $\cos(2\theta) = 3/50$). -/
theorem exists_four_cusps_ses_witnessOvalSupport :
    ∃ θ₁ θ₂ θ₃ θ₄ : ℝ,
      0 ≤ θ₁ ∧ θ₁ < θ₂ ∧ θ₂ < θ₃ ∧ θ₃ < θ₄ ∧ θ₄ < 2 * Real.pi ∧
      IsCuspAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ₁ ∧
      IsCuspAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ₂ ∧
      IsCuspAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ₃ ∧
      IsCuspAt (sesParamRational (hedgehogCurve witnessOvalSupport)) θ₄ := by
  let u := Real.arccos (3 / 50 : ℝ)
  have hu_pos : 0 < u := Real.arccos_pos.mpr (by norm_num)
  have hu_lt : u < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hcu : Real.cos u = 3 / 50 := Real.cos_arccos (by norm_num) (by norm_num)
  refine ⟨u / 2, Real.pi - u / 2, Real.pi + u / 2, 2 * Real.pi - u / 2,
    by linarith, by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [ses_witness_isCuspAt_iff, show 2 * (u / 2) = u by ring, hcu]
  · rw [ses_witness_isCuspAt_iff, show 2 * (Real.pi - u / 2) = 2 * Real.pi - u by ring,
      Real.cos_two_pi_sub, hcu]
  · rw [ses_witness_isCuspAt_iff, show 2 * (Real.pi + u / 2) = u + 2 * Real.pi by ring,
      Real.cos_add_two_pi, hcu]
  · rw [ses_witness_isCuspAt_iff, show 2 * (2 * Real.pi - u / 2) = -u + (2 : ℕ) * (2 * Real.pi)
      by push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg, hcu]

/-- Smooth closed curve lift of `hedgehogCurve witnessOvalSupport` in `SmoothClosedCurve`. -/
noncomputable def witnessOvalClosedCurve : SmoothClosedCurve :=
  ⟨periodic_hedgehogCurve_witness.lift, fun x ↦ by
    have hloc : (periodic_hedgehogCurve_witness.lift ∘ (extChartAt 𝓘(ℝ) x).symm) =ᶠ[
        𝓝 (extChartAt 𝓘(ℝ) x x)] hedgehogCurve witnessOvalSupport :=
      Filter.eventually_of_mem (extChartAt_target_mem_nhds (I := 𝓘(ℝ)) x) fun z hz ↦ by
        simp only [Function.comp_apply, AddCircle.extChartAt_symm_apply (p := 2 * Real.pi) x hz,
          Function.Periodic.lift_coe]
    rw [contMDiffAt_iff]
    refine ⟨((hedgehogCurve_witness_contDiff.continuous.continuousAt.congr hloc.symm).comp
        (continuousAt_extChartAt x)).congr
        (Filter.eventually_of_mem (extChartAt_source_mem_nhds (I := 𝓘(ℝ)) x) fun y hy ↦ by
          simp only [Function.comp_apply, (extChartAt 𝓘(ℝ) x).left_inv hy]),
      by simpa [writtenInExtChartAt, Function.comp] using
        (hedgehogCurve_witness_contDiff.contDiffAt.congr_of_eventuallyEq hloc).contDiffWithinAt⟩⟩

/-- The lifted parameterization of `witnessOvalClosedCurve` equals
`hedgehogCurve witnessOvalSupport`. -/
theorem closedCurveLift_witnessOvalClosedCurve (t : ℝ) :
    closedCurveLift witnessOvalClosedCurve t = hedgehogCurve witnessOvalSupport t := by
  rw [closedCurveLift_apply, witnessOvalClosedCurve]
  exact periodic_hedgehogCurve_witness.lift_coe t

/-- `witnessOvalClosedCurve` satisfies `HasGenericAlphaEvolutoid (Real.pi / 4)` (joint non-vacuity
witness for Proposition 2.2(v)). -/
theorem hasGenericAlphaEvolutoid_witnessOvalClosedCurve :
    HasGenericAlphaEvolutoid (Real.pi / 4) witnessOvalClosedCurve := by
  have hlift : closedCurveLift witnessOvalClosedCurve = hedgehogCurve witnessOvalSupport :=
    funext closedCurveLift_witnessOvalClosedCurve
  have hκ_pos : ∀ t : ℝ, 0 < EuclideanGeometry.planarSignedCurvature
      (hedgehogCurve witnessOvalSupport) t := fun t ↦ by
    rw [planarSignedCurvature_hedgehogCurve_of_pos
      (contDiff_witnessOvalSupport.contDiffAt.of_le (by simp)) (rho_pos t)]
    exact inv_pos.mpr (rho_pos t)
  rw [hasGenericAlphaEvolutoid_def, isRegularClosedCurve_iff, hlift]
  refine ⟨fun t ↦ ?_, fun t h0 ↦ absurd h0 (hκ_pos t).ne', fun t _ ↦ ?_⟩
  · rw [isRegularAt_iff, deriv_hedgehogCurve_witness]
    intro h0
    have hn : ‖hedgehogRadius witnessOvalSupport t • hedgehogTangent t‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, norm_hedgehogTangent, mul_one, Real.norm_eq_abs, abs_of_pos (rho_pos t)] at hn
    exact (rho_pos t).ne' hn
  · rw [isAtMostCuspAt_iff]; left; rw [isRegularAt_iff]
    have hev : evolutoid (Real.pi / 4) (hedgehogCurve witnessOvalSupport) =
        hedgehogEvolutoid witnessOvalSupport (Real.pi / 4) := by
      ext θ i
      rw [evolutoid_def, hedgehogEvolutoid_def, radiusOfCurvature_def,
        planarSignedCurvature_hedgehogCurve_of_pos
          (contDiff_witnessOvalSupport.contDiffAt.of_le (by simp)) (rho_pos θ), inv_inv]
      have hunit : EuclideanGeometry.planarUnitTangent (hedgehogCurve witnessOvalSupport) θ =
          hedgehogTangent θ := by
        rw [EuclideanGeometry.planarUnitTangent_def, deriv_hedgehogCurve_witness, norm_smul,
          norm_hedgehogTangent, mul_one, Real.norm_eq_abs, abs_of_pos (rho_pos θ), smul_smul,
          inv_mul_cancel₀ (rho_pos θ).ne', one_smul]
      rw [hunit, planarRot_hedgehogTangent]
    rw [hev]
    have hd : HasDerivAt (hedgehogEvolutoid witnessOvalSupport (Real.pi / 4))
        ((hedgehogRadius witnessOvalSupport t * Real.cos (Real.pi / 4) +
            deriv (hedgehogRadius witnessOvalSupport) t * Real.sin (Real.pi / 4)) •
          hedgehogTangent (t + Real.pi / 4)) t := by
      rw [show hedgehogEvolutoid witnessOvalSupport (Real.pi / 4) =
          fun θ ↦ hedgehogCurve witnessOvalSupport θ +
            (hedgehogRadius witnessOvalSupport θ * Real.sin (Real.pi / 4)) •
              hedgehogTangent (θ + Real.pi / 4)
        from funext fun θ ↦ hedgehogEvolutoid_def _ _ _]
      have hT : HasDerivAt (fun θ ↦ hedgehogTangent (θ + Real.pi / 4))
          (hedgehogNormal (t + Real.pi / 4)) t := by
        simpa only [Function.comp_def, one_smul] using
          (hasDerivAt_hedgehogTangent (t + Real.pi / 4)).scomp t
            ((hasDerivAt_id' t).add_const (Real.pi / 4))
      refine ((hasDerivAt_hedgehogCurve_witness t).fun_add
        (((hasDerivAt_rho t).mul_const (Real.sin (Real.pi / 4))).fun_smul hT)).congr_deriv ?_
      rw [hedgehogTangent_sub_add (Real.pi / 4) t]
      ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← deriv_rho]
      ring
    rw [hd.deriv]
    have hcoef_pos : 0 < hedgehogRadius witnessOvalSupport t * Real.cos (Real.pi / 4) +
        deriv (hedgehogRadius witnessOvalSupport) t * Real.sin (Real.pi / 4) := by
      rw [Real.cos_pi_div_four, Real.sin_pi_div_four, deriv_rho]
      have hsq : 0 < Real.sqrt 2 / 2 := by positivity
      nlinarith [rho_ge t, Real.neg_one_le_sin (2 * t)]
    intro h0
    have hn : ‖(hedgehogRadius witnessOvalSupport t * Real.cos (Real.pi / 4) +
        deriv (hedgehogRadius witnessOvalSupport) t * Real.sin (Real.pi / 4)) •
          hedgehogTangent (t + Real.pi / 4)‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, norm_hedgehogTangent, mul_one, Real.norm_eq_abs, abs_of_pos hcoef_pos] at hn
    exact hcoef_pos.ne' hn

/-- `witnessOvalClosedCurve` satisfies `HasGenericSES` (joint non-vacuity witness for
Theorem 3.2(v)). -/
theorem hasGenericSES_witnessOvalClosedCurve : HasGenericSES witnessOvalClosedCurve := by
  have hlift : closedCurveLift witnessOvalClosedCurve = hedgehogCurve witnessOvalSupport :=
    funext closedCurveLift_witnessOvalClosedCurve
  have hκ_pos : ∀ t : ℝ, 0 < EuclideanGeometry.planarSignedCurvature
      (hedgehogCurve witnessOvalSupport) t := fun t ↦ by
    rw [planarSignedCurvature_hedgehogCurve_of_pos
      (contDiff_witnessOvalSupport.contDiffAt.of_le (by simp)) (rho_pos t)]
    exact inv_pos.mpr (rho_pos t)
  have hreg : IsRegularClosedCurve witnessOvalClosedCurve :=
    ((hasGenericAlphaEvolutoid_def _ _).mp hasGenericAlphaEvolutoid_witnessOvalClosedCurve).1
  rw [hasGenericSES_def, hlift]
  refine ⟨hreg.hasAtMostCuspsClosedCurve, fun t _ h0 ↦ absurd h0 (hκ_pos t).ne',
    sesParamRational (hedgehogCurve witnessOvalSupport), contDiff_ses_witness, periodic_ses_witness,
    fun _ _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩
  · intro t
    rw [isAtMostCuspAt_iff]
    by_cases hlam : witnessSESLambda t = 0
    · right; rw [ses_witness_isCuspAt_iff]
      rw [witnessSESLambda_eq, div_eq_zero_iff] at hlam
      have hD : 0 < hedgehogRadius witnessOvalSupport t ^ 2 +
          deriv (hedgehogRadius witnessOvalSupport) t ^ 2 := by have := rho_pos t; positivity
      linarith [(mul_eq_zero.mp (hlam.resolve_right hD.ne')).resolve_right (rho_pos t).ne']
    · left; rw [isRegularAt_iff, deriv_ses_witness]; intro h0
      have hn : ‖witnessSESLambda t • hedgehogTangent (witnessSESPhi t)‖ = 0 := by
        rw [h0, norm_zero]
      rw [norm_smul, norm_hedgehogTangent, mul_one, Real.norm_eq_abs, abs_eq_zero] at hn
      exact hlam hn
  · intro t hund
    obtain ⟨hregγ, hκ0, _⟩ := (isUndulationAt_def _ _).mp hund
    exact (planarSignedCurvature_ses_witness_pos hregγ).ne' hκ0
  · intro t hinf
    obtain ⟨hregγ, hκ0, _⟩ := (isInflectionAt_def _ _).mp hinf
    exact absurd hκ0 (planarSignedCurvature_ses_witness_pos hregγ).ne'
  · intro t hregγ hκ0
    exact absurd hκ0 (planarSignedCurvature_ses_witness_pos hregγ).ne'

/-- Joint non-vacuity instantiation of Corollary 2.4 (strict evolute area inequality) on the
non-circular oval `witnessOvalSupport`. -/
theorem witnessOval_orientedArea_evolute_neg :
    orientedArea (hedgehogCurve (evolutoidSupport (Real.pi / 2) witnessOvalSupport))
      0 (2 * Real.pi) < 0 := by
  have hk := isGenericHedgehog_witnessOvalSupport.isKHedgehog
  exact lt_of_le_of_ne (orientedArea_evolute_oneHedgehog_nonpos hk) fun h0 ↦
    not_isCircle_witnessOvalSupport ((orientedArea_evolute_oneHedgehog_eq_zero_iff hk).mp h0)

/-- Joint non-vacuity instantiation of Corollary 2.4 (strict $\alpha$-evolutoid area inequality at
$\alpha = \pi/4$) on the non-circular oval `witnessOvalSupport`. -/
theorem witnessOval_orientedArea_evolutoid_lt :
    orientedArea (hedgehogEvolutoid witnessOvalSupport (Real.pi / 4)) 0 (2 * Real.pi) <
      orientedArea (hedgehogCurve witnessOvalSupport) 0 (2 * Real.pi) *
        Real.cos (Real.pi / 4) ^ 2 := by
  have hk := isGenericHedgehog_witnessOvalSupport.isKHedgehog
  have hα : Real.pi / 4 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  exact lt_of_le_of_ne (orientedArea_evolutoid_oneHedgehog_le hk (Real.pi / 4)) fun h ↦
    not_isCircle_witnessOvalSupport ((orientedArea_evolutoid_oneHedgehog_eq_iff hk hα).mp h)

/-- Joint non-vacuity instantiation of Section 4 wave-front regularity and non-degeneracy on
`witnessOvalSupport`. -/
theorem witnessOval_eef_isFront_and_nonDegenerate :
    WaveFront.IsFrontOn (eefMap witnessOvalSupport) (eefNormal witnessOvalSupport) univ ∧
      ∀ q : EuclideanSpace ℝ (Fin 2), WaveFront.IsSingularPoint (eefMap witnessOvalSupport) q →
        WaveFront.IsNonDegenerateSingularPoint (eefMap witnessOvalSupport)
          (eefNormal witnessOvalSupport) q :=
  ⟨isFrontOn_eefMap contDiff_witnessOvalSupport, fun _ hq ↦
    isNonDegenerateSingularPoint_eefMap_of_generic isGenericHedgehog_witnessOvalSupport hq⟩

/-- Joint non-vacuity instantiation of Theorem 4.6 (``) on
`witnessOvalSupport`. -/
theorem witnessOval_gaussBonnet_identity :
    ∫ q in {q : EuclideanSpace ℝ (Fin 2) |
        q 0 ∈ Icc (0 : ℝ) Real.pi ∧ q 1 ∈ Icc (0 : ℝ) (hedgehogPeriod 2)},
      ParametricSurface.gaussCurvature (eefMap witnessOvalSupport) q *
        |WaveFront.signedAreaDensity (eefMap witnessOvalSupport)
          (eefNormal witnessOvalSupport) q| =
    -2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod 2),
      frontSingularCurvature (eefMap witnessOvalSupport) (eefNormal witnessOvalSupport)
        (eefSingCurve witnessOvalSupport) (eefNullField witnessOvalSupport) θ *
        ‖deriv (eefMap witnessOvalSupport ∘ eefSingCurve witnessOvalSupport) θ‖ :=
  integral_gaussCurvature_eefMap_eq_neg_two_integral_singularCurvature_of_generic
    isGenericHedgehog_witnessOvalSupport

/-- Joint non-vacuity instantiation of Repaired Corollary 4.7 on `witnessOvalSupport`. -/
theorem witnessOval_eef_hedgehog_equation :
    ∫ x in Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod 2),
        ((hedgehogRadius witnessOvalSupport x.2 * Real.cos x.1 -
            deriv (hedgehogRadius witnessOvalSupport) x.2 * Real.sin x.1) *
          Real.sign (hedgehogRadius witnessOvalSupport x.2 * Real.cos x.1 +
            deriv (hedgehogRadius witnessOvalSupport) x.2 * Real.sin x.1)) /
          (1 + hedgehogRadius witnessOvalSupport x.2 ^ 2 * Real.sin x.1 ^ 2) ^ ((3 : ℝ) / 2) =
      2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod 2),
        (hedgehogRadius witnessOvalSupport θ ^ 6 +
          deriv (hedgehogRadius witnessOvalSupport) θ ^ 4 -
          hedgehogRadius witnessOvalSupport θ ^ 4 *
            (deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 - 1) +
          2 * hedgehogRadius witnessOvalSupport θ ^ 3 *
            deriv (deriv (hedgehogRadius witnessOvalSupport)) θ +
          2 * hedgehogRadius witnessOvalSupport θ ^ 5 *
            deriv (deriv (hedgehogRadius witnessOvalSupport)) θ) /
        ((1 + hedgehogRadius witnessOvalSupport θ ^ 2) *
          (hedgehogRadius witnessOvalSupport θ ^ 2 +
            deriv (hedgehogRadius witnessOvalSupport) θ ^ 2) *
          Real.sqrt (hedgehogRadius witnessOvalSupport θ ^ 2 +
            hedgehogRadius witnessOvalSupport θ ^ 4 +
            deriv (hedgehogRadius witnessOvalSupport) θ ^ 2)) :=
  integral_eef_hedgehog_equation_of_generic isGenericHedgehog_witnessOvalSupport

end GenericOvalWitness

/-! ### Section 2: Disproof 1 — Lemma 4.4 Eqs. (4.7) and (4.8) -/

section DisproofLemma44

private lemma witness_singCurv_num_pos (θ : ℝ) :
    0 < hedgehogRadius witnessOvalSupport θ ^ 6 +
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 4 -
      hedgehogRadius witnessOvalSupport θ ^ 4 *
        (deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 - 1) +
      2 * hedgehogRadius witnessOvalSupport θ ^ 3 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ +
      2 * hedgehogRadius witnessOvalSupport θ ^ 5 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ := by
  set r := hedgehogRadius witnessOvalSupport θ
  set r' := deriv (hedgehogRadius witnessOvalSupport) θ
  set r'' := deriv (deriv (hedgehogRadius witnessOvalSupport)) θ
  have hinf : 0 < r ^ 2 - r' ^ 2 + 2 * r * r'' := inflection_expr_pos_witness θ
  have hr : (47 / 10 : ℝ) ≤ r := rho_ge θ
  have hr'' : -(6 / 5 : ℝ) ≤ r'' := by
    change -(6 / 5 : ℝ) ≤ deriv (deriv (hedgehogRadius witnessOvalSupport)) θ
    rw [deriv2_rho]; linarith [Real.neg_one_le_cos (2 * θ)]
  have hsum_pos : 0 < r + 2 * r'' := by linarith
  have hr_pos : 0 < r := rho_pos θ
  have hfac : r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'' =
      r ^ 4 * (r ^ 2 - r' ^ 2 + 2 * r * r'') + r ^ 3 * (r + 2 * r'') + r' ^ 4 := by ring
  rw [hfac]; positivity

/-- **Disproof 1(a) — Lemma 4.4 literal eq. (4.7) fails**: on the generic $1$-hedgehog
`witnessOvalSupport` at the $A_2$-point $\theta = 0$, the actual singular curvature
$\kappa_s(0)$ is strictly negative, whereas the literal right-hand side of eq. (4.7) in
`` (which has opposite sign and a spurious extra factor
$(\rho^2 + \rho'^2)$ in the denominator) is strictly positive. -/
theorem errata_lemma_4_4_literal_eq_4_7_false :
    let p := witnessOvalSupport
    let r := hedgehogRadius p 0
    let r' := deriv (hedgehogRadius p) 0
    let r'' := deriv (deriv (hedgehogRadius p)) 0
    frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) 0 ≠
      Real.sign (r' ^ 2 - r * r'') *
        (r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'') /
        ((r' ^ 2 - r * r'') * (1 + r ^ 2) ^ ((3 : ℝ) / 2) * (r ^ 2 + r' ^ 2) *
          Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2)) := by
  dsimp only
  set p := witnessOvalSupport
  set r := hedgehogRadius p 0; set r' := deriv (hedgehogRadius p) 0
  set r'' := deriv (deriv (hedgehogRadius p)) 0
  have hA2_neg : r' ^ 2 - r * r'' < 0 := by
    change deriv (hedgehogRadius witnessOvalSupport) 0 ^ 2 -
      hedgehogRadius witnessOvalSupport 0 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) 0 < 0
    rw [hedgehogRadius_witnessOvalSupport, deriv_rho, deriv2_rho]; norm_num
  have hP_pos := witness_singCurv_num_pos 0
  have hlhs_neg : frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p)
      (eefNullField p) 0 < 0 := by
    rw [frontSingularCurvature_eefSingCurve contDiff_witnessOvalSupport (rho_pos 0).ne' hA2_neg.ne]
    apply div_neg_of_neg_of_pos (neg_lt_zero.mpr hP_pos)
    have hr := rho_pos 0; have ha := abs_pos.mpr hA2_neg.ne
    exact mul_pos (mul_pos (mul_pos ha (by positivity))
      (Real.sqrt_pos.mpr (by positivity))) (Real.sqrt_pos.mpr (by positivity))
  have hrhs_pos : 0 < Real.sign (r' ^ 2 - r * r'') *
      (r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'') /
      ((r' ^ 2 - r * r'') * (1 + r ^ 2) ^ ((3 : ℝ) / 2) * (r ^ 2 + r' ^ 2) *
        Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2)) := by
    rw [Real.sign_of_neg hA2_neg]
    have hr := rho_pos 0
    have h1 : 0 < (1 + r ^ 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hden_neg : (r' ^ 2 - r * r'') * (1 + r ^ 2) ^ ((3 : ℝ) / 2) * (r ^ 2 + r' ^ 2) *
        Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hA2_neg h1)
        (by positivity)) (Real.sqrt_pos.mpr (by positivity))
    exact div_pos_of_neg_of_neg (by linarith) hden_neg
  exact ne_of_lt (lt_trans hlhs_neg hrhs_pos)

/-- **Disproof 1(b) — Lemma 4.4 literal eq. (4.8) fails**: on the generic $1$-hedgehog
`witnessOvalSupport` at the $A_2$-point $\theta = 0$, the singular curvature density
$\kappa_s(0)\,\|\hat\gamma'(0)\|$ is strictly negative, whereas the literal right-hand side of
eq. (4.8) in `` is strictly positive. -/
theorem errata_lemma_4_4_literal_eq_4_8_false :
    let p := witnessOvalSupport
    let r := hedgehogRadius p 0
    let r' := deriv (hedgehogRadius p) 0
    let r'' := deriv (deriv (hedgehogRadius p)) 0
    frontSingularCurvature (eefMap p) (eefNormal p) (eefSingCurve p) (eefNullField p) 0 *
        ‖deriv (eefMap p ∘ eefSingCurve p) 0‖ ≠
      (r ^ 6 + r' ^ 4 - r ^ 4 * (r' ^ 2 - 1) + 2 * r ^ 3 * r'' + 2 * r ^ 5 * r'') /
        ((1 + r ^ 2) * (r ^ 2 + r' ^ 2) * Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2)) := by
  dsimp only
  set p := witnessOvalSupport
  set r := hedgehogRadius p 0; set r' := deriv (hedgehogRadius p) 0
  set r'' := deriv (deriv (hedgehogRadius p)) 0
  have hA2_neg : r' ^ 2 - r * r'' < 0 := by
    change deriv (hedgehogRadius witnessOvalSupport) 0 ^ 2 -
      hedgehogRadius witnessOvalSupport 0 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) 0 < 0
    rw [hedgehogRadius_witnessOvalSupport, deriv_rho, deriv2_rho]; norm_num
  have hP_pos := witness_singCurv_num_pos 0
  have hden_pos : 0 < (1 + r ^ 2) * (r ^ 2 + r' ^ 2) * Real.sqrt (r ^ 2 + r ^ 4 + r' ^ 2) := by
    have hr := rho_pos 0
    exact mul_pos (mul_pos (by positivity) (by positivity)) (Real.sqrt_pos.mpr (by positivity))
  rw [frontSingularCurvature_mul_speed_eefSingCurve contDiff_witnessOvalSupport
    (rho_pos 0).ne' hA2_neg.ne]
  exact ne_of_lt (lt_trans (div_neg_of_neg_of_pos (neg_lt_zero.mpr hP_pos) hden_pos)
    (div_pos hP_pos hden_pos))

end DisproofLemma44

/-! ### Section 3: Disproof 2 — Corollary 4.7 Literal `-2` Sign -/

section DisproofCorollary47

/-- **Disproof 2 — Corollary 4.7 literal `-2` sign fails**: on the generic $1$-hedgehog
`witnessOvalSupport` (`IsGenericHedgehog 2 witnessOvalSupport`), the left-hand side of Corollary
4.7 is strictly positive, whereas the literal `-2` right-hand side is strictly negative. -/
theorem errata_corollary_4_7_literal_neg_two_false :
    let p := witnessOvalSupport
    ∫ x in Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) (hedgehogPeriod 2),
        ((hedgehogRadius p x.2 * Real.cos x.1 - deriv (hedgehogRadius p) x.2 * Real.sin x.1) *
          Real.sign (hedgehogRadius p x.2 * Real.cos x.1 +
            deriv (hedgehogRadius p) x.2 * Real.sin x.1)) /
          (1 + hedgehogRadius p x.2 ^ 2 * Real.sin x.1 ^ 2) ^ ((3 : ℝ) / 2) ≠
      -2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod 2),
        (hedgehogRadius p θ ^ 6 + deriv (hedgehogRadius p) θ ^ 4 -
          hedgehogRadius p θ ^ 4 * (deriv (hedgehogRadius p) θ ^ 2 - 1) +
          2 * hedgehogRadius p θ ^ 3 * deriv (deriv (hedgehogRadius p)) θ +
          2 * hedgehogRadius p θ ^ 5 * deriv (deriv (hedgehogRadius p)) θ) /
        ((1 + hedgehogRadius p θ ^ 2) *
          (hedgehogRadius p θ ^ 2 + deriv (hedgehogRadius p) θ ^ 2) *
          Real.sqrt (hedgehogRadius p θ ^ 2 + hedgehogRadius p θ ^ 4 +
            deriv (hedgehogRadius p) θ ^ 2)) := by
  dsimp only; rw [witnessOval_eef_hedgehog_equation]
  let g : ℝ → ℝ := fun θ ↦
    (hedgehogRadius witnessOvalSupport θ ^ 6 +
      deriv (hedgehogRadius witnessOvalSupport) θ ^ 4 -
      hedgehogRadius witnessOvalSupport θ ^ 4 *
        (deriv (hedgehogRadius witnessOvalSupport) θ ^ 2 - 1) +
      2 * hedgehogRadius witnessOvalSupport θ ^ 3 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ +
      2 * hedgehogRadius witnessOvalSupport θ ^ 5 *
        deriv (deriv (hedgehogRadius witnessOvalSupport)) θ) /
    ((1 + hedgehogRadius witnessOvalSupport θ ^ 2) *
      (hedgehogRadius witnessOvalSupport θ ^ 2 +
        deriv (hedgehogRadius witnessOvalSupport) θ ^ 2) *
      Real.sqrt (hedgehogRadius witnessOvalSupport θ ^ 2 +
        hedgehogRadius witnessOvalSupport θ ^ 4 +
        deriv (hedgehogRadius witnessOvalSupport) θ ^ 2))
  have hg_pos : ∀ θ : ℝ, 0 < g θ := fun θ ↦ by
    have hr := rho_pos θ
    exact div_pos (witness_singCurv_num_pos θ)
      (mul_pos (mul_pos (by positivity) (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  have hg_cont : Continuous g := by
    have hρ : Continuous (hedgehogRadius witnessOvalSupport) :=
      (contDiff_hedgehogRadius contDiff_witnessOvalSupport).continuous
    have hρ' : Continuous (deriv (hedgehogRadius witnessOvalSupport)) := by
      rw [show deriv (hedgehogRadius witnessOvalSupport) = fun t ↦ (3 / 5 : ℝ) * Real.sin (2 * t)
        from funext deriv_rho]; fun_prop
    have hρ'' : Continuous (deriv (deriv (hedgehogRadius witnessOvalSupport))) := by
      rw [show deriv (deriv (hedgehogRadius witnessOvalSupport)) =
          fun t ↦ (6 / 5 : ℝ) * Real.cos (2 * t) from funext deriv2_rho]; fun_prop
    refine Continuous.div ?_ ?_ (fun θ ↦ ?_)
    · exact (((((hρ.pow 6).add (hρ'.pow 4)).sub
          ((hρ.pow 4).mul ((hρ'.pow 2).sub continuous_const))).add
        ((continuous_const.mul (hρ.pow 3)).mul hρ'')).add
        ((continuous_const.mul (hρ.pow 5)).mul hρ''))
    · exact (((continuous_const.add (hρ.pow 2)).mul ((hρ.pow 2).add (hρ'.pow 2))).mul
        (((hρ.pow 2).add (hρ.pow 4)).add (hρ'.pow 2)).sqrt)
    · have hr := rho_pos θ
      exact (mul_pos (mul_pos (by positivity) (by positivity))
        (Real.sqrt_pos.mpr (by positivity))).ne'
  have hT_pos : 0 < hedgehogPeriod 2 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, hedgehogPeriod_two_mul]; positivity
  have hI_pos : 0 < ∫ θ in (0 : ℝ)..(hedgehogPeriod 2), g θ :=
    intervalIntegral.integral_pos hT_pos hg_cont.continuousOn (fun θ _ ↦ (hg_pos θ).le)
      ⟨0, left_mem_Icc.mpr hT_pos.le, hg_pos 0⟩
  change 2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod 2), g θ ≠
    -2 * ∫ θ in (0 : ℝ)..(hedgehogPeriod 2), g θ
  linarith

end DisproofCorollary47

/-! ### Section 4: Disproof 3 — Theorem 3.2(i) Oscillating Infinite-Order Flat Undulation -/

section DisproofTheorem32i

/-- Oscillating flat curvature function
$\kappa(s) = \exp(-1/s^2)\bigl(2 + \sin(1/s^3)\bigr)$ for $s \neq 0$, $\kappa(0) = 0$. -/
noncomputable def flatUndulationCurv (s : ℝ) : ℝ :=
  if s = 0 then 0 else Real.exp (-1 / s ^ 2) * (2 + Real.sin (1 / s ^ 3))

/-- Definitional unfolding of `flatUndulationCurv`. -/
theorem flatUndulationCurv_def (s : ℝ) :
    flatUndulationCurv s =
      if s = 0 then 0 else Real.exp (-1 / s ^ 2) * (2 + Real.sin (1 / s ^ 3)) := by rfl

private noncomputable def oscFun (a b : ℝ[X]) (s : ℝ) : ℝ :=
  (a.eval s⁻¹ * Real.sin (s⁻¹ ^ 3) + b.eval s⁻¹ * Real.cos (s⁻¹ ^ 3)) * expNegInvGlue (s ^ 2)

private noncomputable def oscDerivA (a b : ℝ[X]) : ℝ[X] :=
  C 2 * X ^ 3 * a - X ^ 2 * derivative a + C 3 * X ^ 4 * b

private noncomputable def oscDerivB (a b : ℝ[X]) : ℝ[X] :=
  C 2 * X ^ 3 * b - X ^ 2 * derivative b - C 3 * X ^ 4 * a

private lemma abs_eval_le_const_mul_one_add_sq_pow (p : ℝ[X]) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, |p.eval u| ≤ C * (1 + (u ^ 2) ^ p.natDegree) := by
  let d := p.natDegree
  refine ⟨∑ k ∈ Finset.range (d + 1), |p.coeff k|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun u ↦ ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [abs_mul, abs_pow]
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hpow : |u| ^ k ≤ 1 + (u ^ 2) ^ d := by
    by_cases hu : |u| ≤ 1
    · linarith [pow_le_one₀ (n := k) (abs_nonneg u) hu, show (0 : ℝ) ≤ (u ^ 2) ^ d by positivity]
    · push Not at hu
      have h1 : |u| ^ k ≤ |u| ^ d := pow_le_pow_right₀ hu.le hkd
      have h2 : |u| ≤ u ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
      linarith [pow_le_pow_left₀ (abs_nonneg u) h2 d]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma tendsto_oscFun_zero (a b : ℝ[X]) :
    Tendsto (oscFun a b) (𝓝 (0 : ℝ)) (𝓝 0) := by
  obtain ⟨Ca, hCa, ha⟩ := abs_eval_le_const_mul_one_add_sq_pow a
  obtain ⟨Cb, hCb, hb⟩ := abs_eval_le_const_mul_one_add_sq_pow b
  let d := max a.natDegree b.natDegree
  let q : ℝ[X] := C 2 * (1 + X ^ d)
  have hglue : Tendsto (fun s : ℝ ↦ (Ca + Cb) * (q.eval (s ^ 2)⁻¹ * expNegInvGlue (s ^ 2)))
      (𝓝 (0 : ℝ)) (𝓝 0) := by
    have h0 := (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).comp
      (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
    simpa [mul_zero] using h0.const_mul (Ca + Cb)
  refine squeeze_zero_norm (fun s ↦ ?_) hglue
  rw [Real.norm_eq_abs, oscFun, abs_mul, abs_of_nonneg (expNegInvGlue.nonneg _)]
  have hpow_le : ∀ m : ℕ, m ≤ d → 1 + ((s⁻¹) ^ 2) ^ m ≤ 2 * (1 + ((s ^ 2)⁻¹) ^ d) := by
    intro m hm; rw [inv_pow]
    have hd_nn : 0 ≤ ((s ^ 2)⁻¹) ^ d := by positivity
    by_cases hs : (s ^ 2)⁻¹ ≤ 1
    · linarith [pow_le_one₀ (n := m) (by positivity : (0 : ℝ) ≤ (s ^ 2)⁻¹) hs]
    · push Not at hs; linarith [pow_le_pow_right₀ hs.le hm]
  have h1 : |a.eval s⁻¹ * Real.sin (s⁻¹ ^ 3) + b.eval s⁻¹ * Real.cos (s⁻¹ ^ 3)| ≤
      |a.eval s⁻¹| + |b.eval s⁻¹| := by
    calc _ ≤ |a.eval s⁻¹ * Real.sin (s⁻¹ ^ 3)| + |b.eval s⁻¹ * Real.cos (s⁻¹ ^ 3)| :=
          abs_add_le _ _
      _ = |a.eval s⁻¹| * |Real.sin (s⁻¹ ^ 3)| + |b.eval s⁻¹| * |Real.cos (s⁻¹ ^ 3)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a.eval s⁻¹| * 1 + |b.eval s⁻¹| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
      _ = |a.eval s⁻¹| + |b.eval s⁻¹| := by ring
  have h2 : |a.eval s⁻¹| + |b.eval s⁻¹| ≤ (Ca + Cb) * q.eval (s ^ 2)⁻¹ := by
    have ha' := (ha s⁻¹).trans
      (mul_le_mul_of_nonneg_left (hpow_le a.natDegree (le_max_left _ _)) hCa)
    have hb' := (hb s⁻¹).trans
      (mul_le_mul_of_nonneg_left (hpow_le b.natDegree (le_max_right _ _)) hCb)
    have hq : q.eval (s ^ 2)⁻¹ = 2 * (1 + ((s ^ 2)⁻¹) ^ d) := by simp [q]
    rw [hq]; linarith
  calc _ ≤ ((Ca + Cb) * q.eval (s ^ 2)⁻¹) * expNegInvGlue (s ^ 2) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (expNegInvGlue.nonneg _)
    _ = (Ca + Cb) * (q.eval (s ^ 2)⁻¹ * expNegInvGlue (s ^ 2)) := by ring

private lemma hasDerivAt_expNegInvGlue_sq {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ expNegInvGlue (t ^ 2)) (2 * s⁻¹ ^ 3 * expNegInvGlue (s ^ 2)) s := by
  have h1 : HasDerivAt expNegInvGlue ((s ^ 2)⁻¹ ^ 2 * expNegInvGlue (s ^ 2)) (s ^ 2) := by
    simpa only [eval_one, one_mul, derivative_one, sub_zero, mul_one, eval_pow, eval_X] using
      expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (1 : ℝ[X]) (s ^ 2)
  have h2 := h1.comp (h := fun t : ℝ ↦ t ^ 2) s (hasDerivAt_pow 2 s)
  refine h2.congr_deriv ?_
  field_simp [hs]; ring

private lemma hasDerivAt_oscFun (a b : ℝ[X]) (s : ℝ) :
    HasDerivAt (oscFun a b) (oscFun (oscDerivA a b) (oscDerivB a b) s) s := by
  by_cases hs : s = 0
  · subst hs
    have h0 : oscFun (oscDerivA a b) (oscDerivB a b) 0 = 0 := by simp [oscFun, expNegInvGlue.zero]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have hev : (fun t : ℝ ↦ t⁻¹ • (oscFun a b (0 + t) - oscFun a b 0)) =ᶠ[𝓝[≠] (0 : ℝ)]
        oscFun (X * a) (X * b) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      simp only [zero_add, oscFun, smul_eq_mul, eval_mul, eval_X, expNegInvGlue.zero,
        zero_pow (by norm_num : 2 ≠ 0), mul_zero, sub_zero]; ring
    exact ((tendsto_oscFun_zero (X * a) (X * b)).mono_left nhdsWithin_le_nhds).congr' hev.symm
  · have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(s⁻¹ ^ 2)) s :=
      (hasDerivAt_inv hs).congr_deriv (by rw [inv_pow])
    have hinv3 : HasDerivAt (fun t : ℝ ↦ t⁻¹ ^ 3) (-3 * s⁻¹ ^ 4) s :=
      (hinv.pow 3).congr_deriv (by ring)
    have ha_d : HasDerivAt (fun t : ℝ ↦ a.eval t⁻¹) (-(s⁻¹ ^ 2) * (derivative a).eval s⁻¹) s :=
      ((a.hasDerivAt s⁻¹).comp s hinv).congr_deriv (by ring)
    have hb_d : HasDerivAt (fun t : ℝ ↦ b.eval t⁻¹) (-(s⁻¹ ^ 2) * (derivative b).eval s⁻¹) s :=
      ((b.hasDerivAt s⁻¹).comp s hinv).congr_deriv (by ring)
    have hsin_d := (Real.hasDerivAt_sin (s⁻¹ ^ 3)).comp s hinv3
    have hcos_d := (Real.hasDerivAt_cos (s⁻¹ ^ 3)).comp s hinv3
    have hprod := ((ha_d.fun_mul hsin_d).fun_add (hb_d.fun_mul hcos_d)).fun_mul
      (hasDerivAt_expNegInvGlue_sq hs)
    refine hprod.congr_deriv ?_
    simp only [oscFun, oscDerivA, oscDerivB, Function.comp_apply, eval_add, eval_sub, eval_mul,
      eval_pow, eval_X, eval_C]; ring

private lemma contDiff_oscFun : ∀ (n : ℕ) (a b : ℝ[X]), ContDiff ℝ n (oscFun a b)
  | 0, a, b => contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_oscFun a b s).differentiableAt)
  | n + 1, a, b => by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_oscFun a b s).differentiableAt, by simp, ?_⟩
    rw [show deriv (oscFun a b) = oscFun (oscDerivA a b) (oscDerivB a b)
      from funext fun s ↦ (hasDerivAt_oscFun a b s).deriv]
    exact contDiff_oscFun n _ _

private lemma expNegInvGlue_sq_eq {s : ℝ} (hs : s ≠ 0) :
    expNegInvGlue (s ^ 2) = Real.exp (-1 / s ^ 2) := by
  rw [expNegInvGlue, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sq_pos_of_ne_zero hs)),
    neg_div, one_div]

private lemma flatUndulationCurv_eq_glue (s : ℝ) :
    flatUndulationCurv s = 2 * expNegInvGlue (s ^ 2) + oscFun 1 0 s := by
  rw [flatUndulationCurv_def, oscFun]
  split_ifs with hs
  · subst hs; simp [expNegInvGlue.zero]
  · simp only [eval_one, one_mul, eval_zero, zero_mul, add_zero, expNegInvGlue_sq_eq hs,
      one_div, inv_pow]; ring

private lemma contDiff_flatUndulationCurv : ContDiff ℝ ∞ flatUndulationCurv := by
  rw [show flatUndulationCurv = fun s ↦ 2 * expNegInvGlue (s ^ 2) + oscFun 1 0 s
    from funext flatUndulationCurv_eq_glue]
  exact (contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_id.pow 2))).add
    (contDiff_infty.mpr fun n ↦ contDiff_oscFun n 1 0)

private lemma flatUndulationCurv_pos {s : ℝ} (hs : s ≠ 0) : 0 < flatUndulationCurv s := by
  rw [flatUndulationCurv_def, ite_eq_right_iff.mpr fun h ↦ absurd h hs]
  exact mul_pos (Real.exp_pos _) (by linarith [Real.neg_one_le_sin (1 / s ^ 3)])

private noncomputable def flatUndulationAngle (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..s, flatUndulationCurv u

/-- Explicit $C^\infty$ unit-speed nowhere-locally-linear planar curve with an infinite-order flat
undulation point at $s = 0$, constructed by integrating `flatUndulationCurv`. -/
noncomputable def flatUndulationCurve (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![∫ u in (0 : ℝ)..s, Real.cos (flatUndulationAngle u),
    ∫ u in (0 : ℝ)..s, Real.sin (flatUndulationAngle u)]

/-- Definitional unfolding of `flatUndulationCurve`. -/
theorem flatUndulationCurve_def (s : ℝ) :
    flatUndulationCurve s =
      WithLp.toLp 2 ![∫ u in (0 : ℝ)..s, Real.cos (∫ t in (0 : ℝ)..u, flatUndulationCurv t),
        ∫ u in (0 : ℝ)..s, Real.sin (∫ t in (0 : ℝ)..u, flatUndulationCurv t)] := by rfl

private lemma hasDerivAt_flatUndulationAngle (s : ℝ) :
    HasDerivAt flatUndulationAngle (flatUndulationCurv s) s :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_flatUndulationCurv.continuous.intervalIntegrable 0 s)
    (contDiff_flatUndulationCurv.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_flatUndulationCurv.continuous.continuousAt

private lemma contDiff_flatUndulationAngle : ContDiff ℝ ∞ flatUndulationAngle := by
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero =>
    exact contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_flatUndulationAngle s).differentiableAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_flatUndulationAngle s).differentiableAt, by simp, ?_⟩
    rw [show deriv flatUndulationAngle = flatUndulationCurv
      from funext fun s ↦ (hasDerivAt_flatUndulationAngle s).deriv]
    exact contDiff_flatUndulationCurv.of_le (by simp : (k : ℕ∞ω) ≤ ∞)

private lemma hasDerivAt_flatUndulationCurve (s : ℝ) :
    HasDerivAt flatUndulationCurve
      (WithLp.toLp 2 ![Real.cos (flatUndulationAngle s), Real.sin (flatUndulationAngle s)]) s := by
  have hc : Continuous (fun u ↦ Real.cos (flatUndulationAngle u)) :=
    Real.continuous_cos.comp contDiff_flatUndulationAngle.continuous
  have hs : Continuous (fun u ↦ Real.sin (flatUndulationAngle u)) :=
    Real.continuous_sin.comp contDiff_flatUndulationAngle.continuous
  exact hasDerivAt_toLp2
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt)
    (intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 s)
      (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt)

/-- `flatUndulationCurve` is $C^\infty$ on all of `ℝ`. -/
theorem contDiff_flatUndulationCurve : ContDiff ℝ ∞ flatUndulationCurve := by
  refine contDiff_infty.mpr fun n ↦ ?_
  cases n with
  | zero =>
    exact contDiff_zero.mpr
      (Differentiable.continuous fun s ↦ (hasDerivAt_flatUndulationCurve s).differentiableAt)
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_flatUndulationCurve s).differentiableAt, by simp, ?_⟩
    rw [show deriv flatUndulationCurve = fun s ↦ (WithLp.toLp 2
        ![Real.cos (flatUndulationAngle s), Real.sin (flatUndulationAngle s)] :
          EuclideanSpace ℝ (Fin 2))
      from funext fun s ↦ (hasDerivAt_flatUndulationCurve s).deriv]
    exact (contDiff_toLp2 (Real.contDiff_cos.comp contDiff_flatUndulationAngle)
      (Real.contDiff_sin.comp contDiff_flatUndulationAngle)).of_le (by simp : (k : ℕ∞ω) ≤ ∞)

/-- `flatUndulationCurve` is unit-speed everywhere. -/
theorem isUnitSpeedAt_flatUndulationCurve (s : ℝ) : IsUnitSpeedAt flatUndulationCurve s := by
  rw [isUnitSpeedAt_iff, (hasDerivAt_flatUndulationCurve s).deriv,
    ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (flatUndulationAngle s) * Real.cos (flatUndulationAngle s) +
      Real.sin (flatUndulationAngle s) * Real.sin (flatUndulationAngle s) = 1 by
    linarith [Real.sin_sq_add_cos_sq (flatUndulationAngle s)], Real.sqrt_one]

/-- The signed curvature of `flatUndulationCurve` equals `flatUndulationCurv` everywhere. -/
theorem planarSignedCurvature_flatUndulationCurve (s : ℝ) :
    EuclideanGeometry.planarSignedCurvature flatUndulationCurve s = flatUndulationCurv s := by
  have hd1 : deriv flatUndulationCurve = fun t ↦ (WithLp.toLp 2
      ![Real.cos (flatUndulationAngle t), Real.sin (flatUndulationAngle t)] :
        EuclideanSpace ℝ (Fin 2)) :=
    funext fun t ↦ (hasDerivAt_flatUndulationCurve t).deriv
  have hd2 : deriv (deriv flatUndulationCurve) s = WithLp.toLp 2
      ![-Real.sin (flatUndulationAngle s) * flatUndulationCurv s,
        Real.cos (flatUndulationAngle s) * flatUndulationCurv s] := by
    rw [hd1]
    exact (hasDerivAt_toLp2
      ((Real.hasDerivAt_cos (flatUndulationAngle s)).comp s (hasDerivAt_flatUndulationAngle s))
      ((Real.hasDerivAt_sin (flatUndulationAngle s)).comp s
        (hasDerivAt_flatUndulationAngle s))).deriv
  have hnorm : ‖deriv flatUndulationCurve s‖ = 1 :=
    (isUnitSpeedAt_iff _ _).mp (isUnitSpeedAt_flatUndulationCurve s)
  rw [EuclideanGeometry.planarSignedCurvature_def, hnorm, one_pow, div_one, hd2,
    (hasDerivAt_flatUndulationCurve s).deriv, EuclideanGeometry.planarCross_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show Real.cos (flatUndulationAngle s) *
        (Real.cos (flatUndulationAngle s) * flatUndulationCurv s) -
      Real.sin (flatUndulationAngle s) *
        (-Real.sin (flatUndulationAngle s) * flatUndulationCurv s) =
      (Real.sin (flatUndulationAngle s) ^ 2 + Real.cos (flatUndulationAngle s) ^ 2) *
        flatUndulationCurv s by ring, Real.sin_sq_add_cos_sq, one_mul]

/-- `flatUndulationCurve` has an undulation point at $s = 0$. -/
theorem isUndulationAt_flatUndulationCurve : IsUndulationAt flatUndulationCurve 0 := by
  rw [isUndulationAt_def]
  refine ⟨(isUnitSpeedAt_flatUndulationCurve 0).isRegularAt,
    by rw [planarSignedCurvature_flatUndulationCurve, flatUndulationCurv_def]; simp, Or.inl ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [planarSignedCurvature_flatUndulationCurve]
  exact flatUndulationCurv_pos ht

/-- `flatUndulationCurve` is nowhere locally a straight line. -/
theorem not_locally_linear_flatUndulationCurve (s : ℝ) :
    ¬ ∀ᶠ u in 𝓝 s, EuclideanGeometry.planarSignedCurvature flatUndulationCurve u = 0 := by
  intro h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp h
  by_cases hs : s = 0
  · subst hs
    have h0 := hball (show dist (δ / 2) 0 < δ by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    rw [planarSignedCurvature_flatUndulationCurve] at h0
    exact (flatUndulationCurv_pos (half_pos hδ).ne').ne' h0
  · have h0 := hball (by simp [hδ] : dist s s < δ)
    rw [planarSignedCurvature_flatUndulationCurve] at h0
    exact (flatUndulationCurv_pos hs).ne' h0

private lemma deriv_flatUndulationCurv_pos_arg {s : ℝ} (hs : 0 < s) :
    deriv flatUndulationCurv s =
      s⁻¹ ^ 4 * Real.exp (-1 / s ^ 2) *
        (2 * s * (2 + Real.sin (1 / s ^ 3)) - 3 * Real.cos (1 / s ^ 3)) := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hd_tot := ((hasDerivAt_expNegInvGlue_sq hs_ne).const_mul (2 : ℝ)).fun_add
    (hasDerivAt_oscFun 1 0 s)
  rw [show flatUndulationCurv = fun t ↦ 2 * expNegInvGlue (t ^ 2) + oscFun 1 0 t
    from funext flatUndulationCurv_eq_glue, hd_tot.deriv]
  simp only [oscFun, oscDerivA, oscDerivB, eval_add, eval_sub, eval_mul, eval_pow, eval_X,
    eval_C, eval_one, eval_zero, derivative_one, derivative_zero, expNegInvGlue_sq_eq hs_ne,
    one_div, inv_pow]
  field_simp [hs_ne]; ring

private lemma rpow_third_inv_props {x : ℝ} (hx : 0 < x) :
    0 < (x ^ (1 / 3 : ℝ))⁻¹ ∧ ((x ^ (1 / 3 : ℝ))⁻¹)⁻¹ ^ 3 = x := by
  refine ⟨inv_pos.mpr (Real.rpow_pos_of_pos hx _), ?_⟩
  rw [inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

/-- **Disproof 3 — Theorem 3.2(i) fails without finite-order curvature vanishing**:
`flatUndulationCurve` is $C^\infty$, unit-speed, nowhere locally a straight line, and has an
undulation point at $s = 0$, yet `sesParam flatUndulationCurve` admits no continuous extension
across $s = 0$ (it is unbounded in every punctured neighborhood of $0$). -/
theorem errata_thm_3_2_i_flat_undulation_unbounded :
    ¬ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContinuousAt γ 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℝ), γ s = sesParam flatUndulationCurve s := by
  rintro ⟨γ, hγ_cont, hγ_eq⟩
  obtain ⟨δ₁, hδ₁, hball_eq⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hγ_eq)
  obtain ⟨δ₂, hδ₂, hball_γ⟩ := Metric.eventually_nhds_iff.mp
    (hγ_cont.eventually (Metric.ball_mem_nhds (γ 0) zero_lt_one))
  obtain ⟨δ₃, hδ₃, hball_f⟩ := Metric.eventually_nhds_iff.mp
    (contDiff_flatUndulationCurve.continuous.continuousAt.eventually
      (Metric.ball_mem_nhds (flatUndulationCurve 0) zero_lt_one))
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hδ₃)
  let B := ‖γ 0‖ + ‖flatUndulationCurve 0‖ + 3
  have hB : 3 ≤ B := by dsimp [B]; linarith [norm_nonneg (γ 0), norm_nonneg (flatUndulationCurve 0)]
  let M := max (1 / δ) (max 4 (3 * B)) + 1
  have hM_gt_invδ : 1 / δ < M := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hM_gt_4 : 4 < M :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hM_gt_3B : 3 * B < M :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  have hM_pos : 0 < M := by linarith
  let k : ℕ := Nat.ceil (M ^ 3) + 1
  have hk_gt : M ^ 3 < (k : ℝ) := by
    have h1 : M ^ 3 ≤ (Nat.ceil (M ^ 3) : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = (Nat.ceil (M ^ 3) : ℝ) + 1 := by simp [k]
    linarith
  have hk_pos : (0 : ℝ) < k := by positivity
  have hx_pos : 0 < 2 * (k : ℝ) * Real.pi := by positivity
  have hy_pos : 0 < (2 * (k : ℝ) + 1) * Real.pi := by positivity
  let a := (((2 * (k : ℝ) + 1) * Real.pi) ^ (1 / 3 : ℝ))⁻¹
  let b := ((2 * (k : ℝ) * Real.pi) ^ (1 / 3 : ℝ))⁻¹
  obtain ⟨ha_pos, ha_cube⟩ := rpow_third_inv_props hy_pos
  obtain ⟨hb_pos, hb_cube⟩ := rpow_third_inv_props hx_pos
  have hab : a < b := inv_strictAnti₀ (Real.rpow_pos_of_pos hx_pos _)
    (Real.rpow_lt_rpow hx_pos.le (by linarith [Real.pi_pos]) (by norm_num))
  have hb_lt_invM : b < M⁻¹ := by
    have hM3_lt : M ^ 3 < 2 * (k : ℝ) * Real.pi := by nlinarith [Real.two_le_pi]
    refine inv_strictAnti₀ hM_pos ?_
    by_contra hle; push Not at hle
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hx_pos.le _) hle 3
    rw [← inv_inv ((2 * (k : ℝ) * Real.pi) ^ (1 / 3 : ℝ))] at h1
    change (b⁻¹) ^ 3 ≤ M ^ 3 at h1; rw [hb_cube] at h1; linarith
  have hb_lt_quarter : b < 1 / 4 := lt_trans hb_lt_invM
    (by rw [one_div]; exact inv_strictAnti₀ (by norm_num) hM_gt_4)
  have hb_lt_δ : b < δ := lt_trans hb_lt_invM
    (by simpa [one_div] using inv_strictAnti₀ (one_div_pos.mpr hδ) hM_gt_invδ)
  have hda_pos : 0 < deriv flatUndulationCurv a := by
    have ha3 : 1 / a ^ 3 = (2 * (k : ℝ) + 1) * Real.pi := by rw [one_div, ← inv_pow, ha_cube]
    rw [deriv_flatUndulationCurv_pos_arg ha_pos, ha3]
    have hsin : Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 := by
      rw [show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    have hcos : Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
      rw [show (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_pi]
    rw [hsin, hcos]
    exact mul_pos (mul_pos (pow_pos (inv_pos.mpr ha_pos) 4) (Real.exp_pos _)) (by linarith)
  have hdb_neg : deriv flatUndulationCurv b < 0 := by
    have hb3 : 1 / b ^ 3 = 2 * (k : ℝ) * Real.pi := by rw [one_div, ← inv_pow, hb_cube]
    rw [deriv_flatUndulationCurv_pos_arg hb_pos, hb3]
    have hsin : Real.sin (2 * (k : ℝ) * Real.pi) = 0 := by
      rw [show 2 * (k : ℝ) * Real.pi = 0 + (k : ℕ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    have hcos : Real.cos (2 * (k : ℝ) * Real.pi) = 1 := by
      rw [show 2 * (k : ℝ) * Real.pi = 0 + (k : ℕ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.cos_zero]
    rw [hsin, hcos]
    exact mul_neg_of_pos_of_neg (mul_pos (pow_pos (inv_pos.mpr hb_pos) 4) (Real.exp_pos _))
      (by linarith)
  obtain ⟨t, ht_mem, hdt⟩ := intermediate_value_Icc' hab.le
    (contDiff_deriv_infty contDiff_flatUndulationCurv).continuous.continuousOn
    ⟨hdb_neg.le, hda_pos.le⟩
  have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht_mem.1
  have ht_le_b : t ≤ b := ht_mem.2
  have hdist_t : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact lt_of_le_of_lt ht_le_b hb_lt_δ
  have hγ_t : γ t = sesParam flatUndulationCurve t :=
    hball_eq (lt_of_lt_of_le hdist_t (min_le_left _ _)) ht_pos.ne'
  have hγ_bd : ‖γ t‖ < ‖γ 0‖ + 1 := by
    have h1 : dist (γ t) (γ 0) < 1 :=
      hball_γ (lt_of_lt_of_le hdist_t ((min_le_right _ _).trans (min_le_left _ _)))
    rw [dist_eq_norm] at h1; linarith [norm_sub_norm_le (γ t) (γ 0)]
  have hf_bd : ‖flatUndulationCurve t‖ < ‖flatUndulationCurve 0‖ + 1 := by
    have h1 : dist (flatUndulationCurve t) (flatUndulationCurve 0) < 1 :=
      hball_f (lt_of_lt_of_le hdist_t ((min_le_right _ _).trans (min_le_right _ _)))
    rw [dist_eq_norm] at h1
    linarith [norm_sub_norm_le (flatUndulationCurve t) (flatUndulationCurve 0)]
  have hκt_pos : 0 < flatUndulationCurv t := flatUndulationCurv_pos ht_pos.ne'
  have hdρ : deriv (radiusOfCurvature flatUndulationCurve) t = 0 := by
    rw [show radiusOfCurvature flatUndulationCurve = flatUndulationCurv⁻¹ from funext fun u ↦ by
      rw [radiusOfCurvature_def, planarSignedCurvature_flatUndulationCurve]; rfl]
    rw [((contDiff_flatUndulationCurv.differentiable (by simp) t).hasDerivAt.inv hκt_pos.ne').deriv,
      hdt, neg_zero, zero_div]
  have hnorm_ses : ‖sesParam flatUndulationCurve t - flatUndulationCurve t‖ =
      (flatUndulationCurv t)⁻¹ := by
    rw [sesParam_def, hdρ]
    simp only [mul_zero, neg_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_smul,
      div_one, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, radiusOfCurvature_def,
      planarSignedCurvature_flatUndulationCurve, abs_of_pos (inv_pos.mpr hκt_pos),
      EuclideanGeometry.norm_planarUnitNormal ((isRegularAt_iff _ _).mp
        (isUnitSpeedAt_flatUndulationCurve t).isRegularAt), mul_one]
  have hκt_le : flatUndulationCurv t ≤ 3 * t ^ 2 := by
    rw [flatUndulationCurv_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht_pos.ne']
    have hexp : Real.exp (-1 / t ^ 2) ≤ t ^ 2 := by
      have h2 := inv_anti₀ (one_div_pos.mpr (sq_pos_of_pos ht_pos))
        (by linarith [Real.add_one_le_exp (1 / t ^ 2)] : 1 / t ^ 2 ≤ Real.exp (1 / t ^ 2))
      simpa [Real.exp_neg, neg_div, one_div] using h2
    nlinarith [Real.sin_le_one (1 / t ^ 3), Real.neg_one_le_sin (1 / t ^ 3),
      Real.exp_pos (-1 / t ^ 2)]
  have h3t2_lt : 3 * t ^ 2 < B⁻¹ := by
    have ht_lt_invM : t < M⁻¹ := lt_of_le_of_lt ht_le_b hb_lt_invM
    have ht_lt_1 : t < 1 := lt_trans (lt_of_le_of_lt ht_le_b hb_lt_quarter) (by norm_num)
    have hinv_lt : M⁻¹ < (3 * B)⁻¹ := inv_strictAnti₀ (by linarith) hM_gt_3B
    have h3inv : 3 * (3 * B)⁻¹ = B⁻¹ := by field_simp [show B ≠ 0 by linarith]
    nlinarith
  have hinv_gt : B < (flatUndulationCurv t)⁻¹ := by
    have h1 : (3 * t ^ 2)⁻¹ ≤ (flatUndulationCurv t)⁻¹ := inv_anti₀ hκt_pos hκt_le
    have h2 : (B⁻¹)⁻¹ < (3 * t ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) h3t2_lt
    rw [inv_inv] at h2; linarith
  have htri : ‖sesParam flatUndulationCurve t - flatUndulationCurve t‖ ≤
      ‖γ t‖ + ‖flatUndulationCurve t‖ := by
    rw [← hγ_t]; exact norm_sub_le (γ t) (flatUndulationCurve t)
  rw [hnorm_ses] at htri; dsimp [B] at hinv_gt; linarith

end DisproofTheorem32i

/-! ### Section 5: Disproof 4 — Proof Eq. (3.2) Denominator Typo -/

section DisproofEq32

/-- **Disproof 4 — Proof eq. (3.2) denominator typo fails**: for the canonical cusp
`cuspModel t = (t^2, t^3)` at $t = 2$, the second coordinate of `sesParamRational cuspModel 2`
does not match the literal printed formula in `\eqref{eq:SEScuspEq}` (eq. (3.2)), which has
$4 + 81 t^2 + 324 t^2$ in the denominator instead of $4 + 81 t^2 + 324 t^4$. -/
theorem errata_eq_3_2_literal_denom_false :
    sesParamRational cuspModel 2 1 ≠
      (2 : ℝ) ^ 3 * (4 - 27 * (2 : ℝ) ^ 2 + 81 * (2 : ℝ) ^ 4) /
        (4 + 81 * (2 : ℝ) ^ 2 + 324 * (2 : ℝ) ^ 2) := by
  rw [sesParamRational_cuspModel (by norm_num : (2 : ℝ) ≠ 0), cuspModelSES_def]
  simp only [Matrix.cons_val_one]
  norm_num

end DisproofEq32

end Papers.arxiv_2107_08605
