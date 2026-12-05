module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02663.ModifiedBesselKPuiseux

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Section 3: Asymptotic Expansions of `\mathcal{K}_n`, Errata, and Table 2 Bounds

This module completes Section 3 of R. B. Paris, *Asymptotics of some integrals involving modified
Bessel and hyper-Bessel functions* (`arXiv:2102.02663`, `main.tex` L198–295):

- Case `\nu = 2/3` (`\ref{e42}`): `sec3CoeffB_twoThirds`, `psiK_two_thirds_asymptotic`,
  `invPsiK_two_thirds_asymptotic`, `mathcalK_two_thirds_asymptotic`, and formal errata refutations
  `printed_psiK_two_thirds_e221_false` (`main.tex:221`) and
  `printed_invPsiK_two_thirds_e223_false` (`main.tex:223`).
- Case `\nu = 6/5` (`\ref{e43}`): `sec3CoeffB_sixFifths`, `deriv_invPsiK_six_fifths_asymptotic`,
  repaired `mathcalK_six_fifths_asymptotic`, and formal erratum refutation `printed_e43_false`
  (`main.tex:265`).
- Case `\nu = 4/3` (`\ref{e44}`): `sec3CoeffB_fourThirds`, `deriv_invPsiK_four_thirds_asymptotic`,
  and `mathcalK_four_thirds_asymptotic`.
- Verified Gamma bounds (`StirlingGamma`) and Table 2 numerical enclosures for `B_0 .. B_6(\nu)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2102_02663

/-! ### 1. Case `\nu = 2 / 3` (`\ref{e42}`) and Errata (`main.tex:221, 223`) -/

private def sec3LogPolyTwoThirds : List (List (ℤ × ℕ)) :=
  [ [], [], [], [(1, 1)], [(0, 1), (1, 1)], [], [(3, 4)], [], [(0, 1), (0, 1), (-1, 2)],
    [], [(0, 1), (-3, 5)], [], [(-27, 128), (0, 1), (0, 1), (1, 3)] ]

private def sec3InvPolyTwoThirds : List (List (ℤ × ℕ)) :=
  [ [], [(1, 1)], [(0, 1), (-1, 3)], [(0, 1), (0, 1), (1, 3)],
    [(-1, 4), (0, 1), (0, 1), (-35, 81)], [(0, 1), (2, 3), (0, 1), (0, 1), (154, 243)],
    [(0, 1), (0, 1), (-4, 3), (0, 1), (0, 1), (-1, 1)],
    [(5, 16), (0, 1), (0, 1), (215, 81), (0, 1), (0, 1), (10868, 6561)] ]

/-- Derivative series polynomial `D_{2/3}(u) = \sum_{k=0}^6 B_k(2/3) u^k`. -/
@[expose] def sec3DerivPolyTwoThirds : List (List (ℤ × ℕ)) :=
  [ [(1, 1)], [(0, 1), (-4, 3)], [(0, 1), (0, 1), (20, 9)], [(-3, 2), (0, 1), (0, 1), (-4, 1)],
    [(0, 1), (35, 6), (0, 1), (0, 1), (1820, 243)],
    [(0, 1), (0, 1), (-142, 9), (0, 1), (0, 1), (-10472, 729)],
    [(27, 8), (0, 1), (0, 1), (39, 1), (0, 1), (0, 1), (28, 1)] ]

/-- Exact coefficient `B_k(2/3)` for `\nu = 2/3` (`main.tex:227`, Table 2). -/
def sec3CoeffB_twoThirds (k : ℕ) : ℝ :=
  evalQPoly (sec3ConnConst (2 / 3)) (sec3DerivPolyTwoThirds.getD k [])

/-- Unfolds `sec3CoeffB_twoThirds`. -/
theorem sec3CoeffB_twoThirds_def :
    sec3CoeffB_twoThirds = fun k ↦
      evalQPoly (sec3ConnConst (2 / 3)) (sec3DerivPolyTwoThirds.getD k []) := by rfl

/-- Pointwise evaluation of `sec3CoeffB_twoThirds`. -/
@[simp, grind =]
theorem sec3CoeffB_twoThirds_apply (k : ℕ) :
    sec3CoeffB_twoThirds k =
      evalQPoly (sec3ConnConst (2 / 3)) (sec3DerivPolyTwoThirds.getD k []) := by rfl

/-- Closed-form values of `B_0(2/3), \dots, B_6(2/3)` in terms of `c = g_{2/3} 2^{-4/3}`. -/
theorem sec3CoeffB_twoThirds_closed_forms :
    let c := sec3ConnConst (2 / 3)
    sec3CoeffB_twoThirds 0 = 1 ∧ sec3CoeffB_twoThirds 1 = -(4 / 3) * c ∧
      sec3CoeffB_twoThirds 2 = 20 / 9 * c ^ 2 ∧
      sec3CoeffB_twoThirds 3 = -(3 / 2) - 4 * c ^ 3 ∧
      sec3CoeffB_twoThirds 4 = 35 / 6 * c + 1820 / 243 * c ^ 4 ∧
      sec3CoeffB_twoThirds 5 = -(142 / 9) * c ^ 2 - 10472 / 729 * c ^ 5 ∧
      sec3CoeffB_twoThirds 6 = 27 / 8 + 39 * c ^ 3 + 28 * c ^ 6 := by
  dsimp only; simp only [sec3CoeffB_twoThirds_apply, sec3DerivPolyTwoThirds,
    List.getD_cons_zero, List.getD_cons_succ, evalQPoly_cons, evalQPoly_nil, qVal_apply]
  simp only [qDen_apply]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> ring

private lemma two_thirds_qVal : qVal (2, 3) = (2 / 3 : ℝ) := by
  rw [qVal_pair _ (by decide)]; norm_num

private lemma two_thirds_sin_ne_zero : Real.sin (Real.pi * (2 / 3 : ℝ)) ≠ 0 := by
  rw [show Real.pi * (2 / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]
  exact div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero

private lemma two_thirds_log_eq13 :
    eqModBPoly 13 (qlBPoly (2, 3) 3 4 13) sec3LogPolyTwoThirds = true := by decide

private lemma two_thirds_log_eq10 :
    eqModBPoly 10 (qlBPoly (2, 3) 3 4 10) sec3LogPolyTwoThirds = true := by decide

private lemma two_thirds_L_head :
    eqModBPoly 4 sec3LogPolyTwoThirds (monomBPoly 3 (1, 1)) = true := by decide

private lemma two_thirds_P_lin :
    eqModBPoly 2 sec3InvPolyTwoThirds [[], [(1, 1)]] = true := by decide

private lemma two_thirds_LP :
    eqModBPoly 10 (truncCompAux 10 sec3InvPolyTwoThirds sec3LogPolyTwoThirds)
      (monomBPoly 3 (1, 1)) = true := by decide

private lemma two_thirds_LD :
    eqModBPoly 9
      (truncMulBPoly 9 (truncCompAux 9 sec3InvPolyTwoThirds (derivBPoly sec3LogPolyTwoThirds))
        sec3DerivPolyTwoThirds)
      (scaleBPoly [(3, 1)] (truncPowBPoly 9 sec3InvPolyTwoThirds 2)) = true := by decide

private lemma not_isLittleO_const_mul_rpow {c α : ℝ} (hc : c ≠ 0) {F : Filter ℝ} [F.NeBot]
    (hpos : ∀ᶠ x in F, 0 < x) :
    ¬ ((fun x : ℝ ↦ c * x ^ α) =o[F] (fun x ↦ x ^ α)) := by
  intro ho; rw [Asymptotics.isLittleO_iff] at ho
  obtain ⟨x, hx0, hbd⟩ := (hpos.and (ho (half_pos (abs_pos.mpr hc)))).exists
  have hxp : 0 < x ^ α := Real.rpow_pos_of_pos hx0 α
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hxp] at hbd
  linarith [le_of_mul_le_mul_right hbd hxp, abs_pos.mpr hc]

private lemma div_two_rpow_eq {x : ℝ} (hx : 0 ≤ x) (α : ℝ) :
    (x / 2) ^ α = (2 : ℝ) ^ (-α) * x ^ α := by
  rw [Real.div_rpow hx zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, mul_comm]

private lemma tendsto_rpow_inv_three :
    Tendsto (fun t : ℝ ↦ t ^ ((3 : ℝ)⁻¹)) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa using tendsto_rpow_inv_nhdsGT_zero (p := 3) (by omega)

private lemma isBigO_pow_of_le {a b : ℕ} (hab : a ≤ b) :
    (fun y : ℝ ↦ y ^ b) =O[𝓝 0] (fun y ↦ y ^ a) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg y) hy.le hab

/-- True expansion of `\psi_K(x)` for `\nu = 2/3` (`main.tex:221` repaired at `x^{8/3}`), valid
through `x^4` with remainder `O(x^{13/3})`. -/
theorem psiK_two_thirds_asymptotic :
    (fun x : ℝ ↦ psiK (2 / 3) x -
      (x + besselKConnFactor (2 / 3) * (x / 2) ^ (4 / 3 : ℝ) + 3 / 4 * x ^ 2 -
        (1 / 2) * besselKConnFactor (2 / 3) ^ 2 * (x / 2) ^ (8 / 3 : ℝ) -
        (12 / 5) * besselKConnFactor (2 / 3) * (x / 2) ^ (10 / 3 : ℝ) +
        (-(27 / 128) + 1 / 48 * besselKConnFactor (2 / 3) ^ 3) * x ^ 4)) =O[𝓝[>] 0]
      (fun x ↦ x ^ (13 / 3 : ℝ)) := by
  have hlog := bPoly_log_isBigO_of_eqMod (ν := (2, 3)) (by rw [two_thirds_qVal]; norm_num)
    (by rw [two_thirds_qVal]; exact two_thirds_sin_ne_zero) (p := 3) (m := 4) (N := 13)
    (by omega) (by omega) (by omega) two_thirds_log_eq13
  refine (hlog.comp_tendsto (tendsto_rpow_inv_three.mono_right nhdsWithin_le_nhds)).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    have hx3 : (x ^ ((3 : ℝ)⁻¹)) ^ 3 = x := Real.rpow_inv_natCast_pow hx.le (by norm_num)
    have h4 : sec3ExtIntegrand (2 / 3) 3 4 (x ^ ((3 : ℝ)⁻¹)) = mathcalKIntegrand (2 / 3) x := by
      have h := sec3ExtIntegrand_eq_mathcalKIntegrand two_thirds_sin_ne_zero
        (p := 3) (m := 4) (y := x ^ ((3 : ℝ)⁻¹)) (by norm_num) (Real.rpow_pos_of_pos hx _)
      rwa [hx3] at h
    rw [two_thirds_qVal, h4, ← psiK_eq_log_mathcalKIntegrand (by norm_num) hx]
    have h2_4 : ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ 3 = 1 / 16 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show -(4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -4 by norm_num, Real.rpow_neg zero_le_two]; norm_num
    have hx2_10 : (x / 2) ^ (10 / 3 : ℝ) =
        (2 : ℝ) ^ (-(4 / 3 : ℝ)) * (1 / 4 : ℝ) * x ^ (10 / 3 : ℝ) := by
      rw [div_two_rpow_eq hx.le, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-(2 : ℝ)) by norm_num,
        ← Real.rpow_add zero_lt_two, show -(4 / 3 : ℝ) + -2 = -(10 / 3 : ℝ) by norm_num]
    rw [bPolyToPoly_eval_eq_sum]
    simp only [sec3LogPolyTwoThirds, List.length_cons, List.length_nil, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      List.getD_cons_zero, List.getD_cons_succ, evalQPoly_cons, evalQPoly_nil, qVal_apply,
      show (3 : ℝ)⁻¹ = ((3 : ℕ) : ℝ)⁻¹ by norm_num, rpow_inv_nat_pow_eq hx 3]
    simp only [qDen_apply]; norm_num
    set g := Real.Gamma (-(2 / 3)) / Real.Gamma (2 / 3)
    rw [div_two_rpow_eq hx.le (4 / 3), div_two_rpow_eq hx.le (8 / 3), hx2_10,
      show (2 : ℝ) ^ (-(8 / 3 : ℝ)) = ((2 : ℝ) ^ (-(4 / 3 : ℝ))) ^ 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; norm_num]
    linear_combination (1 / 3 * g ^ 3 * x ^ 4) * h2_4
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    dsimp only [Function.comp_apply]
    rw [show (3 : ℝ)⁻¹ = ((3 : ℕ) : ℝ)⁻¹ by norm_num, rpow_inv_nat_pow_eq hx 3 13]; norm_num

/-- Erratum witness (`main.tex:221`): the printed `-g^2 (x/2)^{8/3}` term (missing the factor `1/2`)
is false as `x \to 0^+`. -/
theorem printed_psiK_two_thirds_e221_false :
    ¬ ((fun x : ℝ ↦ psiK (2 / 3) x -
        (x + besselKConnFactor (2 / 3) * (x / 2) ^ (4 / 3 : ℝ) + 3 / 4 * x ^ 2 -
          besselKConnFactor (2 / 3) ^ 2 * (x / 2) ^ (8 / 3 : ℝ))) =o[𝓝[>] 0]
        (fun x ↦ x ^ (8 / 3 : ℝ))) := by
  intro hprinted
  let g := besselKConnFactor (2 / 3)
  have htail1 : (fun x : ℝ ↦ (x / 2) ^ (10 / 3 : ℝ)) =o[𝓝[>] 0] (fun x ↦ x ^ (8 / 3 : ℝ)) :=
    ((isLittleO_rpow_nhdsGT_of_lt (by norm_num : (8 / 3 : ℝ) < 10 / 3)).const_mul_left
      ((2 : ℝ) ^ (-(10 / 3 : ℝ)))).congr'
      (eventually_nhdsWithin_of_forall fun _ (hx : 0 < _) ↦ (div_two_rpow_eq hx.le _).symm)
      EventuallyEq.rfl
  have htrue : (fun x : ℝ ↦ psiK (2 / 3) x -
      (x + g * (x / 2) ^ (4 / 3 : ℝ) + 3 / 4 * x ^ 2 -
        1 / 2 * g ^ 2 * (x / 2) ^ (8 / 3 : ℝ))) =o[𝓝[>] 0] (fun x ↦ x ^ (8 / 3 : ℝ)) := by
    refine ((psiK_two_thirds_asymptotic.trans_isLittleO
      (isLittleO_rpow_nhdsGT_of_lt (by norm_num : (8 / 3 : ℝ) < 13 / 3))).add
      ((htail1.const_mul_left (-(12 / 5 : ℝ) * g)).add
        ((isLittleO_rpow_nhdsGT_of_lt (by norm_num : (8 / 3 : ℝ) < 4)).const_mul_left
          (-(27 / 128 : ℝ) + 1 / 48 * g ^ 3)))).congr'
      (eventually_nhdsWithin_of_forall fun x _ ↦ by
        dsimp only [g]; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring)
      EventuallyEq.rfl
  have hc0 : -((1 / 2 : ℝ) * g ^ 2 * (2 : ℝ) ^ (-(8 / 3 : ℝ))) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2
      (besselKConnFactor_ne_zero two_thirds_sin_ne_zero)))
      (Real.rpow_pos_of_pos zero_lt_two _).ne')
  refine not_isLittleO_const_mul_rpow hc0 (F := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin (α := 8 / 3) ?_
  exact (htrue.sub hprinted).congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ by
    dsimp only [g]; rw [div_two_rpow_eq hx.le (8 / 3)]; norm_num; ring) EventuallyEq.rfl

/-- True inverse series expansion of `invPsiK (2/3) \tau` (`main.tex:223` repaired at `\tau^2`),
valid through `\tau^{7/3}` with remainder `O(\tau^{8/3})`. -/
theorem invPsiK_two_thirds_asymptotic :
    (fun τ : ℝ ↦ invPsiK (2 / 3) τ -
      (τ - besselKConnFactor (2 / 3) * τ ^ (4 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ) +
        besselKConnFactor (2 / 3) ^ 2 * τ ^ (5 / 3 : ℝ) / (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) +
        (-(besselKConnFactor (2 / 3) ^ 3 / 8) - 3 / 4) * τ ^ (2 : ℝ) +
        5 * besselKConnFactor (2 / 3) / (648 * (2 : ℝ) ^ (1 / 3 : ℝ)) *
          (13 * besselKConnFactor (2 / 3) ^ 3 + 162) * τ ^ (7 / 3 : ℝ))) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ (8 / 3 : ℝ)) := by
  have hy := sec3_puiseux_y_sub_poly_isBigO (ν := (2, 3)) (by rw [two_thirds_qVal]; norm_num)
    (by rw [two_thirds_qVal]; exact two_thirds_sin_ne_zero) (p := 3) (m := 4) (K := 7) (by omega)
    (by rw [two_thirds_qVal]; norm_num) (by omega) two_thirds_log_eq10 two_thirds_L_head
    two_thirds_P_lin two_thirds_LP
  rw [two_thirds_qVal, show (7 + 1 : ℕ) = 8 from rfl] at hy
  let c := sec3ConnConst (2 / 3)
  let P := bPolyToPoly c sec3InvPolyTwoThirds
  let X3_b : List (List (ℤ × ℕ)) :=
    [ [], [], [], [(1, 1)], [(0, 1), (-1, 1)], [(0, 1), (0, 1), (4, 3)],
      [(-3, 4), (0, 1), (0, 1), (-2, 1)], [(0, 1), (5, 2), (0, 1), (0, 1), (260, 81)] ]
  let y : ℝ → ℝ := fun u ↦ (invPsiK (2 / 3) (u ^ 3)) ^ ((3 : ℝ)⁻¹)
  obtain ⟨_, hP_bd, _⟩ := poly_linear_bd c two_thirds_P_lin
  have hy_bd : y =O[𝓝[>] 0] (fun u ↦ u) :=
    (((hy.trans ((isBigO_pow_of_le (by omega : 1 ≤ 8)).mono nhdsWithin_le_nhds)).congr_right
      fun _ ↦ pow_one _).add hP_bd).congr_left fun _ ↦ by dsimp only [y, c]; ring
  have hy3 : (fun u : ℝ ↦ y u ^ 3 - P.eval u ^ 3) =O[𝓝[>] 0] (fun u ↦ u ^ 10) := by
    have hq : (fun u : ℝ ↦ y u ^ 2 + y u * P.eval u + P.eval u ^ 2) =O[𝓝[>] 0] (fun u ↦ u ^ 2) :=
      ((hy_bd.pow 2).add (hy_bd.mul hP_bd |>.congr_right fun _ ↦ by ring)).add (hP_bd.pow 2)
    rw [show (fun u : ℝ ↦ y u ^ 3 - P.eval u ^ 3) =
      fun u ↦ (y u - P.eval u) * (y u ^ 2 + y u * P.eval u + P.eval u ^ 2) by ext u; ring]
    exact (hy.mul hq).congr (fun _ ↦ by dsimp only [y, c, P]; norm_num)
      (fun _ ↦ by rw [← pow_add])
  have hX3_eq : eqModBPoly 8 (truncPowBPoly 8 sec3InvPolyTwoThirds 3) X3_b = true := by decide
  have h_u : (fun u : ℝ ↦ y u ^ 3 - (bPolyToPoly c X3_b).eval u) =O[𝓝[>] 0] (fun u ↦ u ^ 8) :=
    ((hy3.trans ((isBigO_pow_of_le (by omega : 8 ≤ 10)).mono nhdsWithin_le_nhds)).add
      (((poly_sub_isBigO_of_coeff_eq fun _ hk ↦
          (bPolyToPoly_truncPow_coeff c 8 _ 3 hk).symm).add
        (poly_sub_isBigO_of_coeff_eq fun _ hk ↦ coeff_eq_of_eqMod c hX3_eq hk)).mono
          nhdsWithin_le_nhds)).congr_left fun _ ↦ by
            dsimp only [P]; rw [Polynomial.eval_pow]; ring
  refine (h_u.comp_tendsto tendsto_rpow_inv_three).congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    dsimp only [Function.comp_apply, y]
    rw [show (3 : ℝ)⁻¹ = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.rpow_inv_natCast_pow (n := 3) hτ.le (by norm_num),
      Real.rpow_inv_natCast_pow (n := 3) (invPsiK_mem_Ioi (by norm_num) hτ).le (by norm_num)]
    let u2 := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    have hu3 : u2 ^ 3 = 1 / 2 := by
      dsimp only [u2]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        show -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]; norm_num
    have h2_13 : ((2 : ℝ) ^ (1 / 3 : ℝ))⁻¹ = u2 := (Real.rpow_neg zero_le_two _).symm
    have h2_23 : ((2 : ℝ) ^ (2 / 3 : ℝ))⁻¹ = u2 ^ 2 := by
      dsimp only [u2]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
        ← Real.rpow_neg zero_le_two]; congr 2; norm_num
    have h2_43 : ((2 : ℝ) ^ (4 / 3 : ℝ))⁻¹ = 1 / 2 * u2 := by
      dsimp only [u2]; rw [← Real.rpow_neg zero_le_two,
        show -(4 / 3 : ℝ) = -1 + -(1 / 3) by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_neg_one]; ring
    rw [bPolyToPoly_eval_eq_sum]
    simp only [X3_b, List.length_cons, List.length_nil, Nat.reduceAdd,
      Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      List.getD_cons_zero, List.getD_cons_succ, evalQPoly_cons, evalQPoly_nil, qVal_apply,
      rpow_inv_nat_pow_eq hτ 3]
    simp only [qDen_apply]; norm_num
    set g := Real.Gamma (-(2 / 3)) / Real.Gamma (2 / 3)
    have hc_def : c = g * (1 / 2 * u2) := by
      dsimp only [c, g, u2]
      rw [sec3ConnConst_apply, besselKConnFactor_apply,
        show -(2 : ℝ) * (2 / 3) = -1 + -(1 / 3) by norm_num, Real.rpow_add zero_lt_two,
        Real.rpow_neg_one]; ring
    rw [hc_def, div_eq_mul_inv _ ((2 : ℝ) ^ (4 / 3 : ℝ)), div_eq_mul_inv _ (3 * _),
      div_eq_mul_inv _ (648 * _), mul_inv, mul_inv, h2_43, h2_23, h2_13]
    linear_combination (-(1 / 4 * g ^ 3 * τ ^ 2) +
      65 / 324 * g ^ 4 * u2 * τ ^ (7 / 3 : ℝ)) * hu3
  · filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    dsimp only [Function.comp_apply]
    rw [show (3 : ℝ)⁻¹ = ((3 : ℕ) : ℝ)⁻¹ by norm_num, rpow_inv_nat_pow_eq hτ 3 8]; norm_num

/-- Erratum witness (`main.tex:223`): the printed `+(g^3/8 - 3/4) \tau^2` coefficient (with
`+g^3/8` instead of `-g^3/8`) is false as `\tau \to 0^+`. -/
theorem printed_invPsiK_two_thirds_e223_false :
    ¬ ((fun τ : ℝ ↦ invPsiK (2 / 3) τ -
        (τ - besselKConnFactor (2 / 3) * τ ^ (4 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ) +
          besselKConnFactor (2 / 3) ^ 2 * τ ^ (5 / 3 : ℝ) / (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) +
          (besselKConnFactor (2 / 3) ^ 3 / 8 - 3 / 4) * τ ^ (2 : ℝ))) =o[𝓝[>] 0]
        (fun τ ↦ τ ^ (2 : ℝ))) := by
  intro hprinted
  let g := besselKConnFactor (2 / 3)
  have htrue : (fun τ : ℝ ↦ invPsiK (2 / 3) τ -
      (τ - g * τ ^ (4 / 3 : ℝ) / (2 : ℝ) ^ (4 / 3 : ℝ) +
        g ^ 2 * τ ^ (5 / 3 : ℝ) / (3 * (2 : ℝ) ^ (2 / 3 : ℝ)) +
        (-(g ^ 3 / 8) - 3 / 4) * τ ^ (2 : ℝ))) =o[𝓝[>] 0] (fun τ ↦ τ ^ (2 : ℝ)) :=
    ((invPsiK_two_thirds_asymptotic.trans_isLittleO
      (isLittleO_rpow_nhdsGT_of_lt (by norm_num : (2 : ℝ) < 8 / 3))).add
      ((isLittleO_rpow_nhdsGT_of_lt (by norm_num : (2 : ℝ) < 7 / 3)).const_mul_left
        (5 * g / (648 * (2 : ℝ) ^ (1 / 3 : ℝ)) * (13 * g ^ 3 + 162)))).congr'
      (eventually_nhdsWithin_of_forall fun _ _ ↦ by dsimp only [g]; ring) EventuallyEq.rfl
  have hc0 : g ^ 3 / 4 ≠ 0 :=
    div_ne_zero (pow_ne_zero 3 (besselKConnFactor_ne_zero two_thirds_sin_ne_zero)) (by norm_num)
  refine not_isLittleO_const_mul_rpow hc0 (F := 𝓝[>] (0 : ℝ)) self_mem_nhdsWithin (α := 2) ?_
  exact (htrue.sub hprinted).congr'
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by dsimp only [g]; ring) EventuallyEq.rfl

/-- Asymptotic expansion of `\mathcal{K}_n` for `\nu = 2/3` (`\ref{e42}`, `main.tex:231`)
through `k = 6`, with remainder `O(n^{-10/3})`. -/
theorem mathcalK_two_thirds_asymptotic :
    (fun n : ℝ ↦ mathcalK (2 / 3) n -
      ∑ k ∈ Finset.range 7,
        sec3CoeffB_twoThirds k * Real.Gamma ((k : ℝ) / 3 + 1) * n ^ (-((k : ℝ) / 3 + 1))) =O[atTop]
      (fun n ↦ n ^ (-(10 / 3 : ℝ))) := by
  have h := sec3_puiseux_laplace_asymptotic (ν := (2, 3)) (by rw [two_thirds_qVal]; norm_num)
    (by rw [two_thirds_qVal]; exact two_thirds_sin_ne_zero) (p := 3) (m := 4) (K := 7) (by omega)
    (by rw [two_thirds_qVal]; norm_num) (by omega) two_thirds_log_eq10 two_thirds_L_head
    two_thirds_P_lin two_thirds_LP two_thirds_LD
  rw [two_thirds_qVal] at h
  refine h.congr (fun n ↦ ?_) (fun n ↦ by congr 2; norm_num)
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [bPolyToPoly_coeff, sec3CoeffB_twoThirds_apply]; norm_num

/-! ### 2. Cases `\nu = 6/5` (`\ref{e43}` Repaired & Erratum) and `\nu = 4/3` (`\ref{e44}`) -/

private def sec3LogPolySixFifths : List (List (ℤ × ℕ)) :=
  [ [], [], [], [], [], [(1, 1)], [], [], [], [], [(-5, 4)], [], [(0, 1), (1, 1)],
    [], [], [], [], [], [], [], [(-125, 128)] ]

private def sec3InvPolySixFifths : List (List (ℤ × ℕ)) :=
  [ [], [(1, 1)], [], [], [], [], [(1, 4)], [], [(0, 1), (-1, 5)], [], [], [(1, 2)],
    [], [(0, 1), (-9, 10)], [], [(0, 1), (0, 1), (2, 5)], [(207, 128)] ]

/-- Derivative series polynomial `D_{6/5}(u)` through `u^{15} = \tau^3` (`main.tex:262`). -/
@[expose] def sec3DerivPolySixFifths : List (List (ℤ × ℕ)) :=
  [ [(1, 1)], [], [], [], [], [(5, 2)], [], [(0, 1), (-12, 5)], [], [], [(75, 8)],
    [], [(0, 1), (-187, 10)], [], [(0, 1), (0, 1), (228, 25)], [(1375, 32)] ]

/-- Exact coefficient `B_k(6/5)` (`k = 0..6`) for `\nu = 6/5` (`main.tex:262`, Table 2). -/
def sec3CoeffB_sixFifths (k : ℕ) : ℝ :=
  evalQPoly (sec3ConnConst (6 / 5))
    (sec3DerivPolySixFifths.getD ([0, 5, 7, 10, 12, 14, 15].getD k 16) [])

/-- Unfolds `sec3CoeffB_sixFifths`. -/
theorem sec3CoeffB_sixFifths_def :
    sec3CoeffB_sixFifths = fun k ↦ evalQPoly (sec3ConnConst (6 / 5))
      (sec3DerivPolySixFifths.getD ([0, 5, 7, 10, 12, 14, 15].getD k 16) []) := by rfl

/-- Pointwise evaluation of `sec3CoeffB_sixFifths`. -/
@[simp, grind =]
theorem sec3CoeffB_sixFifths_apply (k : ℕ) :
    sec3CoeffB_sixFifths k = evalQPoly (sec3ConnConst (6 / 5))
      (sec3DerivPolySixFifths.getD ([0, 5, 7, 10, 12, 14, 15].getD k 16) []) := by rfl

/-- Closed-form values of `B_0(6/5), \dots, B_6(6/5)` in terms of `c = g_{6/5} 2^{-12/5}`. -/
theorem sec3CoeffB_sixFifths_closed_forms :
    let c := sec3ConnConst (6 / 5)
    sec3CoeffB_sixFifths 0 = 1 ∧ sec3CoeffB_sixFifths 1 = 5 / 2 ∧
      sec3CoeffB_sixFifths 2 = -(12 / 5) * c ∧ sec3CoeffB_sixFifths 3 = 75 / 8 ∧
      sec3CoeffB_sixFifths 4 = -(187 / 10) * c ∧
      sec3CoeffB_sixFifths 5 = 228 / 25 * c ^ 2 ∧ sec3CoeffB_sixFifths 6 = 1375 / 32 := by
  dsimp only; simp only [sec3CoeffB_sixFifths_apply, sec3DerivPolySixFifths,
    List.getD_cons_zero, List.getD_cons_succ, evalQPoly_cons, evalQPoly_nil, qVal_apply]
  simp only [qDen_apply]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_, ?_, by norm_num⟩ <;> norm_num <;> ring

private lemma six_fifths_qVal : qVal (6, 5) = (6 / 5 : ℝ) := by
  rw [qVal_pair _ (by decide)]; norm_num

private lemma six_fifths_sin_ne_zero : Real.sin (Real.pi * (6 / 5 : ℝ)) ≠ 0 := by
  rw [show Real.pi * (6 / 5 : ℝ) = Real.pi / 5 + Real.pi by ring, Real.sin_add_pi]
  exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by norm_num))
    (div_lt_self Real.pi_pos (by norm_num : (1 : ℝ) < 5))).ne'

private lemma six_fifths_log_eq21 :
    eqModBPoly 21 (qlBPoly (6, 5) 5 12 21) sec3LogPolySixFifths = true := by decide

private lemma six_fifths_L_head :
    eqModBPoly 6 sec3LogPolySixFifths (monomBPoly 5 (1, 1)) = true := by decide

private lemma six_fifths_P_lin :
    eqModBPoly 2 sec3InvPolySixFifths [[], [(1, 1)]] = true := by decide

private lemma six_fifths_LP :
    eqModBPoly 21 (truncCompAux 21 sec3InvPolySixFifths sec3LogPolySixFifths)
      (monomBPoly 5 (1, 1)) = true := by decide

private lemma six_fifths_LD :
    eqModBPoly 20
      (truncMulBPoly 20 (truncCompAux 20 sec3InvPolySixFifths (derivBPoly sec3LogPolySixFifths))
        sec3DerivPolySixFifths)
      (scaleBPoly [(5, 1)] (truncPowBPoly 20 sec3InvPolySixFifths 4)) = true := by decide

private lemma inv_mul_div_rpow {n c α : ℝ} (hn : 0 < n) :
    (1 / n) * (c / n ^ α) = c * n ^ (-(α + 1)) := by
  rw [one_div, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_neg hn.le]
  calc n ^ (-1 : ℝ) * (c * n ^ (-α)) = c * (n ^ (-1 : ℝ) * n ^ (-α)) := by ring
    _ = c * n ^ (-(α + 1)) := by rw [← Real.rpow_add hn]; congr 1; ring

/-- Derivative expansion of `invPsiK (6/5)` near `0^+` (`main.tex:262`). -/
theorem deriv_invPsiK_six_fifths_asymptotic :
    (fun τ : ℝ ↦ deriv (invPsiK (6 / 5)) τ -
      (1 + sec3CoeffB_sixFifths 1 * τ + sec3CoeffB_sixFifths 2 * τ ^ (7 / 5 : ℝ) +
        sec3CoeffB_sixFifths 3 * τ ^ (2 : ℝ) + sec3CoeffB_sixFifths 4 * τ ^ (12 / 5 : ℝ) +
        sec3CoeffB_sixFifths 5 * τ ^ (14 / 5 : ℝ) + sec3CoeffB_sixFifths 6 * τ ^ (3 : ℝ)))
      =O[𝓝[>] 0] (fun τ ↦ τ ^ (16 / 5 : ℝ)) := by
  have h := sec3_puiseux_deriv_isBigO (ν := (6, 5)) (by rw [six_fifths_qVal]; norm_num)
    (by rw [six_fifths_qVal]; exact six_fifths_sin_ne_zero) (p := 5) (m := 12) (K := 16)
    (by omega) (by rw [six_fifths_qVal]; norm_num) (by omega)
    six_fifths_log_eq21 six_fifths_L_head six_fifths_P_lin six_fifths_LP six_fifths_LD
  rw [six_fifths_qVal] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦ ?_)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by norm_num)
  dsimp only; rw [bPolyToPoly_eval_eq_sum]
  simp only [sec3DerivPolySixFifths, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, evalQPoly_nil, zero_mul, add_zero,
    rpow_inv_nat_pow_eq hτ 5]
  have hB := sec3CoeffB_sixFifths_closed_forms; dsimp only at hB
  rw [hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2]
  simp only [evalQPoly_cons, evalQPoly_nil, qVal_apply]; simp only [qDen_apply]; norm_num; ring

/-- Sharp repaired expansion of `\mathcal{K}_n` for `\nu = 6/5` (`\ref{e43}`, `main.tex:265`
repaired at the `B_5(6/5)` term from `n^{16/5}` to `n^{14/5}` inside `n⁻¹ { ... }`, i.e.,
`n^{-19/5}` overall), with remainder `O(n^{-21/5})`. -/
theorem mathcalK_six_fifths_asymptotic :
    (fun n : ℝ ↦ mathcalK (6 / 5) n -
      (1 / n) * (1 + sec3CoeffB_sixFifths 1 / n +
        sec3CoeffB_sixFifths 2 * Real.Gamma (12 / 5) / n ^ (7 / 5 : ℝ) +
        2 * sec3CoeffB_sixFifths 3 / n ^ 2 +
        sec3CoeffB_sixFifths 4 * Real.Gamma (17 / 5) / n ^ (12 / 5 : ℝ) +
        sec3CoeffB_sixFifths 5 * Real.Gamma (19 / 5) / n ^ (14 / 5 : ℝ) +
        6 * sec3CoeffB_sixFifths 6 / n ^ 3)) =O[atTop]
      (fun n ↦ n ^ (-(21 / 5 : ℝ))) := by
  have h := sec3_puiseux_laplace_asymptotic (ν := (6, 5)) (by rw [six_fifths_qVal]; norm_num)
    (by rw [six_fifths_qVal]; exact six_fifths_sin_ne_zero) (p := 5) (m := 12) (K := 16)
    (by omega) (by rw [six_fifths_qVal]; norm_num) (by omega)
    six_fifths_log_eq21 six_fifths_L_head six_fifths_P_lin six_fifths_LP six_fifths_LD
  rw [six_fifths_qVal] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ ?_)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by norm_num⟩)
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bPolyToPoly_coeff, sec3DerivPolySixFifths, List.getD_cons_zero, List.getD_cons_succ,
    evalQPoly_nil, zero_mul, add_zero]
  have hB := sec3CoeffB_sixFifths_closed_forms; dsimp only at hB
  rw [hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2]
  simp only [evalQPoly_cons, evalQPoly_nil, qVal_apply]; simp only [qDen_apply]; norm_num
  rw [show n ^ (-(1 : ℝ)) = 1 / n by rw [Real.rpow_neg_one, one_div],
    show n ^ (-(12 / 5 : ℝ)) = (1 / n) * (1 / n ^ (7 / 5 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (7 / 5 : ℝ) + 1 = 12 / 5 by norm_num],
    show n ^ (-(17 / 5 : ℝ)) = (1 / n) * (1 / n ^ (12 / 5 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (12 / 5 : ℝ) + 1 = 17 / 5 by norm_num],
    show n ^ (-(19 / 5 : ℝ)) = (1 / n) * (1 / n ^ (14 / 5 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (14 / 5 : ℝ) + 1 = 19 / 5 by norm_num]]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hn.le]; ring

/-- Erratum witness (`main.tex:265`): the printed `\ref{e43}` puts
`B_5(6/5) \Gamma(19/5) / n^{16/5}` inside `n^{-1} \{ \dots \}` (order `n^{-21/5}`), omitting the
nonvanishing `n^{-19/5}` term and hence failing to match `\mathcal{K}_n` up to `o(n^{-19/5})`. -/
theorem printed_e43_false :
    ¬ ((fun n : ℝ ↦ mathcalK (6 / 5) n -
        (1 / n) * (1 + sec3CoeffB_sixFifths 1 / n +
          sec3CoeffB_sixFifths 2 * Real.Gamma (12 / 5) / n ^ (7 / 5 : ℝ) +
          2 * sec3CoeffB_sixFifths 3 / n ^ 2 +
          sec3CoeffB_sixFifths 4 * Real.Gamma (17 / 5) / n ^ (12 / 5 : ℝ) +
          sec3CoeffB_sixFifths 5 * Real.Gamma (19 / 5) / n ^ (16 / 5 : ℝ) +
          6 * sec3CoeffB_sixFifths 6 / n ^ 3)) =o[atTop]
        (fun n ↦ n ^ (-(19 / 5 : ℝ)))) := by
  intro hprinted
  have hrem := isLittleO_rpow_neg_of_lt (by norm_num : (19 / 5 : ℝ) < 21 / 5)
  have hc0 : sec3ConnConst (6 / 5) ≠ 0 := by
    rw [sec3ConnConst_apply]
    exact mul_ne_zero (besselKConnFactor_ne_zero six_fifths_sin_ne_zero)
      (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hB5 : sec3CoeffB_sixFifths 5 ≠ 0 := by
    rw [sec3CoeffB_sixFifths_closed_forms.2.2.2.2.2.1]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)
  have hcoeff := mul_ne_zero hB5 (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 19 / 5)).ne'
  have hdiff := ((mathcalK_six_fifths_asymptotic.trans_isLittleO hrem).sub hprinted).sub
    (hrem.const_mul_left (sec3CoeffB_sixFifths 5 * Real.Gamma (19 / 5)))
  refine not_isLittleO_const_mul_rpow (F := atTop) (neg_ne_zero.mpr hcoeff)
    (eventually_gt_atTop 0) (α := -(19 / 5)) ?_
  refine hdiff.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ ?_) EventuallyEq.rfl
  dsimp only
  have h19 := inv_mul_div_rpow hn (c := sec3CoeffB_sixFifths 5 * Real.Gamma (19 / 5)) (α := 14 / 5)
  have h21 := inv_mul_div_rpow hn (c := sec3CoeffB_sixFifths 5 * Real.Gamma (19 / 5)) (α := 16 / 5)
  rw [show (14 / 5 : ℝ) + 1 = 19 / 5 by norm_num] at h19
  rw [show (16 / 5 : ℝ) + 1 = 21 / 5 by norm_num] at h21
  rw [one_div, div_eq_mul_inv _ (n ^ (14 / 5 : ℝ))] at h19
  rw [one_div, div_eq_mul_inv _ (n ^ (16 / 5 : ℝ))] at h21
  linear_combination -h19 + h21

private def sec3LogPolyFourThirds : List (List (ℤ × ℕ)) :=
  [ [], [], [], [(1, 1)], [], [], [(-3, 4)], [], [(0, 1), (1, 1)], [], [], [], [(-27, 64)] ]

private def sec3InvPolyFourThirds : List (List (ℤ × ℕ)) :=
  [ [], [(1, 1)], [], [], [(1, 4)], [], [(0, 1), (-1, 3)], [(5, 16)], [], [(0, 1), (-1, 1)],
    [(131, 192)], [(0, 1), (0, 1), (7, 9)] ]

/-- Derivative series polynomial `D_{4/3}(u)` through `u^{10} = \tau^{10/3}` (`main.tex:268`). -/
@[expose] def sec3DerivPolyFourThirds : List (List (ℤ × ℕ)) :=
  [ [(1, 1)], [], [], [(3, 2)], [], [(0, 1), (-8, 3)], [(27, 8)], [], [(0, 1), (-77, 6)],
    [(81, 8)], [(0, 1), (0, 1), (104, 9)] ]

/-- Exact coefficient `B_k(4/3)` (`k = 0..6`) for `\nu = 4/3` (`main.tex:268`, Table 2). -/
def sec3CoeffB_fourThirds (k : ℕ) : ℝ :=
  evalQPoly (sec3ConnConst (4 / 3))
    (sec3DerivPolyFourThirds.getD ([0, 3, 5, 6, 8, 9, 10].getD k 11) [])

/-- Unfolds `sec3CoeffB_fourThirds`. -/
theorem sec3CoeffB_fourThirds_def :
    sec3CoeffB_fourThirds = fun k ↦ evalQPoly (sec3ConnConst (4 / 3))
      (sec3DerivPolyFourThirds.getD ([0, 3, 5, 6, 8, 9, 10].getD k 11) []) := by rfl

/-- Pointwise evaluation of `sec3CoeffB_fourThirds`. -/
@[simp, grind =]
theorem sec3CoeffB_fourThirds_apply (k : ℕ) :
    sec3CoeffB_fourThirds k = evalQPoly (sec3ConnConst (4 / 3))
      (sec3DerivPolyFourThirds.getD ([0, 3, 5, 6, 8, 9, 10].getD k 11) []) := by rfl

/-- Closed-form values of `B_0(4/3), \dots, B_6(4/3)` in terms of `c = g_{4/3} 2^{-8/3}`. -/
theorem sec3CoeffB_fourThirds_closed_forms :
    let c := sec3ConnConst (4 / 3)
    sec3CoeffB_fourThirds 0 = 1 ∧ sec3CoeffB_fourThirds 1 = 3 / 2 ∧
      sec3CoeffB_fourThirds 2 = -(8 / 3) * c ∧ sec3CoeffB_fourThirds 3 = 27 / 8 ∧
      sec3CoeffB_fourThirds 4 = -(77 / 6) * c ∧
      sec3CoeffB_fourThirds 5 = 81 / 8 ∧ sec3CoeffB_fourThirds 6 = 104 / 9 * c ^ 2 := by
  dsimp only; simp only [sec3CoeffB_fourThirds_apply, sec3DerivPolyFourThirds,
    List.getD_cons_zero, List.getD_cons_succ, evalQPoly_cons, evalQPoly_nil, qVal_apply]
  simp only [qDen_apply]
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_⟩ <;> norm_num <;> ring

private lemma four_thirds_qVal : qVal (4, 3) = (4 / 3 : ℝ) := by
  rw [qVal_pair _ (by decide)]; norm_num

private lemma four_thirds_sin_ne_zero : Real.sin (Real.pi * (4 / 3 : ℝ)) ≠ 0 := by
  rw [show Real.pi * (4 / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]
  exact neg_ne_zero.mpr (div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' two_ne_zero)

private lemma four_thirds_log_eq14 :
    eqModBPoly 14 (qlBPoly (4, 3) 3 8 14) sec3LogPolyFourThirds = true := by decide

private lemma four_thirds_L_head :
    eqModBPoly 4 sec3LogPolyFourThirds (monomBPoly 3 (1, 1)) = true := by decide

private lemma four_thirds_P_lin :
    eqModBPoly 2 sec3InvPolyFourThirds [[], [(1, 1)]] = true := by decide

private lemma four_thirds_LP :
    eqModBPoly 14 (truncCompAux 14 sec3InvPolyFourThirds sec3LogPolyFourThirds)
      (monomBPoly 3 (1, 1)) = true := by decide

private lemma four_thirds_LD :
    eqModBPoly 13
      (truncMulBPoly 13 (truncCompAux 13 sec3InvPolyFourThirds (derivBPoly sec3LogPolyFourThirds))
        sec3DerivPolyFourThirds)
      (scaleBPoly [(3, 1)] (truncPowBPoly 13 sec3InvPolyFourThirds 2)) = true := by decide

/-- Derivative expansion of `invPsiK (4/3)` near `0^+` (`main.tex:268`). -/
theorem deriv_invPsiK_four_thirds_asymptotic :
    (fun τ : ℝ ↦ deriv (invPsiK (4 / 3)) τ -
      (1 + sec3CoeffB_fourThirds 1 * τ + sec3CoeffB_fourThirds 2 * τ ^ (5 / 3 : ℝ) +
        sec3CoeffB_fourThirds 3 * τ ^ (2 : ℝ) + sec3CoeffB_fourThirds 4 * τ ^ (8 / 3 : ℝ) +
        sec3CoeffB_fourThirds 5 * τ ^ (3 : ℝ) + sec3CoeffB_fourThirds 6 * τ ^ (10 / 3 : ℝ)))
      =O[𝓝[>] 0] (fun τ ↦ τ ^ (11 / 3 : ℝ)) := by
  have h := sec3_puiseux_deriv_isBigO (ν := (4, 3)) (by rw [four_thirds_qVal]; norm_num)
    (by rw [four_thirds_qVal]; exact four_thirds_sin_ne_zero) (p := 3) (m := 8) (K := 11)
    (by omega) (by rw [four_thirds_qVal]; norm_num) (by omega)
    four_thirds_log_eq14 four_thirds_L_head four_thirds_P_lin four_thirds_LP four_thirds_LD
  rw [four_thirds_qVal] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun τ (hτ : 0 < τ) ↦ ?_)
    (eventually_nhdsWithin_of_forall fun _ _ ↦ by norm_num)
  dsimp only; rw [bPolyToPoly_eval_eq_sum]
  simp only [sec3DerivPolyFourThirds, List.length_cons, List.length_nil, Nat.reduceAdd,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    List.getD_cons_zero, List.getD_cons_succ, evalQPoly_nil, zero_mul, add_zero,
    rpow_inv_nat_pow_eq hτ 3]
  have hB := sec3CoeffB_fourThirds_closed_forms; dsimp only at hB
  rw [hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2]
  simp only [evalQPoly_cons, evalQPoly_nil, qVal_apply]; simp only [qDen_apply]; norm_num; ring

/-- Asymptotic expansion of `\mathcal{K}_n` for `\nu = 4/3` (`\ref{e44}`, `main.tex:271`),
with remainder `O(n^{-14/3})`. -/
theorem mathcalK_four_thirds_asymptotic :
    (fun n : ℝ ↦ mathcalK (4 / 3) n -
      (1 / n) * (1 + sec3CoeffB_fourThirds 1 / n +
        sec3CoeffB_fourThirds 2 * Real.Gamma (8 / 3) / n ^ (5 / 3 : ℝ) +
        2 * sec3CoeffB_fourThirds 3 / n ^ 2 +
        sec3CoeffB_fourThirds 4 * Real.Gamma (11 / 3) / n ^ (8 / 3 : ℝ) +
        6 * sec3CoeffB_fourThirds 5 / n ^ 3 +
        sec3CoeffB_fourThirds 6 * Real.Gamma (13 / 3) / n ^ (10 / 3 : ℝ))) =O[atTop]
      (fun n ↦ n ^ (-(14 / 3 : ℝ))) := by
  have h := sec3_puiseux_laplace_asymptotic (ν := (4, 3)) (by rw [four_thirds_qVal]; norm_num)
    (by rw [four_thirds_qVal]; exact four_thirds_sin_ne_zero) (p := 3) (m := 8) (K := 11)
    (by omega) (by rw [four_thirds_qVal]; norm_num) (by omega)
    four_thirds_log_eq14 four_thirds_L_head four_thirds_P_lin four_thirds_LP four_thirds_LD
  rw [four_thirds_qVal] at h
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun n hn ↦ ?_)
    (eventually_atTop.mpr ⟨1, fun _ _ ↦ by norm_num⟩)
  dsimp only
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    bPolyToPoly_coeff, sec3DerivPolyFourThirds, List.getD_cons_zero, List.getD_cons_succ,
    evalQPoly_nil, zero_mul, add_zero]
  have hB := sec3CoeffB_fourThirds_closed_forms; dsimp only at hB
  rw [hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1, hB.2.2.2.2.2.2]
  simp only [evalQPoly_cons, evalQPoly_nil, qVal_apply]; simp only [qDen_apply]; norm_num
  rw [show n ^ (-(1 : ℝ)) = 1 / n by rw [Real.rpow_neg_one, one_div],
    show n ^ (-(8 / 3 : ℝ)) = (1 / n) * (1 / n ^ (5 / 3 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (5 / 3 : ℝ) + 1 = 8 / 3 by norm_num],
    show n ^ (-(11 / 3 : ℝ)) = (1 / n) * (1 / n ^ (8 / 3 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (8 / 3 : ℝ) + 1 = 11 / 3 by norm_num],
    show n ^ (-(13 / 3 : ℝ)) = (1 / n) * (1 / n ^ (10 / 3 : ℝ)) by
      rw [inv_mul_div_rpow hn, one_mul, show (10 / 3 : ℝ) + 1 = 13 / 3 by norm_num]]
  simp only [div_eq_mul_inv, ← Real.rpow_neg hn.le]; ring

/-! ### 3. Verified Gamma Bounds (`StirlingGamma`) and Table 2 Numerical Enclosures -/

private lemma rpow_inv_nat_bounds {x a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hn : n ≠ 0) (hla : a ^ n < x) (hxb : x < b ^ n) :
    a < x ^ ((n : ℝ)⁻¹) ∧ x ^ ((n : ℝ)⁻¹) < b := by
  have hpow : (x ^ ((n : ℝ)⁻¹)) ^ n = x := Real.rpow_inv_natCast_pow hx hn
  constructor <;> by_contra! hle
  · exact (pow_le_pow_left₀ (Real.rpow_nonneg hx _) hle n).not_gt (hpow.symm ▸ hla)
  · exact (pow_le_pow_left₀ hb hle n).not_gt (hpow.symm ▸ hxb)

private lemma exp_inv_nat_bounds {a b : ℝ} {n : ℕ} (hb : 0 ≤ b) (hn : n ≠ 0)
    (hla : a ^ n < Real.exp 1) (hxb : Real.exp 1 < b ^ n) :
    a < Real.exp (1 / (n : ℝ)) ∧ Real.exp (1 / (n : ℝ)) < b := by
  have hpow : Real.exp (1 / (n : ℝ)) ^ n = Real.exp 1 := by
    rw [← Real.exp_nat_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)]
  constructor <;> by_contra! hle
  · exact (pow_le_pow_left₀ (Real.exp_pos _).le hle n).not_gt (hpow.symm ▸ hla)
  · exact (pow_le_pow_left₀ hb hle n).not_gt (hpow.symm ▸ hxb)

private lemma sqrt_two_pi_bounds :
    (25065 / 10000 : ℝ) < Real.sqrt (2 * Real.pi) ∧
      Real.sqrt (2 * Real.pi) < (25067 / 10000 : ℝ) :=
  ⟨Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d4]),
    by rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d4]⟩

private lemma sqrt_three_bounds :
    (17320 / 10000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < (17321 / 10000 : ℝ) :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma mul2_bounds {a₁ a₂ x b₁ b₂ y : ℝ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha : a₁ < x ∧ x < a₂) (hb : b₁ < y ∧ y < b₂) :
    a₁ * b₁ < x * y ∧ x * y < a₂ * b₂ :=
  ⟨mul_lt_mul'' ha.1 hb.1 ha₁ hb₁,
   mul_lt_mul'' ha.2 hb.2 (ha₁.trans ha.1.le) (hb₁.trans hb.1.le)⟩

private lemma exp_neg_three_add_inv_bounds {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : n ≠ 0) (hla : a ^ n < Real.exp 1) (hxb : Real.exp 1 < b ^ n) :
    1 / ((27182818286 / 10000000000 : ℝ) ^ 3 * b) < Real.exp (-(3 + 1 / (n : ℝ))) ∧
      Real.exp (-(3 + 1 / (n : ℝ))) < 1 / ((27182818283 / 10000000000 : ℝ) ^ 3 * a) := by
  have he1 : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he := exp_inv_nat_bounds hb.le hn hla hxb
  have hbd : 1 / (Real.exp 1 ^ 3 * Real.exp (1 / (n : ℝ))) = Real.exp (-(3 + 1 / (n : ℝ))) := by
    rw [one_div, mul_inv, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
    congr 1; push_cast; ring
  rw [← hbd]
  have hp1 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num : 3 ≠ 0)
  have hp2 := pow_lt_pow_left₀ he2 (Real.exp_pos _).le (by norm_num : 3 ≠ 0)
  exact ⟨one_div_lt_one_div_of_lt (by positivity)
      (mul_lt_mul'' hp2 he.2 (by positivity) (by positivity)),
    one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul'' hp1 he.1 (by positivity) ha.le)⟩

private lemma gamma_stirling_bounds_of_shift (pLo pHi rLo : ℝ) {t c g eLo eHi rHi : ℝ}
    (ht : 1 ≤ t) (hG : Real.Gamma t = c * g)
    (hpLo : 0 ≤ pLo) (hp : pLo < t ^ (t - 1 / 2) ∧ t ^ (t - 1 / 2) < pHi)
    (heLo : 0 ≤ eLo) (he : eLo < Real.exp (-t) ∧ Real.exp (-t) < eHi)
    (hrHi : 0 < rHi) (hrob_lo : rLo ≤ Real.exp (1 / (12 * t + 1)))
    (hrob_hi : Real.exp (1 / (12 * t)) ≤ rHi) :
    (25065 / 10000 : ℝ) * pLo * eLo * rLo < c * g ∧
      c * g < (25067 / 10000 : ℝ) * pHi * eHi * rHi := by
  have hlo := Real.sqrt_two_pi_mul_rpow_exp_lt_Gamma ht
  have hhi := Real.Gamma_lt_sqrt_two_pi_mul_rpow_exp (lt_of_lt_of_le zero_lt_one ht)
  rw [hG] at hlo hhi
  have h1 := mul2_bounds (by norm_num) hpLo sqrt_two_pi_bounds hp
  have h2 := mul2_bounds (by positivity) heLo h1 he
  exact ⟨(mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h2.1 hrob_lo (by positivity)
      (Real.exp_pos _)).trans hlo,
    hhi.trans (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h2.2 hrob_hi
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (zero_le_one.trans ht) _))
        (Real.exp_pos _).le) hrHi)⟩

private lemma div_bounds_of_pos {a₁ a₂ num b₁ b₂ den : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ < num ∧ num < a₂) (hb₁ : 0 < b₁) (hb : b₁ < den ∧ den < b₂) :
    a₁ / b₂ < num / den ∧ num / den < a₂ / b₁ :=
  ⟨div_lt_div₀ ha.1 hb.2.le (ha₁.trans ha.1).le (hb₁.trans hb.1),
   div_lt_div₀ ha.2 hb.1.le (ha₁.trans (ha.1.trans ha.2)).le hb₁⟩

/-- `StirlingGamma`-derived rigorous bounds on `Real.Gamma (1 / 3)`. -/
theorem gamma_one_third_bounds :
    (2675 / 1000 : ℝ) < Real.Gamma (1 / 3) ∧ Real.Gamma (1 / 3) < (2681 / 1000 : ℝ) := by
  have hG10 : Real.Gamma (10 / 3) = (28 / 27 : ℝ) * Real.Gamma (1 / 3) := by
    rw [show (10 / 3 : ℝ) = 7 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (7 / 3 : ℝ) = 4 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have hp_eq : (10 / 3 : ℝ) ^ ((10 / 3 : ℝ) - 1 / 2) =
      (100 / 9 : ℝ) * (((10 / 3 : ℝ) ^ 5) ^ ((6 : ℝ)⁻¹)) := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul (by norm_num),
      show (100 / 9 : ℝ) = (10 / 3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  have hpow := rpow_inv_nat_bounds (x := (10 / 3 : ℝ) ^ 5) (a := 2727 / 1000) (b := 2728 / 1000)
    (n := 6) (by norm_num) (by positivity) (by omega) (by norm_num) (by norm_num)
  have he := exp_neg_three_add_inv_bounds (n := 3) (a := 13956 / 10000) (b := 13957 / 10000)
    (by norm_num) (by norm_num) (by omega) (by linarith [Real.exp_one_gt_d9])
    (by linarith [Real.exp_one_lt_d9])
  rw [show (3 + 1 / ((3 : ℕ) : ℝ)) = 10 / 3 by norm_num] at he
  have hrob_lo : (42 / 41 : ℝ) ≤ Real.exp (1 / (12 * (10 / 3 : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (1 / (12 * (10 / 3 : ℝ) + 1))]
  have hrob_hi : Real.exp (1 / (12 * (10 / 3 : ℝ))) ≤ (40 / 39 : ℝ) := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 39 / 40)
      (by linarith [Real.add_one_le_exp (-(1 / (12 * (10 / 3 : ℝ))))] :
        (39 / 40 : ℝ) ≤ Real.exp (-(1 / (12 * (10 / 3 : ℝ)))))
    rw [Real.exp_neg, inv_inv] at hinv; linarith
  have hbd := gamma_stirling_bounds_of_shift (100 / 9 * (2727 / 1000)) (100 / 9 * (2728 / 1000))
    (42 / 41) (by norm_num) hG10 (by norm_num)
    ⟨by rw [hp_eq]; exact mul_lt_mul_of_pos_left hpow.1 (by norm_num),
     by rw [hp_eq]; exact mul_lt_mul_of_pos_left hpow.2 (by norm_num)⟩
    (by positivity) he (by norm_num) hrob_lo hrob_hi
  norm_num at hbd
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

/-- `StirlingGamma`-derived rigorous bounds on `Real.Gamma (1 / 5)`. -/
theorem gamma_one_fifth_bounds :
    (4585 / 1000 : ℝ) < Real.Gamma (1 / 5) ∧ Real.Gamma (1 / 5) < (4595 / 1000 : ℝ) := by
  have hG16 : Real.Gamma (16 / 5) = (66 / 125 : ℝ) * Real.Gamma (1 / 5) := by
    rw [show (16 / 5 : ℝ) = 11 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (11 / 5 : ℝ) = 6 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (6 / 5 : ℝ) = 1 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; ring
  have hp_eq : (16 / 5 : ℝ) ^ ((16 / 5 : ℝ) - 1 / 2) =
      (256 / 25 : ℝ) * (((16 / 5 : ℝ) ^ 7) ^ ((10 : ℝ)⁻¹)) := by
    rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul (by norm_num),
      show (256 / 25 : ℝ) = (16 / 5 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_add (by norm_num)]
    congr 1; norm_num
  have hpow := rpow_inv_nat_bounds (x := (16 / 5 : ℝ) ^ 7) (a := 2257 / 1000) (b := 2258 / 1000)
    (n := 10) (by norm_num) (by positivity) (by omega) (by norm_num) (by norm_num)
  have he := exp_neg_three_add_inv_bounds (n := 5) (a := 12214 / 10000) (b := 12215 / 10000)
    (by norm_num) (by norm_num) (by omega) (by linarith [Real.exp_one_gt_d9])
    (by linarith [Real.exp_one_lt_d9])
  rw [show (3 + 1 / ((5 : ℕ) : ℝ)) = 16 / 5 by norm_num] at he
  have hrob_lo : (202 / 197 : ℝ) ≤ Real.exp (1 / (12 * (16 / 5 : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp (1 / (12 * (16 / 5 : ℝ) + 1))]
  have hrob_hi : Real.exp (1 / (12 * (16 / 5 : ℝ))) ≤ (192 / 187 : ℝ) := by
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 187 / 192)
      (by linarith [Real.add_one_le_exp (-(1 / (12 * (16 / 5 : ℝ))))] :
        (187 / 192 : ℝ) ≤ Real.exp (-(1 / (12 * (16 / 5 : ℝ)))))
    rw [Real.exp_neg, inv_inv] at hinv; linarith
  have hbd := gamma_stirling_bounds_of_shift (256 / 25 * (2257 / 1000)) (256 / 25 * (2258 / 1000))
    (202 / 197) (by norm_num) hG16 (by norm_num)
    ⟨by rw [hp_eq]; exact mul_lt_mul_of_pos_left hpow.1 (by norm_num),
     by rw [hp_eq]; exact mul_lt_mul_of_pos_left hpow.2 (by norm_num)⟩
    (by positivity) he (by norm_num) hrob_lo hrob_hi
  norm_num at hbd
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

private lemma gamma_two_thirds_eq :
    Real.Gamma (2 / 3) = 2 * Real.pi / (Real.sqrt 3 * Real.Gamma (1 / 3)) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  rw [show 1 - (1 / 3 : ℝ) = 2 / 3 by norm_num,
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at href
  have hG13 : Real.Gamma (1 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hG13, hs3] at href ⊢; linarith

/-- Rigorous enclosure for `sec3ConnConst (2 / 3)`. -/
theorem sec3ConnConst_two_thirds_bounds :
    -(1181 / 1000 : ℝ) < sec3ConnConst (2 / 3) ∧ sec3ConnConst (2 / 3) < -(1173 / 1000 : ℝ) := by
  have hG13 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hGm23 : Real.Gamma (-(2 / 3 : ℝ)) = -(3 / 2 : ℝ) * Real.Gamma (1 / 3) := by
    have h := Real.Gamma_add_one (by norm_num : -(2 / 3 : ℝ) ≠ 0)
    rw [show -(2 / 3 : ℝ) + 1 = 1 / 3 by norm_num] at h; linarith
  have hpow43 : (2 : ℝ) ^ (-(4 / 3 : ℝ)) = 1 / (2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹)) := by
    rw [Real.rpow_neg zero_le_two, one_div,
      show (2 : ℝ) ^ (4 / 3 : ℝ) = 2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹) by
        rw [show (4 / 3 : ℝ) = 1 + 3⁻¹ by norm_num, Real.rpow_add zero_lt_two, Real.rpow_one]]
  have hc_eq : sec3ConnConst (2 / 3) =
      -(3 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 /
        (4 * Real.pi * (2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹)))) := by
    rw [sec3ConnConst_apply, besselKConnFactor_apply,
      show -(2 : ℝ) * (2 / 3) = -(4 / 3) by norm_num, hpow43, hGm23, gamma_two_thirds_eq]
    field_simp [Real.pi_ne_zero, hG13, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.rpow_pos_of_pos zero_lt_two ((3 : ℝ)⁻¹)).ne']; ring
  have hG := gamma_one_third_bounds; have hs3 := sqrt_three_bounds
  have hp2 := rpow_inv_nat_bounds (x := (2 : ℝ)) (a := 12599 / 10000) (b := 12600 / 10000)
    (n := 3) (by norm_num) zero_le_two (by omega) (by norm_num) (by norm_num)
  have hGs2 := mul2_bounds (by norm_num) (by norm_num) hG hG
  rw [← sq] at hGs2
  have hs3G := mul2_bounds (by norm_num) (by norm_num) hs3 hGs2
  have hnum : (3 : ℝ) * ((17320 / 10000) * (2675 / 1000) ^ 2) <
      3 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 ∧
      3 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 <
        3 * ((17321 / 10000) * (2681 / 1000) ^ 2) :=
    ⟨by linarith [hs3G.1], by linarith [hs3G.2]⟩
  have hpi2 := mul2_bounds (by norm_num) (by norm_num) ⟨Real.pi_gt_d4, Real.pi_lt_d4⟩ hp2
  have hden : (8 : ℝ) * ((31415 / 10000) * (12599 / 10000)) <
      4 * Real.pi * (2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹)) ∧
      4 * Real.pi * (2 * (2 : ℝ) ^ ((3 : ℝ)⁻¹)) <
        8 * ((31416 / 10000) * (12600 / 10000)) :=
    ⟨by linarith [hpi2.1], by linarith [hpi2.2]⟩
  have hq := div_bounds_of_pos (by norm_num) hnum (by norm_num) hden
  norm_num at hq; rw [hc_eq]; exact ⟨by linarith [hq.2], by linarith [hq.1]⟩

/-- Rigorous enclosure for `sec3ConnConst (4 / 3)`. -/
theorem sec3ConnConst_four_thirds_bounds :
    (535 / 1000 : ℝ) < sec3ConnConst (4 / 3) ∧ sec3ConnConst (4 / 3) < (540 / 1000 : ℝ) := by
  have hG13 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  have hGm43 : Real.Gamma (-(4 / 3 : ℝ)) = (9 / 4 : ℝ) * Real.Gamma (2 / 3) := by
    rw [show -(4 / 3 : ℝ) = -(1 / 3) - 1 by norm_num]
    have h1 := Real.Gamma_add_one (by norm_num : -(1 / 3 : ℝ) ≠ 0)
    have h2 := Real.Gamma_add_one (by norm_num : -(1 / 3 : ℝ) - 1 ≠ 0)
    rw [show -(1 / 3 : ℝ) + 1 = 2 / 3 by norm_num] at h1
    rw [show -(1 / 3 : ℝ) - 1 + 1 = -(1 / 3) by norm_num] at h2; linarith
  have hG43 : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 3 : ℝ) ≠ 0)
    rwa [show (1 / 3 : ℝ) + 1 = 4 / 3 by norm_num] at h
  have hpow83 : (2 : ℝ) ^ (-(8 / 3 : ℝ)) = 1 / (4 * ((4 : ℝ) ^ ((3 : ℝ)⁻¹))) := by
    rw [Real.rpow_neg zero_le_two, one_div,
      show (2 : ℝ) ^ (8 / 3 : ℝ) = 4 * ((4 : ℝ) ^ ((3 : ℝ)⁻¹)) by
        rw [show (8 / 3 : ℝ) = 2 + 2 * (3 : ℝ)⁻¹ by norm_num, Real.rpow_add zero_lt_two,
          Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]]
  have hc_eq : sec3ConnConst (4 / 3) =
      27 * Real.pi /
        (2 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 * (4 * (4 : ℝ) ^ ((3 : ℝ)⁻¹))) := by
    rw [sec3ConnConst_apply, besselKConnFactor_apply,
      show -(2 : ℝ) * (4 / 3) = -(8 / 3) by norm_num, hpow83, hGm43, hG43, gamma_two_thirds_eq]
    field_simp [Real.pi_ne_zero, hG13, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) ((3 : ℝ)⁻¹)).ne']; ring
  have hG := gamma_one_third_bounds; have hs3 := sqrt_three_bounds
  have hp4 := rpow_inv_nat_bounds (x := (4 : ℝ)) (a := 15874 / 10000) (b := 15875 / 10000)
    (n := 3) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hGs2 := mul2_bounds (by norm_num) (by norm_num) hG hG
  rw [← sq] at hGs2
  have hs3G := mul2_bounds (by norm_num) (by norm_num) hs3 hGs2
  have hprod := mul2_bounds (by norm_num) (by norm_num) hs3G hp4
  have hden : (8 : ℝ) * ((17320 / 10000) * (2675 / 1000) ^ 2 * (15874 / 10000)) <
      2 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 * (4 * (4 : ℝ) ^ ((3 : ℝ)⁻¹)) ∧
      2 * Real.sqrt 3 * Real.Gamma (1 / 3) ^ 2 * (4 * (4 : ℝ) ^ ((3 : ℝ)⁻¹)) <
        8 * ((17321 / 10000) * (2681 / 1000) ^ 2 * (15875 / 10000)) :=
    ⟨by linarith [hprod.1], by linarith [hprod.2]⟩
  have hnum : (27 : ℝ) * (31415 / 10000) < 27 * Real.pi ∧
      27 * Real.pi < (27 : ℝ) * (31416 / 10000) :=
    ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩
  have hq := div_bounds_of_pos (by norm_num) hnum (by norm_num) hden
  norm_num at hq; rw [hc_eq]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Rigorous enclosure for `sec3ConnConst (6 / 5)`. -/
theorem sec3ConnConst_six_fifths_bounds :
    (998 / 1000 : ℝ) < sec3ConnConst (6 / 5) ∧ sec3ConnConst (6 / 5) < (1005 / 1000 : ℝ) := by
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 5 : ℝ)
  rw [show 1 - (1 / 5 : ℝ) = 4 / 5 by norm_num,
    show Real.pi * (1 / 5 : ℝ) = Real.pi / 5 by ring] at href
  have hs5_pos : 0 < Real.sin (Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi
    (div_pos Real.pi_pos (by norm_num)) (div_lt_self Real.pi_pos (by norm_num : (1 : ℝ) < 5))
  have hs5_sq : Real.sin (Real.pi / 5) ^ 2 = (10 - 2 * Real.sqrt 5) / 16 := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5); rw [Real.cos_pi_div_five] at h1
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5); linarith
  have hs5_bd : (5877 / 10000 : ℝ) < Real.sin (Real.pi / 5) ∧
      Real.sin (Real.pi / 5) < (5879 / 10000 : ℝ) := by
    have hr5 : (22360 / 10000 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (22361 / 10000 : ℝ) :=
      ⟨Real.lt_sqrt_of_sq_lt (by norm_num), by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq hs5_pos.le]; exact Real.lt_sqrt_of_sq_lt (by rw [hs5_sq]; linarith)
    · rw [← Real.sqrt_sq hs5_pos.le, Real.sqrt_lt' (by norm_num), hs5_sq]; linarith
  have hG15 := (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 5)).ne'
  have hG45 : Real.Gamma (4 / 5) = Real.pi / (Real.sin (Real.pi / 5) * Real.Gamma (1 / 5)) := by
    field_simp [hG15, hs5_pos.ne'] at href ⊢; linarith
  have hGm65 : Real.Gamma (-(6 / 5 : ℝ)) = (25 / 6 : ℝ) * Real.Gamma (4 / 5) := by
    rw [show -(6 / 5 : ℝ) = -(1 / 5) - 1 by norm_num]
    have h1 := Real.Gamma_add_one (by norm_num : -(1 / 5 : ℝ) ≠ 0)
    have h2 := Real.Gamma_add_one (by norm_num : -(1 / 5 : ℝ) - 1 ≠ 0)
    rw [show -(1 / 5 : ℝ) + 1 = 4 / 5 by norm_num] at h1
    rw [show -(1 / 5 : ℝ) - 1 + 1 = -(1 / 5) by norm_num] at h2; linarith
  have hG65 : Real.Gamma (6 / 5) = (1 / 5 : ℝ) * Real.Gamma (1 / 5) := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 5 : ℝ) ≠ 0)
    rwa [show (1 / 5 : ℝ) + 1 = 6 / 5 by norm_num] at h
  have hpow125 : (2 : ℝ) ^ (-(12 / 5 : ℝ)) = 1 / (4 * ((4 : ℝ) ^ ((5 : ℝ)⁻¹))) := by
    rw [Real.rpow_neg zero_le_two, one_div,
      show (2 : ℝ) ^ (12 / 5 : ℝ) = 4 * ((4 : ℝ) ^ ((5 : ℝ)⁻¹)) by
        rw [show (12 / 5 : ℝ) = 2 + 2 * (5 : ℝ)⁻¹ by norm_num, Real.rpow_add zero_lt_two,
          Real.rpow_mul zero_le_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]]
  have hc_eq : sec3ConnConst (6 / 5) = 125 * Real.pi /
      (6 * Real.sin (Real.pi / 5) * Real.Gamma (1 / 5) ^ 2 * (4 * (4 : ℝ) ^ ((5 : ℝ)⁻¹))) := by
    rw [sec3ConnConst_apply, besselKConnFactor_apply,
      show -(2 : ℝ) * (6 / 5) = -(12 / 5) by norm_num, hpow125, hGm65, hG65, hG45]
    field_simp [Real.pi_ne_zero, hG15, hs5_pos.ne',
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) ((5 : ℝ)⁻¹)).ne']; ring
  have hG := gamma_one_fifth_bounds
  have hp4 := rpow_inv_nat_bounds (x := (4 : ℝ)) (a := 13195 / 10000) (b := 13196 / 10000)
    (n := 5) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
  have hGs2 := mul2_bounds (by norm_num) (by norm_num) hG hG
  rw [← sq] at hGs2
  have hs5G := mul2_bounds (by norm_num) (by norm_num) hs5_bd hGs2
  have hprod := mul2_bounds (by norm_num) (by norm_num) hs5G hp4
  have hden : (24 : ℝ) * ((5877 / 10000) * (4585 / 1000) ^ 2 * (13195 / 10000)) <
      6 * Real.sin (Real.pi / 5) * Real.Gamma (1 / 5) ^ 2 * (4 * (4 : ℝ) ^ ((5 : ℝ)⁻¹)) ∧
      6 * Real.sin (Real.pi / 5) * Real.Gamma (1 / 5) ^ 2 * (4 * (4 : ℝ) ^ ((5 : ℝ)⁻¹)) <
        24 * ((5879 / 10000) * (4595 / 1000) ^ 2 * (13196 / 10000)) :=
    ⟨by linarith [hprod.1], by linarith [hprod.2]⟩
  have hnum : (125 : ℝ) * (31415 / 10000) < 125 * Real.pi ∧
      125 * Real.pi < (125 : ℝ) * (31416 / 10000) :=
    ⟨by linarith [Real.pi_gt_d4], by linarith [Real.pi_lt_d4]⟩
  have hq := div_bounds_of_pos (by norm_num) hnum (by norm_num) hden
  norm_num at hq; rw [hc_eq]; exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

private lemma even_pow_bounds_of_neg {c a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (heven : Even n) (hc : -b < c ∧ c < -a) :
    a ^ n < c ^ n ∧ c ^ n < b ^ n := by
  rw [← heven.neg_pow c]
  exact ⟨pow_lt_pow_left₀ (by linarith [hc.2]) ha hn,
    pow_lt_pow_left₀ (by linarith [hc.1]) (by linarith [hc.2]) hn⟩

private lemma odd_pow_bounds_of_neg {c a b : ℝ} {n : ℕ} (ha : 0 ≤ a) (hn : n ≠ 0)
    (hodd : Odd n) (hc : -b < c ∧ c < -a) :
    -(b ^ n) < c ^ n ∧ c ^ n < -(a ^ n) := by
  have h1 : a ^ n < (-c) ^ n := pow_lt_pow_left₀ (by linarith [hc.2]) ha hn
  have h2 : (-c) ^ n < b ^ n := pow_lt_pow_left₀ (by linarith [hc.1]) (by linarith [hc.2]) hn
  rw [hodd.neg_pow c] at h1 h2; exact ⟨by linarith, by linarith⟩

/-- Verified positivity and Table 2 numerical enclosures for `B_0 .. B_6(2/3)`. -/
theorem sec3CoeffB_twoThirds_table2_bounds :
    sec3CoeffB_twoThirds 0 = 1 ∧
      (1.564 < sec3CoeffB_twoThirds 1 ∧ sec3CoeffB_twoThirds 1 < 1.575) ∧
      (3.057 < sec3CoeffB_twoThirds 2 ∧ sec3CoeffB_twoThirds 2 < 3.100) ∧
      (4.955 < sec3CoeffB_twoThirds 3 ∧ sec3CoeffB_twoThirds 3 < 5.089) ∧
      (7.290 < sec3CoeffB_twoThirds 4 ∧ sec3CoeffB_twoThirds 4 < 7.728) ∧
      (9.893 < sec3CoeffB_twoThirds 5 ∧ sec3CoeffB_twoThirds 5 < 11.294) ∧
      (12.070 < sec3CoeffB_twoThirds 6 ∧ sec3CoeffB_twoThirds 6 < 16.404) := by
  have hc := sec3ConnConst_two_thirds_bounds
  have hB := sec3CoeffB_twoThirds_closed_forms; dsimp only at hB
  set c := sec3ConnConst (2 / 3)
  have hp2 := even_pow_bounds_of_neg (n := 2) (by norm_num) (by norm_num) (by decide) hc
  have hp3 := odd_pow_bounds_of_neg (n := 3) (by norm_num) (by norm_num) (by decide) hc
  have hp4 := even_pow_bounds_of_neg (n := 4) (by norm_num) (by norm_num) (by decide) hc
  have hp5 := odd_pow_bounds_of_neg (n := 5) (by norm_num) (by norm_num) (by decide) hc
  have hp6 := even_pow_bounds_of_neg (n := 6) (by norm_num) (by norm_num) (by decide) hc
  refine ⟨hB.1, ⟨by linarith [hB.2.1], by linarith [hB.2.1]⟩,
    ⟨by linarith [hB.2.2.1], by linarith [hB.2.2.1]⟩,
    ⟨by linarith [hB.2.2.2.1], by linarith [hB.2.2.2.1]⟩,
    ⟨by linarith [hB.2.2.2.2.1], by linarith [hB.2.2.2.2.1]⟩,
    ⟨by linarith [hB.2.2.2.2.2.1], by linarith [hB.2.2.2.2.2.1]⟩,
    ⟨by linarith [hB.2.2.2.2.2.2], by linarith [hB.2.2.2.2.2.2]⟩⟩

/-- Exact rational values and `StirlingGamma`-verified Table 2 bounds for `B_0 .. B_6(6/5)`. -/
theorem sec3CoeffB_sixFifths_table2_bounds :
    sec3CoeffB_sixFifths 0 = 1 ∧ sec3CoeffB_sixFifths 1 = 5 / 2 ∧
      (-2.412 < sec3CoeffB_sixFifths 2 ∧ sec3CoeffB_sixFifths 2 < -2.395) ∧
      sec3CoeffB_sixFifths 3 = 75 / 8 ∧
      (-18.794 < sec3CoeffB_sixFifths 4 ∧ sec3CoeffB_sixFifths 4 < -18.662) ∧
      (9.083 < sec3CoeffB_sixFifths 5 ∧ sec3CoeffB_sixFifths 5 < 9.212) ∧
      sec3CoeffB_sixFifths 6 = 1375 / 32 := by
  have hc := sec3ConnConst_six_fifths_bounds
  have hB := sec3CoeffB_sixFifths_closed_forms; dsimp only at hB
  set c := sec3ConnConst (6 / 5)
  have hp2 : (998 / 1000 : ℝ) ^ 2 < c ^ 2 ∧ c ^ 2 < (1005 / 1000 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hc.1 (by norm_num) (by norm_num),
      pow_lt_pow_left₀ hc.2 (by linarith [hc.1]) (by norm_num)⟩
  refine ⟨hB.1, hB.2.1, ⟨by linarith [hB.2.2.1], by linarith [hB.2.2.1]⟩, hB.2.2.2.1,
    ⟨by linarith [hB.2.2.2.2.1], by linarith [hB.2.2.2.2.1]⟩,
    ⟨by linarith [hB.2.2.2.2.2.1], by linarith [hB.2.2.2.2.2.1]⟩, hB.2.2.2.2.2.2⟩

/-- Exact rational values and `StirlingGamma`-verified Table 2 bounds for `B_0 .. B_6(4/3)`. -/
theorem sec3CoeffB_fourThirds_table2_bounds :
    sec3CoeffB_fourThirds 0 = 1 ∧ sec3CoeffB_fourThirds 1 = 3 / 2 ∧
      (-1.441 < sec3CoeffB_fourThirds 2 ∧ sec3CoeffB_fourThirds 2 < -1.426) ∧
      sec3CoeffB_fourThirds 3 = 27 / 8 ∧
      (-6.931 < sec3CoeffB_fourThirds 4 ∧ sec3CoeffB_fourThirds 4 < -6.865) ∧
      sec3CoeffB_fourThirds 5 = 81 / 8 ∧
      (3.307 < sec3CoeffB_fourThirds 6 ∧ sec3CoeffB_fourThirds 6 < 3.370) := by
  have hc := sec3ConnConst_four_thirds_bounds
  have hB := sec3CoeffB_fourThirds_closed_forms; dsimp only at hB
  set c := sec3ConnConst (4 / 3)
  have hp2 : (535 / 1000 : ℝ) ^ 2 < c ^ 2 ∧ c ^ 2 < (540 / 1000 : ℝ) ^ 2 :=
    ⟨pow_lt_pow_left₀ hc.1 (by norm_num) (by norm_num),
      pow_lt_pow_left₀ hc.2 (by linarith [hc.1]) (by norm_num)⟩
  refine ⟨hB.1, hB.2.1, ⟨by linarith [hB.2.2.1], by linarith [hB.2.2.1]⟩, hB.2.2.2.1,
    ⟨by linarith [hB.2.2.2.2.1], by linarith [hB.2.2.2.2.1]⟩, hB.2.2.2.2.2.1,
    ⟨by linarith [hB.2.2.2.2.2.2], by linarith [hB.2.2.2.2.2.2]⟩⟩

end Papers.arxiv_2102_02663

end
