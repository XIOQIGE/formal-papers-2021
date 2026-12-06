module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07173.ChebyshevApprox
public import Papers.arxiv_2110_07173.PadeChebyshevError
public import Papers.arxiv_2110_07173.PadeChebyshevFlip

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Intended-Domain Non-Vacuity Witness and Sharpness Counterexamples

Formalization under standard Lean axioms of an intended-domain joint witness for the
Boutroux–Cartan Padé–Chebyshev type (PCT) error estimates together with sharpness and asymptotic
counterexamples for Akansha and Baskar, *"Adaptive Padé-Chebyshev Type Approximation of Piecewise
Smooth Functions"* (`arXiv:2110.07173`, `arXiv:2110.07173v1`):

1. `pctWitnessFun`: `T_6 + T_7` on `[-1, 1]` (`k = 2, n₀ = 8, n = 10, n_p = 6, n_q = 1`)
   satisfies all hypotheses jointly with `Q_1(z) = 1 - z`, `P_6(z) = z^6`, and excludes `x = -1`.
2. `reluFun`: `max 0 x` on `[-1, 1]` (`k = 1`) has `‖f'‖_T = 0`, yet `c_2 = 2 / (3π) > 0` and
   strictly positive `L^1` quadrature approximation error.
3. Padé Toeplitz normality: `T_4` admits no Baker `[3 / 1]` approximant (`det A_3^{(1)} = 0`),
   while `T_3` (`det A_3^{(1)} = 1, det A_4^{(1)} = 0`) collapses `Q_1 = 1` (`pctDenRatio = 0`).
4. `flipCounterexampleFun`: `T_2 + 2 T_3` refutes the unscaled Toeplitz denominator flip formula.
5. `cuspCounterexampleFun`: `(8 / 15) * max(0, x)^{5/2}` has finite global `V_2` on `[-1, 1]`
   while the subinterval `V_2` integrand on `[0, 1]` fails to be integrable.
6. `cornerAwayFromNodes`: `max(0, x - 4 / 5)` has zero `n = 2` PCT sequence, so
   `det A_{n_p}^{(n_q)} = 0` and `pctDenPoly = 0` (`n_q ≥ 1`), while `(0, 1)` is the unique
   reduced Baker `[n_p / n_p]` approximant (`‖Q(z)‖ = 1`), refuting `res:jumplocate`.
7. `tendsto_pctDelta_diag_counterexample_one`: for `k = 2`, `a = 0`, `b = 1`, `ν = 1 / 2`, and
   `η(n_q) = n_q`, `δ^{n_q} → 0` as `n_q → ∞`, yet `δ → 1` and `2e δ → 2e > 0`, refuting the
   remark after `PCEstimate.thm`.
8. `tendsto_summed_uniform_boutroux_radii_atTop`: on uniform `N`-cell partitions of `[a, b]`
   (`a < b`) with fixed `k < η`, `1 ≤ n_q`, and `ν ∈ (0, 1)`, the summed cellwise
   Boutroux–Cartan disk-radius bound equals `C * N^{1 - ν / n_q}` and diverges to `+∞` as
   `N → ∞`, refuting the first observation after `errorestimate.thm`.

## Main declarations

* `Papers.arxiv_2110_07173.pctWitnessFun`, `pctDenPoly_pctWitnessFun`,
  `pctNumPoly_pctWitnessFun`, `boutrouxCover_pctWitnessFun_excludes_neg_one`,
  `pctWitnessFun_joint_nonvacuous_at_neg_one`
* `Papers.arxiv_2110_07173.reluFun`, `deriv_iteratedDeriv_one_reluFun_cos_eq_zero`,
  `chebyshevCosCoeff_reluFun_two`, `reluFun_counterexample_unrepaired_chebyshev`
* `Papers.arxiv_2110_07173.not_exists_isBakerPadeApprox_eval_T_four`,
  `Papers.arxiv_2110_07173.eval_T_three_pade_degeneracy`
* `Papers.arxiv_2110_07173.flipCounterexampleFun`, `pctDenVec_flipCounterexampleFun_ne_flip`
* `Papers.arxiv_2110_07173.cuspCounterexampleFun`, `iteratedDeriv_one_cuspCounterexampleFun`,
  `iteratedDeriv_two_cuspCounterexampleFun`,
  `absolutelyContinuousOnInterval_iteratedDeriv_cuspCounterexampleFun`,
  `intervalIntegrable_deriv_iteratedDeriv_two_cuspCounterexampleFun`,
  `not_intervalIntegrable_deriv_iteratedDeriv_two_cuspSubinterval`
* `Papers.arxiv_2110_07173.cornerAwayFromNodes`, `cornerAwayFromNodes_regularity`,
  `chebyshevQuadNode_two_lt_four_fifths`, `pctSeq_cornerAwayFromNodes_two`,
  `isBakerPadeApprox_zero_one_cornerAwayFromNodes`, `det_pctAMatrix_cornerAwayFromNodes_eq_zero`,
  `det_pctAMatrix_cornerAwayFromNodes_two_eq_zero`, `pctDenPoly_cornerAwayFromNodes_two_eq_zero`,
  `not_exists_adaptive_condition_cornerAwayFromNodes`
* `Papers.arxiv_2110_07173.tendsto_pctDelta_diag_counterexample_one`,
  `Papers.arxiv_2110_07173.tendsto_summed_uniform_boutroux_radii_atTop`

## Source correspondence & formalization notes

`lpca_paper.tex` (`thm:coeffbound`, `thm:errestimate`,
`PCEstimate.thm`, `Delta.exp`, `prop:1`, `errorestimate.thm`, `Error.Est.PiPCT`,
`res:jumplocate`) and `README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Polynomial PowerSeries Real

namespace Papers.arxiv_2110_07173

private lemma comp_affine_unit (f : ℝ → ℝ) :
    f ∘ Polynomial.Chebyshev.affineIntervalMap (-1) 1 = f :=
  funext fun _ ↦ by simp [Polynomial.Chebyshev.affineIntervalMap_neg_one_one]

private lemma ac_of_hasDerivAt_continuous {g g' : ℝ → ℝ} (hg : Continuous g)
    (hg' : Continuous g') (hd : ∀ t : ℝ, HasDerivAt g (g' t) t) (a b : ℝ) :
    AbsolutelyContinuousOnInterval g a b :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hg.continuousOn
    Set.countable_empty (fun t _ ↦ hd t) (hg'.intervalIntegrable a b)

private lemma ac_off_zero {g g' : ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ t : ℝ, t ≠ 0 → HasDerivAt g (g' t) t)
    (h1 : IntervalIntegrable g' volume (-1) 0) (h2 : IntervalIntegrable g' volume 0 1) :
    AbsolutelyContinuousOnInterval g (-1) 1 :=
  ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hg.continuousOn
    (Set.countable_singleton 0) (fun t ⟨_, hne⟩ ↦ hd t (Set.mem_singleton_iff.not.mp hne))
    (h1.trans h2)

private lemma iteratedDeriv_eval_poly (P : ℝ[X]) :
    ∀ m : ℕ, iteratedDeriv m (fun x : ℝ ↦ P.eval x) =
      fun x : ℝ ↦ (Polynomial.derivative^[m] P).eval x
  | 0 => by simp
  | m + 1 => by
      rw [iteratedDeriv_succ, iteratedDeriv_eval_poly P m, Function.iterate_succ_apply']
      exact funext fun x ↦ (Polynomial.hasDerivAt _ x).deriv

private lemma ac_iteratedDeriv_poly (P : ℝ[X]) (a b : ℝ) (m : ℕ) :
    AbsolutelyContinuousOnInterval (iteratedDeriv m (fun x : ℝ ↦ P.eval x)) a b := by
  rw [iteratedDeriv_eval_poly]
  exact ac_of_hasDerivAt_continuous (Polynomial.derivative^[m] P).continuous
    (Polynomial.derivative (Polynomial.derivative^[m] P)).continuous
    (Polynomial.derivative^[m] P).hasDerivAt a b

private lemma integrable_deriv_iteratedDeriv_poly (P : ℝ[X]) (a b : ℝ) (k : ℕ) :
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k (fun x : ℝ ↦ P.eval x))
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi := by
  rw [iteratedDeriv_eval_poly, show deriv (fun x : ℝ ↦ (Polynomial.derivative^[k] P).eval x) =
      fun x : ℝ ↦ (Polynomial.derivative (Polynomial.derivative^[k] P)).eval x from
    funext fun x ↦ (Polynomial.hasDerivAt _ x).deriv]
  exact ((Polynomial.continuous _).comp ((Polynomial.Chebyshev.continuous_affineIntervalMap a
    b).comp Real.continuous_cos)).intervalIntegrable 0 Real.pi

private lemma chebQuadCoeff_T_of_lt {n m d : ℕ} (hn : 1 ≤ n)
    (hpos : 0 < m + d) (hlt : m + d < 2 * n) :
    Polynomial.Chebyshev.chebyshevQuadCoeff
        (fun x ↦ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval x) n d = if d = m then 1 else 0 := by
  rw [Polynomial.Chebyshev.chebyshevQuadCoeff_eval_T hn m d,
    ite_eq_right (fun hdvd ↦ not_lt_of_ge (Nat.le_of_dvd hpos hdvd) hlt), zero_add]
  by_cases hdm : d = m
  · subst hdm; simp
  · have hndvd : ¬ (2 * (n : ℤ)) ∣ ((m : ℤ) - (d : ℤ)) := by
      rintro ⟨q, hq⟩
      have hq_ne : q ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hq; omega
      have habs : (2 * n : ℤ) ≤ |(m : ℤ) - (d : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * (n : ℤ))]
        exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hq_ne)
      rcases le_or_gt d m with hle | hgt <;> [rw [abs_of_nonneg (by omega)] at habs;
        rw [abs_of_neg (by omega)] at habs] <;> omega
    rw [ite_eq_right hndvd, ite_eq_right hdm]

private lemma det_pctAMatrix_one (f : ℝ → ℝ) {n n_p : ℕ} (hnp : 0 < n_p) :
    (pctAMatrix (-1) 1 f n n_p 1).det = Polynomial.Chebyshev.chebyshevQuadCoeff f n n_p := by
  rw [Matrix.det_fin_one, pctAMatrix_apply, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero,
    PowerSeries.seqCoeff_ofNat, pctSeq_of_pos _ _ _ _ hnp, comp_affine_unit]

private lemma pctDenPoly_one_eq {f : ℝ → ℝ} {n n_p : ℕ}
    (hA : (pctAMatrix (-1) 1 f n n_p 1).det ≠ 0) :
    pctDenPoly (-1) 1 f n n_p 1 = 1 - Polynomial.C ((pctAMatrix (-1) 1 f n (n_p + 1) 1).det /
      (pctAMatrix (-1) 1 f n n_p 1).det) * Polynomial.X := by
  let Q := pctDenPoly (-1) 1 f n n_p 1
  have h0 : Q.coeff 0 = 1 :=
    (Polynomial.coeff_zero_eq_eval_zero Q).trans (eval_zero_pctDenPoly hA)
  have h1 : Q.coeff 1 =
      -((pctAMatrix (-1) 1 f n (n_p + 1) 1).det / (pctAMatrix (-1) 1 f n n_p 1).det) := by
    dsimp only [Q]; rw [coeff_n_q_pctDenPoly]; ring
  have hdeg : Q.natDegree ≤ 1 := natDegree_pctDenPoly_le (-1) 1 f n n_p 1
  ext j; rcases j with _ | _ | j
  · simp [Q, h0]
  · simp [Q, h1, Polynomial.coeff_one]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))]
    simp [Polynomial.coeff_one]

/-! ### 1. Intended-domain joint non-vacuity witness (`pctWitnessFun`) -/

/-- Smooth intended-domain PCT witness `f(x) = T_6(x) + T_7(x)` on `[-1, 1]`. -/
noncomputable def pctWitnessFun (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ 6).eval x + (Polynomial.Chebyshev.T ℝ 7).eval x

theorem pctWitnessFun_def : pctWitnessFun =
    fun x ↦ (Polynomial.Chebyshev.T ℝ 6).eval x + (Polynomial.Chebyshev.T ℝ 7).eval x := by rfl

@[simp, grind =] theorem pctWitnessFun_apply (x : ℝ) : pctWitnessFun x =
    (Polynomial.Chebyshev.T ℝ 6).eval x + (Polynomial.Chebyshev.T ℝ 7).eval x := by rfl

private lemma chebQuadCoeff_pctWitnessFun {d : ℕ} (hd : d ≤ 12) :
    Polynomial.Chebyshev.chebyshevQuadCoeff pctWitnessFun 10 d =
      (if d = 6 then 1 else 0) + (if d = 7 then 1 else 0) := by
  rw [pctWitnessFun_def, Polynomial.Chebyshev.chebyshevQuadCoeff_add]
  have h6 := chebQuadCoeff_T_of_lt (n := 10) (m := 6) (d := d) (by omega) (by omega) (by omega)
  have h7 := chebQuadCoeff_T_of_lt (n := 10) (m := 7) (d := d) (by omega) (by omega) (by omega)
  exact congrArg₂ (· + ·) h6 h7

private lemma det_pctWitness_six : (pctAMatrix (-1) 1 pctWitnessFun 10 6 1).det = 1 := by
  rw [det_pctAMatrix_one _ (by omega), chebQuadCoeff_pctWitnessFun (by omega)]; norm_num

private lemma det_pctWitness_seven : (pctAMatrix (-1) 1 pctWitnessFun 10 7 1).det = 1 := by
  rw [det_pctAMatrix_one _ (by omega), chebQuadCoeff_pctWitnessFun (by omega)]; norm_num

/-- Exact `[6 / 1]` PCT denominator polynomial `Q_1(z) = 1 - z` for `pctWitnessFun` (`n = 10`). -/
theorem pctDenPoly_pctWitnessFun :
    pctDenPoly (-1) 1 pctWitnessFun 10 6 1 = 1 - Polynomial.X := by
  rw [pctDenPoly_one_eq (det_pctWitness_six.trans_ne one_ne_zero), det_pctWitness_six,
    det_pctWitness_seven, div_one, map_one, one_mul]

/-- Exact `[6 / 1]` PCT numerator polynomial `P_6(z) = z^6` for `pctWitnessFun` (`n = 10`). -/
theorem pctNumPoly_pctWitnessFun :
    pctNumPoly (-1) 1 pctWitnessFun 10 6 1 = Polynomial.X ^ 6 := by
  symm; refine eq_pctNumPoly_of_isFrobeniusPadeApprox
    (det_pctWitness_six.trans_ne one_ne_zero) (Q := 1 - Polynomial.X) ?_ (by simp)
  rw [PowerSeries.isFrobeniusPadeApprox_mk_iff_mulVec]
  refine ⟨by simp, (Polynomial.natDegree_sub_le _ _).trans (by simp),
    fun h0 ↦ by have := congrArg (fun p : ℝ[X] ↦ p.coeff 0) h0; simp at this, ?_, ?_⟩
  · ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;>
      simp [PowerSeries.padeCMatrix_apply, Polynomial.coeff_one, Polynomial.coeff_X,
        comp_affine_unit, chebQuadCoeff_pctWitnessFun]
  · ext i; fin_cases i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp [PowerSeries.padeTMatrix_apply, Polynomial.coeff_one, Polynomial.coeff_X,
      comp_affine_unit, chebQuadCoeff_pctWitnessFun]

/-- Every Boutroux–Cartan cover `(m, c, r)` for `pctWitnessFun` (`k = 2, n₀ = 8, n = 10,
n_p = 6, n_q = 1`) has `m = 1`, `1 ∈ closedBall (c 0) (r 0)` with `r 0 < 1`, and excludes `z = -1`
corresponding to `x = -1`. -/
theorem boutrouxCover_pctWitnessFun_excludes_neg_one {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ 1)
    (c : Fin m → ℂ) (r : Fin m → ℝ)
    (hr_sum : ∑ j, r j ≤ 2 * Real.exp 1 * (((((1 : ℕ) : ℝ) * max 1 (((1 : ℕ) : ℝ) *
      (1 - (-1 : ℝ)))) / (((if 6 + 1 < 10 then 6 else min (6 + 1) (2 * 10 - (6 + 1)) : ℕ) : ℝ) -
        ((2 : ℕ) : ℝ)) ^ 2) ^ (1 / ((1 : ℕ) : ℝ))))
    (hcov : ∀ z : ℂ, ((pctDenPoly (-1) 1 pctWitnessFun 10 6 1).map Complex.ofRealHom).IsRoot z →
      ∃ j, z ∈ Metric.closedBall (c j) (r j)) :
    m = 1 ∧ r ⟨0, hm1⟩ < 1 ∧ (1 : ℂ) ∈ Metric.closedBall (c ⟨0, hm1⟩) (r ⟨0, hm1⟩) ∧
    Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv (-1) 1 (-1))) ∉
      ⋃ j, Metric.closedBall (c j) (r j) := by
  obtain rfl : m = 1 := le_antisymm hmn hm1
  rw [Fin.sum_univ_one, ite_eq_left (by omega : 6 + 1 < 10), show ((((1 : ℕ) : ℝ) *
    max 1 (((1 : ℕ) : ℝ) * (1 - (-1 : ℝ)))) / (((6 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) ^ 2) ^
      (1 / ((1 : ℕ) : ℝ)) = 1 / 8 by norm_num] at hr_sum
  have hexp : Real.exp 1 < 4 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
    have h2 := mul_lt_mul'' h1 h1 (by positivity) (by positivity)
    rw [← Real.exp_add, show (-1 / 2 : ℝ) + -1 / 2 = -1 by norm_num, Real.exp_neg] at h2
    have h3 := mul_lt_mul_of_pos_right h2 (Real.exp_pos 1)
    rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h3; linarith
  obtain ⟨j0, hj0⟩ := hcov 1 (by rw [pctDenPoly_pctWitnessFun, Polynomial.IsRoot.def]; simp)
  fin_cases j0
  refine ⟨rfl, by change r 0 < 1; linarith, hj0, ?_⟩
  rw [Polynomial.Chebyshev.affineIntervalInv_left, Real.arccos_neg_one, mul_comm,
    Complex.exp_pi_mul_I, Set.mem_iUnion]
  rintro ⟨j, hj⟩; fin_cases j; dsimp at hj0 hj
  have htri : dist (-1 : ℂ) 1 ≤ dist (-1 : ℂ) (c 0) + dist (c 0) 1 := dist_triangle _ _ _
  rw [dist_comm (c 0) 1, show dist (-1 : ℂ) 1 = 2 by rw [Complex.dist_eq]; norm_num] at htri
  linarith [Metric.mem_closedBall.mp hj0, Metric.mem_closedBall.mp hj]

/-- Joint intended-domain non-vacuity witness: `pctWitnessFun` satisfies all hypotheses of
`pct_error_estimate` and `abs_chebInterval_sub_pctEvalR_lt` jointly on `[-1, 1]` (`k = 2, n₀ = 8,
n = 10, n_p = 6, n_q = 1`) and yields an unconditional strict pointwise error bound at `x = -1`
for every `ν ∈ (0, 1)`. -/
theorem pctWitnessFun_joint_nonvacuous_at_neg_one :
    (∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m pctWitnessFun) (-1) 1) ∧
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 pctWitnessFun)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi ∧
    (pctAMatrix (-1) 1 pctWitnessFun 10 6 1).det = 1 ∧
    (pctAMatrix (-1) 1 pctWitnessFun 10 7 1).det = 1 ∧
    (∀ ν ∈ Set.Ioo (0 : ℝ) 1,
      |Polynomial.Chebyshev.chebyshevQuadPartialSum
            (pctWitnessFun ∘ Polynomial.Chebyshev.affineIntervalMap (-1) 1) (6 + 1) 10
            (Polynomial.Chebyshev.affineIntervalInv (-1) 1 (-1)) -
          pctEvalR (-1) 1 pctWitnessFun 10 6 1 (-1)| <
        (1 / (2 * ((1 : ℕ) : ℝ)) ^ ν) *
          (4 * Polynomial.Chebyshev.chebyshevTNorm (-1) 1 (iteratedDeriv 2 pctWitnessFun) *
            pctDenRatio (pctDenPoly (-1) 1 pctWitnessFun 10 6 1) 1 le_rfl /
            (((2 : ℕ) : ℝ) * Real.pi)) * ((1 - (-1 : ℝ)) / 2) ^ (((2 : ℕ) : ℝ) + 1 - ν)) := by
  have hev : pctWitnessFun =
      fun x ↦ (Polynomial.Chebyshev.T ℝ 6 + Polynomial.Chebyshev.T ℝ 7).eval x :=
    funext fun x ↦ by simp [pctWitnessFun_apply]
  have hac : ∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m pctWitnessFun) (-1) 1 :=
    fun m _ ↦ by rw [hev]; exact ac_iteratedDeriv_poly _ (-1) 1 m
  have hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 pctWitnessFun)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi := by
    rw [hev]; exact integrable_deriv_iteratedDeriv_poly _ (-1) 1 2
  refine ⟨hac, hint, det_pctWitness_six, det_pctWitness_seven, ?_⟩
  obtain ⟨m, hm1, hmn, c, r, -, hr_sum, hcov, hbd⟩ :=
    abs_chebInterval_sub_pctEvalR_lt (a := -1) (b := 1) (f := pctWitnessFun)
      (k := 2) (n₀ := 8) (n := 10) (n_p := 6) (n_q := 1) (by norm_num) (by omega) (by omega)
      (by omega) le_rfl (by omega) hac hint (det_pctWitness_six.trans_ne one_ne_zero)
      (det_pctWitness_seven.trans_ne one_ne_zero)
  have hout := (boutrouxCover_pctWitnessFun_excludes_neg_one hm1 hmn c r hr_sum hcov).2.2.2
  exact fun ν hν ↦ hbd ν hν (-1) (by norm_num) hout

/-! ### 2. Counterexample on top-derivative absolute continuity (`reluFun`) -/

/-- Piecewise-linear ReLU function `f(x) = max 0 x` on `ℝ`. -/
noncomputable def reluFun (x : ℝ) : ℝ := max 0 x

theorem reluFun_def : reluFun = fun x ↦ max 0 x := by rfl

@[simp, grind =] theorem reluFun_apply (x : ℝ) : reluFun x = max 0 x := by rfl

private lemma hasDerivAt_reluFun_of_neg {x : ℝ} (hx : x < 0) : HasDerivAt reluFun 0 x :=
  (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds hx] with t ht; exact max_eq_left ht.le

private lemma hasDerivAt_reluFun_of_pos {x : ℝ} (hx : 0 < x) : HasDerivAt reluFun 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hx] with t ht; exact max_eq_right ht.le

/-- Outside `θ = π / 2`, the classical second derivative of `reluFun` at `cos θ` vanishes on
`[0, π]`. -/
theorem deriv_iteratedDeriv_one_reluFun_cos_eq_zero {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi \ {Real.pi / 2}) :
    deriv (iteratedDeriv 1 reluFun) (Real.cos θ) = 0 := by
  rw [iteratedDeriv_one]
  have hcos_ne : Real.cos θ ≠ 0 := by
    rcases lt_or_gt_of_ne (Set.mem_singleton_iff.not.mp hθ.2) with hlt | hgt
    · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1.1, Real.pi_pos], hlt⟩).ne'
    · have hp := Real.cos_pos_of_mem_Ioo (x := Real.pi - θ) ⟨by linarith [hθ.1.2], by linarith⟩
      rw [Real.cos_pi_sub] at hp; linarith
  rcases lt_or_gt_of_ne hcos_ne with hlt | hgt
  · refine ((hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Iio_mem_nhds hlt] with t ht; exact (hasDerivAt_reluFun_of_neg ht).deriv
  · refine ((hasDerivAt_const _ (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
    filter_upwards [Ioi_mem_nhds hgt] with t ht; exact (hasDerivAt_reluFun_of_pos ht).deriv

/-- Exact second Chebyshev cosine coefficient `c_2(reluFun) = 2 / (3 * π) > 0`. -/
theorem chebyshevCosCoeff_reluFun_two :
    Polynomial.Chebyshev.chebyshevCosCoeff reluFun 2 = 2 / (3 * Real.pi) := by
  rw [Polynomial.Chebyshev.chebyshevCosCoeff_def]
  have hcont : Continuous (fun θ : ℝ ↦ reluFun (Real.cos θ) * Real.cos (((2 : ℕ) : ℝ) * θ)) :=
    (continuous_const.max Real.continuous_cos).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (Real.pi / 2)) (hcont.intervalIntegrable (Real.pi / 2) Real.pi)]
  have hright : ∫ θ in (Real.pi / 2)..Real.pi,
      reluFun (Real.cos θ) * Real.cos (((2 : ℕ) : ℝ) * θ) = 0 := by
    refine (intervalIntegral.integral_congr fun θ hθ ↦ ?_).trans intervalIntegral.integral_zero
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
    simp [reluFun_apply, max_eq_left
      (Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 (by linarith [hθ.2, Real.pi_pos]))]
  have hleft_eq : ∫ θ in (0 : ℝ)..(Real.pi / 2),
      reluFun (Real.cos θ) * Real.cos (((2 : ℕ) : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos (2 * θ) := by
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hθ
    simp [reluFun_apply, max_eq_right
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)]
  let F : ℝ → ℝ := fun θ ↦ (1 / 2 : ℝ) * Real.sin θ + (1 / 6 : ℝ) * Real.sin (3 * θ)
  have hFd : ∀ θ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt F (Real.cos θ * Real.cos (2 * θ)) θ := fun θ _ ↦
    (((Real.hasDerivAt_sin θ).const_mul (1 / 2 : ℝ)).add
      (((Real.hasDerivAt_sin (3 * θ)).comp θ
        ((hasDerivAt_id θ).const_mul 3)).const_mul (1 / 6 : ℝ))).congr_deriv
      (by rw [Real.cos_two_mul, Real.cos_three_mul]; ring)
  have hleft : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ * Real.cos (2 * θ) = 1 / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFd ((Real.continuous_cos.mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
    dsimp only [F]
    rw [Real.sin_three_mul, Real.sin_pi_div_two, mul_zero, Real.sin_zero]; norm_num
  rw [hright, add_zero, hleft_eq, hleft]; ring

/-- Counterexample showing that absolute continuity for `m < k` alone (without `m = k`) fails to
validate either the classical-`V_k` Chebyshev coefficient bound or the `L^1` quadrature error
bound for `reluFun` (`k = 1`). -/
theorem reluFun_counterexample_unrepaired_chebyshev :
    (∀ m < 1, AbsolutelyContinuousOnInterval (iteratedDeriv m reluFun) (-1) 1) ∧
    ¬ AbsolutelyContinuousOnInterval (iteratedDeriv 1 reluFun) (-1) 1 ∧
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 1 reluFun)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi ∧
    Polynomial.Chebyshev.chebyshevTNorm (-1) 1 (iteratedDeriv 1 reluFun) = 0 ∧
    Polynomial.Chebyshev.chebyshevCosCoeff reluFun 2 = 2 / (3 * Real.pi) ∧
    chebUpperBoundT (-1) 1 0 1 1 2 = 0 ∧
    0 < ∫ x in (-1 : ℝ)..1, |reluFun x - chebIntervalApprox (-1) 1 reluFun 1 2 x| := by
  have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 Real.pi →
      deriv (iteratedDeriv 1 reluFun)
        (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ)) = 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with θ hne hmem
    rw [Set.uIoc_of_le Real.pi_pos.le] at hmem
    rw [Polynomial.Chebyshev.affineIntervalMap_neg_one_one,
      deriv_iteratedDeriv_one_reluFun_cos_eq_zero ⟨⟨hmem.1.le, hmem.2⟩, hne⟩]
  refine ⟨fun m hm ↦ ?_, ?_, ?_, ?_, chebyshevCosCoeff_reluFun_two,
    by rw [chebUpperBoundT_of_lt (by omega : 1 < 2)]; ring, ?_⟩
  · obtain rfl : m = 0 := by omega
    rw [iteratedDeriv_zero]
    refine ac_off_zero (g' := fun t ↦ if 0 < t then 1 else 0)
      (continuous_const.max continuous_id) (fun t hne ↦ ?_) ?_ ?_
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le)]; exact hasDerivAt_reluFun_of_neg hlt
      · rw [ite_eq_left hgt]; exact hasDerivAt_reluFun_of_pos hgt
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact (ite_eq_right (not_lt.mpr ht.2)).symm
    · refine (intervalIntegrable_const (c := (1 : ℝ))).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact (ite_eq_left ht.1).symm
  · rw [iteratedDeriv_one]; intro hac
    have hc : ContinuousOn (deriv reluFun) (Set.Icc (-1) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using hac.continuousOn
    have hcw : ContinuousWithinAt (deriv reluFun) (Set.Icc (-1) 1) 0 := hc 0 (by norm_num)
    let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hu_m : ∀ n, u n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
      ⟨by linarith [show 0 ≤ u n by positivity],
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
    have hn_m : ∀ n, -u n ∈ Set.Icc (-1 : ℝ) 1 := fun n ↦
      ⟨by linarith [(hu_m n).2], by linarith [(hu_m n).1]⟩
    have hlim1 := hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, Eventually.of_forall hu_m⟩)
    have hlim0 := hcw.tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hu.neg, Eventually.of_forall hn_m⟩)
    have heq1 : (fun n ↦ deriv reluFun (u n)) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ (hasDerivAt_reluFun_of_pos (by dsimp [u]; positivity)).deriv
    have heq0 : (fun n ↦ deriv reluFun (-u n)) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ (hasDerivAt_reluFun_of_neg (neg_neg_of_pos (by dsimp [u]; positivity))).deriv
    rw [Function.comp_def, heq1] at hlim1; rw [Function.comp_def, heq0] at hlim0
    linarith [tendsto_nhds_unique hlim1 tendsto_const_nhds,
      tendsto_nhds_unique hlim0 tendsto_const_nhds]
  · exact (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
        (hae.mono fun _ h hm ↦ (h hm).symm))
  · rw [Polynomial.Chebyshev.chebyshevTNorm_def, intervalIntegral.integral_congr_ae
      (hae.mono fun _ h hm ↦ by rw [h hm, abs_zero]), intervalIntegral.integral_zero]
  · let g : ℝ → ℝ := fun x ↦ |reluFun x - chebIntervalApprox (-1) 1 reluFun 1 2 x|
    have hg_cont : Continuous g := ((continuous_const.max continuous_id).sub
      (continuous_chebIntervalApprox (-1) 1 reluFun 1 2)).abs
    have hg_ne : ∃ x₀ ∈ Set.Ioo (-1 : ℝ) 1, 0 < g x₀ := by
      by_contra! hall
      have hform : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, reluFun x =
          Polynomial.Chebyshev.chebyshevQuadCoeff reluFun 2 0 / 2 +
            Polynomial.Chebyshev.chebyshevQuadCoeff reluFun 2 1 * x := fun x hx ↦ by
        rw [sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hall x hx) (abs_nonneg _))),
          chebIntervalApprox_neg_one_one, Polynomial.Chebyshev.chebyshevQuadPartialSum_def,
          show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, Polynomial.Chebyshev.T_zero,
          show Polynomial.Chebyshev.T ℝ (1 : ℕ) = Polynomial.Chebyshev.T ℝ 1 from rfl,
          Polynomial.Chebyshev.T_one, Polynomial.eval_one, Polynomial.eval_X, mul_one]
      have hm1 := hform (-1 / 2) (by norm_num); have h0 := hform 0 (by norm_num)
      have hp1 := hform (1 / 2) (by norm_num)
      simp only [reluFun_apply, max_eq_left (by norm_num : (-1 / 2 : ℝ) ≤ 0), max_self,
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hm1 h0 hp1
      linarith
    obtain ⟨x₀, hx₀, hx₀_pos⟩ := hg_ne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt continuous_const hg_cont) x₀ hx₀_pos
    let a₁ : ℝ := max (-1) (x₀ - δ / 2); let b₁ : ℝ := min 1 (x₀ + δ / 2)
    have hab₁ : a₁ < b₁ := max_lt (lt_min (by norm_num) (by linarith [hx₀.1]))
      (lt_min (by linarith [hx₀.2]) (by linarith))
    have hpos : 0 < ∫ x in a₁..b₁, g x :=
      intervalIntegral.intervalIntegral_pos_of_pos_on (hg_cont.intervalIntegrable a₁ b₁)
        (fun x hx ↦ hball <| by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2, le_max_right (-1) (x₀ - δ / 2),
            min_le_right 1 (x₀ + δ / 2)]) hab₁
    have hs1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1) a₁)
      (hg_cont.intervalIntegrable (μ := volume) a₁ b₁)
    have hs2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) (-1) b₁)
      (hg_cont.intervalIntegrable (μ := volume) b₁ 1)
    have hn1 : 0 ≤ ∫ x in (-1 : ℝ)..a₁, g x :=
      intervalIntegral.integral_nonneg (le_max_left _ _) (fun _ _ ↦ abs_nonneg _)
    have hn2 : 0 ≤ ∫ x in b₁..1, g x :=
      intervalIntegral.integral_nonneg (min_le_left _ _) (fun _ _ ↦ abs_nonneg _)
    linarith

/-! ### 3. Counterexamples on Padé Toeplitz normality (`T_4` and `T_3`) -/

/-- Smoothness and non-existence of a Baker `[3 / 1]` Padé approximant (`q_0 ≠ 0`) for
`f₄(x) = T_4(x)` (`k = 2, n₀ = 5, n = 6, n_p = 3, n_q = 1`) when `det A_3^{(1)} = 0`. -/
theorem not_exists_isBakerPadeApprox_eval_T_four :
    let f₄ : ℝ → ℝ := fun x ↦ (Polynomial.Chebyshev.T ℝ 4).eval x
    (∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m f₄) (-1) 1) ∧
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 f₄)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi ∧
    (pctAMatrix (-1) 1 f₄ 6 3 1).det = 0 ∧ (pctAMatrix (-1) 1 f₄ 6 4 1).det = 1 ∧
    ¬ ∃ P Q : ℝ[X],
      PowerSeries.IsBakerPadeApprox (PowerSeries.mk (pctSeq (-1) 1 f₄ 6)) 3 1 P Q := by
  intro f₄
  have hc3 : Polynomial.Chebyshev.chebyshevQuadCoeff f₄ 6 3 = 0 := by
    simpa using chebQuadCoeff_T_of_lt (n := 6) (m := 4) (d := 3) (by omega) (by omega) (by omega)
  have hc4 : Polynomial.Chebyshev.chebyshevQuadCoeff f₄ 6 4 = 1 := by
    simpa using chebQuadCoeff_T_of_lt (n := 6) (m := 4) (d := 4) (by omega) (by omega) (by omega)
  refine ⟨fun m _ ↦ ac_iteratedDeriv_poly _ (-1) 1 m,
    integrable_deriv_iteratedDeriv_poly _ (-1) 1 2,
    (det_pctAMatrix_one f₄ (by omega)).trans hc3,
    (det_pctAMatrix_one f₄ (by omega)).trans hc4, ?_⟩
  rintro ⟨P, Q, hB⟩
  rcases (PowerSeries.isBakerPadeApprox_mk_iff_mulVec _ 3 1 P Q).mp hB with ⟨_, _, hunit, _, hT⟩
  have hrow0 := congrFun hT 0
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at hrow0
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, PowerSeries.padeTMatrix_apply] at hrow0
  have h0 : Q.coeff 0 = 0 := by simpa [comp_affine_unit, hc3, hc4] using hrow0
  exact not_isUnit_zero (((Polynomial.coeff_zero_eq_eval_zero Q).symm.trans h0) ▸ hunit)

/-- Degeneracy witness for `f₃(x) = T_3(x)` (`k = 2, n₀ = 5, n = 6, n_p = 3, n_q = 1`):
although `det A_3^{(1)} = 1 ≠ 0` yields a unique normalized Baker `[3 / 1]` approximant
`(z^3, 1)`, `det A_4^{(1)} = 0` forces `q_{n_q} = 0`, `deg Q_1 = 0 < n_q`, and
`pctDenRatio = 0`. -/
theorem eval_T_three_pade_degeneracy :
    let f₃ : ℝ → ℝ := fun x ↦ (Polynomial.Chebyshev.T ℝ 3).eval x
    (∀ m ≤ 2, AbsolutelyContinuousOnInterval (iteratedDeriv m f₃) (-1) 1) ∧
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 f₃)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi ∧
    (pctAMatrix (-1) 1 f₃ 6 3 1).det = 1 ∧ (pctAMatrix (-1) 1 f₃ 6 4 1).det = 0 ∧
    PowerSeries.IsBakerPadeApprox (PowerSeries.mk (pctSeq (-1) 1 f₃ 6)) 3 1
      (pctNumPoly (-1) 1 f₃ 6 3 1) (pctDenPoly (-1) 1 f₃ 6 3 1) ∧
    pctDenPoly (-1) 1 f₃ 6 3 1 = 1 ∧ pctNumPoly (-1) 1 f₃ 6 3 1 = Polynomial.X ^ 3 ∧
    (pctDenPoly (-1) 1 f₃ 6 3 1).coeff 1 = 0 ∧ (pctDenPoly (-1) 1 f₃ 6 3 1).natDegree = 0 ∧
    pctDenRatio (pctDenPoly (-1) 1 f₃ 6 3 1) 1 le_rfl = 0 := by
  intro f₃
  have hc : ∀ d ≤ 4, Polynomial.Chebyshev.chebyshevQuadCoeff f₃ 6 d = if d = 3 then 1 else 0 :=
    fun d _ ↦ chebQuadCoeff_T_of_lt (n := 6) (m := 3) (d := d) (by omega) (by omega) (by omega)
  have hdet3 : (pctAMatrix (-1) 1 f₃ 6 3 1).det = 1 := by
    rw [det_pctAMatrix_one f₃ (by omega), hc 3 (by omega)]; norm_num
  have hdet4 : (pctAMatrix (-1) 1 f₃ 6 4 1).det = 0 := by
    rw [det_pctAMatrix_one f₃ (by omega), hc 4 (by omega)]; norm_num
  have hA : (pctAMatrix (-1) 1 f₃ 6 3 1).det ≠ 0 := hdet3.trans_ne one_ne_zero
  have hQ : pctDenPoly (-1) 1 f₃ 6 3 1 = 1 := by
    rw [pctDenPoly_one_eq hA, hdet3, hdet4, zero_div, map_zero, zero_mul, sub_zero]
  have hP : pctNumPoly (-1) 1 f₃ 6 3 1 = Polynomial.X ^ 3 := by
    symm; refine eq_pctNumPoly_of_isFrobeniusPadeApprox hA (Q := 1) ?_ Polynomial.eval_one
    rw [PowerSeries.isFrobeniusPadeApprox_mk_iff_mulVec]
    refine ⟨by simp, by simp, one_ne_zero, ?_, ?_⟩
    · ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fin_cases i <;>
        simp [PowerSeries.padeCMatrix_apply, comp_affine_unit, hc, Polynomial.coeff_one]
    · ext i; fin_cases i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [PowerSeries.padeTMatrix_apply, comp_affine_unit, hc, Polynomial.coeff_one]
  exact ⟨fun m _ ↦ ac_iteratedDeriv_poly _ (-1) 1 m,
    integrable_deriv_iteratedDeriv_poly _ (-1) 1 2, hdet3, hdet4, isBakerPadeApprox_pct hA,
    hQ, hP, by rw [hQ, Polynomial.coeff_one]; norm_num, by rw [hQ, Polynomial.natDegree_one],
    by rw [hQ, pctDenRatio_def]; simp [Polynomial.coeff_one]⟩

/-! ### 4. Counterexample on unscaled Toeplitz flip (`flipCounterexampleFun`) -/

/-- Smooth polynomial `f(x) = T_2(x) + 2 * T_3(x)` refuting the unscaled denominator flip formula
when `q_{n_q}^{n+j} ≠ 1`. -/
noncomputable def flipCounterexampleFun (x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.T ℝ 2).eval x + 2 * (Polynomial.Chebyshev.T ℝ 3).eval x

theorem flipCounterexampleFun_def : flipCounterexampleFun =
    fun x ↦ (Polynomial.Chebyshev.T ℝ 2).eval x + 2 * (Polynomial.Chebyshev.T ℝ 3).eval x := by
  rfl

@[simp, grind =] theorem flipCounterexampleFun_apply (x : ℝ) : flipCounterexampleFun x =
    (Polynomial.Chebyshev.T ℝ 2).eval x + 2 * (Polynomial.Chebyshev.T ℝ 3).eval x := by rfl

/-- Counterexample to the unscaled denominator flip identity (`n = 4, n_q = 1, j = 1`): both
Toeplitz determinants `det A_2^{(1)} = 1` and `det A_5^{(1)} = -2` are nonzero,
`q^{[2/1]} = ![1, -2]`, `flipMatrix 2 *ᵥ q^{[5/1]} = ![-1 / 2, 1]`, and the two differ. -/
theorem pctDenVec_flipCounterexampleFun_ne_flip :
    (pctAMatrix (-1) 1 flipCounterexampleFun 4 2 1).det = 1 ∧
    (pctAMatrix (-1) 1 flipCounterexampleFun 4 5 1).det = -2 ∧
    pctDenVec (-1) 1 flipCounterexampleFun 4 2 1 = ![1, -2] ∧
    flipMatrix 2 *ᵥ pctDenVec (-1) 1 flipCounterexampleFun 4 5 1 = ![-1 / 2, 1] ∧
    pctDenVec (-1) 1 flipCounterexampleFun 4 (4 - 1 - 1) 1 ≠
      flipMatrix (1 + 1) *ᵥ pctDenVec (-1) 1 flipCounterexampleFun 4 (4 + 1) 1 := by
  have hc : ∀ d ≤ 3, 0 < d → Polynomial.Chebyshev.chebyshevQuadCoeff flipCounterexampleFun 4 d =
      (if d = 2 then 1 else 0) + 2 * (if d = 3 then 1 else 0) := fun d _ _ ↦ by
    rw [flipCounterexampleFun_def, Polynomial.Chebyshev.chebyshevQuadCoeff_add,
      Polynomial.Chebyshev.chebyshevQuadCoeff_const_mul]
    have h2 := chebQuadCoeff_T_of_lt (n := 4) (m := 2) (d := d) (by omega) (by omega) (by omega)
    have h3 := chebQuadCoeff_T_of_lt (n := 4) (m := 3) (d := d) (by omega) (by omega) (by omega)
    exact congrArg₂ (fun a b ↦ a + 2 * b) h2 h3
  have hc2 : Polynomial.Chebyshev.chebyshevQuadCoeff flipCounterexampleFun 4 2 = 1 := by
    rw [hc 2 (by omega) (by omega)]; norm_num
  have hc3 : Polynomial.Chebyshev.chebyshevQuadCoeff flipCounterexampleFun 4 3 = 2 := by
    rw [hc 3 (by omega) (by omega)]; norm_num
  have hc5 : Polynomial.Chebyshev.chebyshevQuadCoeff flipCounterexampleFun 4 5 = -2 := by
    simpa [hc3] using Polynomial.Chebyshev.chebyshevQuadCoeff_odd_mul_add_of_le
      flipCounterexampleFun odd_one (by omega : 1 ≤ 4) (j := 1) (by omega)
  have hdet2 : (pctAMatrix (-1) 1 flipCounterexampleFun 4 2 1).det = 1 :=
    (det_pctAMatrix_one _ (by omega)).trans hc2
  have hdet3 : (pctAMatrix (-1) 1 flipCounterexampleFun 4 3 1).det = 2 :=
    (det_pctAMatrix_one _ (by omega)).trans hc3
  have hdet5 : (pctAMatrix (-1) 1 flipCounterexampleFun 4 5 1).det = -2 :=
    (det_pctAMatrix_one _ (by omega)).trans hc5
  have hA2 : (pctAMatrix (-1) 1 flipCounterexampleFun 4 2 1).det ≠ 0 := hdet2.trans_ne one_ne_zero
  have hA5 : (pctAMatrix (-1) 1 flipCounterexampleFun 4 5 1).det ≠ 0 := by rw [hdet5]; norm_num
  have hq2 : pctDenVec (-1) 1 flipCounterexampleFun 4 2 1 = ![1, -2] := by
    ext k; fin_cases k
    · simpa [pctDenVec_def] using PowerSeries.padeDenVec_zero hA2
    · change pctDenVec (-1) 1 flipCounterexampleFun 4 2 1 (Fin.last 1) = -2
      rw [pctDenVec_def, PowerSeries.padeDenVec_last, ← pctAMatrix_def, ← pctAMatrix_def,
        hdet2, hdet3]; norm_num
  have hq5 : pctDenVec (-1) 1 flipCounterexampleFun 4 5 1 = ![1, -1 / 2] := by
    ext k; fin_cases k
    · simpa [pctDenVec_def] using PowerSeries.padeDenVec_zero hA5
    · change pctDenVec (-1) 1 flipCounterexampleFun 4 5 1 (Fin.last 1) = -1 / 2
      rw [pctDenVec_add_last_eq (-1) 1 flipCounterexampleFun (n := 4) (n_q := 1) (j := 1)
        (by omega) (by omega), hdet2, hdet5]; norm_num
  have hflip : flipMatrix 2 *ᵥ pctDenVec (-1) 1 flipCounterexampleFun 4 5 1 = ![-1 / 2, 1] := by
    rw [hq5]; ext k; rw [flipMatrix_mulVec]; fin_cases k <;> rfl
  refine ⟨hdet2, hdet5, hq2, hflip, fun heq ↦ ?_⟩
  change pctDenVec (-1) 1 flipCounterexampleFun 4 2 1 =
    flipMatrix 2 *ᵥ pctDenVec (-1) 1 flipCounterexampleFun 4 5 1 at heq
  have h0 := congrFun heq 0; rw [hq2, hflip] at h0; norm_num at h0

/-! ### 5. Counterexample on subinterval `V_k` divergence (`cuspCounterexampleFun`) -/

/-- `C^2` cusp function `f(x) = (8 / 15) * (max 0 x) ^ (5 / 2)` on `ℝ`. -/
noncomputable def cuspCounterexampleFun (x : ℝ) : ℝ :=
  (8 / 15 : ℝ) * (max 0 x) ^ (5 / 2 : ℝ)

theorem cuspCounterexampleFun_def :
    cuspCounterexampleFun = fun x ↦ (8 / 15 : ℝ) * (max 0 x) ^ (5 / 2 : ℝ) := by rfl

@[simp, grind =] theorem cuspCounterexampleFun_apply (x : ℝ) :
    cuspCounterexampleFun x = (8 / 15 : ℝ) * (max 0 x) ^ (5 / 2 : ℝ) := by rfl

private lemma hasDerivAt_max_zero_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ p) (p * (max 0 x) ^ (p - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, Real.zero_rpow (by linarith), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with t ht
    rw [max_eq_left ht.le, Real.zero_rpow (by linarith)]
  · rw [max_self, Real.zero_rpow (by linarith), mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hc : Continuous (fun t : ℝ ↦ |t| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (p - 1)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) hlim
    rw [zero_add, max_self, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rcases le_or_gt t 0 with ht | ht
    · rw [max_eq_left ht, Real.zero_rpow (by linarith), mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg t) _
    · rw [max_eq_right ht.le, ← Real.rpow_neg_one t, ← Real.rpow_add ht,
        show (-1 : ℝ) + p = p - 1 by ring, abs_of_nonneg (Real.rpow_nonneg ht.le _),
        abs_of_pos ht]
  · rw [max_eq_right hx.le]
    refine (Real.hasDerivAt_rpow_const (p := p) (Or.inl hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with t ht; rw [max_eq_right ht.le]

/-- First derivative `f'(x) = (4 / 3) * (max 0 x) ^ (3 / 2)` of `cuspCounterexampleFun` on `ℝ`. -/
theorem iteratedDeriv_one_cuspCounterexampleFun (x : ℝ) :
    iteratedDeriv 1 cuspCounterexampleFun x = (4 / 3 : ℝ) * (max 0 x) ^ (3 / 2 : ℝ) := by
  rw [iteratedDeriv_one, cuspCounterexampleFun_def,
    ((hasDerivAt_max_zero_rpow (by norm_num : (1 : ℝ) < 5 / 2) x).const_mul (8 / 15 : ℝ)).deriv,
    show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]; ring

/-- Second derivative `f''(x) = 2 * (max 0 x) ^ (1 / 2)` of `cuspCounterexampleFun` on `ℝ`. -/
theorem iteratedDeriv_two_cuspCounterexampleFun (x : ℝ) :
    iteratedDeriv 2 cuspCounterexampleFun x = 2 * (max 0 x) ^ (1 / 2 : ℝ) := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
    funext iteratedDeriv_one_cuspCounterexampleFun,
    ((hasDerivAt_max_zero_rpow (by norm_num : (1 : ℝ) < 3 / 2) x).const_mul (4 / 3 : ℝ)).deriv,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring

private lemma hasDerivAt_cusp2_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (iteratedDeriv 2 cuspCounterexampleFun) 0 x := by
  rw [funext iteratedDeriv_two_cuspCounterexampleFun]
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with t ht
  rw [max_eq_left ht.le, Real.zero_rpow (by norm_num), mul_zero]

private lemma hasDerivAt_cusp2_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv 2 cuspCounterexampleFun) (x ^ (-1 / 2 : ℝ)) x := by
  rw [funext iteratedDeriv_two_cuspCounterexampleFun]
  refine (((Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ)) (Or.inl hx.ne')).const_mul 2
    ).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds hx] with t ht; simp [max_eq_right ht.le]
  · rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]; ring

/-- For all `m ≤ 2`, `iteratedDeriv m cuspCounterexampleFun` is absolutely continuous on
`[-1, 1]`. -/
theorem absolutelyContinuousOnInterval_iteratedDeriv_cuspCounterexampleFun {m : ℕ} (hm : m ≤ 2) :
    AbsolutelyContinuousOnInterval (iteratedDeriv m cuspCounterexampleFun) (-1) 1 := by
  have hcm : ∀ c p : ℝ, 0 < p → Continuous (fun x : ℝ ↦ c * (max 0 x) ^ p) := fun _ _ hp ↦
    continuous_const.mul ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr hp.le)
  have hc0 : Continuous cuspCounterexampleFun := by
    rw [cuspCounterexampleFun_def]; exact hcm _ _ (by norm_num)
  have hc1 : Continuous (iteratedDeriv 1 cuspCounterexampleFun) := by
    rw [funext iteratedDeriv_one_cuspCounterexampleFun]; exact hcm _ _ (by norm_num)
  have hc2 : Continuous (iteratedDeriv 2 cuspCounterexampleFun) := by
    rw [funext iteratedDeriv_two_cuspCounterexampleFun]; exact hcm _ _ (by norm_num)
  rcases m with _ | _ | _ | m
  · rw [iteratedDeriv_zero]; refine ac_of_hasDerivAt_continuous hc0 hc1 (fun t ↦ ?_) (-1) 1
    rw [iteratedDeriv_one_cuspCounterexampleFun, cuspCounterexampleFun_def]
    exact ((hasDerivAt_max_zero_rpow (by norm_num) t).const_mul _).congr_deriv
      (by rw [show (5 / 2 : ℝ) - 1 = 3 / 2 by norm_num]; ring)
  · refine ac_of_hasDerivAt_continuous hc1 hc2 (fun t ↦ ?_) (-1) 1
    rw [iteratedDeriv_two_cuspCounterexampleFun, funext iteratedDeriv_one_cuspCounterexampleFun]
    exact ((hasDerivAt_max_zero_rpow (by norm_num) t).const_mul _).congr_deriv
      (by rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring)
  · refine ac_off_zero (g' := fun t : ℝ ↦ if 0 < t then t ^ (-1 / 2 : ℝ) else 0) hc2
      (fun t hne ↦ ?_) ?_ ?_
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ite_eq_right (not_lt.mpr hlt.le)]; exact hasDerivAt_cusp2_of_neg hlt
      · rw [ite_eq_left hgt]; exact hasDerivAt_cusp2_of_pos hgt
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact (ite_eq_right (not_lt.mpr ht.2)).symm
    · refine (intervalIntegral.intervalIntegrable_rpow'
        (by norm_num : (-1 : ℝ) < -1 / 2)).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht; exact (ite_eq_left ht.1).symm
  · omega

/-- Global Chebyshev `T`-seminorm integrability of `iteratedDeriv 2 cuspCounterexampleFun` on
`[-1, 1]` (`V_2 < ∞`). -/
theorem intervalIntegrable_deriv_iteratedDeriv_two_cuspCounterexampleFun :
    IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 cuspCounterexampleFun)
      (Polynomial.Chebyshev.affineIntervalMap (-1) 1 (Real.cos θ))) volume 0 Real.pi := by
  refine IntervalIntegrable.trans (b := Real.pi / 2) ?_ ?_
  · have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume 0 (Real.pi / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hmaj : IntervalIntegrable
        (fun θ : ℝ ↦ (2 / Real.pi) ^ (-1 / 2 : ℝ) * (Real.pi / 2 - θ) ^ (-1 / 2 : ℝ))
        volume 0 (Real.pi / 2) := by
      simpa using (hr.comp_sub_left (Real.pi / 2)).symm.const_mul ((2 / Real.pi) ^ (-1 / 2 : ℝ))
    have hcos_int : IntervalIntegrable (fun θ : ℝ ↦ (Real.cos θ) ^ (-1 / 2 : ℝ))
        volume 0 (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hmaj ⊢
      refine hmaj.mono'
        (Real.continuous_cos.measurable.pow_const (-1 / 2 : ℝ)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hu : 0 < Real.pi / 2 - θ := by linarith [hθ.2]
      have h2pi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
      have hsin_le : (2 / Real.pi) * (Real.pi / 2 - θ) ≤ Real.cos θ := by
        rw [← Real.sin_pi_div_two_sub]; exact Real.mul_le_sin hu.le (by linarith [hθ.1])
      have hrp := Real.rpow_le_rpow_of_nonpos (mul_pos h2pi hu) hsin_le
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      rw [Real.mul_rpow h2pi.le hu.le] at hrp
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg ((mul_pos h2pi hu).trans_le hsin_le).le _)]
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by positivity)] at hcos_int ⊢
    refine hcos_int.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioo
    rw [Polynomial.Chebyshev.affineIntervalMap_neg_one_one, (hasDerivAt_cusp2_of_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩)).deriv]
  · refine (intervalIntegrable_const (c := (0 : ℝ))).congr fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hθ
    have hp := Real.cos_pos_of_mem_Ioo (x := Real.pi - θ)
      ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1]⟩
    rw [Real.cos_pi_sub] at hp
    rw [Polynomial.Chebyshev.affineIntervalMap_neg_one_one,
      (hasDerivAt_cusp2_of_neg (by linarith)).deriv]

/-- Subinterval Chebyshev `T`-seminorm non-integrability on `[0, 1]`: although
`cuspCounterexampleFun` satisfies all global smoothness and `V_2 < ∞` hypotheses on `[-1, 1]`,
`(f'')'(G_{0, 1}(cos θ)) = sec(θ / 2)` is not integrable on `(0, π)`. -/
theorem not_intervalIntegrable_deriv_iteratedDeriv_two_cuspSubinterval :
    ¬ IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv 2 cuspCounterexampleFun)
      (Polynomial.Chebyshev.affineIntervalMap 0 1 (Real.cos θ))) volume 0 Real.pi := by
  intro hint
  have hinv : IntervalIntegrable (fun θ : ℝ ↦ (Real.pi - θ)⁻¹) volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le] at hint ⊢
    refine hint.mono'
      ((continuous_const.sub continuous_id).measurable.inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hc : 0 < Real.cos (θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
    have hmap : Polynomial.Chebyshev.affineIntervalMap 0 1 (Real.cos θ) =
        (Real.cos (θ / 2)) ^ 2 := by
      rw [Polynomial.Chebyshev.affineIntervalMap_def,
        show Real.cos θ = Real.cos (2 * (θ / 2)) by ring, Real.cos_two_mul]; ring
    have hg : deriv (iteratedDeriv 2 cuspCounterexampleFun)
        (Polynomial.Chebyshev.affineIntervalMap 0 1 (Real.cos θ)) = (Real.cos (θ / 2))⁻¹ := by
      rw [(hasDerivAt_cusp2_of_pos (by rw [hmap]; positivity)).deriv, hmap,
        ← Real.rpow_natCast (Real.cos (θ / 2)) 2, ← Real.rpow_mul hc.le,
        show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have hsin : Real.cos (θ / 2) = Real.sin ((Real.pi - θ) / 2) := by
      rw [← Real.sin_pi_div_two_sub]; congr 1; ring
    have hle : ((Real.pi - θ) / 2)⁻¹ ≤ (Real.cos (θ / 2))⁻¹ := by
      rw [hsin]; exact inv_anti₀ (hsin ▸ hc) (Real.sin_le (by linarith [hθ.2]))
    have hpos : 0 < (Real.pi - θ)⁻¹ := inv_pos.mpr (sub_pos.mpr hθ.2)
    rw [Real.norm_of_nonneg hpos.le, hg]; rw [inv_div, div_eq_mul_inv] at hle; linarith
  have h0 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume 0 Real.pi := by
    simpa using (hinv.comp_sub_left Real.pi).symm
  rcases intervalIntegrable_inv_iff.mp h0 with heq | hnot
  · linarith [Real.pi_pos]
  · exact hnot (by rw [Set.uIcc_of_le Real.pi_pos.le]; exact ⟨le_rfl, Real.pi_pos.le⟩)

/-! ### 6. Counterexample on fixed-`n` quadrature blindness (`cornerAwayFromNodes`) -/

/-- Continuous piecewise-smooth function `f(x) = max 0 (x - 4 / 5)` with an isolated
non-differentiable corner at `x₀ = 4 / 5 ∈ (-1, 1)`. -/
noncomputable def cornerAwayFromNodes (x : ℝ) : ℝ := max 0 (x - 4 / 5)

theorem cornerAwayFromNodes_def : cornerAwayFromNodes = fun x ↦ max 0 (x - 4 / 5) := by rfl

@[simp, grind =] theorem cornerAwayFromNodes_apply (x : ℝ) :
    cornerAwayFromNodes x = max 0 (x - 4 / 5) := by rfl

/-- `cornerAwayFromNodes` is continuous on `ℝ`, integrable on `[-1, 1]`, smooth on `(-1, 4 / 5)`
and `(4 / 5, 1)`, and non-differentiable at `x₀ = 4 / 5 ∈ (-1, 1)`. -/
theorem cornerAwayFromNodes_regularity :
    Continuous cornerAwayFromNodes ∧
    IntervalIntegrable cornerAwayFromNodes volume (-1) 1 ∧
    ContDiffOn ℝ ⊤ cornerAwayFromNodes (Set.Ioo (-1) (4 / 5)) ∧
    ContDiffOn ℝ ⊤ cornerAwayFromNodes (Set.Ioo (4 / 5) 1) ∧
    (4 / 5 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 ∧ ¬ DifferentiableAt ℝ cornerAwayFromNodes (4 / 5) := by
  have hcont : Continuous cornerAwayFromNodes :=
    continuous_const.max (continuous_id.sub continuous_const)
  refine ⟨hcont, hcont.intervalIntegrable (-1) 1,
    (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
      rw [cornerAwayFromNodes_apply, max_eq_left (by linarith [hx.2])],
    (contDiffOn_id.sub (contDiffOn_const (c := (4 / 5 : ℝ)))).congr fun x hx ↦ by
      change cornerAwayFromNodes x = x - 4 / 5
      rw [cornerAwayFromNodes_apply, max_eq_right (by linarith [hx.1])],
    by norm_num, fun hdiff ↦ ?_⟩
  have hd := hdiff.hasDerivAt
  have hd_l : HasDerivWithinAt cornerAwayFromNodes 0 (Set.Iio (4 / 5)) (4 / 5) :=
    (hasDerivWithinAt_const (4 / 5 : ℝ) (Set.Iio (4 / 5)) (0 : ℝ)).congr
      (fun x hx ↦ by rw [cornerAwayFromNodes_apply, max_eq_left (by linarith [hx.out])])
      (by simp [cornerAwayFromNodes_apply])
  have hd_r : HasDerivWithinAt cornerAwayFromNodes 1 (Set.Ioi (4 / 5)) (4 / 5) :=
    ((hasDerivWithinAt_id (4 / 5 : ℝ) (Set.Ioi (4 / 5))).sub_const (4 / 5 : ℝ)).congr
      (fun x hx ↦ by
        change cornerAwayFromNodes x = x - 4 / 5
        rw [cornerAwayFromNodes_apply, max_eq_right (by linarith [hx.out])])
      (by simp [cornerAwayFromNodes_apply])
  linarith [(uniqueDiffWithinAt_Iio (4 / 5 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hd_l,
    (uniqueDiffWithinAt_Ioi (4 / 5 : ℝ)).eq_deriv _ hd.hasDerivWithinAt hd_r]

/-- Both `n = 2` Gauss–Chebyshev nodes equal `± √2 / 2` and lie strictly below `x₀ = 4 / 5`. -/
theorem chebyshevQuadNode_two_lt_four_fifths :
    Polynomial.Chebyshev.chebyshevQuadNode 2 0 = Real.sqrt 2 / 2 ∧
    Polynomial.Chebyshev.chebyshevQuadNode 2 1 = -(Real.sqrt 2 / 2) ∧
    Polynomial.Chebyshev.chebyshevQuadNode 2 0 < 4 / 5 ∧
    Polynomial.Chebyshev.chebyshevQuadNode 2 1 < 4 / 5 := by
  have h0 : Polynomial.Chebyshev.chebyshevQuadNode 2 0 = Real.sqrt 2 / 2 := by
    rw [Polynomial.Chebyshev.chebyshevQuadNode_def, Fin.val_zero, Nat.cast_zero, zero_add,
      Nat.cast_ofNat, show (1 / 2 : ℝ) * Real.pi / 2 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  have h1 : Polynomial.Chebyshev.chebyshevQuadNode 2 1 = -(Real.sqrt 2 / 2) := by
    rw [Polynomial.Chebyshev.chebyshevQuadNode_def, Fin.val_one, Nat.cast_one, Nat.cast_ofNat,
      show ((1 : ℝ) + 1 / 2) * Real.pi / 2 = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  exact ⟨h0, h1, h0 ▸ by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2],
    by rw [h1]; linarith [Real.sqrt_nonneg 2]⟩

/-- For `n = 2`, `pctSeq (-1) 1 cornerAwayFromNodes 2` vanishes identically because both
quadrature nodes lie in the zero locus `(-1, 4 / 5]` of `cornerAwayFromNodes`. -/
theorem pctSeq_cornerAwayFromNodes_two : pctSeq (-1) 1 cornerAwayFromNodes 2 = 0 := by
  obtain ⟨_, _, hlt0, hlt1⟩ := chebyshevQuadNode_two_lt_four_fifths
  have hv0 : cornerAwayFromNodes (Polynomial.Chebyshev.chebyshevQuadNode 2 0) = 0 := by
    rw [cornerAwayFromNodes_apply]; exact max_eq_left (by linarith)
  have hv1 : cornerAwayFromNodes (Polynomial.Chebyshev.chebyshevQuadNode 2 1) = 0 := by
    rw [cornerAwayFromNodes_apply]; exact max_eq_left (by linarith)
  have hquad0 : ∀ k : ℕ, Polynomial.Chebyshev.chebyshevQuadCoeff cornerAwayFromNodes 2 k = 0 :=
    fun k ↦ by rw [Polynomial.Chebyshev.chebyshevQuadCoeff_def, Fin.sum_univ_two, hv0, hv1]; ring
  ext k; rw [pctSeq_apply, comp_affine_unit, chebSeriesSeq_def, hquad0, hquad0]
  split_ifs <;> norm_num

/-- For every `n_p`, `(0, 1)` is a normalized Baker `[n_p / n_p]` Padé approximant to the `n = 2`
PCT series of `cornerAwayFromNodes`, and its denominator `Q = 1` satisfies `‖Q(z)‖ = 1` on `ℂ`. -/
theorem isBakerPadeApprox_zero_one_cornerAwayFromNodes (n_p : ℕ) :
    PowerSeries.IsBakerPadeApprox
      (PowerSeries.mk (pctSeq (-1) 1 cornerAwayFromNodes 2)) n_p n_p 0 1 ∧
    ∀ z : ℂ, ‖((1 : ℝ[X]).map Complex.ofRealHom).eval z‖ = 1 := by
  rw [pctSeq_cornerAwayFromNodes_two, PowerSeries.isBakerPadeApprox_mk_iff_mulVec]
  refine ⟨⟨by simp, by simp, by simp, ?_, ?_⟩, fun z ↦ by simp⟩
  · ext i; rw [Matrix.mulVec, dotProduct]; simp [PowerSeries.padeCMatrix_apply]
  · ext i; rw [Matrix.mulVec, dotProduct]; simp [PowerSeries.padeTMatrix_apply]

/-- For fixed `n = 2` and every `n_p > 4` (`2n < n_p`), `det A_{n_p}^{(n_p)} = 0` by `2n`
anti-periodicity of the discrete Chebyshev quadrature coefficients. -/
theorem det_pctAMatrix_cornerAwayFromNodes_eq_zero {n_p : ℕ} (hnp : 4 < n_p) :
    (pctAMatrix (-1) 1 cornerAwayFromNodes 2 n_p n_p).det = 0 :=
  pctAMatrix_det_eq_zero_of_two_mul_lt (-1) 1 cornerAwayFromNodes (by omega) hnp le_rfl

/-- For fixed `n = 2`, every `n_p : ℕ`, and every `n_q ≥ 1`, the Toeplitz matrix
`pctAMatrix (-1) 1 cornerAwayFromNodes 2 n_p n_q` vanishes and hence has zero determinant. -/
theorem det_pctAMatrix_cornerAwayFromNodes_two_eq_zero (n_p : ℕ) {n_q : ℕ} (hnq : 1 ≤ n_q) :
    (pctAMatrix (-1) 1 cornerAwayFromNodes 2 n_p n_q).det = 0 := by
  have hzero : pctAMatrix (-1) 1 cornerAwayFromNodes 2 n_p n_q = 0 :=
    Matrix.ext fun i j ↦ by
      rw [pctAMatrix_apply, pctSeq_cornerAwayFromNodes_two, PowerSeries.seqCoeff_zero,
        Matrix.zero_apply]
  have : Nonempty (Fin n_q) := ⟨⟨0, hnq⟩⟩; rw [hzero, Matrix.det_zero]

/-- For fixed `n = 2`, every `n_p : ℕ`, and every `n_q ≥ 1`, `pctDenPoly` for
`cornerAwayFromNodes` vanishes identically (violating `Q ≠ 0`). -/
theorem pctDenPoly_cornerAwayFromNodes_two_eq_zero (n_p : ℕ) {n_q : ℕ} (hnq : 1 ≤ n_q) :
    pctDenPoly (-1) 1 cornerAwayFromNodes 2 n_p n_q = 0 := by
  ext k; rw [coeff_pctDenPoly, Polynomial.coeff_zero]; split_ifs with hk
  · rw [pctDenVec_apply, det_pctAMatrix_cornerAwayFromNodes_two_eq_zero n_p hnq, div_zero]
  · rfl

/-- Explicit refutation of the fixed-`n` adaptive singularity-indicator property for
`cornerAwayFromNodes` (`n = 2`, `x₀ = 4 / 5 ∈ (-1, 1)`, `ε = 1 / 2 > 0`): neither a nonzero
Cramer–Toeplitz denominator `pctDenPoly` nor a reduced (`IsCoprime P Q`) normalized (`Q(0) = 1`)
Baker `[n_p / n_p]` Padé approximant satisfies `‖Q(z)‖ < 1 / 2` near `Re z = 4 / 5` on the unit
circle for all `n_p ≥ n_p0 > 0`. -/
theorem not_exists_adaptive_condition_cornerAwayFromNodes :
    (¬ ∃ n_p0 > 0, ∀ n_p ≥ n_p0,
      pctDenPoly (-1) 1 cornerAwayFromNodes 2 n_p n_p ≠ 0 ∧
      ∃ δ > 0, ∀ z : ℂ, ‖z‖ = 1 → |4 / 5 - z.re| < δ →
        ‖((pctDenPoly (-1) 1 cornerAwayFromNodes 2 n_p n_p).map Complex.ofRealHom).eval z‖ <
          1 / 2) ∧
    (¬ ∃ n_p0 > 0, ∀ n_p ≥ n_p0, ∃ P Q : ℝ[X], ∃ δ > 0,
      PowerSeries.IsBakerPadeApprox
        (PowerSeries.mk (pctSeq (-1) 1 cornerAwayFromNodes 2)) n_p n_p P Q ∧
      Q.eval 0 = 1 ∧ IsCoprime P Q ∧
      ∀ z : ℂ, ‖z‖ = 1 → |4 / 5 - z.re| < δ → ‖(Q.map Complex.ofRealHom).eval z‖ < 1 / 2) := by
  refine ⟨fun ⟨n_p0, hn_p0, hall⟩ ↦
    (hall n_p0 le_rfl).1 (pctDenPoly_cornerAwayFromNodes_two_eq_zero n_p0 hn_p0), ?_⟩
  rintro ⟨n_p0, -, hall⟩
  obtain ⟨P, Q, δ, hδ, hB, hQ0, hcop, hlt⟩ := hall n_p0 le_rfl
  rw [pctSeq_cornerAwayFromNodes_two, PowerSeries.isBakerPadeApprox_mk_iff_mulVec] at hB
  rcases hB with ⟨hdegP, -, -, hC, -⟩
  have hP : P = 0 := by
    ext k; rw [Polynomial.coeff_zero]; by_cases hk : k < n_p0 + 1
    · simpa [Matrix.mulVec, dotProduct, PowerSeries.padeCMatrix_apply] using
        (congrFun hC ⟨k, hk⟩).symm
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hP, isCoprime_zero_left, Polynomial.isUnit_iff] at hcop
  obtain ⟨r, -, hr⟩ := hcop
  have hQ : Q = 1 := by
    rw [← hr, show r = 1 by rw [← Polynomial.eval_C (a := r) (x := 0), hr, hQ0], map_one]
  have hlt_z := hlt ⟨4 / 5, 3 / 5⟩ (by rw [Complex.norm_def, Complex.normSq_mk]; norm_num)
    (by simpa using hδ)
  rw [hQ, Polynomial.map_one, Polynomial.eval_one, norm_one] at hlt_z; norm_num at hlt_z

/-! ### 7. Asymptotic counterexample on `δ^{n_q} → 0` vs. `δ → 0` (`Delta.exp`) -/

/-- Asymptotic counterexample to the remark after `PCEstimate.thm`: for `a = 0`, `b = 1`,
`k = 2`, `ν = 1 / 2`, and `η(n_q) = n_q`, the scale power `δ^{n_q}` from `Delta.exp` tends to
`0` as `n_q → ∞`, whereas `δ = (δ^{n_q})^{1 / n_q}` tends to `1` and the Boutroux–Cartan total
disk-radius bound `2 * Real.exp 1 * δ` tends to `2 * Real.exp 1 > 0`. -/
theorem tendsto_pctDelta_diag_counterexample_one :
    let δ_pow : ℕ → ℝ := fun n_q ↦
      (n_q : ℝ) ^ (1 / 2 + 1 : ℝ) * (1 - 0 : ℝ) ^ (1 / 2 : ℝ) / ((n_q : ℝ) - 2) ^ 2
    Tendsto δ_pow atTop (𝓝 0) ∧
    Tendsto (fun n_q : ℕ ↦ (δ_pow n_q) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) ∧
    Tendsto (fun n_q : ℕ ↦ 2 * Real.exp 1 * (δ_pow n_q) ^ (1 / (n_q : ℝ)))
      atTop (𝓝 (2 * Real.exp 1)) ∧
    0 < 2 * Real.exp 1 := by
  intro δ_pow
  have hpow0 : Tendsto δ_pow atTop (𝓝 0) := by
    have h0 := tendsto_pctDeltaPow_atTop (a := 0) (b := 1) (ν := 1 / 2)
      (by norm_num) (by norm_num) (k := 2) (by omega) (η := fun n_q ↦ n_q)
      (Eventually.of_forall fun _ ↦ le_rfl)
    simpa [δ_pow] using h0
  have hlog : Tendsto (fun n_q : ℕ ↦ Real.log (n_q : ℝ) / (n_q : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hroot : Tendsto (fun n_q : ℕ ↦ (n_q : ℝ) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n_q : ℕ ↦ Real.exp (Real.log (n_q : ℝ) / (n_q : ℝ)))
        atTop (𝓝 (Real.exp 0)) := Real.continuous_exp.continuousAt.tendsto.comp hlog
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n_q hnq
    have hn_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
    rw [Real.rpow_def_of_pos hn_pos, mul_one_div]
  have hsq : Tendsto (fun n_q : ℕ ↦ ((n_q : ℝ) ^ (2 : ℕ)) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) := by
    have h2 :
        Tendsto (fun n_q : ℕ ↦ ((n_q : ℝ) ^ (1 / (n_q : ℝ))) ^ (2 : ℕ)) atTop (𝓝 (1 ^ 2)) :=
      hroot.pow 2
    rw [one_pow] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n_q _
    have hn_nn : (0 : ℝ) ≤ (n_q : ℝ) := Nat.cast_nonneg n_q
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_nn, mul_comm, Real.rpow_mul hn_nn,
      Real.rpow_natCast]
  have hinv_sq :
      Tendsto (fun n_q : ℕ ↦ (1 / (n_q : ℝ) ^ (2 : ℕ)) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) := by
    have hi : Tendsto (fun n_q : ℕ ↦ (((n_q : ℝ) ^ (2 : ℕ)) ^ (1 / (n_q : ℝ)))⁻¹)
        atTop (𝓝 1⁻¹) := hsq.inv₀ one_ne_zero
    rw [inv_one] at hi
    refine hi.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n_q _
    rw [← Real.inv_rpow (pow_nonneg (Nat.cast_nonneg n_q) 2), ← one_div]
  have hdelta : Tendsto (fun n_q : ℕ ↦ (δ_pow n_q) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv_sq hsq ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with n_q hnq
      have hx4 : (4 : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast hnq
      have h1_le : (1 : ℝ) ≤ (n_q : ℝ) ^ (3 / 2 : ℝ) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hsub_pos : (0 : ℝ) < (n_q : ℝ) - 2 := by linarith
      have hden_le : ((n_q : ℝ) - 2) ^ (2 : ℕ) ≤ (n_q : ℝ) ^ (2 : ℕ) :=
        pow_le_pow_left₀ hsub_pos.le (by linarith) 2
      have hle : 1 / (n_q : ℝ) ^ (2 : ℕ) ≤ δ_pow n_q := by
        dsimp only [δ_pow]
        rw [sub_zero, Real.one_rpow, mul_one, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
        exact div_le_div₀ (zero_le_one.trans h1_le) h1_le (pow_pos hsub_pos 2) hden_le
      exact Real.rpow_le_rpow (by positivity) hle (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 4] with n_q hnq
      have hx4 : (4 : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast hnq
      have hden_ge : (1 : ℝ) ≤ ((n_q : ℝ) - 2) ^ (2 : ℕ) := by nlinarith
      have hnum_le : (n_q : ℝ) ^ (3 / 2 : ℝ) ≤ (n_q : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (n_q : ℝ) 2]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hle : δ_pow n_q ≤ (n_q : ℝ) ^ (2 : ℕ) := by
        dsimp only [δ_pow]
        rw [sub_zero, Real.one_rpow, mul_one, show (1 / 2 + 1 : ℝ) = 3 / 2 by norm_num]
        exact (div_le_self (Real.rpow_nonneg (by linarith) _) hden_ge).trans hnum_le
      have hδ_nn : 0 ≤ δ_pow n_q := by
        dsimp only [δ_pow]; rw [sub_zero, Real.one_rpow, mul_one]; positivity
      exact Real.rpow_le_rpow hδ_nn hle (by positivity)
  have h2e : Tendsto (fun n_q : ℕ ↦ 2 * Real.exp 1 * (δ_pow n_q) ^ (1 / (n_q : ℝ)))
      atTop (𝓝 (2 * Real.exp 1)) := by
    simpa only [mul_one] using hdelta.const_mul (2 * Real.exp 1)
  exact ⟨hpow0, hdelta, h2e, by positivity⟩

/-! ### 8. Asymptotic counterexample on summed uniform Boutroux–Cartan radii -/

/-- Asymptotic counterexample to the first observation after `errorestimate.thm`: on uniform
partitions of `[a, b]` (`a < b`) with fixed `k < η`, `1 ≤ n_q`, and `ν ∈ (0, 1)`, summing the
cellwise Boutroux–Cartan disk-radius bounds over all `N` cells equals `C * N ^ (1 - ν / n_q)`
with `C > 0` and `0 < 1 - ν / n_q`, and therefore diverges to `+∞` as `N → ∞`. -/
theorem tendsto_summed_uniform_boutroux_radii_atTop {a b : ℝ} (hab : a < b)
    {k η n_q : ℕ} (hnq : 1 ≤ n_q) (hη : k < η) {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    let C : ℝ := 2 * Real.exp 1 *
      (((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^ (1 / (n_q : ℝ))
    0 < C ∧
    0 < 1 - ν / (n_q : ℝ) ∧
    (∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * (2 * Real.exp 1 *
        (((n_q : ℝ) ^ (ν + 1) * ((b - a) / (N : ℝ)) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ))) =
        C * (N : ℝ) ^ (1 - ν / (n_q : ℝ))) ∧
    Tendsto (fun N : ℕ ↦
      (N : ℝ) * (2 * Real.exp 1 *
        (((n_q : ℝ) ^ (ν + 1) * ((b - a) / (N : ℝ)) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ)))) atTop atTop := by
  intro C
  have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
  have hnq_ge : (1 : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast hnq
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hη_pos : 0 < (η : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hη)
  have hbase_pos : 0 < (n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hnq_pos _) (Real.rpow_pos_of_pos hba_pos _))
      (pow_pos hη_pos k)
  have hC_pos : 0 < C :=
    mul_pos (mul_pos two_pos (Real.exp_pos 1)) (Real.rpow_pos_of_pos hbase_pos _)
  have hexp_pos : 0 < 1 - ν / (n_q : ℝ) := by
    have hlt : ν < (n_q : ℝ) := hν.2.trans_le hnq_ge
    exact sub_pos.mpr ((div_lt_one hnq_pos).mpr hlt)
  have heq : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * (2 * Real.exp 1 *
        (((n_q : ℝ) ^ (ν + 1) * ((b - a) / (N : ℝ)) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ))) =
        C * (N : ℝ) ^ (1 - ν / (n_q : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    rw [Real.div_rpow hba_pos.le hN_pos.le ν,
      show ((n_q : ℝ) ^ (ν + 1) * ((b - a) ^ ν / (N : ℝ) ^ ν)) / ((η : ℝ) - (k : ℝ)) ^ k =
        ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k) * ((N : ℝ) ^ ν)⁻¹ by ring,
      Real.mul_rpow hbase_pos.le (inv_nonneg.mpr (Real.rpow_nonneg hN_pos.le ν)),
      Real.inv_rpow (Real.rpow_nonneg hN_pos.le ν),
      ← Real.rpow_mul hN_pos.le, ← Real.rpow_neg hN_pos.le]
    calc (N : ℝ) * (2 * Real.exp 1 *
          ((((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν / ((η : ℝ) - (k : ℝ)) ^ k) ^
            (1 / (n_q : ℝ))) * (N : ℝ) ^ (-(ν * (1 / (n_q : ℝ))))))
        = C * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(ν / (n_q : ℝ)))) := by
          dsimp only [C]; rw [Real.rpow_one, mul_one_div]; ring
      _ = C * (N : ℝ) ^ (1 - ν / (n_q : ℝ)) := by
          rw [← Real.rpow_add hN_pos, ← sub_eq_add_neg]
  have htend_pow : Tendsto (fun N : ℕ ↦ C * (N : ℝ) ^ (1 - ν / (n_q : ℝ))) atTop atTop :=
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop hC_pos
  have htend : Tendsto (fun N : ℕ ↦
      (N : ℝ) * (2 * Real.exp 1 *
        (((n_q : ℝ) ^ (ν + 1) * ((b - a) / (N : ℝ)) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ)))) atTop atTop := by
    refine htend_pow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (heq N hN).symm
  exact ⟨hC_pos, hexp_pos, heq, htend⟩

end Papers.arxiv_2110_07173
