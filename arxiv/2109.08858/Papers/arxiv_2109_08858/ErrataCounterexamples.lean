module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyuan Wei, Bin Gu, Heng Huang, "An
   Accelerated Variance-Reduced Conditional Gradient Sliding Algorithm for First-order and
   Zeroth-order Optimization", arXiv:2109.08858 (v1), https://arxiv.org/abs/2109.08858. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08858.ConvexComplexity
public import Papers.arxiv_2109_08858.StronglyConvexComplexity
public import Papers.arxiv_2109_08858.StorcConvergence

/-!
# Joint Non-Vacuity Witnesses and Counterexamples to Source Paper Errata

Constructs non-degenerate joint witnesses on genuine `EuclideanSpace` quadratic finite-sum
problems satisfying all hypotheses of `Theorem 5`, `Corollary 6`, `Theorem 7`, `Corollary 8`,
and `STORC` (`Theorem 19`, `2` of Hazan & Luo 2016) in both large-`n` and small-`n` regimes, and
proves explicit genuine-carrier counterexamples falsifying every literal source erratum identified
in `arXiv:2109.08858v1`:

* `lemma1_literal_counterexample`: falsifies the literal `Lemma 9` (``) RHS
  (`main.tex:730`) with `(γ_s * τ / 2) * ‖x - x_t‖^2` in place of `(γ_s * τ / 2) * ‖x - x̲_t‖^2`.
* `theorem2_zo_literal_gamma_counterexample`: falsifies the literal zeroth-order `Theorem 7`
  (``) bound (`main.tex:430`) under `γ_s = 1 / (12 * d * L * α_s)`
  (`n = 2`, `d = 10^6`, `S = 35`).
* `lemma4_zo_ne_zero_counterexample`: falsifies the `≠ 0` clause in `Lemma 18` (``,
  `main.tex:1811`) for quadratic finite-sum objectives (`𝔼[δ_t] = 0`).
* `storc_sc_literal_D_s_counterexample`: falsifies `D_s ≤ D`, `‖x̄_0 - x*‖^2 ≤ D_s^2`, and the
  `STORC` `Theorem 19` (`2(c)` of Hazan & Luo 2016) convergence bound (`main.tex:1889, 1895`)
  under literal `D_s = L * D^2 / (τ * 2^(s - 1))`.
* `theorem2b_zo_gamma_pow_counterexample`: falsifies the proof inequality
  `(1 + τ * γ_s / 2)^T_{s_0} ≥ 5 / 4` (`main.tex:1431`, `Theorem 14` / ``) at
  `n = 3, L = 12, τ = 5`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08858

open MeasureTheory NumericalAnalysis Optimization Set TauCeti
open scoped ENNReal RealInnerProductSpace

section DomainHelpers

private lemma hasBoundedDiam_closedBall {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (hR : 0 ≤ R) : HasBoundedDiam (Metric.closedBall c R) (2 * R) where
  nonempty := ⟨c, Metric.mem_closedBall_self hR⟩
  convex := convex_closedBall c R
  compact := isCompact_closedBall c R
  diam_nonneg := by positivity
  norm_sub_le x hx y hy := by
    have hx' : ‖x - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hy' : ‖y - c‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by abel_nf
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
      _ ≤ 2 * R := by linarith

private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) {L : ℝ} (hL : 1 ≤ L) :
    HasLipschitzGrad L (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  refine ⟨by linarith, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hf := (hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)).comp x
      ((hasFDerivAt_id x).sub_const c)
    refine hf.congr_fderiv ?_
    ext v; simp
  · rw [sub_sub_sub_cancel_right]; exact le_mul_of_one_le_left (norm_nonneg _) hL

private lemma convexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) : ConvexOn ℝ univ (fun x : E ↦ ‖x - c‖ ^ 2 / 2) := by
  rw [convexOn_univ_iff_tangent_le (hasLipschitzGrad_half_norm_sub_sq c le_rfl).hasFDerivAt]
  intro x y
  have hsplit : y - c = (x - c) + (y - x) := by abel
  rw [hsplit, norm_add_sq_real]
  linarith [sq_nonneg ‖y - x‖]

private lemma strongConvexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    StrongConvexOn univ 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) := by
  rw [strongConvexOn_univ_iff_tangent_le (hasLipschitzGrad_half_norm_sub_sq c le_rfl).hasFDerivAt]
  intro x y
  have hsplit : y - c = (x - c) + (y - x) := by abel
  rw [hsplit, norm_add_sq_real]
  linarith

private lemma centralDiffGrad_half_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin d)) :
    centralDiffGrad (fun z ↦ ‖z - c‖ ^ 2 / 2) μ x = x - c := by
  ext k
  set ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hp : gridShift μ k 1 x - c = (x - c) + μ • ek := by
    simp only [gridShift_apply, ek]; module
  have hm : gridShift μ k (-1) x - c = (x - c) - μ • ek := by
    simp only [gridShift_apply, ek]; module
  have hdiff : ‖gridShift μ k 1 x - c‖ ^ 2 / 2 - ‖gridShift μ k (-1) x - c‖ ^ 2 / 2 =
      2 * μ * ⟪x - c, ek⟫ := by
    rw [hp, hm]
    calc ‖(x - c) + μ • ek‖ ^ 2 / 2 - ‖(x - c) - μ • ek‖ ^ 2 / 2
        = ((‖x - c‖ ^ 2 + 2 * ⟪x - c, μ • ek⟫ + ‖μ • ek‖ ^ 2) -
            (‖x - c‖ ^ 2 - 2 * ⟪x - c, μ • ek⟫ + ‖μ • ek‖ ^ 2)) / 2 := by
          rw [norm_add_sq_real (x - c) (μ • ek), norm_sub_sq_real (x - c) (μ • ek)]; ring
      _ = 2 * μ * ⟪x - c, ek⟫ := by rw [real_inner_smul_right]; ring
  have hinner : ⟪x - c, ek⟫ = (x - c) k := by
    rw [PiLp.inner_apply]; simp [ek]
  rw [centralDiffGrad_apply, hdiff, hinner]
  have h2μ : 2 * μ ≠ 0 := mul_ne_zero two_ne_zero hμ
  rw [mul_div_cancel_left₀ _ h2μ]

private lemma lipschitzOnWith_half_norm_sq_add_const {E : Type*} [NormedAddCommGroup E]
    (c a : E) :
    let C := Metric.closedBall a 2
    let φ : E → ℝ := fun x ↦ ‖x - a‖ ^ 2 / 2 + ‖c‖ ^ 2 / 2
    LipschitzOnWith (Real.toNNReal 2) φ C := by
  refine lipschitzOnWith_iff_dist_le_mul.2 fun x hx y hy ↦ ?_
  have hx' : ‖x - a‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hy' : ‖y - a‖ ≤ 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
  rw [Real.coe_toNNReal 2 (by norm_num), dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
  have hid : ‖x - a‖ ^ 2 / 2 + ‖c‖ ^ 2 / 2 - (‖y - a‖ ^ 2 / 2 + ‖c‖ ^ 2 / 2) =
      (‖x - a‖ - ‖y - a‖) * (‖x - a‖ + ‖y - a‖) / 2 := by ring
  rw [hid, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖x - a‖ + ‖y - a‖),
    show |(2 : ℝ)| = 2 by norm_num]
  have htri : |‖x - a‖ - ‖y - a‖| ≤ ‖x - y‖ := by
    simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x - a) (y - a)
  have hsum : ‖x - a‖ + ‖y - a‖ ≤ 4 := by linarith
  have hmul := mul_le_mul htri hsum (by positivity) (norm_nonneg _)
  linarith

private lemma epochThreshold_two : epochThreshold 2 = 2 := by
  rw [epochThreshold_def]
  have h1 : Nat.log 2 2 = 1 := le_antisymm
    (Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by norm_num : 2 < 2 ^ 2)))
    (Nat.le_log_of_pow_le (by norm_num) (by norm_num : 2 ^ 1 ≤ 2))
  rw [h1]

end DomainHelpers

section JointNonVacuity

/-- Standard first basis vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def basisVecZero : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- Standard second basis vector `(0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def basisVecOne : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

/-- Closed Euclidean ball of radius `2` centered at the origin in `EuclideanSpace ℝ (Fin 2)`. -/
def twoDimClosedBall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2

/-- Non-degenerate two-component quadratic finite sum `f_0(x) = ‖x - e_0‖^2 / 2`,
`f_1(x) = ‖x + e_0‖^2 / 2` in `EuclideanSpace ℝ (Fin 2)`. -/
def quadraticFiniteSumObj (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then ‖x - basisVecZero‖ ^ 2 / 2 else ‖x + basisVecZero‖ ^ 2 / 2

/-- Component gradients of `quadraticFiniteSumObj`. -/
def quadraticFiniteSumGrad (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if i = 0 then x - basisVecZero else x + basisVecZero

private lemma twoDimClosedBall_diam : HasBoundedDiam twoDimClosedBall 4 := by
  simpa [twoDimClosedBall, show (2 : ℝ) * 2 = 4 by norm_num] using
    hasBoundedDiam_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R := 2) (by norm_num)

private lemma basisVecZero_mem_ball : basisVecZero ∈ twoDimClosedBall := by
  simp [twoDimClosedBall, Metric.mem_closedBall, dist_eq_norm, basisVecZero]

private lemma basisVecOne_mem_ball : basisVecOne ∈ twoDimClosedBall := by
  simp [twoDimClosedBall, Metric.mem_closedBall, dist_eq_norm, basisVecOne]

private lemma zero_mem_ball : (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimClosedBall := by
  simp [twoDimClosedBall, Metric.mem_closedBall]

private lemma finiteSumObj_quadratic (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumObj quadraticFiniteSumObj x = ‖x‖ ^ 2 / 2 + 1 / 2 := by
  have he20 : ‖basisVecZero‖ = 1 := by simp [basisVecZero]
  have hp := parallelogram_law_with_norm ℝ x basisVecZero
  rw [he20, one_pow] at hp
  rw [finiteSumObj_def, Fin.sum_univ_two]
  simp only [quadraticFiniteSumObj, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  norm_num; linarith

private lemma finiteSumGrad_quadratic (x : EuclideanSpace ℝ (Fin 2)) :
    finiteSumGrad quadraticFiniteSumGrad x = x := by
  rw [finiteSumGrad_def, Fin.sum_univ_two]
  simp only [quadraticFiniteSumGrad, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  module

private lemma quadratic_stronglyConvex {L : ℝ} (hL : 1 ≤ L) :
    IsStronglyConvexSmoothFiniteSum L 1 quadraticFiniteSumObj quadraticFiniteSumGrad where
  n_pos := by norm_num
  L_pos := by linarith
  convex_comp i := by
    fin_cases i
    · change ConvexOn ℝ univ (quadraticFiniteSumObj 0)
      have heq : quadraticFiniteSumObj 0 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - basisVecZero‖ ^ 2 / 2 := by
        ext x; simp [quadraticFiniteSumObj]
      rw [heq]; exact convexOn_half_norm_sub_sq basisVecZero
    · change ConvexOn ℝ univ (quadraticFiniteSumObj 1)
      have heq : quadraticFiniteSumObj 1 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - (-basisVecZero)‖ ^ 2 / 2 := by
        ext x; simp [quadraticFiniteSumObj, sub_neg_eq_add]
      rw [heq]; exact convexOn_half_norm_sub_sq (-basisVecZero)
  smooth_comp i := by
    fin_cases i
    · change HasLipschitzGrad L (quadraticFiniteSumObj 0) (quadraticFiniteSumGrad 0)
      have hf : quadraticFiniteSumObj 0 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - basisVecZero‖ ^ 2 / 2 := by
        ext x; simp [quadraticFiniteSumObj]
      have hg : quadraticFiniteSumGrad 0 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ x - basisVecZero := by
        ext x; simp [quadraticFiniteSumGrad]
      rw [hf, hg]; exact hasLipschitzGrad_half_norm_sub_sq basisVecZero hL
    · change HasLipschitzGrad L (quadraticFiniteSumObj 1) (quadraticFiniteSumGrad 1)
      have hf : quadraticFiniteSumObj 1 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - (-basisVecZero)‖ ^ 2 / 2 := by
        ext x; simp [quadraticFiniteSumObj, sub_neg_eq_add]
      have hg : quadraticFiniteSumGrad 1 =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ x - (-basisVecZero) := by
        ext x; simp [quadraticFiniteSumGrad, sub_neg_eq_add]
      rw [hf, hg]; exact hasLipschitzGrad_half_norm_sub_sq (-basisVecZero) hL
  τ_pos := one_pos
  strongConvex_obj := by
    have hsc := strongConvexOn_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have h := hsc.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [smul_eq_mul, finiteSumObj_quadratic] at h ⊢
    have hsum : a * (1 / 2 : ℝ) + b * (1 / 2) = 1 / 2 := by rw [← add_mul, hab, one_mul]
    simp only [sub_zero] at h
    linarith

private lemma isMinOn_quadratic_ball :
    IsMinOn (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall 0 := by
  intro x _
  change finiteSumObj quadraticFiniteSumObj 0 ≤ finiteSumObj quadraticFiniteSumObj x
  rw [finiteSumObj_quadratic, finiteSumObj_quadratic, norm_zero, zero_pow two_ne_zero, zero_div]
  linarith [sq_nonneg ‖x‖]

private lemma quad_D0_pos (k L : ℝ) (hk : 0 < k) (hL : 0 < L) :
    0 < 4 * (finiteSumObj quadraticFiniteSumObj basisVecZero -
      finiteSumObj quadraticFiniteSumObj 0) + k * L * ‖basisVecOne - 0‖ ^ 2 := by
  have hf : 0 ≤ finiteSumObj quadraticFiniteSumObj basisVecZero -
      finiteSumObj quadraticFiniteSumObj 0 :=
    sub_nonneg.2 (isMinOn_quadratic_ball basisVecZero_mem_ball)
  have hnorm : ‖basisVecOne - (0 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [basisVecOne]
  rw [hnorm, one_pow, mul_one]; positivity

/-- Joint non-vacuity witness for the smooth convex first-order and zeroth-order `ARCS`
convergence and oracle-complexity guarantees on the non-degenerate `2`-component smooth convex
finite-sum problem `(twoDimClosedBall, quadraticFiniteSumObj, quadraticFiniteSumGrad)` in
`EuclideanSpace ℝ (Fin 2)` across warm-up (`S = 1`) and post-threshold (`S = 3`) regimes. -/
theorem nonVacuity_convex :
    HasBoundedDiam twoDimClosedBall 4 ∧
    IsConvexSmoothFiniteSum 1 quadraticFiniteSumObj quadraticFiniteSumGrad ∧
    basisVecOne ∈ twoDimClosedBall ∧ basisVecZero ∈ twoDimClosedBall ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimClosedBall ∧
    IsMinOn (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall 0 ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 0
          (convexFOSchedule 2 1 (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
          quadraticFiniteSumGrad basisVecOne basisVecZero 1 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (convexFOSchedule 2 1
          (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 1 ≤
      3 * cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0 *
        (Real.log 1 + 2) / (2 : ℝ) ^ (1 + 1)) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 0
          (convexFOSchedule 2 1 (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
          quadraticFiniteSumGrad basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (convexFOSchedule 2 1
          (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 3 ≤
      48 * cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0 * (Real.log 3 + 2) /
        ((2 : ℝ) * ((3 : ℝ) - (epochThreshold 2 : ℝ) + 4) ^ 2)) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 0
          (convexZOSchedule 2 1 (cvxZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
          (arcsZOGrad quadraticFiniteSumObj (1 / 10)) basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (convexZOSchedule 2 1
          (cvxZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 3 ≤
      80 * cvxZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0 * (Real.log 3 + 2) /
          ((2 : ℝ) * ((3 : ℝ) - (epochThreshold 2 : ℝ) + 4) ^ 2) +
        2 * ((3 : ℝ) - (epochThreshold 2 : ℝ) + 4) * (1 / 10 : ℝ) ^ 2 * 1 * (2 : ℝ) +
        4 * ((3 : ℝ) - (epochThreshold 2 : ℝ) + 4) * 4 * (1 / 10) * 1 *
          Real.sqrt ((2 : ℝ) ^ 2 / 2 + 2 * 2)) ∧
    (∃ S ≥ 1,
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 0
            (convexFOSchedule 2 1 (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
            quadraticFiniteSumGrad basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (convexFOSchedule 2 1
            (cvxFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 S ≤ 1) ∧
    (∃ S ≥ 1, ∃ μ0 > 0, ∀ μ, 0 < μ → μ ≤ μ0 →
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 0
            (convexZOSchedule 2 1 (cvxZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
            (arcsZOGrad quadraticFiniteSumObj μ) basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (convexZOSchedule 2 1
            (cvxZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 S ≤ 1 / 10) := by
  have hfs := (quadratic_stronglyConvex le_rfl).toIsConvexSmoothFiniteSum
  have hs0 := epochThreshold_two
  have ht1fo_1 := (arcs_theorem1_fo twoDimClosedBall_diam hfs basisVecOne_mem_ball
    basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 1 le_rfl).1 (by rw [hs0]; omega)
  have ht1fo_3 := (arcs_theorem1_fo twoDimClosedBall_diam hfs basisVecOne_mem_ball
    basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3 (by omega)).2 (by rw [hs0]; omega)
  have ht1zo_3 := (arcs_theorem1_zo twoDimClosedBall_diam hfs (by norm_num : (0 : ℝ) < 1 / 10)
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3
    (by omega)).2 (by rw [hs0]; omega)
  obtain ⟨_, Sfo, hSfo1, hSfo_bd, _⟩ := (arcs_coro1_fo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1)).2
    (by rw [cvxFOD0_def]; exact quad_D0_pos 3 1 (by norm_num) one_pos)
  obtain ⟨_, Szo, hSzo1, μ0, hμ0, hSzo_bd, _⟩ := (arcs_coro1_zo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1 / 10)).2
    (by rw [cvxZOD0_def]; exact quad_D0_pos 5 1 (by norm_num) one_pos)
  exact ⟨twoDimClosedBall_diam, hfs, basisVecOne_mem_ball, basisVecZero_mem_ball, zero_mem_ball,
    isMinOn_quadratic_ball, by simpa using ht1fo_1, ht1fo_3, ht1zo_3, ⟨Sfo, hSfo1, hSfo_bd⟩,
    ⟨Szo, hSzo1, μ0, hμ0, hSzo_bd⟩⟩

/-- Joint non-vacuity witness for the strongly convex large-`n` regime (`L = 1, τ = 1, n = 2 ≥ ς`)
of `arcs_theorem2_fo`, `arcs_theorem2_zo`, `arcs_coro5_fo`, and `arcs_coro5_zo`. -/
theorem nonVacuity_stronglyConvex_largeN :
    HasBoundedDiam twoDimClosedBall 4 ∧
    IsStronglyConvexSmoothFiniteSum 1 1 quadraticFiniteSumObj quadraticFiniteSumGrad ∧
    basisVecOne ∈ twoDimClosedBall ∧ basisVecZero ∈ twoDimClosedBall ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimClosedBall ∧
    IsMinOn (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall 0 ∧
    scVarSigmaFO 1 1 ≤ (2 : ℝ) ∧ scVarSigmaZO 1 1 ≤ (2 : ℝ) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
          (stronglyConvexFOSchedule 2 1 1
            (scFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
          quadraticFiniteSumGrad basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (stronglyConvexFOSchedule 2 1 1
          (scFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 3 ≤
      (4 / 5 : ℝ) ^ (3 - epochThreshold 2) *
        (5 * scFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0 *
          (Real.log 3 + 2) / (2 : ℝ))) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
          (stronglyConvexZOSchedule 2 1 1
            (scZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
          (arcsZOGrad quadraticFiniteSumObj (1 / 10)) basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (stronglyConvexZOSchedule 2 1 1
          (scZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 3 ≤
      (4 / 5 : ℝ) ^ (3 - epochThreshold 2) *
          (8 * scZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0 *
            (Real.log 3 + 2) / (2 : ℝ)) +
        5 * (1 / 10 : ℝ) ^ 2 * 1 ^ 2 * (2 : ℝ) * ((2 : ℝ) + 4) / 1 +
        12 * (1 / 10 : ℝ) ^ 2 * 1 * (2 : ℝ)) ∧
    (∃ S ≥ 1,
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
            (stronglyConvexFOSchedule 2 1 1
              (scFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
            quadraticFiniteSumGrad basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (stronglyConvexFOSchedule 2 1 1
            (scFOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 S ≤ 1 / 10) ∧
    (∃ S ≥ 1, ∃ μ0 > 0, ∀ μ, 0 < μ → μ ≤ μ0 →
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
            (stronglyConvexZOSchedule 2 1 1
              (scZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0))
            (arcsZOGrad quadraticFiniteSumObj μ) basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (stronglyConvexZOSchedule 2 1 1
            (scZOD0 quadraticFiniteSumObj 1 basisVecOne basisVecZero 0)).T 2 S ≤ 1 / 10) := by
  have hfs := quadratic_stronglyConvex le_rfl
  have hs0 := epochThreshold_two
  have hςfo : scVarSigmaFO 1 1 ≤ (2 : ℝ) := by rw [scVarSigmaFO_apply]; norm_num
  have hςzo : scVarSigmaZO 1 1 ≤ (2 : ℝ) := by rw [scVarSigmaZO_apply]; norm_num
  have ht2fo := (arcs_theorem2_fo twoDimClosedBall_diam hfs basisVecOne_mem_ball
    basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3 (by omega)).2.1
    (by rw [hs0]; omega) hςfo
  have ht2zo := (arcs_theorem2_zo twoDimClosedBall_diam hfs (by norm_num : (0 : ℝ) < 1 / 10)
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3
    (by omega)).2.1 (by rw [hs0]; omega) hςzo
  obtain ⟨_, Sfo, hSfo1, hSfo_bd, _⟩ := (arcs_coro5_fo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1 / 10)).2
    (by rw [scFOD0_def]; exact quad_D0_pos 3 1 (by norm_num) one_pos)
  obtain ⟨_, Szo, hSzo1, μ0, hμ0, hSzo_bd, _⟩ := (arcs_coro5_zo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1 / 10)).2
    (by rw [scZOD0_def]; exact quad_D0_pos 5 1 (by norm_num) one_pos)
  exact ⟨twoDimClosedBall_diam, hfs, basisVecOne_mem_ball, basisVecZero_mem_ball, zero_mem_ball,
    isMinOn_quadratic_ball, hςfo, hςzo, ht2fo, ht2zo, ⟨Sfo, hSfo1, hSfo_bd⟩,
    ⟨Szo, hSzo1, μ0, hμ0, hSzo_bd⟩⟩

/-- Joint non-vacuity witness for the strongly convex small-`n` accelerated regime
(`L = 10, τ = 1, n = 2 < ς`) of `arcs_theorem2_fo`, `arcs_theorem2_zo`, `arcs_coro5_fo`, and
`arcs_coro5_zo`. -/
theorem nonVacuity_stronglyConvex_smallN :
    HasBoundedDiam twoDimClosedBall 4 ∧
    IsStronglyConvexSmoothFiniteSum 10 1 quadraticFiniteSumObj quadraticFiniteSumGrad ∧
    basisVecOne ∈ twoDimClosedBall ∧ basisVecZero ∈ twoDimClosedBall ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimClosedBall ∧
    IsMinOn (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall 0 ∧
    (2 : ℝ) < scVarSigmaFO 10 1 ∧ (2 : ℝ) < scVarSigmaZO 10 1 ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
          (stronglyConvexFOSchedule 2 10 1
            (scFOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0))
          quadraticFiniteSumGrad basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (stronglyConvexFOSchedule 2 10 1
          (scFOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0)).T 2 3 ≤
      (1 + (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) * 1 / (3 * 10))) ^ (-((3 - epochThreshold 2 : ℕ) : ℤ)) *
        (5 * scFOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0 *
          (Real.log 3 + 2) / (2 : ℝ))) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
          (stronglyConvexZOSchedule 2 10 1
            (scZOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0))
          (arcsZOGrad quadraticFiniteSumObj (1 / 100)) basisVecOne basisVecZero 3 ω).2 -
          finiteSumObj quadraticFiniteSumObj 0)
        ∂arcsMeasure (stronglyConvexZOSchedule 2 10 1
          (scZOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0)).T 2 3 ≤
      (1 + (1 / 4 : ℝ) * Real.sqrt ((2 : ℝ) * 1 / (5 * 10))) ^ (-((3 - epochThreshold 2 : ℕ) : ℤ)) *
          (8 * scZOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0 *
            (Real.log 3 + 2) / (2 : ℝ)) +
        5 * (1 / 100 : ℝ) ^ 2 * 10 ^ 2 * (2 : ℝ) * ((2 : ℝ) + 4) / 1 +
        4 * (1 / 100 : ℝ) ^ 2 * 10 * (2 : ℝ) * (1 + 2 * Real.sqrt (5 * 10 / ((2 : ℝ) * 1)))) ∧
    (∃ S ≥ 1,
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
            (stronglyConvexFOSchedule 2 10 1
              (scFOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0))
            quadraticFiniteSumGrad basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (stronglyConvexFOSchedule 2 10 1
            (scFOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0)).T 2 S ≤ 1 / 10) ∧
    (∃ S ≥ 1, ∃ μ0 > 0, ∀ μ, 0 < μ → μ ≤ μ0 →
      ∫ ω, (finiteSumObj quadraticFiniteSumObj (arcsRun twoDimClosedBall 4 1
            (stronglyConvexZOSchedule 2 10 1
              (scZOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0))
            (arcsZOGrad quadraticFiniteSumObj μ) basisVecOne basisVecZero S ω).2 -
            finiteSumObj quadraticFiniteSumObj 0)
          ∂arcsMeasure (stronglyConvexZOSchedule 2 10 1
            (scZOD0 quadraticFiniteSumObj 10 basisVecOne basisVecZero 0)).T 2 S ≤ 1 / 10) := by
  have hfs := quadratic_stronglyConvex (by norm_num : (1 : ℝ) ≤ 10)
  have hs0 := epochThreshold_two
  have hςfo : (2 : ℝ) < scVarSigmaFO 10 1 := by rw [scVarSigmaFO_apply]; norm_num
  have hςzo : (2 : ℝ) < scVarSigmaZO 10 1 := by rw [scVarSigmaZO_apply]; norm_num
  have ht2fo := (arcs_theorem2_fo twoDimClosedBall_diam hfs basisVecOne_mem_ball
    basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3 (by omega)).2.2
    (by rw [hs0]; omega) hςfo
  have ht2zo := (arcs_theorem2_zo twoDimClosedBall_diam hfs (by norm_num : (0 : ℝ) < 1 / 100)
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball 3
    (by omega)).2.2 (by rw [hs0]; omega) hςzo
  obtain ⟨_, Sfo, hSfo1, hSfo_bd, _⟩ := (arcs_coro5_fo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1 / 10)).2
    (by rw [scFOD0_def]; exact quad_D0_pos 3 10 (by norm_num) (by norm_num))
  obtain ⟨_, Szo, hSzo1, μ0, hμ0, hSzo_bd, _⟩ := (arcs_coro5_zo twoDimClosedBall_diam hfs
    basisVecOne_mem_ball basisVecZero_mem_ball zero_mem_ball isMinOn_quadratic_ball
    (by norm_num : (0 : ℝ) < 1 / 10)).2
    (by rw [scZOD0_def]; exact quad_D0_pos 5 10 (by norm_num) (by norm_num))
  exact ⟨twoDimClosedBall_diam, hfs, basisVecOne_mem_ball, basisVecZero_mem_ball, zero_mem_ball,
    isMinOn_quadratic_ball, hςfo, hςzo, ht2fo, ht2zo, ⟨Sfo, hSfo1, hSfo_bd⟩,
    ⟨Szo, hSzo1, μ0, hμ0, hSzo_bd⟩⟩

/-- Joint non-vacuity witness for all three `STORC` convergence bounds
(`storc_expected_sub_le_convex_opt`, `storc_expected_sub_le_lipschitz`, and
`storc_expected_sub_le_stronglyConvex`) on
`(twoDimClosedBall, quadraticFiniteSumObj, quadraticFiniteSumGrad)`. -/
theorem nonVacuity_storc :
    HasBoundedDiam twoDimClosedBall 4 ∧
    IsStronglyConvexSmoothFiniteSum 1 1 quadraticFiniteSumObj quadraticFiniteSumGrad ∧
    basisVecOne ∈ twoDimClosedBall ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ twoDimClosedBall ∧
    IsMinOn (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall 0 ∧
    finiteSumGrad quadraticFiniteSumGrad 0 = 0 ∧
    LipschitzOnWith (Real.toNNReal 2) (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (storcRun twoDimClosedBall 4 1 (fun _ ↦ 4)
          storcT_opt storcM_opt quadraticFiniteSumGrad basisVecOne 1 ω) -
        finiteSumObj quadraticFiniteSumObj 0) ∂storcMeasure storcT_opt storcM_opt 2 1 ≤
      1 * 4 ^ 2 / (2 : ℝ) ^ (1 + 1)) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (storcRun twoDimClosedBall 4 1 (fun _ ↦ 4)
          storcT_opt (storcM_lip 2 1 4) quadraticFiniteSumGrad basisVecOne 1 ω) -
        finiteSumObj quadraticFiniteSumObj 0)
        ∂storcMeasure storcT_opt (storcM_lip 2 1 4) 2 1 ≤
      1 * 4 ^ 2 / (2 : ℝ) ^ (1 + 1)) ∧
    (∫ ω, (finiteSumObj quadraticFiniteSumObj (storcRun twoDimClosedBall 4 1
          (storcD_sc 1 1 4) (storcT_sc 1 1) (storcM_sc 1 1)
          quadraticFiniteSumGrad basisVecOne 1 ω) -
        finiteSumObj quadraticFiniteSumObj 0)
        ∂storcMeasure (storcT_sc 1 1) (storcM_sc 1 1) 2 1 ≤
      1 * 4 ^ 2 / (2 : ℝ) ^ (1 + 1)) := by
  have hfs := quadratic_stronglyConvex le_rfl
  have hgrad : finiteSumGrad quadraticFiniteSumGrad (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
    finiteSumGrad_quadratic 0
  have hlip : LipschitzOnWith (Real.toNNReal 2)
      (finiteSumObj quadraticFiniteSumObj) twoDimClosedBall := by
    have heq : finiteSumObj quadraticFiniteSumObj =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - 0‖ ^ 2 / 2 + ‖basisVecZero‖ ^ 2 / 2 := by
      ext x; have he20 : ‖basisVecZero‖ = 1 := by simp [basisVecZero]
      rw [finiteSumObj_quadratic, sub_zero, he20]; ring
    rw [heq]
    exact lipschitzOnWith_half_norm_sq_add_const basisVecZero 0
  exact ⟨twoDimClosedBall_diam, hfs, basisVecOne_mem_ball, zero_mem_ball, isMinOn_quadratic_ball,
    hgrad, hlip,
    storc_expected_sub_le_convex_opt twoDimClosedBall_diam hfs.toIsConvexSmoothFiniteSum
      basisVecOne_mem_ball zero_mem_ball isMinOn_quadratic_ball hgrad 1,
    storc_expected_sub_le_lipschitz twoDimClosedBall_diam hfs.toIsConvexSmoothFiniteSum
      (by norm_num) hlip basisVecOne_mem_ball zero_mem_ball isMinOn_quadratic_ball le_rfl,
    storc_expected_sub_le_stronglyConvex twoDimClosedBall_diam hfs basisVecOne_mem_ball
      zero_mem_ball isMinOn_quadratic_ball le_rfl⟩

end JointNonVacuity

section Erratum1Lemma1

/-- Counterexample to the literal `‖x - xCurr‖^2` variant of the deterministic `CondG`
progress inequality: when the RHS places `(γ * τ / 2) * ‖x - xCurr‖^2` instead of
`(γ * τ / 2) * ‖x - xUnder‖^2`, the inequality fails even for a `1`-strongly convex `1`-smooth
quadratic on `closedBall 0 2 ⊂ ℝ¹` and an exact `IsCondGOutput` point. -/
theorem lemma1_literal_counterexample :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (D : ℝ)
      (fObj : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gObj : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (G xPrev xUnder xCurr x : EuclideanSpace ℝ (Fin 1)) (γ τ η : ℝ),
      HasBoundedDiam C D ∧ StrongConvexOn univ τ fObj ∧ HasLipschitzGrad 1 fObj gObj ∧
      0 ≤ γ ∧ 0 ≤ τ ∧ 0 ≤ η ∧
      IsCondGOutput C G xPrev xUnder γ τ η xCurr ∧ x ∈ C ∧
      γ * (linApprox fObj gObj xUnder xCurr - linApprox fObj gObj xUnder x) >
        γ * τ / 2 * ‖x - xCurr‖ ^ 2 + 1 / 2 * ‖x - xPrev‖ ^ 2 -
          (1 + γ * τ) / 2 * ‖x - xCurr‖ ^ 2 -
          (1 + γ * τ) / 2 * ‖xCurr - arcsPlus τ γ xPrev xUnder‖ ^ 2 -
          γ * ⟪G - gObj xUnder, xCurr - x⟫ + η := by
  set C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 2
  set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  set fObj : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
  set gObj : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ z
  have hC : HasBoundedDiam C 4 := by
    simpa [C, show (2 : ℝ) * 2 = 4 by norm_num] using
      hasBoundedDiam_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R := 2) (by norm_num)
  have hstrong : StrongConvexOn univ 1 fObj := by
    simpa [fObj] using strongConvexOn_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 1))
  have hsmooth : HasLipschitzGrad 1 fObj gObj := by
    simpa [fObj, gObj] using hasLipschitzGrad_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin 1)) le_rfl
  have hout : IsCondGOutput C e0 0 e0 1 1 0 0 := by
    refine ⟨Metric.mem_closedBall_self (by norm_num), fun w _ ↦ ?_⟩
    have hgrad : condGGrad e0 0 e0 1 1 0 = 0 := by
      rw [condGGrad_apply]; module
    rw [hgrad, inner_zero_left]
  have hnorm_e0 : ‖e0‖ = 1 := by simp [e0]
  have hplus : ‖(0 : EuclideanSpace ℝ (Fin 1)) - arcsPlus 1 1 0 e0‖ ^ 2 = 1 / 4 := by
    rw [arcsPlus_apply, zero_add, mul_one, one_smul, zero_sub, norm_neg, norm_smul, norm_inv,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1), hnorm_e0]
    norm_num
  refine ⟨C, 4, fObj, gObj, e0, 0, e0, 0, 0, 1, 1, 0, hC, hstrong, hsmooth, zero_le_one,
    zero_le_one, le_rfl, hout, Metric.mem_closedBall_self (by norm_num), ?_⟩
  rw [sub_self, sub_self, hplus]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    inner_zero_right, add_zero, sub_zero, zero_sub]
  norm_num

end Erratum1Lemma1

section Erratum2Theorem2ZO

/-- Dimension-scaled zeroth-order parameter schedule with step size
`γ_s = 1 / (12 * d * L * α_s)`. -/
def literalTheorem2ZOSchedule (n d : ℕ) (L τ D0 : ℝ) : ArcsSchedule where
  T := scArcsT n
  α := scArcsAlpha n (scVarSigmaZO L τ)
  γ s := 1 / (12 * (d : ℝ) * L * scArcsAlpha n (scVarSigmaZO L τ) s)
  p _ := 1 / 2
  θ s := scTheta
    (scGammaSeqZO (1 / (12 * (d : ℝ) * L * scArcsAlpha n (scVarSigmaZO L τ) s)) τ)
    (scArcsAlpha n (scVarSigmaZO L τ) s) (1 / 2) (scArcsT n s)
  η := scEta n (scVarSigmaZO L τ) D0 L
    (scGammaSeqZO (1 / (12 * (d : ℝ) * L * Real.sqrt ((n : ℝ) / (4 * scVarSigmaZO L τ)))) τ
      (2 ^ (epochThreshold n - 1)))

private lemma literal_gamma_bound_aux {d : ℕ} (hd : d = 1000000) :
    let sched := literalTheorem2ZOSchedule 2 d 1 1 5
    ∀ s ∈ Finset.Icc 1 35,
      1 ≤ sched.T s ∧ sched.α s = 1 / 2 ∧ sched.p s = 1 / 2 ∧
        (∀ t, sched.θ s t = (1 + 1 * sched.γ s / 2) ^ (t - 1)) ∧
        ∀ t, 3 * sched.γ s ≤ sched.η s t ∧ 0 < sched.η s t := by
  subst hd
  dsimp only
  intro s hs
  have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
  have hs35 : s ≤ 35 := (Finset.mem_Icc.1 hs).2
  have hs0 := epochThreshold_two
  have hς_pos : 0 < scVarSigmaZO 1 1 := by rw [scVarSigmaZO_apply]; norm_num
  have hς_le : scVarSigmaZO 1 1 ≤ (2 : ℝ) := by rw [scVarSigmaZO_apply]; norm_num
  have hα : scArcsAlpha 2 (scVarSigmaZO 1 1) s = 1 / 2 := by
    by_cases hle : s ≤ epochThreshold 2
    · exact scArcsAlpha_of_le hle
    · exact scArcsAlpha_of_gt_ge (not_le.1 hle) hς_pos hς_le
  have hγ_eq : (literalTheorem2ZOSchedule 2 1000000 1 1 5).γ s = 1 / 6000000 := by
    change 1 / (12 * ((1000000 : ℕ) : ℝ) * 1 * scArcsAlpha 2 (scVarSigmaZO 1 1) s) = _
    rw [hα]; norm_num
  have hθ_eq : ∀ t, (literalTheorem2ZOSchedule 2 1000000 1 1 5).θ s t =
      (1 + 1 * (literalTheorem2ZOSchedule 2 1000000 1 1 5).γ s / 2) ^ (t - 1) := fun t ↦ by
    change scTheta (scGammaSeqZO (1 / (12 * ((1000000 : ℕ) : ℝ) * 1 *
        scArcsAlpha 2 (scVarSigmaZO 1 1) s)) 1) (scArcsAlpha 2 (scVarSigmaZO 1 1) s)
        (1 / 2) (scArcsT 2 s) t = _
    rw [hα, scTheta_of_add_eq_one (by norm_num), scGammaSeqZO_apply]
    rw [hγ_eq]; congr 1; norm_num
  refine ⟨scArcsT_pos 2 s, hα, rfl, hθ_eq, fun t ↦ ?_⟩
  rw [hγ_eq]
  change 3 * (1 / 6000000 : ℝ) ≤ scEta 2 (scVarSigmaZO 1 1) 5 1 _ s t ∧
    0 < scEta 2 (scVarSigmaZO 1 1) 5 1 _ s t
  by_cases hle : s ≤ epochThreshold 2
  · rw [scEta_of_le hle]
    have hTs_le : (scArcsT 2 s : ℝ) ≤ 2 := by
      rw [scArcsT_of_le hle]; rw [hs0] at hle
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : s - 1 ≤ 1)
    have hTs_pos : (0 : ℝ) < scArcsT 2 s := Nat.cast_pos.2 (scArcsT_pos 2 s)
    have hs_R : (s : ℝ) ≤ 2 := by rw [hs0] at hle; exact_mod_cast hle
    have hprod_le : (s : ℝ) * (scArcsT 2 s : ℝ) * 1 ≤ 4 := by nlinarith
    have hdiv_ge : (5 / 4 : ℝ) ≤ 5 / ((s : ℝ) * (scArcsT 2 s : ℝ) * 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hprod_le
    exact ⟨by linarith, by linarith⟩
  · have hgt : epochThreshold 2 < s := not_le.1 hle
    rw [scEta_of_gt_ge hgt hς_le]
    have hpow_ge : (1 / 2048 : ℝ) ≤ (4 / 5 : ℝ) ^ (s - epochThreshold 2 - 1) := by
      have hexp : s - epochThreshold 2 - 1 ≤ 33 := by rw [hs0]; omega
      have hmono : (4 / 5 : ℝ) ^ 33 ≤ (4 / 5 : ℝ) ^ (s - epochThreshold 2 - 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
      have h33 : (1 / 2048 : ℝ) ≤ (4 / 5 : ℝ) ^ 33 := by norm_num
      exact h33.trans hmono
    have hs_R : (s : ℝ) ≤ 35 := by exact_mod_cast hs35
    have hs_pos : (0 : ℝ) < s := Nat.cast_pos.2 hs1
    have hden_le : (s : ℝ) * (2 : ℝ) * 1 ≤ 70 := by linarith
    have hnum_ge : (5 / 2048 : ℝ) ≤ (4 / 5 : ℝ) ^ (s - epochThreshold 2 - 1) * 5 := by linarith
    have hdiv_ge : (5 / 2048 : ℝ) / 70 ≤
        (4 / 5 : ℝ) ^ (s - epochThreshold 2 - 1) * 5 / ((s : ℝ) * (2 : ℝ) * 1) :=
      div_le_div₀ (by norm_num) hnum_ge (by positivity) hden_le
    exact ⟨by linarith, by linarith⟩

private lemma literal_condG_stops_at_zero {d : ℕ} {C : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hC : HasBoundedDiam C D) {x0 xUnder : EuclideanSpace ℝ (Fin d)}
    (hx0_norm : ‖x0‖ ≤ 1) (hC_ball : ∀ v ∈ C, ‖v‖ ≤ 2) {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 < η)
    (hgap : 3 * γ ≤ η) :
    condGSolve C D xUnder x0 xUnder γ 1 η = x0 := by
  rw [condGSolve_eq_condGIter D xUnder x0 xUnder γ 1 hη]
  conv_rhs => rw [← condGIter_zero (canonicalLinearOracle C) xUnder x0 xUnder γ 1 η]
  refine condGIter_eq_of_stopped (k := 0) ?_ (Nat.zero_le _)
  rw [condGIter_zero, condGGrad_apply]
  have hgrad : γ • xUnder + (γ * 1) • (x0 - xUnder) + (x0 - x0) = γ • x0 := by module
  rw [hgrad]
  set v := canonicalLinearOracle C (γ • x0)
  have hv : v ∈ C := (isLinearMinOracle_canonicalLinearOracle hC _).mem
  have hv_norm : ‖v‖ ≤ 2 := hC_ball v hv
  have hcs : ⟪γ • x0, x0 - v⟫ ≤ ‖γ • x0‖ * ‖x0 - v‖ := real_inner_le_norm _ _
  have h1 : ‖γ • x0‖ ≤ γ := by
    rw [norm_smul, Real.norm_of_nonneg hγ]; exact mul_le_of_le_one_right hγ hx0_norm
  have h2 : ‖x0 - v‖ ≤ 3 := (norm_sub_le x0 v).trans (by linarith)
  exact (hcs.trans (mul_le_mul h1 h2 (norm_nonneg _) hγ)).trans (by linarith)

/-- Counterexample showing `CondG` stall under the dimension-scaled zeroth-order step size
`γ_s = 1 / (12 * d * L * α_s)` (`n = 2`, `d = 10^6`, `L = 1`, `τ = 1`, `μ = 10^(-9)`,
`C = closedBall 0 2`, `f_i(x) = ‖x‖^2 / 2`, `x^0 = e_0`, `x̃^0 = 0`, `S = 35`): every `CondG`
subproblem stalls at `x_t = e_0` (`3 * γ_s ≤ η_{s,t}`), giving `𝔼[f(x̃^{35}) - f(x*)] ≥ 9/32`
while the large-`n` convergence bound RHS is `< 17/100`. -/
theorem theorem2_zo_literal_gamma_counterexample :
    let d : ℕ := 1000000
    let C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 2
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
    let μ : ℝ := (10 : ℝ) ^ (-9 : ℤ)
    let D0 := scZOD0 f 1 e0 0 0
    let sched := literalTheorem2ZOSchedule 2 d 1 1 D0
    let s0 := epochThreshold 2
    HasBoundedDiam C 4 ∧ IsStronglyConvexSmoothFiniteSum 1 1 f g ∧ (0 : ℝ) < μ ∧
      e0 ∈ C ∧ (0 : EuclideanSpace ℝ (Fin d)) ∈ C ∧ IsMinOn (finiteSumObj f) C 0 ∧
      s0 < 35 ∧ scVarSigmaZO 1 1 ≤ (2 : ℝ) ∧
      (4 / 5 : ℝ) ^ (35 - s0) * (8 * D0 * (Real.log 35 + 2) / (2 : ℝ)) +
          5 * μ ^ 2 * 1 ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / 1 + 12 * μ ^ 2 * 1 * (d : ℝ) <
        ∫ ω, (finiteSumObj f (arcsRun C 4 1 sched (arcsZOGrad f μ) e0 0 35 ω).2 -
            finiteSumObj f 0) ∂arcsMeasure sched.T 2 35 := by
  dsimp only
  set d : ℕ := 1000000
  set C : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 2
  set e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 1
  set f : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ := fun _ x ↦ ‖x‖ ^ 2 / 2
  set g : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun _ x ↦ x
  set μ : ℝ := (10 : ℝ) ^ (-9 : ℤ)
  have hC : HasBoundedDiam C 4 := by
    simpa [C, show (2 : ℝ) * 2 = 4 by norm_num] using
      hasBoundedDiam_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R := 2) (by norm_num)
  have hfs : IsStronglyConvexSmoothFiniteSum 1 1 f g :=
    { n_pos := by norm_num
      L_pos := one_pos
      convex_comp := fun i ↦ by
        have heq : f i = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - 0‖ ^ 2 / 2 := by
          ext x; simp [f]
        rw [heq]; exact convexOn_half_norm_sub_sq 0
      smooth_comp := fun _ ↦ by
        simpa [f, g] using hasLipschitzGrad_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin d)) le_rfl
      τ_pos := one_pos
      strongConvex_obj := by
        have heq : finiteSumObj f = fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - 0‖ ^ 2 / 2 := by
          ext x; simp [finiteSumObj_def, f]
        rw [heq]; exact strongConvexOn_half_norm_sub_sq 0 }
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_mem : e0 ∈ C := by simp [C, Metric.mem_closedBall, dist_eq_norm, he0_norm]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hmin : IsMinOn (finiteSumObj f) C 0 := fun x _ ↦ by
    change finiteSumObj f 0 ≤ finiteSumObj f x
    rw [finiteSumObj_def, finiteSumObj_def]
    simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero, mul_zero]
    positivity
  have hobj : ∀ x : EuclideanSpace ℝ (Fin d), finiteSumObj f x = ‖x‖ ^ 2 / 2 := fun x ↦ by
    simp [finiteSumObj_def, f]
  have hD0_eq : scZOD0 f 1 e0 0 0 = 5 := by
    rw [scZOD0_def, hobj]; simp [he0_norm]
  set sched := literalTheorem2ZOSchedule 2 d 1 1 (scZOD0 f 1 e0 0 0)
  have hZO_eq : arcsZOGrad f μ = g := by
    ext i x k
    have hc := centralDiffGrad_half_norm_sub_sq (0 : EuclideanSpace ℝ (Fin d)) hμ.ne' x
    simp only [arcsZOGrad_apply, g, f]
    simpa [sub_zero] using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v k) hc
  have hgrad_id : ∀ xTil xUnder (i : Fin 2),
      katyushaGradEst (arcsZOGrad f μ) xTil xUnder i = xUnder := fun xTil xUnder i ↦ by
    rw [hZO_eq, katyushaGradEst_def]; simp only [g, finiteSumGrad_def, Fin.sum_univ_two]
    module
  have hpar := literal_gamma_bound_aux (d := d) rfl
  rw [← hD0_eq] at hpar
  have hrun_eq : ∀ s ≤ 35, ∀ ω : ArcsTape sched.T 2 s,
      arcsRun C 4 1 sched (arcsZOGrad f μ) e0 0 s ω = (e0, (1 - (1 / 2 : ℝ) ^ s) • e0) := by
    intro s hs; induction s with
    | zero => intro ω; simp [arcsRun_zero]
    | succ s ih =>
      intro ω
      have hs_mem : s + 1 ∈ Finset.Icc 1 35 := Finset.mem_Icc.2 ⟨by omega, hs⟩
      obtain ⟨hT, hα, hp, hθ_eq, hη⟩ := hpar (s + 1) hs_mem
      have hγ_nn : 0 ≤ sched.γ (s + 1) := by
        dsimp only [sched, literalTheorem2ZOSchedule]
        rw [show scArcsAlpha 2 (scVarSigmaZO 1 1) (s + 1) = 1 / 2 from hα]
        positivity
      have hC_ball : ∀ v ∈ C, ‖v‖ ≤ 2 := fun v hv ↦ by
        simpa [C, Metric.mem_closedBall, dist_eq_norm] using hv
      have hstep : ∀ (xBarPrev : EuclideanSpace ℝ (Fin d)) (i : Fin 2) (t : ℕ),
          arcsInnerStep C 4 1 (sched.γ (s + 1)) (sched.α (s + 1)) (sched.p (s + 1))
              (sched.η (s + 1) t) (arcsZOGrad f μ) ((1 - (1 / 2 : ℝ) ^ s) • e0) i e0 xBarPrev =
            (e0, (1 - (1 / 2 : ℝ) ^ (s + 1)) • e0) := by
        intro xBarPrev i t
        rw [arcsInnerStep_def]; dsimp only; rw [hgrad_id]
        have hstop := literal_condG_stops_at_zero hC he0_norm.le hC_ball hγ_nn
          (hη t).2 (hη t).1 (xUnder := arcsUnder 1 (sched.γ (s + 1)) (sched.α (s + 1))
            (sched.p (s + 1)) xBarPrev e0 ((1 - (1 / 2 : ℝ) ^ s) • e0))
        rw [hstop, arcsBar_apply, hα, hp]
        refine Prod.ext rfl ?_
        have hcalc : (1 - 1 / 2 - 1 / 2 : ℝ) • xBarPrev + (1 / 2 : ℝ) • e0 +
            (1 / 2 : ℝ) • ((1 - (1 / 2 : ℝ) ^ s) • e0) = (1 - (1 / 2 : ℝ) ^ (s + 1)) • e0 := by
          rw [pow_succ]; module
        exact hcalc
      have htraj_all : ∀ k ≤ sched.T (s + 1),
          (arcsInner C 4 1 sched (s + 1) (arcsZOGrad f μ) e0 ((1 - (1 / 2 : ℝ) ^ s) • e0)
            (ω (Fin.last s)) k).1 = e0 ∧
          (1 ≤ k → (arcsInner C 4 1 sched (s + 1) (arcsZOGrad f μ) e0
            ((1 - (1 / 2 : ℝ) ^ s) • e0) (ω (Fin.last s)) k).2 =
            (1 - (1 / 2 : ℝ) ^ (s + 1)) • e0) := by
        intro k hk
        induction k with
        | zero => rw [arcsInner_zero]; exact ⟨rfl, fun h ↦ by omega⟩
        | succ k ihk =>
          have hk_lt : k < sched.T (s + 1) := hk
          have hprev := ihk hk_lt.le
          rw [arcsInner_succ_of_lt _ _ _ _ _ _ _ _ _ hk_lt, hprev.1,
            hstep _ ((ω (Fin.last s)) ⟨k, hk_lt⟩) (k + 1)]
          exact ⟨rfl, fun _ ↦ rfl⟩
      rw [arcsRun_succ, ih (by omega) (fun r ↦ ω r.castSucc), arcsEpoch_def]
      dsimp only
      have hfst := (htraj_all (sched.T (s + 1)) le_rfl).1
      have hsum_θ : ∑ t ∈ Finset.Icc 1 (sched.T (s + 1)), sched.θ (s + 1) t •
            (arcsInner C 4 1 sched (s + 1) (arcsZOGrad f μ) e0 ((1 - (1 / 2 : ℝ) ^ s) • e0)
              (ω (Fin.last s)) t).2 =
          (∑ t ∈ Finset.Icc 1 (sched.T (s + 1)), sched.θ (s + 1) t) •
            ((1 - (1 / 2 : ℝ) ^ (s + 1)) • e0) := by
        rw [Finset.sum_congr rfl fun t ht ↦ ?_, Finset.sum_smul]
        rw [(htraj_all t (Finset.mem_Icc.1 ht).2).2 (Finset.mem_Icc.1 ht).1]
      have hθ_pos : 0 < ∑ t ∈ Finset.Icc 1 (sched.T (s + 1)), sched.θ (s + 1) t :=
        Finset.sum_pos (fun t _ ↦ by rw [hθ_eq t]; positivity) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hT⟩⟩
      rw [hfst, hsum_θ, smul_smul, inv_mul_cancel₀ hθ_pos.ne', one_smul]
  have hs0 := epochThreshold_two
  have hς_le : scVarSigmaZO 1 1 ≤ (2 : ℝ) := by rw [scVarSigmaZO_apply]; norm_num
  have hLHS : (9 / 32 : ℝ) ≤
      ∫ ω, (finiteSumObj f (arcsRun C 4 1 sched (arcsZOGrad f μ) e0 0 35 ω).2 -
          finiteSumObj f 0) ∂arcsMeasure sched.T 2 35 := by
    rw [integral_arcsMeasure_eq_avg]
    have hconst : ∀ ω : ArcsTape sched.T 2 35,
        finiteSumObj f (arcsRun C 4 1 sched (arcsZOGrad f μ) e0 0 35 ω).2 - finiteSumObj f 0 =
          (1 - (1 / 2 : ℝ) ^ 35) ^ 2 / 2 := fun ω ↦ by
      rw [hrun_eq 35 le_rfl ω, hobj, hobj, norm_smul, Real.norm_of_nonneg (by norm_num),
        he0_norm, mul_one, norm_zero]; ring
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (ArcsTape sched.T 2 35) : ℝ) ≠ 0 := by
      have : Nonempty (ArcsTape sched.T 2 35) := ⟨fun _ _ ↦ 0⟩
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    norm_num
  have hlog2 : Real.log 2 < 1 := by
    have hexp := Real.sum_le_exp_of_nonneg zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) (by linarith : (2 : ℝ) < Real.exp 1)
  have hlog35 : Real.log 35 + 2 < 8 := by
    have h1 : Real.log 35 = 5 * Real.log 2 + Real.log (35 / 32) := by
      conv_lhs => rw [show (35 : ℝ) = 2 ^ 5 * (35 / 32) by norm_num]
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; rfl
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 35 / 32)
    linarith
  have hpow33 : (4 / 5 : ℝ) ^ (35 - epochThreshold 2) < (11 / 100 : ℝ) ^ 3 * (64 / 125) := by
    rw [hs0, show 35 - 2 = 10 + 10 + 10 + 3 by norm_num, pow_add, pow_add, pow_add]
    have h10 : (4 / 5 : ℝ) ^ 10 < 11 / 100 := by norm_num
    have h20 : (4 / 5 : ℝ) ^ 10 * (4 / 5 : ℝ) ^ 10 < (11 / 100) * (11 / 100) := by nlinarith
    have h30 : ((4 / 5 : ℝ) ^ 10 * (4 / 5 : ℝ) ^ 10) * (4 / 5 : ℝ) ^ 10 <
        (11 / 100) * (11 / 100) * (11 / 100) := by nlinarith
    nlinarith [show (4 / 5 : ℝ) ^ 3 = 64 / 125 by norm_num]
  have hRHS_1 : (4 / 5 : ℝ) ^ (35 - epochThreshold 2) *
      (8 * scZOD0 f 1 e0 0 0 * (Real.log 35 + 2) / (2 : ℝ)) <
      (11 / 100 : ℝ) ^ 3 * (64 / 125) * 160 := by
    rw [hD0_eq]
    have h8 : 8 * 5 * (Real.log 35 + 2) / (2 : ℝ) < 160 := by linarith
    have hpos1 : 0 < 8 * (5 : ℝ) * (Real.log 35 + 2) / 2 := by
      have : 0 ≤ Real.log 35 := Real.log_nonneg (by norm_num)
      linarith
    nlinarith
  have hRHS_2 : 5 * μ ^ 2 * 1 ^ 2 * (d : ℝ) * ((d : ℝ) + 4) / 1 + 12 * μ ^ 2 * 1 * (d : ℝ) <
      1 / 100 := by
    dsimp only [μ, d]; norm_num
  refine ⟨hC, hfs, hμ, he0_mem, h0_mem, hmin, by rw [hs0]; norm_num, hς_le, ?_⟩
  have hgap_num : (11 / 100 : ℝ) ^ 3 * (64 / 125) * 160 + 1 / 100 < 9 / 32 := by norm_num
  linarith

end Erratum2Theorem2ZO

section Erratum3Lemma4

/-- Counterexample showing that the zeroth-order variance-reduced gradient expectation
`𝔼[δ_t] = centralDiffGrad (finiteSumObj f) μ xUnder - finiteSumGrad g xUnder` equals `0` on
quadratic finite sums (`centralDiffGrad f μ = ∇f`), falsifying a strict `≠ 0` assertion. -/
theorem lemma4_zo_ne_zero_counterexample :
    ∃ (n d : ℕ) (L μ : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
      (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (xTil xUnder : EuclideanSpace ℝ (Fin d)),
      IsConvexSmoothFiniteSum L f g ∧ 0 < μ ∧
      (n : ℝ)⁻¹ • ∑ i : Fin n,
          arcsDelta (arcsZOGrad f μ) (finiteSumGrad g) xTil xUnder i = 0 := by
  refine ⟨2, 2, 1, 1, quadraticFiniteSumObj, quadraticFiniteSumGrad, basisVecZero, 0,
    (quadratic_stronglyConvex le_rfl).toIsConvexSmoothFiniteSum, one_pos, ?_⟩
  rw [arcsDelta_zo_avg_eq (by norm_num : 0 < 2)]
  have heq : finiteSumObj quadraticFiniteSumObj =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - 0‖ ^ 2 / 2 + 1 / 2 := by
    ext x; rw [finiteSumObj_quadratic, sub_zero]
  have hlin : centralDiffGrad (finiteSumObj quadraticFiniteSumObj) 1 0 =
      centralDiffGrad (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - 0‖ ^ 2 / 2) 1 0 := by
    ext k; rw [heq, centralDiffGrad_apply, centralDiffGrad_apply]; ring
  rw [hlin, centralDiffGrad_half_norm_sub_sq 0 one_ne_zero 0, finiteSumGrad_quadratic 0]; simp

end Erratum3Lemma4

section Erratum4Storc

/-- Counterexample to the un-rooted strongly convex `STORC` radius schedule
`D_s = L * D^2 / (τ * 2^(s - 1))`:
1. `D_1 ≤ D` fails (`D = 4, L = 1, τ = 1 ⊢ D_1 = 16 > 4`).
2. `‖x_0 - x*‖^2 ≤ D_1^2` fails (`D = 1/2, L = 1, τ = 1 ⊢ 1/4 > 1/16`).
3. The strongly convex `STORC` convergence bound fails (`D = 100, L = 1, τ = 1, S = 1`), since
   `η_{1,t} = 10^8 / 9 > 20000 ≥ condGGap` stalls `CondG` at `x_0 = -50 • e_0` deterministically
   with suboptimality `5000 > 2500 = L * D^2 / 2^(1 + 1)`. -/
theorem storc_sc_literal_D_s_counterexample :
    let literalD : ℝ → ℝ → ℝ → ℕ → ℝ := fun L τ D s ↦ L * D ^ 2 / (τ * (2 : ℝ) ^ (s - 1))
    (∀ D L τ : ℝ, D = 4 → L = 1 → τ = 1 → D < literalD L τ D 1) ∧
    (∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (D L τ : ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x0 xStar : EuclideanSpace ℝ (Fin 1)),
      HasBoundedDiam C D ∧ IsStronglyConvexSmoothFiniteSum L τ f g ∧
      x0 ∈ C ∧ xStar ∈ C ∧ IsMinOn (finiteSumObj f) C xStar ∧
      (literalD L τ D 1) ^ 2 < ‖x0 - xStar‖ ^ 2) ∧
    (∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (D L τ : ℝ)
      (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x0 xStar : EuclideanSpace ℝ (Fin 1)),
      HasBoundedDiam C D ∧ IsStronglyConvexSmoothFiniteSum L τ f g ∧
      x0 ∈ C ∧ xStar ∈ C ∧ IsMinOn (finiteSumObj f) C xStar ∧
      L * D ^ 2 / (2 : ℝ) ^ (1 + 1) <
        ∫ ω, (finiteSumObj f (storcRun C D L (literalD L τ D) (storcT_sc L τ) (storcM_sc L τ)
          g x0 1 ω) - finiteSumObj f xStar) ∂storcMeasure (storcT_sc L τ) (storcM_sc L τ) 2 1) := by
  dsimp only
  refine ⟨fun D L τ hD hL hτ ↦ by subst hD hL hτ; norm_num, ?_, ?_⟩
  · set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    set C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (1 / 4)
    set xStar : EuclideanSpace ℝ (Fin 1) := (1 / 4 : ℝ) • e0
    set x0 : EuclideanSpace ℝ (Fin 1) := -(1 / 4 : ℝ) • e0
    set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ ‖x - xStar‖ ^ 2 / 2
    set g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x - xStar
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hC : HasBoundedDiam C (1 / 2) := by
      convert hasBoundedDiam_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R := 1 / 4) (by norm_num)
        using 1
      norm_num
    have hfs : IsStronglyConvexSmoothFiniteSum 1 1 f g :=
      { n_pos := by norm_num
        L_pos := one_pos
        convex_comp := fun _ ↦ convexOn_half_norm_sub_sq xStar
        smooth_comp := fun _ ↦ hasLipschitzGrad_half_norm_sub_sq xStar le_rfl
        τ_pos := one_pos
        strongConvex_obj := by
          have heq : finiteSumObj f = fun x ↦ ‖x - xStar‖ ^ 2 / 2 := by
            ext x; simp [finiteSumObj_def, f]
          rw [heq]; exact strongConvexOn_half_norm_sub_sq xStar }
    have hxStar : xStar ∈ C := by
      simp [C, Metric.mem_closedBall, dist_eq_norm, xStar, norm_smul, he0]
    have hx0 : x0 ∈ C := by
      simp only [C, Metric.mem_closedBall, dist_zero_right, x0, neg_smul, norm_neg, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4), he0, mul_one, le_rfl]
    have hmin : IsMinOn (finiteSumObj f) C xStar := fun x _ ↦ by
      change finiteSumObj f xStar ≤ finiteSumObj f x
      rw [finiteSumObj_def, finiteSumObj_def]
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero,
        mul_zero]
      positivity
    have hdist : ‖x0 - xStar‖ ^ 2 = 1 / 4 := by
      have hx : x0 - xStar = (-(1 / 2 : ℝ)) • e0 := by dsimp only [x0, xStar]; module
      rw [hx, norm_smul, Real.norm_of_nonpos (by norm_num : -(1 / 2 : ℝ) ≤ 0), he0]; norm_num
    refine ⟨C, 1 / 2, 1, 1, f, g, x0, xStar, hC, hfs, hx0, hxStar, hmin, ?_⟩
    rw [hdist]; norm_num
  · set e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    set C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 50
    set xStar : EuclideanSpace ℝ (Fin 1) := (50 : ℝ) • e0
    set x0 : EuclideanSpace ℝ (Fin 1) := (-50 : ℝ) • e0
    set f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ ‖x - xStar‖ ^ 2 / 2
    set g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ x ↦ x - xStar
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have hC : HasBoundedDiam C 100 := by
      convert hasBoundedDiam_closedBall (0 : EuclideanSpace ℝ (Fin 1)) (R := 50) (by norm_num)
        using 1
      norm_num
    have hfs : IsStronglyConvexSmoothFiniteSum 1 1 f g :=
      { n_pos := by norm_num
        L_pos := one_pos
        convex_comp := fun _ ↦ convexOn_half_norm_sub_sq xStar
        smooth_comp := fun _ ↦ hasLipschitzGrad_half_norm_sub_sq xStar le_rfl
        τ_pos := one_pos
        strongConvex_obj := by
          have heq : finiteSumObj f = fun x ↦ ‖x - xStar‖ ^ 2 / 2 := by
            ext x; simp [finiteSumObj_def, f]
          rw [heq]; exact strongConvexOn_half_norm_sub_sq xStar }
    have hxStar : xStar ∈ C := by
      simp [C, Metric.mem_closedBall, dist_eq_norm, xStar, norm_smul, he0]
    have hx0 : x0 ∈ C := by
      simp only [C, Metric.mem_closedBall, dist_zero_right, x0, norm_smul,
        Real.norm_of_nonpos (by norm_num : (-50 : ℝ) ≤ 0), he0]; norm_num
    have hmin : IsMinOn (finiteSumObj f) C xStar := fun x _ ↦ by
      change finiteSumObj f xStar ≤ finiteSumObj f x
      rw [finiteSumObj_def, finiteSumObj_def]
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero,
        mul_zero]
      positivity
    have hT1 : storcT_sc 1 1 1 = 6 := by
      rw [storcT_sc_def, Nat.ceil_eq_iff (by norm_num)]
      have hsq : (Real.sqrt (32 * 1 / 1)) ^ 2 = 32 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32 * 1 / 1)]; norm_num
      have hnn : 0 ≤ Real.sqrt (32 * 1 / 1) := Real.sqrt_nonneg _
      exact ⟨by nlinarith, by nlinarith⟩
    have hgrad_x0 : ∀ {m : ℕ} (_hm : 0 < m) (batch : Fin m → Fin 2),
        storcMinibatchGrad g x0 x0 batch = (-100 : ℝ) • e0 := fun {m} hm batch ↦ by
      rw [storcMinibatchGrad_def]
      have hconst : ∀ j : Fin m,
          katyushaGradEst g x0 x0 (batch j) = (-100 : ℝ) • e0 := fun j ↦ by
        rw [katyushaGradEst_def, finiteSumGrad_def, Fin.sum_univ_two]
        dsimp only [g, x0, xStar]; module
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ]
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
      rw [smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    have hstep_stall : ∀ (k : ℕ) (hk6 : k ≤ 6) (batch : Fin (storcM_sc 1 1 1 k) → Fin 2),
        storcInnerStep C 100 (storcAlpha k) (storcGamma 1 k) (storcEta 10000 6) g x0 batch x0 x0 =
          (x0, x0) := by
      intro k hk6 batch
      have hunder : storcUnder (storcAlpha k) x0 x0 = x0 := by
        rw [storcUnder_apply]; module
      rw [storcInnerStep_apply, hunder, hgrad_x0 (storcM_sc_pos one_pos one_pos 1 k) batch]
      have hη_pos : 0 < storcEta 10000 6 := by rw [storcEta_apply]; norm_num
      have hstop : condGSolve C 100 ((-100 : ℝ) • e0) x0 0 (storcGamma 1 k) 0
          (storcEta 10000 6) = x0 := by
        rw [condGSolve_eq_condGIter 100 ((-100 : ℝ) • e0) x0 0 (storcGamma 1 k) 0 hη_pos]
        conv_rhs =>
          rw [← condGIter_zero (canonicalLinearOracle C) ((-100 : ℝ) • e0) x0 0 (storcGamma 1 k)
            0 (storcEta 10000 6)]
        refine condGIter_eq_of_stopped (k := 0) ?_ (Nat.zero_le _)
        rw [condGIter_zero, condGGrad_apply]
        have hgr : storcGamma 1 k • ((-100 : ℝ) • e0) + (storcGamma 1 k * 0) • (x0 - 0) +
            (x0 - x0) = storcGamma 1 k • ((-100 : ℝ) • e0) := by module
        rw [hgr]
        set v := canonicalLinearOracle C (storcGamma 1 k • ((-100 : ℝ) • e0))
        have hv : v ∈ C := (isLinearMinOracle_canonicalLinearOracle hC _).mem
        have hcs : ⟪storcGamma 1 k • ((-100 : ℝ) • e0), x0 - v⟫ ≤
            ‖storcGamma 1 k • ((-100 : ℝ) • e0)‖ * ‖x0 - v‖ := real_inner_le_norm _ _
        have hγ_nn : 0 ≤ storcGamma 1 k := by rw [storcGamma_apply]; positivity
        have hγ_le : storcGamma 1 k ≤ 2 := by
          rw [storcGamma_apply]
          have : (k : ℝ) ≤ 6 := by exact_mod_cast hk6
          linarith
        have hn1 : ‖storcGamma 1 k • ((-100 : ℝ) • e0)‖ ≤ 200 := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hγ_nn,
            Real.norm_of_nonpos (by norm_num : (-100 : ℝ) ≤ 0), he0, mul_one]
          linarith
        have hn2 : ‖x0 - v‖ ≤ 100 := hC.norm_sub_le hx0 hv
        have hmul : ‖storcGamma 1 k • ((-100 : ℝ) • e0)‖ * ‖x0 - v‖ ≤ 20000 :=
          (mul_le_mul hn1 hn2 (norm_nonneg _) (by norm_num)).trans (by norm_num)
        have hη_ge : (20000 : ℝ) ≤ storcEta 10000 6 := by rw [storcEta_apply]; norm_num
        linarith
      rw [hstop]
      exact Prod.ext rfl (by ext j; simp; ring)
    have hinner_stall : ∀ (batches : StorcEpochTape (storcT_sc 1 1 1) (storcM_sc 1 1 1) 2)
        (k : ℕ), k ≤ storcT_sc 1 1 1 →
        storcInner C 100 1 10000 (storcT_sc 1 1 1) (storcM_sc 1 1 1) g x0 batches k =
          (x0, x0) := by
      intro batches k hk
      induction k with
      | zero => exact storcInner_zero _ _ _ _ _ _ _ _ batches
      | succ k ihk =>
        have hk_lt : k < storcT_sc 1 1 1 := hk
        have hη_eq : storcEta 10000 (storcT_sc 1 1 1) = storcEta 10000 6 := by rw [hT1]
        rw [storcInner_succ_of_lt _ _ _ _ _ _ _ _ _ hk_lt, ihk hk_lt.le, hη_eq]
        exact hstep_stall (k + 1) (by omega) (batches ⟨k, hk_lt⟩)
    have hrun_stall : ∀ ω : StorcTape (storcT_sc 1 1) (storcM_sc 1 1) 2 1,
        storcRun C 100 1 (fun s ↦ 1 * 100 ^ 2 / (1 * (2 : ℝ) ^ (s - 1))) (storcT_sc 1 1)
          (storcM_sc 1 1) g x0 1 ω = x0 := fun ω ↦ by
      rw [storcRun_succ, storcRun_zero, storcEpoch_def]
      have hD1 : 1 * (100 : ℝ) ^ 2 / (1 * (2 : ℝ) ^ (1 - 1)) = 10000 := by norm_num
      rw [hD1]; exact congrArg Prod.snd (hinner_stall (ω (Fin.last 0)) (storcT_sc 1 1 1) le_rfl)
    refine ⟨C, 100, 1, 1, f, g, x0, xStar, hC, hfs, hx0, hxStar, hmin, ?_⟩
    rw [integral_storcMeasure_eq_avg]
    have hconst : ∀ ω : StorcTape (storcT_sc 1 1) (storcM_sc 1 1) 2 1,
        finiteSumObj f (storcRun C 100 1 (fun s ↦ 1 * 100 ^ 2 / (1 * (2 : ℝ) ^ (s - 1)))
          (storcT_sc 1 1) (storcM_sc 1 1) g x0 1 ω) - finiteSumObj f xStar = 5000 := fun ω ↦ by
      rw [hrun_stall ω, finiteSumObj_def, finiteSumObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [f, sub_self, norm_zero, zero_pow two_ne_zero, zero_div, add_zero, mul_zero,
        sub_zero]
      have hx : x0 - xStar = (-100 : ℝ) • e0 := by dsimp only [x0, xStar]; module
      rw [hx, norm_smul, Real.norm_of_nonpos (by norm_num : (-100 : ℝ) ≤ 0), he0]; norm_num
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (StorcTape (storcT_sc 1 1) (storcM_sc 1 1) 2 1) : ℝ) ≠ 0 := by
      have : Nonempty (StorcTape (storcT_sc 1 1) (storcM_sc 1 1) 2 1) :=
        ⟨fun _ _ _ ↦ 0⟩
      exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    norm_num

end Erratum4Storc

section Erratum5Theorem2bProof

/-- Counterexample to the threshold geometric-weight lower bound `(1 + τ * γ_s / 2)^{T_{s_0}} ≥
5 / 4`: at `n = 3, L = 12, τ = 5`, the large-sample condition `ς = 5 * L / (4 * τ) = 3 ≤ n` holds,
yet `Γ_{T_{s_0}} = (1 + τ * γ_s / 2)^{T_{s_0}} = 169 / 144 < 5 / 4` (while the large-sample
convergence bound `arcs_theorem2b_zo` itself still holds). -/
theorem theorem2b_zo_gamma_pow_counterexample :
    let n : ℕ := 3
    let L : ℝ := 12
    let τ : ℝ := 5
    let ς := scVarSigmaZO L τ
    let T0 := scArcsT n (epochThreshold n + 1)
    let γ := 1 / (5 * L * scArcsAlpha n ς (epochThreshold n + 1))
    ς ≤ (n : ℝ) ∧ scGammaSeqZO γ τ T0 < 5 / 4 := by
  have hs0 : epochThreshold 3 = 2 := by
    rw [epochThreshold_def]
    have h1 : Nat.log 2 3 = 1 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow (by omega) (by norm_num : 3 < 2 ^ 2))
      · exact Nat.le_log_of_pow_le (by norm_num) (by norm_num : 2 ^ 1 ≤ 3)
    rw [h1]
  have hς : scVarSigmaZO 12 5 ≤ (3 : ℝ) := by rw [scVarSigmaZO_apply]; norm_num
  have hT0 : scArcsT 3 (epochThreshold 3 + 1) = 2 := by
    rw [scArcsT_of_gt (Nat.lt_succ_self _), hs0]; norm_num
  have hα : scArcsAlpha 3 (scVarSigmaZO 12 5) (epochThreshold 3 + 1) = 1 / 2 :=
    scArcsAlpha_of_gt_ge (Nat.lt_succ_self _) (by rw [scVarSigmaZO_apply]; norm_num) hς
  refine ⟨hς, ?_⟩
  rw [hT0, hα, scGammaSeqZO_apply]
  norm_num

end Erratum5Theorem2bProof

end Papers.arxiv_2109_08858
