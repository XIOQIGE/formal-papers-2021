module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, "Solving Large Scale Quadratic
   Constrained Basis Pursuit", arXiv:2104.02475, https://arxiv.org/abs/2104.02475. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_02475.CholeskySolve
public import «Papers».arxiv_2104_02475.Optimality

/-!
# Alternating Direction Method of Multipliers (ADMM) Splitting for QCBP

Formalization of the graph-splitting ADMM reformulation, augmented Lagrangian, scaled dual
variables, proximal subproblem characterizations (soft thresholding for `‖x‖₁` and Euclidean
projection for the closed-ball indicator), graph-subspace projection subproblem, and scaled dual
update from `arXiv:2104.02475v1` (`qcbp_main.tex`, Section 2).

## Main declarations

- `Papers.arxiv_2104_02475.isQCBPOptimal_iff_isMinOn_admmSplit`: equivalence between QCBP
  optimality and the two-block graph-splitting problem.
- `Papers.arxiv_2104_02475.qcbpAugLagrangian`,
  `Papers.arxiv_2104_02475.qcbpAugLagrangian_eq_admmAugLagrangian`,
  `Papers.arxiv_2104_02475.qcbpScaledDual`: augmented Lagrangian and scaled dual variables.
- `Papers.arxiv_2104_02475.isMinOn_l1_prox_iff_eq_softThreshold`,
  `Papers.arxiv_2104_02475.qcbpBallProj`,
  `Papers.arxiv_2104_02475.isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj`,
  `Papers.arxiv_2104_02475.qcbpBallProj_of_norm_sub_le`,
  `Papers.arxiv_2104_02475.qcbpBallProj_of_lt_norm_sub`,
  `Papers.arxiv_2104_02475.erratum_proxBallIndicator_counterexample`: closed-form proximal
  operators for `g(x) = ‖x‖₁` and `f(z) = I_Ω(z)`, plus the ball-projection erratum witness.
- `Papers.arxiv_2104_02475.isAdmmXMin_qcbp_iff`,
  `Papers.arxiv_2104_02475.isAdmmZMin_qcbp_iff_eq_qcbpGraphProj`,
  `Papers.arxiv_2104_02475.isAdmmZMin_qcbp_iff_eq_elimForm1`,
  `Papers.arxiv_2104_02475.scaledDualUpdate_eq_inv_smul_admmDualUpdate`: ADMM primal, graph,
  and scaled dual updates.

## Source correspondence

Read against `qcbp_main.tex` (`arXiv:2104.02475v1`, Section 2,
lines 301–448): `\label{Defn:QCBPinADMM}`, and
`\label{Eq:ADMMiterates3inScaled}`.

## Formalization Notes

1. In `\label{Eq:ProximatorBallIndicator}` (line 405), `\prox_f(v)` is printed unconditionally
   as `y + (\eta / \|v - y\|_2)(v - y)` without the interior case `\|v - y\|_2 \le \eta` where
   `\prox_f(v) = v` (witnessed by `erratum_proxBallIndicator_counterexample`).
2. In `\label{Eq:ADMMiterates3inScaled}` (line 446), the scaled dual update writes `{X'}^k` in
   place of `{X'}^{k+1}` (and line 325 writes `L_\rho(x, y, x', y', v)` for `(x, z, x', z', V)`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2104_02475

open Set
open scoped Matrix InnerProductSpace

/-! ### 1. ADMM Splitting Reformulation and Augmented Lagrangian -/

section SplittingAndLagrangian
variable {m d : ℕ}

/-- Equivalence between primal QCBP optimality `IsQCBPOptimal A y η x` (under nonempty feasibility)
and minimizing `g(x) + f(z) + I_𝒢(x', z')` subject to `(x, z) = (x', z')`. -/
theorem isQCBPOptimal_iff_isMinOn_admmSplit {A : Matrix (Fin m) (Fin d) ℝ}
    {y : EuclideanSpace ℝ (Fin m)} {η : ℝ} (hne : (qcbpFeasible A y η).Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} :
    IsQCBPOptimal A y η x ↔
      IsMinOn (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
        qcbpL1Obj q.1.1 + qcbpBallIndicator y η q.1.2 +
          qcbpGraphIndicator A (WithLp.toLp 2 q.2))
        {q | q.1 = q.2} ((x, A.toEuclideanLin x), (x, A.toEuclideanLin x)) := by
  rw [isQCBPOptimal_iff_isMinOn_graph hne, isMinOn_iff, isMinOn_iff]
  constructor
  · intro hmin q hq
    have hqeq : q.1 = q.2 := hq
    rw [← hqeq]
    by_cases hmem : WithLp.toLp 2 q.1 ∈ qcbpGraphSet A
    · have hgraph : A.toEuclideanLin q.1.1 = q.1.2 := hmem
      have hself : WithLp.toLp 2 (x, A.toEuclideanLin x) ∈ qcbpGraphSet A := rfl
      simpa only [qcbpGraphIndicator_of_mem hself, qcbpGraphIndicator_of_mem hmem, add_zero]
        using hmin q.1 hgraph
    · rw [qcbpGraphIndicator_of_notMem hmem, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.2
        ⟨qcbpL1Obj_ne_bot _, qcbpBallIndicator_ne_bot _ _ _⟩)]
      exact le_top
  · intro hmin p hp
    have hp' : A.toEuclideanLin p.1 = p.2 := hp
    have hmem_p : WithLp.toLp 2 p ∈ qcbpGraphSet A := hp'
    have hmem_x : WithLp.toLp 2 (x, A.toEuclideanLin x) ∈ qcbpGraphSet A := rfl
    have hle := hmin (p, p) rfl
    simpa only [qcbpGraphIndicator_of_mem hmem_x, qcbpGraphIndicator_of_mem hmem_p, add_zero]
      using hle

/-- The QCBP augmented Lagrangian
`L_ρ(x, z, x', z', vx, vz) = g(x) + f(z) + I_𝒢(x', z') + ⟪vx, x - x'⟫ + ⟪vz, z - z'⟫ +
(ρ / 2) * (‖x - x'‖² + ‖z - z'‖²)`. -/
def qcbpAugLagrangian (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m))
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m)) : EReal :=
  qcbpL1Obj x + qcbpBallIndicator y η z + qcbpGraphIndicator A (WithLp.toLp 2 (x', z')) +
    (((⟪vx, x - x'⟫_ℝ + ⟪vz, z - z'⟫_ℝ) + (ρ / 2) * (‖x - x'‖ ^ 2 + ‖z - z'‖ ^ 2) : ℝ) : EReal)

/-- Definitional unfolding of `qcbpAugLagrangian`. -/
theorem qcbpAugLagrangian_def (A : Matrix (Fin m) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (η ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m))
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m)) :
    qcbpAugLagrangian A y η ρ x z x' z' vx vz =
      qcbpL1Obj x + qcbpBallIndicator y η z + qcbpGraphIndicator A (WithLp.toLp 2 (x', z')) +
        (((⟪vx, x - x'⟫_ℝ + ⟪vz, z - z'⟫_ℝ) +
          (ρ / 2) * (‖x - x'‖ ^ 2 + ‖z - z'‖ ^ 2) : ℝ) : EReal) :=
  rfl

/-- Identification of `qcbpAugLagrangian` with `ADMM.admmAugLagrangian` on the grouped product
Hilbert space `WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m))`. -/
theorem qcbpAugLagrangian_eq_admmAugLagrangian (A : Matrix (Fin m) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (η ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin m))
    (x' : EuclideanSpace ℝ (Fin d)) (z' : EuclideanSpace ℝ (Fin m))
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m)) :
    qcbpAugLagrangian A y η ρ x z x' z' vx vz =
      ADMM.admmAugLagrangian
        (fun p : WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ↦
          qcbpL1Obj p.ofLp.1 + qcbpBallIndicator y η p.ofLp.2)
        (qcbpGraphIndicator A)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
        (WithLp.toLp 2 (x, z)) (WithLp.toLp 2 (x', z')) (WithLp.toLp 2 (vx, vz)) := by
  rw [qcbpAugLagrangian_def, ADMM.admmAugLagrangian_eq]
  have hinner : ⟪WithLp.toLp 2 (vx, vz),
      (ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 (x, z)) +
        (-ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 (x', z')) - 0⟫_ℝ =
      ⟪vx, x - x'⟫_ℝ + ⟪vz, z - z'⟫_ℝ := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg,
      WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
  have hnorm : ‖(ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 (x, z)) +
      (-ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 (x', z')) - 0‖ ^ 2 =
      ‖x - x'‖ ^ 2 + ‖z - z'‖ ^ 2 := by
    simp only [ContinuousLinearMap.id_apply, neg_apply, sub_zero, ← sub_eq_add_neg]
    simpa [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, z) - WithLp.toLp 2 (x', z'))
  rw [hinner, hnorm]

/-- Scaled dual variable `v / ρ` (`ρ⁻¹ • v`) for penalty parameter `ρ`. -/
def qcbpScaledDual {E : Type*} [AddCommMonoid E] [Module ℝ E] (ρ : ℝ) (v : E) : E :=
  ρ⁻¹ • v

/-- Definitional unfolding of `qcbpScaledDual`. -/
theorem qcbpScaledDual_def {E : Type*} [AddCommMonoid E] [Module ℝ E] (ρ : ℝ) (v : E) :
    qcbpScaledDual ρ v = ρ⁻¹ • v :=
  rfl

/-- Recovering the unscaled dual variable `v = ρ • qcbpScaledDual ρ v` when `ρ ≠ 0`. -/
@[simp]
theorem smul_qcbpScaledDual {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) (v : E) :
    ρ • qcbpScaledDual ρ v = v := by
  rw [qcbpScaledDual_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- Scaled dual variable of `ρ • u` equals `u` when `ρ ≠ 0`. -/
@[simp]
theorem qcbpScaledDual_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) (u : E) :
    qcbpScaledDual ρ (ρ • u) = u := by
  rw [qcbpScaledDual_def, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- Scaled dual update identity: for `ρ ≠ 0`, `ρ⁻¹ • (V + ρ • d) = ρ⁻¹ • V + d`. -/
theorem scaledDualUpdate_eq_inv_smul_admmDualUpdate {E : Type*} [AddCommGroup E] [Module ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) (V d : E) :
    qcbpScaledDual ρ (V + ρ • d) = qcbpScaledDual ρ V + d := by
  rw [qcbpScaledDual_def, qcbpScaledDual_def, smul_add, smul_smul, inv_mul_cancel₀ hρ, one_smul]

end SplittingAndLagrangian

/-! ### 2. Proximal Operators for `‖x‖₁` and the Closed-Ball Indicator -/

section ProximalOperators
variable {m d : ℕ}

/-- Completing-the-square identity in a real inner product space: for `ρ ≠ 0`,
`⟪v, u - u'⟫ + (ρ / 2) * ‖u - u'‖² = (ρ / 2) * ‖u - (u' - ρ⁻¹ • v)‖² - (1 / (2 * ρ)) * ‖v‖²`. -/
theorem inner_add_penalty_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : ℝ} (hρ : ρ ≠ 0) (v u u' : E) :
    ⟪v, u - u'⟫_ℝ + (ρ / 2) * ‖u - u'‖ ^ 2 =
      (ρ / 2) * ‖u - (u' - ρ⁻¹ • v)‖ ^ 2 - (1 / (2 * ρ)) * ‖v‖ ^ 2 := by
  have hdiff : u - (u' - ρ⁻¹ • v) = (u - u') + ρ⁻¹ • v := by abel
  rw [hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs ρ⁻¹, real_inner_comm v (u - u')]
  have h1 : (ρ / 2) * (2 * (ρ⁻¹ * ⟪v, u - u'⟫_ℝ)) = ⟪v, u - u'⟫_ℝ := by
    field_simp [hρ]
  have h2 : (ρ / 2) * ((ρ⁻¹) ^ 2 * ‖v‖ ^ 2) = (1 / (2 * ρ)) * ‖v‖ ^ 2 := by
    field_simp [hρ]
  linarith

/-- Closed-form `ℓ₁` proximal optimality: for `0 < ρ`, `xStar` minimizes
`x ↦ ‖x‖₁ + (ρ / 2) * ‖x - v‖²` over `EuclideanSpace ℝ (Fin d)` iff
`xStar = EuclideanSpace.softThreshold (1 / ρ) v`. -/
theorem isMinOn_l1_prox_iff_eq_softThreshold {ρ : ℝ} (hρ : 0 < ρ)
    (v xStar : EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun x ↦ EuclideanSpace.l1Norm x + (ρ / 2) * ‖x - v‖ ^ 2) Set.univ xStar ↔
      xStar = EuclideanSpace.softThreshold (1 / ρ) v := by
  rw [isMinOn_univ_iff]
  have hscale : ∀ x : EuclideanSpace ℝ (Fin d),
      EuclideanSpace.l1Norm x + (ρ / 2) * ‖x - v‖ ^ 2 =
        ρ * ((1 / 2) * ‖v - x‖ ^ 2 + (1 / ρ) * ∑ j : Fin d, |x.ofLp j|) := fun x ↦ by
    rw [← EuclideanSpace.l1Norm_def, norm_sub_rev v x]
    have h1 : ρ * ((1 / ρ) * EuclideanSpace.l1Norm x) = EuclideanSpace.l1Norm x := by
      field_simp [hρ.ne']
    linarith
  have hiff : (∀ x, EuclideanSpace.l1Norm xStar + (ρ / 2) * ‖xStar - v‖ ^ 2 ≤
      EuclideanSpace.l1Norm x + (ρ / 2) * ‖x - v‖ ^ 2) ↔
      (∀ x, (1 / 2) * ‖v - xStar‖ ^ 2 + (1 / ρ) * ∑ j : Fin d, |xStar.ofLp j| ≤
        (1 / 2) * ‖v - x‖ ^ 2 + (1 / ρ) * ∑ j : Fin d, |x.ofLp j|) := by
    refine forall_congr' fun x ↦ ?_
    rw [hscale xStar, hscale x, mul_le_mul_iff_right₀ hρ]
  rw [hiff]
  exact EuclideanSpace.proximal_le_forall_iff_eq_softThreshold (by positivity : (0 : ℝ) ≤ 1 / ρ) v
    xStar

/-- Upper branch of `EuclideanSpace.softThreshold (1 / ρ) v`: when `0 ≤ ρ` and `1 / ρ < v i`,
`(EuclideanSpace.softThreshold (1 / ρ) v) i = v i - 1 / ρ`. -/
theorem softThreshold_inv_apply_of_gt {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (hi : 1 / ρ < v i) :
    (EuclideanSpace.softThreshold (1 / ρ) v) i = v i - 1 / ρ := by
  rw [EuclideanSpace.softThreshold_apply]
  exact Real.softThreshold_of_ge (by positivity) hi.le

/-- Deadzone branch of `EuclideanSpace.softThreshold (1 / ρ) v`: when `|v i| ≤ 1 / ρ`,
`(EuclideanSpace.softThreshold (1 / ρ) v) i = 0`. -/
theorem softThreshold_inv_apply_of_abs_le (ρ : ℝ) (v : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (hi : |v i| ≤ 1 / ρ) :
    (EuclideanSpace.softThreshold (1 / ρ) v) i = 0 := by
  rw [EuclideanSpace.softThreshold_apply]
  exact Real.softThreshold_of_abs_le hi

/-- Lower branch of `EuclideanSpace.softThreshold (1 / ρ) v`: when `0 ≤ ρ` and `v i < -(1 / ρ)`,
`(EuclideanSpace.softThreshold (1 / ρ) v) i = v i + 1 / ρ`. -/
theorem softThreshold_inv_apply_of_lt {ρ : ℝ} (hρ : 0 ≤ ρ) (v : EuclideanSpace ℝ (Fin d))
    {i : Fin d} (hi : v i < -(1 / ρ)) :
    (EuclideanSpace.softThreshold (1 / ρ) v) i = v i + 1 / ρ := by
  rw [EuclideanSpace.softThreshold_apply]
  exact Real.softThreshold_of_le_neg (by positivity) hi.le

/-- Euclidean nearest-point projection onto the closed ball `Metric.closedBall y η` in
`EuclideanSpace ℝ (Fin m)`. -/
def qcbpBallProj (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  Metric.nearestPointProj (Metric.closedBall y η) v

/-- Definitional unfolding of `qcbpBallProj`. -/
theorem qcbpBallProj_def (y : EuclideanSpace ℝ (Fin m)) (η : ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    qcbpBallProj y η v = Metric.nearestPointProj (Metric.closedBall y η) v :=
  rfl

/-- For `0 ≤ η`, `qcbpBallProj y η v` always belongs to `Metric.closedBall y η`. -/
theorem qcbpBallProj_mem {η : ℝ} (hη : 0 ≤ η) (y v : EuclideanSpace ℝ (Fin m)) :
    qcbpBallProj y η v ∈ Metric.closedBall y η := by
  have hunp : v ∈ Metric.unpSet (Metric.closedBall y η) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, Metric.mem_closedBall_self hη⟩
      Metric.isClosed_closedBall (convex_closedBall y η)]
    exact Set.mem_univ v
  rw [qcbpBallProj_def]
  exact Metric.nearestPointProj_mem_of_mem_unpSet hunp

/-- Interior branch of `qcbpBallProj`: when `‖v - y‖ ≤ η`, `qcbpBallProj y η v = v`. -/
theorem qcbpBallProj_of_norm_sub_le {y v : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hv : ‖v - y‖ ≤ η) : qcbpBallProj y η v = v := by
  rw [qcbpBallProj_def]
  exact Metric.nearestPointProj_of_mem (by simpa [Metric.mem_closedBall, dist_eq_norm] using hv)

/-- Exterior radial scaling branch of `qcbpBallProj`: when `0 ≤ η` and `η < ‖v - y‖`,
`qcbpBallProj y η v = y + (η / ‖v - y‖) • (v - y)`. -/
theorem qcbpBallProj_of_lt_norm_sub {y v : EuclideanSpace ℝ (Fin m)} {η : ℝ}
    (hη : 0 ≤ η) (hv : η < ‖v - y‖) :
    qcbpBallProj y η v = y + (η / ‖v - y‖) • (v - y) := by
  have hne : v - y ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt hη hv)
  have hunp : v ∈ Metric.unpSet (Metric.closedBall y η) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, Metric.mem_closedBall_self hη⟩
      Metric.isClosed_closedBall (convex_closedBall y η)]
    exact Set.mem_univ v
  rw [qcbpBallProj_def]
  refine (Metric.eq_nearestPointProj_of_mem_unpSet hunp ?_).symm
  rw [Metric.mem_metricProjSet_iff_inner_le_zero (convex_closedBall y η)]
  refine ⟨add_div_norm_smul_mem_closedBall hη y hne, fun w hw ↦ ?_⟩
  have hw_dist : ‖w - y‖ ≤ η := by simpa [Metric.mem_closedBall, dist_eq_norm] using hw
  have hnorm_pos : 0 < ‖v - y‖ := lt_of_le_of_lt hη hv
  set c : ℝ := 1 - η / ‖v - y‖
  have hc_pos : 0 < c := sub_pos.mpr ((div_lt_one hnorm_pos).mpr hv)
  have hv_sub : v - (y + (η / ‖v - y‖) • (v - y)) = c • (v - y) := by
    simp only [c, sub_smul, one_smul]; abel
  have hw_sub : w - (y + (η / ‖v - y‖) • (v - y)) = (w - y) - (η / ‖v - y‖) • (v - y) := by abel
  rw [hv_sub, hw_sub, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, sq, ← mul_assoc, div_mul_cancel₀ _ hnorm_pos.ne']
  have hcs : ⟪v - y, w - y⟫_ℝ ≤ η * ‖v - y‖ := by
    rw [real_inner_comm]
    exact (real_inner_le_norm (w - y) (v - y)).trans
      (mul_le_mul_of_nonneg_right hw_dist hnorm_pos.le)
  exact mul_nonpos_of_nonneg_of_nonpos hc_pos.le (sub_nonpos.mpr hcs)

/-- Exact proximal optimality for the closed-ball indicator `qcbpBallIndicator y η`: when `0 ≤ η`
and `0 < ρ`, `zStar` minimizes `z ↦ qcbpBallIndicator y η z + (ρ / 2) * ‖z - v‖²` over
`EuclideanSpace ℝ (Fin m)` iff `zStar = qcbpBallProj y η v`. -/
theorem isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj {y : EuclideanSpace ℝ (Fin m)}
    {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ) (v zStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn
        (fun z ↦ qcbpBallIndicator y η z + (((ρ / 2) * ‖z - v‖ ^ 2 : ℝ) : EReal))
        Set.univ zStar ↔
      zStar = qcbpBallProj y η v := by
  have hunp : v ∈ Metric.unpSet (Metric.closedBall y η) := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨y, Metric.mem_closedBall_self hη⟩
      Metric.isClosed_closedBall (convex_closedBall y η)]
    exact Set.mem_univ v
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hz_mem : zStar ∈ Metric.closedBall y η := by
      by_contra hnot
      have hle := hmin y
      rw [qcbpBallIndicator_of_notMem hnot,
        qcbpBallIndicator_of_mem (Metric.mem_closedBall_self hη),
        EReal.top_add_coe, zero_add, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    have hproj : zStar ∈ Metric.metricProjSet (Metric.closedBall y η) v := by
      rw [Metric.mem_metricProjSet_iff_norm]
      refine ⟨hz_mem, fun w hw ↦ ?_⟩
      have hle := hmin w
      rw [qcbpBallIndicator_of_mem hz_mem, qcbpBallIndicator_of_mem hw, zero_add, zero_add,
        EReal.coe_le_coe_iff] at hle
      have hsq : ‖zStar - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by nlinarith
      rw [norm_sub_rev v zStar, norm_sub_rev v w]
      nlinarith [norm_nonneg (zStar - v), norm_nonneg (w - v)]
    rw [qcbpBallProj_def]
    exact Metric.eq_nearestPointProj_of_mem_unpSet hunp hproj
  · rintro rfl w
    have hz_mem : qcbpBallProj y η v ∈ Metric.closedBall y η := qcbpBallProj_mem hη y v
    by_cases hw : w ∈ Metric.closedBall y η
    · rw [qcbpBallIndicator_of_mem hz_mem, qcbpBallIndicator_of_mem hw, zero_add, zero_add,
        EReal.coe_le_coe_iff]
      have hproj := (Metric.mem_metricProjSet_iff_norm.mp
        (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp)).2 w hw
      rw [norm_sub_rev v (Metric.nearestPointProj (Metric.closedBall y η) v),
        norm_sub_rev v w, ← qcbpBallProj_def] at hproj
      have hsq : ‖qcbpBallProj y η v - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
        nlinarith [norm_nonneg (qcbpBallProj y η v - v), norm_nonneg (w - v)]
      nlinarith
    · rw [qcbpBallIndicator_of_notMem hw, EReal.top_add_coe]; exact le_top

/-- Counterexample in dimension `m = 1` (`y = 0`, `η = 2`, `v = 1`): since `‖v - y‖ = 1 ≤ 2`,
the true ball proximal projection `qcbpBallProj y η v` equals `v = 1`, whereas the unguarded
boundary formula `y + (η / ‖v - y‖) • (v - y)` evaluates to `2 ≠ 1`. -/
theorem erratum_proxBallIndicator_counterexample :
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let η : ℝ := 2
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    0 < η ∧ ‖v - y‖ ≤ η ∧ qcbpBallProj y η v = v ∧
      y + (η / ‖v - y‖) • (v - y) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) ∧
      qcbpBallProj y η v ≠ y + (η / ‖v - y‖) • (v - y) := by
  intro y η v
  have hv_norm : ‖v - y‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    norm_num
  have hproj : qcbpBallProj y η v = v :=
    qcbpBallProj_of_norm_sub_le (by rw [hv_norm]; norm_num [η])
  have hformula : y + (η / ‖v - y‖) • (v - y) = WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ)) := by
    ext i; fin_cases i
    simp only [y, η, v, PiLp.add_apply, PiLp.zero_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, hv_norm]
    norm_num
  refine ⟨by norm_num [η], by rw [hv_norm]; norm_num [η], hproj, hformula, fun heq ↦ ?_⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0)
    ((hproj.symm.trans heq).trans hformula)
  simp only [v] at h0
  norm_num at h0

end ProximalOperators

/-! ### 3. ADMM Primal and Graph-Projection Subproblem Equivalences -/

section SubproblemEquivalences
variable {m d : ℕ}

/-- Equivalence for the first ADMM subproblem (`X^{k+1}`): for `0 ≤ η`, `0 < ρ`, and
`(x', z') ∈ qcbpGraphSet A`, `(x₁, z₁)` minimizes `qcbpAugLagrangian A y η ρ · · x' z' vx vz`
over all `(x, z)` iff `x₁ = EuclideanSpace.softThreshold (1 / ρ) (x' - qcbpScaledDual ρ vx)` and
`z₁ = qcbpBallProj y η (z' - qcbpScaledDual ρ vz)`. -/
theorem isAdmmXMin_qcbp_iff {A : Matrix (Fin m) (Fin d) ℝ} {y : EuclideanSpace ℝ (Fin m)}
    {η ρ : ℝ} (hη : 0 ≤ η) (hρ : 0 < ρ)
    {x' : EuclideanSpace ℝ (Fin d)} {z' : EuclideanSpace ℝ (Fin m)}
    (hg : WithLp.toLp 2 (x', z') ∈ qcbpGraphSet A)
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m))
    (x₁ : EuclideanSpace ℝ (Fin d)) (z₁ : EuclideanSpace ℝ (Fin m)) :
    (∀ x z, qcbpAugLagrangian A y η ρ x₁ z₁ x' z' vx vz ≤
        qcbpAugLagrangian A y η ρ x z x' z' vx vz) ↔
      x₁ = EuclideanSpace.softThreshold (1 / ρ) (x' - qcbpScaledDual ρ vx) ∧
        z₁ = qcbpBallProj y η (z' - qcbpScaledDual ρ vz) := by
  have hsplit : ∀ x z, qcbpAugLagrangian A y η ρ x z x' z' vx vz =
      (((EuclideanSpace.l1Norm x + (ρ / 2) * ‖x - (x' - qcbpScaledDual ρ vx)‖ ^ 2 -
          (1 / (2 * ρ)) * ‖vx‖ ^ 2 : ℝ) : EReal)) +
        (qcbpBallIndicator y η z +
          (((ρ / 2) * ‖z - (z' - qcbpScaledDual ρ vz)‖ ^ 2 -
            (1 / (2 * ρ)) * ‖vz‖ ^ 2 : ℝ) : EReal)) := fun x z ↦ by
    rw [qcbpAugLagrangian_def, qcbpGraphIndicator_of_mem hg, add_zero, qcbpL1Obj_def,
      qcbpScaledDual_def, qcbpScaledDual_def]
    have hx := inner_add_penalty_sq_eq hρ.ne' vx x x'
    have hz := inner_add_penalty_sq_eq hρ.ne' vz z z'
    by_cases hmem : z ∈ Metric.closedBall y η
    · rw [qcbpBallIndicator_of_mem hmem, add_zero, zero_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_eq_coe_iff]
      linarith
    · rw [qcbpBallIndicator_of_notMem hmem, EReal.top_add_coe,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe, EReal.coe_add_top]
  rw [← isMinOn_l1_prox_iff_eq_softThreshold hρ,
    ← isMinOn_ballIndicator_prox_iff_eq_qcbpBallProj hη hρ, isMinOn_univ_iff, isMinOn_univ_iff]
  constructor
  · intro hmin
    have hz₁_mem : z₁ ∈ Metric.closedBall y η := by
      by_contra hnot
      have hle := hmin x₁ y
      rw [hsplit x₁ y, hsplit x₁ z₁, qcbpBallIndicator_of_notMem hnot,
        qcbpBallIndicator_of_mem (Metric.mem_closedBall_self hη),
        EReal.top_add_coe, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨fun x ↦ ?_, fun z ↦ ?_⟩
    · have hle := hmin x z₁
      rw [hsplit x₁ z₁, hsplit x z₁, qcbpBallIndicator_of_mem hz₁_mem, zero_add,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
      linarith
    · by_cases hz : z ∈ Metric.closedBall y η
      · have hle := hmin x₁ z
        rw [hsplit x₁ z₁, hsplit x₁ z, qcbpBallIndicator_of_mem hz₁_mem,
          qcbpBallIndicator_of_mem hz, zero_add, zero_add, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at hle
        rw [qcbpBallIndicator_of_mem hz₁_mem, qcbpBallIndicator_of_mem hz, zero_add, zero_add,
          EReal.coe_le_coe_iff]
        linarith
      · rw [qcbpBallIndicator_of_notMem hz, EReal.top_add_coe]; exact le_top
  · rintro ⟨hx_min, hz_min⟩ x z
    rw [hsplit x₁ z₁, hsplit x z]
    have hx_le : ((EuclideanSpace.l1Norm x₁ +
        (ρ / 2) * ‖x₁ - (x' - qcbpScaledDual ρ vx)‖ ^ 2 -
          (1 / (2 * ρ)) * ‖vx‖ ^ 2 : ℝ) : EReal) ≤
        ((EuclideanSpace.l1Norm x +
          (ρ / 2) * ‖x - (x' - qcbpScaledDual ρ vx)‖ ^ 2 -
            (1 / (2 * ρ)) * ‖vx‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]; linarith [hx_min x]
    have hz_le : qcbpBallIndicator y η z₁ +
        (((ρ / 2) * ‖z₁ - (z' - qcbpScaledDual ρ vz)‖ ^ 2 -
          (1 / (2 * ρ)) * ‖vz‖ ^ 2 : ℝ) : EReal) ≤
        qcbpBallIndicator y η z +
          (((ρ / 2) * ‖z - (z' - qcbpScaledDual ρ vz)‖ ^ 2 -
            (1 / (2 * ρ)) * ‖vz‖ ^ 2 : ℝ) : EReal) := by
      have hz0 := hz_min z
      by_cases hz₁ : z₁ ∈ Metric.closedBall y η
      · by_cases hz : z ∈ Metric.closedBall y η
        · rw [qcbpBallIndicator_of_mem hz₁, qcbpBallIndicator_of_mem hz, zero_add, zero_add,
            EReal.coe_le_coe_iff] at hz0 ⊢
          linarith
        · rw [qcbpBallIndicator_of_notMem hz, EReal.top_add_coe]; exact le_top
      · have hy := hz_min y
        rw [qcbpBallIndicator_of_notMem hz₁,
          qcbpBallIndicator_of_mem (Metric.mem_closedBall_self hη),
          EReal.top_add_coe, zero_add, top_le_iff] at hy
        exact absurd hy (EReal.coe_ne_top _)
    exact add_le_add hx_le hz_le

/-- Equivalence for the second ADMM subproblem (`{X'}^{k+1}`): for `0 < ρ`, `(x'₁, z'₁)`
minimizes the augmented Lagrangian in `X'` (via `ADMM.IsAdmmZMin`) iff
`WithLp.toLp 2 (x'₁, z'₁) = qcbpGraphProj A (WithLp.toLp 2 (x₁ + qcbpScaledDual ρ vx,
z₁ + qcbpScaledDual ρ vz))`. -/
theorem isAdmmZMin_qcbp_iff_eq_qcbpGraphProj (A : Matrix (Fin m) (Fin d) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (z₁ : EuclideanSpace ℝ (Fin m))
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m))
    (x'₁ : EuclideanSpace ℝ (Fin d)) (z'₁ : EuclideanSpace ℝ (Fin m)) :
    ADMM.IsAdmmZMin (qcbpGraphIndicator A)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
        (WithLp.toLp 2 (x₁, z₁)) (WithLp.toLp 2 (vx, vz)) (WithLp.toLp 2 (x'₁, z'₁)) ↔
      WithLp.toLp 2 (x'₁, z'₁) =
        qcbpGraphProj A
          (WithLp.toLp 2 (x₁ + qcbpScaledDual ρ vx, z₁ + qcbpScaledDual ρ vz)) := by
  rw [qcbpGraphIndicator_def,
    ADMM.isAdmmZMin_charIndicator_iff_nearestPointProj (nonempty_qcbpGraphSet A)
      (isClosed_qcbpGraphSet A) (convex_qcbpGraphSet A) hρ]
  rw [qcbpGraphProj_def]
  have harg : (ContinuousLinearMap.id ℝ _) (WithLp.toLp 2 (x₁, z₁)) +
      ρ⁻¹ • WithLp.toLp 2 (vx, vz) =
      WithLp.toLp 2 (x₁ + qcbpScaledDual ρ vx, z₁ + qcbpScaledDual ρ vz) := by
    apply WithLp.ofLp_injective 2
    ext i <;> simp [qcbpScaledDual_def]
  rw [harg]

/-- Analytic Elimination Form 1 characterization of the second ADMM subproblem (`{X'}^{k+1}`):
for `0 < ρ`, `ADMM.IsAdmmZMin` holds at `(x'₁, z'₁)` iff
`(x'₁, z'₁) = elimForm1 A (x₁ + qcbpScaledDual ρ vx) (z₁ + qcbpScaledDual ρ vz)`. -/
theorem isAdmmZMin_qcbp_iff_eq_elimForm1 (A : Matrix (Fin m) (Fin d) ℝ)
    {ρ : ℝ} (hρ : 0 < ρ)
    (x₁ : EuclideanSpace ℝ (Fin d)) (z₁ : EuclideanSpace ℝ (Fin m))
    (vx : EuclideanSpace ℝ (Fin d)) (vz : EuclideanSpace ℝ (Fin m))
    (x'₁ : EuclideanSpace ℝ (Fin d)) (z'₁ : EuclideanSpace ℝ (Fin m)) :
    ADMM.IsAdmmZMin (qcbpGraphIndicator A)
        (ContinuousLinearMap.id ℝ _) (-ContinuousLinearMap.id ℝ _) 0 ρ
        (WithLp.toLp 2 (x₁, z₁)) (WithLp.toLp 2 (vx, vz)) (WithLp.toLp 2 (x'₁, z'₁)) ↔
      (x'₁, z'₁) = elimForm1 A (x₁ + qcbpScaledDual ρ vx) (z₁ + qcbpScaledDual ρ vz) := by
  rw [isAdmmZMin_qcbp_iff_eq_qcbpGraphProj A hρ, ← toLp_elimForm1_eq_qcbpGraphProj,
    (WithLp.toLp_injective 2).eq_iff]

end SubproblemEquivalences

end Papers.arxiv_2104_02475

end
