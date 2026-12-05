module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, Mark Rudelson, "When a
   system of real quadratic equations has a solution", arXiv:2106.08119,
   https://arxiv.org/abs/2106.08119, DOI: https://doi.org/10.1016/j.aim.2022.108391. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08119.FourierCriterion

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Homogeneous Fourier Solvability Criterion and Automatic Dimension Bound

This module proves the automatic dimension lower bound `2 * m < n` under integrability of
`‖detInvSqrt (matrixCombo Q t)‖` for `1 ≤ m`, the homogeneous Fourier-analytic solvability
criterion, and domain-authentic `Fin 3` witnesses under standard Lean axioms for Alexander Barvinok
and Mark Rudelson, *When a system of real quadratic equations has a solution*, `arXiv:2106.08119v2`
(`main.tex`).

## Main declarations

1. **Automatic dimension bound and homogeneous Fourier solvability criterion**:
   `Papers.arxiv_2106_08119.two_mul_lt_of_integrable_norm_detInvSqrt`,
   `Papers.arxiv_2106_08119.hasNonzeroQuadSolution_of_fourier_integral_ne_zero`,
   `Papers.arxiv_2106_08119.exists_ne_zero_half_quadEval_eq_zero_of_fourier_integral_ne_zero`.
2. **Domain-authentic `Fin 3` non-vacuity and sharpness witnesses**:
   `Papers.arxiv_2106_08119.exists_fourier_criterion_witness_fin_three`,
   `Papers.arxiv_2106_08119.not_integrable_norm_detInvSqrt_diag_one_neg_one_zero`.

## Implementation notes

Because $q_i(u)$ is homogeneous of degree $2$, $\sum_{i=1}^m q_i(\tau u)^2 = \tau^4 \sum_{i=1}^m
q_i(u)^2$ scales quartically in radius, so rescaling $x = \sigma^{-1/2} y$ gives decay rate
$\sigma^{m - n/2}$. When $m = 0$, $0 < n$ yields a nonzero solution directly; when $m \ge 1$,
absolute integrability of $\det^{-1/2}(I - i \sum_{j=1}^m t_j Q_j)$ on $\mathbb{R}^m$ implies
$2 m < n$ (`two_mul_lt_of_integrable_norm_detInvSqrt`), ensuring $m - n / 2 \le -1 / 2 < 0$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.08119v2`):
- `` & `` (``, ``, ``):
  `two_mul_lt_of_integrable_norm_detInvSqrt`,
  `hasNonzeroQuadSolution_of_fourier_integral_ne_zero`,
  `exists_ne_zero_half_quadEval_eq_zero_of_fourier_integral_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_08119

open Filter Matrix MeasureTheory
open scoped InnerProductSpace Topology

/-! ### 1. Automatic dimension bound and homogeneous Fourier solvability criterion -/

section Homogeneous

private lemma not_integrable_of_inv_pow_le {m : ℕ} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    {a : ℝ} (ha : 0 < a) (hge : ∀ t, 1 ≤ ‖t‖ → a * (‖t‖ ^ m)⁻¹ ≤ f t) :
    ¬ Integrable f volume := by
  open scoped Pointwise in
  intro hInt
  let A : Set (EuclideanSpace ℝ (Fin m)) := (Metric.ball 0 1)ᶜ
  let B : Set (EuclideanSpace ℝ (Fin m)) := (Metric.ball 0 2)ᶜ
  let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball 0 2 \ Metric.ball 0 1
  let g (t : EuclideanSpace ℝ (Fin m)) : ℝ := (‖t‖ ^ m)⁻¹
  have hg_cont : ContinuousOn g A :=
    ContinuousOn.inv₀ (continuous_norm.pow m).continuousOn fun t ht ↦ by
      have h1 : 1 ≤ ‖t‖ := by simpa [A, Metric.mem_ball] using ht
      exact pow_ne_zero m (by linarith)
  have hg_int : IntegrableOn g A volume :=
    (hInt.integrableOn.const_mul a⁻¹).mono'
      (hg_cont.aestronglyMeasurable measurableSet_ball.compl) <|
      (ae_restrict_iff' measurableSet_ball.compl).mpr <| Eventually.of_forall fun t ht ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (le_inv_mul_iff₀ ha).mpr (hge t (by simpa [A, Metric.mem_ball] using ht))
  have h2A : (2 : ℝ) • A = B := by
    ext t; rw [Set.mem_smul_set_iff_inv_smul_mem₀ two_ne_zero]
    simp only [A, B, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    constructor <;> intro h <;> linarith
  have hsmul := Measure.setIntegral_comp_smul_of_pos (volume : Measure (EuclideanSpace ℝ (Fin m)))
    g A zero_lt_two
  rw [finrank_euclideanSpace_fin, h2A, smul_eq_mul, show (fun t ↦ g ((2 : ℝ) • t)) =
    fun t ↦ ((2 : ℝ) ^ m)⁻¹ * g t from funext fun t ↦ by
      dsimp [g]; rw [norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow, mul_inv],
    integral_const_mul] at hsmul
  have hAB : ∫ t in A, g t = ∫ t in B, g t :=
    mul_left_cancel₀ (inv_ne_zero (pow_ne_zero m two_ne_zero)) hsmul
  have hSB_union : S ∪ B = A := by
    ext t; simp only [S, B, A, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_ball,
      dist_zero_right, not_lt]
    exact ⟨fun h ↦ h.elim And.right fun h2 ↦ by linarith,
      fun h1 ↦ (lt_or_ge ‖t‖ 2).imp (fun hlt ↦ ⟨hlt, h1⟩) id⟩
  have hS_int : IntegrableOn g S volume :=
    hg_int.mono_set (by rw [← hSB_union]; exact Set.subset_union_left)
  have hSB_disj : Disjoint S B := Set.disjoint_left.mpr fun _ htS htB ↦ htB htS.1
  have hu := setIntegral_union hSB_disj measurableSet_ball.compl hS_int
    (hg_int.mono_set (by rw [← hSB_union]; exact Set.subset_union_right))
  rw [hSB_union, hAB] at hu
  have hS_fin : volume S ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top).ne
  have h2ball : (2 : ℝ) • Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 = Metric.ball 0 2 := by
    rw [_root_.smul_ball two_ne_zero, smul_zero, Real.norm_of_nonneg zero_le_two, mul_one]
  have hv_pos : 0 < volume.real S := by
    dsimp only [S]
    have hsub := Metric.ball_subset_ball (x := (0 : EuclideanSpace ℝ (Fin m))) one_le_two
    rw [measureReal_def, measure_sdiff hsub measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, ENNReal.toReal_sub_of_le (measure_mono hsub) measure_ball_lt_top.ne,
      ← h2ball, Measure.addHaar_smul_of_nonneg volume zero_le_two, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have hb1 : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
    have h2m : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two hm
    nlinarith
  have h1 := setIntegral_mono_on (integrableOn_const (C := ((2 : ℝ) ^ m)⁻¹) (hs := hS_fin)) hS_int
    (measurableSet_ball.diff measurableSet_ball) fun t ht ↦ by
      have hlt2 : ‖t‖ < 2 := by simpa [Metric.mem_ball] using ht.1
      have hge1 : 1 ≤ ‖t‖ := by simpa [Metric.mem_ball] using ht.2
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlt2.le m)
  rw [setIntegral_const, smul_eq_mul] at h1
  linarith [show 0 < volume.real S * ((2 : ℝ) ^ m)⁻¹ by positivity]

/-- For `1 ≤ m` and any `m`-tuple `Q` of symmetric `n × n` real matrices, integrability of
`t ↦ ‖detInvSqrt (matrixCombo Q t)‖` on `EuclideanSpace ℝ (Fin m)` forces `2 * m < n`. -/
theorem two_mul_lt_of_integrable_norm_detInvSqrt {m n : ℕ} (hm : 1 ≤ m)
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume) :
    2 * m < n := by
  open scoped Matrix.Norms.L2Operator in
  by_contra! hn
  let M : ℝ := 1 + ∑ i : Fin m, ‖Q i‖
  have hM_pos : 0 < M :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcoord (t : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |t i| ≤ ‖t‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
      (f := fun j : Fin m ↦ (t j) ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hop_le (t : EuclideanSpace ℝ (Fin m)) : ‖matrixCombo Q t‖ ≤ M * ‖t‖ := by
    rw [matrixCombo_def]
    calc ‖∑ i : Fin m, t i • Q i‖ ≤ ∑ i, ‖t i • Q i‖ := norm_sum_le _ _
      _ = ∑ i, |t i| * ‖Q i‖ := Finset.sum_congr rfl fun _ _ ↦ by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, ‖t‖ * ‖Q i‖ :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hcoord t i) (norm_nonneg _)
      _ = ‖t‖ * ∑ i, ‖Q i‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ‖t‖ := by dsimp [M]; nlinarith [norm_nonneg t]
  refine not_integrable_of_inv_pow_le hm
    (by positivity : 0 < (1 + M ^ 2) ^ (-(m : ℝ) / 2)) (fun t ht1 ↦ ?_) hInt
  let H := isHermitian_matrixCombo hQ t
  have heig_le (j : Fin n) : (H.eigenvalues j) ^ 2 ≤ M ^ 2 * ‖t‖ ^ 2 := by
    have hv_norm : ‖H.eigenvectorBasis j‖ = 1 := H.eigenvectorBasis.orthonormal.1 j
    have hmul := (matrixCombo Q t).l2_opNorm_mulVec (H.eigenvectorBasis j)
    have hv_eq : (EuclideanSpace.equiv (Fin n) ℝ).symm
        ((matrixCombo Q t) *ᵥ (H.eigenvectorBasis j).ofLp) =
        H.eigenvalues j • H.eigenvectorBasis j := by
      apply WithLp.ofLp_injective 2; simpa using H.mulVec_eigenvectorBasis j
    rw [hv_eq, norm_smul, Real.norm_eq_abs] at hmul
    exact (sq_abs _).symm.trans_le (((sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr
      (by nlinarith [hop_le t])).trans_eq (mul_pow M ‖t‖ 2))
  have hprod : ∏ _j : Fin n, (1 + M ^ 2 * ‖t‖ ^ 2) ^ (-(1 / 4 : ℝ)) ≤
      ∏ j : Fin n, (1 + H.eigenvalues j ^ 2) ^ (-(1 / 4 : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [heig_le j]) (by norm_num)
  rw [Finset.prod_const, Finset.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)] at hprod
  have hdet_ge : (1 + M ^ 2 * ‖t‖ ^ 2) ^ (-(n : ℝ) / 4) ≤ ‖detInvSqrt (matrixCombo Q t)‖ := by
    rw [norm_detInvSqrt_of_isHermitian H]; exact (le_of_eq (by congr 1; ring)).trans hprod
  have h1 : (1 + M ^ 2 * ‖t‖ ^ 2) ^ (-(m : ℝ) / 2) ≤ (1 + M ^ 2 * ‖t‖ ^ 2) ^ (-(n : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖t‖)])
      (by have : (n : ℝ) ≤ 2 * (m : ℝ) := mod_cast hn; linarith)
  have h2 : ((1 + M ^ 2) * ‖t‖ ^ 2) ^ (-(m : ℝ) / 2) ≤ (1 + M ^ 2 * ‖t‖ ^ 2) ^ (-(m : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith)
      (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have h3 : ((1 + M ^ 2) * ‖t‖ ^ 2) ^ (-(m : ℝ) / 2) =
      (1 + M ^ 2) ^ (-(m : ℝ) / 2) * (‖t‖ ^ m)⁻¹ := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ‖t‖ 2,
      ← Real.rpow_mul (by positivity)]
    congr 1; rw [show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast]
  exact (h3.symm.trans_le (h2.trans h1)).trans hdet_ge

private lemma integrable_exp_neg_mul_norm_pow_four {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖y‖ ^ 4)) volume := by
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-c * ‖y‖ ^ 4) := by fun_prop
  refine ((integrable_exp_neg_mul_norm_sq hc).const_mul (Real.exp c)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖y‖ ^ 2 - 1)])

/-- Homogeneous Fourier solvability criterion: if `Q` is an `m`-tuple of symmetric `n × n` real
matrices with `m < n`, `t ↦ ‖detInvSqrt (matrixCombo Q t)‖` is integrable on
`EuclideanSpace ℝ (Fin m)`, and
$$\int_{\mathbb{R}^m} \det^{-1/2}\left(I - i \sum_{j=1}^m t_j Q_j\right) dt \ne 0,$$
then `HasNonzeroQuadSolution Q` holds (`∃ x ≠ 0, ∀ i, quadEval (Q i) x = 0`). -/
theorem hasNonzeroQuadSolution_of_fourier_integral_ne_zero {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (hmn : m < n)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    (hNe : ∫ t : EuclideanSpace ℝ (Fin m), detInvSqrt (matrixCombo Q t) ≠ 0) :
    HasNonzeroQuadSolution Q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hmn⟩ (1 : ℝ)
    exact hasNonzeroQuadSolution_iff.mpr ⟨e₀, fun h0 ↦ by
      have h1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
      simp [h0] at h1, fun i ↦ i.elim0⟩
  · have h2mn : 2 * m < n := two_mul_lt_of_integrable_norm_detInvSqrt hm_pos hQ hInt
    by_contra hNoSol
    let Φ₀ (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i, (quadEval (Q i) x / 2) ^ 2
    have hΦ₀_cont : Continuous Φ₀ := by
      have hqc := fun i ↦ continuous_quadEval (Q i)
      dsimp only [Φ₀]; fun_prop
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn
        ⟨e₀, by simp [e₀, PiLp.norm_single]⟩ hΦ₀_cont.continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      have h1 : ‖u₀‖ = 1 := by simpa using hu₀_mem
      simp [h0] at h1
    let δ : ℝ := Φ₀ u₀
    have hδ_pos : 0 < δ := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦
        hNoSol (hasNonzeroQuadSolution_iff.mpr ⟨u₀, hu₀_ne, fun i ↦ ?_⟩)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h0.symm i
        (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
    have hΦ₀_ge (x : EuclideanSpace ℝ (Fin n)) : δ * ‖x‖ ^ 4 ≤ Φ₀ x := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Φ₀]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
        have hδu : δ ≤ Φ₀ u := hu₀_min (by simp [u, norm_smul, inv_mul_cancel₀ hx_pos.ne'])
        have hhom : Φ₀ x = ‖x‖ ^ 4 * Φ₀ u := by
          dsimp only [Φ₀]; conv_lhs => rw [show x = ‖x‖ • u by
            simp [u, smul_smul, mul_inv_cancel₀ hx_pos.ne']]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [quadEval_smul_right]; ring
        rw [hhom]; exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hδu (by positivity))
    let I₄ : ℝ := ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-(δ / 2) * ‖y‖ ^ 4)
    have hLHS_le (k : ℕ) : ((k : ℝ) + 1) ^ m * quadPenaltyIntegral Q 0 ((k : ℝ) + 1) ≤
        (Real.sqrt ((k : ℝ) + 1))⁻¹ * I₄ := by
      let σk : ℝ := (k : ℝ) + 1
      have hσk1 : 1 ≤ σk := by dsimp [σk]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hσk_pos : 0 < σk := by positivity
      let sk : ℝ := Real.sqrt σk
      have hsk1 : 1 ≤ sk := Real.one_le_sqrt.mpr hσk1
      have hsk_pos : 0 < sk := by positivity
      have hsk_sq : sk ^ 2 = σk := Real.sq_sqrt hσk_pos.le
      let g (x : EuclideanSpace ℝ (Fin n)) : ℝ := Real.exp (-(δ / 2) * σk ^ 2 * ‖x‖ ^ 4)
      have hg_int : Integrable g volume := by
        rw [show g = fun x ↦ Real.exp (-((δ / 2) * σk ^ 2) * ‖x‖ ^ 4) from
          funext fun _ ↦ congrArg Real.exp (by ring)]
        exact integrable_exp_neg_mul_norm_pow_four (by positivity)
      have hf_int := gaussian_quad_penalty_integrable Q 0 σk (by norm_num : (0 : ℝ) < 2)
      have hint_le : quadPenaltyIntegral Q 0 σk ≤ ∫ x, g x := by
        rw [quadPenaltyIntegral_def]
        refine integral_mono hf_int hg_int fun x ↦ ?_
        have hΦ := hΦ₀_ge x
        have h1 : Real.exp (-(σk ^ 2 / 2) *
            ∑ i, (quadEval (Q i) x / 2 - (0 : Fin m → ℝ) i) ^ 2) ≤ g x := by
          simp only [Pi.zero_apply, sub_zero]
          exact Real.exp_le_exp.mpr (by dsimp [Φ₀] at hΦ; nlinarith)
        have h2 : Real.exp (-‖x‖ ^ 2 / 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [sq_nonneg ‖x‖])
        nlinarith [Real.exp_pos (-(σk ^ 2 / 2) *
          ∑ i, (quadEval (Q i) x / 2 - (0 : Fin m → ℝ) i) ^ 2)]
      have hsmul := Measure.integral_comp_inv_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin n))) g hsk_pos.le
      rw [finrank_euclideanSpace_fin, smul_eq_mul, show (fun y ↦ g (sk⁻¹ • y)) =
        fun y ↦ Real.exp (-(δ / 2) * ‖y‖ ^ 4) from funext fun y ↦ by
        dsimp only [g]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsk_pos.le), mul_pow, inv_pow,
          show sk ^ 4 = (sk ^ 2) ^ 2 by ring, hsk_sq]
        congr 1; field_simp [hσk_pos.ne']] at hsmul
      have hg_eq : ∫ x, g x = (sk ^ n)⁻¹ * I₄ := by
        dsimp only [I₄]
        rw [hsmul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hsk_pos.ne'), one_mul]
      have hscale_le : σk ^ m * (sk ^ n)⁻¹ ≤ sk⁻¹ := by
        rw [← hsk_sq, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (by positivity) hsk_pos]
        simpa [pow_succ] using pow_le_pow_right₀ hsk1 h2mn
      calc σk ^ m * quadPenaltyIntegral Q 0 σk
        _ ≤ σk ^ m * ∫ x, g x := mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (σk ^ m * (sk ^ n)⁻¹) * I₄ := by rw [hg_eq, mul_assoc]
        _ ≤ sk⁻¹ * I₄ :=
            mul_le_mul_of_nonneg_right hscale_le (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    refine not_tendsto_zero_scaled_penalty hQ 0 hInt (by simpa using hNe)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun k ↦ mul_nonneg (by positivity)
          (by rw [quadPenaltyIntegral_def]; exact integral_nonneg fun _ ↦ by positivity)) hLHS_le)
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).mul_const I₄

/-- Homogeneous Fourier solvability criterion in `1 / 2`-scaled form
(`∀ i, quadEval (Q i) x / 2 = 0` for some `x ≠ 0`). -/
theorem exists_ne_zero_half_quadEval_eq_zero_of_fourier_integral_ne_zero {m n : ℕ}
    {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} (hQ : ∀ i, (Q i).IsSymm) (hmn : m < n)
    (hInt : Integrable
      (fun t : EuclideanSpace ℝ (Fin m) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume)
    (hNe : ∫ t : EuclideanSpace ℝ (Fin m), detInvSqrt (matrixCombo Q t) ≠ 0) :
    ∃ x : EuclideanSpace ℝ (Fin n), x ≠ 0 ∧ ∀ i, quadEval (Q i) x / 2 = 0 := by
  obtain ⟨x, hx0, hx⟩ := hasNonzeroQuadSolution_iff.mp
    (hasNonzeroQuadSolution_of_fourier_integral_ne_zero hQ hmn hInt hNe)
  exact ⟨x, hx0, fun i ↦ by simp [hx i]⟩

end Homogeneous

/-! ### 2. Domain-authentic `Fin 3` non-vacuity and sharpness witnesses -/

section Witnesses

private lemma eig_smul_diagonal {n : ℕ} (d : Fin n → ℝ) (τ : ℝ) (j : Fin n) :
    (τ • diagonal d).toEuclideanLin (EuclideanSpace.basisFun (Fin n) ℝ j) =
      (τ * d j) • EuclideanSpace.basisFun (Fin n) ℝ j := by
  apply WithLp.ofLp_injective 2; ext k
  simp only [toLpLin_apply, smul_mulVec, mulVec_diagonal, EuclideanSpace.basisFun_apply,
    WithLp.ofLp_smul, Pi.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hjk : k = j <;> simp [hjk]

private lemma detInvSqrt_smul_diagonal {n : ℕ} (d : Fin n → ℝ) (τ : ℝ) :
    detInvSqrt (τ • diagonal d) =
      ∏ j : Fin n, ((1 : ℂ) - Complex.I * ((τ * d j : ℝ) : ℂ)) ^ (-(1 / 2 : ℂ)) :=
  detInvSqrt_eq_prod_of_eigenvectors ((isSymm_diagonal d).smul τ)
    (EuclideanSpace.basisFun (Fin n) ℝ) (fun j ↦ τ * d j) (eig_smul_diagonal d τ)

private lemma norm_detInvSqrt_smul_diagonal {n : ℕ} (d : Fin n → ℝ) (τ : ℝ) :
    ‖detInvSqrt (τ • diagonal d)‖ = ∏ j : Fin n, (1 + (τ * d j) ^ 2) ^ (-(1 / 4 : ℝ)) :=
  norm_detInvSqrt_eq_prod_of_eigenvectors ((isSymm_diagonal d).smul τ)
    (EuclideanSpace.basisFun (Fin n) ℝ) (fun j ↦ τ * d j) (eig_smul_diagonal d τ)

/-- Concrete `m = 1, n = 3` symmetric traceless witness `Q₀ = fun _ ↦ diagonal ![1, 1, -2]` on
`EuclideanSpace ℝ (Fin 3)` simultaneously satisfying all hypotheses and conclusions of both
`hasQuadSolution_of_fourier_integral_ne_zero` (at `β = 0`) and
`hasNonzeroQuadSolution_of_fourier_integral_ne_zero`. -/
theorem exists_fourier_criterion_witness_fin_three :
    ∃ Q : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ,
      (∀ i, (Q i).IsSymm) ∧
      (∀ i, (Q i).trace = 0) ∧
      Integrable (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖detInvSqrt (matrixCombo Q t)‖) volume ∧
      ∫ t : EuclideanSpace ℝ (Fin 1), detInvSqrt (matrixCombo Q t) ≠ 0 ∧
      HasQuadSolution Q 0 ∧
      HasNonzeroQuadSolution Q := by
  let d : Fin 3 → ℝ := ![1, 1, -2]
  let Q : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ diagonal d
  have hQ : ∀ i, (Q i).IsSymm := fun _ ↦ isSymm_diagonal d
  have htr : ∀ i, (Q i).trace = 0 := fun _ ↦ by
    simp [Q, d, Matrix.trace, Fin.sum_univ_three]; norm_num
  have hcombo (t : EuclideanSpace ℝ (Fin 1)) : matrixCombo Q t = t 0 • diagonal d := by
    simp [matrixCombo_def, Q]
  have hInt : Integrable (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖detInvSqrt (matrixCombo Q t)‖)
      volume := by
    refine (integrable_rpow_neg_one_add_norm_sq
      (by rw [finrank_euclideanSpace_fin]; norm_num :
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) < 3 / 2)).mono'
      (continuous_detInvSqrt_matrixCombo hQ).norm.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, hcombo t, norm_detInvSqrt_smul_diagonal, Fin.prod_univ_three]
    simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_one]
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by nlinarith : 1 + (t 0) ^ 2 ≤ 1 + (t 0 * -2) ^ 2) (by norm_num)) (by positivity)).trans_eq
      ?_
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; norm_num
  have hre_pos (t : EuclideanSpace ℝ (Fin 1)) : 0 < (detInvSqrt (matrixCombo Q t)).re := by
    let τ : ℝ := t 0
    let z₁ : ℂ := (1 : ℂ) - Complex.I * (τ : ℂ)
    let z₂ : ℂ := (1 : ℂ) - Complex.I * ((-2 * τ : ℝ) : ℂ)
    have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by simpa [z₁] using congrArg Complex.re h0
    have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by simpa [z₂] using congrArg Complex.re h0
    let u : ℂ := z₂ ^ (-(1 / 2 : ℂ))
    have hprod_eq : detInvSqrt (matrixCombo Q t) = z₁⁻¹ * u := by
      rw [hcombo t, detInvSqrt_smul_diagonal, Fin.prod_univ_three]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_one, show t 0 * -2 = -2 * τ by ring]
      change (z₁ ^ (-(1 / 2 : ℂ)) * z₁ ^ (-(1 / 2 : ℂ))) * u = z₁⁻¹ * u
      rw [← Complex.cpow_add _ _ hz₁_ne, show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring,
        Complex.cpow_neg_one]
    have hu_sq : u * u = z₂⁻¹ := by
      dsimp only [u]; rw [← Complex.cpow_add _ _ hz₂_ne,
        show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by ring, Complex.cpow_neg_one]
    have hu_re : 0 < u.re := by
      dsimp only [u]; rw [Complex.cpow_def_of_ne_zero hz₂_ne, Complex.exp_re]
      refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
      have hz₂_re : 0 < z₂.re := by simp [z₂]
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hz₂_re))
      rw [show (Complex.log z₂ * (-(1 / 2 : ℂ))).im = -(1 / 2) * z₂.arg by
        simp [Complex.mul_im, Complex.log_im]; ring]
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hz₁_mk : z₁ = ⟨1, -τ⟩ := by apply Complex.ext <;> simp [z₁]
    have hz₂_mk : z₂ = ⟨1, 2 * τ⟩ := by apply Complex.ext <;> simp [z₂]
    have hu_im : (1 + 4 * τ ^ 2) * (2 * u.re * u.im) = -2 * τ := by
      have him := congrArg Complex.im hu_sq
      rw [Complex.mul_im, Complex.inv_im, hz₂_mk, Complex.normSq_mk,
        show (1 : ℝ) * 1 + 2 * τ * (2 * τ) = 1 + 4 * τ ^ 2 by ring,
        show u.re * u.im + u.im * u.re = 2 * u.re * u.im by ring] at him
      rw [him]; field_simp [show (1 + 4 * τ ^ 2 : ℝ) ≠ 0 by positivity]
    rw [hprod_eq, Complex.mul_re, Complex.inv_re, Complex.inv_im, hz₁_mk, Complex.normSq_mk]
    dsimp only
    have hnum : 0 < u.re - τ * u.im := by
      have hkey : 2 * (1 + 4 * τ ^ 2) * u.re * (u.re - τ * u.im) =
          2 * (1 + 4 * τ ^ 2) * u.re ^ 2 + 2 * τ ^ 2 := by linear_combination -τ * hu_im
      nlinarith [show 0 < 2 * (1 + 4 * τ ^ 2) * u.re by positivity,
        show 0 < 2 * (1 + 4 * τ ^ 2) * u.re ^ 2 + 2 * τ ^ 2 by positivity]
    rw [show 1 / (1 * 1 + -τ * -τ) * u.re - - -τ / (1 * 1 + -τ * -τ) * u.im =
      (u.re - τ * u.im) / (1 + τ ^ 2) by ring]
    exact div_pos hnum (by positivity)
  have hNe : ∫ t : EuclideanSpace ℝ (Fin 1), detInvSqrt (matrixCombo Q t) ≠ 0 := by
    have hIntC := (integrable_norm_detInvSqrt_matrixCombo_iff hQ).mp hInt
    intro h0
    have hcomm := Complex.reCLM.integral_comp_comm hIntC
    change ∫ t, (detInvSqrt (matrixCombo Q t)).re = (∫ t, detInvSqrt (matrixCombo Q t)).re at hcomm
    rw [h0, Complex.zero_re] at hcomm
    have hpos : 0 < ∫ t, (detInvSqrt (matrixCombo Q t)).re := by
      rw [integral_pos_iff_support_of_nonneg_ae
        (Eventually.of_forall fun t ↦ (hre_pos t).le) (Complex.reCLM.integrable_comp hIntC)]
      have hsupp : Function.support (fun t : EuclideanSpace ℝ (Fin 1) ↦
          (detInvSqrt (matrixCombo Q t)).re) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun t ↦ (hre_pos t).ne'
      rw [hsupp]
      exact lt_of_lt_of_le
        (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 1)) zero_lt_one)
        (measure_mono (Set.subset_univ _))
    linarith
  exact ⟨Q, hQ, htr, hInt, hNe,
    hasQuadSolution_of_fourier_integral_ne_zero hQ 0 hInt (by simpa using hNe),
    hasNonzeroQuadSolution_of_fourier_integral_ne_zero hQ (by decide) hInt hNe⟩

/-- Sharpness witness on `m = 1, n = 3`: for the rank-`2` symmetric traceless matrix
`diagonal ![1, -1, 0]`, `‖detInvSqrt (matrixCombo Q t)‖ = (1 + (t 0) ^ 2) ^ (-1 / 2)` fails to be
integrable on `EuclideanSpace ℝ (Fin 1)`. -/
theorem not_integrable_norm_detInvSqrt_diag_one_neg_one_zero :
    ¬ Integrable (fun t : EuclideanSpace ℝ (Fin 1) ↦
      ‖detInvSqrt (matrixCombo (fun _ : Fin 1 ↦ diagonal ![1, -1, 0]) t)‖) volume := by
  let Q : Fin 1 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ diagonal ![1, -1, 0]
  let Q₂ : Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ diagonal ![1, -1]
  intro hInt
  have heq : (fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖detInvSqrt (matrixCombo Q₂ t)‖) =
      fun t : EuclideanSpace ℝ (Fin 1) ↦ ‖detInvSqrt (matrixCombo Q t)‖ := by
    ext t
    rw [show matrixCombo Q₂ t = t 0 • diagonal ![1, -1] by simp [matrixCombo_def, Q₂],
      show matrixCombo Q t = t 0 • diagonal ![1, -1, 0] by simp [matrixCombo_def, Q],
      norm_detInvSqrt_smul_diagonal, norm_detInvSqrt_smul_diagonal,
      Fin.prod_univ_two, Fin.prod_univ_three]
    simp
  have hlt := two_mul_lt_of_integrable_norm_detInvSqrt (le_rfl : 1 ≤ 1)
    (fun _ ↦ isSymm_diagonal ![1, -1]) (heq ▸ hInt)
  omega

end Witnesses

end Papers.arxiv_2106_08119
