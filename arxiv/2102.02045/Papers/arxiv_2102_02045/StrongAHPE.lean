module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, "Variants of the A-HPE
   and large-step A-HPE algorithms for strongly convex problems with applications to accelerated
   high-order tensor methods", arXiv:2102.02045, https://arxiv.org/abs/2102.02045. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves,
"Variants of the A-HPE and large-step A-HPE algorithms for strongly convex problems with
applications to accelerated high-order tensor methods", arXiv:2102.02045 (v2),
https://arxiv.org/abs/2102.02045. Original paper copyright (c) 2021 M. Marques Alves, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Papers.arxiv_2102_02045.Defs
import Papers.arxiv_2102_02045.AuxiliaryLemmas

/-!
# Strongly Convex Accelerated HPE Method and Linear Convergence Analysis

Section 2 convergence analysis of the strongly convex accelerated HPE method for
`min_x {h(x) := f(x) + g(x)}` on a real inner product or Hilbert space `H` in M. Marques Alves
(`arXiv:2102.02045v2`), covering quadratic lower models, Lyapunov recurrences, `O(1 / A_k)` rates,
linear convergence for `lam_k ≥ lam_min > 0`, and non-degenerate exact-proximal trajectories,
proved under standard Lean axioms.

## Main declarations

* `strongAHPEGamma`, `strongAHPECumGamma`,
  `strongAHPECumGamma_mul_succ`, `strongAHPEBeta`,
  `bddBelow_range_strongAHPEObjective`, `strongAHPEGamma_le_add`,
  `strongAHPEGamma_le_toReal_add`, `isMinOn_strongAHPEObjective_iff`,
  `strongAHPEBeta_eq_eval`, `strongAHPE_gauss_a`,
  `strongAHPE_gauss_b`, `strongAHPE_gauss_c`,
  `strongAHPE_gauss_c_toReal`.
* `strongAHPEInterpPoint`, `strongAHPEAuxZ`,
  `strongAHPEDelta`, `strongAHPE_newton_a`,
  `strongAHPE_newton_b`, `strongAHPE_newton_c`,
  `strongAHPE_newton_d`, `strongAHPE_beta_one_ge`,
  `strongAHPE_beta_succ_ge`, `strongAHPE_beta_ge`,
  `strongAHPE_lyapunov_bound_ereal`, `strongAHPE_lyapunov_bound`,
  `strongAHPE_sum_tilde_sq_le`, `strongAHPE_norm_lam_smul_v_bounds`.
* `strongAHPE_convergence_a`, `strongAHPE_norm_y_sub_tildeX_sq_le`,
  `strongAHPE_convergence_b`,
  `strongAHPE_A_succ_ge_prod_inv_one_sub_sqrt`,
  `strongAHPE_A_succ_ge_prod_one_add_two_mu`,
  `strongAHPE_A_succ_ge_prod_one_add_two_mu_nat`, `strongAHPERateAlpha`,
  `strongAHPERateAlpha_mem_Ioo`, `strongAHPE_A_ge_of_lam_ge`,
  `strongAHPE_linear_convergence_a`, `strongAHPE_linear_convergence_b`,
  `exists_nontrivial_isStrongAHPESeq`,
  `exists_nontrivial_isStrongAHPESeq_euclideanSpace`.

## Source correspondence

Read against `main.tex` (`arXiv:2102.02045v2`):
* `\eqref{eq:def.gammak}`–`\eqref{eq:def.betak}`, ``, ``,
  `` (lines 540–842): `strongAHPEGamma` through
  `strongAHPE_beta_ge`.
* ``, `\eqref{eq:sting3}`, ``, ``,
  ``, ``, ``, Remark 2(ii)
  (lines 475–477, 1054–1534): `strongAHPE_lyapunov_bound` through
  `exists_nontrivial_isStrongAHPESeq_euclideanSpace`.

## Formalization Notes

None.
-/

public section
open Filter Set Topology
open scoped Pointwise InnerProductSpace
namespace Papers.arxiv_2102_02045

section PrivateHelpers
private lemma norm_combo_sq_ahpe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ‖p • x + q • y‖ ^ 2 = p * ‖x‖ ^ 2 + q * ‖y‖ ^ 2 - p * q * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg hp, Real.norm_of_nonneg hq, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hpq; ring
private lemma norm_sub_sq_le_two_mul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u v : H) : ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  linarith [sq_nonneg ‖u + v‖]
private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [sq_nonneg (b - a)]
private lemma ereal_add_ne_bot_ahpe {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.mp h).elim ha hb
private lemma six_rpow_neg_half_sq : ((6 : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 = (6 : ℝ)⁻¹ := by
  rw [← Real.rpow_natCast ((6 : ℝ) ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
    show (-(1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
private lemma rpow_half_nat_sq {u : ℝ} (hu : 0 ≤ u) (m : ℕ) : (u ^ ((m : ℝ) / 2)) ^ 2 = u ^ m := by
  rw [← Real.rpow_natCast (u ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hu,
    show ((m : ℝ) / 2) * ((2 : ℕ) : ℝ) = (m : ℝ) by ring, Real.rpow_natCast]
private lemma coe_toReal_f_add_g_y {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ} (hf_bot : ∀ w : H, f w ≠ ⊥)
    (hg_sc : IsStronglyConvexEReal μ g) (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A) {k : ℕ}
    (hk : 1 ≤ k) : (((f (y k) + g (y k)).toReal : ℝ) : EReal) = f (y k) + g (y k) :=
  EReal.coe_toReal (EReal.add_ne_top (hseq.f_y_ne_top hk) (hseq.g_y_ne_top hk))
    (ereal_add_ne_bot_ahpe (hf_bot (y k)) (hg_sc.ne_bot (y k)))
private lemma combo_self_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
    (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A) (k : ℕ) (w : H) :
    (a (k + 1) / A (k + 1)) • w + (A k / A (k + 1)) • w = w := by
  rw [← add_smul, ← add_div,
    (div_eq_one_iff_eq (hseq.A_succ_pos k).ne').mpr (by linarith [hseq.A_succ_eq k]), one_smul]
end PrivateHelpers

/-! ### Quadratic lower models `γ_k`, `Γ_k`, and optimal value `β_k` -/
section LowerModels
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}

/-- Quadratic lower model
`(f (y k) + g (y k)).toReal + ⟪v k, z - y k⟫_ℝ - ε k + (μ / 2) * ‖z - y k‖ ^ 2`. -/
noncomputable def strongAHPEGamma (f g : H → EReal) (μ : ℝ) (y v : ℕ → H) (ε : ℕ → ℝ) (k : ℕ)
    (z : H) : ℝ := (f (y k) + g (y k)).toReal + ⟪v k, z - y k⟫_ℝ - ε k + (μ / 2) * ‖z - y k‖ ^ 2
/-- Explicit formula for `strongAHPEGamma`. -/
theorem strongAHPEGamma_def (f g : H → EReal) (μ : ℝ) (y v : ℕ → H) (ε : ℕ → ℝ) (k : ℕ) (z : H) :
    strongAHPEGamma f g μ y v ε k z =
      (f (y k) + g (y k)).toReal + ⟪v k, z - y k⟫_ℝ - ε k + (μ / 2) * ‖z - y k‖ ^ 2 := by rfl
/-- Cumulative quadratic lower model `Γ_k` (`0` at `k = 0`, normalized sum for `k ≥ 1`). -/
noncomputable def strongAHPECumGamma (f g : H → EReal) (μ : ℝ) (y v : ℕ → H) (ε a A : ℕ → ℝ)
    (k : ℕ) (z : H) : ℝ :=
  if k = 0 then 0 else ∑ j ∈ Finset.Icc 1 k, (a j / A k) * strongAHPEGamma f g μ y v ε j z
/-- Explicit formula for `strongAHPECumGamma`. -/
theorem strongAHPECumGamma_def (f g : H → EReal) (μ : ℝ) (y v : ℕ → H) (ε a A : ℕ → ℝ) (k : ℕ)
    (z : H) : strongAHPECumGamma f g μ y v ε a A k z = if k = 0 then 0 else
      ∑ j ∈ Finset.Icc 1 k, (a j / A k) * strongAHPEGamma f g μ y v ε j z := by rfl
@[simp, grind =] theorem strongAHPECumGamma_zero (f g : H → EReal) (μ : ℝ) (y v : ℕ → H)
    (ε a A : ℕ → ℝ) (z : H) : strongAHPECumGamma f g μ y v ε a A 0 z = 0 := by
  simp [strongAHPECumGamma_def]
/-- Evaluation of `strongAHPECumGamma` for `0 < k`. -/
theorem strongAHPECumGamma_of_pos (f g : H → EReal) (μ : ℝ) (y v : ℕ → H) (ε a A : ℕ → ℝ) {k : ℕ}
    (hk : 0 < k) (z : H) : strongAHPECumGamma f g μ y v ε a A k z =
      ∑ j ∈ Finset.Icc 1 k, (a j / A k) * strongAHPEGamma f g μ y v ε j z := by
  simp [strongAHPECumGamma_def, hk.ne']
/-- Regularized cumulative optimal value `⨅ z, (A k * Γ_k(z) + (1 / 2) * ‖z - x₀‖ ^ 2)`. -/
noncomputable def strongAHPEBeta (f g : H → EReal) (μ : ℝ) (x₀ : H) (y v : ℕ → H) (ε a A : ℕ → ℝ)
    (k : ℕ) : ℝ := ⨅ z : H, (A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x₀‖ ^ 2)
/-- Explicit formula for `strongAHPEBeta`. -/
theorem strongAHPEBeta_def (f g : H → EReal) (μ : ℝ) (x₀ : H) (y v : ℕ → H) (ε a A : ℕ → ℝ)
    (k : ℕ) : strongAHPEBeta f g μ x₀ y v ε a A k =
      ⨅ z : H, (A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x₀‖ ^ 2) := by rfl
@[simp, grind =] theorem strongAHPEBeta_zero (f g : H → EReal) (μ : ℝ) (x₀ : H) (y v : ℕ → H)
    (ε a A : ℕ → ℝ) : strongAHPEBeta f g μ x₀ y v ε a A 0 = 0 := by
  rw [strongAHPEBeta_def]
  have hbdd : BddBelow (Set.range fun z : H ↦
      A 0 * strongAHPECumGamma f g μ y v ε a A 0 z + (1 / 2) * ‖z - x₀‖ ^ 2) := by
    refine ⟨0, ?_⟩; rintro _ ⟨z, rfl⟩
    simp only [strongAHPECumGamma_zero, mul_zero, zero_add]; positivity
  refine le_antisymm ((ciInf_le hbdd x₀).trans (by simp)) (le_ciInf fun z ↦ ?_)
  simp only [strongAHPECumGamma_zero, mul_zero, zero_add]; positivity

variable (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hseq
private lemma mul_strongAHPECumGamma_eq_sum (k : ℕ) (z : H) :
    A k * strongAHPECumGamma f g μ y v ε a A k z =
      ∑ j ∈ Finset.Icc 1 k, a j * strongAHPEGamma f g μ y v ε j z := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp
  · rw [strongAHPECumGamma_of_pos f g μ y v ε a A hk z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, mul_div_cancel₀ _ (hseq.A_pos hk).ne']
/-- Unnormalized cumulative model recurrence along any `IsStrongAHPESeq` trajectory. -/
theorem strongAHPECumGamma_mul_succ (k : ℕ) (z : H) :
    A (k + 1) * strongAHPECumGamma f g μ y v ε a A (k + 1) z =
      A k * strongAHPECumGamma f g μ y v ε a A k z +
        a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z := by
  rw [mul_strongAHPECumGamma_eq_sum hseq (k + 1) z, mul_strongAHPECumGamma_eq_sum hseq k z,
    Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
private lemma strongAHPEObjective_eq_eval_add_sq (k : ℕ) (z : H) :
    A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x 0‖ ^ 2 =
      (A k * strongAHPECumGamma f g μ y v ε a A k (x k) + (1 / 2) * ‖x k - x 0‖ ^ 2) +
        ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 := by
  have hex : ∃ c : ℝ, ∀ w : H, A k * strongAHPECumGamma f g μ y v ε a A k w +
      (1 / 2) * ‖w - x 0‖ ^ 2 = c + ((1 + μ * A k) / 2) * ‖w - x k‖ ^ 2 := by
    induction k with
    | zero => exact ⟨0, fun _ ↦ by simp [hseq.A_zero]⟩
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih; have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k
      have ha := hseq.a_succ_pos k; have hAk1 := hseq.A_succ_pos k
      have h1Ak : 0 < 1 + μ * A k := by positivity
      have h1Ak1 : 0 < 1 + μ * A (k + 1) := by positivity
      set lam' : ℝ := a (k + 1) / (1 + μ * A k); have hlam' : 0 < lam' := div_pos ha h1Ak
      have h1lam' : 1 + lam' * μ = (1 + μ * A (k + 1)) / (1 + μ * A k) := by
        dsimp [lam']; rw [hseq.A_succ_eq k]; field_simp [h1Ak.ne']; ring
      have hmin_eq : proxQuadMinimizer (v (k + 1)) (y (k + 1)) (x k) μ lam' = x (k + 1) := by
        rw [hseq.x_succ_eq k, strongAHPENextX_def, proxQuadMinimizer_def, h1lam', one_div_div]
        have h2 : (lam' * μ) / ((1 + μ * A (k + 1)) / (1 + μ * A k)) =
            (μ * a (k + 1)) / (1 + μ * A (k + 1)) := by
          dsimp [lam']; field_simp [h1Ak.ne', h1Ak1.ne']
        have h3 : lam' / ((1 + μ * A (k + 1)) / (1 + μ * A k)) =
            a (k + 1) / (1 + μ * A (k + 1)) := by dsimp [lam']; field_simp [h1Ak.ne', h1Ak1.ne']
        rw [h2, h3]
      refine ⟨c + a (k + 1) * (f (y (k + 1)) + g (y (k + 1))).toReal +
          a (k + 1) * proxQuadMinVal (v (k + 1)) (y (k + 1)) (x k) μ (ε (k + 1)) lam', fun w ↦ ?_⟩
      have hck : A k * strongAHPECumGamma f g μ y v ε a A k w =
          c + ((1 + μ * A k) / 2) * ‖w - x k‖ ^ 2 - (1 / 2) * ‖w - x 0‖ ^ 2 := by linarith [hc w]
      have hstep : A (k + 1) * strongAHPECumGamma f g μ y v ε a A (k + 1) w +
          (1 / 2) * ‖w - x 0‖ ^ 2 = c + a (k + 1) * (f (y (k + 1)) + g (y (k + 1))).toReal +
            a (k + 1) * proxQuadModel (v (k + 1)) (y (k + 1)) (x k) μ (ε (k + 1)) lam' w := by
        rw [strongAHPECumGamma_mul_succ hseq k w, hck, strongAHPEGamma_def, proxQuadModel_def]
        dsimp [lam']; field_simp [ha.ne', h1Ak.ne']; ring
      rw [hstep, proxQuadModel_eq_minVal_add_sq (v (k + 1)) (y (k + 1)) (x k) hμ hlam' w,
        hmin_eq, h1lam']
      have hcoeff : a (k + 1) * (((1 + μ * A (k + 1)) / (1 + μ * A k)) / (2 * lam')) =
          (1 + μ * A (k + 1)) / 2 := by dsimp [lam']; field_simp [ha.ne', h1Ak.ne']
      linear_combination ‖w - x (k + 1)‖ ^ 2 * hcoeff
  obtain ⟨c, hc⟩ := hex; have hxk := hc (x k)
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, add_zero] at hxk; rw [hc z, ← hxk]
/-- Along any `IsStrongAHPESeq`, the regularized cumulative objective is bounded below. -/
theorem bddBelow_range_strongAHPEObjective (k : ℕ) : BddBelow (Set.range fun z : H ↦
      A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x 0‖ ^ 2) := by
  refine ⟨A k * strongAHPECumGamma f g μ y v ε a A k (x k) + (1 / 2) * ‖x k - x 0‖ ^ 2, ?_⟩
  rintro _ ⟨z, rfl⟩; dsimp only; rw [strongAHPEObjective_eq_eval_add_sq hseq k z]
  have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k
  linarith [show 0 ≤ ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 by positivity]
/-- Unique global minimizer characterization of `x k` for the regularized cumulative model. -/
theorem isMinOn_strongAHPEObjective_iff (k : ℕ) {z : H} : IsMinOn (fun w : H ↦
      A k * strongAHPECumGamma f g μ y v ε a A k w + (1 / 2) * ‖w - x 0‖ ^ 2) Set.univ z ↔
      z = x k := by
  have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k
  have hc_pos : 0 < (1 + μ * A k) / 2 := by positivity
  refine ⟨fun hz ↦ ?_, ?_⟩
  · have hle : A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x 0‖ ^ 2 ≤
        A k * strongAHPECumGamma f g μ y v ε a A k (x k) + (1 / 2) * ‖x k - x 0‖ ^ 2 :=
      hz (Set.mem_univ (x k))
    rw [strongAHPEObjective_eq_eval_add_sq hseq k z] at hle
    have hmul_le : ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (nonpos_of_mul_nonpos_right hmul_le hc_pos) (sq_nonneg _))))
  · rintro rfl w _
    change A k * strongAHPECumGamma f g μ y v ε a A k (x k) + (1 / 2) * ‖x k - x 0‖ ^ 2 ≤
      A k * strongAHPECumGamma f g μ y v ε a A k w + (1 / 2) * ‖w - x 0‖ ^ 2
    rw [strongAHPEObjective_eq_eval_add_sq hseq k w]
    linarith [mul_nonneg hc_pos.le (sq_nonneg ‖w - x k‖)]
/-- Evaluation of `strongAHPEBeta` at the primal anchor `x k`. -/
theorem strongAHPEBeta_eq_eval (k : ℕ) : strongAHPEBeta f g μ (x 0) y v ε a A k =
      A k * strongAHPECumGamma f g μ y v ε a A k (x k) + (1 / 2) * ‖x k - x 0‖ ^ 2 := by
  rw [strongAHPEBeta_def]
  exact le_antisymm (ciInf_le (bddBelow_range_strongAHPEObjective hseq k) (x k))
    (le_ciInf fun z ↦ (isMinOn_strongAHPEObjective_iff hseq k).mpr rfl (Set.mem_univ z))
/-- Exact quadratic expansion of the regularized cumulative model around `x k`. -/
theorem strongAHPE_gauss_a (k : ℕ) (z : H) :
    A k * strongAHPECumGamma f g μ y v ε a A k z + (1 / 2) * ‖z - x 0‖ ^ 2 =
      strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 := by
  rw [strongAHPEBeta_eq_eval hseq k, strongAHPEObjective_eq_eval_add_sq hseq k z]
/-- Decomposition of the step-`(k + 1)` regularized cumulative model around `x k`. -/
theorem strongAHPE_gauss_b (k : ℕ) (z : H) :
    A (k + 1) * strongAHPECumGamma f g μ y v ε a A (k + 1) z + (1 / 2) * ‖z - x 0‖ ^ 2 =
      strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
        a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z := by
  rw [strongAHPECumGamma_mul_succ hseq k z]; linarith [strongAHPE_gauss_a hseq k z]

end LowerModels

section Minorization
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hf_bot : ∀ w : H, f w ≠ ⊥) (hg_sc : IsStronglyConvexEReal μ g)
  (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hf_bot hg_sc hseq
/-- Extended-real minorization of `f + g` by `strongAHPEGamma` for every `k ≥ 1`. -/
theorem strongAHPEGamma_le_add {k : ℕ} (hk : 1 ≤ k) (z : H) :
    ((strongAHPEGamma f g μ y v ε k z : ℝ) : EReal) ≤ f z + g z := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  obtain ⟨r, hr, s, hs, hrs⟩ := hseq.exists_subgradients m
  have hfy_top := hseq.f_y_succ_ne_top m; have hgy_top := hseq.g_y_succ_ne_top m
  have hfy_bot := hf_bot (y (m + 1)); have hgy_bot := hg_sc.ne_bot (y (m + 1))
  have hsum := add_le_add (TauCeti.add_sub_le_of_mem_epsSubdifferential (innerₗ H) hr z)
    (hg_sc.add_inner_add_quad_le hs z)
  rw [← EReal.coe_toReal hfy_top hfy_bot, ← EReal.coe_toReal hgy_top hgy_bot, innerₗ_apply_apply,
    real_inner_comm r (z - y (m + 1)), ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add] at hsum
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hsum
  rw [strongAHPEGamma_def, EReal.toReal_add hfy_top hfy_bot hgy_top hgy_bot, ← hrs, inner_add_left]
  linarith
/-- Real-valued minorization `strongAHPEGamma f g μ y v ε k z ≤ (f z + g z).toReal` when
`f z + g z ≠ ⊤` and `k ≥ 1`. -/
theorem strongAHPEGamma_le_toReal_add {k : ℕ} (hk : 1 ≤ k) {z : H} (hz : f z + g z ≠ ⊤) :
    strongAHPEGamma f g μ y v ε k z ≤ (f z + g z).toReal := by
  have hle := strongAHPEGamma_le_add hf_bot hg_sc hseq hk z
  rwa [← EReal.coe_toReal hz (ereal_add_ne_bot_ahpe (hf_bot z) (hg_sc.ne_bot z)),
    EReal.coe_le_coe_iff] at hle
/-- Extended-real lower bound adding `(A k : EReal) * (f (y k) + g (y k))` to the step-`(k + 1)`
regularized cumulative model, valid for all `k : ℕ` including `k = 0`. -/
theorem strongAHPE_gauss_c (k : ℕ) (z : H) :
    (((strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
        a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z +
        A k * strongAHPEGamma f g μ y v ε (k + 1) (y k)) : ℝ) : EReal) ≤
      (A k : EReal) * (f (y k) + g (y k)) + (((A (k + 1) *
        strongAHPECumGamma f g μ y v ε a A (k + 1) z + (1 / 2) * ‖z - x 0‖ ^ 2) : ℝ) : EReal) := by
  have hgam := strongAHPEGamma_le_add hf_bot hg_sc hseq (Nat.le_add_left 1 k) (y k)
  have hmul : (((A k * strongAHPEGamma f g μ y v ε (k + 1) (y k)) : ℝ) : EReal) ≤
      (A k : EReal) * (f (y k) + g (y k)) := by
    rw [EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left hgam (EReal.coe_nonneg.mpr (hseq.A_nonneg k))
  rw [strongAHPE_gauss_b hseq k z, show (((strongAHPEBeta f g μ (x 0) y v ε a A k +
        ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 + a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z +
        A k * strongAHPEGamma f g μ y v ε (k + 1) (y k)) : ℝ) : EReal) =
      (((A k * strongAHPEGamma f g μ y v ε (k + 1) (y k)) : ℝ) : EReal) +
        (((strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
          a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z) : ℝ) : EReal) by
    rw [← EReal.coe_add]; congr 1; ring]; exact add_le_add_left hmul _
/-- Real-valued version of `strongAHPE_gauss_c` for `k ≥ 1`. -/
theorem strongAHPE_gauss_c_toReal {k : ℕ} (hk : 1 ≤ k) (z : H) :
    strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
        a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z +
        A k * strongAHPEGamma f g μ y v ε (k + 1) (y k) ≤ A k * (f (y k) + g (y k)).toReal +
      (A (k + 1) * strongAHPECumGamma f g μ y v ε a A (k + 1) z + (1 / 2) * ‖z - x 0‖ ^ 2) := by
  have hc := strongAHPE_gauss_c hf_bot hg_sc hseq k z
  rwa [← coe_toReal_f_add_g_y hf_bot hg_sc hseq hk, ← EReal.coe_mul, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hc
end Minorization

/-! ### Convex-combination interpolation and one-step Lyapunov recurrence -/
section NewtonDefs
/-- Convex-combination interpolation `(a (k + 1) / A (k + 1)) • z + (A k / A (k + 1)) • y k`. -/
noncomputable def strongAHPEInterpPoint {H : Type*} [AddCommGroup H] [Module ℝ H] (y : ℕ → H)
    (a A : ℕ → ℝ) (k : ℕ) (z : H) : H := (a (k + 1) / A (k + 1)) • z + (A k / A (k + 1)) • y k
/-- Explicit formula for `strongAHPEInterpPoint`. -/
theorem strongAHPEInterpPoint_def {H : Type*} [AddCommGroup H] [Module ℝ H] (y : ℕ → H)
    (a A : ℕ → ℝ) (k : ℕ) (z : H) : strongAHPEInterpPoint y a A k z =
      (a (k + 1) / A (k + 1)) • z + (A k / A (k + 1)) • y k := by rfl
/-- Auxiliary convex combination `(a (k + 1) / A (k + 1)) • x k + (A k / A (k + 1)) • y k`. -/
noncomputable def strongAHPEAuxZ {H : Type*} [AddCommGroup H] [Module ℝ H] (x y : ℕ → H)
    (a A : ℕ → ℝ) (k : ℕ) : H := (a (k + 1) / A (k + 1)) • x k + (A k / A (k + 1)) • y k
/-- Explicit formula for `strongAHPEAuxZ`. -/
theorem strongAHPEAuxZ_def {H : Type*} [AddCommGroup H] [Module ℝ H] (x y : ℕ → H) (a A : ℕ → ℝ)
    (k : ℕ) : strongAHPEAuxZ x y a A k =
      (a (k + 1) / A (k + 1)) • x k + (A k / A (k + 1)) • y k := by rfl
/-- Quadratic remainder functional `Δ_k` measuring weighted squared distances from
`strongAHPEInterpPoint y a A k z` to `strongAHPEAuxZ x y a A k` and `y k`. -/
noncomputable def strongAHPEDelta {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (μ : ℝ)
    (x y : ℕ → H) (a A : ℕ → ℝ) (k : ℕ) (z : H) : ℝ :=
  (((1 + μ * A k) * A (k + 1)) / (2 * a (k + 1) ^ 2)) *
      ‖strongAHPEInterpPoint y a A k z - strongAHPEAuxZ x y a A k‖ ^ 2 +
    ((μ * A k) / (2 * a (k + 1))) * ‖strongAHPEInterpPoint y a A k z - y k‖ ^ 2
/-- Explicit formula for `strongAHPEDelta`. -/
theorem strongAHPEDelta_def {H : Type*} [NormedAddCommGroup H] [Module ℝ H] (μ : ℝ) (x y : ℕ → H)
    (a A : ℕ → ℝ) (k : ℕ) (z : H) : strongAHPEDelta μ x y a A k z =
      (((1 + μ * A k) * A (k + 1)) / (2 * a (k + 1) ^ 2)) *
        ‖strongAHPEInterpPoint y a A k z - strongAHPEAuxZ x y a A k‖ ^ 2 +
      ((μ * A k) / (2 * a (k + 1))) * ‖strongAHPEInterpPoint y a A k z - y k‖ ^ 2 := by rfl
end NewtonDefs

section NewtonStep
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hseq
/-- Exact quadratic combination identity for `a (k + 1) * γ_{k+1}(z) + A k * γ_{k+1}(y k)`. -/
theorem strongAHPE_newton_a (k : ℕ) (z : H) :
    a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z +
        A k * strongAHPEGamma f g μ y v ε (k + 1) (y k) =
      A (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) (strongAHPEInterpPoint y a A k z) +
        ((μ * a (k + 1) * A k) / (2 * A (k + 1))) * ‖z - y k‖ ^ 2 := by
  set p : ℝ := a (k + 1) / A (k + 1); set q : ℝ := A k / A (k + 1)
  have hAk1 : 0 < A (k + 1) := hseq.A_succ_pos k
  have hp : 0 ≤ p := div_nonneg (hseq.a_succ_pos k).le hAk1.le
  have hq : 0 ≤ q := div_nonneg (hseq.A_nonneg k) hAk1.le
  have hpq : p + q = 1 := by
    dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hAk1.ne']; linarith [hseq.A_succ_eq k]
  have hdiff : strongAHPEInterpPoint y a A k z - y (k + 1) =
      p • (z - y (k + 1)) + q • (y k - y (k + 1)) := by
    rw [strongAHPEInterpPoint_def]; conv_lhs => rhs; rw [← combo_self_eq hseq k (y (k + 1))]
    dsimp [p, q]; rw [smul_sub, smul_sub]; abel
  have hnorm := norm_combo_sq_ahpe (z - y (k + 1)) (y k - y (k + 1)) hp hq hpq
  rw [show (z - y (k + 1)) - (y k - y (k + 1)) = z - y k by abel] at hnorm
  rw [strongAHPEGamma_def, strongAHPEGamma_def, strongAHPEGamma_def, hdiff, hnorm,
    inner_add_right, inner_smul_right, inner_smul_right]
  dsimp [p, q]; field_simp [hAk1.ne']; rw [hseq.A_succ_eq k]; ring
/-- Exact reformulation of `strongAHPEDelta` around `strongAHPETildeX` and `‖x k - y k‖ ^ 2`. -/
theorem strongAHPE_newton_c (k : ℕ) (z : H) :
    strongAHPEDelta μ x y a A k z = (1 / (2 * lam (k + 1))) *
      (‖strongAHPEInterpPoint y a A k z -
          strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 +
        ((μ * (1 + μ * A k) * lam (k + 1) ^ 2 * A k) / (a (k + 1) * A (k + 1))) *
          ‖x k - y k‖ ^ 2) := by
  have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k
  have ha := hseq.a_succ_pos k; have hAk1 := hseq.A_succ_pos k; have hlam := hseq.lam_succ_pos k
  set p : ℝ := ((1 + μ * A k) * A (k + 1) * lam (k + 1)) / a (k + 1) ^ 2
  set q : ℝ := (μ * A k * lam (k + 1)) / a (k + 1)
  have hp : 0 ≤ p := by positivity
  have hq : 0 ≤ q := by positivity
  have hpq : p + q = 1 := hseq.ratio_sum_eq_one k
  set xTil : H := strongAHPEInterpPoint y a A k z; set zk : H := strongAHPEAuxZ x y a A k
  have hnorm_pq : p * ‖xTil - zk‖ ^ 2 + q * ‖xTil - y k‖ ^ 2 =
      ‖xTil - (p • zk + q • y k)‖ ^ 2 + p * q * ‖y k - zk‖ ^ 2 := by
    have hc := norm_combo_sq_ahpe (xTil - zk) (xTil - y k) hp hq hpq
    have hcomb : p • (xTil - zk) + q • (xTil - y k) = xTil - (p • zk + q • y k) := by
      conv_rhs => lhs; rw [show xTil = p • xTil + q • xTil by rw [← add_smul, hpq, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [hcomb, show (xTil - zk) - (xTil - y k) = y k - zk by abel] at hc; linarith
  have hpzk_qyk : p • zk + q • y k =
      strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k) := by
    dsimp only [zk]; rw [eq_sub_of_add_eq hpq, strongAHPEAuxZ_def, strongAHPETildeX_def, smul_add,
      smul_smul, smul_smul, add_assoc, ← add_smul, (hseq.A_succ_eq k).symm]; congr 2
    · dsimp [q]; field_simp [ha.ne', hAk1.ne']
    · dsimp [q]; field_simp [ha.ne', hAk1.ne']; rw [hseq.A_succ_eq k]; ring
  have hyk_zk_sq : ‖y k - zk‖ ^ 2 = (a (k + 1) / A (k + 1)) ^ 2 * ‖x k - y k‖ ^ 2 := by
    have hvec : y k - zk = (-(a (k + 1) / A (k + 1))) • (x k - y k) := by
      dsimp only [zk]; rw [strongAHPEAuxZ_def]; conv_lhs => lhs; rw [← combo_self_eq hseq k (y k)]
      rw [neg_smul, smul_sub]; abel
    rw [hvec, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg ha.le hAk1.le), mul_pow]
  have hpq_term : p * q * ‖y k - zk‖ ^ 2 = ((μ * (1 + μ * A k) * lam (k + 1) ^ 2 * A k) /
      (a (k + 1) * A (k + 1))) * ‖x k - y k‖ ^ 2 := by
    rw [hyk_zk_sq]; dsimp [p, q]; field_simp [ha.ne', hAk1.ne']
  rw [show strongAHPEDelta μ x y a A k z =
      (1 / (2 * lam (k + 1))) * (p * ‖xTil - zk‖ ^ 2 + q * ‖xTil - y k‖ ^ 2) by
    rw [strongAHPEDelta_def]; dsimp [xTil, zk, p, q]; field_simp [ha.ne', hlam.ne'],
    hnorm_pq, hpzk_qyk, hpq_term]
private lemma sum_quad_xy_nonneg (k : ℕ) : 0 ≤ ∑ j ∈ Finset.Icc 1 k,
      (μ * (1 + μ * A (j - 1)) * lam j * A (j - 1) / (2 * a j)) * ‖x (j - 1) - y (j - 1)‖ ^ 2 := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  have hj1 := (Finset.mem_Icc.mp hj).1; have hμ := hseq.mu_pos; have hAj := hseq.A_nonneg (j - 1)
  have hlamj := hseq.lam_pos hj1; have haj := hseq.a_pos hj1; positivity
/-- Two-sided norm bounds on `lam (k + 1) • v (k + 1)` in terms of proximal displacement. -/
theorem strongAHPE_norm_lam_smul_v_bounds (k : ℕ) :
    (1 - σ * Real.sqrt (1 + lam (k + 1) * μ)) *
        ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ≤
      ‖lam (k + 1) • v (k + 1)‖ ∧
    ‖lam (k + 1) • v (k + 1)‖ ≤ (1 + σ * Real.sqrt (1 + lam (k + 1) * μ)) *
      ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ := by
  set u : H := lam (k + 1) • v (k + 1)
  set w : H := y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
  have hμ := hseq.mu_pos; have hlam := hseq.lam_succ_pos k; have heps := hseq.eps_succ_nonneg k
  have hden : 0 < 1 + lam (k + 1) * μ := by positivity
  have herr := hseq.rel_err_le k; rw [add_sub_assoc u (y (k + 1)) _] at herr
  have h2eps : 0 ≤ 2 * lam (k + 1) * ε (k + 1) := by positivity
  have hsq_le : ‖u + w‖ ^ 2 ≤ (σ * Real.sqrt (1 + lam (k + 1) * μ) * ‖w‖) ^ 2 := by
    calc ‖u + w‖ ^ 2
        ≤ σ ^ 2 * ‖w‖ ^ 2 * (1 + lam (k + 1) * μ) := (div_le_iff₀ hden).mp (by linarith)
      _ = (σ * Real.sqrt (1 + lam (k + 1) * μ) * ‖w‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hden.le]; ring
  have hnorm_uw := le_of_sq_le_sq_nonneg
    (mul_nonneg (mul_nonneg hseq.sigma_nonneg (Real.sqrt_nonneg _)) (norm_nonneg w)) hsq_le
  have htri1 : ‖w‖ ≤ ‖u + w‖ + ‖u‖ := by simpa [add_sub_cancel_left] using norm_sub_le (u + w) u
  have htri2 : ‖u‖ ≤ ‖u + w‖ + ‖w‖ := by simpa [add_sub_cancel_right] using norm_sub_le (u + w) w
  exact ⟨by linarith, by linarith⟩

end NewtonStep

section WithLowerModel
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hf_bot : ∀ w : H, f w ≠ ⊥) (hg_sc : IsStronglyConvexEReal μ g)
  (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hf_bot hg_sc hseq
/-- Extended-real lower bound in terms of `strongAHPEInterpPoint` and `strongAHPEDelta`. -/
theorem strongAHPE_newton_b (k : ℕ) (z : H) :
    (((strongAHPEBeta f g μ (x 0) y v ε a A k +
        A (k + 1) * (strongAHPEGamma f g μ y v ε (k + 1) (strongAHPEInterpPoint y a A k z) +
          strongAHPEDelta μ x y a A k z)) : ℝ) : EReal) ≤ (A k : EReal) * (f (y k) + g (y k)) +
      (((A (k + 1) * strongAHPECumGamma f g μ y v ε a A (k + 1) z +
        (1 / 2) * ‖z - x 0‖ ^ 2) : ℝ) : EReal) := by
  have ha := hseq.a_succ_pos k; have hAk1 := hseq.A_succ_pos k
  have hp : 0 ≤ a (k + 1) / A (k + 1) := div_nonneg ha.le hAk1.le
  have hdiff_z : strongAHPEInterpPoint y a A k z - strongAHPEAuxZ x y a A k =
      (a (k + 1) / A (k + 1)) • (z - x k) := by
    rw [strongAHPEInterpPoint_def, strongAHPEAuxZ_def, smul_sub]; abel
  have hdiff_y : strongAHPEInterpPoint y a A k z - y k = (a (k + 1) / A (k + 1)) • (z - y k) := by
    rw [strongAHPEInterpPoint_def]; conv_lhs => rhs; rw [← combo_self_eq hseq k (y k)]
    rw [smul_sub]; abel
  have hdelta : A (k + 1) * strongAHPEDelta μ x y a A k z = ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
      ((μ * a (k + 1) * A k) / (2 * A (k + 1))) * ‖z - y k‖ ^ 2 := by
    rw [strongAHPEDelta_def, hdiff_z, hdiff_y, norm_smul, norm_smul, Real.norm_of_nonneg hp,
      mul_pow, mul_pow]; field_simp [ha.ne', hAk1.ne']
  rw [show strongAHPEBeta f g μ (x 0) y v ε a A k +
        A (k + 1) * (strongAHPEGamma f g μ y v ε (k + 1) (strongAHPEInterpPoint y a A k z) +
          strongAHPEDelta μ x y a A k z) =
      strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 +
        a (k + 1) * strongAHPEGamma f g μ y v ε (k + 1) z +
        A k * strongAHPEGamma f g μ y v ε (k + 1) (y k) by
    linarith [strongAHPE_newton_a hseq k z, hdelta]]; exact strongAHPE_gauss_c hf_bot hg_sc hseq k z
/-- Extended-real one-step Lyapunov inequality at arbitrary `z : H` and `k : ℕ`. -/
theorem strongAHPE_newton_d (k : ℕ) (z : H) :
    (((strongAHPEBeta f g μ (x 0) y v ε a A k + ((1 - σ ^ 2) / 2) * ((A (k + 1) / lam (k + 1)) *
          ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2) +
        ((μ * (1 + μ * A k) * lam (k + 1) * A k) / (2 * a (k + 1))) *
          ‖x k - y k‖ ^ 2) : ℝ) : EReal) + (A (k + 1) : EReal) * (f (y (k + 1)) + g (y (k + 1))) ≤
      (A k : EReal) * (f (y k) + g (y k)) + (((A (k + 1) *
        strongAHPECumGamma f g μ y v ε a A (k + 1) z + (1 / 2) * ‖z - x 0‖ ^ 2) : ℝ) : EReal) := by
  have hμ := hseq.mu_pos; have ha := hseq.a_succ_pos k
  have hAk1 := hseq.A_succ_pos k; have hlam := hseq.lam_succ_pos k
  set xTil : H := strongAHPEInterpPoint y a A k z
  set xTil_k : H := strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
  have hq_ge : (f (y (k + 1)) + g (y (k + 1))).toReal +
      ((1 - σ ^ 2) / (2 * lam (k + 1))) * ‖y (k + 1) - xTil_k‖ ^ 2 ≤
      strongAHPEGamma f g μ y v ε (k + 1) xTil + (1 / (2 * lam (k + 1))) * ‖xTil - xTil_k‖ ^ 2 := by
    rw [show strongAHPEGamma f g μ y v ε (k + 1) xTil +
          (1 / (2 * lam (k + 1))) * ‖xTil - xTil_k‖ ^ 2 =
        (f (y (k + 1)) + g (y (k + 1))).toReal +
          proxQuadModel (v (k + 1)) (y (k + 1)) xTil_k μ (ε (k + 1)) (lam (k + 1)) xTil by
      rw [strongAHPEGamma_def, proxQuadModel_def]; ring,
      proxQuadModel_eq_minVal_add_sq (v (k + 1)) (y (k + 1)) xTil_k hμ hlam xTil,
      proxQuadMinVal_def]
    have herr := hseq.rel_err_le k
    have hsq_nn : 0 ≤ ((1 + lam (k + 1) * μ) / (2 * lam (k + 1))) *
        ‖xTil - proxQuadMinimizer (v (k + 1)) (y (k + 1)) xTil_k μ (lam (k + 1))‖ ^ 2 := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
        ‖y (k + 1) - xTil_k‖ ^ 2 - σ ^ 2 * ‖y (k + 1) - xTil_k‖ ^ 2 ≤ ‖y (k + 1) - xTil_k‖ ^ 2 -
          (‖lam (k + 1) • v (k + 1) + y (k + 1) - xTil_k‖ ^ 2 / (1 + lam (k + 1) * μ) +
            2 * lam (k + 1) * ε (k + 1))) (show 0 ≤ 1 / (2 * lam (k + 1)) by positivity)
    rw [show (1 / (2 * lam (k + 1))) *
          (‖y (k + 1) - xTil_k‖ ^ 2 - σ ^ 2 * ‖y (k + 1) - xTil_k‖ ^ 2) =
        ((1 - σ ^ 2) / (2 * lam (k + 1))) * ‖y (k + 1) - xTil_k‖ ^ 2 by ring] at hmul; linarith
  have hmul_q := mul_le_mul_of_nonneg_left hq_ge hAk1.le
  refine le_trans ?_ (strongAHPE_newton_b hf_bot hg_sc hseq k z)
  rw [← coe_toReal_f_add_g_y hf_bot hg_sc hseq (Nat.le_add_left 1 k), ← EReal.coe_mul,
    ← EReal.coe_add, EReal.coe_le_coe_iff, strongAHPE_newton_c hseq k z]
  have hrem_eq : A (k + 1) * (strongAHPEGamma f g μ y v ε (k + 1) xTil + (1 / (2 * lam (k + 1))) *
      (‖xTil - xTil_k‖ ^ 2 + ((μ * (1 + μ * A k) * lam (k + 1) ^ 2 * A k) /
        (a (k + 1) * A (k + 1))) * ‖x k - y k‖ ^ 2)) =
      A (k + 1) * (strongAHPEGamma f g μ y v ε (k + 1) xTil +
        (1 / (2 * lam (k + 1))) * ‖xTil - xTil_k‖ ^ 2) +
      ((μ * (1 + μ * A k) * lam (k + 1) * A k) / (2 * a (k + 1))) * ‖x k - y k‖ ^ 2 := by
    field_simp [ha.ne', hAk1.ne', hlam.ne']; ring
  have htil_eq : A (k + 1) * ((f (y (k + 1)) + g (y (k + 1))).toReal +
      ((1 - σ ^ 2) / (2 * lam (k + 1))) * ‖y (k + 1) - xTil_k‖ ^ 2) =
      A (k + 1) * (f (y (k + 1)) + g (y (k + 1))).toReal +
      ((1 - σ ^ 2) / 2) * ((A (k + 1) / lam (k + 1)) * ‖y (k + 1) - xTil_k‖ ^ 2) := by ring
  linarith
/-- Initial step (`k = 0`) real lower bound on `strongAHPEBeta ... 1`. -/
theorem strongAHPE_beta_one_ge : A 1 * (f (y 1) + g (y 1)).toReal + ((1 - σ ^ 2) / 2) *
      ((A 1 / lam 1) * ‖y 1 - strongAHPETildeX μ (A 0) (a 1) (lam 1) (x 0) (y 0)‖ ^ 2) +
    ((μ * (1 + μ * A 0) * lam 1 * A 0) / (2 * a 1)) * ‖x 0 - y 0‖ ^ 2 ≤
      strongAHPEBeta f g μ (x 0) y v ε a A 1 := by
  have hd := strongAHPE_newton_d hf_bot hg_sc hseq 0 (x 1); simp only [Nat.zero_add] at hd
  rw [strongAHPEBeta_zero, zero_add, hseq.A_zero, EReal.coe_zero, zero_mul, zero_add,
    ← strongAHPEBeta_eq_eval hseq 1, ← coe_toReal_f_add_g_y hf_bot hg_sc hseq le_rfl,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd; rw [hseq.A_zero]; linarith
/-- Real one-step recurrence on `strongAHPEBeta` for `k ≥ 1`. -/
theorem strongAHPE_beta_succ_ge {k : ℕ} (hk : 1 ≤ k) :
    strongAHPEBeta f g μ (x 0) y v ε a A k + A (k + 1) * (f (y (k + 1)) + g (y (k + 1))).toReal +
        ((1 - σ ^ 2) / 2) * ((A (k + 1) / lam (k + 1)) *
          ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2) +
        ((μ * (1 + μ * A k) * lam (k + 1) * A k) / (2 * a (k + 1))) * ‖x k - y k‖ ^ 2 ≤
      A k * (f (y k) + g (y k)).toReal + strongAHPEBeta f g μ (x 0) y v ε a A (k + 1) := by
  have hd := strongAHPE_newton_d hf_bot hg_sc hseq k (x (k + 1))
  rw [← strongAHPEBeta_eq_eval hseq (k + 1), ← coe_toReal_f_add_g_y hf_bot hg_sc hseq hk,
    ← coe_toReal_f_add_g_y hf_bot hg_sc hseq (Nat.le_add_left 1 k), ← EReal.coe_mul,
    ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hd; linarith
/-- Telescoped lower bound on `strongAHPEBeta ... k` for every `k ≥ 1`. -/
theorem strongAHPE_beta_ge {k : ℕ} (hk : 1 ≤ k) :
    A k * (f (y k) + g (y k)).toReal + ((1 - σ ^ 2) / 2) *
        (∑ j ∈ Finset.Icc 1 k, (A j / lam j) *
          ‖y j - strongAHPETildeX μ (A (j - 1)) (a j) (lam j) (x (j - 1)) (y (j - 1))‖ ^ 2) +
      (∑ j ∈ Finset.Icc 1 k, (μ * (1 + μ * A (j - 1)) * lam j * A (j - 1) / (2 * a j)) *
        ‖x (j - 1) - y (j - 1)‖ ^ 2) ≤ strongAHPEBeta f g μ (x 0) y v ε a A k := by
  refine Nat.le_induction (by simpa using strongAHPE_beta_one_ge hf_bot hg_sc hseq)
    (fun m hm ih ↦ ?_) k hk
  have hstep := strongAHPE_beta_succ_ge hf_bot hg_sc hseq hm
  rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
  simp only [Nat.add_sub_cancel]; linarith
/-- Real-valued global Lyapunov inequality for `k ≥ 1` and any point `z` in `dom(f + g)`. -/
theorem strongAHPE_lyapunov_bound {k : ℕ} (hk : 1 ≤ k) {z : H} (hz : f z + g z ≠ ⊤) :
    A k * ((f (y k) + g (y k)).toReal - (f z + g z).toReal) + ((1 - σ ^ 2) / 2) *
        (∑ j ∈ Finset.Icc 1 k, (A j / lam j) *
          ‖y j - strongAHPETildeX μ (A (j - 1)) (a j) (lam j) (x (j - 1)) (y (j - 1))‖ ^ 2) +
      (∑ j ∈ Finset.Icc 1 k, (μ * (1 + μ * A (j - 1)) * lam j * A (j - 1) / (2 * a j)) *
        ‖x (j - 1) - y (j - 1)‖ ^ 2) + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2 ≤
      (1 / 2) * ‖z - x 0‖ ^ 2 := by
  have hcum_le : A k * strongAHPECumGamma f g μ y v ε a A k z ≤ A k * (f z + g z).toReal := by
    rw [mul_strongAHPECumGamma_eq_sum hseq k z, hseq.A_eq_sum k, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (strongAHPEGamma_le_toReal_add hf_bot hg_sc hseq (Finset.mem_Icc.mp hj).1 hz)
      (hseq.a_pos (Finset.mem_Icc.mp hj).1).le
  linarith [strongAHPE_beta_ge hf_bot hg_sc hseq hk, strongAHPE_gauss_a hseq k z]
/-- Extended-real global Lyapunov inequality for `k ≥ 1` and arbitrary `z : H`. -/
theorem strongAHPE_lyapunov_bound_ereal {k : ℕ} (hk : 1 ≤ k) (z : H) :
    (((A k * (f (y k) + g (y k)).toReal + ((1 - σ ^ 2) / 2) *
        (∑ j ∈ Finset.Icc 1 k, (A j / lam j) *
          ‖y j - strongAHPETildeX μ (A (j - 1)) (a j) (lam j) (x (j - 1)) (y (j - 1))‖ ^ 2) +
      (∑ j ∈ Finset.Icc 1 k, (μ * (1 + μ * A (j - 1)) * lam j * A (j - 1) / (2 * a j)) *
        ‖x (j - 1) - y (j - 1)‖ ^ 2) + ((1 + μ * A k) / 2) * ‖z - x k‖ ^ 2) : ℝ) : EReal) ≤
      (A k : EReal) * (f z + g z) + (((1 / 2) * ‖z - x 0‖ ^ 2 : ℝ) : EReal) := by
  rcases eq_or_ne (f z + g z) ⊤ with hz_top | hz_top
  · rw [hz_top, EReal.coe_mul_top_of_pos (hseq.A_pos hk),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · have hreal := strongAHPE_lyapunov_bound hf_bot hg_sc hseq hk hz_top
    rw [← EReal.coe_toReal hz_top (ereal_add_ne_bot_ahpe (hf_bot z) (hg_sc.ne_bot z)),
      ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
end WithLowerModel

/-! ### Multiplicative growth of `A_k` and convergence rates -/
section LinearConvergence
private lemma inv_one_sub_sqrt_div_eq {t : ℝ} (ht : 0 < t) :
    1 / (1 - Real.sqrt (t / (1 + t))) = 1 + t + Real.sqrt (t * (1 + t)) := by
  have h1t : 0 < 1 + t := by linarith
  have hsqrt_lt : Real.sqrt (t / (1 + t)) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one h1t).mpr (by linarith))
  rw [div_eq_iff (sub_ne_zero.mpr hsqrt_lt.ne'), Real.sqrt_div ht.le, Real.sqrt_mul ht.le]
  have hs1 : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr h1t
  field_simp [hs1.ne']; ring_nf; rw [Real.sq_sqrt ht.le, Real.sq_sqrt h1t.le]; ring
/-- Linear rate parameter `√((μ * lam_min) / (1 + μ * lam_min))`. -/
noncomputable def strongAHPERateAlpha (μ lam_min : ℝ) : ℝ :=
  Real.sqrt ((μ * lam_min) / (1 + μ * lam_min))
/-- Explicit formula for `strongAHPERateAlpha`. -/
theorem strongAHPERateAlpha_def (μ lam_min : ℝ) :
    strongAHPERateAlpha μ lam_min = Real.sqrt ((μ * lam_min) / (1 + μ * lam_min)) := by rfl
/-- For `0 < μ` and `0 < lam_min`, `strongAHPERateAlpha μ lam_min ∈ Set.Ioo 0 1`. -/
theorem strongAHPERateAlpha_mem_Ioo {μ lam_min : ℝ} (hμ : 0 < μ) (hlam : 0 < lam_min) :
    strongAHPERateAlpha μ lam_min ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [strongAHPERateAlpha_def]
  have hprod : 0 < μ * lam_min := mul_pos hμ hlam; have hden : 0 < 1 + μ * lam_min := by linarith
  refine ⟨Real.sqrt_pos.mpr (div_pos hprod hden), ?_⟩; conv_rhs => rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by positivity) ((div_lt_one hden).mpr (by linarith))

section SeqGrowth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hseq
private lemma A_succ_ge_mul_factor (k : ℕ) :
    A k * (1 + μ * lam (k + 1) + Real.sqrt (μ * lam (k + 1) * (1 + μ * lam (k + 1)))) ≤
      A (k + 1) := by
  have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k; have hlam := hseq.lam_succ_pos k
  have ha_ge : A k * (μ * lam (k + 1) + Real.sqrt (μ * lam (k + 1) * (1 + μ * lam (k + 1)))) ≤
      a (k + 1) := by
    rw [hseq.a_succ_eq k, strongAHPEStepA_def]
    have hlin : 2 * μ * A k * lam (k + 1) ≤ (1 + 2 * μ * A k) * lam (k + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hlam.le
    have hrad : (2 * A k) ^ 2 * (μ * lam (k + 1) * (1 + μ * lam (k + 1))) ≤
        (1 + 2 * μ * A k) ^ 2 * lam (k + 1) ^ 2 + 4 * (1 + μ * A k) * A k * lam (k + 1) := by
      have hdiff : (1 + 2 * μ * A k) ^ 2 * lam (k + 1) ^ 2 + 4 * (1 + μ * A k) * A k * lam (k + 1) -
          (2 * A k) ^ 2 * (μ * lam (k + 1) * (1 + μ * lam (k + 1))) =
          lam (k + 1) ^ 2 + 4 * μ * A k * lam (k + 1) ^ 2 + 4 * A k * lam (k + 1) := by ring
      linarith [show 0 ≤ lam (k + 1) ^ 2 + 4 * μ * A k * lam (k + 1) ^ 2 +
        4 * A k * lam (k + 1) by positivity]
    have hsqrt : 2 * A k * Real.sqrt (μ * lam (k + 1) * (1 + μ * lam (k + 1))) ≤ Real.sqrt
        ((1 + 2 * μ * A k) ^ 2 * lam (k + 1) ^ 2 + 4 * (1 + μ * A k) * A k * lam (k + 1)) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * A k by positivity), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hrad
    linarith
  rw [hseq.A_succ_eq k]; linarith
private lemma A_succ_ge_prod_of_step {φ : ℕ → ℝ} (hφ_nn : ∀ m : ℕ, 0 ≤ φ (m + 1))
    (hstep : ∀ m : ℕ, A m * φ (m + 1) ≤ A (m + 1)) {k : ℕ} (hk : 1 ≤ k) :
    lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1), φ j ≤ A (k + 1) := by
  refine Nat.le_induction ?_ (fun m _ ih ↦ ?_) k hk
  · simp only [Nat.reduceAdd, Finset.Icc_self, Finset.prod_singleton, ← hseq.A_one_eq_lam_one]
    exact hstep 1
  · rw [Finset.prod_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih (hφ_nn (m + 1))).trans (hstep (m + 1))
/-- Multiplicative product lower bound on `A (k + 1)` with exact square-root step factors for
`k ≥ 1`. -/
theorem strongAHPE_A_succ_ge_prod_inv_one_sub_sqrt {k : ℕ} (hk : 1 ≤ k) :
    lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1),
        (1 / (1 - Real.sqrt ((μ * lam j) / (1 + μ * lam j)))) ≤ A (k + 1) := by
  refine A_succ_ge_prod_of_step hseq (fun m ↦ ?_) (fun m ↦ ?_) hk
  · rw [inv_one_sub_sqrt_div_eq (mul_pos hseq.mu_pos (hseq.lam_succ_pos m))]
    have hμ := hseq.mu_pos; have hlam := hseq.lam_succ_pos m; positivity
  · rw [inv_one_sub_sqrt_div_eq (mul_pos hseq.mu_pos (hseq.lam_succ_pos m))]
    exact A_succ_ge_mul_factor hseq m
/-- Multiplicative product lower bound `lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1), (1 + 2 * μ * lam j) ≤
A (k + 1)` for all `k ≥ 1`. -/
theorem strongAHPE_A_succ_ge_prod_one_add_two_mu {k : ℕ} (hk : 1 ≤ k) :
    lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1), (1 + 2 * μ * lam j) ≤ A (k + 1) := by
  refine A_succ_ge_prod_of_step hseq (fun m ↦ ?_) (fun m ↦ ?_) hk
  · have hμ := hseq.mu_pos; have hlam := hseq.lam_succ_pos m; positivity
  · have hμ := hseq.mu_pos; have hlam := hseq.lam_succ_pos m
    have hsqrt_ge : μ * lam (m + 1) ≤ Real.sqrt (μ * lam (m + 1) * (1 + μ * lam (m + 1))) := by
      conv_lhs => rw [← Real.sqrt_sq (show 0 ≤ μ * lam (m + 1) by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    exact (mul_le_mul_of_nonneg_left (by linarith) (hseq.A_nonneg m)).trans
      (A_succ_ge_mul_factor hseq m)
/-- Multiplicative product lower bound `lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1), (1 + 2 * μ * lam j) ≤
A (k + 1)` valid for all `k : ℕ`. -/
theorem strongAHPE_A_succ_ge_prod_one_add_two_mu_nat (k : ℕ) :
    lam 1 * ∏ j ∈ Finset.Icc 2 (k + 1), (1 + 2 * μ * lam j) ≤ A (k + 1) := by
  rcases k with _ | k
  · simp [hseq.A_one_eq_lam_one]
  · exact strongAHPE_A_succ_ge_prod_one_add_two_mu hseq (Nat.le_add_left 1 k)
/-- Geometric lower bound `lam_min * (1 / (1 - strongAHPERateAlpha μ lam_min)) ^ (k - 1) ≤ A k`
whenever `lam j ≥ lam_min > 0` for all `j ≥ 1` and `k ≥ 1`. -/
theorem strongAHPE_A_ge_of_lam_ge {lam_min : ℝ} (hlam_min : 0 < lam_min)
    (hlam : ∀ j : ℕ, 1 ≤ j → lam_min ≤ lam j) {k : ℕ} (hk : 1 ≤ k) :
    lam_min * (1 / (1 - strongAHPERateAlpha μ lam_min)) ^ (k - 1) ≤ A k := by
  have hμ := hseq.mu_pos
  have h1α_pos : 0 < 1 - strongAHPERateAlpha μ lam_min :=
    sub_pos.mpr (strongAHPERateAlpha_mem_Ioo hμ hlam_min).2
  refine Nat.le_induction ?_ (fun m hm ih ↦ ?_) k hk
  · simp only [Nat.sub_self, pow_zero, mul_one, hseq.A_one_eq_lam_one]; exact hlam 1 le_rfl
  · simp only [Nat.add_sub_cancel]
    have hlm1 := hlam (m + 1) (Nat.le_add_left 1 m); have hlm1_pos := hseq.lam_succ_pos m
    have hfac : 1 / (1 - strongAHPERateAlpha μ lam_min) ≤
        1 + μ * lam (m + 1) + Real.sqrt (μ * lam (m + 1) * (1 + μ * lam (m + 1))) := by
      rw [strongAHPERateAlpha_def, inv_one_sub_sqrt_div_eq (mul_pos hμ hlam_min)]
      have hsub : μ * lam_min * (1 + μ * lam_min) ≤ μ * lam (m + 1) * (1 + μ * lam (m + 1)) := by
        gcongr
      linarith [Real.sqrt_le_sqrt hsub, mul_le_mul_of_nonneg_left hlm1 hμ.le]
    conv_lhs => rw [(Nat.sub_add_cancel hm).symm, pow_succ, ← mul_assoc]
    exact (mul_le_mul ih hfac (by positivity) (hseq.A_nonneg m)).trans (A_succ_ge_mul_factor hseq m)
private lemma div_mu_A_le_mul_pow {lam_min c : ℝ} (hc : 0 ≤ c) (hlam_min : 0 < lam_min)
    (hlam : ∀ j : ℕ, 1 ≤ j → lam_min ≤ lam j) {k : ℕ} (hk : 1 ≤ k) :
    c / A k ≤ (c / lam_min) * (1 - strongAHPERateAlpha μ lam_min) ^ (k - 1) := by
  set α : ℝ := strongAHPERateAlpha μ lam_min
  have h1α_pos : 0 < 1 - α := sub_pos.mpr (strongAHPERateAlpha_mem_Ioo hseq.mu_pos hlam_min).2
  have h1 := one_div_le_one_div_of_le (show 0 < lam_min * (1 / (1 - α)) ^ (k - 1) by positivity)
    (strongAHPE_A_ge_of_lam_ge hseq hlam_min hlam hk)
  rw [show 1 / (lam_min * (1 / (1 - α)) ^ (k - 1)) = (1 / lam_min) * (1 - α) ^ (k - 1) by
    rw [one_div_pow]; field_simp [hlam_min.ne', h1α_pos.ne']] at h1
  calc c / A k = c * (1 / A k) := by ring
    _ ≤ c * ((1 / lam_min) * (1 - α) ^ (k - 1)) := mul_le_mul_of_nonneg_left h1 hc
    _ = (c / lam_min) * (1 - α) ^ (k - 1) := by ring
end SeqGrowth
end LinearConvergence

section ConvergenceRates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f g : H → EReal} {μ σ : ℝ} {x y v : ℕ → H} {lam ε a A : ℕ → ℝ}
  (hf_bot : ∀ z : H, f z ≠ ⊥) (hf_lsc : LowerSemicontinuous f)
  (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hg_lsc : LowerSemicontinuous g)
  (hg_sc : IsStronglyConvexEReal μ g) (hdom : ∃ x₀ : H, f x₀ + g x₀ ≠ ⊤)
  (hseq : IsStrongAHPESeq f g μ σ x y v lam ε a A)
include hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq

private lemma toReal_min_le_yk {k : ℕ} (hk : 1 ≤ k) :
    (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤ (f (y k) + g (y k)).toReal :=
  by
  have hle : f (compositeMinimizer f g) + g (compositeMinimizer f g) ≤ f (y k) + g (y k) :=
    isMinOn_univ_iff.mp (isMinOn_compositeMinimizer hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom) (y k)
  rwa [← EReal.coe_toReal (compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom)
      (ereal_add_ne_bot_ahpe (hf_bot _) (hg_sc.ne_bot _)),
    ← coe_toReal_f_add_g_y hf_bot hg_sc hseq hk, EReal.coe_le_coe_iff] at hle
/-- Cumulative proximal-displacement bound when `σ < 1` for all `k ≥ 1`. -/
theorem strongAHPE_sum_tilde_sq_le (hσ : σ < 1) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc 1 k, (A j / lam j) *
        ‖y j - strongAHPETildeX μ (A (j - 1)) (a j) (lam j) (x (j - 1)) (y (j - 1))‖ ^ 2 ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 / (1 - σ ^ 2) := by
  have hlyap := strongAHPE_lyapunov_bound hf_bot hg_sc hseq hk
    (compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom)
  have hterm1 := mul_nonneg (hseq.A_nonneg k)
    (sub_nonneg.mpr (toReal_min_le_yk hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk))
  have hterm3 := sum_quad_xy_nonneg hseq k; have hμ := hseq.mu_pos; have hAk := hseq.A_nonneg k
  have hterm4 : 0 ≤ ((1 + μ * A k) / 2) * ‖compositeMinimizer f g - x k‖ ^ 2 := by positivity
  rw [le_div_iff₀ (by nlinarith [hseq.sigma_nonneg, hσ])]; linarith
/-- Function-value and iterate distance bounds in terms of `A k` for `k ≥ 1`. -/
theorem strongAHPE_convergence_a {k : ℕ} (hk : 1 ≤ k) :
    (f (y k) + g (y k)).toReal - (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      ‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * A k) ∧
    ‖compositeMinimizer f g - y k‖ ^ 2 ≤ ‖compositeMinimizer f g - x 0‖ ^ 2 / (μ * A k) ∧
    ‖compositeMinimizer f g - x k‖ ^ 2 ≤ ‖compositeMinimizer f g - x 0‖ ^ 2 / (1 + μ * A k) := by
  set xStar : H := compositeMinimizer f g; set d₀ : ℝ := ‖xStar - x 0‖
  have hlyap := strongAHPE_lyapunov_bound hf_bot hg_sc hseq hk
    (compositeMinimizer_add_ne_top hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom)
  have hμ := hseq.mu_pos; have hAk := hseq.A_pos hk
  have hterm1 := mul_nonneg hAk.le
    (sub_nonneg.mpr (toReal_min_le_yk hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk))
  have h1σ : 0 ≤ 1 - σ ^ 2 := by nlinarith [hseq.sigma_nonneg, hseq.sigma_le_one]
  have hterm2 : 0 ≤ ((1 - σ ^ 2) / 2) * (∑ j ∈ Finset.Icc 1 k, (A j / lam j) *
      ‖y j - strongAHPETildeX μ (A (j - 1)) (a j) (lam j) (x (j - 1)) (y (j - 1))‖ ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj ↦ mul_nonneg
      (div_nonneg (hseq.A_pos (Finset.mem_Icc.mp hj).1).le
        (hseq.lam_pos (Finset.mem_Icc.mp hj).1).le) (sq_nonneg _))
  have hterm3 := sum_quad_xy_nonneg hseq k
  have hterm4 : 0 ≤ ((1 + μ * A k) / 2) * ‖xStar - x k‖ ^ 2 := by positivity
  have hfunc : (f (y k) + g (y k)).toReal - (f xStar + g xStar).toReal ≤ d₀ ^ 2 / (2 * A k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hxk_sq : ‖xStar - x k‖ ^ 2 ≤ d₀ ^ 2 / (1 + μ * A k) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨hfunc, ?_, hxk_sq⟩; rw [norm_sub_rev xStar (y k)]
  calc ‖y k - xStar‖ ^ 2 ≤ (2 / μ) * ((f (y k) + g (y k)).toReal - (f xStar + g xStar).toReal) :=
        norm_sub_compositeMinimizer_sq_le hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom
          (EReal.add_ne_top (hseq.f_y_ne_top hk) (hseq.g_y_ne_top hk))
    _ ≤ (2 / μ) * (d₀ ^ 2 / (2 * A k)) := mul_le_mul_of_nonneg_left hfunc (by positivity)
    _ = d₀ ^ 2 / (μ * A k) := by field_simp [hμ.ne', hAk.ne']
/-- Squared proximal-displacement bound `‖y (k + 1) - x̃^k‖ ^ 2 ≤ 6 * (d₀ ^ 2 / (μ * A k))`. -/
theorem strongAHPE_norm_y_sub_tildeX_sq_le {k : ℕ} (hk : 1 ≤ k) :
    ‖y (k + 1) - strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)‖ ^ 2 ≤
      6 * (‖compositeMinimizer f g - x 0‖ ^ 2 / (μ * A k)) := by
  set xStar : H := compositeMinimizer f g; set d₀ : ℝ := ‖xStar - x 0‖
  set xTil_k : H := strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
  have hμ := hseq.mu_pos; have hAk := hseq.A_pos hk; have hlam := hseq.lam_succ_pos k
  have hconv_k := strongAHPE_convergence_a hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk
  have hconv_k1 := strongAHPE_convergence_a hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq
    (Nat.le_add_left 1 k)
  have hyk1_le : ‖xStar - y (k + 1)‖ ^ 2 ≤ d₀ ^ 2 / (μ * A k) :=
    hconv_k1.2.1.trans (div_le_div_of_nonneg_left (sq_nonneg d₀) (mul_pos hμ hAk)
      (mul_le_mul_of_nonneg_left (hseq.A_mono (Nat.le_succ k)) hμ.le))
  set p : ℝ := (a (k + 1) - μ * A k * lam (k + 1)) / (A k + a (k + 1))
  set q : ℝ := (A k + μ * A k * lam (k + 1)) / (A k + a (k + 1))
  have hden_pos : 0 < A k + a (k + 1) := by linarith [hseq.a_succ_pos k]
  have hp_nn : 0 ≤ p := by
    dsimp [p]; rw [hseq.a_succ_eq k]
    exact div_nonneg (strongAHPEStepA_sub_mu_mul_pos hμ.le hAk.le hlam).le
      (by linarith [hseq.a_succ_eq k ▸ hseq.a_succ_pos k])
  have hq_nn : 0 ≤ q := div_nonneg (by positivity) hden_pos.le
  have hpq : p + q = 1 := by dsimp [p, q]; rw [← add_div, div_eq_one_iff_eq hden_pos.ne']; ring
  have hxTil_sub : xTil_k - xStar = p • (x k - xStar) + q • (y k - xStar) := by
    dsimp [xTil_k]; rw [strongAHPETildeX_def]
    change p • x k + q • y k - xStar = p • (x k - xStar) + q • (y k - xStar)
    conv_lhs => rhs; rw [show xStar = p • xStar + q • xStar by rw [← add_smul, hpq, one_smul]]
    rw [smul_sub, smul_sub]; abel
  have hxTil_sq : ‖xTil_k - xStar‖ ^ 2 ≤ 2 * (d₀ ^ 2 / (μ * A k)) := by
    have hc := norm_combo_sq_ahpe (x k - xStar) (y k - xStar) hp_nn hq_nn hpq
    rw [← hxTil_sub] at hc
    have hpq_term : 0 ≤ p * q * ‖(x k - xStar) - (y k - xStar)‖ ^ 2 := by positivity
    have hp_bound : p * ‖x k - xStar‖ ^ 2 ≤ ‖xStar - x k‖ ^ 2 := by
      rw [norm_sub_rev (x k) xStar]; exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have hq_bound : q * ‖y k - xStar‖ ^ 2 ≤ ‖xStar - y k‖ ^ 2 := by
      rw [norm_sub_rev (y k) xStar]; exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have hxk_le : ‖xStar - x k‖ ^ 2 ≤ d₀ ^ 2 / (μ * A k) :=
      hconv_k.2.2.trans (div_le_div_of_nonneg_left (sq_nonneg d₀) (mul_pos hμ hAk) (by linarith))
    linarith [hconv_k.2.1]
  calc ‖y (k + 1) - xTil_k‖ ^ 2 ≤ 2 * (‖y (k + 1) - xStar‖ ^ 2 + ‖xTil_k - xStar‖ ^ 2) := by
        rw [show y (k + 1) - xTil_k = (y (k + 1) - xStar) - (xTil_k - xStar) by abel]
        exact norm_sub_sq_le_two_mul_add _ _
    _ = 2 * (‖xStar - y (k + 1)‖ ^ 2 + ‖xTil_k - xStar‖ ^ 2) := by rw [norm_sub_rev (y (k + 1))]
    _ ≤ 2 * (d₀ ^ 2 / (μ * A k) + 2 * (d₀ ^ 2 / (μ * A k))) := by gcongr
    _ = 6 * (d₀ ^ 2 / (μ * A k)) := by ring
/-- Approximate composite stationarity residual bounds in terms of `A k` for `k ≥ 1`. -/
theorem strongAHPE_convergence_b {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ^ 2 ≤ ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) /
          ((6 : ℝ) ^ (-(1 : ℝ) / 2) * lam (k + 1))) ^ 2 *
        (‖compositeMinimizer f g - x 0‖ ^ 2 / (μ * A k)) ∧
      ε (k + 1) ≤ (3 * σ ^ 2 / lam (k + 1)) * (‖compositeMinimizer f g - x 0‖ ^ 2 / (μ * A k)) := by
  set d₀ : ℝ := ‖compositeMinimizer f g - x 0‖
  set xTil_k : H := strongAHPETildeX μ (A k) (a (k + 1)) (lam (k + 1)) (x k) (y k)
  have hdisp := strongAHPE_norm_y_sub_tildeX_sq_le hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk
  have hlam := hseq.lam_succ_pos k; refine ⟨hseq.v_succ_mem k, ?_, ?_⟩
  · have hv_upper := (strongAHPE_norm_lam_smul_v_bounds hseq k).2
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_comm (lam (k + 1)) μ] at hv_upper
    have hv_div : ‖v (k + 1)‖ ≤
        ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) / lam (k + 1)) * ‖y (k + 1) - xTil_k‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm]; exact hv_upper
    have hv_sq : ‖v (k + 1)‖ ^ 2 ≤ ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) / lam (k + 1)) ^ 2 *
        ‖y (k + 1) - xTil_k‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hv_div 2
    rw [show ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) /
          ((6 : ℝ) ^ (-(1 : ℝ) / 2) * lam (k + 1))) ^ 2 =
        6 * ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) / lam (k + 1)) ^ 2 by
      rw [div_pow, mul_pow, six_rpow_neg_half_sq, div_pow]; field_simp [hlam.ne']]
    calc ‖v (k + 1)‖ ^ 2 ≤ ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) / lam (k + 1)) ^ 2 *
            (6 * (d₀ ^ 2 / (μ * A k))) :=
          hv_sq.trans (mul_le_mul_of_nonneg_left hdisp (sq_nonneg _))
      _ = 6 * ((1 + σ * Real.sqrt (1 + μ * lam (k + 1))) / lam (k + 1)) ^ 2 *
            (d₀ ^ 2 / (μ * A k)) := by ring
  · have herr := hseq.rel_err_le k; have hμ := hseq.mu_pos
    have hfirst_nn : 0 ≤ ‖lam (k + 1) • v (k + 1) + y (k + 1) - xTil_k‖ ^ 2 /
        (1 + lam (k + 1) * μ) := by positivity
    have h2eps : 2 * lam (k + 1) * ε (k + 1) ≤ σ ^ 2 * (6 * (d₀ ^ 2 / (μ * A k))) :=
      (by linarith : 2 * lam (k + 1) * ε (k + 1) ≤ σ ^ 2 * ‖y (k + 1) - xTil_k‖ ^ 2).trans
        (mul_le_mul_of_nonneg_left hdisp (sq_nonneg σ))
    rw [div_mul_eq_mul_div, le_div_iff₀ hlam]; linarith

section BoundedStepRates
variable {lam_min : ℝ} (hlam_min : 0 < lam_min) (hlam : ∀ j : ℕ, 1 ≤ j → lam_min ≤ lam j)
include hlam_min hlam
/-- Global linear convergence of function values and iterate distances when `lam_k ≥ lam_min > 0`
for all `k ≥ 1`. -/
theorem strongAHPE_linear_convergence_a {k : ℕ} (hk : 1 ≤ k) :
    (f (y k) + g (y k)).toReal - (f (compositeMinimizer f g) + g (compositeMinimizer f g)).toReal ≤
      (‖compositeMinimizer f g - x 0‖ ^ 2 / (2 * lam_min)) *
        (1 - strongAHPERateAlpha μ lam_min) ^ (k - 1) ∧
    max ‖compositeMinimizer f g - y k‖ ‖compositeMinimizer f g - x k‖ ≤
      (‖compositeMinimizer f g - x 0‖ / Real.sqrt (μ * lam_min)) *
        (1 - strongAHPERateAlpha μ lam_min) ^ (((k - 1 : ℕ) : ℝ) / 2) := by
  set xStar : H := compositeMinimizer f g; set d₀ : ℝ := ‖xStar - x 0‖
  set α : ℝ := strongAHPERateAlpha μ lam_min; have hμ := hseq.mu_pos; have hAk := hseq.A_pos hk
  have h1α_pos : 0 < 1 - α := sub_pos.mpr (strongAHPERateAlpha_mem_Ioo hμ hlam_min).2
  have hconv := strongAHPE_convergence_a hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk
  refine ⟨?_, ?_⟩
  · calc (f (y k) + g (y k)).toReal - (f xStar + g xStar).toReal
        ≤ (d₀ ^ 2 / 2) / A k := by rw [div_div]; exact hconv.1
      _ ≤ ((d₀ ^ 2 / 2) / lam_min) * (1 - α) ^ (k - 1) :=
          div_mu_A_le_mul_pow hseq (by positivity) hlam_min hlam hk
      _ = (d₀ ^ 2 / (2 * lam_min)) * (1 - α) ^ (k - 1) := by ring
  · have hrhs_sq : ((d₀ / Real.sqrt (μ * lam_min)) *
        (1 - α) ^ (((k - 1 : ℕ) : ℝ) / 2)) ^ 2 = (d₀ ^ 2 / (μ * lam_min)) * (1 - α) ^ (k - 1) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos hμ hlam_min).le,
        rpow_half_nat_sq h1α_pos.le (k - 1)]
    have hrhs_nn : 0 ≤ (d₀ / Real.sqrt (μ * lam_min)) * (1 - α) ^ (((k - 1 : ℕ) : ℝ) / 2) :=
      mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Real.rpow_nonneg h1α_pos.le _)
    have hcommon_sq : d₀ ^ 2 / (μ * A k) ≤ (d₀ ^ 2 / (μ * lam_min)) * (1 - α) ^ (k - 1) := by
      rw [← div_div, ← div_div]
      exact div_mu_A_le_mul_pow hseq (div_nonneg (sq_nonneg d₀) hμ.le) hlam_min hlam hk
    refine max_le (le_of_sq_le_sq_nonneg hrhs_nn (hrhs_sq ▸ hconv.2.1.trans hcommon_sq)) ?_
    have hx_le : d₀ ^ 2 / (1 + μ * A k) ≤ d₀ ^ 2 / (μ * A k) :=
      div_le_div_of_nonneg_left (sq_nonneg d₀) (mul_pos hμ hAk) (by linarith)
    exact le_of_sq_le_sq_nonneg hrhs_nn (hrhs_sq ▸ (hconv.2.2.trans hx_le).trans hcommon_sq)
/-- Global linear convergence of approximate composite stationarity residuals when
`lam_k ≥ lam_min > 0` for all `k ≥ 1`. -/
theorem strongAHPE_linear_convergence_b {k : ℕ} (hk : 1 ≤ k) :
    v (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ H) f (ε (k + 1)) (y (k + 1)) +
        TauCeti.subdifferential (innerₗ H) g (y (k + 1)) ∧
      ‖v (k + 1)‖ ≤ ((1 + σ * Real.sqrt (1 + μ * lam_min)) /
          ((6 : ℝ) ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2) * lam_min ^ ((3 : ℝ) / 2))) *
        ‖compositeMinimizer f g - x 0‖ *
        (1 - strongAHPERateAlpha μ lam_min) ^ (((k - 1 : ℕ) : ℝ) / 2) ∧
      ε (k + 1) ≤ ((3 * σ ^ 2 * ‖compositeMinimizer f g - x 0‖ ^ 2) / (μ * lam_min ^ 2)) *
        (1 - strongAHPERateAlpha μ lam_min) ^ (k - 1) := by
  set d₀ : ℝ := ‖compositeMinimizer f g - x 0‖; set α : ℝ := strongAHPERateAlpha μ lam_min
  have hμ := hseq.mu_pos; have hAk := hseq.A_pos hk; have hσ_nn := hseq.sigma_nonneg
  have hd₀ : 0 ≤ d₀ := norm_nonneg _
  have h1α_pos : 0 < 1 - α := sub_pos.mpr (strongAHPERateAlpha_mem_Ioo hμ hlam_min).2
  have hcommon_sq : d₀ ^ 2 / (μ * A k) ≤ (d₀ ^ 2 / (μ * lam_min)) * (1 - α) ^ (k - 1) := by
    rw [← div_div, ← div_div]; exact div_mu_A_le_mul_pow hseq (by positivity) hlam_min hlam hk
  have hconv_b := strongAHPE_convergence_b hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom hseq hk
  have hlam_k1 := hlam (k + 1) (Nat.le_add_left 1 k); have hlam_k1_pos := hseq.lam_succ_pos k
  refine ⟨hconv_b.1, ?_, ?_⟩
  · have hanti := antitoneOn_one_add_mul_sqrt_div hσ_nn hμ.le
      (Set.mem_Ioi.mpr hlam_min) (Set.mem_Ioi.mpr hlam_k1_pos) hlam_k1
    have hden_eq : lam_min * Real.sqrt (μ * lam_min) =
        μ ^ ((1 : ℝ) / 2) * lam_min ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hμ.le hlam_min.le, ← mul_assoc,
        mul_comm lam_min (μ ^ ((1 : ℝ) / 2)), mul_assoc]; congr 1
      rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hlam_min, Real.rpow_one]
    have hbase : (1 + σ * Real.sqrt (1 + μ * lam (k + 1))) /
        ((6 : ℝ) ^ (-(1 : ℝ) / 2) * lam (k + 1)) ≤
        (1 + σ * Real.sqrt (1 + μ * lam_min)) / ((6 : ℝ) ^ (-(1 : ℝ) / 2) * lam_min) := by
      rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap]
      exact div_le_div_of_nonneg_right hanti (by positivity)
    have hprod_le := mul_le_mul (pow_le_pow_left₀ (by positivity) hbase 2) hcommon_sq
      (by positivity) (sq_nonneg _)
    have hrhs_eq : (((1 + σ * Real.sqrt (1 + μ * lam_min)) /
          ((6 : ℝ) ^ (-(1 : ℝ) / 2) * μ ^ ((1 : ℝ) / 2) * lam_min ^ ((3 : ℝ) / 2))) *
        d₀ * (1 - α) ^ (((k - 1 : ℕ) : ℝ) / 2)) ^ 2 =
        ((1 + σ * Real.sqrt (1 + μ * lam_min)) / ((6 : ℝ) ^ (-(1 : ℝ) / 2) * lam_min)) ^ 2 *
          ((d₀ ^ 2 / (μ * lam_min)) * (1 - α) ^ (k - 1)) := by
      rw [mul_assoc ((6 : ℝ) ^ (-(1 : ℝ) / 2)) (μ ^ ((1 : ℝ) / 2)) (lam_min ^ ((3 : ℝ) / 2)),
        ← hden_eq, mul_pow, mul_pow, div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hμ hlam_min).le, rpow_half_nat_sq h1α_pos.le (k - 1)]
      have h6_ne : (6 : ℝ) ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [h6_ne, hlam_min.ne', hμ.ne']
    refine le_of_sq_le_sq_nonneg (by positivity) ?_; rw [hrhs_eq]; exact hconv_b.2.1.trans hprod_le
  · have h1 : 3 * σ ^ 2 / lam (k + 1) ≤ 3 * σ ^ 2 / lam_min :=
      div_le_div_of_nonneg_left (by positivity) hlam_min hlam_k1
    calc ε (k + 1) ≤ (3 * σ ^ 2 / lam_min) * ((d₀ ^ 2 / (μ * lam_min)) * (1 - α) ^ (k - 1)) :=
          hconv_b.2.2.trans (mul_le_mul h1 hcommon_sq (by positivity) (by positivity))
      _ = ((3 * σ ^ 2 * d₀ ^ 2) / (μ * lam_min ^ 2)) * (1 - α) ^ (k - 1) := by
          field_simp [hμ.ne', hlam_min.ne']
end BoundedStepRates
end ConvergenceRates

/-! ### Non-degenerate exact-proximal trajectory witnesses -/
section NonVacuity
private noncomputable def exactProxQuadIter {H : Type*} [AddCommGroup H] [Module ℝ H] (x₀ : H)
    (a A : ℕ → ℝ) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let xTil := strongAHPETildeX 1 (A k) (a (k + 1)) 1 (exactProxQuadIter x₀ a A k).1
      (exactProxQuadIter x₀ a A k).2
    let yNext := (1 / 2 : ℝ) • xTil
    (strongAHPENextX 1 (A k) (A (k + 1)) (a (k + 1)) (exactProxQuadIter x₀ a A k).1 yNext yNext,
      yNext)
/-- On every nontrivial complete real inner product space `H`, there exist `f = 0`,
`g(z) = (1 / 2) * ‖z‖ ^ 2`, and an exact-proximal (`σ = 0`, `ε_k = 0`, `lam_k = 1`) trajectory
satisfying `IsStrongAHPESeq` with `0 < ‖compositeMinimizer f g - x 0‖`. -/
theorem exists_nontrivial_isStrongAHPESeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (f g : H → EReal) (x y v : ℕ → H) (lam ε a A : ℕ → ℝ),
      (∀ z : H, f z ≠ ⊥) ∧ LowerSemicontinuous f ∧ Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧
      LowerSemicontinuous g ∧ IsStronglyConvexEReal 1 g ∧ (∃ z₀ : H, f z₀ + g z₀ ≠ ⊤) ∧
      IsStrongAHPESeq f g 1 0 x y v lam ε a A ∧
      (∀ j : ℕ, 1 ≤ j → (1 : ℝ) ≤ lam j) ∧ 0 < ‖compositeMinimizer f g - x 0‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  let f : H → EReal := fun _ ↦ ((0 : ℝ) : EReal)
  let g : H → EReal := fun z ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)
  let lam : ℕ → ℝ := fun _ ↦ 1; let ε : ℕ → ℝ := fun _ ↦ 0; let A : ℕ → ℝ := strongAHPECumA 1 lam
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else strongAHPEStepA 1 (A (k - 1)) (lam k)
  let xy : ℕ → H × H := exactProxQuadIter x₀ a A
  let x : ℕ → H := fun k ↦ (xy k).1; let y : ℕ → H := fun k ↦ (xy k).2
  let v : ℕ → H := fun k ↦ if k = 0 then 0 else y k
  have hf_bot : ∀ z : H, f z ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot 0
  have hf_lsc : LowerSemicontinuous f := lowerSemicontinuous_const
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
    rintro ⟨z₁, α₁⟩ h₁ ⟨z₂, α₂⟩ h₂ p q hp hq _
    simp only [f, Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at h₁ h₂ ⊢; positivity
  have hg_lsc : LowerSemicontinuous g := (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous
  have hg_sc : IsStronglyConvexEReal 1 g := by
    rw [isStronglyConvexEReal_iff_convex_epigraph_sub_sq]
    refine ⟨one_pos, fun _ ↦ EReal.coe_ne_bot _, ?_⟩; convert hf_conv using 1; ext ⟨z, α⟩
    simp only [f, g, Set.mem_ofPred_eq, ← EReal.coe_sub, sub_self]
  have hdom : ∃ z₀ : H, f z₀ + g z₀ ≠ ⊤ := ⟨0, by simp [f, g]⟩
  have hmin_zero : compositeMinimizer f g = 0 := by
    symm; rw [eq_compositeMinimizer_iff hf_bot hf_lsc hf_conv hg_lsc hg_sc hdom, isMinOn_univ_iff]
    intro z; simp only [Pi.add_apply, f, g, ← EReal.coe_add, EReal.coe_le_coe_iff, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]; positivity
  have hseq : IsStrongAHPESeq f g 1 0 x y v lam ε a A := by
    rw [isStrongAHPESeq_def]
    refine ⟨one_pos, ⟨le_rfl, zero_le_one⟩, strongAHPECumA_zero 1 lam, fun k ↦
      ⟨one_pos, le_rfl, rfl, strongAHPECumA_succ 1 lam k, ?_, ?_, rfl⟩⟩
    · refine Set.mem_add.mpr ⟨0, ?_, y (k + 1), ?_, by simp [v]⟩
      · change 0 ∈ TauCeti.epsSubdifferential (innerₗ H) (fun _ ↦ ((0 : ℝ) : EReal)) 0 (y (k + 1))
        rw [TauCeti.mem_epsSubdifferential_coe_iff]; intro _; simp
      · change y (k + 1) ∈ TauCeti.subdifferential (innerₗ H)
          (fun z : H ↦ (((1 / 2 : ℝ) * ‖z‖ ^ 2 : ℝ) : EReal)) (y (k + 1))
        rw [TauCeti.mem_subdifferential_coe_iff]; intro z
        rw [innerₗ_apply_apply, inner_sub_left, real_inner_self_eq_norm_sq]
        linarith [norm_sub_sq_real z (y (k + 1)), sq_nonneg ‖z - y (k + 1)‖]
    · set xTil : H := strongAHPETildeX 1 (A k) (a (k + 1)) 1 (x k) (y k)
      have hv_eq : v (k + 1) = (1 / 2 : ℝ) • xTil := by
        simp [v, show y (k + 1) = (1 / 2 : ℝ) • xTil from rfl]
      have hvec : lam (k + 1) • v (k + 1) + y (k + 1) - xTil = 0 := by
        dsimp [lam]; rw [one_smul, hv_eq, show y (k + 1) = (1 / 2 : ℝ) • xTil from rfl, ← add_smul]
        norm_num
      rw [hvec]; simp [ε]
  refine ⟨f, g, x, y, v, lam, ε, a, A, hf_bot, hf_lsc, hf_conv, hg_lsc, hg_sc, hdom, hseq,
    fun _ _ ↦ le_rfl, ?_⟩
  rw [hmin_zero, zero_sub, norm_neg]; exact norm_pos_iff.mpr hx₀
/-- Concrete specialization of `exists_nontrivial_isStrongAHPESeq` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_nontrivial_isStrongAHPESeq_euclideanSpace :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → EReal) (x y v : ℕ → EuclideanSpace ℝ (Fin 2))
      (lam ε a A : ℕ → ℝ), (∀ z, f z ≠ ⊥) ∧ LowerSemicontinuous f ∧
      Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous g ∧
      IsStronglyConvexEReal 1 g ∧ (∃ z₀, f z₀ + g z₀ ≠ ⊤) ∧
      IsStrongAHPESeq f g 1 0 x y v lam ε a A ∧ (∀ j : ℕ, 1 ≤ j → (1 : ℝ) ≤ lam j) ∧
      0 < ‖compositeMinimizer f g - x 0‖ := exists_nontrivial_isStrongAHPESeq
end NonVacuity

end Papers.arxiv_2102_02045
