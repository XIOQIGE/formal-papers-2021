module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09835.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Nesterov Constant-Momentum Accelerated Gradient Descent

Unconstrained constant-momentum Nesterov Accelerated Gradient Descent (AGD) for $\alpha$-strongly
convex and $\beta$-smooth functions on `EuclideanSpace ℝ (Fin n)`, proving the potential contraction
rate $(1 - 1 / \sqrt{\beta / \alpha})^T$ and explicit iteration complexity
$T \ge \lceil \sqrt{\beta / \alpha} \log(\beta \|x_0 - x^*\|^2 / \varepsilon) \rceil$ for
`arXiv:2109.09835v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.nesterovMomentum`, `Papers.arxiv_2109_09835.nesterovStep`,
  `Papers.arxiv_2109_09835.nesterovState`, `Papers.arxiv_2109_09835.nesterovAGD`: constant
  momentum parameter $\mu = (\sqrt{\beta/\alpha} - 1)/(\sqrt{\beta/\alpha} + 1)$, one-step update,
  state sequence, and output iterate $y_T$.
* `Papers.arxiv_2109_09835.nesterovAGD_sub_le_lyapunov`,
  `Papers.arxiv_2109_09835.nesterovAGD_sub_le_norm_sq`,
  `Papers.arxiv_2109_09835.nesterovAGD_sub_le_of_iter`: Lyapunov potential contraction,
  quadratic suboptimality bound, and iteration complexity.

## Source correspondence

From `main.tex` and `appendix.tex`
(`arXiv:2109.09835v1`):
* `main.tex:536-552`, `appendix.tex:165-170`:
  `nesterovMomentum`, `nesterovStep`, `nesterovState`, `nesterovAGD`,
  `nesterovAGD_sub_le_lyapunov`, `nesterovAGD_sub_le_norm_sq`, `nesterovAGD_sub_le_of_iter`.
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2109_09835

/-- Constant Nesterov momentum $\mu = (\sqrt{\beta / \alpha} - 1) / (\sqrt{\beta / \alpha} + 1)$
for $\alpha$-strongly convex, $\beta$-smooth unconstrained minimization. -/
def nesterovMomentum (α β : ℝ) : ℝ := (Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1)

/-- Definitional unfolding of `nesterovMomentum`. -/
theorem nesterovMomentum_def (α β : ℝ) :
    nesterovMomentum α β = (Real.sqrt (β / α) - 1) / (Real.sqrt (β / α) + 1) := by rfl

/-- Single iteration of Nesterov's constant-momentum AGD on state `(x_t, y_t)`:
$y_{t+1} = x_t - \frac{1}{\beta} \nabla F(x_t)$ and $x_{t+1} = (1 + \mu) y_{t+1} - \mu y_t$. -/
def nesterovStep {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let yNext := xy.1 - (1 / β) • gradF xy.1
  let μ := nesterovMomentum α β
  ((1 + μ) • yNext - μ • xy.2, yNext)

/-- Definitional unfolding of `nesterovStep`. -/
theorem nesterovStep_def {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (xy : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    nesterovStep gradF α β xy =
      let yNext := xy.1 - (1 / β) • gradF xy.1
      let μ := nesterovMomentum α β
      ((1 + μ) • yNext - μ • xy.2, yNext) := by rfl

/-- State sequence `(x_t, y_t)` of Nesterov's constant-momentum AGD from `(xInit, xInit)`. -/
def nesterovState {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (xInit, xInit)
  | t + 1 => nesterovStep gradF α β (nesterovState gradF α β xInit t)

/-- Definitional characterization of `nesterovState`. -/
theorem nesterovState_def {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (xInit : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    nesterovState gradF α β xInit t = Nat.casesOn t (xInit, xInit)
      (fun k ↦ nesterovStep gradF α β (nesterovState gradF α β xInit k)) := by cases t <;> rfl

@[simp, grind =] theorem nesterovState_zero {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) : nesterovState gradF α β xInit 0 = (xInit, xInit) := by rfl

@[simp, grind =] theorem nesterovState_succ {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) (t : ℕ) : nesterovState gradF α β xInit (t + 1) =
      nesterovStep gradF α β (nesterovState gradF α β xInit t) := by rfl

/-- Output iterate $y_T$ of Nesterov's constant-momentum AGD after $T$ steps. -/
def nesterovAGD {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) (T : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (nesterovState gradF α β xInit T).2

/-- Definitional unfolding of `nesterovAGD`. -/
theorem nesterovAGD_def {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (xInit : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    nesterovAGD gradF α β xInit T = (nesterovState gradF α β xInit T).2 := by rfl

@[simp, grind =] theorem nesterovAGD_zero {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) : nesterovAGD gradF α β xInit 0 = xInit := by rfl

@[simp, grind =] theorem nesterovAGD_succ {n : ℕ}
    (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α β : ℝ)
    (xInit : EuclideanSpace ℝ (Fin n)) (t : ℕ) : nesterovAGD gradF α β xInit (t + 1) =
      (nesterovState gradF α β xInit t).1 -
        (1 / β) • gradF (nesterovState gradF α β xInit t).1 := by rfl

private lemma sqrt_inv_eq_one_div_sqrt {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Real.sqrt (α / β) = 1 / Real.sqrt (β / α) := by
  rw [Real.sqrt_div hα.le, Real.sqrt_div hβ.le]
  have h1 : Real.sqrt α ≠ 0 := (Real.sqrt_pos.2 hα).ne'
  have h2 : Real.sqrt β ≠ 0 := (Real.sqrt_pos.2 hβ).ne'; field_simp

private lemma nesterovMomentum_eq_sub_div_add {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    nesterovMomentum α β = (1 - Real.sqrt (α / β)) / (1 + Real.sqrt (α / β)) := by
  rw [nesterovMomentum_def, sqrt_inv_eq_one_div_sqrt hα hβ]
  have hpos : 0 < Real.sqrt (β / α) := Real.sqrt_pos.2 (div_pos hβ hα)
  have : Real.sqrt (β / α) ≠ 0 := hpos.ne'
  have : Real.sqrt (β / α) + 1 ≠ 0 := by linarith
  have : 1 + 1 / Real.sqrt (β / α) ≠ 0 := by positivity
  field_simp

private def nesterovAuxV {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α β : ℝ) (xInit : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => xInit
  | t + 1 =>
    let q := Real.sqrt (α / β); let xt := (nesterovState gradF α β xInit t).1
    (1 - q) • nesterovAuxV gradF α β xInit t + q • xt - (q / α) • gradF xt

private lemma nesterovAuxV_rel {n : ℕ} (gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (xInit : EuclideanSpace ℝ (Fin n)) : ∀ t : ℕ,
      Real.sqrt (α / β) • nesterovAuxV gradF α β xInit t =
        (1 + Real.sqrt (α / β)) • (nesterovState gradF α β xInit t).1 -
          (nesterovState gradF α β xInit t).2
  | 0 => by dsimp only [nesterovAuxV, nesterovState]; rw [add_smul, one_smul, add_sub_cancel_left]
  | t + 1 => by
    have ih := nesterovAuxV_rel gradF hα hβ xInit t
    set q := Real.sqrt (α / β)
    have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hα hβ)
    have h1q_pos : 0 < 1 + q := by linarith
    have hμ : nesterovMomentum α β = (1 - q) / (1 + q) := nesterovMomentum_eq_sub_div_add hα hβ
    have h1μ : (1 + q) * (1 + nesterovMomentum α β) = 2 := by rw [hμ]; field_simp; ring
    have hqμ : (1 + q) * nesterovMomentum α β = 1 - q := by rw [hμ]; field_simp
    have hq2 : q * (q / α) = 1 / β := by
      rw [mul_div_assoc', ← sq, Real.sq_sqrt (div_nonneg hα.le hβ.le)]; field_simp
    ext i; have ihi := congr_arg (fun z ↦ z i) ih
    simp only [nesterovAuxV, nesterovState, nesterovStep, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] at ihi ⊢
    set xt := (nesterovState gradF α β xInit t).1 i
    set yt := (nesterovState gradF α β xInit t).2 i
    set vt := nesterovAuxV gradF α β xInit t i
    set gt := gradF (nesterovState gradF α β xInit t).1 i
    calc
      q * ((1 - q) * vt + q * xt - q / α * gt)
          = (1 - q) * (q * vt) + q * q * xt - q * (q / α) * gt := by ring
      _ = (1 - q) * ((1 + q) * xt - yt) + q * q * xt - 1 / β * gt := by rw [ihi, hq2]
      _ = (2 - 1) * (xt - 1 / β * gt) - (1 - q) * yt := by ring
      _ = (1 + q) * ((1 + nesterovMomentum α β) * (xt - 1 / β * gt) -
            nesterovMomentum α β * yt) - (xt - 1 / β * gt) := by rw [← h1μ, ← hqμ]; ring

private lemma norm_combo_sq_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b : E) :
    ‖(1 - q) • a + q • b‖ ^ 2 ≤ (1 - q) * ‖a‖ ^ 2 + q * ‖b‖ ^ 2 := by
  have htri : ‖(1 - q) • a + q • b‖ ≤ (1 - q) * ‖a‖ + q * ‖b‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hq1), Real.norm_of_nonneg hq0]
  have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 htri
  have hdiff : (1 - q) * ‖a‖ ^ 2 + q * ‖b‖ ^ 2 - ((1 - q) * ‖a‖ + q * ‖b‖) ^ 2 =
      q * (1 - q) * (‖a‖ - ‖b‖) ^ 2 := by ring
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_nonneg hq0 (sub_nonneg.2 hq1)]

private lemma eq_of_fin_zero (x y : EuclideanSpace ℝ (Fin 0)) : x = y := by ext i; exact Fin.elim0 i

private lemma le_of_strongConvexOn_hasLipschitzGrad_succ {m : ℕ} {α β : ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hconv : StrongConvexOn Set.univ α F) (hsmooth : TauCeti.HasLipschitzGrad β F gradF) :
    α ≤ β := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ by have h0 := congr_arg (· 0) h; simp at h0⟩
  exact hconv.le_of_hasLipschitzGrad hsmooth

/-- **Nesterov Constant-Momentum AGD Lyapunov Contraction**: if $0 < \alpha$ and $F$ is
$\alpha$-strongly convex and $\beta$-smooth, then for every $x^*, x_0 \in \mathbb{R}^n$ and $T$,
$F(y_T) - F(x^*) \le (1 - 1 / \sqrt{\beta / \alpha})^T
  (F(x_0) - F(x^*) + \frac{\alpha}{2}\|x_0 - x^*\|^2)$. -/
theorem nesterovAGD_sub_le_lyapunov {n : ℕ} {α β : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hα : 0 < α)
    (hconv : StrongConvexOn Set.univ α F) (hsmooth : TauCeti.HasLipschitzGrad β F gradF)
    (xStar xInit : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    F (nesterovAGD gradF α β xInit T) - F xStar ≤
      (1 - 1 / Real.sqrt (β / α)) ^ T * (F xInit - F xStar + α / 2 * ‖xInit - xStar‖ ^ 2) := by
  rcases n with _ | m
  · rw [eq_of_fin_zero (nesterovAGD gradF α β xInit T) xStar, eq_of_fin_zero xInit xStar]; simp
  have hαβ : α ≤ β := le_of_strongConvexOn_hasLipschitzGrad_succ hconv hsmooth
  have hβ : 0 < β := hα.trans_le hαβ
  set q := Real.sqrt (α / β); rw [← sqrt_inv_eq_one_div_sqrt hα hβ]
  have hq_pos : 0 < q := Real.sqrt_pos.2 (div_pos hα hβ)
  have hq_le_one : q ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hβ).2 hαβ)
  have h1q_nn : 0 ≤ 1 - q := sub_nonneg.2 hq_le_one
  let Φ : ℕ → ℝ := fun t ↦ (F (nesterovState gradF α β xInit t).2 - F xStar) +
    α / 2 * ‖nesterovAuxV gradF α β xInit t - xStar‖ ^ 2
  have hstep : ∀ t : ℕ, Φ (t + 1) ≤ (1 - q) * Φ t := fun t ↦ by
    set xt := (nesterovState gradF α β xInit t).1
    set yt := (nesterovState gradF α β xInit t).2
    set vt := nesterovAuxV gradF α β xInit t
    set gt := gradF xt
    set yNext := xt - (1 / β) • gt
    set vNext := (1 - q) • vt + q • xt - (q / α) • gt
    have hdesc : F yNext ≤ F xt - 1 / (2 * β) * ‖gt‖ ^ 2 := by
      have hle := hsmooth.apply_le_add_inner_add_div_norm_sq xt yNext
      rw [show yNext - xt = -((1 / β) • gt) by dsimp only [yNext]; abel, inner_neg_right,
        real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ 1 / β)] at hle
      have hsimp : -(1 / β * ‖gt‖ ^ 2) + β / 2 * (1 / β * ‖gt‖) ^ 2 =
          -(1 / (2 * β) * ‖gt‖ ^ 2) := by have : β ≠ 0 := hβ.ne'; field_simp; ring
      linarith
    have hcvx_yt : F xt - F yt ≤ ⟪gt, xt - yt⟫_ℝ := by
      have hle := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xt) yt
      rw [show yt - xt = -(xt - yt) by abel, inner_neg_right, norm_neg] at hle
      linarith [show 0 ≤ α / 2 * ‖xt - yt‖ ^ 2 by positivity]
    have hsc_star : F xt - F xStar ≤ ⟪gt, xt - xStar⟫_ℝ - α / 2 * ‖xt - xStar‖ ^ 2 := by
      have hle := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt xt) xStar
      rw [show xStar - xt = -(xt - xStar) by abel, inner_neg_right, norm_neg] at hle; linarith
    set w := (1 - q) • (vt - xStar) + q • (xt - xStar)
    have hv_diff : vNext - xStar = w - (q / α) • gt := by
      ext i
      simp only [vNext, w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hrel : q • vt = (1 + q) • xt - yt := nesterovAuxV_rel gradF hα hβ xInit t
    have hqw : q • w = q • (xt - xStar) + (1 - q) • (xt - yt) := by
      ext i; have hi := congr_arg (fun z ↦ z i) hrel
      simp only [w, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
      calc q * ((1 - q) * (vt i - xStar i) + q * (xt i - xStar i))
          = (1 - q) * (q * vt i) - q * (1 - q) * xStar i + q * q * (xt i - xStar i) := by ring
        _ = q * (xt i - xStar i) + (1 - q) * (xt i - yt i) := by rw [hi]; ring
    have hinner_w : q * ⟪gt, w⟫_ℝ = q * ⟪gt, xt - xStar⟫_ℝ + (1 - q) * ⟪gt, xt - yt⟫_ℝ := by
      rw [← real_inner_smul_right, hqw, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
    have hnorm_vNext : α / 2 * ‖vNext - xStar‖ ^ 2 ≤
        α / 2 * ((1 - q) * ‖vt - xStar‖ ^ 2 + q * ‖xt - xStar‖ ^ 2) -
          q * ⟪gt, xt - xStar⟫_ℝ - (1 - q) * ⟪gt, xt - yt⟫_ℝ + 1 / (2 * β) * ‖gt‖ ^ 2 := by
      have hexp : ‖vNext - xStar‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * (q / α) * ⟪w, gt⟫_ℝ + (q / α) ^ 2 * ‖gt‖ ^ 2 := by
        rw [hv_diff, norm_sub_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ q / α)]; ring
      have hw_sq := mul_le_mul_of_nonneg_left
        (norm_combo_sq_le hq_pos.le hq_le_one (vt - xStar) (xt - xStar)) (by positivity : 0 ≤ α / 2)
      have hαne : α ≠ 0 := hα.ne'
      have hq2 : α / 2 * (q / α) ^ 2 = 1 / (2 * β) := by
        rw [div_pow, Real.sq_sqrt (div_nonneg hα.le hβ.le)]; field_simp
      have hmid : α / 2 * (2 * (q / α) * ⟪w, gt⟫_ℝ) = q * ⟪gt, w⟫_ℝ := by
        rw [real_inner_comm gt w]; field_simp
      have hid : α / 2 * (‖w‖ ^ 2 - 2 * (q / α) * ⟪w, gt⟫_ℝ + (q / α) ^ 2 * ‖gt‖ ^ 2) =
          α / 2 * ‖w‖ ^ 2 - α / 2 * (2 * (q / α) * ⟪w, gt⟫_ℝ) +
            (α / 2 * (q / α) ^ 2) * ‖gt‖ ^ 2 := by ring
      rw [hexp, hid, hmid, hq2, hinner_w]; linarith
    have hcomb1 := mul_le_mul_of_nonneg_left hcvx_yt h1q_nn
    have hcomb2 := mul_le_mul_of_nonneg_left hsc_star hq_pos.le
    change (F yNext - F xStar) + α / 2 * ‖vNext - xStar‖ ^ 2 ≤
      (1 - q) * ((F yt - F xStar) + α / 2 * ‖vt - xStar‖ ^ 2)
    linarith
  have hind : ∀ t : ℕ, Φ t ≤ (1 - q) ^ t * Φ 0 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      exact (hstep t).trans ((mul_le_mul_of_nonneg_left ih h1q_nn).trans_eq
        (by rw [pow_succ']; ring))
  have hT := hind T; dsimp only [Φ, nesterovState, nesterovAuxV] at hT; rw [nesterovAGD_def]
  linarith [show 0 ≤ α / 2 * ‖nesterovAuxV gradF α β xInit T - xStar‖ ^ 2 by positivity]

/-- Quadratic-bound corollary of `nesterovAGD_sub_le_lyapunov` at a global minimizer $x^*$:
$F(y_T) - F(x^*) \le (1 - 1 / \sqrt{\beta / \alpha})^T \beta \|x_0 - x^*\|^2$. -/
theorem nesterovAGD_sub_le_norm_sq {n : ℕ} {α β : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hα : 0 < α)
    (hconv : StrongConvexOn Set.univ α F) (hsmooth : TauCeti.HasLipschitzGrad β F gradF)
    (hmin : IsMinOn F Set.univ xStar) (xInit : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    F (nesterovAGD gradF α β xInit T) - F xStar ≤
      (1 - 1 / Real.sqrt (β / α)) ^ T * (β * ‖xInit - xStar‖ ^ 2) := by
  rcases n with _ | m
  · rw [eq_of_fin_zero (nesterovAGD gradF α β xInit T) xStar, eq_of_fin_zero xInit xStar]; simp
  have hαβ : α ≤ β := le_of_strongConvexOn_hasLipschitzGrad_succ hconv hsmooth
  have hlyap := nesterovAGD_sub_le_lyapunov hα hconv hsmooth xStar xInit T
  have hquad := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin xInit
  have hinit : F xInit - F xStar + α / 2 * ‖xInit - xStar‖ ^ 2 ≤ β * ‖xInit - xStar‖ ^ 2 := by
    nlinarith [sq_nonneg ‖xInit - xStar‖]
  have hβ : 0 < β := hα.trans_le hαβ
  have h1q : 0 ≤ 1 - 1 / Real.sqrt (β / α) := by
    rw [← sqrt_inv_eq_one_div_sqrt hα hβ]
    exact sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hβ).2 hαβ))
  exact hlyap.trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg h1q T))

/-- **Nesterov AGD Iteration Complexity**: for $0 < \alpha$ and $0 < \varepsilon$, if $F$ is
$\alpha$-strongly convex and $\beta$-smooth with global minimizer $x^*$ and
$T \ge \lceil \sqrt{\beta / \alpha} \log(\beta \|x_0 - x^*\|^2 / \varepsilon) \rceil$, then
$F(y_T) - F(x^*) \le \varepsilon$. -/
theorem nesterovAGD_sub_le_of_iter {n : ℕ} {α β ε : ℝ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xStar xInit : EuclideanSpace ℝ (Fin n)} {T : ℕ} (hα : 0 < α) (hε : 0 < ε)
    (hconv : StrongConvexOn Set.univ α F) (hsmooth : TauCeti.HasLipschitzGrad β F gradF)
    (hmin : IsMinOn F Set.univ xStar)
    (hT : Nat.ceil (Real.sqrt (β / α) * Real.log (β * ‖xInit - xStar‖ ^ 2 / ε)) ≤ T) :
    F (nesterovAGD gradF α β xInit T) - F xStar ≤ ε := by
  rcases n with _ | m
  · rw [eq_of_fin_zero (nesterovAGD gradF α β xInit T) xStar, sub_self]; exact hε.le
  have hαβ : α ≤ β := le_of_strongConvexOn_hasLipschitzGrad_succ hconv hsmooth
  have hβ : 0 < β := hα.trans_le hαβ
  have hrate := nesterovAGD_sub_le_norm_sq hα hconv hsmooth hmin xInit T
  set q := 1 / Real.sqrt (β / α)
  have hq_eq : q = Real.sqrt (α / β) := (sqrt_inv_eq_one_div_sqrt hα hβ).symm
  have hq_pos : 0 < q := by rw [hq_eq]; exact Real.sqrt_pos.2 (div_pos hα hβ)
  have h1q_nn : 0 ≤ 1 - q := by
    rw [hq_eq]; exact sub_nonneg.2 (Real.sqrt_le_one.2 ((div_le_one hβ).2 hαβ))
  set M := β * ‖xInit - xStar‖ ^ 2
  have hM_nn : 0 ≤ M := by positivity
  by_cases hMε : M ≤ ε
  · exact hrate.trans ((mul_le_of_le_one_left hM_nn (pow_le_one₀ h1q_nn (by linarith))).trans hMε)
  · push Not at hMε
    set ratio := M / ε
    have hratio_pos : 0 < ratio := zero_lt_one.trans ((one_lt_div hε).2 hMε)
    have hceil : Real.sqrt (β / α) * Real.log ratio ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hT)
    have hlog : Real.log ratio ≤ (T : ℝ) * q := by
      have hprod : Real.sqrt (β / α) * q = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.2 (div_pos hβ hα)).ne'
      calc Real.log ratio = Real.sqrt (β / α) * Real.log ratio * q := by
            rw [mul_right_comm, hprod, one_mul]
        _ ≤ (T : ℝ) * q := mul_le_mul_of_nonneg_right hceil hq_pos.le
    have hexp_step : (1 - q) ^ T ≤ Real.exp (-(T : ℝ) * q) :=
      (pow_le_pow_left₀ h1q_nn (by linarith [Real.add_one_le_exp (-q)] : 1 - q ≤ Real.exp (-q))
        T).trans_eq (by rw [← Real.exp_nat_mul, mul_neg, neg_mul])
    have hexp_le : Real.exp (-(T : ℝ) * q) ≤ ratio⁻¹ := by
      rw [← Real.exp_log hratio_pos, ← Real.exp_neg]; exact Real.exp_le_exp.2 (by linarith)
    have hfin : ratio⁻¹ * M = ε := by
      dsimp only [ratio]; have : M ≠ 0 := (hε.trans hMε).ne'; field_simp
    exact hrate.trans ((mul_le_mul_of_nonneg_right (hexp_step.trans hexp_le) hM_nn).trans_eq hfin)

end Papers.arxiv_2109_09835

end
