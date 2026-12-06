module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer McDonald, Yingnan Cui, Joseph E.
   Gaudio, Anuradha M. Annaswamy, "A High-order Tuner for Accelerated Learning and Control",
   arXiv:2103.12868 (v1), https://arxiv.org/abs/2103.12868. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12868.Algorithm

/-!
# Deterministic One-Step Lyapunov Increment Algebra for the High-Order Tuner

This module establishes the exact algebraic expansion and deterministic upper bounds for the
one-step Lyapunov increment `V(θ_{k+1}, ϑ_{k+1}) - V(θ_k, ϑ_k)` of the regularized high-order
tuner (`Algorithm 1` of McDonald, Cui, Gaudio, and Annaswamy, `arXiv:2103.12868v1`).

## Main declarations

* `Papers.arxiv_2103_12868.noiseLinFactor`, `noiseLinearCoeff`, `noiseQuadCoeff`: the exact
  regressor-dependent linear-in-noise multiplier and the uniform linear and quadratic noise
  coefficients arising in the one-step Lyapunov increment expansion.
* `Papers.arxiv_2103_12868.abs_noiseLinFactor_le`, `noiseLinearCoeff_mul_le`: uniform bounds
  relating `noiseLinFactor` and `noiseLinearCoeff * dMax` to `driftC2` and `driftC4`.
* `Papers.arxiv_2103_12868.lyapV_step_le`, `lyapV_step_abs_le`: deterministic one-step Lyapunov
  increment inequalities for admissible high-order tuner gains.

## Source correspondence

* `arXiv:2103.12868v1` (`main.tex`), Appendix (`Section 6`, `main.tex:379–855`) and `Eq. (18)`
  (`main.tex:217–223`).
-/

public section

namespace Papers.arxiv_2103_12868

noncomputable section

open scoped InnerProductSpace

/-! ## 1. Deterministic One-Step Lyapunov Increment Bound -/

section DeterministicDrift

variable {N : ℕ}

/-- Exact `φ`-dependent linear-in-`η` multiplier in the one-step Lyapunov increment expansion. -/
@[nolint defsWithUnderscore]
def noiseLinFactor (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let nf := normFactor φ
  let s := ‖φ‖ ^ 2
  let a0 := (θ - ϑ) - ((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ -
    (p.γ * p.β * p.μ) • (θ - θ₀)
  ((2 * (1 - p.β) * (1 - p.γ * s / nf) - 2 * p.γ * (1 - p.β) * s / nf -
      4 * (1 - (3 / 2 : ℝ) * p.β) + 2 * p.γ * p.β ^ 2 * s / nf -
      4 * p.μ * p.γ * (1 - p.β)) / nf) * ⟪a0, φ⟫_ℝ +
    ((2 * (1 - p.γ * s / nf) - 2 * p.γ * s / nf - 4 * p.μ * p.γ) / nf) *
      ⟪ϑ - θStar, φ⟫_ℝ +
    (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * ⟪θ - θStar, φ⟫_ℝ -
    (4 * p.μ * p.γ / nf) * ⟪θStar - θ₀, φ⟫_ℝ

theorem noiseLinFactor_def (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    noiseLinFactor p φ θStar θ₀ θ ϑ =
      let nf := normFactor φ
      let s := ‖φ‖ ^ 2
      let a0 := (θ - ϑ) - ((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ -
        (p.γ * p.β * p.μ) • (θ - θ₀)
      ((2 * (1 - p.β) * (1 - p.γ * s / nf) - 2 * p.γ * (1 - p.β) * s / nf -
          4 * (1 - (3 / 2 : ℝ) * p.β) + 2 * p.γ * p.β ^ 2 * s / nf -
          4 * p.μ * p.γ * (1 - p.β)) / nf) * ⟪a0, φ⟫_ℝ +
        ((2 * (1 - p.γ * s / nf) - 2 * p.γ * s / nf - 4 * p.μ * p.γ) / nf) *
          ⟪ϑ - θStar, φ⟫_ℝ +
        (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * ⟪θ - θStar, φ⟫_ℝ -
        (4 * p.μ * p.γ / nf) * ⟪θStar - θ₀, φ⟫_ℝ := by
  unfold noiseLinFactor; rfl

/-- Uniform `φ`-independent linear noise coefficient bounding `|noiseLinFactor|`. -/
@[nolint defsWithUnderscore]
def noiseLinearCoeff (p : HotParams) (θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let _ := p
  (13177 / 3072 : ℝ) * ‖θ - ϑ‖ + (26041 / 3072 : ℝ) * ‖ϑ - θStar‖ +
    (67 / 256 : ℝ) * ‖θ₀‖ + (1 / 8 : ℝ) * ‖θStar - θ₀‖ + (15001 / 1536 : ℝ) * ‖θStar‖

theorem noiseLinearCoeff_def (p : HotParams) (θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    noiseLinearCoeff p θStar θ₀ θ ϑ =
      (13177 / 3072 : ℝ) * ‖θ - ϑ‖ + (26041 / 3072 : ℝ) * ‖ϑ - θStar‖ +
        (67 / 256 : ℝ) * ‖θ₀‖ + (1 / 8 : ℝ) * ‖θStar - θ₀‖ + (15001 / 1536 : ℝ) * ‖θStar‖ := by
  unfold noiseLinearCoeff; rfl

/-- Nonnegativity of `noiseLinearCoeff`. -/
theorem noiseLinearCoeff_nonneg (p : HotParams) (θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    0 ≤ noiseLinearCoeff p θStar θ₀ θ ϑ := by
  rw [noiseLinearCoeff_def]; positivity

/-- Uniform `φ`-independent quadratic noise coefficient in the one-step Lyapunov bound. -/
@[nolint defsWithUnderscore]
def noiseQuadCoeff (p : HotParams) : ℝ :=
  4 * p.γ * p.β * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) * p.γ * p.β + 2 * p.γ

theorem noiseQuadCoeff_def (p : HotParams) :
    noiseQuadCoeff p =
      4 * p.γ * p.β * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) * p.γ * p.β + 2 * p.γ := by
  unfold noiseQuadCoeff; rfl

/-- Nonnegativity of `noiseQuadCoeff` under admissibility. -/
theorem noiseQuadCoeff_nonneg {p : HotParams} (hp : p.IsAdmissible) : 0 ≤ noiseQuadCoeff p := by
  rw [noiseQuadCoeff_def]
  have hγ := hp.γ_pos.le; have hβ := hp.β_pos.le; have h1β := hp.one_sub_β_pos.le
  positivity

private lemma abs_inner_div_normFactor_le (v φ : EuclideanSpace ℝ (Fin N)) :
    |⟪v, φ⟫_ℝ| / normFactor φ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  have hnf := normFactor_pos φ
  calc |⟪v, φ⟫_ℝ| / normFactor φ
      ≤ (‖v‖ * ‖φ‖) / normFactor φ :=
        div_le_div_of_nonneg_right (abs_real_inner_le_norm v φ) hnf.le
      _ = ‖v‖ * (‖φ‖ / normFactor φ) := by ring
      _ ≤ ‖v‖ * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_div_normFactor_le_half φ) (norm_nonneg v)
      _ = (1 / 2 : ℝ) * ‖v‖ := by ring

private lemma abs_inner_phi_prod_le (x y φ : EuclideanSpace ℝ (Fin N)) :
    |⟪x, φ⟫_ℝ * ⟪y, φ⟫_ℝ| / normFactor φ ≤ ‖x‖ * ‖y‖ := by
  have hnf := normFactor_pos φ
  calc |⟪x, φ⟫_ℝ * ⟪y, φ⟫_ℝ| / normFactor φ
      = (|⟪x, φ⟫_ℝ| * |⟪y, φ⟫_ℝ|) / normFactor φ := by rw [abs_mul]
      _ ≤ ((‖x‖ * ‖φ‖) * (‖y‖ * ‖φ‖)) / normFactor φ :=
        div_le_div_of_nonneg_right
          (mul_le_mul (abs_real_inner_le_norm x φ) (abs_real_inner_le_norm y φ)
            (abs_nonneg _) (by positivity)) hnf.le
      _ = (‖x‖ * ‖y‖) * (‖φ‖ ^ 2 / normFactor φ) := by ring
      _ ≤ (‖x‖ * ‖y‖) * 1 :=
        mul_le_mul_of_nonneg_left (norm_sq_div_normFactor_le_one φ) (by positivity)
      _ = ‖x‖ * ‖y‖ := by ring

private lemma noiseLin_cA_bound {μ β γ q : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 16)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let cA := 2 * (1 - β) * (1 - γ * q) - 2 * γ * (1 - β) * q -
      4 * (1 - (3 / 2 : ℝ) * β) + 2 * γ * β ^ 2 * q - 4 * μ * γ * (1 - β)
    |cA| / 2 ≤ 5 / 4 ∧ |cA| / 2 + ((|cA| / 2) * (γ * β) + γ * β ^ 2) ≤ 89 / 64 := by
  intro cA
  have hcA_id : cA = (4 * β - 2) - 4 * γ * q * (1 - β) +
      2 * γ * β ^ 2 * q - 4 * μ * γ * (1 - β) := by dsimp [cA]; ring
  have h1β : 0 ≤ 1 - β := by linarith only [hβ1]
  have hγq : 0 ≤ γ * q ∧ γ * q ≤ 1 / 16 := ⟨by positivity, by nlinarith only [hγ0, hγ1, hq0, hq1]⟩
  have hγβ : 0 ≤ γ * β ∧ γ * β ≤ 1 / 16 := ⟨by positivity, by nlinarith only [hγ0, hγ1, hβ0, hβ1]⟩
  have hμγ : 0 ≤ μ * γ ∧ μ * γ ≤ 1 / 16 := ⟨by positivity, by nlinarith only [hμ0, hμ1, hγ0, hγ1]⟩
  have hβ2 : 0 ≤ β ^ 2 ∧ β ^ 2 ≤ 1 := ⟨sq_nonneg β, by nlinarith only [hβ0, hβ1]⟩
  have hγβ2 : 0 ≤ γ * β ^ 2 ∧ γ * β ^ 2 ≤ 1 / 16 :=
    ⟨by positivity, by nlinarith only [hγ0, hγ1, hβ2.1, hβ2.2]⟩
  have hta : 0 ≤ 4 * γ * q * (1 - β) ∧ 4 * γ * q * (1 - β) ≤ 1 / 4 :=
    ⟨by positivity, by nlinarith only [hγq.1, hγq.2, h1β, hβ0]⟩
  have htb : 0 ≤ 2 * γ * β ^ 2 * q ∧ 2 * γ * β ^ 2 * q ≤ 1 / 8 :=
    ⟨by positivity, by nlinarith only [hγβ2.1, hγβ2.2, hq0, hq1]⟩
  have htc : 0 ≤ 4 * μ * γ * (1 - β) ∧ 4 * μ * γ * (1 - β) ≤ 1 / 4 :=
    ⟨by positivity, by nlinarith only [hμγ.1, hμγ.2, h1β, hβ0]⟩
  have hcA : |cA| ≤ 5 / 2 := by
    rw [hcA_id, abs_le]
    constructor <;> linarith only [hta.1, hta.2, htb.1, htb.2, htc.1, htc.2, hβ0, hβ1]
  exact ⟨by linarith only [hcA], by nlinarith only [hcA, abs_nonneg cA, hγβ.1, hγβ.2, hγβ2.2]⟩

private lemma a0_norm_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    ‖(θ - ϑ) - ((p.γ * p.β / normFactor φ) * ⟪θ - θStar, φ⟫_ℝ) • φ -
        (p.γ * p.β * p.μ) • (θ - θ₀)‖ ≤
      ‖θ‖ + (1 / 16 : ℝ) * ‖θ₀‖ + ‖ϑ‖ + (p.γ * p.β) * ‖θ - θStar‖ := by
  set nf := normFactor φ
  have hnf_pos : 0 < nf := normFactor_pos φ
  have hs_div : ‖φ‖ ^ 2 / nf ≤ 1 := norm_sq_div_normFactor_le_one φ
  have hγ_pos := hp.γ_pos; have hγ_lt := hp.γ_lt_one_div_sixteen
  have hβ_pos := hp.β_pos; have hβ_lt := hp.β_lt_one
  have hμ_pos := hp.μ_pos; have hμ_lt := hp.μ_lt_one
  have hr_nn : 0 ≤ p.γ * p.β * p.μ := by positivity
  have hγβ_le : p.γ * p.β ≤ 1 / 16 := by nlinarith only [hγ_pos, hγ_lt, hβ_pos, hβ_lt]
  have hr_le : p.γ * p.β * p.μ ≤ 1 / 16 := by nlinarith only [hγβ_le, hμ_pos, hμ_lt]
  have hdecomp :
      (θ - ϑ) - ((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ - (p.γ * p.β * p.μ) • (θ - θ₀) =
        ((1 - p.γ * p.β * p.μ) • θ + (p.γ * p.β * p.μ) • θ₀ - ϑ) -
          ((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ := by
    ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
  have hshift :
      ‖(1 - p.γ * p.β * p.μ) • θ + (p.γ * p.β * p.μ) • θ₀ - ϑ‖ ≤
        ‖θ‖ + (1 / 16 : ℝ) * ‖θ₀‖ + ‖ϑ‖ := by
    calc ‖(1 - p.γ * p.β * p.μ) • θ + (p.γ * p.β * p.μ) • θ₀ - ϑ‖
        ≤ ‖(1 - p.γ * p.β * p.μ) • θ + (p.γ * p.β * p.μ) • θ₀‖ + ‖ϑ‖ := norm_sub_le _ _
        _ ≤ ‖(1 - p.γ * p.β * p.μ) • θ‖ + ‖(p.γ * p.β * p.μ) • θ₀‖ + ‖ϑ‖ := by
          linarith only [norm_add_le ((1 - p.γ * p.β * p.μ) • θ) ((p.γ * p.β * p.μ) • θ₀)]
        _ = (1 - p.γ * p.β * p.μ) * ‖θ‖ + (p.γ * p.β * p.μ) * ‖θ₀‖ + ‖ϑ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith only [hr_le]), abs_of_nonneg hr_nn]
        _ ≤ ‖θ‖ + (1 / 16 : ℝ) * ‖θ₀‖ + ‖ϑ‖ := by
          nlinarith only [hr_nn, hr_le, norm_nonneg θ, norm_nonneg θ₀]
  have hgrad :
      ‖((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ‖ ≤ (p.γ * p.β) * ‖θ - θStar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_nonneg (mul_nonneg hγ_pos.le hβ_pos.le), abs_of_pos hnf_pos]
    calc (p.γ * p.β / nf) * |⟪θ - θStar, φ⟫_ℝ| * ‖φ‖
        ≤ (p.γ * p.β / nf) * (‖θ - θStar‖ * ‖φ‖) * ‖φ‖ := by
          gcongr; exact abs_real_inner_le_norm (θ - θStar) φ
        _ = (p.γ * p.β) * ‖θ - θStar‖ * (‖φ‖ ^ 2 / nf) := by ring
        _ ≤ (p.γ * p.β) * ‖θ - θStar‖ * 1 := by gcongr
        _ = (p.γ * p.β) * ‖θ - θStar‖ := by ring
  rw [hdecomp]
  exact (norm_sub_le _ _).trans (by linarith only [hshift, hgrad])

/-- Uniform upper bound `|noiseLinFactor p φ θStar θ₀ θ ϑ| ≤ noiseLinearCoeff p θStar θ₀ θ ϑ`
for admissible gains `p`. -/
theorem abs_noiseLinFactor_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    |noiseLinFactor p φ θStar θ₀ θ ϑ| ≤ noiseLinearCoeff p θStar θ₀ θ ϑ := by
  rw [noiseLinFactor_def, noiseLinearCoeff_def]
  dsimp only
  have hnf_pos : 0 < normFactor φ := normFactor_pos φ
  have hq0 : 0 ≤ ‖φ‖ ^ 2 / normFactor φ := div_nonneg (sq_nonneg _) hnf_pos.le
  have hq1 : ‖φ‖ ^ 2 / normFactor φ ≤ 1 := norm_sq_div_normFactor_le_one φ
  have hγ_pos := hp.γ_pos; have hγ_lt := hp.γ_lt_one_div_sixteen
  have hβ_pos := hp.β_pos; have hμ_pos := hp.μ_pos; have hμ_lt := hp.μ_lt_one
  obtain ⟨hα_le, hακ_le⟩ := noiseLin_cA_bound hμ_pos hμ_lt hβ_pos hp.β_lt_one hγ_pos hγ_lt hq0 hq1
  have hq_assoc : p.γ * (‖φ‖ ^ 2 / normFactor φ) = p.γ * ‖φ‖ ^ 2 / normFactor φ :=
    (mul_div_assoc _ _ _).symm
  simp only [hq_assoc] at hα_le hακ_le
  generalize hcA_def :
    (2 * (1 - p.β) * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) -
      2 * p.γ * (1 - p.β) * ‖φ‖ ^ 2 / normFactor φ - 4 * (1 - (3 / 2 : ℝ) * p.β) +
      2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ - 4 * p.μ * p.γ * (1 - p.β)) = cA
    at hα_le hακ_le ⊢
  generalize ha0_def :
    ((θ - ϑ) - ((p.γ * p.β / normFactor φ) * ⟪θ - θStar, φ⟫_ℝ) • φ -
      (p.γ * p.β * p.μ) • (θ - θ₀)) = a0
  have ha0_norm : ‖a0‖ ≤ ‖θ‖ + (1 / 16 : ℝ) * ‖θ₀‖ + ‖ϑ‖ + (p.γ * p.β) * ‖θ - θStar‖ := by
    rw [← ha0_def]; exact a0_norm_le hp φ θStar θ₀ θ ϑ
  have hcB_abs : |2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) -
      2 * p.γ * ‖φ‖ ^ 2 / normFactor φ - 4 * p.μ * p.γ| ≤ 2 := by
    have hγq : p.γ * ‖φ‖ ^ 2 / normFactor φ ≤ 1 / 16 := by
      rw [← hq_assoc]; nlinarith only [hγ_pos, hγ_lt, hq0, hq1]
    have hγq0 : 0 ≤ p.γ * ‖φ‖ ^ 2 / normFactor φ := by positivity
    have hμγ : p.μ * p.γ ≤ 1 / 16 := by nlinarith only [hμ_pos, hμ_lt, hγ_pos, hγ_lt]
    have hμγ0 : 0 ≤ p.μ * p.γ := by positivity
    have hrew : 2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) -
        2 * p.γ * ‖φ‖ ^ 2 / normFactor φ - 4 * p.μ * p.γ =
        2 - 4 * (p.γ * ‖φ‖ ^ 2 / normFactor φ) - 4 * (p.μ * p.γ) := by ring
    rw [hrew, abs_le]; constructor <;> linarith only [hγq, hγq0, hμγ, hμγ0]
  have ht1 : |(cA / normFactor φ) * ⟪a0, φ⟫_ℝ| ≤ (|cA| / 2) * ‖a0‖ := by
    rw [abs_mul, abs_div, abs_of_pos hnf_pos]
    calc |cA| / normFactor φ * |⟪a0, φ⟫_ℝ| = |cA| * (|⟪a0, φ⟫_ℝ| / normFactor φ) := by ring
        _ ≤ |cA| * ((1 / 2 : ℝ) * ‖a0‖) :=
          mul_le_mul_of_nonneg_left (abs_inner_div_normFactor_le a0 φ) (abs_nonneg cA)
        _ = (|cA| / 2) * ‖a0‖ := by ring
  have ht2 :
      |((2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) - 2 * p.γ * ‖φ‖ ^ 2 / normFactor φ -
          4 * p.μ * p.γ) / normFactor φ) * ⟪ϑ - θStar, φ⟫_ℝ| ≤ ‖ϑ - θStar‖ := by
    rw [abs_mul, abs_div, abs_of_pos hnf_pos]
    calc _ = |2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) -
            2 * p.γ * ‖φ‖ ^ 2 / normFactor φ - 4 * p.μ * p.γ| *
          (|⟪ϑ - θStar, φ⟫_ℝ| / normFactor φ) := by ring
        _ ≤ 2 * ((1 / 2 : ℝ) * ‖ϑ - θStar‖) :=
          mul_le_mul hcB_abs (abs_inner_div_normFactor_le (ϑ - θStar) φ)
            (div_nonneg (abs_nonneg _) hnf_pos.le) (by norm_num)
        _ = ‖ϑ - θStar‖ := by ring
  have ht3 :
      |(2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * ⟪θ - θStar, φ⟫_ℝ| ≤
        (p.γ * p.β ^ 2) * ‖θ - θStar‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * |⟪θ - θStar, φ⟫_ℝ|
        = 2 * p.γ * p.β ^ 2 * (‖φ‖ ^ 2 / normFactor φ) *
            (|⟪θ - θStar, φ⟫_ℝ| / normFactor φ) := by ring
        _ ≤ 2 * p.γ * p.β ^ 2 * 1 * ((1 / 2 : ℝ) * ‖θ - θStar‖) := by
          gcongr; exact abs_inner_div_normFactor_le (θ - θStar) φ
        _ = (p.γ * p.β ^ 2) * ‖θ - θStar‖ := by ring
  have ht4 :
      |(4 * p.μ * p.γ / normFactor φ) * ⟪θStar - θ₀, φ⟫_ℝ| ≤ (1 / 8 : ℝ) * ‖θStar - θ₀‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc (4 * p.μ * p.γ / normFactor φ) * |⟪θStar - θ₀, φ⟫_ℝ|
        = 4 * p.μ * p.γ * (|⟪θStar - θ₀, φ⟫_ℝ| / normFactor φ) := by ring
        _ ≤ 4 * 1 * (1 / 16 : ℝ) * ((1 / 2 : ℝ) * ‖θStar - θ₀‖) := by
          gcongr; exact abs_inner_div_normFactor_le (θStar - θ₀) φ
        _ = (1 / 8 : ℝ) * ‖θStar - θ₀‖ := by ring
  set α := |cA| / 2
  set κ := α * (p.γ * p.β) + p.γ * p.β ^ 2
  have hcA_eq' :
      2 * (1 - p.β) * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) -
          2 * p.γ * (1 - p.β) * (‖φ‖ ^ 2 / normFactor φ) - 4 * (1 - (3 / 2 : ℝ) * p.β) +
        2 * p.γ * p.β ^ 2 * (‖φ‖ ^ 2 / normFactor φ) - 4 * p.μ * p.γ * (1 - p.β) = cA := by
    rw [← hcA_def]; ring
  rw [hcA_eq'] at hα_le hακ_le
  have hα0 : 0 ≤ α := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have htri :
      |(cA / normFactor φ) * ⟪a0, φ⟫_ℝ +
          ((2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) - 2 * p.γ * ‖φ‖ ^ 2 / normFactor φ -
            4 * p.μ * p.γ) / normFactor φ) * ⟪ϑ - θStar, φ⟫_ℝ +
          (2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * ⟪θ - θStar, φ⟫_ℝ -
          (4 * p.μ * p.γ / normFactor φ) * ⟪θStar - θ₀, φ⟫_ℝ| ≤
        α * (‖θ‖ + (1 / 16 : ℝ) * ‖θ₀‖ + ‖ϑ‖) + κ * ‖θ - θStar‖ +
          ‖ϑ - θStar‖ + (1 / 8 : ℝ) * ‖θStar - θ₀‖ := by
    have h1 := abs_sub
      ((cA / normFactor φ) * ⟪a0, φ⟫_ℝ +
        ((2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) - 2 * p.γ * ‖φ‖ ^ 2 / normFactor φ -
          4 * p.μ * p.γ) / normFactor φ) * ⟪ϑ - θStar, φ⟫_ℝ +
        (2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * ⟪θ - θStar, φ⟫_ℝ)
      ((4 * p.μ * p.γ / normFactor φ) * ⟪θStar - θ₀, φ⟫_ℝ)
    have h2 := abs_add_le
      ((cA / normFactor φ) * ⟪a0, φ⟫_ℝ +
        ((2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) - 2 * p.γ * ‖φ‖ ^ 2 / normFactor φ -
          4 * p.μ * p.γ) / normFactor φ) * ⟪ϑ - θStar, φ⟫_ℝ)
      ((2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * ⟪θ - θStar, φ⟫_ℝ)
    have h3 := abs_add_le ((cA / normFactor φ) * ⟪a0, φ⟫_ℝ)
      (((2 * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) - 2 * p.γ * ‖φ‖ ^ 2 / normFactor φ -
        4 * p.μ * p.γ) / normFactor φ) * ⟪ϑ - θStar, φ⟫_ℝ)
    have hmul := mul_le_mul_of_nonneg_left ha0_norm hα0
    dsimp [κ]; linarith only [h1, h2, h3, ht1, ht2, ht3, ht4, hmul]
  have hθ_tri : ‖θ‖ ≤ ‖θ - ϑ‖ + ‖ϑ‖ := by simpa [sub_add_cancel] using norm_add_le (θ - ϑ) ϑ
  have hϑ_tri : ‖ϑ‖ ≤ ‖ϑ - θStar‖ + ‖θStar‖ := by
    simpa [sub_add_cancel] using norm_add_le (ϑ - θStar) θStar
  have hθStar_tri : ‖θ - θStar‖ ≤ ‖θ - ϑ‖ + ‖ϑ - θStar‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (θ - ϑ) (ϑ - θStar)
  have h1 : α * ‖θ‖ ≤ α * ‖θ - ϑ‖ + α * ‖ϑ‖ := by nlinarith only [hα0, hθ_tri]
  have h2 : (2 * α) * ‖ϑ‖ ≤ (2 * α) * ‖ϑ - θStar‖ + (2 * α) * ‖θStar‖ := by
    nlinarith only [hα0, hϑ_tri]
  have h3 : κ * ‖θ - θStar‖ ≤ κ * ‖θ - ϑ‖ + κ * ‖ϑ - θStar‖ := by nlinarith only [hκ0, hθStar_tri]
  have h4 : (α * (1 / 16 : ℝ)) * ‖θ₀‖ ≤ (67 / 256 : ℝ) * ‖θ₀‖ := by
    dsimp [α]; nlinarith only [hα_le, norm_nonneg θ₀]
  have h5 : (2 * α) * ‖θStar‖ ≤ (15001 / 1536 : ℝ) * ‖θStar‖ := by
    dsimp [α]; nlinarith only [hα_le, norm_nonneg θStar]
  have h6 : (2 * α + κ + 1) * ‖ϑ - θStar‖ ≤ (26041 / 3072 : ℝ) * ‖ϑ - θStar‖ := by
    dsimp [α, κ]; nlinarith only [hα_le, hακ_le, norm_nonneg (ϑ - θStar)]
  have h7 : (α + κ) * ‖θ - ϑ‖ ≤ (13177 / 3072 : ℝ) * ‖θ - ϑ‖ := by
    dsimp [α, κ]; nlinarith only [hακ_le, norm_nonneg (θ - ϑ)]
  linarith only [htri, h1, h2, h3, h4, h5, h6, h7]

/-- Bounding `noiseLinearCoeff * dMax` in terms of `driftC2 dMax * Real.sqrt V + driftC4 dMax`. -/
theorem noiseLinearCoeff_mul_le {p : HotParams} (hp : p.IsAdmissible) {dMax : ℝ}
    (hd : 0 ≤ dMax) (θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) :
    noiseLinearCoeff p θStar θ₀ θ ϑ * dMax ≤
      driftC2 dMax * Real.sqrt (lyapV p θStar θ ϑ) + driftC4 dMax θStar θ₀ := by
  rw [noiseLinearCoeff_def, driftC2_def, driftC4_def]
  set V := lyapV p θStar θ ϑ
  have h1 := norm_theta_sub_vartheta_le hp.γ_pos θStar θ ϑ
  have h2 := norm_vartheta_sub_thetaStar_le hp.γ_pos θStar θ ϑ
  have hsqrt_prod : Real.sqrt (p.γ * V) ≤ (1 / 4 : ℝ) * Real.sqrt V := by
    rw [Real.sqrt_mul hp.γ_pos.le V]
    exact mul_le_mul_of_nonneg_right hp.sqrt_γ_lt_one_fourth.le (Real.sqrt_nonneg V)
  have h1' : ‖θ - ϑ‖ ≤ (1 / 4 : ℝ) * Real.sqrt V := h1.trans hsqrt_prod
  have h2' : ‖ϑ - θStar‖ ≤ (1 / 4 : ℝ) * Real.sqrt V := h2.trans hsqrt_prod
  calc ((13177 / 3072 : ℝ) * ‖θ - ϑ‖ + (26041 / 3072 : ℝ) * ‖ϑ - θStar‖ +
          (67 / 256 : ℝ) * ‖θ₀‖ + (1 / 8 : ℝ) * ‖θStar - θ₀‖ + (15001 / 1536 : ℝ) * ‖θStar‖) *
        dMax
      ≤ ((19609 / 6144 : ℝ) * Real.sqrt V +
          (67 / 256 : ℝ) * ‖θ₀‖ + (1 / 8 : ℝ) * ‖θStar - θ₀‖ + (15001 / 1536 : ℝ) * ‖θStar‖) *
        dMax := by gcongr; linarith only [h1', h2']
      _ = (19609 / 6144 : ℝ) * dMax * Real.sqrt V +
          ((67 / 256 : ℝ) * dMax * ‖θ₀‖ + (1 / 8 : ℝ) * dMax * ‖θStar - θ₀‖ +
            (15001 / 1536 : ℝ) * dMax * ‖θStar‖) := by ring

private def detDeltaV (p : HotParams) (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) : ℝ :=
  let nf := normFactor φ;
  let s := ‖φ‖ ^ 2;
  let a := thetaBar p φ θStar θ₀ θ η - ϑ;
  let b := ϑ - θStar;
  let c := θ - ϑ;
  let d := θStar - θ₀;
  let e0 := ⟪θ - θStar, φ⟫_ℝ;
  let e1 := ⟪thetaNext p φ θStar θ₀ θ ϑ η - θStar, φ⟫_ℝ;
  let u := ⟪a, φ⟫_ℝ;
  let w := ⟪d, φ⟫_ℝ;
  (-(2 / nf) * (1 - p.γ * s / nf) * e1 ^ 2 +
    (4 * (1 - (3 / 2 : ℝ) * p.β) / nf) * u * e1 -
    (p.γ * p.β ^ 2 * s / nf ^ 2) * e0 ^ 2 -
    (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0 -
    (2 * p.β ^ 2 / nf) * u ^ 2 -
    (p.β * (2 - p.β) / p.γ) * ‖a‖ ^ 2 +
    (4 * p.μ * p.γ / nf) * e1 ^ 2 -
    p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 -
    p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 +
    p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 +
    p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ +
    p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ - (2 * p.γ * p.β ^ 2 / nf) * u * ⟪b, φ⟫_ℝ) -
    p.μ * (2 * p.γ * p.β ^ 2 / nf) * u * ⟪c, φ⟫_ℝ +
    p.μ * (((4 * p.γ * (1 - p.β) / nf) - (2 * p.γ * p.β ^ 2 / nf)) * u * w +
      (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ) +
    p.μ * ((4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w +
      (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ) +
    p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ +
    p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) * ‖d‖ ^ 2)

private def quadCoeffExact (p : HotParams) (φ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let nf := normFactor φ;
  let s := ‖φ‖ ^ 2;
  2 * p.γ * s / nf ^ 2 + p.γ * p.β ^ 2 * s / nf ^ 2 +
    2 * p.γ ^ 2 * p.β ^ 3 * s ^ 2 / nf ^ 3 +
    2 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 * (1 - 2 * p.γ * s / nf) -
    4 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 -
    4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2

private def scalarL (μ β γ nf s bφ cφ w t : ℝ) : ℝ :=
  let e0 := cφ + bφ;
  let u0 := cφ - (γ * β * s / nf) * e0 - γ * β * μ * (e0 + w);
  let ut := u0 + (γ * β * s / nf) * t;
  let e1t := (1 - β) * ut + bφ;
  (-2 * (β / nf) * (e0 - t) * cφ +
      (γ * β ^ 2 / nf ^ 2) * (e0 - t) ^ 2 * s +
      2 * (γ * β ^ 2 * μ / nf) * (e0 - t) * (e0 + w)) +
    (2 * (1 / nf) * (e1t - t) * ((1 - β) * ut - bφ) +
      2 * (γ / nf ^ 2) * (e1t - t) ^ 2 * s +
      4 * (γ * μ / nf) * (e1t - t) * (e1t + w))

private def scalarR (μ β γ nf s bφ cφ w t : ℝ) : ℝ :=
  let e0 := cφ + bφ;
  let u0 := cφ - (γ * β * s / nf) * e0 - γ * β * μ * (e0 + w);
  let ut := u0 + (γ * β * s / nf) * t;
  let e1t := (1 - β) * ut + bφ;
  (-(2 / nf) * (1 - γ * s / nf) * e1t ^ 2 +
    (4 * (1 - (3 / 2 : ℝ) * β) / nf) * ut * e1t -
    (γ * β ^ 2 * s / nf ^ 2) * e0 ^ 2 -
    (2 * γ * β ^ 2 * s / nf ^ 2) * ut * e0 -
    (2 * β ^ 2 / nf) * ut ^ 2 +
    (4 * μ * γ / nf) * e1t ^ 2 -
    μ * (2 * γ * β ^ 2 / nf) * ut * bφ -
    μ * (2 * γ * β ^ 2 / nf) * ut * cφ +
    μ * (((4 * γ * (1 - β) / nf) - (2 * γ * β ^ 2 / nf)) * ut * w) +
    μ * ((4 * γ / nf) * bφ * w)) +
  (((2 * (1 - β) * (1 - γ * s / nf) - 2 * γ * (1 - β) * s / nf -
      4 * (1 - (3 / 2 : ℝ) * β) + 2 * γ * β ^ 2 * s / nf -
      4 * μ * γ * (1 - β)) / nf) * u0 +
    ((2 * (1 - γ * s / nf) - 2 * γ * s / nf - 4 * μ * γ) / nf) * bφ +
    (2 * γ * β ^ 2 * s / nf ^ 2) * e0 -
    (4 * μ * γ / nf) * w) * t +
  (2 * γ * s / nf ^ 2 + γ * β ^ 2 * s / nf ^ 2 +
    2 * γ ^ 2 * β ^ 3 * s ^ 2 / nf ^ 3 +
    2 * (1 - β) * γ * β * s / nf ^ 2 * (1 - 2 * γ * s / nf) -
    4 * (1 - β) * γ * β * s / nf ^ 2 -
    4 * μ * γ ^ 2 * β * (1 - β) * s / nf ^ 2) * t ^ 2

private lemma scalarL_eq_scalarR_zero (μ β γ nf s bφ cφ w : ℝ) :
    scalarL μ β γ nf s bφ cφ w 0 = scalarR μ β γ nf s bφ cφ w 0 := by
  dsimp only [scalarL, scalarR]
  simp only [div_eq_mul_inv, ← inv_pow]
  generalize hk : nf⁻¹ = k
  ring

private lemma scalarL_eq_scalarR_one (μ β γ nf s bφ cφ w : ℝ) :
    scalarL μ β γ nf s bφ cφ w 1 = scalarR μ β γ nf s bφ cφ w 1 := by
  have h0 := scalarL_eq_scalarR_zero μ β γ nf s bφ cφ w
  have hdiff : scalarL μ β γ nf s bφ cφ w 1 - scalarL μ β γ nf s bφ cφ w 0 =
      scalarR μ β γ nf s bφ cφ w 1 - scalarR μ β γ nf s bφ cφ w 0 := by
    dsimp only [scalarL, scalarR]
    simp only [div_eq_mul_inv, ← inv_pow]
    generalize hk : nf⁻¹ = k
    ring
  linarith only [h0, hdiff]

private lemma scalarL_eq_scalarR_neg_one (μ β γ nf s bφ cφ w : ℝ) :
    scalarL μ β γ nf s bφ cφ w (-1) = scalarR μ β γ nf s bφ cφ w (-1) := by
  have h0 := scalarL_eq_scalarR_zero μ β γ nf s bφ cφ w
  have hdiff : scalarL μ β γ nf s bφ cφ w (-1) - scalarL μ β γ nf s bφ cφ w 0 =
      scalarR μ β γ nf s bφ cφ w (-1) - scalarR μ β γ nf s bφ cφ w 0 := by
    dsimp only [scalarL, scalarR]
    simp only [div_eq_mul_inv, ← inv_pow]
    generalize hk : nf⁻¹ = k
    ring
  linarith only [h0, hdiff]

private lemma scalarL_eq_scalarR (μ β γ nf s bφ cφ w η : ℝ) :
    scalarL μ β γ nf s bφ cφ w η = scalarR μ β γ nf s bφ cφ w η := by
  have h0 := scalarL_eq_scalarR_zero μ β γ nf s bφ cφ w
  have h1 := scalarL_eq_scalarR_one μ β γ nf s bφ cφ w
  have hm1 := scalarL_eq_scalarR_neg_one μ β γ nf s bφ cφ w
  have hL : scalarL μ β γ nf s bφ cφ w η =
      scalarL μ β γ nf s bφ cφ w 0 +
        ((scalarL μ β γ nf s bφ cφ w 1 - scalarL μ β γ nf s bφ cφ w (-1)) / 2) * η +
        ((scalarL μ β γ nf s bφ cφ w 1 + scalarL μ β γ nf s bφ cφ w (-1)) / 2 -
          scalarL μ β γ nf s bφ cφ w 0) * η ^ 2 := by
    dsimp only [scalarL]; ring
  have hR : scalarR μ β γ nf s bφ cφ w η =
      scalarR μ β γ nf s bφ cφ w 0 +
        ((scalarR μ β γ nf s bφ cφ w 1 - scalarR μ β γ nf s bφ cφ w (-1)) / 2) * η +
        ((scalarR μ β γ nf s bφ cφ w 1 + scalarR μ β γ nf s bφ cφ w (-1)) / 2 -
          scalarR μ β γ nf s bφ cφ w 0) * η ^ 2 := by
    dsimp only [scalarR]; ring
  rw [hL, hR, h0, h1, hm1]

private lemma scalar_step_identity (μ β γ nf s η bφ cφ w na2 nb2 nc2 nd2 cb ab ad bd cd : ℝ)
    (hγ : γ ≠ 0) :
    let e0 := cφ + bφ;
    let u0 := cφ - (γ * β * s / nf) * e0 - γ * β * μ * (e0 + w);
    let u := u0 + (γ * β * s / nf) * η;
    let e1 := (1 - β) * u + bφ;
    (γ⁻¹ * (nc2 - 2 * (γ * β / nf) * (e0 - η) * cφ +
        (γ * β / nf) ^ 2 * (e0 - η) ^ 2 * s -
        2 * (γ * β * μ) * (nc2 + cb + cd) +
        2 * (γ * β / nf) * (γ * β * μ) * (e0 - η) * (e0 + w) +
        (γ * β * μ) ^ 2 * (nc2 + nb2 + nd2 + 2 * cb + 2 * cd + 2 * bd)) - γ⁻¹ * nc2) -
      (β * (2 - β) / γ) * na2 +
      γ⁻¹ * (2 * (γ / nf) * (e1 - η) * ((1 - β) * u - bφ) +
        2 * (γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
        2 * (γ * μ) * ((1 - β) ^ 2 * na2 - nb2 + (1 - β) * ad - bd) +
        4 * (γ * μ) * (γ / nf) * (e1 - η) * (e1 + w) +
        2 * (γ * μ) ^ 2 * ((1 - β) ^ 2 * na2 + nb2 + nd2 +
          2 * (1 - β) * ab + 2 * (1 - β) * ad + 2 * bd)) =
    (-(2 / nf) * (1 - γ * s / nf) * e1 ^ 2 +
      (4 * (1 - (3 / 2 : ℝ) * β) / nf) * u * e1 -
      (γ * β ^ 2 * s / nf ^ 2) * e0 ^ 2 -
      (2 * γ * β ^ 2 * s / nf ^ 2) * u * e0 -
      (2 * β ^ 2 / nf) * u ^ 2 -
      (β * (2 - β) / γ) * na2 +
      (4 * μ * γ / nf) * e1 ^ 2 -
      μ * (2 - 2 * γ * μ - γ * β ^ 2 * μ) * nb2 -
      μ * (2 * β - γ * β ^ 2 * μ) * nc2 +
      μ * (2 * (1 - β) ^ 2 + 2 * γ * μ * (1 - β) ^ 2) * na2 +
      μ * (2 * γ * β ^ 2 * μ - 2 * β) * cb +
      μ * (4 * γ * μ * (1 - β) * ab - (2 * γ * β ^ 2 / nf) * u * bφ) -
      μ * (2 * γ * β ^ 2 / nf) * u * cφ +
      μ * (((4 * γ * (1 - β) / nf) - (2 * γ * β ^ 2 / nf)) * u * w +
        (2 * (1 - β) + 4 * γ * μ * (1 - β)) * ad) +
      μ * ((4 * γ / nf) * bφ * w + (-2 + 4 * γ * μ + 2 * γ * β ^ 2 * μ) * bd) +
      μ * (2 * γ * β ^ 2 * μ - 2 * β) * cd +
      μ * (2 * γ * μ + γ * β ^ 2 * μ) * nd2) +
    (((2 * (1 - β) * (1 - γ * s / nf) - 2 * γ * (1 - β) * s / nf -
        4 * (1 - (3 / 2 : ℝ) * β) + 2 * γ * β ^ 2 * s / nf -
        4 * μ * γ * (1 - β)) / nf) * u0 +
      ((2 * (1 - γ * s / nf) - 2 * γ * s / nf - 4 * μ * γ) / nf) * bφ +
      (2 * γ * β ^ 2 * s / nf ^ 2) * e0 -
      (4 * μ * γ / nf) * w) * η +
    (2 * γ * s / nf ^ 2 + γ * β ^ 2 * s / nf ^ 2 +
      2 * γ ^ 2 * β ^ 3 * s ^ 2 / nf ^ 3 +
      2 * (1 - β) * γ * β * s / nf ^ 2 * (1 - 2 * γ * s / nf) -
      4 * (1 - β) * γ * β * s / nf ^ 2 -
      4 * μ * γ ^ 2 * β * (1 - β) * s / nf ^ 2) * η ^ 2 := by
  intro e0 u0 u e1
  have hvec :
      (γ⁻¹ * (nc2 - 2 * (γ * β * μ) * (nc2 + cb + cd) +
          (γ * β * μ) ^ 2 * (nc2 + nb2 + nd2 + 2 * cb + 2 * cd + 2 * bd)) - γ⁻¹ * nc2) -
        (β * (2 - β) / γ) * na2 +
        γ⁻¹ * (2 * (γ * μ) * ((1 - β) ^ 2 * na2 - nb2 + (1 - β) * ad - bd) +
          2 * (γ * μ) ^ 2 * ((1 - β) ^ 2 * na2 + nb2 + nd2 +
            2 * (1 - β) * ab + 2 * (1 - β) * ad + 2 * bd)) =
      -(β * (2 - β) / γ) * na2 -
        μ * (2 - 2 * γ * μ - γ * β ^ 2 * μ) * nb2 -
        μ * (2 * β - γ * β ^ 2 * μ) * nc2 +
        μ * (2 * (1 - β) ^ 2 + 2 * γ * μ * (1 - β) ^ 2) * na2 +
        μ * (2 * γ * β ^ 2 * μ - 2 * β) * cb +
        μ * (4 * γ * μ * (1 - β) * ab) +
        μ * (2 * (1 - β) + 4 * γ * μ * (1 - β)) * ad +
        μ * ((-2 + 4 * γ * μ + 2 * γ * β ^ 2 * μ) * bd) +
        μ * (2 * γ * β ^ 2 * μ - 2 * β) * cd +
        μ * (2 * γ * μ + γ * β ^ 2 * μ) * nd2 := by
    field_simp [hγ]; ring
  have hscal_γ :
      γ⁻¹ * (-2 * (γ * β / nf) * (e0 - η) * cφ +
          (γ * β / nf) ^ 2 * (e0 - η) ^ 2 * s +
          2 * (γ * β / nf) * (γ * β * μ) * (e0 - η) * (e0 + w)) +
        γ⁻¹ * (2 * (γ / nf) * (e1 - η) * ((1 - β) * u - bφ) +
          2 * (γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
          4 * (γ * μ) * (γ / nf) * (e1 - η) * (e1 + w)) =
      (-2 * (β / nf) * (e0 - η) * cφ +
          (γ * β ^ 2 / nf ^ 2) * (e0 - η) ^ 2 * s +
          2 * (γ * β ^ 2 * μ / nf) * (e0 - η) * (e0 + w)) +
        (2 * (1 / nf) * (e1 - η) * ((1 - β) * u - bφ) +
          2 * (γ / nf ^ 2) * (e1 - η) ^ 2 * s +
          4 * (γ * μ / nf) * (e1 - η) * (e1 + w)) := by
    field_simp [hγ]
  have hLR := scalarL_eq_scalarR μ β γ nf s bφ cφ w η
  dsimp only [scalarL, scalarR] at hLR
  linear_combination hvec + hscal_γ + hLR

private lemma lyapV_step_identity {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    lyapV p θStar (thetaNext p φ θStar θ₀ θ ϑ η) (varthetaNext p φ θStar θ₀ θ ϑ η) -
        lyapV p θStar θ ϑ =
      detDeltaV p φ θStar θ₀ θ ϑ η +
        noiseLinFactor p φ θStar θ₀ θ ϑ * η + quadCoeffExact p φ * η ^ 2 := by
  set nf := normFactor φ
  set s := ‖φ‖ ^ 2
  set a := thetaBar p φ θStar θ₀ θ η - ϑ
  set b := ϑ - θStar
  set c := θ - ϑ
  set d := θStar - θ₀
  set e0 := ⟪θ - θStar, φ⟫_ℝ
  set e1 := ⟪thetaNext p φ θStar θ₀ θ ϑ η - θStar, φ⟫_ℝ
  set u := ⟪a, φ⟫_ℝ
  set w := ⟪d, φ⟫_ℝ
  have hnf_ne : nf ≠ 0 := (normFactor_pos φ).ne'
  have hγ_ne : p.γ ≠ 0 := hp.γ_pos.ne'
  have hφ_self : ⟪φ, φ⟫_ℝ = s := real_inner_self_eq_norm_sq φ
  have hθ_sub_θStar : θ - θStar = c + b := by dsimp [c, b]; abel
  have hθ_sub_θ0 : θ - θ₀ = c + b + d := by dsimp [c, b, d]; abel
  have htn_sub_θStar : thetaNext p φ θStar θ₀ θ ϑ η - θStar = (1 - p.β) • a + b := by
    rw [thetaNext_def]; dsimp [a, b]; ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
  have hvn_sub_θStar :
      varthetaNext p φ θStar θ₀ θ ϑ η - θStar =
        b - ((p.γ / nf) * (e1 - η)) • φ - (p.γ * p.μ) • ((1 - p.β) • a + b + d) := by
    have htn0 : thetaNext p φ θStar θ₀ θ ϑ η - θ₀ = (1 - p.β) • a + b + d := by
      have : thetaNext p φ θStar θ₀ θ ϑ η - θ₀ = (thetaNext p φ θStar θ₀ θ ϑ η - θStar) + d := by
        dsimp [d]; abel
      rw [this, htn_sub_θStar]
    rw [varthetaNext_def, regGrad_def, noisyLossGrad_def, htn0]
    dsimp [b, nf, e1]; ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
  have htn_sub_vn :
      thetaNext p φ θStar θ₀ θ ϑ η - varthetaNext p φ θStar θ₀ θ ϑ η =
        (1 - p.β) • a + ((p.γ / nf) * (e1 - η)) • φ + (p.γ * p.μ) • ((1 - p.β) • a + b + d) := by
    have : thetaNext p φ θStar θ₀ θ ϑ η - varthetaNext p φ θStar θ₀ θ ϑ η =
        (thetaNext p φ θStar θ₀ θ ϑ η - θStar) -
          (varthetaNext p φ θStar θ₀ θ ϑ η - θStar) := by abel
    rw [this, htn_sub_θStar, hvn_sub_θStar]; abel
  have ha_eq :
      a = c - ((p.γ * p.β / nf) * (e0 - η)) • φ - (p.γ * p.β * p.μ) • (c + b + d) := by
    dsimp [a]; rw [thetaBar_def, regGrad_def, noisyLossGrad_def, hθ_sub_θ0]
    dsimp [c, nf, e0]; ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
  have he0_eq : e0 = ⟪c, φ⟫_ℝ + ⟪b, φ⟫_ℝ := by dsimp [e0]; rw [hθ_sub_θStar, inner_add_left]
  have he1_eq : e1 = (1 - p.β) * u + ⟪b, φ⟫_ℝ := by
    dsimp [e1, u]; rw [htn_sub_θStar, inner_add_left, inner_smul_left]; simp only [conj_trivial]
  set a0 := (θ - ϑ) - ((p.γ * p.β / nf) * ⟪θ - θStar, φ⟫_ℝ) • φ -
    (p.γ * p.β * p.μ) • (θ - θ₀)
  have hu_eq : u = ⟪a0, φ⟫_ℝ + (p.γ * p.β * s / nf) * η := by
    have ha_a0 : a = a0 + ((p.γ * p.β * η) / nf) • φ := by
      dsimp [a, a0]; rw [thetaBar_def, regGrad_def, noisyLossGrad_def]
      dsimp [nf]; ext i; simp [sub_eq_add_neg, smul_eq_mul]; ring
    dsimp [u]; rw [ha_a0, inner_add_left, inner_smul_left, hφ_self]; simp only [conj_trivial]; ring
  have ha0_inner : ⟪a0, φ⟫_ℝ = ⟪c, φ⟫_ℝ - (p.γ * p.β * s / nf) * e0 -
      p.γ * p.β * p.μ * (e0 + w) := by
    have ha0_rew : a0 = c - ((p.γ * p.β / nf) * e0) • φ - (p.γ * p.β * p.μ) • (c + b + d) := by
      dsimp [a0, c, e0]; rw [hθ_sub_θ0]
    rw [ha0_rew, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_add_left, hφ_self, he0_eq]
    dsimp [w]; simp only [conj_trivial]; ring
  have h1_sq :
      ‖varthetaNext p φ θStar θ₀ θ ϑ η - θStar‖ ^ 2 +
        ‖thetaNext p φ θStar θ₀ θ ϑ η - varthetaNext p φ θStar θ₀ θ ϑ η‖ ^ 2 =
      ‖b‖ ^ 2 + (1 - p.β) ^ 2 * ‖a‖ ^ 2 +
        2 * (p.γ / nf) * (e1 - η) * ((1 - p.β) * u - ⟪b, φ⟫_ℝ) +
        2 * (p.γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
        2 * (p.γ * p.μ) * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 - ‖b‖ ^ 2 + (1 - p.β) * ⟪a, d⟫_ℝ - ⟪b, d⟫_ℝ) +
        4 * (p.γ * p.μ) * (p.γ / nf) * (e1 - η) * (e1 + w) +
        2 * (p.γ * p.μ) ^ 2 * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 +
          2 * (1 - p.β) * ⟪a, b⟫_ℝ + 2 * (1 - p.β) * ⟪a, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ) := by
    rw [hvn_sub_θStar, htn_sub_vn]
    set X := ((p.γ / nf) * (e1 - η)) • φ + (p.γ * p.μ) • ((1 - p.β) • a + b + d)
    have hv1 : b - ((p.γ / nf) * (e1 - η)) • φ - (p.γ * p.μ) • ((1 - p.β) • a + b + d) =
        b - X := by dsimp [X]; abel
    have hv2 : (1 - p.β) • a + ((p.γ / nf) * (e1 - η)) • φ +
        (p.γ * p.μ) • ((1 - p.β) • a + b + d) = (1 - p.β) • a + X := by dsimp [X]; abel
    rw [hv1, hv2]
    have hX_sq : ‖X‖ ^ 2 = (p.γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
        2 * (p.γ / nf) * (p.γ * p.μ) * (e1 - η) * (e1 + w) +
        (p.γ * p.μ) ^ 2 * ‖(1 - p.β) • a + b + d‖ ^ 2 := by
      dsimp [X]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        inner_add_right, inner_add_right, inner_smul_right]
      dsimp [e1, s, u, w] at he1_eq ⊢; simp only [conj_trivial, real_inner_comm φ] at he1_eq ⊢
      have hlin : (1 - p.β) * ⟪φ, a⟫_ℝ + ⟪φ, b⟫_ℝ + ⟪φ, d⟫_ℝ =
          ⟪φ, thetaNext p φ θStar θ₀ θ ϑ η - θStar⟫_ℝ + ⟪φ, d⟫_ℝ := by
        linarith only [he1_eq]
      rw [hlin]; ring
    have hX_inner : ⟪(1 - p.β) • a - b, X⟫_ℝ =
        (p.γ / nf) * (e1 - η) * ((1 - p.β) * u - ⟪b, φ⟫_ℝ) +
          (p.γ * p.μ) * ⟪(1 - p.β) • a - b, (1 - p.β) • a + b + d⟫_ℝ := by
      dsimp [X]; rw [inner_add_right, inner_smul_right, inner_smul_right, inner_sub_left,
        inner_smul_left]
      dsimp [u]; simp only [conj_trivial, real_inner_comm φ]
    have hcross1 : ⟪(1 - p.β) • a - b, (1 - p.β) • a + b + d⟫_ℝ =
        (1 - p.β) ^ 2 * ‖a‖ ^ 2 - ‖b‖ ^ 2 + (1 - p.β) * ⟪a, d⟫_ℝ - ⟪b, d⟫_ℝ := by
      rw [inner_sub_left, inner_add_right, inner_add_right, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm b a]
      simp only [conj_trivial]; ring
    have hnorm_abd : ‖(1 - p.β) • a + b + d‖ ^ 2 =
        (1 - p.β) ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 +
          2 * (1 - p.β) * ⟪a, b⟫_ℝ + 2 * (1 - p.β) * ⟪a, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ := by
      rw [norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_add_left, inner_smul_left, inner_smul_left]
      simp only [conj_trivial]; ring
    have hcombine : 2 * ⟪(1 - p.β) • a, X⟫_ℝ - 2 * ⟪b, X⟫_ℝ = 2 * ⟪(1 - p.β) • a - b, X⟫_ℝ := by
      rw [inner_sub_left ((1 - p.β) • a) b X]; ring
    have hnorm_a : ‖(1 - p.β) • a‖ ^ 2 = (1 - p.β) ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    calc ‖b - X‖ ^ 2 + ‖(1 - p.β) • a + X‖ ^ 2
        = (‖b‖ ^ 2 - 2 * ⟪b, X⟫_ℝ + ‖X‖ ^ 2) +
            (‖(1 - p.β) • a‖ ^ 2 + 2 * ⟪(1 - p.β) • a, X⟫_ℝ + ‖X‖ ^ 2) := by
          rw [norm_sub_sq_real b X, norm_add_sq_real ((1 - p.β) • a) X]
        _ = ‖b‖ ^ 2 + (1 - p.β) ^ 2 * ‖a‖ ^ 2 + 2 * ⟪(1 - p.β) • a - b, X⟫_ℝ + 2 * ‖X‖ ^ 2 := by
          rw [hnorm_a]; linarith only [hcombine]
        _ = _ := by rw [hX_inner, hX_sq, hcross1, hnorm_abd]; ring
  have ha_sq :
      ‖a‖ ^ 2 = ‖c‖ ^ 2 - 2 * (p.γ * p.β / nf) * (e0 - η) * ⟪c, φ⟫_ℝ +
        (p.γ * p.β / nf) ^ 2 * (e0 - η) ^ 2 * s -
        2 * (p.γ * p.β * p.μ) * (‖c‖ ^ 2 + ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ) +
        2 * (p.γ * p.β / nf) * (p.γ * p.β * p.μ) * (e0 - η) * (e0 + w) +
        (p.γ * p.β * p.μ) ^ 2 *
          (‖c‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪c, b⟫_ℝ + 2 * ⟪c, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ) := by
    rw [ha_eq]
    set Y := ((p.γ * p.β / nf) * (e0 - η)) • φ + (p.γ * p.β * p.μ) • (c + b + d)
    have haY : c - ((p.γ * p.β / nf) * (e0 - η)) • φ - (p.γ * p.β * p.μ) • (c + b + d) =
        c - Y := by dsimp [Y]; abel
    rw [haY, norm_sub_sq_real c Y]
    have hY_sq : ‖Y‖ ^ 2 = (p.γ * p.β / nf) ^ 2 * (e0 - η) ^ 2 * s +
        2 * (p.γ * p.β / nf) * (p.γ * p.β * p.μ) * (e0 - η) * (e0 + w) +
        (p.γ * p.β * p.μ) ^ 2 * ‖c + b + d‖ ^ 2 := by
      dsimp [Y]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
        inner_add_right, inner_add_right]
      dsimp [e0, s, w] at he0_eq ⊢; simp only [conj_trivial, real_inner_comm φ] at he0_eq ⊢
      have hlin : ⟪φ, c⟫_ℝ + ⟪φ, b⟫_ℝ + ⟪φ, d⟫_ℝ = ⟪φ, θ - θStar⟫_ℝ + ⟪φ, d⟫_ℝ := by
        linarith only [he0_eq]
      rw [hlin]; ring
    have hcY : ⟪c, Y⟫_ℝ = (p.γ * p.β / nf) * (e0 - η) * ⟪c, φ⟫_ℝ +
        (p.γ * p.β * p.μ) * ⟪c, c + b + d⟫_ℝ := by
      dsimp [Y]; rw [inner_add_right, inner_smul_right, inner_smul_right]
    have hcross2 : ⟪c, c + b + d⟫_ℝ = ‖c‖ ^ 2 + ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ := by
      rw [inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
    have hnorm_cbd : ‖c + b + d‖ ^ 2 =
        ‖c‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪c, b⟫_ℝ + 2 * ⟪c, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
    rw [hY_sq, hcY, hcross2, hnorm_cbd]; ring
  rw [lyapV_def, lyapV_def]
  dsimp only [detDeltaV, noiseLinFactor, quadCoeffExact]
  change p.γ⁻¹ * ‖varthetaNext p φ θStar θ₀ θ ϑ η - θStar‖ ^ 2 +
      p.γ⁻¹ * ‖thetaNext p φ θStar θ₀ θ ϑ η - varthetaNext p φ θStar θ₀ θ ϑ η‖ ^ 2 -
      (p.γ⁻¹ * ‖b‖ ^ 2 + p.γ⁻¹ * ‖c‖ ^ 2) = _
  rw [← mul_add, h1_sq]
  have hrewrite :
      p.γ⁻¹ * (‖b‖ ^ 2 + (1 - p.β) ^ 2 * ‖a‖ ^ 2 +
          2 * (p.γ / nf) * (e1 - η) * ((1 - p.β) * u - ⟪b, φ⟫_ℝ) +
          2 * (p.γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
          2 * (p.γ * p.μ) * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 - ‖b‖ ^ 2 + (1 - p.β) * ⟪a, d⟫_ℝ - ⟪b, d⟫_ℝ) +
          4 * (p.γ * p.μ) * (p.γ / nf) * (e1 - η) * (e1 + w) +
          2 * (p.γ * p.μ) ^ 2 * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 +
            2 * (1 - p.β) * ⟪a, b⟫_ℝ + 2 * (1 - p.β) * ⟪a, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ)) -
        (p.γ⁻¹ * ‖b‖ ^ 2 + p.γ⁻¹ * ‖c‖ ^ 2) =
      (p.γ⁻¹ * ‖a‖ ^ 2 - p.γ⁻¹ * ‖c‖ ^ 2) - (p.β * (2 - p.β) / p.γ) * ‖a‖ ^ 2 +
        p.γ⁻¹ * (2 * (p.γ / nf) * (e1 - η) * ((1 - p.β) * u - ⟪b, φ⟫_ℝ) +
          2 * (p.γ / nf) ^ 2 * (e1 - η) ^ 2 * s +
          2 * (p.γ * p.μ) * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 - ‖b‖ ^ 2 + (1 - p.β) * ⟪a, d⟫_ℝ - ⟪b, d⟫_ℝ) +
          4 * (p.γ * p.μ) * (p.γ / nf) * (e1 - η) * (e1 + w) +
          2 * (p.γ * p.μ) ^ 2 * ((1 - p.β) ^ 2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 +
            2 * (1 - p.β) * ⟪a, b⟫_ℝ + 2 * (1 - p.β) * ⟪a, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ)) := by
    field_simp [hγ_ne, hnf_ne]; ring
  have ha_sq_scaled : p.γ⁻¹ * ‖a‖ ^ 2 = p.γ⁻¹ *
      (‖c‖ ^ 2 - 2 * (p.γ * p.β / nf) * (e0 - η) * ⟪c, φ⟫_ℝ +
        (p.γ * p.β / nf) ^ 2 * (e0 - η) ^ 2 * s -
        2 * (p.γ * p.β * p.μ) * (‖c‖ ^ 2 + ⟪c, b⟫_ℝ + ⟪c, d⟫_ℝ) +
        2 * (p.γ * p.β / nf) * (p.γ * p.β * p.μ) * (e0 - η) * (e0 + w) +
        (p.γ * p.β * p.μ) ^ 2 *
          (‖c‖ ^ 2 + ‖b‖ ^ 2 + ‖d‖ ^ 2 + 2 * ⟪c, b⟫_ℝ + 2 * ⟪c, d⟫_ℝ + 2 * ⟪b, d⟫_ℝ)) :=
    congrArg (p.γ⁻¹ * ·) ha_sq
  rw [hrewrite, ha_sq_scaled]
  dsimp only [e1, u, a0, e0] at he1_eq hu_eq ha0_inner he0_eq ⊢
  rw [he1_eq, hu_eq, ha0_inner, he0_eq]
  have hscalar := scalar_step_identity p.μ p.β p.γ nf s η ⟪b, φ⟫_ℝ ⟪c, φ⟫_ℝ w
    (‖a‖ ^ 2) (‖b‖ ^ 2) (‖c‖ ^ 2) (‖d‖ ^ 2) ⟪c, b⟫_ℝ ⟪a, b⟫_ℝ ⟪a, d⟫_ℝ ⟪b, d⟫_ℝ ⟪c, d⟫_ℝ
    hγ_ne
  dsimp only [nf, s, a, b, c, d, w] at hscalar ⊢
  exact hscalar

private lemma quadCoeffExact_le {p : HotParams} (hp : p.IsAdmissible)
    (φ : EuclideanSpace ℝ (Fin N)) :
    quadCoeffExact p φ ≤ noiseQuadCoeff p := by
  dsimp only [quadCoeffExact, noiseQuadCoeff]
  set nf := normFactor φ
  set s := ‖φ‖ ^ 2
  have hnf_pos : 0 < nf := normFactor_pos φ
  have hs_div_nn : 0 ≤ s / nf := div_nonneg (sq_nonneg ‖φ‖) hnf_pos.le
  have hs_div_le : s / nf ≤ 1 := norm_sq_div_normFactor_le_one φ
  have h1_nf : 0 ≤ 1 / nf ∧ 1 / nf ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (one_le_normFactor φ) hnf_pos.le⟩
  have hγ_pos := hp.γ_pos; have hγ_lt := hp.γ_lt_one_div_sixteen
  have hβ_pos := hp.β_pos; have hβ_lt := hp.β_lt_one; have h1β_pos := hp.one_sub_β_pos
  have hqr_nn : 0 ≤ (s / nf) * (1 / nf) := mul_nonneg hs_div_nn h1_nf.1
  have hqr_le : (s / nf) * (1 / nf) ≤ 1 := by
    nlinarith only [hs_div_nn, hs_div_le, h1_nf.1, h1_nf.2]
  have ht1 : 2 * p.γ * s / nf ^ 2 ≤ 2 * p.γ := by
    have hrew : 2 * p.γ * s / nf ^ 2 = (2 * p.γ) * ((s / nf) * (1 / nf)) := by ring
    rw [hrew]; nlinarith only [hγ_pos, hqr_le]
  have ht_neg1 :
      2 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 * (1 - 2 * p.γ * s / nf) -
        4 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 ≤
      -2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf)) := by
    have hrew :
        2 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 * (1 - 2 * p.γ * s / nf) -
          4 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 =
        -2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf)) -
          4 * (1 - p.β) * p.γ ^ 2 * p.β * (s / nf) ^ 2 * (1 / nf) := by ring
    have hpos : 0 ≤ 4 * (1 - p.β) * p.γ ^ 2 * p.β * (s / nf) ^ 2 * (1 / nf) := by positivity
    linarith only [hrew, hpos]
  have ht_neg2 : -4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2 ≤ 0 := by
    have hpos : 0 ≤ 4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2 := by
      have := hp.μ_pos; positivity
    have hrew : -4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2 =
        -(4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2) := by ring
    linarith only [hpos, hrew]
  have hβ2 : p.β ^ 2 ≤ 1 := by nlinarith only [hβ_pos, hβ_lt]
  have hγβ2_q : p.γ * p.β ^ 2 * (s / nf) ≤ 1 / 16 := by
    have : p.γ * p.β ^ 2 ≤ 1 / 16 := by nlinarith only [hγ_pos, hγ_lt, hβ2]
    nlinarith only [this, hs_div_nn, hs_div_le, hγ_pos]
  have ht_mid :
      p.γ * p.β ^ 2 * s / nf ^ 2 + 2 * p.γ ^ 2 * p.β ^ 3 * s ^ 2 / nf ^ 3 -
        2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf)) ≤
      4 * p.γ * p.β * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) * p.γ * p.β := by
    have hrew :
        p.γ * p.β ^ 2 * s / nf ^ 2 + 2 * p.γ ^ 2 * p.β ^ 3 * s ^ 2 / nf ^ 3 -
          2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf)) =
        (p.γ * p.β) * ((s / nf) * (1 / nf)) * (3 * p.β - 2 + 2 * p.γ * p.β ^ 2 * (s / nf)) := by
      ring
    rw [hrew]
    have hrhs_nn : 0 ≤ 4 * p.γ * p.β * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) * p.γ * p.β := by
      positivity
    by_cases hsign : 3 * p.β - 2 + 2 * p.γ * p.β ^ 2 * (s / nf) ≤ 0
    · have hle0 : (p.γ * p.β) * ((s / nf) * (1 / nf)) *
          (3 * p.β - 2 + 2 * p.γ * p.β ^ 2 * (s / nf)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hγ_pos.le hβ_pos.le) hqr_nn) hsign
      linarith only [hle0, hrhs_nn]
    · push Not at hsign
      have hfactor_le :
          3 * p.β - 2 + 2 * p.γ * p.β ^ 2 * (s / nf) ≤
            4 * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) := by
        by_cases hβ23 : p.β ≤ 2 / 3
        · have habs : 1 - (3 / 2 : ℝ) * p.β ≤ |1 - (3 / 2 : ℝ) * p.β| := le_abs_self _
          linarith only [hβ23, habs, hγβ2_q]
        · push Not at hβ23
          have habs : (3 / 2 : ℝ) * p.β - 1 ≤ |1 - (3 / 2 : ℝ) * p.β| := by
            simpa [abs_sub_comm] using le_abs_self ((3 / 2 : ℝ) * p.β - 1)
          linarith only [hβ23, habs, hγβ2_q]
      have hγβ_nn : 0 ≤ p.γ * p.β := mul_nonneg hγ_pos.le hβ_pos.le
      calc (p.γ * p.β) * ((s / nf) * (1 / nf)) *
              (3 * p.β - 2 + 2 * p.γ * p.β ^ 2 * (s / nf))
          ≤ ((p.γ * p.β) * 1) * (4 * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hqr_le hγβ_nn) hfactor_le hsign.le
              (mul_nonneg hγβ_nn zero_le_one)
        _ = 4 * p.γ * p.β * |1 - (3 / 2 : ℝ) * p.β| + 2 * (1 - p.β) * p.γ * p.β := by ring
  have hsum_eq :
      2 * p.γ * s / nf ^ 2 + p.γ * p.β ^ 2 * s / nf ^ 2 +
        2 * p.γ ^ 2 * p.β ^ 3 * s ^ 2 / nf ^ 3 +
        2 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 * (1 - 2 * p.γ * s / nf) -
        4 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 -
        4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2 =
      (2 * p.γ * s / nf ^ 2) +
        (2 * (1 - p.β) * p.γ * p.β * s / nf ^ 2 * (1 - 2 * p.γ * s / nf) -
          4 * (1 - p.β) * p.γ * p.β * s / nf ^ 2) +
        (-4 * p.μ * p.γ ^ 2 * p.β * (1 - p.β) * s / nf ^ 2) +
        (p.γ * p.β ^ 2 * s / nf ^ 2 + 2 * p.γ ^ 2 * p.β ^ 3 * s ^ 2 / nf ^ 3 -
          2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf))) +
        2 * (1 - p.β) * p.γ * p.β * ((s / nf) * (1 / nf)) := by ring
  linarith only [hsum_eq, ht1, ht_neg1, ht_neg2, ht_mid]

private lemma detDeltaV_phi_part_le {p : HotParams} (hp : p.IsAdmissible)
    (φ : EuclideanSpace ℝ (Fin N)) (a : EuclideanSpace ℝ (Fin N)) (e0 e1 : ℝ) :
    let nf := normFactor φ;
    let s := ‖φ‖ ^ 2;
    let u := ⟪a, φ⟫_ℝ;
    -(2 / nf) * (1 - p.γ * s / nf) * e1 ^ 2 +
      (4 * (1 - (3 / 2 : ℝ) * p.β) / nf) * u * e1 -
      (p.γ * p.β ^ 2 * s / nf ^ 2) * e0 ^ 2 -
      (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0 -
      (2 * p.β ^ 2 / nf) * u ^ 2 -
      (16 + p.β ^ 2) * ‖a‖ ^ 2 +
      (4 * p.μ * p.γ / nf) * e1 ^ 2 ≤ 0 := by
  intro nf s u
  have hnf_pos : 0 < nf := normFactor_pos φ
  have hnf_ge : 1 ≤ nf := one_le_normFactor φ
  have hs_div : s / nf ≤ 1 := norm_sq_div_normFactor_le_one φ
  have hμ_pos := hp.μ_pos; have hμ_lt := hp.μ_lt_one
  have hβ_pos := hp.β_pos; have hβ_lt := hp.β_lt_one
  have hγ_pos := hp.γ_pos; have hγ_lt := hp.γ_lt_one_div_sixteen
  have hu_cs : |u| ≤ ‖a‖ * ‖φ‖ := abs_real_inner_le_norm a φ
  have hquad_u : -(2 * p.β ^ 2 / nf) * u ^ 2 ≤ 0 := by
    have : 0 ≤ (2 * p.β ^ 2 / nf) * u ^ 2 := by positivity
    linarith only [this]
  have he1_quad :
      -(2 / nf) * (1 - p.γ * s / nf) * e1 ^ 2 + (4 * p.μ * p.γ / nf) * e1 ^ 2 ≤
        -(1 / nf) * e1 ^ 2 := by
    have hs_nn : 0 ≤ s / nf := div_nonneg (sq_nonneg _) hnf_pos.le
    have hγq : p.γ * s / nf ≤ 1 / 16 := by
      rw [mul_div_assoc]; nlinarith only [hγ_pos, hγ_lt, hs_nn, hs_div]
    have hμγ : p.μ * p.γ ≤ 1 / 16 := by nlinarith only [hμ_pos, hμ_lt, hγ_pos, hγ_lt]
    have hcoeff : 1 ≤ 2 * (1 - p.γ * s / nf) - 4 * p.μ * p.γ := by linarith only [hγq, hμγ]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (div_nonneg (sq_nonneg e1) hnf_pos.le)
    have hrew1 : -(2 / nf) * (1 - p.γ * s / nf) * e1 ^ 2 + (4 * p.μ * p.γ / nf) * e1 ^ 2 =
        -(2 * (1 - p.γ * s / nf) - 4 * p.μ * p.γ) * (e1 ^ 2 / nf) := by ring
    have hrew2 : -(1 / nf) * e1 ^ 2 = -(1 * (e1 ^ 2 / nf)) := by ring
    linarith only [hmul, hrew1, hrew2]
  have h13β : |1 - (3 / 2 : ℝ) * p.β| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [hβ_pos, hβ_lt]
  have hue1_cross :
      (4 * (1 - (3 / 2 : ℝ) * p.β) / nf) * u * e1 ≤ (8 / nf) * ‖a‖ * ‖φ‖ * |e1| := by
    have h1 : (4 * (1 - (3 / 2 : ℝ) * p.β) / nf) * u * e1 ≤
        |(4 * (1 - (3 / 2 : ℝ) * p.β) / nf) * u * e1| := le_abs_self _
    rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos hnf_pos] at h1
    have h2 : (4 * |1 - (3 / 2 : ℝ) * p.β| / nf) * |u| * |e1| ≤
        (4 * 2 / nf) * (‖a‖ * ‖φ‖) * |e1| := by gcongr
    linarith only [h1, h2]
  have hγs_sqrt_le : p.γ * s / nf ≤ Real.sqrt p.γ := by
    have hs_nn : 0 ≤ s / nf := div_nonneg (sq_nonneg _) hnf_pos.le
    have hle1 : p.γ * (s / nf) ≤ Real.sqrt p.γ := by
      have h1 : p.γ * (s / nf) ≤ p.γ := by nlinarith only [hγ_pos, hs_div]
      have h2 : p.γ ≤ Real.sqrt p.γ := by
        exact Real.le_sqrt_of_sq_le (by nlinarith only [hγ_pos, hγ_lt])
      linarith only [h1, h2]
    linarith only [hle1, show p.γ * s / nf = p.γ * (s / nf) by ring]
  have hue0_cross :
      -(2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0 ≤
        (2 * Real.sqrt p.γ * p.β ^ 2 / nf) * ‖a‖ * ‖φ‖ * |e0| := by
    have hneg : -(2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0 =
        -((2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0) := by ring
    have h1 : -(2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0 ≤
        |(2 * p.γ * p.β ^ 2 * s / nf ^ 2) * u * e0| := by
      rw [hneg, ← abs_neg]; exact le_abs_self _
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)] at h1
    have h2 : (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * |u| * |e0| ≤
        (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * (‖a‖ * ‖φ‖) * |e0| := by gcongr
    have h3 : (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * (‖a‖ * ‖φ‖) * |e0| ≤
        (2 * Real.sqrt p.γ * p.β ^ 2 / nf) * ‖a‖ * ‖φ‖ * |e0| := by
      rw [show (2 * p.γ * p.β ^ 2 * s / nf ^ 2) * (‖a‖ * ‖φ‖) * |e0| =
          (p.γ * s / nf) * (2 * p.β ^ 2 / nf * ‖a‖ * ‖φ‖ * |e0|) by ring,
        show (2 * Real.sqrt p.γ * p.β ^ 2 / nf) * ‖a‖ * ‖φ‖ * |e0| =
          Real.sqrt p.γ * (2 * p.β ^ 2 / nf * ‖a‖ * ‖φ‖ * |e0|) by ring]
      exact mul_le_mul_of_nonneg_right hγs_sqrt_le (by positivity)
    linarith only [h1, h2, h3]
  have h16_bound :
      -(16 + p.β ^ 2) * ‖a‖ ^ 2 ≤ -(16 * s / nf) * ‖a‖ ^ 2 - p.β ^ 2 * ‖a‖ ^ 2 := by
    have h1 : 16 * (s / nf) ≤ 16 := by linarith only [hs_div]
    have h1' : 16 * s / nf = 16 * (s / nf) := by ring
    nlinarith only [h1, h1', sq_nonneg ‖a‖]
  have hsq1_nn : 0 ≤ (1 / nf) * (|e1| - 4 * ‖φ‖ * ‖a‖) ^ 2 := by positivity
  have hsq2_nn :
      0 ≤ (p.β ^ 2 / nf ^ 2) * (Real.sqrt p.γ * ‖φ‖ * |e0| - nf * ‖a‖) ^ 2 := by
    positivity
  have hsq1_id :
      -(1 / nf) * e1 ^ 2 + (8 / nf) * ‖a‖ * ‖φ‖ * |e1| - (16 * s / nf) * ‖a‖ ^ 2 =
        -(1 / nf) * (|e1| - 4 * ‖φ‖ * ‖a‖) ^ 2 := by
    have he1_sq : |e1| ^ 2 = e1 ^ 2 := sq_abs e1
    have hφ_sq : ‖φ‖ ^ 2 = s := rfl
    field_simp [hnf_pos.ne']; nlinarith only [he1_sq, hφ_sq]
  have hsq2_id :
      -(p.γ * p.β ^ 2 * s / nf ^ 2) * e0 ^ 2 +
          (2 * Real.sqrt p.γ * p.β ^ 2 / nf) * ‖a‖ * ‖φ‖ * |e0| -
          p.β ^ 2 * ‖a‖ ^ 2 =
        -(p.β ^ 2 / nf ^ 2) * (Real.sqrt p.γ * ‖φ‖ * |e0| - nf * ‖a‖) ^ 2 := by
    have he0_sq : |e0| ^ 2 = e0 ^ 2 := sq_abs e0
    have hφ_sq : ‖φ‖ ^ 2 = s := rfl
    have hγ_sq : Real.sqrt p.γ ^ 2 = p.γ := Real.sq_sqrt hγ_pos.le
    have hnum :
        p.γ * s * e0 ^ 2 - 2 * Real.sqrt p.γ * nf * ‖a‖ * ‖φ‖ * |e0| +
          nf ^ 2 * ‖a‖ ^ 2 =
        (Real.sqrt p.γ * ‖φ‖ * |e0| - nf * ‖a‖) ^ 2 := by
      calc p.γ * s * e0 ^ 2 - 2 * Real.sqrt p.γ * nf * ‖a‖ * ‖φ‖ * |e0| +
              nf ^ 2 * ‖a‖ ^ 2
          = Real.sqrt p.γ ^ 2 * ‖φ‖ ^ 2 * |e0| ^ 2 -
              2 * Real.sqrt p.γ * nf * ‖a‖ * ‖φ‖ * |e0| +
              nf ^ 2 * ‖a‖ ^ 2 := by rw [hγ_sq, hφ_sq, he0_sq]
        _ = (Real.sqrt p.γ * ‖φ‖ * |e0| - nf * ‖a‖) ^ 2 := by ring
    calc -(p.γ * p.β ^ 2 * s / nf ^ 2) * e0 ^ 2 +
            (2 * Real.sqrt p.γ * p.β ^ 2 / nf) * ‖a‖ * ‖φ‖ * |e0| -
            p.β ^ 2 * ‖a‖ ^ 2
        = -(p.β ^ 2 / nf ^ 2) * (p.γ * s * e0 ^ 2 -
            2 * Real.sqrt p.γ * nf * ‖a‖ * ‖φ‖ * |e0| + nf ^ 2 * ‖a‖ ^ 2) := by
          field_simp [hnf_pos.ne']
          ring
      _ = -(p.β ^ 2 / nf ^ 2) * (Real.sqrt p.γ * ‖φ‖ * |e0| - nf * ‖a‖) ^ 2 := by
          rw [hnum]
  linarith only [hquad_u, he1_quad, hue1_cross, hue0_cross, h16_bound,
    hsq1_nn, hsq2_nn, hsq1_id, hsq2_id]

private lemma detDeltaV_mu_part_le {p : HotParams} (hp : p.IsAdmissible)
    (φ a b c d : EuclideanSpace ℝ (Fin N)) :
    let nf := normFactor φ;
    let u := ⟪a, φ⟫_ℝ;
    let w := ⟪d, φ⟫_ℝ;
    -p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 -
      p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 -
      p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 +
      p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 +
      p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ +
      p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ - (2 * p.γ * p.β ^ 2 / nf) * u * ⟪b, φ⟫_ℝ) -
      p.μ * (2 * p.γ * p.β ^ 2 / nf) * u * ⟪c, φ⟫_ℝ +
      p.μ * (((4 * p.γ * (1 - p.β) / nf) - (2 * p.γ * p.β ^ 2 / nf)) * u * w +
        (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ) +
      p.μ * ((4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w +
        (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ) +
      p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ +
      p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) * ‖d‖ ^ 2 ≤
    -((10 / 16 : ℝ) * p.μ * p.γ * p.β) * (p.γ⁻¹ * ‖b‖ ^ 2 + p.γ⁻¹ * ‖c‖ ^ 2) +
      p.μ * ((3570 * p.β + 896) / (224 * p.β)) * ‖d‖ ^ 2 := by
  intro nf u w
  have hnf_pos : 0 < nf := normFactor_pos φ
  have hμ_pos := hp.μ_pos; have hμ_lt := hp.μ_lt_one
  have hβ_pos := hp.β_pos; have hβ_lt := hp.β_lt_one; have h1β_pos := hp.one_sub_β_pos
  have hγ_pos := hp.γ_pos; have hγ_lt := hp.γ_lt_one_div_sixteen
  have hβ2 : 0 ≤ p.β ^ 2 ∧ p.β ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith only [hβ_pos, hβ_lt]⟩
  have hγμ : 0 ≤ p.γ * p.μ ∧ p.γ * p.μ ≤ 1 / 16 :=
    ⟨by positivity, by nlinarith only [hγ_pos, hγ_lt, hμ_pos, hμ_lt]⟩
  have hγβ2μ : 0 ≤ p.γ * p.β ^ 2 * p.μ ∧ p.γ * p.β ^ 2 * p.μ ≤ 1 / 16 :=
    ⟨by positivity, by nlinarith only [hγμ.1, hγμ.2, hβ2.1, hβ2.2]⟩
  have hγβ2 : 0 ≤ p.γ * p.β ^ 2 ∧ p.γ * p.β ^ 2 ≤ 1 / 16 :=
    ⟨by positivity, by nlinarith only [hγ_pos, hγ_lt, hβ2.1, hβ2.2]⟩
  have hb_quad :
      -p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 ≤
        -((10 / 16 : ℝ) * p.μ * p.γ * p.β) * (p.γ⁻¹ * ‖b‖ ^ 2) -
          p.μ * (1 / 8 + p.β + 1 / 16) * ‖b‖ ^ 2 := by
    have h1 : (10 / 16 : ℝ) * p.μ * p.γ * p.β * (p.γ⁻¹ * ‖b‖ ^ 2) =
        (10 / 16 : ℝ) * p.μ * p.β * ‖b‖ ^ 2 := by
      rw [show (10 / 16 : ℝ) * p.μ * p.γ * p.β * (p.γ⁻¹ * ‖b‖ ^ 2) =
        ((10 / 16 : ℝ) * p.μ * p.β) * (p.γ * p.γ⁻¹) * ‖b‖ ^ 2 by ring,
        mul_inv_cancel₀ hγ_pos.ne', mul_one]
    have hc : (10 / 16 : ℝ) * p.β + (1 / 8 + p.β + 1 / 16) ≤
        2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ := by
      linarith only [hβ_lt, hγμ.2, hγβ2μ.2]
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hμ_pos.le (sq_nonneg ‖b‖))
    have hrew1 : -p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 =
        -((2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * (p.μ * ‖b‖ ^ 2)) := by ring
    have hrew2 : -((10 / 16 : ℝ) * p.μ * p.β * ‖b‖ ^ 2) -
        p.μ * (1 / 8 + p.β + 1 / 16) * ‖b‖ ^ 2 =
        -(((10 / 16 : ℝ) * p.β + (1 / 8 + p.β + 1 / 16)) * (p.μ * ‖b‖ ^ 2)) := by ring
    linarith only [h1, hmul, hrew1, hrew2]
  have hc_quad :
      -p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 ≤
        -((10 / 16 : ℝ) * p.μ * p.γ * p.β) * (p.γ⁻¹ * ‖c‖ ^ 2) -
          p.μ * (p.β / 4 + p.β + p.β / 16) * ‖c‖ ^ 2 := by
    have h1 : (10 / 16 : ℝ) * p.μ * p.γ * p.β * (p.γ⁻¹ * ‖c‖ ^ 2) =
        (10 / 16 : ℝ) * p.μ * p.β * ‖c‖ ^ 2 := by
      rw [show (10 / 16 : ℝ) * p.μ * p.γ * p.β * (p.γ⁻¹ * ‖c‖ ^ 2) =
        ((10 / 16 : ℝ) * p.μ * p.β) * (p.γ * p.γ⁻¹) * ‖c‖ ^ 2 by ring,
        mul_inv_cancel₀ hγ_pos.ne', mul_one]
    have hγβμ : p.γ * p.β * p.μ ≤ 1 / 16 := by nlinarith only [hγμ.1, hγμ.2, hβ_pos, hβ_lt]
    have hc : (10 / 16 : ℝ) * p.β + (p.β / 4 + p.β + p.β / 16) ≤
        2 * p.β - p.γ * p.β ^ 2 * p.μ := by
      nlinarith only [hβ_pos, hγβμ]
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hμ_pos.le (sq_nonneg ‖c‖))
    have hrew1 : -p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 =
        -((2 * p.β - p.γ * p.β ^ 2 * p.μ) * (p.μ * ‖c‖ ^ 2)) := by ring
    have hrew2 : -((10 / 16 : ℝ) * p.μ * p.β * ‖c‖ ^ 2) -
        p.μ * (p.β / 4 + p.β + p.β / 16) * ‖c‖ ^ 2 =
        -(((10 / 16 : ℝ) * p.β + (p.β / 4 + p.β + p.β / 16)) * (p.μ * ‖c‖ ^ 2)) := by ring
    linarith only [h1, hmul, hrew1, hrew2]
  have ha_mu_quad :
      p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 -
          p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 ≤
        -p.μ * (7 / 8 + 9 / 16 + 1 / (16 * p.β)) * ‖a‖ ^ 2 := by
    have h1β_sq : (1 - p.β) ^ 2 ≤ 1 := by nlinarith only [hβ_pos, hβ_lt]
    have hc : 2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2 ≤ 17 / 8 := by
      nlinarith only [h1β_sq, hγμ.2]
    have hmul := mul_le_mul_of_nonneg_right hc (mul_nonneg hμ_pos.le (sq_nonneg ‖a‖))
    have hsplit : p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 =
        p.μ * (17 / 8 + 7 / 8 + 9 / 16 + 1 / (16 * p.β)) * ‖a‖ ^ 2 := by
      field_simp [hβ_pos.ne']; ring
    have hrew1 : p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 =
        (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * (p.μ * ‖a‖ ^ 2) := by ring
    have hrew2 : p.μ * (17 / 8 + 7 / 8 + 9 / 16 + 1 / (16 * p.β)) * ‖a‖ ^ 2 -
        p.μ * (7 / 8 + 9 / 16 + 1 / (16 * p.β)) * ‖a‖ ^ 2 =
        (17 / 8 : ℝ) * (p.μ * ‖a‖ ^ 2) := by ring
    linarith only [hmul, hsplit, hrew1, hrew2]
  have hcb_term :
      p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ ≤ 2 * p.μ * p.β * ‖c‖ * ‖b‖ := by
    have habs : |2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β| ≤ 2 * p.β := by
      have hγβμ : 0 ≤ p.γ * p.β * p.μ ∧ p.γ * p.β * p.μ ≤ 1 / 16 :=
        ⟨by positivity, by nlinarith only [hγμ.1, hγμ.2, hβ_pos, hβ_lt]⟩
      rw [abs_le]; constructor <;> nlinarith only [hγβμ.1, hγβμ.2, hβ_pos, hβ_lt]
    calc _ ≤ |p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ| := le_abs_self _
        _ = p.μ * |2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β| * |⟪c, b⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos hμ_pos]
        _ ≤ p.μ * (2 * p.β) * (‖c‖ * ‖b‖) := by gcongr; exact abs_real_inner_le_norm c b
        _ = 2 * p.μ * p.β * ‖c‖ * ‖b‖ := by ring
  have hab_term :
      p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ - (2 * p.γ * p.β ^ 2 / nf) * u * ⟪b, φ⟫_ℝ) ≤
        (3 / 8 : ℝ) * p.μ * ‖a‖ * ‖b‖ := by
    have h1 : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := (le_abs_self _).trans (abs_real_inner_le_norm a b)
    have h2 : -(u * ⟪b, φ⟫_ℝ) / nf ≤ ‖a‖ * ‖b‖ :=
      (div_le_div_of_nonneg_right (neg_le_abs _) hnf_pos.le).trans (abs_inner_phi_prod_le a b φ)
    have hrew :
        p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ - (2 * p.γ * p.β ^ 2 / nf) * u * ⟪b, φ⟫_ℝ) =
        p.μ * (4 * p.γ * p.μ * (1 - p.β)) * ⟪a, b⟫_ℝ +
          p.μ * (2 * p.γ * p.β ^ 2) * (-(u * ⟪b, φ⟫_ℝ) / nf) := by ring
    have hc1 : p.μ * (4 * p.γ * p.μ * (1 - p.β)) ≤ (1 / 4 : ℝ) * p.μ := by
      have : 4 * p.γ * p.μ * (1 - p.β) ≤ 1 / 4 := by nlinarith only [hγμ.1, hγμ.2, hβ_pos, hβ_lt]
      nlinarith only [this, hμ_pos]
    have hc2 : p.μ * (2 * p.γ * p.β ^ 2) ≤ (1 / 8 : ℝ) * p.μ := by nlinarith only [hμ_pos, hγβ2.2]
    have hpos1 : 0 ≤ p.μ * (4 * p.γ * p.μ * (1 - p.β)) := by positivity
    have hpos2 : 0 ≤ p.μ * (2 * p.γ * p.β ^ 2) := by positivity
    have hb1 : p.μ * (4 * p.γ * p.μ * (1 - p.β)) * ⟪a, b⟫_ℝ ≤ (1 / 4 : ℝ) * p.μ * (‖a‖ * ‖b‖) :=
      (mul_le_mul_of_nonneg_left h1 hpos1).trans (mul_le_mul_of_nonneg_right hc1 (by positivity))
    have hb2 : p.μ * (2 * p.γ * p.β ^ 2) * (-(u * ⟪b, φ⟫_ℝ) / nf) ≤
        (1 / 8 : ℝ) * p.μ * (‖a‖ * ‖b‖) :=
      (mul_le_mul_of_nonneg_left h2 hpos2).trans (mul_le_mul_of_nonneg_right hc2 (by positivity))
    linarith only [hrew, hb1, hb2]
  have hac_term :
      -p.μ * (2 * p.γ * p.β ^ 2 / nf) * u * ⟪c, φ⟫_ℝ ≤ (1 / 8 : ℝ) * p.μ * ‖a‖ * ‖c‖ := by
    have h2 : -(u * ⟪c, φ⟫_ℝ) / nf ≤ ‖a‖ * ‖c‖ :=
      (div_le_div_of_nonneg_right (neg_le_abs _) hnf_pos.le).trans (abs_inner_phi_prod_le a c φ)
    have hrew : -p.μ * (2 * p.γ * p.β ^ 2 / nf) * u * ⟪c, φ⟫_ℝ =
        p.μ * (2 * p.γ * p.β ^ 2) * (-(u * ⟪c, φ⟫_ℝ) / nf) := by ring
    have hc2 : p.μ * (2 * p.γ * p.β ^ 2) ≤ (1 / 8 : ℝ) * p.μ := by nlinarith only [hμ_pos, hγβ2.2]
    have hb2 : p.μ * (2 * p.γ * p.β ^ 2) * (-(u * ⟪c, φ⟫_ℝ) / nf) ≤
        (1 / 8 : ℝ) * p.μ * (‖a‖ * ‖c‖) :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right hc2 (by positivity))
    linarith only [hrew, hb2]
  have had_term :
      p.μ * (((4 * p.γ * (1 - p.β) / nf) - (2 * p.γ * p.β ^ 2 / nf)) * u * w +
        (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ) ≤
        (21 / 8 : ℝ) * p.μ * ‖a‖ * ‖d‖ := by
    have h2 : ⟪a, d⟫_ℝ ≤ ‖a‖ * ‖d‖ := (le_abs_self _).trans (abs_real_inner_le_norm a d)
    have hrew : ((4 * p.γ * (1 - p.β) / nf) - (2 * p.γ * p.β ^ 2 / nf)) * u * w =
        (4 * p.γ * (1 - p.β) - 2 * p.γ * p.β ^ 2) * (u * w / nf) := by ring
    have huw_le : |u * w / nf| ≤ ‖a‖ * ‖d‖ := by
      rw [abs_div, abs_of_pos hnf_pos]; exact abs_inner_phi_prod_le a d φ
    have h1' : (4 * p.γ * (1 - p.β) - 2 * p.γ * p.β ^ 2) * (u * w / nf) ≤
        (4 * p.γ * (1 - p.β) + 2 * p.γ * p.β ^ 2) * (‖a‖ * ‖d‖) := by
      calc _ ≤ |(4 * p.γ * (1 - p.β) - 2 * p.γ * p.β ^ 2) * (u * w / nf)| := le_abs_self _
          _ = |4 * p.γ * (1 - p.β) - 2 * p.γ * p.β ^ 2| * |u * w / nf| := abs_mul _ _
          _ ≤ (4 * p.γ * (1 - p.β) + 2 * p.γ * p.β ^ 2) * (‖a‖ * ‖d‖) := by
            gcongr; rw [abs_le]; constructor <;> nlinarith only [hγ_pos, hβ_pos, h1β_pos]
    have hsum_c : (4 * p.γ * (1 - p.β) + 2 * p.γ * p.β ^ 2) +
        (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) ≤ 21 / 8 := by
      nlinarith only [hγ_pos, hγ_lt, hβ_pos, h1β_pos, hγβ2.2, hγμ.2]
    have hcomb : (4 * p.γ * (1 - p.β) - 2 * p.γ * p.β ^ 2) * (u * w / nf) +
        (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ ≤ (21 / 8 : ℝ) * (‖a‖ * ‖d‖) := by
      have h2' := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ 2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β))
      have hmul := mul_le_mul_of_nonneg_right hsum_c (mul_nonneg (norm_nonneg a) (norm_nonneg d))
      linarith only [h1', h2', hmul]
    rw [hrew]
    nlinarith only [hcomb, hμ_pos]
  have hbd_term :
      p.μ * ((4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w +
        (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ) ≤
        (21 / 8 : ℝ) * p.μ * ‖b‖ * ‖d‖ := by
    have h1 : (4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w ≤ (4 * p.γ) * (‖b‖ * ‖d‖) := by
      calc (4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w = (4 * p.γ) * ((⟪b, φ⟫_ℝ * w) / nf) := by ring
          _ ≤ (4 * p.γ) * (|⟪b, φ⟫_ℝ * w| / nf) := by gcongr; exact le_abs_self _
          _ ≤ (4 * p.γ) * (‖b‖ * ‖d‖) := by gcongr; exact abs_inner_phi_prod_le b d φ
    have habs_c : |-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hγμ.1, hγμ.2, hγβ2μ.1, hγβ2μ.2]
    have h2 : (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ ≤ 2 * (‖b‖ * ‖d‖) := by
      calc _ ≤ |(-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ| := le_abs_self _
          _ = |-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ| * |⟪b, d⟫_ℝ| := abs_mul _ _
          _ ≤ 2 * (‖b‖ * ‖d‖) := by gcongr; exact abs_real_inner_le_norm b d
    have hcomb : (4 * p.γ / nf) * ⟪b, φ⟫_ℝ * w +
        (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ ≤ (21 / 8 : ℝ) * (‖b‖ * ‖d‖) := by
      have hmul := mul_le_mul_of_nonneg_right (by linarith only [hγ_lt] : 4 * p.γ + 2 ≤ 21 / 8)
        (mul_nonneg (norm_nonneg b) (norm_nonneg d))
      linarith only [h1, h2, hmul]
    nlinarith only [hcomb, hμ_pos]
  have hcd_term :
      p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ ≤ 2 * p.μ * ‖c‖ * ‖d‖ := by
    have habs : |2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith only [hγβ2μ.1, hγβ2μ.2, hβ_pos, hβ_lt]
    calc _ ≤ |p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ| := le_abs_self _
        _ = p.μ * |2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β| * |⟪c, d⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_pos hμ_pos]
        _ ≤ p.μ * 2 * (‖c‖ * ‖d‖) := by gcongr; exact abs_real_inner_le_norm c d
        _ = 2 * p.μ * ‖c‖ * ‖d‖ := by ring
  have hd_quad :
      p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) * ‖d‖ ^ 2 ≤ (3 / 16 : ℝ) * p.μ * ‖d‖ ^ 2 := by
    have hc : p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) ≤ (3 / 16 : ℝ) * p.μ := by
      nlinarith only [hμ_pos, hγμ.2, hγβ2μ.2]
    nlinarith only [hc, sq_nonneg ‖d‖]
  have hsq3 : 0 ≤ (p.μ / 8) * (‖b‖ - (21 / 2 : ℝ) * ‖d‖) ^ 2 := by positivity
  have hsq4 : 0 ≤ (p.μ / (4 * p.β)) * (p.β * ‖c‖ - 4 * ‖d‖) ^ 2 := by positivity
  have hsq5 : 0 ≤ (7 * p.μ / 8) * (‖a‖ - (3 / 2 : ℝ) * ‖d‖) ^ 2 := by positivity
  have hsq6 : 0 ≤ p.μ * p.β * (‖b‖ - ‖c‖) ^ 2 := by positivity
  have hsq7 : 0 ≤ (p.μ / 16) * (‖b‖ - 3 * ‖a‖) ^ 2 := by positivity
  have hsq8 : 0 ≤ (p.μ / (16 * p.β)) * (p.β * ‖c‖ - ‖a‖) ^ 2 := by positivity
  have hsos_id :
      -p.μ * (1 / 8 + p.β + 1 / 16) * ‖b‖ ^ 2 -
        p.μ * (p.β / 4 + p.β + p.β / 16) * ‖c‖ ^ 2 -
        p.μ * (7 / 8 + 9 / 16 + 1 / (16 * p.β)) * ‖a‖ ^ 2 +
        2 * p.μ * p.β * ‖c‖ * ‖b‖ +
        (3 / 8 : ℝ) * p.μ * ‖a‖ * ‖b‖ +
        (1 / 8 : ℝ) * p.μ * ‖a‖ * ‖c‖ +
        (21 / 8 : ℝ) * p.μ * ‖a‖ * ‖d‖ +
        (21 / 8 : ℝ) * p.μ * ‖b‖ * ‖d‖ +
        2 * p.μ * ‖c‖ * ‖d‖ +
        (3 / 16 : ℝ) * p.μ * ‖d‖ ^ 2 =
      p.μ * ((3570 * p.β + 896) / (224 * p.β)) * ‖d‖ ^ 2 -
        ((p.μ / 8) * (‖b‖ - (21 / 2 : ℝ) * ‖d‖) ^ 2 +
         (p.μ / (4 * p.β)) * (p.β * ‖c‖ - 4 * ‖d‖) ^ 2 +
         (7 * p.μ / 8) * (‖a‖ - (3 / 2 : ℝ) * ‖d‖) ^ 2 +
         p.μ * p.β * (‖b‖ - ‖c‖) ^ 2 +
         (p.μ / 16) * (‖b‖ - 3 * ‖a‖) ^ 2 +
         (p.μ / (16 * p.β)) * (p.β * ‖c‖ - ‖a‖) ^ 2) := by
    field_simp [hβ_pos.ne']; ring
  linarith only [hb_quad, hc_quad, ha_mu_quad, hcb_term, hab_term, hac_term, had_term,
    hbd_term, hcd_term, hd_quad, hsq3, hsq4, hsq5, hsq6, hsq7, hsq8, hsos_id]

private lemma detDeltaV_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    detDeltaV p φ θStar θ₀ θ ϑ η ≤
      -driftC1 p * lyapV p θStar θ ϑ + driftC3 p θStar θ₀ := by
  dsimp only [detDeltaV]
  rw [driftC1_def, driftC3_def, lyapV_def]
  set a := thetaBar p φ θStar θ₀ θ η - ϑ
  set b := ϑ - θStar
  set c := θ - ϑ
  set d := θStar - θ₀
  set e0 := ⟪θ - θStar, φ⟫_ℝ
  set e1 := ⟪thetaNext p φ θStar θ₀ θ ϑ η - θStar, φ⟫_ℝ
  have hμ_pos := hp.μ_pos; have hβ_pos := hp.β_pos; have hγ_pos := hp.γ_pos
  have hden_pos : 0 < 16 + p.β ^ 2 + p.μ * ((57 * p.β + 1) / (16 * p.β)) := by positivity
  have hγ_cross := (le_div_iff₀ hden_pos).mp hp.γ_le
  have ha_coeff :
      (16 + p.β ^ 2) + p.μ * ((57 * p.β + 1) / (16 * p.β)) ≤ p.β * (2 - p.β) / p.γ := by
    rw [le_div_iff₀ hγ_pos, mul_comm]; exact hγ_cross
  have ha_main :
      -(p.β * (2 - p.β) / p.γ) * ‖a‖ ^ 2 ≤
        -(16 + p.β ^ 2) * ‖a‖ ^ 2 - p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right (neg_le_neg ha_coeff) (sq_nonneg ‖a‖)
    linarith only [hmul, show -((16 + p.β ^ 2) + p.μ * ((57 * p.β + 1) / (16 * p.β))) * ‖a‖ ^ 2 =
      -(16 + p.β ^ 2) * ‖a‖ ^ 2 - p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 by ring]
  have hphi := detDeltaV_phi_part_le hp φ a e0 e1
  have hmu := detDeltaV_mu_part_le hp φ a b c d
  dsimp only at hphi hmu
  have hsplit :
      (-(2 / normFactor φ) * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) * e1 ^ 2 +
        (4 * (1 - (3 / 2 : ℝ) * p.β) / normFactor φ) * ⟪a, φ⟫_ℝ * e1 -
        (p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * e0 ^ 2 -
        (2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2) * ⟪a, φ⟫_ℝ * e0 -
        (2 * p.β ^ 2 / normFactor φ) * ⟪a, φ⟫_ℝ ^ 2 -
        (p.β * (2 - p.β) / p.γ) * ‖a‖ ^ 2 +
        (4 * p.μ * p.γ / normFactor φ) * e1 ^ 2 -
        p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 -
        p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 +
        p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 +
        p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ +
        p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ -
          (2 * p.γ * p.β ^ 2 / normFactor φ) * ⟪a, φ⟫_ℝ * ⟪b, φ⟫_ℝ) -
        p.μ * (2 * p.γ * p.β ^ 2 / normFactor φ) * ⟪a, φ⟫_ℝ * ⟪c, φ⟫_ℝ +
        p.μ * (((4 * p.γ * (1 - p.β) / normFactor φ) -
            (2 * p.γ * p.β ^ 2 / normFactor φ)) * ⟪a, φ⟫_ℝ * ⟪d, φ⟫_ℝ +
          (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ) +
        p.μ * ((4 * p.γ / normFactor φ) * ⟪b, φ⟫_ℝ * ⟪d, φ⟫_ℝ +
          (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ) +
        p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ +
        p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) * ‖d‖ ^ 2) =
      (-(2 / normFactor φ) * (1 - p.γ * ‖φ‖ ^ 2 / normFactor φ) * e1 ^ 2 +
        4 * (1 - (3 / 2 : ℝ) * p.β) / normFactor φ * ⟪a, φ⟫_ℝ * e1 -
        p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2 * e0 ^ 2 -
        2 * p.γ * p.β ^ 2 * ‖φ‖ ^ 2 / normFactor φ ^ 2 * ⟪a, φ⟫_ℝ * e0 -
        2 * p.β ^ 2 / normFactor φ * ⟪a, φ⟫_ℝ ^ 2 -
        (16 + p.β ^ 2) * ‖a‖ ^ 2 +
        4 * p.μ * p.γ / normFactor φ * e1 ^ 2) +
      (-p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2 -
        p.μ * (2 - 2 * p.γ * p.μ - p.γ * p.β ^ 2 * p.μ) * ‖b‖ ^ 2 -
        p.μ * (2 * p.β - p.γ * p.β ^ 2 * p.μ) * ‖c‖ ^ 2 +
        p.μ * (2 * (1 - p.β) ^ 2 + 2 * p.γ * p.μ * (1 - p.β) ^ 2) * ‖a‖ ^ 2 +
        p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, b⟫_ℝ +
        p.μ * (4 * p.γ * p.μ * (1 - p.β) * ⟪a, b⟫_ℝ -
          2 * p.γ * p.β ^ 2 / normFactor φ * ⟪a, φ⟫_ℝ * ⟪b, φ⟫_ℝ) -
        p.μ * (2 * p.γ * p.β ^ 2 / normFactor φ) * ⟪a, φ⟫_ℝ * ⟪c, φ⟫_ℝ +
        p.μ * ((4 * p.γ * (1 - p.β) / normFactor φ -
            2 * p.γ * p.β ^ 2 / normFactor φ) * ⟪a, φ⟫_ℝ * ⟪d, φ⟫_ℝ +
          (2 * (1 - p.β) + 4 * p.γ * p.μ * (1 - p.β)) * ⟪a, d⟫_ℝ) +
        p.μ * (4 * p.γ / normFactor φ * ⟪b, φ⟫_ℝ * ⟪d, φ⟫_ℝ +
          (-2 + 4 * p.γ * p.μ + 2 * p.γ * p.β ^ 2 * p.μ) * ⟪b, d⟫_ℝ) +
        p.μ * (2 * p.γ * p.β ^ 2 * p.μ - 2 * p.β) * ⟪c, d⟫_ℝ +
        p.μ * (2 * p.γ * p.μ + p.γ * p.β ^ 2 * p.μ) * ‖d‖ ^ 2) +
      (-(p.β * (2 - p.β) / p.γ) * ‖a‖ ^ 2 -
        (-(16 + p.β ^ 2) * ‖a‖ ^ 2 - p.μ * ((57 * p.β + 1) / (16 * p.β)) * ‖a‖ ^ 2)) := by ring
  linarith only [hsplit, ha_main, hphi, hmu]

/-- Deterministic one-step Lyapunov increment inequality (`Eq. (18)`, `main.tex:217–223`) for
admissible gains `p`:
`V(θ_{k+1}, ϑ_{k+1}) - V(θ_k, ϑ_k) ≤ -c₁ V(θ_k, ϑ_k) + c₃ + Z_k η_{k+1} + quadCoeff * η_{k+1}^2`. -/
theorem lyapV_step_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    lyapV p θStar (thetaNext p φ θStar θ₀ θ ϑ η) (varthetaNext p φ θStar θ₀ θ ϑ η) -
        lyapV p θStar θ ϑ ≤
      -driftC1 p * lyapV p θStar θ ϑ + driftC3 p θStar θ₀ +
        noiseLinFactor p φ θStar θ₀ θ ϑ * η + noiseQuadCoeff p * η ^ 2 := by
  rw [lyapV_step_identity hp]
  have hdet := detDeltaV_le hp φ θStar θ₀ θ ϑ η
  have hquad := mul_le_mul_of_nonneg_right (quadCoeffExact_le hp φ) (sq_nonneg η)
  linarith only [hdet, hquad]

/-- Absolute-value corollary of `lyapV_step_le` with `φ`-uniform noise coefficients. -/
theorem lyapV_step_abs_le {p : HotParams} (hp : p.IsAdmissible)
    (φ θStar θ₀ θ ϑ : EuclideanSpace ℝ (Fin N)) (η : ℝ) :
    lyapV p θStar (thetaNext p φ θStar θ₀ θ ϑ η) (varthetaNext p φ θStar θ₀ θ ϑ η) -
        lyapV p θStar θ ϑ ≤
      -driftC1 p * lyapV p θStar θ ϑ + driftC3 p θStar θ₀ +
        noiseLinearCoeff p θStar θ₀ θ ϑ * |η| + noiseQuadCoeff p * |η| ^ 2 := by
  have hstep := lyapV_step_le hp φ θStar θ₀ θ ϑ η
  have hlin : noiseLinFactor p φ θStar θ₀ θ ϑ * η ≤
      noiseLinearCoeff p θStar θ₀ θ ϑ * |η| := by
    calc noiseLinFactor p φ θStar θ₀ θ ϑ * η
        ≤ |noiseLinFactor p φ θStar θ₀ θ ϑ * η| := le_abs_self _
        _ = |noiseLinFactor p φ θStar θ₀ θ ϑ| * |η| := abs_mul _ _
        _ ≤ noiseLinearCoeff p θStar θ₀ θ ϑ * |η| :=
          mul_le_mul_of_nonneg_right (abs_noiseLinFactor_le hp φ θStar θ₀ θ ϑ) (abs_nonneg η)
  have hsq : noiseQuadCoeff p * |η| ^ 2 = noiseQuadCoeff p * η ^ 2 := by rw [sq_abs]
  linarith only [hstep, hlin, hsq]

end DeterministicDrift

end

end Papers.arxiv_2103_12868
