module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C. H. Leung, María E. Gibbs, and Philip E. Paré, "The Impact of Vaccine Hesitancy on Epidemic
Spreading", arXiv:2109.14000 (v1), https://arxiv.org/abs/2109.14000. Original paper copyright (c)
2021 C. H. Leung, María E. Gibbs, and Philip E. Paré, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_14000.Model

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Forward Invariance of the Admissible Simplex and Uniqueness of Solutions

Forward invariance of the admissible simplex $\mathcal{S}$, the vaccinated compartment ceiling
$0 \le V(t) \le \underline{\kappa}$, population conservation $S(t) + I(t) + R(t) + V(t) = 1$,
uniqueness of solutions on $[t_0, \infty)$, and a closed-form counterexample illustrating the
time-domain bound $t \ge t_0$ in Lemma II.2 of C. H. Leung, María E. Gibbs, and Philip E. Paré,
*"The Impact of Vaccine Hesitancy on Epidemic Spreading"*, `arXiv:2109.14000v1`.

## Main declarations

* `Papers.arxiv_2109_14000.«sirs-v».IsSirsvSolutionOn`: differentiability predicate for trajectories
  solving the grouped SIRS-$V_\kappa$ ODE on a time set.
* `Papers.arxiv_2109_14000.sum_eq_one_of_sirsvSolutionOn_Ici`: unit total population conservation
  for $t \ge t_0$.
* `Papers.arxiv_2109_14000.vaccinated_mem_Icc_kappaBar`: permissible vaccinated range
  $0 \le V(t) \le \underline{\kappa}$ for all $t \ge t_0$ (Lemma II.1).
* `Papers.arxiv_2109_14000.compartments_mem_Icc_one_and_sum_eq_one`,
  `Papers.arxiv_2109_14000.mem_admissibleSimplex_of_sirsvSolution`: forward invariance of $[0, 1]^4$
  and $\mathcal{S}$ for all $t \ge t_0$ (repaired Lemma II.2).
* `Papers.arxiv_2109_14000.lemma_2_2_t_ge_zero_counterexample`: closed-form global solution on
  $\mathbb{R}$ satisfying Assumption 1 at $t_0 = 1$ whose susceptible compartment exits $[0, 1]$ at
  $t = 0$.
* `Papers.arxiv_2109_14000.sirsvFlow_mem_admissibleSimplex`,
  `Papers.arxiv_2109_14000.hasDerivAt_sirsvFlow`,
  `Papers.arxiv_2109_14000.eq_sirsvFlow_of_sirsvSolution`: forward invariance, ODE satisfaction,
  and uniqueness for `sirsvFlow` on $\mathcal{S}$.

## Source correspondence

* `main.tex` (`arXiv:2109.14000v1`):
  * Section II (line 782): Lemma II.1 (`vaccinated_mem_Icc_kappaBar`).
  * Section II (line 807): Lemma II.2 (`compartments_mem_Icc_one_and_sum_eq_one`,
    `mem_admissibleSimplex_of_sirsvSolution`).
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2109_14000

open «sirs-v»

/-! ### Smooth negative-part squared energy helper -/

private noncomputable def negPartSq (x : ℝ) : ℝ := (max 0 (-x)) ^ 2

private lemma negPartSq_nonneg (x : ℝ) : 0 ≤ negPartSq x := sq_nonneg _

private lemma negPartSq_eq_zero_iff (x : ℝ) : negPartSq x = 0 ↔ 0 ≤ x := by
  simp only [negPartSq, sq_eq_zero_iff, max_eq_left_iff, Left.neg_nonpos_iff]

private lemma hasDerivAt_negPartSq (x : ℝ) : HasDerivAt negPartSq (-2 * max 0 (-x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hmax : max 0 (-x) = -x := max_eq_right hpos.le
    have hev : negPartSq =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ 2 := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : 0 < -y := neg_pos.mpr hy
      simp only [negPartSq, max_eq_right hy'.le, neg_sq]
    have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2) (-2 * max 0 (-x)) x := by
      convert hasDerivAt_pow 2 x using 1
      rw [hmax]
      ring
    exact hd.congr_of_eventuallyEq hev
  · simp only [neg_zero, max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    simp only [zero_add, negPartSq, neg_zero, max_self, sq, smul_eq_mul, mul_zero,
      sub_zero, Real.norm_eq_abs, abs_mul]
    have hm : |max 0 (-h)| ≤ |h| := by
      rcases le_total 0 (-h) with h0 | h0
      · rw [max_eq_right h0, abs_neg]
      · rw [max_eq_left h0, abs_zero]
        exact abs_nonneg h
    calc |max 0 (-h)| * |max 0 (-h)| ≤ |h| * |h| := mul_le_mul hm hm (abs_nonneg _) (abs_nonneg _)
      _ ≤ c * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg h)
  · have hneg : -x < 0 := neg_neg_of_pos hx
    have hmax : max 0 (-x) = 0 := max_eq_left hneg.le
    have hev : negPartSq =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hy' : -y < 0 := neg_neg_of_pos hy
      simp only [negPartSq, max_eq_left hy'.le, sq, mul_zero]
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (-2 * max 0 (-x)) x := by
      rw [hmax, mul_zero]
      exact hasDerivAt_const x 0
    exact hd.congr_of_eventuallyEq hev

private lemma two_mul_le_sq_add_sq (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma pointwise_sirsv_energy_bound {β γ ρ κ ω M : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω) (hM : 0 ≤ M)
    {z : EuclideanSpace ℝ (Fin 4)}
    (hIs : 0 ≤ z 1) (hM0 : |z 0| ≤ M) (hM2 : |z 2| ≤ M) (hM3 : |z 3| ≤ M) :
    (-2 * max 0 (-z 0)) * sirsvField β γ ρ κ ω z 0 +
      (-2 * max 0 (-z 2)) * sirsvField β γ ρ κ ω z 2 +
      (-2 * max 0 (-z 3)) * sirsvField β γ ρ κ ω z 3 +
      (-2 * max 0 (-(κ - z 3))) * (-sirsvField β γ ρ κ ω z 3) ≤
    (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) *
      (negPartSq (z 0) + negPartSq (z 2) + negPartSq (z 3) + negPartSq (κ - z 3)) := by
  have hv_abs : |1 - z 3 / κ| ≤ 1 + M / κ := by
    calc |1 - z 3 / κ| ≤ |1| + |z 3 / κ| := abs_sub 1 (z 3 / κ)
      _ = 1 + |z 3| / κ := by rw [abs_one, abs_div, abs_of_pos hκ]
      _ ≤ 1 + M / κ := by gcongr
  have h1 : -(1 - z 3 / κ) ≤ 1 + M / κ := (neg_le_abs _).trans hv_abs
  have ht0 : (-2 * max 0 (-z 0)) * sirsvField β γ ρ κ ω z 0 ≤
      (2 * ρ * (1 + M / κ) + ω) * negPartSq (z 0) + ω * negPartSq (z 2) := by
    rcases lt_or_ge (z 0) 0 with h0 | h0
    · set u0 := max 0 (-z 0)
      have hu0 : 0 ≤ u0 := le_max_left 0 _
      have hu0_eq : u0 = -z 0 := max_eq_right (neg_pos.mpr h0).le
      have hsq0 : negPartSq (z 0) = u0 ^ 2 := rfl
      have hβ_nonneg : 0 ≤ 2 * β * z 1 * u0 ^ 2 := by positivity
      have hρ_le : -2 * ρ * (1 - z 3 / κ) * u0 ^ 2 ≤ 2 * ρ * (1 + M / κ) * u0 ^ 2 := by
        calc -2 * ρ * (1 - z 3 / κ) * u0 ^ 2
            = 2 * ρ * u0 ^ 2 * (-(1 - z 3 / κ)) := by ring
          _ ≤ 2 * ρ * u0 ^ 2 * (1 + M / κ) := by gcongr
          _ = 2 * ρ * (1 + M / κ) * u0 ^ 2 := by ring
      have hω_le : -2 * ω * u0 * z 2 ≤ ω * u0 ^ 2 + ω * negPartSq (z 2) := by
        rcases lt_or_ge (z 2) 0 with h2 | h2
        · set u2 := max 0 (-z 2)
          have hu2_eq : u2 = -z 2 := max_eq_right (neg_pos.mpr h2).le
          have hsq2 : negPartSq (z 2) = u2 ^ 2 := rfl
          have hz2 : z 2 = -u2 := by linarith
          rw [hsq2, hz2]
          have hsq := two_mul_le_sq_add_sq u0 u2
          calc -2 * ω * u0 * (-u2) = ω * (2 * u0 * u2) := by ring
            _ ≤ ω * (u0 ^ 2 + u2 ^ 2) := mul_le_mul_of_nonneg_left hsq hω.le
            _ = ω * u0 ^ 2 + ω * u2 ^ 2 := by ring
        · rw [(negPartSq_eq_zero_iff _).mpr h2, mul_zero, add_zero]
          have hnonneg : 0 ≤ 2 * ω * u0 * z 2 := by positivity
          have hsq_nonneg : 0 ≤ ω * u0 ^ 2 := by positivity
          linarith
      have hrew : (-2 * u0) * sirsvField β γ ρ κ ω z 0 =
          -(2 * β * z 1 * u0 ^ 2) + (-2 * ρ * (1 - z 3 / κ) * u0 ^ 2) +
            (-2 * ω * u0 * z 2) := by
        simp only [sirsvField_apply_zero]
        have hz0 : z 0 = -u0 := by linarith
        rw [hz0]; ring
      change (-2 * u0) * sirsvField β γ ρ κ ω z 0 ≤ _
      rw [hrew, hsq0]
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h0), mul_zero, zero_mul]
      exact add_nonneg (mul_nonneg (by positivity) (negPartSq_nonneg _))
        (mul_nonneg hω.le (negPartSq_nonneg _))
  have ht2 : (-2 * max 0 (-z 2)) * sirsvField β γ ρ κ ω z 2 ≤
      2 * ρ * (1 + M / κ) * negPartSq (z 2) := by
    rcases lt_or_ge (z 2) 0 with h2 | h2
    · set u2 := max 0 (-z 2)
      have hu2 : 0 ≤ u2 := le_max_left 0 _
      have hu2_eq : u2 = -z 2 := max_eq_right (neg_pos.mpr h2).le
      have hsq2 : negPartSq (z 2) = u2 ^ 2 := rfl
      have hγ_nonneg : 0 ≤ 2 * γ * z 1 * u2 := by positivity
      have hω_nonneg : 0 ≤ 2 * ω * u2 ^ 2 := by positivity
      have hρ_le : -2 * ρ * (1 - z 3 / κ) * u2 ^ 2 ≤ 2 * ρ * (1 + M / κ) * u2 ^ 2 := by
        calc -2 * ρ * (1 - z 3 / κ) * u2 ^ 2
            = 2 * ρ * u2 ^ 2 * (-(1 - z 3 / κ)) := by ring
          _ ≤ 2 * ρ * u2 ^ 2 * (1 + M / κ) := by gcongr
          _ = 2 * ρ * (1 + M / κ) * u2 ^ 2 := by ring
      have hrew : (-2 * u2) * sirsvField β γ ρ κ ω z 2 =
          -(2 * γ * z 1 * u2) - 2 * ω * u2 ^ 2 + (-2 * ρ * (1 - z 3 / κ) * u2 ^ 2) := by
        simp only [sirsvField_apply_two]
        have hz2 : z 2 = -u2 := by linarith
        rw [hz2]; ring
      change (-2 * u2) * sirsvField β γ ρ κ ω z 2 ≤ _
      rw [hrew, hsq2]
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h2), mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (negPartSq_nonneg _)
  have ht3 : (-2 * max 0 (-z 3)) * sirsvField β γ ρ κ ω z 3 ≤
      ρ * (1 + M / κ) * negPartSq (z 0) + ρ * (1 + M / κ) * negPartSq (z 2) +
        2 * ρ * (1 + M / κ) * negPartSq (z 3) := by
    rcases lt_or_ge (z 3) 0 with h3 | h3
    · set u3 := max 0 (-z 3)
      have hu3 : 0 ≤ u3 := le_max_left 0 _
      have hu3_eq : u3 = -z 3 := max_eq_right (neg_pos.mpr h3).le
      have hsq3 : negPartSq (z 3) = u3 ^ 2 := rfl
      have hv_pos : 0 ≤ 1 - z 3 / κ := by
        have : z 3 / κ < 0 := div_neg_of_neg_of_pos h3 hκ
        linarith
      have hv_ub : 1 - z 3 / κ ≤ 1 + M / κ := (le_abs_self _).trans hv_abs
      have hpair : ∀ x : ℝ, -2 * ρ * (1 - z 3 / κ) * u3 * x ≤
          ρ * (1 + M / κ) * (u3 ^ 2 + negPartSq x) := fun x ↦ by
        rcases lt_or_ge x 0 with hx | hx
        · set ux := max 0 (-x)
          have hux_eq : ux = -x := max_eq_right (neg_pos.mpr hx).le
          have hsqx : negPartSq x = ux ^ 2 := rfl
          have hx_eq : x = -ux := by linarith
          rw [hsqx, hx_eq]
          have hprod := two_mul_le_sq_add_sq u3 ux
          calc -2 * ρ * (1 - z 3 / κ) * u3 * (-ux)
              = ρ * (1 - z 3 / κ) * (2 * u3 * ux) := by ring
            _ ≤ ρ * (1 + M / κ) * (u3 ^ 2 + ux ^ 2) := by gcongr
        · rw [(negPartSq_eq_zero_iff _).mpr hx, add_zero]
          have hnonneg : 0 ≤ 2 * ρ * (1 - z 3 / κ) * u3 * x := by positivity
          have hsq_nonneg : 0 ≤ ρ * (1 + M / κ) * u3 ^ 2 := by positivity
          linarith
      have hrew : (-2 * u3) * sirsvField β γ ρ κ ω z 3 =
          -2 * ρ * (1 - z 3 / κ) * u3 * z 0 + (-2 * ρ * (1 - z 3 / κ) * u3 * z 2) := by
        simp only [sirsvField_apply_three]; ring
      change (-2 * u3) * sirsvField β γ ρ κ ω z 3 ≤ _
      rw [hrew, hsq3]
      have hp0 := hpair (z 0)
      have hp2 := hpair (z 2)
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h3), mul_zero, zero_mul]
      exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (negPartSq_nonneg _))
        (mul_nonneg (by positivity) (negPartSq_nonneg _)))
        (mul_nonneg (by positivity) (negPartSq_nonneg _))
  have htk : (-2 * max 0 (-(κ - z 3))) * (-sirsvField β γ ρ κ ω z 3) ≤
      (4 * ρ * M / κ) * negPartSq (κ - z 3) := by
    rcases lt_or_ge (κ - z 3) 0 with hk | hk
    · set uk := max 0 (-(κ - z 3))
      have huk : 0 ≤ uk := le_max_left 0 _
      have huk_eq : uk = -(κ - z 3) := max_eq_right (neg_pos.mpr hk).le
      have hsqk : negPartSq (κ - z 3) = uk ^ 2 := rfl
      have hdiv : 1 - z 3 / κ = -(uk / κ) := by
        have : z 3 - κ = uk := by linarith
        field_simp [hκ.ne']; linarith
      have hsum_bd : |z 0 + z 2| ≤ 2 * M := by
        calc |z 0 + z 2| ≤ |z 0| + |z 2| := abs_add_le _ _
          _ ≤ M + M := add_le_add hM0 hM2
          _ = 2 * M := by ring
      have hrew : (-2 * uk) * (-sirsvField β γ ρ κ ω z 3) =
          (2 * ρ / κ) * uk ^ 2 * (-(z 0 + z 2)) := by
        simp only [sirsvField_apply_three, hdiv]; ring
      change (-2 * uk) * (-sirsvField β γ ρ κ ω z 3) ≤ _
      rw [hrew, hsqk]
      have hsub : -(z 0 + z 2) ≤ 2 * M := (neg_le_abs _).trans hsum_bd
      calc (2 * ρ / κ) * uk ^ 2 * (-(z 0 + z 2))
          ≤ (2 * ρ / κ) * uk ^ 2 * (2 * M) := by gcongr
        _ = (4 * ρ * M / κ) * uk ^ 2 := by ring
    · rw [max_eq_left (neg_nonpos.mpr hk), mul_zero, zero_mul]
      exact mul_nonneg (by positivity) (negPartSq_nonneg _)
  have hc1 : 0 ≤ ρ * (1 + M / κ) := by positivity
  have hc2 : 0 ≤ 4 * ρ * M / κ := by positivity
  have h0_le : (3 * ρ * (1 + M / κ) + ω) * negPartSq (z 0) ≤
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 0) :=
    mul_le_mul_of_nonneg_right (by linarith) (negPartSq_nonneg _)
  have h2_le : (3 * ρ * (1 + M / κ) + ω) * negPartSq (z 2) ≤
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (negPartSq_nonneg _)
  have h3_le : 2 * ρ * (1 + M / κ) * negPartSq (z 3) ≤
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (negPartSq_nonneg _)
  have hk_le : (4 * ρ * M / κ) * negPartSq (κ - z 3) ≤
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (κ - z 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (negPartSq_nonneg _)
  have hsum_terms :
      ((2 * ρ * (1 + M / κ) + ω) * negPartSq (z 0) + ω * negPartSq (z 2)) +
      (2 * ρ * (1 + M / κ) * negPartSq (z 2)) +
      (ρ * (1 + M / κ) * negPartSq (z 0) + ρ * (1 + M / κ) * negPartSq (z 2) +
        2 * ρ * (1 + M / κ) * negPartSq (z 3)) +
      ((4 * ρ * M / κ) * negPartSq (κ - z 3)) =
      (3 * ρ * (1 + M / κ) + ω) * negPartSq (z 0) +
      (3 * ρ * (1 + M / κ) + ω) * negPartSq (z 2) +
      2 * ρ * (1 + M / κ) * negPartSq (z 3) +
      (4 * ρ * M / κ) * negPartSq (κ - z 3) := by ring
  have hdist : (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) *
      (negPartSq (z 0) + negPartSq (z 2) + negPartSq (z 3) + negPartSq (κ - z 3)) =
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 0) +
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 2) +
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (z 3) +
      (4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ) * negPartSq (κ - z 3) := by ring
  rw [hdist]
  linarith [hsum_terms]

/-! ### Solution predicate and population conservation -/

namespace «sirs-v»

/-- A trajectory $z : \mathbb{R} \to \mathbb{R}^4$ solves the grouped SIRS-$V_\kappa$ ODE system on
a time set $s \subseteq \mathbb{R}$. -/
@[expose]
def IsSirsvSolutionOn (β γ ρ κ ω : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 4)) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivAt z (sirsvField β γ ρ κ ω (z t)) t

end «sirs-v»

theorem isSirsvSolutionOn_def (β γ ρ κ ω : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 4)) (s : Set ℝ) :
    IsSirsvSolutionOn β γ ρ κ ω z s ↔
      ∀ t ∈ s, HasDerivAt z (sirsvField β γ ρ κ ω (z t)) t :=
  Iff.rfl

/-- Total population $S(t) + I(t) + R(t) + V(t) = 1$ is preserved for all $t \ge t_0$ along any
SIRS-$V_\kappa$ solution on $[t_0, \infty)$. -/
theorem sum_eq_one_of_sirsvSolutionOn_Ici {β γ ρ κ ω t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ 0 + z t₀ 1 + z t₀ 2 + z t₀ 3 = 1) {t : ℝ} (ht : t₀ ≤ t) :
    z t 0 + z t 1 + z t 2 + z t 3 = 1 := by
  let S_sum : ℝ → ℝ := fun s ↦ z s 0 + z s 1 + z s 2 + z s 3
  have hd : ∀ s ∈ Ici t₀, HasDerivWithinAt S_sum 0 (Ici t₀) s := fun s hs ↦ by
    have h0 := hasDerivAt_coord (hz s hs) 0
    have h1 := hasDerivAt_coord (hz s hs) 1
    have h2 := hasDerivAt_coord (hz s hs) 2
    have h3 := hasDerivAt_coord (hz s hs) 3
    have hsum := (((h0.add h1).add h2).add h3)
    rw [sirsvField_sum_eq_zero] at hsum
    exact hsum.hasDerivWithinAt
  have hcont : ContinuousOn S_sum (Ici t₀) := fun s hs ↦
    (hd s hs).continuousWithinAt
  have hd_ioi : ∀ s ∈ Ioi t₀, HasDerivAt S_sum 0 s := fun s hs ↦
    (hd s (Ioi_subset_Ici_self hs)).hasDerivAt (Ici_mem_nhds hs)
  have hmono : MonotoneOn S_sum (Ici t₀) :=
    monotoneOn_of_deriv_nonneg (convex_Ici t₀) hcont
      (fun s hs ↦ (hd_ioi s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd_ioi s (by rwa [interior_Ici] at hs)).deriv])
  have hanti : AntitoneOn S_sum (Ici t₀) :=
    antitoneOn_of_deriv_nonpos (convex_Ici t₀) hcont
      (fun s hs ↦ (hd_ioi s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hd_ioi s (by rwa [interior_Ici] at hs)).deriv])
  have hle : S_sum t₀ ≤ S_sum t := hmono self_mem_Ici ht ht
  have hge : S_sum t ≤ S_sum t₀ := hanti self_mem_Ici ht ht
  linarith

/-- Total population $S(t) + I(t) + R(t) + V(t) = 1$ holds for all $t \in \mathbb{R}$ when $z$
solves the SIRS-$V_\kappa$ ODE on all of $\mathbb{R}$. -/
theorem sum_eq_one_of_sirsvSolutionOn_univ {β γ ρ κ ω t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z univ)
    (hinit : z t₀ 0 + z t₀ 1 + z t₀ 2 + z t₀ 3 = 1) (t : ℝ) :
    z t 0 + z t 1 + z t 2 + z t 3 = 1 := by
  let S_sum : ℝ → ℝ := fun s ↦ z s 0 + z s 1 + z s 2 + z s 3
  have hd : ∀ s : ℝ, HasDerivAt S_sum 0 s := fun s ↦ by
    have h0 := hasDerivAt_coord (hz s (mem_univ s)) 0
    have h1 := hasDerivAt_coord (hz s (mem_univ s)) 1
    have h2 := hasDerivAt_coord (hz s (mem_univ s)) 2
    have h3 := hasDerivAt_coord (hz s (mem_univ s)) 3
    have hsum := (((h0.add h1).add h2).add h3)
    rwa [sirsvField_sum_eq_zero] at hsum
  have hconst : S_sum t = S_sum t₀ :=
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t t₀
  exact hconst.trans hinit

/-! ### Forward invariance of the admissible simplex S (Lemmas II.1 and II.2) -/

private lemma infected_nonneg_of_sirsvSolutionOn {β γ ρ κ ω t₀ : ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hI₀ : 0 ≤ z t₀ 1) {t : ℝ} (ht : t₀ ≤ t) :
    0 ≤ z t 1 := by
  have hcont : ContinuousOn (fun s ↦ z s 1) (Icc t₀ t) := fun s hs ↦
    (hasDerivAt_coord (hz s hs.1) 1).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (fun s ↦ -(β * z s 0 - γ)) (Icc t₀ t) := by
    have hc0 : ContinuousOn (fun s ↦ z s 0) (Icc t₀ t) := fun s hs ↦
      (hasDerivAt_coord (hz s hs.1) 0).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul hc0).sub continuousOn_const).neg
  have hq_u : ContinuousOn (fun s ↦ -(β * z s 0 - γ)) (uIcc t₀ t) := by
    rwa [uIcc_of_le ht]
  have hcomp := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg ht hcont
    (hq_cont.mono Ioo_subset_Icc_self) hq_u.intervalIntegrable
    (fun s hs ↦ hasDerivAt_coord (hz s hs.1.le) 1)
    (fun s _ ↦ by simp only [sirsvField_apply_one]; linarith)
  exact le_trans (mul_nonneg hI₀ (Real.exp_pos _).le) hcomp

/-- **Forward invariance of $\mathcal{S}$**: for an admissible initial state
$z(t_0) \in \mathcal{S}$ and positive parameters $\beta, \gamma, \rho, \kappa, \omega > 0$, any
solution $z$ of the grouped SIRS-$V_\kappa$ ODE on $[t_0, \infty)$ remains in $\mathcal{S}$ for
all $t \ge t_0$. -/
theorem mem_admissibleSimplex_of_sirsvSolution {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) {t : ℝ} (ht : t₀ ≤ t) :
    z t ∈ admissibleSimplex κ := by
  rw [mem_admissibleSimplex_iff_nonneg] at hinit ⊢
  rcases hinit with ⟨hS₀, hI₀, hR₀, hV₀, hVk₀, hsum₀⟩
  have hsum : z t 0 + z t 1 + z t 2 + z t 3 = 1 :=
    sum_eq_one_of_sirsvSolutionOn_Ici hz hsum₀ ht
  have hI : 0 ≤ z t 1 := infected_nonneg_of_sirsvSolutionOn hz hI₀ ht
  have hcont_z : ContinuousOn z (Icc t₀ t) := fun s hs ↦
    (hz s hs.1).continuousAt.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_z
  set M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left 0 M₀
  have hbd : ∀ s ∈ Icc t₀ t, ∀ i : Fin 4, |z s i| ≤ M := fun s hs i ↦ by
    calc |z s i| = ‖z s i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z s‖ := PiLp.norm_apply_le (z s) i
      _ ≤ M₀ := hM₀ s hs
      _ ≤ M := le_max_right 0 M₀
  let E : ℝ → ℝ := fun s ↦
    negPartSq (z s 0) + negPartSq (z s 2) + negPartSq (z s 3) + negPartSq (κ - z s 3)
  let E' : ℝ → ℝ := fun s ↦
    (-2 * max 0 (-z s 0)) * sirsvField β γ ρ κ ω (z s) 0 +
      (-2 * max 0 (-z s 2)) * sirsvField β γ ρ κ ω (z s) 2 +
      (-2 * max 0 (-z s 3)) * sirsvField β γ ρ κ ω (z s) 3 +
      (-2 * max 0 (-(κ - z s 3))) * (-sirsvField β γ ρ κ ω (z s) 3)
  set C : ℝ := 4 * ρ * (1 + M / κ) + 2 * ω + 4 * ρ * M / κ
  have hE_cont : ContinuousOn E (Icc t₀ t) := by
    have hc : ∀ i : Fin 4, ContinuousOn (fun s ↦ z s i) (Icc t₀ t) := fun i s hs ↦
      (hasDerivAt_coord (hz s hs.1) i).continuousAt.continuousWithinAt
    have hnps : Continuous negPartSq := (continuous_const.max continuous_neg).pow 2
    exact (((hnps.comp_continuousOn (hc 0)).add (hnps.comp_continuousOn (hc 2))).add
      (hnps.comp_continuousOn (hc 3))).add
      (hnps.comp_continuousOn (continuousOn_const.sub (hc 3)))
  have hE_deriv : ∀ s ∈ Ioo t₀ t, HasDerivAt E (E' s) s := fun s hs ↦ by
    have hd0 := (hasDerivAt_negPartSq (z s 0)).comp s (hasDerivAt_coord (hz s hs.1.le) 0)
    have hd2 := (hasDerivAt_negPartSq (z s 2)).comp s (hasDerivAt_coord (hz s hs.1.le) 2)
    have hd3 := (hasDerivAt_negPartSq (z s 3)).comp s (hasDerivAt_coord (hz s hs.1.le) 3)
    have hdk : HasDerivAt (fun r ↦ κ - z r 3) (-sirsvField β γ ρ κ ω (z s) 3) s := by
      convert (hasDerivAt_const s κ).sub (hasDerivAt_coord (hz s hs.1.le) 3) using 1
      simp only [zero_sub]
    have hd4 := (hasDerivAt_negPartSq (κ - z s 3)).comp s hdk
    exact ((hd0.add hd2).add hd3).add hd4
  have hE_nonneg : ∀ s ∈ Icc t₀ t, 0 ≤ E s := fun s _ ↦
    add_nonneg (add_nonneg (add_nonneg (negPartSq_nonneg _) (negPartSq_nonneg _))
      (negPartSq_nonneg _)) (negPartSq_nonneg _)
  have hE_init : E t₀ = 0 := by
    simp only [E, (negPartSq_eq_zero_iff _).mpr hS₀, (negPartSq_eq_zero_iff _).mpr hR₀,
      (negPartSq_eq_zero_iff _).mpr hV₀,
      (negPartSq_eq_zero_iff _).mpr (sub_nonneg.mpr (hVk₀.trans (kappaBar_le_self κ))),
      add_zero]
  have hE_ineq : ∀ s ∈ Ioo t₀ t, E' s ≤ C * E s := fun s hs ↦ by
    have hsIcc := Ioo_subset_Icc_self hs
    exact pointwise_sirsv_energy_bound hβ hγ hρ hκ hω hM
      (infected_nonneg_of_sirsvSolutionOn hz hI₀ hs.1.le)
      (hbd s hsIcc 0) (hbd s hsIcc 2) (hbd s hsIcc 3)
  have hEt_zero : E t = 0 :=
    TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
      (fun s hs ↦ (hE_deriv s hs).differentiableAt) hE_init hE_nonneg
      (fun s hs ↦ by rw [(hE_deriv s hs).deriv]; exact hE_ineq s hs) (right_mem_Icc.mpr ht)
  have hn0 : negPartSq (z t 0) = 0 := by
    have := hEt_zero; dsimp only [E] at this
    linarith [negPartSq_nonneg (z t 0), negPartSq_nonneg (z t 2),
      negPartSq_nonneg (z t 3), negPartSq_nonneg (κ - z t 3)]
  have hn2 : negPartSq (z t 2) = 0 := by
    have := hEt_zero; dsimp only [E] at this
    linarith [negPartSq_nonneg (z t 0), negPartSq_nonneg (z t 2),
      negPartSq_nonneg (z t 3), negPartSq_nonneg (κ - z t 3)]
  have hn3 : negPartSq (z t 3) = 0 := by
    have := hEt_zero; dsimp only [E] at this
    linarith [negPartSq_nonneg (z t 0), negPartSq_nonneg (z t 2),
      negPartSq_nonneg (z t 3), negPartSq_nonneg (κ - z t 3)]
  have hnk : negPartSq (κ - z t 3) = 0 := by
    have := hEt_zero; dsimp only [E] at this
    linarith [negPartSq_nonneg (z t 0), negPartSq_nonneg (z t 2),
      negPartSq_nonneg (z t 3), negPartSq_nonneg (κ - z t 3)]
  have hS : 0 ≤ z t 0 := (negPartSq_eq_zero_iff _).mp hn0
  have hR : 0 ≤ z t 2 := (negPartSq_eq_zero_iff _).mp hn2
  have hV : 0 ≤ z t 3 := (negPartSq_eq_zero_iff _).mp hn3
  have hVk : z t 3 ≤ κ := sub_nonneg.mp ((negPartSq_eq_zero_iff _).mp hnk)
  have hV1 : z t 3 ≤ 1 := by linarith
  exact ⟨hS, hI, hR, hV, le_min hV1 hVk, hsum⟩

/-- **Permissible range of $V$**: for an admissible initial state $z(t_0) \in \mathcal{S}$ and
positive parameters, $0 \le V(t) \le \underline{\kappa}$ for all $t \ge t_0$. -/
theorem vaccinated_mem_Icc_kappaBar {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) {t : ℝ} (ht : t₀ ≤ t) :
    z t 3 ∈ Icc 0 (kappaBar κ) :=
  (mem_admissibleSimplex_iff.mp
    (mem_admissibleSimplex_of_sirsvSolution hβ hγ hρ hκ hω hz hinit ht)).2.2.2.1

/-- **Admissible range of state values**: for an admissible initial state $z(t_0) \in \mathcal{S}$
and positive parameters, $S(t), I(t), R(t), V(t) \in [0, 1]$ and
$S(t) + I(t) + R(t) + V(t) = 1$ for all $t \ge t_0$. -/
theorem compartments_mem_Icc_one_and_sum_eq_one {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) {t : ℝ} (ht : t₀ ≤ t) :
    z t 0 ∈ Icc 0 1 ∧ z t 1 ∈ Icc 0 1 ∧ z t 2 ∈ Icc 0 1 ∧ z t 3 ∈ Icc 0 1 ∧
      z t 0 + z t 1 + z t 2 + z t 3 = 1 := by
  have hm := mem_admissibleSimplex_iff.mp
    (mem_admissibleSimplex_of_sirsvSolution hβ hγ hρ hκ hω hz hinit ht)
  rcases hm with ⟨h0, h1, h2, h3, hsum⟩
  exact ⟨h0, h1, h2, ⟨h3.1, h3.2.trans (kappaBar_le_one κ)⟩, hsum⟩

/-! ### Counterexample to unguarded t ≥ 0 bound -/

namespace «sirs-v»

/-- Closed-form global solution $z(t) = ((1 - e^{1-t})/2, 0, e^{1-t}/2, 1/2)$ on $\mathbb{R}$ for
$(\beta, \gamma, \rho, \kappa, \omega) = (1, 1, 1, 1/2, 1)$. -/
noncomputable def lemma22CounterexampleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  mkState ((1 - Real.exp (1 - t)) / 2) 0 (Real.exp (1 - t) / 2) (1 / 2)

end «sirs-v»

/-- **Counterexample to unguarded $t \ge 0$ invariance**: for initial time $t_0 = 1$, positive
parameters $(\beta, \gamma, \rho, \kappa, \omega) = (1, 1, 1, 1/2, 1)$, and admissible initial
state $(0, 0, 1/2, 1/2) \in \mathcal{S}$ at $t_0 = 1$, the global solution
`lemma22CounterexampleCurve` solves the SIRS-$V_\kappa$ ODE on all of $\mathbb{R}$, yet at
$t = 0 \ge 0$ its susceptible component is $(1 - e)/2 < 0 \notin [0, 1]$. -/
theorem lemma_2_2_t_ge_zero_counterexample :
    lemma22CounterexampleCurve 1 ∈ admissibleSimplex (1 / 2) ∧
      IsSirsvSolutionOn 1 1 1 (1 / 2) 1 lemma22CounterexampleCurve univ ∧
      (0 : ℝ) ≤ 0 ∧ lemma22CounterexampleCurve 0 0 ∉ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_, le_rfl, ?_⟩
  · rw [lemma22CounterexampleCurve, mkState_mem_admissibleSimplex_iff, kappaBar_def]
    norm_num
  · intro t _
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s)) (-Real.exp (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa [sub_eq_add_neg] using (hasDerivAt_id t).neg.const_add (1 : ℝ)
      exact ((Real.hasDerivAt_exp (1 - t)).comp t hlin).congr_deriv (by ring)
    have h0 : HasDerivAt (fun s : ℝ ↦ lemma22CounterexampleCurve s 0)
        (Real.exp (1 - t) / 2) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (1 - s)) / 2)
          ((0 - (-Real.exp (1 - t))) / 2) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hexp).div_const 2
      simpa [lemma22CounterexampleCurve] using hc
    have h1 : HasDerivAt (fun s : ℝ ↦ lemma22CounterexampleCurve s 1) 0 t := by
      simpa [lemma22CounterexampleCurve] using hasDerivAt_const t (0 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ lemma22CounterexampleCurve s 2)
        (-Real.exp (1 - t) / 2) t := by
      have hc : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s) / 2) ((-Real.exp (1 - t)) / 2) t :=
        hexp.div_const 2
      simpa [lemma22CounterexampleCurve, neg_div] using hc
    have h3 : HasDerivAt (fun s : ℝ ↦ lemma22CounterexampleCurve s 3) 0 t := by
      simpa [lemma22CounterexampleCurve] using hasDerivAt_const t (1 / 2 : ℝ)
    have hvec : HasDerivAt lemma22CounterexampleCurve
        (WithLp.toLp 2 ![Real.exp (1 - t) / 2, 0, -Real.exp (1 - t) / 2, 0]) t := by
      apply hasDerivAt_of_coords
      intro i; fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    convert hvec using 1
    apply state_ext <;>
      simp [lemma22CounterexampleCurve, sirsvField_apply_zero, sirsvField_apply_one,
        sirsvField_apply_two, sirsvField_apply_three]; ring
  · simp only [lemma22CounterexampleCurve, mkState_apply_zero, sub_zero, mem_Icc, not_and_or,
      not_le]
    left
    have hexp1 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    linarith

/-! ### Forward invariance and uniqueness for sirsvFlow -/

private lemma pointwise_cutoff_nonneg_deriv {β γ ρ κ ω : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    (w : EuclideanSpace ℝ (Fin 4)) :
    (-2 * max 0 (-w 0)) * sirsvCutoffField β γ ρ κ ω w 0 +
      (-2 * max 0 (-w 1)) * sirsvCutoffField β γ ρ κ ω w 1 +
      (-2 * max 0 (-w 2)) * sirsvCutoffField β γ ρ κ ω w 2 +
      (-2 * max 0 (-w 3)) * sirsvCutoffField β γ ρ κ ω w 3 ≤ 0 := by
  have hu0 : 0 ≤ sirsvClamp κ w 0 := le_max_left 0 _
  have hu1 : 0 ≤ sirsvClamp κ w 1 := le_max_left 0 _
  have hu2 : 0 ≤ sirsvClamp κ w 2 := le_max_left 0 _
  have hu3 : 0 ≤ sirsvClamp κ w 3 := le_max_left 0 _
  have hu3k : sirsvClamp κ w 3 ≤ κ :=
    (max_le (kappaBar_pos hκ).le (min_le_left _ _)).trans (kappaBar_le_self κ)
  have hv1 : 0 ≤ 1 - sirsvClamp κ w 3 / κ := sub_nonneg.mpr ((div_le_one hκ).mpr hu3k)
  have ht0 : (-2 * max 0 (-w 0)) * sirsvCutoffField β γ ρ κ ω w 0 ≤ 0 := by
    rcases lt_or_ge (w 0) 0 with h0 | h0
    · have hu0_zero : sirsvClamp κ w 0 = 0 := by
        simp only [sirsvClamp_apply_zero, min_eq_right (h0.le.trans zero_le_one),
          max_eq_left h0.le]
      have hpos : 0 ≤ max 0 (-w 0) := le_max_left 0 _
      rw [sirsvCutoffField_def, sirsvField_apply_zero, hu0_zero]
      have hnonneg : 0 ≤ 2 * max 0 (-w 0) * (ω * sirsvClamp κ w 2) := by positivity
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h0)]; norm_num
  have ht1 : (-2 * max 0 (-w 1)) * sirsvCutoffField β γ ρ κ ω w 1 ≤ 0 := by
    rcases lt_or_ge (w 1) 0 with h1 | h1
    · have hu1_zero : sirsvClamp κ w 1 = 0 := by
        simp only [sirsvClamp_apply_one, min_eq_right (h1.le.trans zero_le_one),
          max_eq_left h1.le]
      rw [sirsvCutoffField_def, sirsvField_apply_one, hu1_zero]
      ring_nf; exact le_rfl
    · rw [max_eq_left (neg_nonpos.mpr h1)]; norm_num
  have ht2 : (-2 * max 0 (-w 2)) * sirsvCutoffField β γ ρ κ ω w 2 ≤ 0 := by
    rcases lt_or_ge (w 2) 0 with h2 | h2
    · have hu2_zero : sirsvClamp κ w 2 = 0 := by
        simp only [sirsvClamp_apply_two, min_eq_right (h2.le.trans zero_le_one),
          max_eq_left h2.le]
      have hpos : 0 ≤ max 0 (-w 2) := le_max_left 0 _
      rw [sirsvCutoffField_def, sirsvField_apply_two, hu2_zero]
      have hnonneg : 0 ≤ 2 * max 0 (-w 2) * (γ * sirsvClamp κ w 1) := by positivity
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h2)]; norm_num
  have ht3 : (-2 * max 0 (-w 3)) * sirsvCutoffField β γ ρ κ ω w 3 ≤ 0 := by
    rcases lt_or_ge (w 3) 0 with h3 | h3
    · have hu3_zero : sirsvClamp κ w 3 = 0 := by
        simp only [sirsvClamp_apply_three, min_eq_right (h3.le.trans (kappaBar_pos hκ).le),
          max_eq_left h3.le]
      have hpos : 0 ≤ max 0 (-w 3) := le_max_left 0 _
      rw [sirsvCutoffField_def, sirsvField_apply_three, hu3_zero]
      have hnonneg :
          0 ≤ 2 * max 0 (-w 3) * (ρ * (1 - 0 / κ) * (sirsvClamp κ w 0 + sirsvClamp κ w 2)) := by
        simp only [zero_div, sub_zero]
        positivity
      linarith
    · rw [max_eq_left (neg_nonpos.mpr h3)]; norm_num
  linarith

/-- Forward invariance of $\mathcal{S}$ under `sirsvFlow` for all $t \ge 0$. -/
theorem sirsvFlow_mem_admissibleSimplex {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ)
    {t : ℝ} (ht : 0 ≤ t) :
    sirsvFlow hβ hγ hρ hκ hω t z₀ ∈ admissibleSimplex κ := by
  let γ_curve : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ sirsvFlow hβ hγ hρ hκ hω s z₀
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ_curve (sirsvCutoffField β γ ρ κ ω (γ_curve s)) s :=
    hasDerivAt_sirsvFlow_cutoff hβ hγ hρ hκ hω z₀
  have hγ₀ : γ_curve 0 = z₀ := Flow.map_zero_apply _ z₀
  rw [mem_admissibleSimplex_iff_nonneg] at hz₀ ⊢
  rcases hz₀ with ⟨hS₀, hI₀, hR₀, hV₀, hVk₀, hsum₀⟩
  have hsum : γ_curve t 0 + γ_curve t 1 + γ_curve t 2 + γ_curve t 3 = 1 := by
    let S_sum : ℝ → ℝ := fun s ↦ γ_curve s 0 + γ_curve s 1 + γ_curve s 2 + γ_curve s 3
    have hd : ∀ s : ℝ, HasDerivAt S_sum 0 s := fun s ↦ by
      have h0 := hasDerivAt_coord (hγ_deriv s) 0
      have h1 := hasDerivAt_coord (hγ_deriv s) 1
      have h2 := hasDerivAt_coord (hγ_deriv s) 2
      have h3 := hasDerivAt_coord (hγ_deriv s) 3
      have h := (((h0.add h1).add h2).add h3)
      rwa [sirsvCutoffField_sum_eq_zero] at h
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
    have h0eq : S_sum t = z₀ 0 + z₀ 1 + z₀ 2 + z₀ 3 := by simpa [S_sum, hγ₀] using hconst
    exact h0eq.trans hsum₀
  let E₀ : ℝ → ℝ := fun s ↦
    negPartSq (γ_curve s 0) + negPartSq (γ_curve s 1) +
      negPartSq (γ_curve s 2) + negPartSq (γ_curve s 3)
  let E₀' : ℝ → ℝ := fun s ↦
    (-2 * max 0 (-γ_curve s 0)) * sirsvCutoffField β γ ρ κ ω (γ_curve s) 0 +
      (-2 * max 0 (-γ_curve s 1)) * sirsvCutoffField β γ ρ κ ω (γ_curve s) 1 +
      (-2 * max 0 (-γ_curve s 2)) * sirsvCutoffField β γ ρ κ ω (γ_curve s) 2 +
      (-2 * max 0 (-γ_curve s 3)) * sirsvCutoffField β γ ρ κ ω (γ_curve s) 3
  have hE₀_deriv : ∀ s : ℝ, HasDerivAt E₀ (E₀' s) s := fun s ↦ by
    have hd0 := (hasDerivAt_negPartSq (γ_curve s 0)).comp s (hasDerivAt_coord (hγ_deriv s) 0)
    have hd1 := (hasDerivAt_negPartSq (γ_curve s 1)).comp s (hasDerivAt_coord (hγ_deriv s) 1)
    have hd2 := (hasDerivAt_negPartSq (γ_curve s 2)).comp s (hasDerivAt_coord (hγ_deriv s) 2)
    have hd3 := (hasDerivAt_negPartSq (γ_curve s 3)).comp s (hasDerivAt_coord (hγ_deriv s) 3)
    exact ((hd0.add hd1).add hd2).add hd3
  have hE₀_anti : Antitone E₀ :=
    antitone_of_deriv_nonpos (fun s ↦ (hE₀_deriv s).differentiableAt)
      (fun s ↦ by rw [(hE₀_deriv s).deriv]; exact pointwise_cutoff_nonneg_deriv hγ hρ hκ hω _)
  have hE₀_init : E₀ 0 = 0 := by
    simp only [E₀, hγ₀, (negPartSq_eq_zero_iff _).mpr hS₀, (negPartSq_eq_zero_iff _).mpr hI₀,
      (negPartSq_eq_zero_iff _).mpr hR₀, (negPartSq_eq_zero_iff _).mpr hV₀, add_zero]
  have hE₀_le : E₀ t ≤ 0 := hE₀_init ▸ hE₀_anti ht
  have hS : 0 ≤ γ_curve t 0 := (negPartSq_eq_zero_iff _).mp (by
    dsimp only [E₀] at hE₀_le
    linarith [negPartSq_nonneg (γ_curve t 0), negPartSq_nonneg (γ_curve t 1),
      negPartSq_nonneg (γ_curve t 2), negPartSq_nonneg (γ_curve t 3)])
  have hI : 0 ≤ γ_curve t 1 := (negPartSq_eq_zero_iff _).mp (by
    dsimp only [E₀] at hE₀_le
    linarith [negPartSq_nonneg (γ_curve t 0), negPartSq_nonneg (γ_curve t 1),
      negPartSq_nonneg (γ_curve t 2), negPartSq_nonneg (γ_curve t 3)])
  have hR : 0 ≤ γ_curve t 2 := (negPartSq_eq_zero_iff _).mp (by
    dsimp only [E₀] at hE₀_le
    linarith [negPartSq_nonneg (γ_curve t 0), negPartSq_nonneg (γ_curve t 1),
      negPartSq_nonneg (γ_curve t 2), negPartSq_nonneg (γ_curve t 3)])
  have hV : 0 ≤ γ_curve t 3 := (negPartSq_eq_zero_iff _).mp (by
    dsimp only [E₀] at hE₀_le
    linarith [negPartSq_nonneg (γ_curve t 0), negPartSq_nonneg (γ_curve t 1),
      negPartSq_nonneg (γ_curve t 2), negPartSq_nonneg (γ_curve t 3)])
  have hVk : γ_curve t 3 ≤ kappaBar κ := by
    rcases le_or_gt κ 1 with hκ1 | hκ1
    · rw [kappaBar_eq_self hκ1]
      let Ek : ℝ → ℝ := fun s ↦ negPartSq (κ - γ_curve s 3)
      let Ek' : ℝ → ℝ := fun s ↦
        (-2 * max 0 (-(κ - γ_curve s 3))) * (-sirsvCutoffField β γ ρ κ ω (γ_curve s) 3)
      have hEk_deriv : ∀ s : ℝ, HasDerivAt Ek (Ek' s) s := fun s ↦ by
        have hdk : HasDerivAt (fun r ↦ κ - γ_curve r 3)
            (-sirsvCutoffField β γ ρ κ ω (γ_curve s) 3) s := by
          convert (hasDerivAt_const s κ).sub (hasDerivAt_coord (hγ_deriv s) 3) using 1
          simp only [zero_sub]
        exact (hasDerivAt_negPartSq (κ - γ_curve s 3)).comp s hdk
      have hEk_nonpos : ∀ s : ℝ, Ek' s ≤ 0 := fun s ↦ by
        rcases lt_or_ge (κ - γ_curve s 3) 0 with hk | hk
        · have hu3 : sirsvClamp κ (γ_curve s) 3 = κ := by
            simp only [sirsvClamp_apply_three, kappaBar_eq_self hκ1,
              min_eq_left (by linarith : κ ≤ γ_curve s 3), max_eq_right hκ.le]
          simp only [Ek', sirsvCutoffField_def, sirsvField_apply_three, hu3,
            div_self hκ.ne', sub_self, mul_zero, zero_mul, neg_zero, le_rfl]
        · simp only [Ek', max_eq_left (neg_nonpos.mpr hk)]; norm_num
      have hEk_anti : Antitone Ek :=
        antitone_of_deriv_nonpos (fun s ↦ (hEk_deriv s).differentiableAt)
          (fun s ↦ by rw [(hEk_deriv s).deriv]; exact hEk_nonpos s)
      have hEk_init : Ek 0 = 0 := by
        have hk0 : 0 ≤ κ - z₀ 3 := sub_nonneg.mpr (by rwa [kappaBar_eq_self hκ1] at hVk₀)
        simp only [Ek, hγ₀, (negPartSq_eq_zero_iff _).mpr hk0]
      have hEk_le : Ek t ≤ 0 := hEk_init ▸ hEk_anti ht
      exact sub_nonneg.mp ((negPartSq_eq_zero_iff _).mp
        (le_antisymm hEk_le (negPartSq_nonneg _)))
    · rw [kappaBar_eq_one hκ1.le]
      linarith
  exact ⟨hS, hI, hR, hV, hVk, hsum⟩

/-- Every orbit of `sirsvFlow` starting in $\mathcal{S}$ solves the genuine SIRS-$V_\kappa$ ODE
(without cutoff) for all $t \ge 0$. -/
theorem hasDerivAt_sirsvFlow {β γ ρ κ ω : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z₀ : EuclideanSpace ℝ (Fin 4)} (hz₀ : z₀ ∈ admissibleSimplex κ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ sirsvFlow hβ hγ hρ hκ hω s z₀)
      (sirsvField β γ ρ κ ω (sirsvFlow hβ hγ hρ hκ hω t z₀)) t := by
  have hd := hasDerivAt_sirsvFlow_cutoff hβ hγ hρ hκ hω z₀ t
  rwa [sirsvCutoffField_eq_of_mem_admissibleSimplex
    (sirsvFlow_mem_admissibleSimplex hβ hγ hρ hκ hω hz₀ ht)] at hd

/-- **Uniqueness of solutions on $[t_0, \infty)$**: any solution $z$ of the grouped SIRS-$V_\kappa$
ODE on $[t_0, \infty)$ starting in $\mathcal{S}$ at $t_0$ coincides with `sirsvFlow` shifted by
$t_0$. -/
theorem eq_sirsvFlow_of_sirsvSolution {β γ ρ κ ω t₀ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hρ : 0 < ρ) (hκ : 0 < κ) (hω : 0 < ω)
    {z : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hz : IsSirsvSolutionOn β γ ρ κ ω z (Ici t₀))
    (hinit : z t₀ ∈ admissibleSimplex κ) {t : ℝ} (ht : t₀ ≤ t) :
    z t = sirsvFlow hβ hγ hρ hκ hω (t - t₀) (z t₀) := by
  let w : ℝ → EuclideanSpace ℝ (Fin 4) := fun s ↦ z (t₀ + s)
  have hw0 : w 0 = z t₀ := by simp [w]
  have hw_int :
      IsIntegralCurveOn w (fun _ y ↦ sirsvCutoffField β γ ρ κ ω y) (uIcc 0 (t - t₀)) := by
    intro s hs
    rw [uIcc_of_le (sub_nonneg.mpr ht)] at hs
    have hts : t₀ ≤ t₀ + s := by linarith [hs.1]
    have hmem : w s ∈ admissibleSimplex κ :=
      mem_admissibleSimplex_of_sirsvSolution hβ hγ hρ hκ hω hz hinit hts
    have hd : HasDerivAt w (sirsvField β γ ρ κ ω (w s)) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := (hasDerivAt_id s).const_add t₀
      exact ((hz (t₀ + s) hts).hasFDerivAt.comp_hasDerivAt s hlin).congr_deriv (by simp [w])
    rw [← sirsvCutoffField_eq_of_mem_admissibleSimplex hmem] at hd
    exact hd.hasDerivWithinAt
  have heq := eq_sirsvFlow_of_isIntegralCurveOn_cutoff hβ hγ hρ hκ hω hw_int
  simpa only [w, hw0, add_sub_cancel] using heq

end Papers.arxiv_2109_14000
