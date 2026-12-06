module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.RandomFeatures
public import Papers.arxiv_2104_11895.SphereBand

import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Fast Random-Feature Perturbation Optimization (`algo::opt` / `lemma::algo-performance`)

Formalization of the ReLU perturbation bound, normalized fast descent direction
`fastOptDirection`, and repaired `lemma::algo-performance` (`algo_opt_performance_repaired`)
from Section 5.3 and Appendix I (`text.tex:763-797, 2153-2255`) of `arXiv:2104.11895v1`.

## Formalization Notes
`lemma::algo-performance` (`text.tex:777-784`) fails as stated for weights `β` concentrated on
outliers when `ε > 0` (`claim::concen-2`), for inputs `x_i = 0` (`claim::concen-3`), and under
the factor-of-`2` / `4` exponent gaps in `claim::concen::1` / `claim::concen-2`. We prove
the sharp uniform-weight (`β = 1_n`) lower bound assuming `‖x_i‖ = 1` a.s. under `Pdata`, with
rate `(γ/2 - 3 ε₀) / 8` (positive whenever `γ > 8 ε₀`).

## Main declarations
- `Papers.arxiv_2104_11895.relu_perturb_lower_bound`: deterministic ReLU expansion splitting
  `|⟪u, x⟫| ≥ r` vs `< r`.
- `Papers.arxiv_2104_11895.fastOptDirection`: normalized random-feature perturbation direction.
- `Papers.arxiv_2104_11895.algo_opt_performance_repaired`: repaired `lemma::algo-performance`.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators NNReal
open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-- Deterministic ReLU perturbation step splitting `|⟪u, x⟫| ≥ r` vs `< r` (L2164–2179). -/
lemma relu_perturb_lower_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x v : E) {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    (relu ⟪u, x⟫_ℝ + r * (if 0 ≤ ⟪u, x⟫_ℝ then ⟪v, x⟫_ℝ else 0)) -
      (if |⟪u, x⟫_ℝ| < r then 2 * r else 0) ≤
      relu ⟪u + r • v, x⟫_ℝ := by
  have hinner : ⟪u + r • v, x⟫_ℝ = ⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ := by
    rw [inner_add_left, real_inner_smul_left]
  have hrv : |r * ⟪v, x⟫_ℝ| ≤ r := by
    rw [abs_mul, abs_of_nonneg hr]
    calc r * |⟪v, x⟫_ℝ| ≤ r * (‖v‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v x) hr
      _ ≤ r * (1 * 1) := mul_le_mul_of_nonneg_left
          (mul_le_mul hv hx (norm_nonneg x) zero_le_one) hr
      _ = r := by rw [one_mul, mul_one]
  rw [hinner]
  by_cases hband : |⟪u, x⟫_ℝ| < r
  · simp only [hband, ite_true]
    rcases le_or_gt 0 ⟪u, x⟫_ℝ with hu | hu
    · simp only [hu, ite_true]
      have h1 := relu_nonneg (⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ)
      have h2 : ⟪u, x⟫_ℝ ≤ r := (le_abs_self _).trans hband.le
      have h3 : r * ⟪v, x⟫_ℝ ≤ r := (le_abs_self _).trans hrv
      rw [relu_eq_self_of_nonneg hu]
      linarith
    · simp only [hu.not_ge, ite_false, relu_eq_zero_of_nonpos hu.le, zero_add]
      have h1 := relu_nonneg (⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ)
      linarith
  · simp only [hband, ite_false, sub_zero]
    have hge : r ≤ |⟪u, x⟫_ℝ| := le_of_not_gt hband
    rcases le_or_gt 0 ⟪u, x⟫_ℝ with hu | hu
    · rw [abs_of_nonneg hu] at hge
      simp only [hu, ite_true]
      have hpos : 0 ≤ ⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ := by
        linarith [(abs_le.mp hrv).1]
      rw [relu_eq_self_of_nonneg hu, relu_eq_self_of_nonneg hpos]
    · simp only [hu.not_ge, ite_false, mul_zero, add_zero, relu_eq_zero_of_nonpos hu.le]
      rw [abs_of_neg hu] at hge
      have hneg : ⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ ≤ 0 := by
        linarith [(abs_le.mp hrv).2]
      rw [relu_eq_zero_of_nonpos hneg]

/-- Perturbation direction `v_j^*` in `algo::opt` (L770): normalized gradient vector over
active samples `⟪ω, x_i⟫ ≥ 0` (or `0` when the sum vanishes). -/
@[nolint defsWithUnderscore]
def fastOptDirection {d n : ℕ} (β : Fin n → ℝ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
  let g := ∑ i : Fin n,
    (y i * β i * (if 0 ≤ ⟪(ω : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i
  if g = 0 then 0 else ‖g‖⁻¹ • g

lemma norm_fastOptDirection_le_one {d n : ℕ} (β : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖fastOptDirection β x y ω‖ ≤ 1 := by
  dsimp [fastOptDirection]
  split_ifs with h
  · simp
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

lemma inner_fastOptDirection_ge {d n : ℕ} (β : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    ⟪v, ∑ i : Fin n, (y i * β i *
        (if 0 ≤ ⟪(ω : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i⟫_ℝ ≤
      ⟪fastOptDirection β x y ω, ∑ i : Fin n, (y i * β i *
        (if 0 ≤ ⟪(ω : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i⟫_ℝ := by
  set g := ∑ i : Fin n, (y i * β i *
    (if 0 ≤ ⟪(ω : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i
  dsimp [fastOptDirection]
  split_ifs with hg
  · have hg' : g = 0 := hg
    simp [hg']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hn : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hRHS : ‖g‖⁻¹ * ‖g‖ ^ 2 = ‖g‖ := by field_simp
    rw [hRHS]
    calc ⟪v, g⟫_ℝ ≤ |⟪v, g⟫_ℝ| := le_abs_self _
      _ ≤ ‖v‖ * ‖g‖ := abs_real_inner_le_norm v g
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg g)
      _ = ‖g‖ := one_mul _

private lemma algo_opt_det_slice {d n M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {r t eps0 gamma : ℝ} (hr : 0 < r) (hgam_pos : 0 < gamma / 2 - 3 * eps0)
    (hr_lt : r < (gamma / 2 - 3 * eps0) / (16 * (d : ℝ)))
    (hgam_le1 : gamma ≤ 1) (heps0_pos : 0 < eps0)
    (ht_def : t = r * (gamma / 2 - 3 * eps0) / 4)
    (h1 : |∑ i : Fin n, y i * randFeatInitTerm ω (x i)| ≤ t * (n : ℝ))
    (h2 : r * (gamma / 2 - 3 * eps0) * (n : ℝ) ≤
      ∑ i : Fin n, y i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j), x i⟫_ℝ else 0))
    (h3 : ∑ i : Fin n, ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) ≤
      4 * r * (r * (d : ℝ) + t) * (n : ℝ)) :
    ∃ j : Fin (2 * M),
      (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
        |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • fastOptDirection (fun _ ↦ 1) x y (ω j), x i⟫_ℝ| := by
  have hr_bound : r < 1 / 16 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    have hnum : gamma / 2 - 3 * eps0 ≤ 1 := by linarith
    calc r < (gamma / 2 - 3 * eps0) / (16 * (d : ℝ)) := hr_lt
      _ ≤ 1 / (16 * 1) := div_le_div₀ (by norm_num) hnum (by norm_num) (by linarith)
      _ = 1 / 16 := by norm_num
  -- Lower bound `(1/(2M)) ∑_j altSign j ∑_i y_i relu ⟪ω_j + (r * altSign j) • v_j^*, x_i⟫`.
  let vstar : Fin (2 * M) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ fastOptDirection (fun _ ↦ 1) x y (ω j)
  have hvstar_norm : ∀ j, ‖vstar j‖ ≤ 1 := fun j ↦ norm_fastOptDirection_le_one _ x y (ω j)
  have hterm_pt : ∀ (i : Fin n) (j : Fin (2 * M)),
      y i * altSign M j * (relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
        r * altSign M j * (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
          ⟪vstar j, x i⟫_ℝ else 0)) -
        (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) ≤
      y i * altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
        (r * altSign M j) • vstar j, x i⟫_ℝ := fun i j ↦ by
    let s : ℝ := y i * altSign M j
    have hs_abs : |s| = 1 := by
      rw [abs_mul, abs_altSign, mul_one]
      rcases hy i with hi | hi <;> simp [hi]
    have hsl : |s * (r * altSign M j) * ⟪vstar j, x i⟫_ℝ| ≤ r := by
      have h' : s * (r * altSign M j) = y i * r := by
        calc s * (r * altSign M j) = y i * r * (altSign M j * altSign M j) := by
              dsimp [s]; ring
          _ = y i * r := by rw [altSign_sq, mul_one]
      rw [abs_mul, h', abs_mul, abs_of_nonneg hr.le]
      have hy1 : |y i| = 1 := by rcases hy i with hi | hi <;> simp [hi]
      rw [hy1, one_mul]
      calc r * |⟪vstar j, x i⟫_ℝ| ≤ r * (‖vstar j‖ * ‖x i‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr.le
        _ ≤ r * (1 * 1) := mul_le_mul_of_nonneg_left
            (mul_le_mul (hvstar_norm j) (hx i) (norm_nonneg _) zero_le_one) hr.le
        _ = r := by rw [one_mul, mul_one]
    rcases eq_or_ne s 1 with hs1 | hsne
    · have hrel := relu_perturb_lower_bound (ω j : EuclideanSpace ℝ (Fin d)) (x i)
        (altSign M j • vstar j) hr.le (hx i)
        (by rw [norm_smul, Real.norm_eq_abs, abs_altSign, one_mul]; exact hvstar_norm j)
      have hsmul : r • (altSign M j • vstar j) = (r * altSign M j) • vstar j := by
        rw [smul_smul]
      rw [hsmul, real_inner_smul_left] at hrel
      simpa [s, hs1, mul_assoc] using hrel
    · have hsm1 : s = -1 := by
        rcases eq_or_eq_neg_of_abs_eq (by simpa using hs_abs) with h | h
        · exact False.elim (hsne h)
        · exact h
      have hinner : ⟪(ω j : EuclideanSpace ℝ (Fin d)) + (r * altSign M j) • vstar j, x i⟫_ℝ =
          ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
          (r * altSign M j) * ⟪vstar j, x i⟫_ℝ := by
        rw [inner_add_left, real_inner_smul_left]
      have hrv : |(r * altSign M j) * ⟪vstar j, x i⟫_ℝ| ≤ r := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr.le, abs_altSign, mul_one]
        calc r * |⟪vstar j, x i⟫_ℝ| ≤ r * (‖vstar j‖ * ‖x i‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hr.le
          _ ≤ r * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (hvstar_norm j) (hx i) (norm_nonneg _) zero_le_one) hr.le
          _ = r := by rw [one_mul, mul_one]
      have hup : relu (⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
            (r * altSign M j) * ⟪vstar j, x i⟫_ℝ) ≤
          relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
            (r * altSign M j) * (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
              ⟪vstar j, x i⟫_ℝ else 0) +
            (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) := by
        by_cases hband : |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r
        · simp only [hband, ite_true]
          rcases le_or_gt 0 ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ with hu | hu
          · simp only [hu, ite_true]
            rw [relu_eq_self_of_nonneg hu]
            have hle : relu (⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
                  (r * altSign M j) * ⟪vstar j, x i⟫_ℝ) ≤
                ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
                  (r * altSign M j) * ⟪vstar j, x i⟫_ℝ + 2 * r := by
              rw [relu_def]
              apply max_le <;> linarith [(abs_le.mp hband.le).1, (abs_le.mp hrv).1]
            linarith
          · simp only [hu.not_ge, ite_false, relu_eq_zero_of_nonpos hu.le, zero_add, mul_zero,
              add_zero]
            rw [relu_def]
            apply max_le <;> linarith [(abs_le.mp hband.le).2, (abs_le.mp hrv).2]
        · simp only [hband, ite_false, add_zero]
          have hge : r ≤ |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| := le_of_not_gt hband
          rcases le_or_gt 0 ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ with hu | hu
          · rw [abs_of_nonneg hu] at hge
            simp only [hu, ite_true]
            have hpos : 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
                (r * altSign M j) * ⟪vstar j, x i⟫_ℝ := by
              linarith [(abs_le.mp hrv).1]
            rw [relu_eq_self_of_nonneg hu, relu_eq_self_of_nonneg hpos]
          · simp only [hu.not_ge, ite_false, mul_zero, add_zero, relu_eq_zero_of_nonpos hu.le]
            rw [abs_of_neg hu] at hge
            have hneg : ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
                (r * altSign M j) * ⟪vstar j, x i⟫_ℝ ≤ 0 := by
              linarith [(abs_le.mp hrv).2]
            rw [relu_eq_zero_of_nonpos hneg]
      rw [hinner]
      have hmul_s : y i * altSign M j = -1 := hsm1
      rw [hmul_s]
      linarith
  -- Sum over `i, j` and normalize by `1 / (2 * M)`.
  have hMpos : (0 : ℝ) < 2 * M := by positivity
  let LHS := (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), altSign M j *
    ∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
      (r * altSign M j) • vstar j, x i⟫_ℝ
  have hLHS_ge : LHS ≥
      (∑ i : Fin n, y i * randFeatInitTerm ω (x i)) +
      (∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) *
        ∑ i : Fin n, y i * (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
          ⟪vstar j, x i⟫_ℝ else 0)) -
      (∑ i : Fin n, ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ))) := by
    have hpt_avg : ∀ i, y i * randFeatInitTerm ω (x i) +
        (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i *
          (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0) -
        ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) ≤
        (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i * altSign M j *
          relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
            (r * altSign M j) • vstar j, x i⟫_ℝ := fun i ↦ by
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm_pt i j
      set bandCard : ℝ := ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)
      have hcard_eq : (∑ j : Fin (2 * M),
          (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0)) =
          (2 * r) * bandCard := by
        calc (∑ j : Fin (2 * M),
              if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0)
            = ∑ j : Fin (2 * M), (2 * r) *
                (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
          _ = (2 * r) * ∑ j : Fin (2 * M),
                (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then (1 : ℝ) else 0) :=
              (Finset.mul_sum _ _ _).symm
          _ = (2 * r) * bandCard := by rw [Finset.sum_boole]
      have h_scale := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 1 / (2 * (M : ℝ)))
      have hsplit1 : (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          (y i * altSign M j * (relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
            r * altSign M j * (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
              ⟪vstar j, x i⟫_ℝ else 0)) -
            (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0)) =
          y i * randFeatInitTerm ω (x i) +
          (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i *
            (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0) -
          (1 / (2 * (M : ℝ))) * ((2 * r) * bandCard) := by
        rw [Finset.sum_sub_distrib, hcard_eq, mul_sub]
        congr 1
        simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
        congr 1
        · rw [randFeatInitTerm_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
        · rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsq := altSign_sq (M := M) j
          calc (1 / (2 * (M : ℝ))) * (y i * altSign M j * (r * altSign M j *
                (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0)))
              = (r / (2 * (M : ℝ))) * (altSign M j * altSign M j) * (y i *
                (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
                  ⟪vstar j, x i⟫_ℝ else 0)) := by ring
            _ = (r / (2 * (M : ℝ))) * (y i *
                (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
                  ⟪vstar j, x i⟫_ℝ else 0)) := by rw [hsq, mul_one]
      have hcard_le : (1 / (2 * (M : ℝ))) * ((2 * r) * bandCard) ≤
          (2 * r / (M : ℝ)) * bandCard := by
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        have hnn : 0 ≤ bandCard := Nat.cast_nonneg _
        calc (1 / (2 * (M : ℝ))) * ((2 * r) * bandCard) = (r / (M : ℝ)) * bandCard := by
              field_simp
          _ ≤ (2 * r / (M : ℝ)) * bandCard := by
              refine mul_le_mul_of_nonneg_right ?_ hnn
              exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)
      linarith
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_avg i
    have hswap1 : (∑ i : Fin n, (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        y i * altSign M j * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • vstar j, x i⟫_ℝ) = LHS := by
      dsimp [LHS]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hswap2 : (∑ i : Fin n, (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i *
        (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0)) =
        ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i *
          (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap1, hswap2] at hsum_i
    exact hsum_i
  -- Next compare `vstar j` term against `vbar (ω j)`.
  have hvbar_opt : (∑ i : Fin n, y i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
      if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0)) ≤
      ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i *
        (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪vstar j, x i⟫_ℝ else 0) := by
    have hleft_swap : (∑ i : Fin n, y i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0)) =
        ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i *
          (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
            ⟪vbar (ω j), x i⟫_ℝ else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (x i) (ω j : EuclideanSpace ℝ (Fin d))]
      ring
    rw [hleft_swap]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hid : ∀ v : EuclideanSpace ℝ (Fin d),
        ∑ i : Fin n, y i * (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then
          ⟪v, x i⟫_ℝ else 0) =
        ⟪v, ∑ i : Fin n, (y i * (1 : ℝ) *
          (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i⟫_ℝ := fun v ↦ by
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right]
      split_ifs <;> ring
    rw [hid (vbar (ω j)), hid (vstar j)]
    exact inner_fastOptDirection_ge (fun _ ↦ 1) x y (ω j) (hvbar_norm (ω j))
  have hI1_ge : -(t * (n : ℝ)) ≤ ∑ i : Fin n, y i * randFeatInitTerm ω (x i) :=
    (neg_le_of_abs_le h1)
  have h_arith : (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
      -(t * (n : ℝ)) + r * (gamma / 2 - 3 * eps0) * (n : ℝ) -
        4 * r * (r * (d : ℝ) + t) * (n : ℝ) := by
    have h4r2d : 4 * r ^ 2 * (d : ℝ) ≤ (1 / 4 : ℝ) * r * (gamma / 2 - 3 * eps0) := by
      have h16 : 16 * r * (d : ℝ) ≤ gamma / 2 - 3 * eps0 := by
        have hdpos : (0 : ℝ) < 16 * (d : ℝ) := by have := NeZero.pos d; positivity
        calc 16 * r * (d : ℝ) = r * (16 * (d : ℝ)) := by ring
          _ ≤ gamma / 2 - 3 * eps0 := ((lt_div_iff₀ hdpos).mp hr_lt).le
      nlinarith
    have h4rt : 4 * r * t ≤ (1 / 16 : ℝ) * r * (gamma / 2 - 3 * eps0) := by
      rw [ht_def]
      have h1 : r * (gamma / 2 - 3 * eps0) ≤ (1 / 16 : ℝ) * (gamma / 2 - 3 * eps0) :=
        mul_le_mul_of_nonneg_right hr_bound.le hgam_pos.le
      calc 4 * r * (r * (gamma / 2 - 3 * eps0) / 4)
          = r * (r * (gamma / 2 - 3 * eps0)) := by ring
        _ ≤ r * ((1 / 16 : ℝ) * (gamma / 2 - 3 * eps0)) :=
            mul_le_mul_of_nonneg_left h1 hr.le
        _ = (1 / 16 : ℝ) * r * (gamma / 2 - 3 * eps0) := by ring
    have hscalar : r * (gamma / 2 - 3 * eps0) / 8 ≤
        -t + r * (gamma / 2 - 3 * eps0) - 4 * r * (r * (d : ℝ) + t) := by
      have hdecomp : 4 * r * (r * (d : ℝ) + t) = 4 * r ^ 2 * (d : ℝ) + 4 * r * t := by ring
      rw [hdecomp]
      have h516 : 0 ≤ (5 / 16 : ℝ) * r * (gamma / 2 - 3 * eps0) := by positivity
      calc r * (gamma / 2 - 3 * eps0) / 8
          = -(r * (gamma / 2 - 3 * eps0) / 4) + r * (gamma / 2 - 3 * eps0) -
              ((1 / 4 : ℝ) * r * (gamma / 2 - 3 * eps0) +
                (1 / 16 : ℝ) * r * (gamma / 2 - 3 * eps0) +
                (5 / 16 : ℝ) * r * (gamma / 2 - 3 * eps0)) := by ring
        _ ≤ -t + r * (gamma / 2 - 3 * eps0) - (4 * r ^ 2 * (d : ℝ) + 4 * r * t) := by
            rw [ht_def] at *; linarith
    calc (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ)
        ≤ (-t + r * (gamma / 2 - 3 * eps0) - 4 * r * (r * (d : ℝ) + t)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hscalar (Nat.cast_nonneg n)
      _ = -(t * (n : ℝ)) + r * (gamma / 2 - 3 * eps0) * (n : ℝ) -
            4 * r * (r * (d : ℝ) + t) * (n : ℝ) := by ring
  have hLHS_margin : (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤ LHS := by
    linarith
  have havg_abs : (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
      (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • vstar j, x i⟫_ℝ| := by
    refine hLHS_margin.trans ?_
    dsimp [LHS]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← mul_assoc]
    calc (1 / (2 * (M : ℝ))) * altSign M j * _
        ≤ |(1 / (2 * (M : ℝ))) * altSign M j * _| := le_abs_self _
      _ = (1 / (2 * (M : ℝ))) * |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • vstar j, x i⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_altSign, mul_one,
            abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * (M : ℝ)))]
  by_contra hnone
  push Not at hnone
  have hsum_lt : (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
      |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
        (r * altSign M j) • vstar j, x i⟫_ℝ| <
      (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) := by
    have hne : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
    have hlt_j : ∑ j : Fin (2 * M),
        |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • vstar j, x i⟫_ℝ| <
        ∑ _ : Fin (2 * M), (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hnone j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_j
    have hsc := mul_lt_mul_of_pos_left hlt_j (by positivity : 0 < 1 / (2 * (M : ℝ)))
    refine hsc.trans_eq ?_
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    push_cast; field_simp
  linarith

private lemma measurable_randFeatInitTerm_eval {d M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {ω' : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hω' : ∀ j, Measurable (ω' j))
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x) :
    Measurable (fun q : Ω ↦ randFeatInitTerm (fun j ↦ ω' j q) (x q)) := by
  have hfun : (fun q : Ω ↦ randFeatInitTerm (fun j ↦ ω' j q) (x q)) =
      fun q ↦ (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        altSign M j * relu ⟪(ω' j q : EuclideanSpace ℝ (Fin d)), x q⟫_ℝ := by
    funext q; rw [randFeatInitTerm_def]
  rw [hfun]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (((measurable_subtype_coe.comp (hω' j)).inner hx).max measurable_const))

private lemma measurable_telgarskyEmpScore_eval {d M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hvbar : Measurable vbar)
    {ω' : Fin (2 * M) → Ω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hω' : ∀ j, Measurable (ω' j))
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : Measurable x)
    {y : Ω → ℝ} (hy : Measurable y) :
    Measurable (fun q : Ω ↦ telgarskyEmpScore vbar (fun j ↦ ω' j q) (x q) (y q)) := by
  have hfun : (fun q : Ω ↦ telgarskyEmpScore vbar (fun j ↦ ω' j q) (x q) (y q)) =
      fun q ↦ (y q / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪x q, (ω' j q : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω' j q), x q⟫_ℝ else 0 := by
    funext q; rw [telgarskyEmpScore_def]
  rw [hfun]
  exact (hy.div_const _).mul (Finset.measurable_sum Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_le measurable_const
        (hx.inner (measurable_subtype_coe.comp (hω' j))))
      ((hvbar.comp (hω' j)).inner hx) measurable_const)

private def optSdataU (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {xy | ‖xy.1‖ = 1 ∧ (xy.2 = 1 ∨ xy.2 = -1)}

private lemma optSdataU_measurableSet (d : ℕ) : MeasurableSet (optSdataU d) :=
  (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const))

private def optIndGood {d : ℕ}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (gamma : ℝ) (xy : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  if gamma ≤ telgarskySphereScore vbar xy.1 xy.2 then 1 else 0

private lemma optIndGood_measurable {d : ℕ}
    {vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hvbar : Measurable vbar) (gamma : ℝ) :
    Measurable (optIndGood vbar gamma) :=
  Measurable.ite (measurableSet_le measurable_const (measurable_telgarskySphereScore hvbar))
    measurable_const measurable_const

private def optApi (d n : ℕ)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (gamma eps0 : ℝ) : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
  {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i) ∧
    ∀ i, z i ∈ optSdataU d}

private lemma optApi_measurableSet {d n : ℕ}
    {vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hvbar : Measurable vbar) (gamma eps0 : ℝ) :
    MeasurableSet (optApi d n vbar gamma eps0) := by
  have hA_eq : optApi d n vbar gamma eps0 =
      {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i)} ∩
      Set.univ.pi fun _ : Fin n ↦ optSdataU d := by
    ext z; simp [optApi]
  rw [hA_eq]
  refine MeasurableSet.inter ?_ (MeasurableSet.univ_pi fun _ ↦ optSdataU_measurableSet d)
  exact measurableSet_le measurable_const
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (optIndGood_measurable hvbar gamma).comp (measurable_pi_apply i))

private def optEpi {d : ℕ} (n : ℕ) {M : ℕ} {Ωω : Type*}
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (gamma eps0 r t : ℝ) : Set ((Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω) :=
  {q | q.1 ∈ optApi d n vbar gamma eps0 ∧
    |∑ i : Fin n, (q.1 i).2 * randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1| ≤ t * (n : ℝ) ∧
    (∀ i : Fin n, |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
        telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2) ∧
    ∑ i : Fin n, ((2 * r / (M : ℝ)) * (∑ j : Fin (2 * M),
        if |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r then (1 : ℝ) else 0)) ≤
      4 * r * (r * (d : ℝ) + t) * (n : ℝ)}

private lemma optEpi_measurableSet {d : ℕ} (n : ℕ) {M : ℕ} {Ωω : Type*} [MeasurableSpace Ωω]
    {vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d)}
    (hvbar : Measurable vbar)
    {ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    (hω' : ∀ j, Measurable (ω' j)) (gamma eps0 r t : ℝ) :
    MeasurableSet (optEpi n vbar ω' gamma eps0 r t) := by
  let Q := (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω
  have hE_eq : optEpi n vbar ω' gamma eps0 r t =
      (Prod.fst ⁻¹' optApi d n vbar gamma eps0) ∩
      ({q : Q | |∑ i : Fin n, (q.1 i).2 * randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1| ≤
          t * (n : ℝ)} ∩
      ((⋂ i : Fin n, {q : Q |
          |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
            telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2}) ∩
      {q : Q | ∑ i : Fin n, ((2 * r / (M : ℝ)) * (∑ j : Fin (2 * M),
          if |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r then (1 : ℝ) else 0)) ≤
        4 * r * (r * (d : ℝ) + t) * (n : ℝ)})) := by
    ext q
    simp only [optEpi, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
    tauto
  rw [hE_eq]
  have hω'm : ∀ j, Measurable (fun q : Q ↦ ω' j q.2) := fun j ↦ (hω' j).comp measurable_snd
  have hm_x : ∀ i, Measurable (fun q : Q ↦ (q.1 i).1) :=
    fun i ↦ measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hm_y : ∀ i, Measurable (fun q : Q ↦ (q.1 i).2) :=
    fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  refine ((optApi_measurableSet hvbar gamma eps0).preimage measurable_fst).inter ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · refine measurableSet_le (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)) measurable_const
    exact (hm_y i).mul (measurable_randFeatInitTerm_eval hω'm (hm_x i))
  · refine MeasurableSet.iInter fun i ↦
      measurableSet_le (continuous_abs.measurable.comp (Measurable.sub ?_ ?_)) measurable_const
    · exact measurable_telgarskyEmpScore_eval hvbar hω'm (hm_x i) (hm_y i)
    · exact (measurable_telgarskySphereScore hvbar).comp
        ((measurable_pi_apply i).comp measurable_fst)
  · refine measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)) measurable_const
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp (hω'm j)).inner (hm_x i))) measurable_const

private lemma algo_opt_hoeffding_good_event {d n : ℕ} (hn : 0 < n)
    (Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure Pdata]
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_meas : Measurable vbar) {eps gamma delta : ℝ} (hdelta : 0 < delta)
    (hvbar_prob : 1 - eps ≤ Pdata.real {xy : EuclideanSpace ℝ (Fin d) × ℝ |
      gamma ≤ xy.2 * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (if 0 ≤ ⟪xy.1, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar ω, xy.1⟫_ℝ else 0)
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin d))})
    (hSdataU_ae : ∀ᵐ xy ∂Pdata, xy ∈ optSdataU d)
    {eps0 : ℝ} (heps0 : eps ≤ eps0) (heps0_pos : 0 < eps0)
    (hn_cond : Real.log (6 / delta) / (2 * eps0 ^ 2) ≤ (n : ℝ)) :
    1 - delta / 6 ≤ (Measure.pi fun _ : Fin n ↦ Pdata).real (optApi d n vbar gamma eps0) := by
  let Pn := Measure.pi (fun _ : Fin n ↦ Pdata)
  let goodPair : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2}
  have hscore_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × ℝ ↦
      telgarskySphereScore vbar xy.1 xy.2) := measurable_telgarskySphereScore hvbar_meas
  have hgoodPair_meas : MeasurableSet goodPair := measurableSet_le measurable_const hscore_meas
  have hindGood_meas : Measurable (optIndGood vbar gamma) :=
    optIndGood_measurable hvbar_meas gamma
  have hindGood_int : ∫ xy, optIndGood vbar gamma xy ∂Pdata = Pdata.real goodPair := by
    have h1 : optIndGood vbar gamma =
        Set.indicator goodPair (1 : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ) := by
      ext xy; dsimp [optIndGood, goodPair, Set.indicator]
    rw [h1, integral_indicator_one hgoodPair_meas]
  have hSdataU_meas : MeasurableSet (optSdataU d) := optSdataU_measurableSet d
  have hSdataU_pi : Pn {z | ∀ i, z i ∈ optSdataU d} = 1 := by
    have h1 : {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ optSdataU d} =
        Set.univ.pi fun _ ↦ optSdataU d := by ext z; simp
    rw [h1, Measure.pi_pi]
    have hprob1 : Pdata (optSdataU d) = 1 :=
      (MeasureTheory.mem_ae_iff_prob_eq_one hSdataU_meas).mp hSdataU_ae
    simp [hprob1]
  have hneg_indep : iIndepFun (fun i (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) ↦
      Pdata.real goodPair - optIndGood vbar gamma (z i)) Pn :=
    (iIndepFun_pi (μ := fun _ : Fin n ↦ Pdata) (fun _ ↦ measurable_id.aemeasurable)).comp
      (fun _ xy ↦ Pdata.real goodPair - optIndGood vbar gamma xy)
      fun _ ↦ measurable_const.sub hindGood_meas
  have hae_Z : ∀ i, AEMeasurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
      Pdata.real goodPair - optIndGood vbar gamma (z i)) Pn := fun i ↦
    (measurable_const.sub (hindGood_meas.comp (measurable_pi_apply i))).aemeasurable
  have hbdd_Z : ∀ i, ∀ᵐ z ∂Pn,
      Pdata.real goodPair - optIndGood vbar gamma (z i) ∈
        Set.Icc (Pdata.real goodPair - 1) (Pdata.real goodPair) :=
    fun i ↦ Filter.Eventually.of_forall fun z ↦ by
      dsimp [optIndGood]; split_ifs <;> constructor <;> linarith
  have hmean_Z : ∀ i,
      ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        (Pdata.real goodPair - optIndGood vbar gamma (z i)) ∂Pn = 0 := fun i ↦ by
    have hmap_i : Pn.map (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ z i) = Pdata :=
      (measurePreserving_eval (fun _ : Fin n ↦ Pdata) i).map_eq
    have hint1 : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦
        optIndGood vbar gamma (z i)) Pn := by
      refine Integrable.of_bound
        (hindGood_meas.comp (measurable_pi_apply i)).aemeasurable.aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp [optIndGood]; split_ifs <;> norm_num
    have hcomp_int :
        ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, optIndGood vbar gamma (z i) ∂Pn =
          ∫ xy, optIndGood vbar gamma xy ∂Pdata := by
      rw [← integral_map (measurable_pi_apply i).aemeasurable hindGood_meas.aestronglyMeasurable,
        hmap_i]
    rw [integral_sub (integrable_const _) hint1, integral_const, smul_eq_mul,
      probReal_univ, one_mul, hcomp_int, hindGood_int, sub_self]
  let cZ : ℝ≥0 := (‖Pdata.real goodPair - (Pdata.real goodPair - 1)‖₊ / 2) ^ 2
  have hcZ_val : (cZ : ℝ) = 1 / 4 := by
    have hr1 : Pdata.real goodPair - (Pdata.real goodPair - 1) = (1 : ℝ) := by ring
    dsimp [cZ]; rw [hr1]; norm_num
  have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hneg_indep fun i (_ : i ∈ Finset.univ) ↦
    hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (hae_Z i) (hbdd_Z i) (hmean_Z i)
  have htail := hsum_subG.measure_ge_le (mul_nonneg (Nat.cast_nonneg n) heps0_pos.le)
  have hsum_cZ : (∑ _ : Fin n, (cZ : ℝ)) = (n : ℝ) / 4 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcZ_val]; ring
  rw [NNReal.coe_sum, hsum_cZ] at htail
  have hexp_tail :
      Real.exp (-(((n : ℝ) * eps0) ^ 2) / (2 * ((n : ℝ) / 4))) ≤ delta / 6 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hpow : -(((n : ℝ) * eps0) ^ 2) / (2 * ((n : ℝ) / 4)) = -2 * (n : ℝ) * eps0 ^ 2 := by
      field_simp; ring
    rw [hpow]
    have harg : Real.log (6 / delta) ≤ 2 * (n : ℝ) * eps0 ^ 2 := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * eps0 ^ 2)).mp hn_cond
      linarith
    calc Real.exp (-2 * (n : ℝ) * eps0 ^ 2)
        ≤ Real.exp (-Real.log (6 / delta)) := Real.exp_le_exp.mpr (by linarith)
      _ = delta / 6 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hdelta), inv_div]
  have hp_good : 1 - eps ≤ Pdata.real goodPair := by
    simpa only [goodPair, telgarskySphereScore_def] using hvbar_prob
  have h_bad_sub : ({z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i)})ᶜ ⊆
      {z | (n : ℝ) * eps0 ≤ ∑ i : Fin n, (Pdata.real goodPair - optIndGood vbar gamma (z i))} := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have hA1_meas : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
      (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦ hindGood_meas.comp (measurable_pi_apply i))
  have hhoef_A : 1 - delta / 6 ≤
      Pn.real {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i)} := by
    have htail' : Pn.real {z | (n : ℝ) * eps0 ≤
        ∑ i : Fin n, (Pdata.real goodPair - optIndGood vbar gamma (z i))} ≤ delta / 6 :=
      htail.trans hexp_tail
    have hc := (measureReal_mono h_bad_sub (by finiteness)).trans htail'
    have hcompl := measureReal_compl (μ := Pn) hA1_meas
    rw [probReal_univ] at hcompl; linarith
  have hcompl0 : Pn ({z | ∀ i, z i ∈ optSdataU d}ᶜ) = 0 := by
    have h1 : ({z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ optSdataU d}) =
        Set.univ.pi fun _ ↦ optSdataU d := by ext z; simp
    rw [h1, measure_compl (MeasurableSet.univ_pi fun _ ↦ hSdataU_meas) (measure_ne_top _ _),
      ← h1, hSdataU_pi, measure_univ, tsub_self]
  have hae_S :
      {z | (1 - 2 * eps0) * (n : ℝ) ≤ ∑ i : Fin n, optIndGood vbar gamma (z i)} ≤ᵐ[Pn]
        optApi d n vbar gamma eps0 := by
    have hae1 : ∀ᵐ z ∂Pn, z ∈ {z | ∀ i, z i ∈ optSdataU d} := by
      rw [ae_iff]
      convert hcompl0 using 2
    exact hae1.mono fun z hz1 hz2 ↦ ⟨hz2, hz1⟩
  exact hhoef_A.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_S))

private lemma algo_opt_slice_prob {d n M : ℕ} [NeZero d] (hM : 0 < M)
    {Ωω : Type*} [MeasurableSpace Ωω] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_meas : Measurable vbar) (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    {gamma eps0 r t delta : ℝ} (hgam_pos : 0 < gamma) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hexp_t4 : 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤ delta / 3)
    (hexp_M : 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) ≤ delta / 6)
    {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ} (hzA : z ∈ optApi d n vbar gamma eps0) :
    let ω' := fun j ↦ (hω_law j).aemeasurable.mk (ω j)
    1 - 5 / 6 * delta ≤ Pω.real (Prod.mk z ⁻¹' optEpi n vbar ω' gamma eps0 r t) := by
  intro ω'
  have hz_unit : ∀ i, ‖(z i).1‖ = 1 := fun i ↦ (hzA.2 i).1
  have hz_norm1 : ∀ i, ‖(z i).1‖ ≤ 1 := fun i ↦ (hz_unit i).le
  have hz_y : ∀ i, (z i).2 = 1 ∨ (z i).2 = -1 := fun i ↦ (hzA.2 i).2
  have hω'_meas : ∀ j, Measurable (ω' j) := fun j ↦ (hω_law j).aemeasurable.measurable_mk
  have hω'_ae : ∀ᵐ ξ ∂Pω, ∀ j, ω' j ξ = ω j ξ :=
    ae_all_iff.mpr fun j ↦ (hω_law j).aemeasurable.ae_eq_mk.symm
  -- Event 1: `claim_concen_1` with `β = 1_n` (`≥ 1 - δ/3`)
  let E1 : Set Ωω := {ξ | |∑ i : Fin n, (z i).2 *
      randFeatInitTerm (fun j ↦ ω' j ξ) (z i).1| ≤ t * (n : ℝ)}
  have hE1_meas : MeasurableSet E1 := measurableSet_le
    (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (measurable_randFeatInitTerm_eval hω'_meas measurable_const)))
    measurable_const
  have hE1_ge : 1 - delta / 3 ≤ Pω.real E1 := by
    have h1 := claim_concen_1 hM ω hω_indep hω_law hz_norm1 hz_y ht
    have hsub : {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        |∑ i : Fin n, (z i).2 * β i * randFeatInitTerm (fun j ↦ ω j ξ) (z i).1| ≤
          t * ∑ i : Fin n, β i} ≤ᵐ[Pω] E1 := by
      filter_upwards [hω'_ae] with ξ hξ hmem
      have hβ := hmem (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
      simpa [E1, hfun] using hβ
    exact (le_trans (by linarith [hexp_t4]) h1).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
  -- Event 2: `telgarskyEmpScore` concentration (`≥ 1 - δ/6`)
  let E2 : Set Ωω := {ξ | ∀ i : Fin n,
    |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
      telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2}
  have hE2_meas : MeasurableSet E2 := by
    have hE2_eq : E2 = ⋂ i : Fin n, {ξ |
        |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
          telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2} := by ext ξ; simp [E2]
    rw [hE2_eq]
    refine MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
      (Measurable.sub (measurable_telgarskyEmpScore_eval hvbar_meas hω'_meas
        measurable_const measurable_const) measurable_const)) measurable_const
  have hE2_ge : 1 - delta / 6 ≤ Pω.real E2 := by
    let bad : Fin n → Set Ωω := fun i ↦ {ξ | gamma / 2 <
      |telgarskyEmpScore vbar (fun j ↦ ω' j ξ) (z i).1 (z i).2 -
        telgarskySphereScore vbar (z i).1 (z i).2|}
    have hbad_le : ∀ i, Pω.real (bad i) ≤ 2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := fun i ↦ by
      have hsub : bad i ≤ᵐ[Pω] {ξ | gamma / 2 ≤
          |telgarskyEmpScore vbar (fun j ↦ ω j ξ) (z i).1 (z i).2 -
            telgarskySphereScore vbar (z i).1 (z i).2|} := by
        filter_upwards [hω'_ae] with ξ hξ hmem
        have hfun : (fun j ↦ ω' j ξ) = fun j ↦ ω j ξ := funext hξ
        dsimp [bad] at hmem; rw [hfun] at hmem; exact le_of_lt hmem
      exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
        (telgarskyEmpScore_concentration hM ω hω_indep hω_law vbar hvbar_meas hvbar_norm
          (hz_norm1 i) (hz_y i) hgam_pos.le)
    have hE2_eq : E2ᶜ = ⋃ i : Fin n, bad i := by ext ξ; simp [E2, bad]
    have hunion : Pω.real E2ᶜ ≤ delta / 6 := by
      rw [hE2_eq]
      calc Pω.real (⋃ i : Fin n, bad i)
          ≤ ∑ i : Fin n, Pω.real (bad i) := measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin n, 2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) :=
            Finset.sum_le_sum fun i _ ↦ hbad_le i
        _ = 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ delta / 6 := hexp_M
    have hcomp := measureReal_compl (μ := Pω) hE2_meas
    rw [probReal_univ] at hcomp; linarith
  -- Event 3: `claim_concen_3_repaired` with `β = 1_n` (`≥ 1 - δ/3`)
  let E3 : Set Ωω := {ξ | ∑ i : Fin n, ((2 * r / (M : ℝ)) * (∑ j : Fin (2 * M),
      if |⟪(ω' j ξ : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r then (1 : ℝ) else 0)) ≤
    4 * r * (r * (d : ℝ) + t) * (n : ℝ)}
  have hE3_meas : MeasurableSet E3 := by
    refine measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)) measurable_const
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (continuous_abs.measurable.comp
      ((measurable_subtype_coe.comp (hω'_meas j)).inner measurable_const)) measurable_const
  have hE3_ge : 1 - delta / 3 ≤ Pω.real E3 := by
    have h3 := claim_concen_3_repaired hM ω hω_indep hω_law hz_unit hr ht
    have hsub : {ξ | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
        ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω j ξ : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r).card : ℝ)) ≤
          4 * r * (r * (d : ℝ) + t) * ∑ i : Fin n, β i} ≤ᵐ[Pω] E3 := by
      filter_upwards [hω'_ae] with ξ hξ hmem
      have hβ := hmem (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      dsimp [E3]
      simp_rw [hξ, Finset.sum_boole]
      simpa using hβ
    exact (le_trans (by linarith [hexp_t4]) h3).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub))
  have hslice_eq : Prod.mk z ⁻¹' optEpi n vbar ω' gamma eps0 r t = E1 ∩ (E2 ∩ E3) := by
    ext ξ; simp [optEpi, E1, E2, E3, hzA]
  rw [hslice_eq]
  have hcompl_union : Pω.real (E1 ∩ (E2 ∩ E3))ᶜ ≤ 5 / 6 * delta := by
    rw [Set.compl_inter, Set.compl_inter]
    have hc1 : Pω.real E1ᶜ ≤ delta / 3 := by
      have hc := measureReal_compl (μ := Pω) hE1_meas; rw [probReal_univ] at hc; linarith
    have hc2 : Pω.real E2ᶜ ≤ delta / 6 := by
      have hc := measureReal_compl (μ := Pω) hE2_meas; rw [probReal_univ] at hc; linarith
    have hc3 : Pω.real E3ᶜ ≤ delta / 3 := by
      have hc := measureReal_compl (μ := Pω) hE3_meas; rw [probReal_univ] at hc; linarith
    calc Pω.real (E1ᶜ ∪ (E2ᶜ ∪ E3ᶜ))
        ≤ Pω.real E1ᶜ + Pω.real (E2ᶜ ∪ E3ᶜ) := measureReal_union_le _ _
      _ ≤ Pω.real E1ᶜ + (Pω.real E2ᶜ + Pω.real E3ᶜ) := add_le_add le_rfl (measureReal_union_le _ _)
      _ ≤ delta / 3 + (delta / 6 + delta / 3) := add_le_add hc1 (add_le_add hc2 hc3)
      _ = 5 / 6 * delta := by ring
  have hc := measureReal_compl (μ := Pω) (hE1_meas.inter (hE2_meas.inter hE3_meas))
  rw [probReal_univ] at hc
  linarith

private lemma algo_opt_det_pullback {d n M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    {gamma eps0 r : ℝ} (hgam_le1 : gamma ≤ 1)
    (hr : 0 < r) (hr_lt : r < (gamma / 2 - 3 * eps0) / (16 * (d : ℝ))) (heps0_pos : 0 < eps0)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hmem : (fun i ↦ (x i, y i), ()) ∈
      optEpi n vbar (fun j _ ↦ ω j) gamma eps0 (r) (r * (gamma / 2 - 3 * eps0) / 4)) :
    ∃ j : Fin (2 * M),
      (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
        |∑ i : Fin n, y i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • fastOptDirection (fun _ ↦ 1) x y (ω j), x i⟫_ℝ| := by
  have hgam0 : 0 < gamma / 2 - 3 * eps0 := by
    have hdpos : (0 : ℝ) < 16 * (d : ℝ) := by have := NeZero.pos d; positivity
    linarith [(lt_div_iff₀ hdpos).mp (hr.trans hr_lt)]
  have hgam_pos : 0 < gamma := by linarith
  have hA : (fun i ↦ (x i, y i)) ∈ optApi d n vbar gamma eps0 := hmem.1
  have h1_p : |∑ i : Fin n, y i * randFeatInitTerm ω (x i)| ≤
      (r * (gamma / 2 - 3 * eps0) / 4) * (n : ℝ) := hmem.2.1
  have hscore_eq : ∀ i, |telgarskyEmpScore vbar ω (x i) (y i) -
      telgarskySphereScore vbar (x i) (y i)| ≤ gamma / 2 := hmem.2.2.1
  have h_bdd : ∀ i, -1 ≤ telgarskyEmpScore vbar ω (x i) (y i) := fun i ↦ by
    have hzS : ‖x i‖ = 1 ∧ (y i = 1 ∨ y i = -1) := hA.2 i
    have hterm : ∀ j : Fin (2 * M),
        |(if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j), x i⟫_ℝ else 0)| ≤ 1 := fun j ↦ by
      split_ifs
      · refine (abs_real_inner_le_norm _ _).trans ?_
        calc ‖vbar (ω j)‖ * ‖x i‖ ≤ 1 * 1 :=
              mul_le_mul (hvbar_norm _) (hzS.1.le) (norm_nonneg _) zero_le_one
          _ = 1 := mul_one 1
      · norm_num
    have hsum : |∑ j : Fin (2 * M),
        if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j), x i⟫_ℝ else 0| ≤ 2 * (M : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_mul, Nat.cast_ofNat]))
    have hy1 : |y i| = 1 := by rcases hzS.2 with h | h <;> simp [h]
    have habs : |telgarskyEmpScore vbar ω (x i) (y i)| ≤ 1 := by
      rw [telgarskyEmpScore_def, abs_mul, abs_div, hy1,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
      calc 1 / (2 * (M : ℝ)) * |∑ j : Fin (2 * M), _|
          ≤ 1 / (2 * (M : ℝ)) * (2 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
    linarith [(abs_le.mp habs).1]
  have h2_p : r * (gamma / 2 - 3 * eps0) * (n : ℝ) ≤
      ∑ i : Fin n, y i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then
          ⟪vbar (ω j), x i⟫_ℝ else 0) := by
    have h_eq : ∀ i, y i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then
            ⟪vbar (ω j), x i⟫_ℝ else 0) =
        r * telgarskyEmpScore vbar ω (x i) (y i) := fun i ↦ by
      rw [telgarskyEmpScore_def]; ring
    simp_rw [h_eq, ← Finset.mul_sum]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hr.le
    have hpt : ∀ i, (gamma / 2) * optIndGood vbar gamma (x i, y i) -
        (1 - optIndGood vbar gamma (x i, y i)) ≤
        telgarskyEmpScore vbar ω (x i) (y i) := fun i ↦ by
      dsimp [optIndGood]
      split_ifs with hg
      · exact by linarith [(abs_le.mp (hscore_eq i)).1]
      · exact by linarith [h_bdd i]
    calc (gamma / 2 - 3 * eps0) * (n : ℝ)
        ≤ (gamma / 2 + 1) * ((1 - 2 * eps0) * (n : ℝ)) - (n : ℝ) := by
          have h1 : (gamma / 2 + 1) * (1 - 2 * eps0) - 1 =
              gamma / 2 - (gamma + 2) * eps0 := by ring
          have h2 : (gamma + 2) * eps0 ≤ 3 * eps0 :=
            mul_le_mul_of_nonneg_right (by linarith [hgam_le1]) heps0_pos.le
          nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      _ ≤ (gamma / 2 + 1) * (∑ i : Fin n, optIndGood vbar gamma (x i, y i)) - (n : ℝ) :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left hA.1 (by linarith [hgam_pos])) _
      _ = ∑ i : Fin n, ((gamma / 2) * optIndGood vbar gamma (x i, y i) -
            (1 - optIndGood vbar gamma (x i, y i))) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, ← Finset.mul_sum]; ring
      _ ≤ ∑ i : Fin n, telgarskyEmpScore vbar ω (x i) (y i) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
  have h3_p : ∑ i : Fin n, ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)) ≤
      4 * r * (r * (d : ℝ) + (r * (gamma / 2 - 3 * eps0) / 4)) * (n : ℝ) := by
    have := hmem.2.2.2
    simp_rw [Finset.sum_boole] at this
    exact this
  exact algo_opt_det_slice hn hM vbar hvbar_norm (fun i ↦ (hA.2 i).1.le) (fun i ↦ (hA.2 i).2)
    ω hr hgam0 hr_lt hgam_le1 heps0_pos rfl h1_p h2_p h3_p

/-- Repaired core lower bound for **`algo::opt` / `lemma::algo-performance`** (`β = 1_n`):
under `∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1` and `r < (γ/2 - 3 ε₀) / (16 d)`, on a `1 - δ` probability
event over `(X, Y, ω)`, there exists `j : Fin (2 * M)` achieving ReLU correlation margin
`≥ (r * (γ/2 - 3 ε₀) / 8) * n` (strictly positive whenever `γ > 8 ε₀`). -/
theorem algo_opt_performance_repaired {d n M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px]
    {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d))
    (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta : ℝ} (hdelta : 0 < delta)
    (htel : TelgarskyAssumptions Pdata eps gamma)
    (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    {r eps0 : ℝ} (hr : 0 < r) (hr_lt : r < (gamma / 2 - 3 * eps0) / (16 * (d : ℝ)))
    (heps0 : eps ≤ eps0) (heps0_pos : 0 < eps0)
    (hn_cond : Real.log (6 / delta) / (2 * eps0 ^ 2) ≤ (n : ℝ))
    (hM_cond1 : 4 * Real.log (12 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 :
      4 * Real.log (6 * (n : ℝ) / delta) / (r ^ 2 * (gamma / 2 - 3 * eps0) ^ 2) ≤ (M : ℝ)) :
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      ∃ j : Fin (2 * M),
        (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
          |∑ i : Fin n, Y i p.1 * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
            (r * altSign M j) • fastOptDirection (fun _ ↦ 1) (fun i ↦ X i p.1)
              (fun i ↦ Y i p.1) (ω j p.2), X i p.1⟫_ℝ|} := by
  by_cases hdelta1 : 1 < delta
  · exact (by linarith : 1 - delta ≤ 0).trans measureReal_nonneg
  have hdelta_le1 : delta ≤ 1 := le_of_not_gt hdelta1
  let Z : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun ξ i ↦ (X i ξ, Y i ξ)
  have hZ_meas : ∀ i, AEMeasurable (fun ξ ↦ Z ξ i) Px := fun i ↦ (hXY_law i).aemeasurable
  have hZ_map : Px.map Z = Measure.pi fun _ : Fin n ↦ Pdata := by
    rw [hXY_indep.map_fun_eq_pi_map hZ_meas]
    congr 1; funext i; exact (hXY_law i).map_eq
  let Pn := Measure.pi (fun _ : Fin n ↦ Pdata)
  have h_prob_Pdata : IsProbabilityMeasure Pdata := htel.isProb
  have h_prob_Pn : IsProbabilityMeasure Pn := inferInstance
  obtain ⟨vbar, hvbar_meas, hvbar_norm, hvbar_prob⟩ := htel.exists_vbar
  have hgam_pos : 0 < gamma / 2 - 3 * eps0 := by
    have hdpos : (0 : ℝ) < 16 * (d : ℝ) := by have := NeZero.pos d; positivity
    linarith [(lt_div_iff₀ hdpos).mp (hr.trans hr_lt)]
  let t : ℝ := r * (gamma / 2 - 3 * eps0) / 4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hexp_t4 : 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤ delta / 3 := by
    have ht_sq : t ^ 2 = r ^ 2 * (gamma / 2 - 3 * eps0) ^ 2 / 16 := by dsimp [t]; ring
    have harg : Real.log (6 * (n : ℝ) / delta) ≤ 4 * (M : ℝ) * t ^ 2 := by
      have hden : 0 < r ^ 2 * (gamma / 2 - 3 * eps0) ^ 2 :=
        mul_pos (sq_pos_of_pos hr) (sq_pos_of_pos hgam_pos)
      have h1 := (div_le_iff₀ hden).mp hM_cond2
      rw [ht_sq]; linarith
    have h6n : 0 < 6 * (n : ℝ) / delta := by positivity
    calc 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2)
        ≤ 2 * (n : ℝ) * Real.exp (-Real.log (6 * (n : ℝ) / delta)) := by gcongr; linarith
      _ = 2 * (n : ℝ) * (delta / (6 * (n : ℝ))) := by
          rw [Real.exp_neg, Real.exp_log h6n, inv_div]
      _ = delta / 3 := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp; ring
  have hexp_M : 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) ≤ delta / 6 := by
    have harg : Real.log (12 * (n : ℝ) / delta) ≤ (M : ℝ) * gamma ^ 2 / 4 := by
      have h1 := (div_le_iff₀ (sq_pos_of_pos htel.gamma_pos)).mp hM_cond1
      linarith
    have h12n : 0 < 12 * (n : ℝ) / delta := by positivity
    calc 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4)
        ≤ 2 * (n : ℝ) * Real.exp (-Real.log (12 * (n : ℝ) / delta)) := by gcongr; linarith
      _ = 2 * (n : ℝ) * (delta / (12 * (n : ℝ))) := by
          rw [Real.exp_neg, Real.exp_log h12n, inv_div]
      _ = delta / 6 := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          field_simp; ring
  have hSdataU_ae : ∀ᵐ xy ∂Pdata, xy ∈ optSdataU d := hunit.and htel.ae_y_pm_one
  have hA_pi_meas : MeasurableSet (optApi d n vbar gamma eps0) :=
    optApi_measurableSet hvbar_meas gamma eps0
  have hA_ge : 1 - delta / 6 ≤ Pn.real (optApi d n vbar gamma eps0) :=
    algo_opt_hoeffding_good_event hn Pdata vbar hvbar_meas hdelta hvbar_prob hSdataU_ae
      heps0 heps0_pos hn_cond
  let ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun j ↦ (hω_law j).aemeasurable.mk (ω j)
  have hω'_meas : ∀ j, Measurable (ω' j) := fun j ↦ (hω_law j).aemeasurable.measurable_mk
  have hω'_ae : ∀ᵐ ξ ∂Pω, ∀ j, ω' j ξ = ω j ξ :=
    ae_all_iff.mpr fun j ↦ (hω_law j).aemeasurable.ae_eq_mk.symm
  let E_pi := optEpi n vbar ω' gamma eps0 r t
  have hE_meas : MeasurableSet E_pi := optEpi_measurableSet n hvbar_meas hω'_meas gamma eps0 r t
  have hslice_prob : ∀ z ∈ optApi d n vbar gamma eps0,
      1 - 5 / 6 * delta ≤ Pω.real (Prod.mk z ⁻¹' E_pi) :=
    fun z hz ↦ algo_opt_slice_prob hM vbar hvbar_meas hvbar_norm ω hω_indep hω_law
      htel.gamma_pos hr.le ht hexp_t4 hexp_M hz
  have hE_pi_prob : 1 - delta ≤ (Pn.prod Pω).real E_pi := by
    have h_meas_E : (Pn.prod Pω) E_pi = ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn :=
      Measure.prod_apply hE_meas
    have h_enn : ENNReal.ofReal (1 - delta) ≤ (Pn.prod Pω) E_pi := by
      have hc1 : 0 ≤ 1 - 5 / 6 * delta := by linarith
      calc ENNReal.ofReal (1 - delta)
          ≤ ENNReal.ofReal ((1 - 5 / 6 * delta) * (1 - delta / 6)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg delta])
        _ = ENNReal.ofReal (1 - 5 / 6 * delta) * ENNReal.ofReal (1 - delta / 6) :=
            ENNReal.ofReal_mul hc1
        _ ≤ ENNReal.ofReal (1 - 5 / 6 * delta) * Pn (optApi d n vbar gamma eps0) := by
            gcongr
            rw [← ofReal_measureReal (μ := Pn) (s := optApi d n vbar gamma eps0)]
            exact ENNReal.ofReal_le_ofReal hA_ge
        _ = ∫⁻ z in optApi d n vbar gamma eps0, ENNReal.ofReal (1 - 5 / 6 * delta) ∂Pn := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in optApi d n vbar gamma eps0, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := by
            refine setLIntegral_mono' hA_pi_meas fun z hz ↦ ?_
            rw [← ofReal_measureReal (μ := Pω)]
            exact ENNReal.ofReal_le_ofReal (hslice_prob z hz)
        _ ≤ ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := setLIntegral_le_lintegral _ _
        _ = (Pn.prod Pω) E_pi := h_meas_E.symm
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr h_enn |>.trans'
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  let Z' : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ξ i ↦ (hZ_meas i).mk (fun ξ' ↦ Z ξ' i) ξ
  have hZ'_ae : ∀ᵐ ξ ∂Px, Z' ξ = Z ξ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hZ_meas i).ae_eq_mk.symm] with ξ hξ
    exact funext hξ
  have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
  have hmap_prod : (Px.prod Pω).map (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Pn.prod Pω := by
    have hZ'_map : Px.map Z' = Pn := by rw [Measure.map_congr hZ'_ae]; exact hZ_map
    have heq : (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Prod.map Z' id := rfl
    rw [heq, ← Measure.map_prod_map Px Pω hZ'_meas measurable_id, hZ'_map, Measure.map_id]
  have hpull_prob : (Px.prod Pω).real ((fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) ⁻¹' E_pi) =
      (Pn.prod Pω).real E_pi := by
    have heq : (fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) = Prod.map Z' id := rfl
    calc (Px.prod Pω).real ((fun p : Ωx × Ωω ↦ (Z' p.1, p.2)) ⁻¹' E_pi)
        = (Px.prod Pω).real (Prod.map Z' id ⁻¹' E_pi) := by rw [heq]
      _ = ((Px.prod Pω).map (Prod.map Z' id)).real E_pi :=
          (map_measureReal_apply (hZ'_meas.prodMap measurable_id) hE_meas).symm
      _ = (Pn.prod Pω).real E_pi := by rw [← heq, hmap_prod]
  have h_ae_pullback : ∀ᵐ p ∂(Px.prod Pω),
      ((Z' p.1, p.2) ∈ E_pi) →
      ∃ j : Fin (2 * M),
        (r * (gamma / 2 - 3 * eps0) / 8) * (n : ℝ) ≤
          |∑ i : Fin n, Y i p.1 * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
            (r * altSign M j) • fastOptDirection (fun _ ↦ 1) (fun i ↦ X i p.1)
              (fun i ↦ Y i p.1) (ω j p.2), X i p.1⟫_ℝ| := by
    have hZ_prod : ∀ᵐ p : Ωx × Ωω ∂(Px.prod Pω), Z' p.1 = Z p.1 :=
      Measure.quasiMeasurePreserving_fst.ae hZ'_ae
    have hω_prod : ∀ᵐ p : Ωx × Ωω ∂(Px.prod Pω), ∀ j, ω' j p.2 = ω j p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hω'_ae
    filter_upwards [hZ_prod, hω_prod] with p hZp hωp hmem
    have hfun : (fun j ↦ ω' j p.2) = fun j ↦ ω j p.2 := funext hωp
    have hmem' : (fun i ↦ (X i p.1, Y i p.1), ()) ∈
        optEpi n vbar (fun j _ ↦ ω j p.2) gamma eps0 r t := by
      refine ⟨by have := hmem.1; rwa [hZp] at this, ?_, ?_, ?_⟩
      · have := hmem.2.1; rwa [hZp, hfun] at this
      · intro i; have := hmem.2.2.1 i; rwa [hZp, hfun] at this
      · have := hmem.2.2.2; rw [hZp] at this; simp_rw [hωp] at this; exact this
    exact algo_opt_det_pullback hn hM vbar hvbar_norm htel.gamma_le_one
      hr hr_lt heps0_pos (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (fun j ↦ ω j p.2) hmem'
  exact hE_pi_prob.trans (hpull_prob.symm.le.trans
    (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h_ae_pullback)))

end Papers.arxiv_2104_11895
