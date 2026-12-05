module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Assyr Abdulle, Lia Gander, and Giacomo Rosilho de Souza, "Optimal explicit stabilized postprocessed
tau-leap method for the simulation of chemical kinetics", arXiv:2106.09339 (v1),
https://arxiv.org/abs/2106.09339. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_09339.PskTauRockScheme

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Moments.Variance

/-!
# Long-time mean and variance convergence of SK-tau-ROCK and PSK-tau-ROCK

Proofs of Section 4 Theorem 4.3 (``), Corollary 4.4, and Theorem 4.5
(``) for the reversible isomerization system (``) of
`arXiv:2106.09339v1`, together with counterexamples for unconstrained Poisson propensities and
for the irreversible (`c₂ = 0`) linear variance relation (``) when
`A_s(τ λ) < 0`.

## Main declarations

* `Papers.arxiv_2106_09339.skTauRock_process_memLp_two`,
  `Papers.arxiv_2106_09339.skTauRock_process_mean_recurrence`,
  `Papers.arxiv_2106_09339.skTauRock_process_variance_recurrence`,
  `Papers.arxiv_2106_09339.skTauRock_process_variance_closed_form`: moment recurrences and exact
  closed-form variance (``) on the reversible isomerization system.
* `Papers.arxiv_2106_09339.thm_sktaurock`: Section 4, Theorem 4.3 (``),
  absolute stability and asymptotic mean/variance convergence of SK-τ-ROCK.
* `Papers.arxiv_2106_09339.cor_sktaurock_mean_square_stable`: Section 4, Corollary 4.4,
  mean-square stability in the irreversible case `c₂ = 0`.
* `Papers.arxiv_2106_09339.thm_post`, `Papers.arxiv_2106_09339.thm_post_pskAlpha`: Section 4,
  Theorem 4.5 (``), absolute stability and asymptotic mean/variance convergence of
  PSK-τ-ROCK.
* `Papers.arxiv_2106_09339.not_exists_irrev_linear_var_at_neg_stabA`: impossibility of the
  linear variance identity (``) in the irreversible case `c₂ = 0` when
  `A_s(τ λ) < 0`.
* `Papers.arxiv_2106_09339.exists_negative_excursion_sktaurock`: counterexample showing raw
  un-clamped Poisson increments exit `[0, X^T]` with positive probability.

## Source correspondence

* Section 4, Theorem 4.3 (``, ``, ``,
  ``): `skTauRock_process_mean_recurrence`,
  `skTauRock_process_variance_recurrence`, `skTauRock_process_variance_closed_form`,
  `thm_sktaurock`.
* Section 4, Corollary 4.4: `cor_sktaurock_mean_square_stable`.
* Section 4, Theorem 4.5 (``, ``,
  ``): `thm_post`, `thm_post_pskAlpha`.

## Formalization notes

* Section 4, Theorem 4.3 (``), Corollary 4.4, and Theorem 4.5
  (``) (`arXiv:2106.09339v1`, Section 4):
  1. Unbounded Poisson noise causes raw un-clamped iterates `X_n` to leave `[0, X^T]` with positive
     probability (`exists_negative_excursion_sktaurock`), making raw Poisson propensities negative;
     `thm_sktaurock`, `cor_sktaurock_mean_square_stable`, `thm_post`, and `thm_post_pskAlpha`
     establish the exact convergence limits under the stated moment hypotheses.
  2. In the irreversible case `c₂ = 0` (Corollary 4.4), when `A_s(τ λ) < 0` (e.g., `s = 1`,
     `τ |λ| = 3 / 2 ≤ β(1 / 20) · 1²`), `E[X₀] = 2 > 0` yields `E[X₁] = -1 < 0`, so the linear
     variance relation `Var(Q₁) = c₁ E[X₁] τ = -3 / 2 < 0` (``) is
     impossible (`not_exists_irrev_linear_var_at_neg_stabA`).
-/

public section

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

private lemma bounded_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ n, |a n| ≤ C := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha) 1 zero_lt_one
  let M := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ |a n|
  refine ⟨max M (|L| + 1), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · have hdist : |a n - L| < 1 := by simpa [Real.dist_eq] using hN n hn
    exact le_trans (by linarith [abs_sub_abs_le_abs_sub (a n) L]) (le_max_right _ _)
  · exact le_trans (Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)))
      (le_max_left _ _)

private lemma variance_add_mul_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Q : Ω → ℝ} (α : ℝ) (hX : MemLp X 2 P) (hQ : MemLp Q 2 P)
    (hQ0 : ∫ ω, Q ω ∂P = 0) (hXQ : ∫ ω, X ω * Q ω ∂P = 0) :
    ProbabilityTheory.variance (fun ω ↦ X ω + α * Q ω) P =
      ProbabilityTheory.variance X P + α ^ 2 * ProbabilityTheory.variance Q P := by
  have hcov : cov[X, Q; P] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hX hQ]; simp only [Pi.mul_apply]
    rw [hXQ, hQ0, mul_zero, sub_zero]
  rw [ProbabilityTheory.variance_fun_add hX (hQ.const_mul α),
    ProbabilityTheory.covariance_const_mul_right, hcov, mul_zero, mul_zero, add_zero,
    ProbabilityTheory.variance_const_mul]

private lemma stationaryMean_eq_neg_div_lam {c₁ c₂ : ℝ} (hsum : 0 < c₁ + c₂) (XT : ℝ) :
    stationaryMean c₁ c₂ XT = -(c₂ * XT / reversibleIsomerizationLambda c₁ c₂) := by
  rw [stationaryMean_def, reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
  field_simp [hsum.ne']

private lemma skTauRockStep_isom_lin {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 ≤ ε) (τ x q : ℝ) :
    skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ (fun _ ↦ x) (fun _ ↦ q) 0 =
      (stationaryMean c₁ c₂ XT +
        stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT)) +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) * q := by
  have h := skTauRockStep_reversibleIsomerization (XT := XT) hsum.ne' hs hε τ x q
  dsimp only at h; rw [stationaryMean_eq_neg_div_lam hsum]; linarith

/-! ### Section 4: Theorem 4.3, Corollary 4.4, and Theorem 4.5 on reversible isomerization -/

/-- Square-integrability of iterates `X_n` generated by `skTauRockStep` on
`reversibleIsomerizationNetwork` from `L²` initial data and `L²` noise increments
(Section 4, ``). -/
theorem skTauRock_process_memLp_two {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ} (hε : 0 ≤ ε)
    (hsum : c₁ + c₂ ≠ 0) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (n : ℕ) : MemLp (X n) 2 P := by
  induction n with
  | zero => exact hX0
  | succ k ih =>
    let lam := reversibleIsomerizationLambda c₁ c₂; let z := τ * lam
    have heq : X (k + 1) = fun ω ↦
        stabA s ε z * X k ω + stabB s ε z * Q k ω + (stabA s ε z - 1) * (c₂ * XT / lam) := by
      funext ω
      have hred := skTauRockStep_reversibleIsomerization (XT := XT) hsum hs hε τ (X k ω) (Q k ω)
      dsimp only at hred; rw [hstep k ω]; linarith
    rw [heq]; exact ((ih.const_mul _).add ((hQ_mem k).const_mul _)).add (memLp_const _)

/-- Exact expectation recurrence (Section 4, ``) for centered noise increments:
`E[X_{n+1}] - E[X_∞] = A_s(τ λ) (E[X_n] - E[X_∞])`. -/
theorem skTauRock_process_mean_recurrence {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ} (hε : 0 ≤ ε)
    (hsum : 0 < c₁ + c₂) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0) (n : ℕ) :
    ∫ ω, X (n + 1) ω ∂P - stationaryMean c₁ c₂ XT =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
        (∫ ω, X n ω ∂P - stationaryMean c₁ c₂ XT) := by
  have hXn := skTauRock_process_memLp_two hs hε hsum.ne' hX0 hstep hQ_mem n
  let z := τ * reversibleIsomerizationLambda c₁ c₂
  have heq : X (n + 1) = fun ω ↦ stabA s ε z * X n ω + stabB s ε z * Q n ω +
      (1 - stabA s ε z) * stationaryMean c₁ c₂ XT := by
    funext ω; rw [hstep n ω, skTauRockStep_isom_lin hsum hs hε τ (X n ω) (Q n ω)]; ring
  have hint1 : Integrable (fun ω ↦ stabA s ε z * X n ω + stabB s ε z * Q n ω) P :=
    ((hXn.integrable one_le_two).const_mul _).add (((hQ_mem n).integrable one_le_two).const_mul _)
  rw [heq, integral_add hint1 (integrable_const _),
    integral_add ((hXn.integrable one_le_two).const_mul _)
      (((hQ_mem n).integrable one_le_two).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    hQ_zero n, mul_zero, add_zero]; ring

/-- Exact variance recurrence (`Var(X_{n+1}) = A_s(z)^2 Var(X_n) + B_s(z)^2 Var(Q_n)`,
Section 4, ``). -/
theorem skTauRock_process_variance_recurrence {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ}
    (hε : 0 ≤ ε) (hsum : 0 < c₁ + c₂) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0) (n : ℕ) :
    ProbabilityTheory.variance (X (n + 1)) P =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ProbabilityTheory.variance (X n) P +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ProbabilityTheory.variance (Q n) P := by
  have hXn := skTauRock_process_memLp_two hs hε hsum.ne' hX0 hstep hQ_mem n
  let a := stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  let b := stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  have heq : X (n + 1) = fun ω ↦ (a * X n ω + b * Q n ω) + (1 - a) * stationaryMean c₁ c₂ XT := by
    funext ω; dsimp only [a, b]
    rw [hstep n ω, skTauRockStep_isom_lin hsum hs hε τ (X n ω) (Q n ω)]; ring
  have hcov : cov[X n, Q n; P] = 0 := by
    rw [ProbabilityTheory.covariance_eq_sub hXn (hQ_mem n)]; simp only [Pi.mul_apply]
    rw [hQ_orth n, hQ_zero n, mul_zero, sub_zero]
  rw [heq, ProbabilityTheory.variance_add_const (X := fun ω ↦ a * X n ω + b * Q n ω)
      ((hXn.const_mul a).add ((hQ_mem n).const_mul b)).aestronglyMeasurable,
    ProbabilityTheory.variance_fun_add (hXn.const_mul a) ((hQ_mem n).const_mul b),
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_const_mul,
    ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
    hcov, mul_zero, mul_zero, mul_zero, add_zero]

/-- Exact closed-form variance formula (Section 4, ``) when
`A_s(z) ≠ ±1`. -/
theorem skTauRock_process_variance_closed_form {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ}
    (hε : 0 ≤ ε) (hsum : 0 < c₁ + c₂)
    (hA1 : stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ≠ 1)
    (hAm1 : stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ≠ -1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X Q : ℕ → Ω → ℝ}
    (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0)
    (hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ) (n : ℕ) :
    let lam := reversibleIsomerizationLambda c₁ c₂; let z := τ * lam
    let A := stabA s ε z; let B := stabB s ε z
    ProbabilityTheory.variance (X (n + 1)) P =
      A ^ (2 * (n + 1)) * ProbabilityTheory.variance (X 0) P +
        (c₁ - c₂) * τ * (∫ ω, X 0 ω ∂P - stationaryMean c₁ c₂ XT) * B ^ 2 * A ^ n *
          (1 - A ^ (n + 1)) / (1 - A) +
        (-2 * z * stationaryVariance c₁ c₂ XT) * B ^ 2 * (1 - A ^ (2 * (n + 1))) / (1 - A ^ 2) := by
  dsimp only
  have hm := skTauRock_process_mean_recurrence hs hε hsum hX0 hstep hQ_mem hQ_zero
  have hv := skTauRock_process_variance_recurrence hs hε hsum hX0 hstep hQ_mem hQ_zero hQ_orth
  have hq : ∀ k, ProbabilityTheory.variance (Q k) P =
      ((c₁ - c₂) * τ) * stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ k *
        (∫ ω, X 0 ω ∂P - stationaryMean c₁ c₂ XT) +
        (-2 * (τ * reversibleIsomerizationLambda c₁ c₂) * stationaryVariance c₁ c₂ XT) := fun k ↦ by
    have hmk := m_recurrence_closed_form (m := fun j ↦ ∫ ω, X j ω ∂P)
      (A := stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂)) hm k
    rw [hQ_var k, reversibleIsomerization_noise_variance_decomp hsum, hmk]; ring
  exact v_recurrence_closed_form hA1 hAm1 (v := fun k ↦ ProbabilityTheory.variance (X k) P) hv hq n

/-- Section 4, Theorem 4.3 (``): under `τ ρ ≤ β s²`, `τ > 0`, `ε > 0`, and
`c₁ + c₂ > 0`, for any SK-τ-ROCK process on `reversibleIsomerizationNetwork` whose noise increments
`Q_n` are square-integrable, centered, orthogonal to `X_n`, and satisfy
`Var(Q_n) = c₁ E[X_n] τ + c₂ (XT - E[X_n]) τ`, the mean and variance are absolutely stable and
converge to `E[X_∞]` and `c_s(z) Var(X_∞)`. -/
theorem thm_sktaurock {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hsum : 0 < c₁ + c₂)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0)
    (hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ) :
    IsAbsStableMeanAndVar X P ∧
      Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (stationaryMean c₁ c₂ XT)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop
        (𝓝 (varianceAmpC s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
          stationaryVariance c₁ c₂ XT)) := by
  have hm := skTauRock_process_mean_recurrence hs hε.le hsum hX0 hstep hQ_mem hQ_zero
  have hv := skTauRock_process_variance_recurrence hs hε.le hsum hX0 hstep hQ_mem hQ_zero hQ_orth
  obtain ⟨hm_lim, hv_lim, _⟩ := reversibleIsomerization_scalar_limits hs hε hτ hsum hstab hm hQ_var
    (v := fun n ↦ ProbabilityTheory.variance (X n) P) hv
    (vPost := fun n ↦ ProbabilityTheory.variance (X n) P) (α := 0) (fun n ↦ by simp)
  obtain ⟨C, hC⟩ := bounded_of_tendsto hv_lim
  exact ⟨(isAbsStableMeanAndVar_def _ _).mpr
      ⟨bounded_of_tendsto hm_lim, ⟨C, fun n ↦ (le_abs_self _).trans (hC n)⟩⟩,
    hm_lim, hv_lim⟩

/-- Section 4, Corollary 4.4: in the irreversible case `c₂ = 0`, `c₁ > 0`, under `τ ρ ≤ β s²`,
`τ > 0`, and `ε > 0`, the SK-τ-ROCK scheme is mean-square stable (`E[X_n] → 0` and
`Var(X_n) → 0`). -/
theorem cor_sktaurock_mean_square_stable {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ XT : ℝ} (hε : 0 < ε)
    (hτ : 0 < τ) (hc₁ : 0 < c₁)
    (hstab : τ * |reversibleIsomerizationLambda c₁ 0| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ 0 XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0)
    (hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P = c₁ * (∫ ω, X n ω ∂P) * τ) :
    IsMeanSquareStable X P := by
  have hQ_var' : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + 0 * (XT - ∫ ω, X n ω ∂P) * τ := fun n ↦ by rw [hQ_var n]; ring
  have hthm := thm_sktaurock hs hε hτ (by linarith) hstab hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var'
  rw [stationaryMean_c2_zero, stationaryVariance_c2_zero, mul_zero] at hthm
  exact (isMeanSquareStable_def X P).mpr ⟨hthm.2.1, hthm.2.2⟩

/-- Section 4, Theorem 4.5 (``): for a general postprocessing parameter `α : ℝ`,
under `τ ρ ≤ β s²`, `τ > 0`, `ε > 0`, and `c₁ + c₂ > 0`, `X̄_n = X_n + α Q_n` has absolutely stable
mean and variance and satisfies `E[X̄_n] → E[X_∞]` and `Var(X̄_n) → c̄_s(z) Var(X_∞)`. -/
theorem thm_post {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ} (α : ℝ) (hε : 0 < ε) (hτ : 0 < τ)
    (hsum : 0 < c₁ + c₂)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0)
    (hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ) :
    let XBar : ℕ → Ω → ℝ := fun n ω ↦ X n ω + α * Q n ω
    IsAbsStableMeanAndVar XBar P ∧
      Tendsto (fun n ↦ ∫ ω, XBar n ω ∂P) atTop (𝓝 (stationaryMean c₁ c₂ XT)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (XBar n) P) atTop
        (𝓝 (postVarianceAmpCBar s ε α (τ * reversibleIsomerizationLambda c₁ c₂) *
          stationaryVariance c₁ c₂ XT)) := by
  dsimp only; set XBar : ℕ → Ω → ℝ := fun n ω ↦ X n ω + α * Q n ω
  have hXn := skTauRock_process_memLp_two hs hε.le hsum.ne' hX0 hstep hQ_mem
  have hm := skTauRock_process_mean_recurrence hs hε.le hsum hX0 hstep hQ_mem hQ_zero
  have hv := skTauRock_process_variance_recurrence hs hε.le hsum hX0 hstep hQ_mem hQ_zero hQ_orth
  have hpost_var : ∀ n, ProbabilityTheory.variance (XBar n) P =
      ProbabilityTheory.variance (X n) P + α ^ 2 * ProbabilityTheory.variance (Q n) P := fun n ↦
    variance_add_mul_orth α (hXn n) (hQ_mem n) (hQ_zero n) (hQ_orth n)
  obtain ⟨hm_lim, _, hp_lim⟩ :=
    reversibleIsomerization_scalar_limits hs hε hτ hsum hstab hm hQ_var hv hpost_var
  have hmean_eq : ∀ n, ∫ ω, XBar n ω ∂P = ∫ ω, X n ω ∂P := fun n ↦ by
    simp only [XBar]
    rw [integral_add ((hXn n).integrable one_le_two)
        (((hQ_mem n).integrable one_le_two).const_mul α),
      integral_const_mul, hQ_zero n, mul_zero, add_zero]
  have hp_mean := hm_lim.congr fun n ↦ (hmean_eq n).symm
  obtain ⟨C, hC⟩ := bounded_of_tendsto hp_lim
  exact ⟨(isAbsStableMeanAndVar_def _ _).mpr
      ⟨bounded_of_tendsto hp_mean, ⟨C, fun n ↦ (le_abs_self _).trans (hC n)⟩⟩,
    hp_mean, hp_lim⟩

/-- Specialization of Section 4, Theorem 4.5 (``) to `pskScalarPostprocess s ε`
with `α = pskAlpha s ε`. -/
theorem thm_post_pskAlpha {s : ℕ} (hs : 1 ≤ s) {ε τ c₁ c₂ XT : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hsum : 0 < c₁ + c₂)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0)
    (hQ_orth : ∀ n, ∫ ω, X n ω * Q n ω ∂P = 0)
    (hQ_var : ∀ n, ProbabilityTheory.variance (Q n) P =
      c₁ * (∫ ω, X n ω ∂P) * τ + c₂ * (XT - ∫ ω, X n ω ∂P) * τ) :
    let XBar : ℕ → Ω → ℝ := fun n ω ↦ pskScalarPostprocess s ε (X n ω) (Q n ω)
    IsAbsStableMeanAndVar XBar P ∧
      Tendsto (fun n ↦ ∫ ω, XBar n ω ∂P) atTop (𝓝 (stationaryMean c₁ c₂ XT)) ∧
      Tendsto (fun n ↦ ProbabilityTheory.variance (XBar n) P) atTop
        (𝓝 (postVarianceAmpCBar s ε (pskAlpha s ε) (τ * reversibleIsomerizationLambda c₁ c₂) *
          stationaryVariance c₁ c₂ XT)) := by
  dsimp only; simp_rw [pskScalarPostprocess_def]
  exact thm_post hs (pskAlpha s ε) hε hτ hsum hstab hX0 hstep hQ_mem hQ_zero hQ_orth hQ_var

/-! ### Counterexamples for irreversible negative-mean variance and unconstrained excursions -/

/-- Algebraic impossibility of the linear variance identity `` in
the irreversible case (`c₂ = 0`) when `A_s(τ λ) < 0`: for `c₁ = 1`, `c₂ = 0`, `XT = 2`,
`s = 1`, `ε = 1 / 20`, `τ = 3 / 2` (satisfying `τ |λ| = 3 / 2 ≤ β(1 / 20) · 1²` and `ε > 0`),
any `L²` SK-τ-ROCK process with `E[X₀] = 2 > 0` and centered noise has `E[X₁] = -1 < 0`, so
`c₁ * E[X₁] * τ = -3 / 2 < 0` cannot equal `Var(Q₁)`. -/
theorem not_exists_irrev_linear_var_at_neg_stabA
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Q : ℕ → Ω → ℝ} (hX0 : MemLp (X 0) 2 P) (hE0 : ∫ ω, X 0 ω ∂P = 2)
    (hstep : ∀ n ω, X (n + 1) ω = skTauRockStep (reversibleIsomerizationNetwork 1 0 2)
      1 (1 / 20) (3 / 2) (fun _ ↦ X n ω) (fun _ ↦ Q n ω) 0)
    (hQ_mem : ∀ n, MemLp (Q n) 2 P) (hQ_zero : ∀ n, ∫ ω, Q n ω ∂P = 0) :
    (3 / 2 : ℝ) * |reversibleIsomerizationLambda 1 0| ≤ rkcBeta (1 / 20) * (1 : ℝ) ^ 2 ∧
      ∫ ω, X 1 ω ∂P = -1 ∧
      ProbabilityTheory.variance (Q 1) P ≠ 1 * (∫ ω, X 1 ω ∂P) * (3 / 2) := by
  have hstab : (3 / 2 : ℝ) * |reversibleIsomerizationLambda 1 0| ≤
      rkcBeta (1 / 20) * (1 : ℝ) ^ 2 := by
    rw [reversibleIsomerizationLambda_def, rkcBeta_def]; norm_num
  have hE1 : ∫ ω, X 1 ω ∂P = -1 := by
    have hm := skTauRock_process_mean_recurrence (by decide : 1 ≤ 1) (by norm_num : (0 : ℝ) ≤
      1 / 20)
      (by norm_num : (0 : ℝ) < 1 + 0) hX0 hstep hQ_mem hQ_zero 0
    have hlam : reversibleIsomerizationLambda 1 0 = -1 := by
      rw [reversibleIsomerizationLambda_def]; norm_num
    rw [stationaryMean_c2_zero, hlam, stabA_def, rkcStabilityPoly_one (by norm_num), hE0] at hm
    linarith
  refine ⟨hstab, hE1, fun hlin ↦ ?_⟩
  have hv := ProbabilityTheory.variance_nonneg (Q 1) P
  linarith

/-- Counterexample for unconstrained Poisson propensities in Section 4, Theorems 4.3 and 4.5
(``, ``): for `c₁ = c₂ = 1`, `XT = 2`, `s = 2`, `ε = 1/20`,
`τ = 1/4` from the valid physical state `x₀ = 2 ∈ [0, 2]`, raw `skTauRockStep` produces `X₁ < 0`
(making `c₁ * X₁ * τ < 0`) with strictly positive probability under `poissonCountsMeasure`. -/
theorem exists_negative_excursion_sktaurock :
    0 < ((reversibleIsomerizationNetwork 1 1 2).poissonCountsMeasure (fun _ ↦ 2) (1 / 4))
      {counts : Fin 2 → ℕ |
        skTauRockStep (reversibleIsomerizationNetwork 1 1 2) 2 (1 / 20) (1 / 4) (fun _ ↦ 2)
          (fun _ ↦ (reversibleIsomerizationNetwork 1 1 2).compensatedNoise (fun _ ↦ 2) (1 / 4)
            counts 0) 0 < 0} := by
  let net := reversibleIsomerizationNetwork 1 1 2
  let μ := net.poissonCountsMeasure (fun _ ↦ 2) (1 / 4)
  let c₀ : Fin 2 → ℕ := ![4, 0]
  have hmem : c₀ ∈ {counts : Fin 2 → ℕ |
      skTauRockStep net 2 (1 / 20) (1 / 4) (fun _ ↦ 2)
        (fun _ ↦ net.compensatedNoise (fun _ ↦ 2) (1 / 4) counts 0) 0 < 0} := by
    rw [Set.mem_ofPred_eq, skTauRockStep_isom_lin (by norm_num : (0 : ℝ) < 1 + 1)
      (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 20)]
    have hm : stationaryMean 1 1 2 = 1 := by
      rw [stationaryMean_def, reversibleIsomerizationLambda_def]; norm_num
    have hz : (1 / 4 : ℝ) * reversibleIsomerizationLambda 1 1 = -1 / 2 := by
      rw [reversibleIsomerizationLambda_def]; norm_num
    have hq : net.compensatedNoise (fun _ ↦ 2) (1 / 4) c₀ 0 = -7 / 2 := by
      rw [reversibleIsomerizationNetwork_compensatedNoise_eq]; simp [c₀]; norm_num
    have hA_lt : stabA 2 (1 / 20) (-1 / 2) < 1 := by
      have hstab : (1 / 4 : ℝ) * |reversibleIsomerizationLambda 1 1| ≤
          rkcBeta (1 / 20) * (2 : ℝ) ^ 2 := by
        rw [reversibleIsomerizationLambda_def, rkcBeta_def]; norm_num
      have habs := abs_stabA_lt_one_of_tau_rho_le (by decide : 1 ≤ 2)
        (by norm_num : (0 : ℝ) < 1 / 20)
        (by norm_num : (0 : ℝ) < 1 + 1) (by norm_num : (0 : ℝ) < 1 / 4) hstab
      rw [hz] at habs; exact (abs_lt.mp habs).2
    have hB_gt : 2 / 3 < stabB 2 (1 / 20) (-1 / 2) := by
      rw [stabB_def, show (((2 - 1 : ℕ) : ℤ)) = 1 from rfl, Polynomial.Chebyshev.U_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      have hω0 : rkcOmegaZero 2 (1 / 20) = 81 / 80 := by rw [rkcOmegaZero_def]; norm_num
      have hω1_le : rkcOmegaOne 2 (1 / 20) ≤ 1 / 3 := by
        rw [rkcOmegaOne_def, Polynomial.Chebyshev.T_derivative_eq_U,
          show (((2 : ℕ) : ℤ) - 1) = 1 from rfl,
          Polynomial.Chebyshev.U_one, show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_intCast,
          Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, hω0]
        norm_num
      have hω1_pos : 0 < rkcOmegaOne 2 (1 / 20) := rkcOmegaOne_pos (by decide) (by norm_num)
      rw [hω0]
      have h1 : 5 / 6 < (2 * (81 / 80 + rkcOmegaOne 2 (1 / 20) * (-1 / 2))) /
          (2 * (81 / 80)) := by rw [lt_div_iff₀ (by norm_num)]; linarith
      have h2 : 5 / 6 < 1 + rkcOmegaOne 2 (1 / 20) / (2 * (81 / 80)) * (-1 / 2) := by
        have hdiv : rkcOmegaOne 2 (1 / 20) / (2 * (81 / 80)) < 1 / 6 := by
          rw [div_lt_iff₀ (by norm_num)]; linarith
        linarith
      nlinarith
    rw [hm, hz, hq]; nlinarith
  have hsing_pos : 0 < μ {c₀} := by
    have hpi : {c₀} = Set.univ.pi fun j : Fin 2 ↦ ({c₀ j} : Set ℕ) := by
      ext c; simp only [Set.mem_singleton_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
      exact ⟨fun h j ↦ by rw [h], fun h ↦ funext h⟩
    rw [hpi, show μ = Measure.pi fun j : Fin 2 ↦
        ProbabilityTheory.poissonMeasure (Real.toNNReal (net.propensity j (fun _ ↦ 2) * (1 / 4)))
      from ChemicalReactionNetwork.poissonCountsMeasure_def _ _ _,
      Measure.pi_pi, Fin.prod_univ_two]
    have hp0 : ProbabilityTheory.poissonMeasure
        (Real.toNNReal (net.propensity 0 (fun _ ↦ 2) * (1 / 4))) {c₀ 0} ≠ 0 := by
      rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
      left; intro h0
      have hval := congr_arg (NNReal.toReal) h0
      simp [net, Real.coe_toNNReal'] at hval
    have hp1 : ProbabilityTheory.poissonMeasure
        (Real.toNNReal (net.propensity 1 (fun _ ↦ 2) * (1 / 4))) {c₀ 1} ≠ 0 := by
      rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]; right; rfl
    exact ENNReal.mul_pos hp0 hp1
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hsing_pos.ne')
    (measure_mono (Set.singleton_subset_iff.mpr hmem))

end Papers.arxiv_2106_09339
