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
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Moments.Variance

/-!
# Stochastic Markov chain analysis of SK-tau-ROCK

Discrete-time stochastic Markov kernel and path-law construction for SK-τ-ROCK on the reversible
isomerization system (Section 4, ``) of `arXiv:2106.09339v1`: Definition 4.1
stability equivalences, clamped Poisson kernel `isomPoissonKernel`, chain `skTauRockIsomChain`,
unconditional mean convergence and absolute stability, the clamped-rate variance recurrence
(`skTauRockIsomChain_variance_step`), exact step-1 variance under initial `[0, XT]` support
(`skTauRockIsomChain_variance_step_one`), and positive step-1 exit probability
(`not_ae_mem_Icc_step_one_of_pos`) (Theorem 4.3, ``).

## Formalization notes

* Theorem 4.3 (``), Corollary 4.4, and Theorem 4.5 (``,
  `arXiv:2106.09339v1`, Section 4): raw un-clamped Poisson iterates can leave `[0, X^T]` with
  positive probability; under nonnegative rate clamping (`skTauRockIsomChain`), mean convergence
  (`skTauRockIsomChain_tendsto_mean`), unconditional `IsAbsStableMeanAndVar`
  (`skTauRockIsomChain_isAbsStableMeanAndVar`), and the clamped-rate variance recurrence
  (`skTauRockIsomChain_variance_step`) hold unconditionally on `skTauRockIsomChain`, while no
  nontrivial reversible chain keeps `ω 1 ∈ [0, XT]` almost surely
  (`not_ae_mem_Icc_step_one_of_pos`).
-/

public section

open Filter MeasureTheory NumericalAnalysis ProbabilityTheory
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2106_09339

/-! ### Definition 4.1 properties and sequence boundedness helper -/

/-- Boundedness of `Var(X_n)` equals boundedness of `|Var(X_n)|` (Definition 4.1). -/
theorem isAbsStableMeanAndVar_iff {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsAbsStableMeanAndVar X P ↔ (∃ C : ℝ, ∀ n, |∫ ω, X n ω ∂P| ≤ C) ∧
      (∃ C : ℝ, ∀ n, |ProbabilityTheory.variance (X n) P| ≤ C) := by
  simp only [isAbsStableMeanAndVar_def, abs_of_nonneg (ProbabilityTheory.variance_nonneg _ _)]

/-- Mean-square stability of an `L²` sequence (Definition 4.1) is equivalent to
`∫ X_n^2 dP → 0`. -/
theorem isMeanSquareStable_iff_tendsto_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ n, MemLp (X n) 2 P) :
    IsMeanSquareStable X P ↔ Tendsto (fun n ↦ ∫ ω, X n ω ^ 2 ∂P) atTop (𝓝 0) := by
  have heq : ∀ n, ∫ ω, X n ω ^ 2 ∂P = ProbabilityTheory.variance (X n) P + (∫ ω, X n ω ∂P) ^ 2 :=
    fun n ↦ by
      have hv := ProbabilityTheory.variance_eq_sub (hX n); simp only [Pi.pow_apply] at hv; linarith
  rw [isMeanSquareStable_def]
  refine ⟨fun ⟨hm, hv⟩ ↦ by simpa using (hv.add (hm.pow 2)).congr fun n ↦ (heq n).symm,
    fun hsq ↦ ?_⟩
  have hvar : Tendsto (fun n ↦ ProbabilityTheory.variance (X n) P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq
      (fun _ ↦ ProbabilityTheory.variance_nonneg _ _)
      fun n ↦ ProbabilityTheory.variance_le_expectation_sq (hX n).aestronglyMeasurable
  have hm2 : Tendsto (fun n ↦ (∫ ω, X n ω ∂P) ^ 2) atTop (𝓝 0) := by
    simpa [sub_zero] using (hsq.sub hvar).congr fun n ↦ by linarith [heq n]
  refine ⟨?_, hvar⟩; rw [tendsto_zero_iff_norm_tendsto_zero]
  have habs : Tendsto (fun n ↦ |(∫ ω, X n ω ∂P)| ^ 2) atTop (𝓝 0) := by simpa [sq_abs] using hm2
  simpa only [Real.sqrt_sq (abs_nonneg _), Real.sqrt_zero, Real.norm_eq_abs] using habs.sqrt

/-- A convergent real sequence is uniformly bounded in absolute value. -/
theorem bounded_of_tendsto {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ∃ C : ℝ, ∀ n, |a n| ≤ C := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha) 1 zero_lt_one
  let M := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ fun n ↦ |a n|
  refine ⟨max M (|L| + 1), fun n ↦ ?_⟩
  rcases le_or_gt N n with hn | hn
  · have hdist : |a n - L| < 1 := by simpa [Real.dist_eq] using hN n hn
    exact le_trans (by linarith [abs_sub_abs_le_abs_sub (a n) L]) (le_max_right _ _)
  · exact le_trans (Finset.le_sup' (fun k ↦ |a k|) (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn)))
      (le_max_left _ _)

/-- Mean-square stability implies absolute stability of mean and variance (Definition 4.1). -/
theorem IsMeanSquareStable.isAbsStableMeanAndVar {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsMeanSquareStable X P) : IsAbsStableMeanAndVar X P := by
  rw [isMeanSquareStable_def] at h; obtain ⟨C, hC⟩ := bounded_of_tendsto h.2
  exact (isAbsStableMeanAndVar_def X P).mpr
    ⟨bounded_of_tendsto h.1, ⟨C, fun n ↦ (le_abs_self _).trans (hC n)⟩⟩

/-! ### Shared Poisson product, orthogonality, and clamped-rate helpers -/

private lemma pi_poisson_eval_moments (r : Fin 2 → ℝ≥0) (j : Fin 2) :
    let μ := Measure.pi fun k ↦ ProbabilityTheory.poissonMeasure (r k)
    MemLp (fun c : Fin 2 → ℕ ↦ (c j : ℝ)) 2 μ ∧ ∫ c, (c j : ℝ) ∂μ = r j ∧
      ProbabilityTheory.variance (fun c : Fin 2 → ℕ ↦ (c j : ℝ)) μ = r j := by
  intro μ; have hcast := TauCeti.Probability.memLp_id_map_cast_poissonMeasure (r j) 2
  have hnat : MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (ProbabilityTheory.poissonMeasure (r j)) := by
    simpa [Function.comp_def] using (memLp_map_measure_iff hcast.aestronglyMeasurable
      (Measurable.of_discrete.aemeasurable)).1 hcast
  have hmp :=
    MeasureTheory.measurePreserving_eval (fun k ↦ ProbabilityTheory.poissonMeasure (r k)) j
  have hlaw : HasLaw (fun c : Fin 2 → ℕ ↦ (c j : ℝ))
      ((ProbabilityTheory.poissonMeasure (r j)).map (Nat.cast : ℕ → ℝ)) μ := by
    have hc : HasLaw (Nat.cast : ℕ → ℝ) ((ProbabilityTheory.poissonMeasure (r j)).map
        (Nat.cast : ℕ → ℝ)) (ProbabilityTheory.poissonMeasure (r j)) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    simpa [Function.comp_def] using hc.comp hmp.hasLaw
  exact ⟨hnat.comp_measurePreserving hmp,
    by rw [hlaw.integral_eq, TauCeti.Probability.integral_id_map_cast_poissonMeasure],
    by rw [hlaw.variance_eq, TauCeti.Probability.variance_id_map_cast_poissonMeasure]⟩

/-- Variance decomposition `Var(X + α Q) = Var(X) + α² Var(Q)` for centered `Q` orthogonal to
`X`. -/
theorem variance_add_mul_orth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

/-- Affine-in-state, linear-in-noise form of `skTauRockStep` on
`reversibleIsomerizationNetwork`. -/
theorem skTauRockStep_isom_lin {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 ≤ ε) (τ x q : ℝ) :
    skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ (fun _ ↦ x) (fun _ ↦ q) 0 =
      (stationaryMean c₁ c₂ XT +
        stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT)) +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) * q := by
  have h := skTauRockStep_reversibleIsomerization (XT := XT) hsum.ne' hs hε τ x q
  have hm : stationaryMean c₁ c₂ XT = -(c₂ * XT / reversibleIsomerizationLambda c₁ c₂) := by
    rw [stationaryMean_def, reversibleIsomerizationLambda_def, abs_neg, abs_of_pos hsum]
    field_simp [hsum.ne']
  dsimp only at h; rw [hm]; linarith

private lemma integral_affine_eq {μ : Measure ℝ} [IsProbabilityMeasure μ] (mInf a : ℝ)
    (hint : Integrable (fun x : ℝ ↦ x) μ) :
    ∫ x, (mInf + a * (x - mInf)) ∂μ = mInf + a * (∫ x, x ∂μ - mInf) := by
  have hm : Integrable (fun x : ℝ ↦ a * (x - mInf)) μ :=
    (hint.sub (integrable_const mInf)).const_mul a
  rw [integral_add (integrable_const mInf) hm, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sub hint (integrable_const mInf), integral_const, probReal_univ,
    one_smul]

private lemma integral_affine_sq_sub {μ : Measure ℝ} [IsProbabilityMeasure μ] (mInf a : ℝ)
    (hμ : MemLp id 2 μ) :
    ∫ x, (mInf + a * (x - mInf)) ^ 2 ∂μ - (mInf + a * (∫ x, x ∂μ - mInf)) ^ 2 =
      a ^ 2 * ProbabilityTheory.variance id μ := by
  have hmem : MemLp (fun x : ℝ ↦ mInf + a * (x - mInf)) 2 μ :=
    (memLp_const mInf).add ((hμ.sub (memLp_const mInf)).const_mul a)
  have hvar : ProbabilityTheory.variance (fun x : ℝ ↦ mInf + a * (x - mInf)) μ =
      a ^ 2 * ProbabilityTheory.variance id μ := by
    rw [show (fun x : ℝ ↦ mInf + a * (x - mInf)) = fun x ↦ (1 - a) * mInf + a * x by
          funext x; ring, ProbabilityTheory.variance_const_add (X := fun x : ℝ ↦ a * x)
        (hμ.const_mul a).aestronglyMeasurable,
      ProbabilityTheory.variance_const_mul (X := fun x : ℝ ↦ x)]; rfl
  have hv := ProbabilityTheory.variance_eq_sub hmem; simp only [Pi.pow_apply] at hv
  rw [hvar, integral_affine_eq mInf a (hμ.integrable one_le_two)] at hv; exact hv.symm

private lemma clampedRates_le_abs (c₁ c₂ XT τ x : ℝ) :
    max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 ≤
      (|c₁ * τ| + |c₂ * τ|) * |x| + |c₂ * XT * τ| := by
  have h1 : max (c₁ * x * τ) 0 ≤ |c₁ * τ| * |x| :=
    (max_le (le_abs_self _) (abs_nonneg _)).trans_eq (by simp only [abs_mul]; ring)
  have h2 : max (c₂ * (XT - x) * τ) 0 ≤ |c₂ * τ| * |x| + |c₂ * XT * τ| := by
    calc max (c₂ * (XT - x) * τ) 0 ≤ |c₂ * (XT - x) * τ| := max_le (le_abs_self _) (abs_nonneg _)
      _ = |c₂ * XT * τ - c₂ * τ * x| := by congr 1; ring
      _ ≤ |c₂ * XT * τ| + |c₂ * τ * x| := abs_sub _ _
      _ = |c₂ * τ| * |x| + |c₂ * XT * τ| := by simp only [abs_mul]; ring
  linarith

/-- Measurability of the sum of clamped forward and reverse isomerization rates. -/
theorem measurable_clampedRates (c₁ c₂ XT τ : ℝ) :
    Measurable fun x : ℝ ↦ max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 :=
  (((measurable_const.mul measurable_id).mul measurable_const).max measurable_const).add
    (((measurable_const.mul (measurable_const.sub measurable_id)).mul measurable_const).max
      measurable_const)

/-- Integrability of the clamped isomerization rate sum for any integrable random variable. -/
theorem integrable_clampedRates {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (c₁ c₂ XT τ : ℝ) {f : α → ℝ} (hf : Integrable f μ) :
    Integrable (fun a ↦ max (c₁ * f a * τ) 0 + max (c₂ * (XT - f a) * τ) 0) μ :=
  Integrable.mono' (((hf.abs).const_mul (|c₁ * τ| + |c₂ * τ|)).add (integrable_const _))
    ((measurable_clampedRates c₁ c₂ XT τ).comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      exact clampedRates_le_abs c₁ c₂ XT τ (f a))

/-- Expectation upper bound for the clamped isomerization rate sum in terms of mean and
variance. -/
theorem integral_clampedRates_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (c₁ c₂ XT τ : ℝ) {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, (max (c₁ * X ω * τ) 0 + max (c₂ * (XT - X ω) * τ) 0) ∂P ≤
      (|c₁ * τ| + |c₂ * τ|) * (Real.sqrt (ProbabilityTheory.variance X P) + |∫ ω, X ω ∂P|) +
        |c₂ * XT * τ| := by
  have hint_x := hX.integrable one_le_two
  have hint_rhs : Integrable (fun ω ↦ (|c₁ * τ| + |c₂ * τ|) * |X ω| + |c₂ * XT * τ|) P :=
    (hint_x.abs.const_mul _).add (integrable_const _)
  have h1 := integral_mono (integrable_clampedRates c₁ c₂ XT τ hint_x) hint_rhs
    fun ω ↦ clampedRates_le_abs c₁ c₂ XT τ (X ω)
  have h2 : ∫ ω, ((|c₁ * τ| + |c₂ * τ|) * |X ω| + |c₂ * XT * τ|) ∂P =
      (|c₁ * τ| + |c₂ * τ|) * (∫ ω, |X ω| ∂P) + |c₂ * XT * τ| := by
    rw [integral_add (hint_x.abs.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hcs : ∫ ω, |X ω| ∂P ≤ Real.sqrt (∫ ω, |X ω| ^ 2 ∂P) := by
    simpa only [Pi.abs_apply, Pi.pow_apply, Real.norm_eq_abs] using
      MeasureTheory.integral_le_sqrt_integral_sq hX.abs
  have hsq : ∫ ω, |X ω| ^ 2 ∂P = ProbabilityTheory.variance X P + (∫ ω, X ω ∂P) ^ 2 := by
    simp_rw [sq_abs]
    have hv := ProbabilityTheory.variance_eq_sub hX; simp only [Pi.pow_apply] at hv; linarith
  have hsqrt_le : Real.sqrt (ProbabilityTheory.variance X P + (∫ ω, X ω ∂P) ^ 2) ≤
      Real.sqrt (ProbabilityTheory.variance X P) + |∫ ω, X ω ∂P| := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [add_sq, Real.sq_sqrt (ProbabilityTheory.variance_nonneg _ _), sq_abs]
    nlinarith [Real.sqrt_nonneg (ProbabilityTheory.variance X P), abs_nonneg (∫ ω, X ω ∂P)]
  rw [h2] at h1; exact h1.trans (by gcongr; exact hcs.trans (by rw [hsq]; exact hsqrt_le))

private lemma mul_sqrt_le_half_add (u K s : ℝ) (hu : 0 ≤ u) (hs : 0 < s) :
    K * Real.sqrt u ≤ s * u + K ^ 2 / (4 * s) := by
  have hsq : 0 ≤ (Real.sqrt u * Real.sqrt s - K / (2 * Real.sqrt s)) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt u * Real.sqrt s - K / (2 * Real.sqrt s)) ^ 2 =
      s * u - K * Real.sqrt u + K ^ 2 / (4 * s) := by
    rw [sub_sq, mul_pow, div_pow, mul_pow]; simp_rw [Real.sq_sqrt hu, Real.sq_sqrt hs.le]
    field_simp [(Real.sqrt_pos.mpr hs).ne', hs.ne']; ring
  linarith

private lemma isAbsStable_of_var_sqrt_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {mInf a : ℝ} (b c₁ c₂ XT τ : ℝ) (ha : |a| < 1)
    (hmean : Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 mInf))
    (hbound : ∀ (n : ℕ) (M0 : ℝ), |∫ ω, X n ω ∂P| ≤ M0 →
      ProbabilityTheory.variance (X (n + 1)) P ≤ a ^ 2 * ProbabilityTheory.variance (X n) P +
        b ^ 2 * ((|c₁ * τ| + |c₂ * τ|) *
          (Real.sqrt (ProbabilityTheory.variance (X n) P) + M0) + |c₂ * XT * τ|)) :
    IsAbsStableMeanAndVar X P := by
  obtain ⟨M0, hM0⟩ := bounded_of_tendsto hmean
  have ha2_lt : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  let K₁ := b ^ 2 * (|c₁ * τ| + |c₂ * τ|)
  let K₂ := b ^ 2 * ((|c₁ * τ| + |c₂ * τ|) * M0 + |c₂ * XT * τ|)
  let r := (1 + a ^ 2) / 2; let s := (1 - a ^ 2) / 2; let C' := K₁ ^ 2 / (4 * s) + K₂
  have hlin : ∀ n, ProbabilityTheory.variance (X (n + 1)) P ≤
      r * ProbabilityTheory.variance (X n) P + C' := fun n ↦ by
    have h1 := hbound n M0 (hM0 n)
    have hsq := mul_sqrt_le_half_add (ProbabilityTheory.variance (X n) P) K₁ s
      (ProbabilityTheory.variance_nonneg _ _) (by dsimp only [s]; linarith)
    have hr_eq : r * ProbabilityTheory.variance (X n) P =
        a ^ 2 * ProbabilityTheory.variance (X n) P + s * ProbabilityTheory.variance (X n) P := by
      dsimp only [r, s]; ring
    dsimp only [C', K₁, K₂] at *; linarith
  refine (isAbsStableMeanAndVar_def _ _).mpr ⟨⟨M0, hM0⟩,
    ⟨max (ProbabilityTheory.variance (X 0) P) (C' / (1 - r)), fun n ↦ ?_⟩⟩
  induction n with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hr0 : 0 ≤ r := by dsimp only [r]; positivity
    have h1mr : 0 < 1 - r := by dsimp only [r]; linarith
    have h2 : C' ≤ (1 - r) * max (ProbabilityTheory.variance (X 0) P) (C' / (1 - r)) := by
      linarith [(div_le_iff₀ h1mr).mp (le_max_right (ProbabilityTheory.variance (X 0) P)
        (C' / (1 - r)))]
    linarith [hlin k, mul_le_mul_of_nonneg_left ih hr0]

/-! ### Clamped Poisson kernel and genuine Markov chain for SK-tau-ROCK -/

/-- Nonnegative-propensity reversible isomerization network. -/
def clampedReversibleIsomerizationNetwork (c₁ c₂ XT : ℝ) : ChemicalReactionNetwork 1 2 where
  propensity := ![fun x ↦ max (c₁ * x 0) 0, fun x ↦ max (c₂ * (XT - x 0)) 0]
  stoich := ![fun _ ↦ -1, fun _ ↦ 1]
theorem clampedReversibleIsomerizationNetwork_def (c₁ c₂ XT : ℝ) :
    clampedReversibleIsomerizationNetwork c₁ c₂ XT =
      { propensity := ![fun x ↦ max (c₁ * x 0) 0, fun x ↦ max (c₂ * (XT - x 0)) 0]
        stoich := ![fun _ ↦ -1, fun _ ↦ 1] } := by rfl
@[simp, grind =]
theorem clampedReversibleIsomerizationNetwork_propensity_zero (c₁ c₂ XT : ℝ) (x : Fin 1 → ℝ) :
    (clampedReversibleIsomerizationNetwork c₁ c₂ XT).propensity 0 x = max (c₁ * x 0) 0 := by rfl
@[simp, grind =]
theorem clampedReversibleIsomerizationNetwork_propensity_one (c₁ c₂ XT : ℝ) (x : Fin 1 → ℝ) :
    (clampedReversibleIsomerizationNetwork c₁ c₂ XT).propensity 1 x =
      max (c₂ * (XT - x 0)) 0 := by rfl

/-- Centered discrete Poisson noise using nonnegative clamped rates. -/
def isomClampedNoise (c₁ c₂ XT τ x : ℝ) (counts : Fin 2 → ℕ) : ℝ :=
  ((counts 1 : ℝ) - max (c₂ * (XT - x) * τ) 0) - ((counts 0 : ℝ) - max (c₁ * x * τ) 0)
theorem isomClampedNoise_def (c₁ c₂ XT τ x : ℝ) (counts : Fin 2 → ℕ) :
    isomClampedNoise c₁ c₂ XT τ x counts =
      ((counts 1 : ℝ) - max (c₂ * (XT - x) * τ) 0) -
        ((counts 0 : ℝ) - max (c₁ * x * τ) 0) := by rfl

/-- On nonnegative-propensity states, `isomClampedNoise` agrees with `compensatedNoise`. -/
theorem isomClampedNoise_eq_compensatedNoise {c₁ c₂ XT τ x : ℝ} (h₁ : 0 ≤ c₁ * x * τ)
    (h₂ : 0 ≤ c₂ * (XT - x) * τ) (counts : Fin 2 → ℕ) :
    isomClampedNoise c₁ c₂ XT τ x counts =
      (reversibleIsomerizationNetwork c₁ c₂ XT).compensatedNoise (fun _ ↦ x) τ counts 0 := by
  rw [isomClampedNoise_def, reversibleIsomerizationNetwork_compensatedNoise_eq,
    max_eq_left h₁, max_eq_left h₂]

private noncomputable def isomRates (c₁ c₂ XT τ x : ℝ) : Fin 2 → ℝ≥0 :=
  fun j ↦ Real.toNNReal ((reversibleIsomerizationNetwork c₁ c₂ XT).propensity j (fun _ ↦ x) * τ)

/-- Markov kernel assigning to `x : ℝ` the independent two-reaction Poisson count distribution. -/
noncomputable def isomPoissonKernel (c₁ c₂ XT τ : ℝ) : Kernel ℝ (Fin 2 → ℕ) where
  toFun x := (reversibleIsomerizationNetwork c₁ c₂ XT).poissonCountsMeasure (fun _ ↦ x) τ
  measurable' := by
    rw [show (fun x : ℝ ↦ (reversibleIsomerizationNetwork c₁ c₂ XT).poissonCountsMeasure
        (fun _ ↦ x) τ) = fun x ↦ Measure.pi fun j : Fin 2 ↦
        ProbabilityTheory.poissonMeasure (isomRates c₁ c₂ XT τ x j) from
      funext fun x ↦ ChemicalReactionNetwork.poissonCountsMeasure_def _ _ _]
    refine TauCeti.Probability.measurable_pi_poissonMeasure.comp (measurable_pi_iff.mpr fun j ↦ ?_)
    fin_cases j
    · simp only [isomRates, show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        reversibleIsomerizationNetwork_propensity_zero]
      fun_prop
    · simp only [isomRates, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
        reversibleIsomerizationNetwork_propensity_one]
      fun_prop
@[simp, grind =]
theorem isomPoissonKernel_apply (c₁ c₂ XT τ x : ℝ) :
    isomPoissonKernel c₁ c₂ XT τ x =
      (reversibleIsomerizationNetwork c₁ c₂ XT).poissonCountsMeasure (fun _ ↦ x) τ := by rfl
instance instIsMarkovKernelIsomPoissonKernel (c₁ c₂ XT τ : ℝ) :
    IsMarkovKernel (isomPoissonKernel c₁ c₂ XT τ) :=
  ⟨fun x ↦ by rw [isomPoissonKernel_apply]; infer_instance⟩

private lemma isomClampedNoise_moments (c₁ c₂ XT τ x : ℝ) :
    MemLp (fun counts ↦ isomClampedNoise c₁ c₂ XT τ x counts) 2 (isomPoissonKernel c₁ c₂ XT τ x) ∧
      ∫ counts, isomClampedNoise c₁ c₂ XT τ x counts ∂(isomPoissonKernel c₁ c₂ XT τ x) = 0 ∧
      ProbabilityTheory.variance (fun counts ↦ isomClampedNoise c₁ c₂ XT τ x counts)
          (isomPoissonKernel c₁ c₂ XT τ x) = max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 := by
  rw [show isomPoissonKernel c₁ c₂ XT τ x =
      Measure.pi fun k ↦ ProbabilityTheory.poissonMeasure (isomRates c₁ c₂ XT τ x k) from by
      rw [isomPoissonKernel_apply, ChemicalReactionNetwork.poissonCountsMeasure_def]; rfl]
  let μ := Measure.pi fun k ↦ ProbabilityTheory.poissonMeasure (isomRates c₁ c₂ XT τ x k)
  obtain ⟨hm0, h0, hv0⟩ := pi_poisson_eval_moments (isomRates c₁ c₂ XT τ x) 0
  obtain ⟨hm1, h1, hv1⟩ := pi_poisson_eval_moments (isomRates c₁ c₂ XT τ x) 1
  have hr0 : (isomRates c₁ c₂ XT τ x 0 : ℝ) = max (c₁ * x * τ) 0 := by
    simp [isomRates, Real.coe_toNNReal']
  have hr1 : (isomRates c₁ c₂ XT τ x 1 : ℝ) = max (c₂ * (XT - x) * τ) 0 := by
    simp [isomRates, Real.coe_toNNReal']
  have h0s : MemLp (fun c : Fin 2 → ℕ ↦ (c 0 : ℝ) - max (c₁ * x * τ) 0) 2 μ :=
    hm0.sub (memLp_const _)
  have h1s : MemLp (fun c : Fin 2 → ℕ ↦ (c 1 : ℝ) - max (c₂ * (XT - x) * τ) 0) 2 μ :=
    hm1.sub (memLp_const _)
  refine ⟨by rw [show (fun counts ↦ isomClampedNoise c₁ c₂ XT τ x counts) =
      (fun c : Fin 2 → ℕ ↦ (c 1 : ℝ) - max (c₂ * (XT - x) * τ) 0) -
        (fun c : Fin 2 → ℕ ↦ (c 0 : ℝ) - max (c₁ * x * τ) 0) from
      funext fun c ↦ isomClampedNoise_def c₁ c₂ XT τ x c]; exact h1s.sub h0s, ?_, ?_⟩
  · simp_rw [isomClampedNoise_def]
    rw [integral_sub (h1s.integrable one_le_two) (h0s.integrable one_le_two),
      integral_sub (hm1.integrable one_le_two) (integrable_const _),
      integral_sub (hm0.integrable one_le_two) (integrable_const _),
      integral_const, integral_const, probReal_univ, one_smul, h0, h1, hr0, hr1]; ring
  · let c := max (c₂ * (XT - x) * τ) 0 - max (c₁ * x * τ) 0
    have hm0_neg : MemLp (fun counts : Fin 2 → ℕ ↦ -(counts 0 : ℝ)) 2 μ := hm0.neg
    have hindep : IndepFun (fun counts : Fin 2 → ℕ ↦ (counts 1 : ℝ))
        (fun counts : Fin 2 → ℕ ↦ -(counts 0 : ℝ)) μ :=
      (ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun
        (by decide : (1 : Fin 2) ≠ 0) |>.comp
        (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ))
        (measurable_neg.comp (Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)))
    rw [show (fun counts : Fin 2 → ℕ ↦ isomClampedNoise c₁ c₂ XT τ x counts) =
          fun counts ↦ ((counts 1 : ℝ) - (counts 0 : ℝ)) - c by
          funext counts; simp only [isomClampedNoise_def, c]; ring,
      ProbabilityTheory.variance_sub_const
        (X := fun counts : Fin 2 → ℕ ↦ (counts 1 : ℝ) - (counts 0 : ℝ))
        (hm1.sub hm0).aestronglyMeasurable,
      show (fun counts : Fin 2 → ℕ ↦ (counts 1 : ℝ) - (counts 0 : ℝ)) =
        fun counts ↦ (counts 1 : ℝ) + -(counts 0 : ℝ) from funext fun _ ↦ sub_eq_add_neg _ _,
      hindep.variance_fun_add hm1 hm0_neg, ProbabilityTheory.variance_fun_neg, hv0, hv1, hr0, hr1,
      add_comm]

/-- Square-integrability of `isomClampedNoise` under `isomPoissonKernel`. -/
theorem memLp_isomClampedNoise_isomPoissonKernel (c₁ c₂ XT τ x : ℝ) :
    MemLp (fun counts ↦ isomClampedNoise c₁ c₂ XT τ x counts) 2 (isomPoissonKernel c₁ c₂ XT τ x) :=
  (isomClampedNoise_moments c₁ c₂ XT τ x).1
/-- Expectation of `isomClampedNoise` under `isomPoissonKernel` is always zero. -/
theorem integral_isomClampedNoise_isomPoissonKernel (c₁ c₂ XT τ x : ℝ) :
    ∫ counts, isomClampedNoise c₁ c₂ XT τ x counts ∂(isomPoissonKernel c₁ c₂ XT τ x) = 0 :=
  (isomClampedNoise_moments c₁ c₂ XT τ x).2.1
/-- Variance of `isomClampedNoise` under `isomPoissonKernel`. -/
theorem variance_isomClampedNoise_isomPoissonKernel (c₁ c₂ XT τ x : ℝ) :
    ProbabilityTheory.variance (fun counts ↦ isomClampedNoise c₁ c₂ XT τ x counts)
        (isomPoissonKernel c₁ c₂ XT τ x) = max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 :=
  (isomClampedNoise_moments c₁ c₂ XT τ x).2.2
/-- Second moment of `isomClampedNoise` under `isomPoissonKernel`. -/
theorem integral_sq_isomClampedNoise_isomPoissonKernel (c₁ c₂ XT τ x : ℝ) :
    ∫ counts, isomClampedNoise c₁ c₂ XT τ x counts ^ 2 ∂(isomPoissonKernel c₁ c₂ XT τ x) =
      max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0 := by
  have hv :=
    ProbabilityTheory.variance_eq_sub (memLp_isomClampedNoise_isomPoissonKernel c₁ c₂ XT τ x)
  simp only [Pi.pow_apply] at hv
  rw [integral_isomClampedNoise_isomPoissonKernel, zero_pow two_ne_zero, sub_zero] at hv
  rw [← hv, variance_isomClampedNoise_isomPoissonKernel]

/-- Single-step SK-τ-ROCK update for `reversibleIsomerizationNetwork` driven by
`isomClampedNoise`. -/
noncomputable def skTauRockIsomUpdate (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x : ℝ) (counts : Fin 2 → ℕ) : ℝ :=
  skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ (fun _ ↦ x)
    (fun _ ↦ isomClampedNoise c₁ c₂ XT τ x counts) 0
theorem skTauRockIsomUpdate_def (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x : ℝ) (counts : Fin 2 → ℕ) :
    skTauRockIsomUpdate c₁ c₂ XT s ε τ x counts =
      skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ (fun _ ↦ x)
        (fun _ ↦ isomClampedNoise c₁ c₂ XT τ x counts) 0 := by rfl

private lemma measurable_skTauRockStep_isom (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    Measurable fun p : ℝ × ℝ ↦ skTauRockStep (reversibleIsomerizationNetwork c₁ c₂ XT) s ε τ
      (fun _ ↦ p.1) (fun _ ↦ p.2) 0 := by
  simp_rw [skTauRockStep_reversibleIsomerization_eq_scalar, skTauRockScalarStep_def]
  have hdrift : Measurable (reversibleIsomerizationDrift c₁ c₂ XT) := by
    rw [show reversibleIsomerizationDrift c₁ c₂ XT = fun y ↦ -(c₁ + c₂) * y + c₂ * XT from
      funext fun y ↦ reversibleIsomerizationDrift_def c₁ c₂ XT y]; fun_prop
  suffices ∀ j : ℕ, Measurable fun p : ℝ × ℝ ↦
      skTauRockScalarStages (reversibleIsomerizationDrift c₁ c₂ XT) s ε τ p.1 p.2 j from this s
  intro j; induction j using Nat.twoStepInduction with
  | zero => simp_rw [skTauRockScalarStages_zero]; fun_prop
  | one =>
    simp_rw [skTauRockScalarStages_one]
    exact (measurable_fst.add (measurable_const.mul
      (hdrift.comp (measurable_fst.add (measurable_const.mul measurable_snd))))).add
      (measurable_const.mul measurable_snd)
  | more m ih0 ih1 =>
    simp_rw [skTauRockScalarStages_add_two]
    exact ((measurable_const.mul ih1).add (measurable_const.mul ih0)).add
      (measurable_const.mul (hdrift.comp ih1))

/-- Joint measurability of `isomClampedNoise` in `(x, counts)`. -/
theorem measurable_isomClampedNoise (c₁ c₂ XT τ : ℝ) :
    Measurable fun p : ℝ × (Fin 2 → ℕ) ↦ isomClampedNoise c₁ c₂ XT τ p.1 p.2 := by
  simp_rw [isomClampedNoise_def]
  have h0 : Measurable fun p : ℝ × (Fin 2 → ℕ) ↦ (p.2 0 : ℝ) :=
    Measurable.of_discrete.comp ((measurable_pi_apply 0).comp measurable_snd)
  have h1 : Measurable fun p : ℝ × (Fin 2 → ℕ) ↦ (p.2 1 : ℝ) :=
    Measurable.of_discrete.comp ((measurable_pi_apply 1).comp measurable_snd)
  exact (h1.sub (((measurable_const.mul (measurable_const.sub measurable_fst)).mul
      measurable_const).max measurable_const)).sub
    (h0.sub (((measurable_const.mul measurable_fst).mul measurable_const).max measurable_const))

/-- Joint measurability of `skTauRockIsomUpdate` in `(x, counts)`. -/
theorem measurable_skTauRockIsomUpdate (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    Measurable fun p : ℝ × (Fin 2 → ℕ) ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2 := by
  simp_rw [skTauRockIsomUpdate_def]
  exact (measurable_skTauRockStep_isom c₁ c₂ XT s ε τ).comp
    (measurable_fst.prodMk (measurable_isomClampedNoise c₁ c₂ XT τ))

/-- Homogeneous Markov transition kernel of the clamped SK-τ-ROCK scheme on `ℝ`. -/
noncomputable def skTauRockIsomKernel (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) : Kernel ℝ ℝ :=
  (Kernel.id ×ₖ isomPoissonKernel c₁ c₂ XT τ).map
    fun p : ℝ × (Fin 2 → ℕ) ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2
theorem skTauRockIsomKernel_def (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    skTauRockIsomKernel c₁ c₂ XT s ε τ = (Kernel.id ×ₖ isomPoissonKernel c₁ c₂ XT τ).map
      fun p : ℝ × (Fin 2 → ℕ) ↦ skTauRockIsomUpdate c₁ c₂ XT s ε τ p.1 p.2 := by rfl
instance instIsMarkovKernelSkTauRockIsomKernel (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    IsMarkovKernel (skTauRockIsomKernel c₁ c₂ XT s ε τ) := by
  rw [skTauRockIsomKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ)

/-- Pointwise description of `skTauRockIsomKernel` as pushforward of `isomPoissonKernel`. -/
theorem skTauRockIsomKernel_apply (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ x : ℝ) :
    skTauRockIsomKernel c₁ c₂ XT s ε τ x =
      (isomPoissonKernel c₁ c₂ XT τ x).map (skTauRockIsomUpdate c₁ c₂ XT s ε τ x) := by
  have hup := measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ
  have hup_x : Measurable (skTauRockIsomUpdate c₁ c₂ XT s ε τ x) :=
    hup.comp measurable_prodMk_left
  ext S hS; rw [skTauRockIsomKernel_def, Kernel.map_apply' _ hup _ hS,
    Kernel.id_prod_apply' _ _ (hup hS), Measure.map_apply hup_x hS]; rfl

/-- Path law of the clamped SK-τ-ROCK homogeneous Markov chain on `ℕ → ℝ` with initial law `ν`. -/
noncomputable def skTauRockIsomChain (ν : Measure ℝ) (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    Measure (ℕ → ℝ) :=
  TauCeti.Probability.markovChainLaw ν (skTauRockIsomKernel c₁ c₂ XT s ε τ)
theorem skTauRockIsomChain_def (ν : Measure ℝ) (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    skTauRockIsomChain ν c₁ c₂ XT s ε τ =
      TauCeti.Probability.markovChainLaw ν (skTauRockIsomKernel c₁ c₂ XT s ε τ) := by rfl
instance instIsProbabilityMeasureSkTauRockIsomChain (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ) :
    IsProbabilityMeasure (skTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  rw [skTauRockIsomChain_def]; infer_instance

private lemma integral_measure_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {κ : Kernel α β} {f : β → ℝ} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [ProbabilityTheory.Kernel.integral_comp hf, Kernel.const_apply]

private lemma skTauRockIsomKernel_moments {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (τ x : ℝ) :
    MemLp id 2 (skTauRockIsomKernel c₁ c₂ XT s ε τ x) ∧
      ∫ y, y ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ x) = stationaryMean c₁ c₂ XT +
        stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT) ∧
      ∫ y, y ^ 2 ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ x) =
        (stationaryMean c₁ c₂ XT + stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
          (x - stationaryMean c₁ c₂ XT)) ^ 2 +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) := by
  have hup : Measurable (skTauRockIsomUpdate c₁ c₂ XT s ε τ x) :=
    (measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ).comp measurable_prodMk_left
  have hQmem := memLp_isomClampedNoise_isomPoissonKernel c₁ c₂ XT τ x
  set lin := stationaryMean c₁ c₂ XT +
    stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT)
  set b := stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  have hfun : skTauRockIsomUpdate c₁ c₂ XT s ε τ x =
      fun counts ↦ lin + b * isomClampedNoise c₁ c₂ XT τ x counts := funext fun counts ↦ by
    rw [skTauRockIsomUpdate_def]; exact skTauRockStep_isom_lin hsum hs hε.le τ x _
  have hX_mem : MemLp (skTauRockIsomUpdate c₁ c₂ XT s ε τ x) 2 (isomPoissonKernel c₁ c₂ XT τ x) :=
    by rw [hfun]; exact (memLp_const lin).add (hQmem.const_mul b)
  have hX_int : ∫ c, skTauRockIsomUpdate c₁ c₂ XT s ε τ x c ∂(isomPoissonKernel c₁ c₂ XT τ x) =
      lin := by
    rw [hfun, integral_add (integrable_const _) ((hQmem.integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_isomClampedNoise_isomPoissonKernel, mul_zero, add_zero]
  rw [skTauRockIsomKernel_apply]; refine ⟨?_, ?_, ?_⟩
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hup.aemeasurable).mpr
      (by rwa [Function.id_comp])
  · have h_id : ∫ y : ℝ, y ∂((isomPoissonKernel c₁ c₂ XT τ x).map
        (skTauRockIsomUpdate c₁ c₂ XT s ε τ x)) =
        ∫ c, skTauRockIsomUpdate c₁ c₂ XT s ε τ x c ∂(isomPoissonKernel c₁ c₂ XT τ x) := by
      simpa only [id_eq] using integral_map hup.aemeasurable continuous_id.aestronglyMeasurable
    exact h_id.trans hX_int
  · have hsq_eq : ∫ y, y ^ 2 ∂((isomPoissonKernel c₁ c₂ XT τ x).map
        (skTauRockIsomUpdate c₁ c₂ XT s ε τ x)) =
        ∫ c, skTauRockIsomUpdate c₁ c₂ XT s ε τ x c ^ 2 ∂(isomPoissonKernel c₁ c₂ XT τ x) :=
      integral_map hup.aemeasurable (continuous_pow 2).aestronglyMeasurable
    have hvar : ProbabilityTheory.variance (skTauRockIsomUpdate c₁ c₂ XT s ε τ x)
        (isomPoissonKernel c₁ c₂ XT τ x) =
        b ^ 2 * (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) := by
      rw [hfun, ProbabilityTheory.variance_const_add
          (X := fun c ↦ b * isomClampedNoise c₁ c₂ XT τ x c)
          (hQmem.const_mul b).aestronglyMeasurable,
        ProbabilityTheory.variance_const_mul, variance_isomClampedNoise_isomPoissonKernel]
    have hv := ProbabilityTheory.variance_eq_sub hX_mem; simp only [Pi.pow_apply] at hv
    rw [hX_int] at hv; linarith

private lemma memLp_comp_skTauRockIsomKernel {c₁ c₂ : ℝ} (XT : ℝ) (hsum : 0 < c₁ + c₂)
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    MemLp id 2 (skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μ) := by
  rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  simp_rw [id_eq, Real.norm_eq_abs, sq_abs]; rw [Measure.integrable_comp_iff (by fun_prop)]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp
        (skTauRockIsomKernel_moments hsum hs hε τ x).1
  · rw [show (fun x ↦ ∫ y, ‖y ^ 2‖ ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ x)) = fun x ↦
        (stationaryMean c₁ c₂ XT + stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
          (x - stationaryMean c₁ c₂ XT)) ^ 2 +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) from funext fun x ↦ by
        rw [show (fun y : ℝ ↦ ‖y ^ 2‖) = fun y ↦ y ^ 2 from
          funext fun y ↦ Real.norm_of_nonneg (sq_nonneg y)]
        exact (skTauRockIsomKernel_moments hsum hs hε τ x).2.2]
    exact (((memLp_const _).add ((hμ.sub (memLp_const _)).const_mul _)).integrable_sq).add
      ((integrable_clampedRates c₁ c₂ XT τ (hμ.integrable one_le_two)).const_mul _)

private lemma skTauRockIsomChain_map_eval_succ (ν : Measure ℝ) (c₁ c₂ XT : ℝ) (s : ℕ) (ε τ : ℝ)
    (n : ℕ) :
    (skTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ ω (n + 1)) =
      skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ
        ((skTauRockIsomChain ν c₁ c₂ XT s ε τ).map fun ω ↦ ω n) := by
  rw [skTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_succ]

/-- Every coordinate `ω n` of `skTauRockIsomChain` is in `L²` when `ν` has finite second moment. -/
theorem skTauRockIsomChain_memLp_two {c₁ c₂ : ℝ} (XT : ℝ) (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : MemLp id 2 ν) (n : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 (skTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  have hlaw : ∀ k, MemLp id 2 ((skTauRockIsomChain ν c₁ c₂ XT s ε τ).map fun ω ↦ ω k) := fun k ↦ by
    induction k with
    | zero => rw [skTauRockIsomChain_def,
      TauCeti.Probability.markovChainLaw_map_eval_zero]; exact hν
    | succ k ih =>
      rw [skTauRockIsomChain_map_eval_succ]; exact memLp_comp_skTauRockIsomKernel XT hsum hs hε τ ih
  exact (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mp
    (hlaw n)

private lemma integral_comp_skTauRockIsomKernel {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂)
    {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) :
    ∫ y, y ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μ) - stationaryMean c₁ c₂ XT =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
        (∫ x, x ∂μ - stationaryMean c₁ c₂ XT) := by
  have hint_n1 : Integrable (fun y : ℝ ↦ y) (skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μ) :=
    (memLp_comp_skTauRockIsomKernel XT hsum hs hε τ hμ).integrable one_le_two
  rw [integral_measure_comp hint_n1,
    show (fun x ↦ ∫ y, y ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ x)) = fun x ↦
      stationaryMean c₁ c₂ XT +
        stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT) from
      funext fun x ↦ (skTauRockIsomKernel_moments hsum hs hε τ x).2.1,
    integral_affine_eq _ _ (hμ.integrable one_le_two)]; ring

/-- Exact one-step mean recurrence for `skTauRockIsomChain` (Section 4, ``). -/
theorem skTauRockIsomChain_mean_step {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (n : ℕ) :
    ∫ ω, ω (n + 1) ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ) - stationaryMean c₁ c₂ XT =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) *
        (∫ ω, ω n ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ) - stationaryMean c₁ c₂ XT) := by
  let P := skTauRockIsomChain ν c₁ c₂ XT s ε τ; have hμn : MemLp id 2 (P.map fun ω ↦ ω n) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mpr
      (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)
  have hE0 : ∫ ω, ω n ∂P = ∫ x, x ∂(P.map fun ω ↦ ω n) := by simpa only [id_eq] using
      (integral_map (μ := P) (measurable_pi_apply n).aemeasurable aestronglyMeasurable_id).symm
  have hE1 : ∫ ω, ω (n + 1) ∂P =
      ∫ y, y ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ (P.map fun ω ↦ ω n)) := by
    rw [← skTauRockIsomChain_map_eval_succ]
    simpa only [id_eq] using (integral_map (μ := P) (measurable_pi_apply (n + 1)).aemeasurable
      aestronglyMeasurable_id).symm
  rw [hE1, hE0]; exact integral_comp_skTauRockIsomKernel hsum hs hε τ hμn

/-- Unconditional mean convergence of `skTauRockIsomChain` under `τ ρ ≤ β s²`, `ε > 0`, `τ > 0`,
and `c₁ + c₂ > 0` (Section 4, Theorem 4.3, ``). -/
theorem skTauRockIsomChain_tendsto_mean {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    Tendsto (fun n ↦ ∫ ω, ω n ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ)) atTop
      (𝓝 (stationaryMean c₁ c₂ XT)) :=
  tendsto_mean_recurrence (abs_stabA_lt_one_of_tau_rho_le hs hε hsum hτ hstab)
    (skTauRockIsomChain_mean_step hsum hs hε τ hν)

/-- Exact one-step variance recurrence for `skTauRockIsomChain`. -/
theorem skTauRockIsomChain_variance_step {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (τ : ℝ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (n : ℕ) :
    ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω (n + 1)) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ∫ ω, (max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0)
            ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  let P := skTauRockIsomChain ν c₁ c₂ XT s ε τ; let μn := P.map fun ω ↦ ω n
  have hμn : MemLp id 2 μn :=
    (memLp_map_measure_iff aestronglyMeasurable_id (measurable_pi_apply n).aemeasurable).mpr
      (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)
  have hint_μn : Integrable (fun x : ℝ ↦ x) μn := hμn.integrable one_le_two
  have hcomp_mem := memLp_comp_skTauRockIsomKernel XT hsum hs hε τ hμn
  have hint_sq : Integrable (fun y : ℝ ↦ y ^ 2) (skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μn) := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp hcomp_mem
  have hvar0 : ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n) P =
      ProbabilityTheory.variance id μn := by
    rw [ProbabilityTheory.variance_map measurable_id.aemeasurable
      (measurable_pi_apply n).aemeasurable, Function.id_comp]
  have hvar1 : ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω (n + 1)) P =
      ProbabilityTheory.variance id (skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μn) := by
    rw [← skTauRockIsomChain_map_eval_succ,
      ProbabilityTheory.variance_map measurable_id.aemeasurable
      (measurable_pi_apply (n + 1)).aemeasurable, Function.id_comp]
  have hE_max : ∫ ω, (max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0) ∂P =
      ∫ x, (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) ∂μn :=
    (integral_map (μ := P) (measurable_pi_apply n).aemeasurable
      (measurable_clampedRates c₁ c₂ XT τ).aestronglyMeasurable).symm
  set mInf := stationaryMean c₁ c₂ XT; set a := stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  set b := stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  have hEn1 : ∫ y, y ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ μn) =
      mInf + a * (∫ x, x ∂μn - mInf) := by
    have h := integral_comp_skTauRockIsomKernel hsum hs hε τ hμn (XT := XT)
    dsimp only [mInf, a]; linarith
  have haff_sq : Integrable (fun x : ℝ ↦ (mInf + a * (x - mInf)) ^ 2) μn :=
    ((memLp_const mInf).add ((hμn.sub (memLp_const mInf)).const_mul a)).integrable_sq
  rw [hvar1, hvar0, hE_max, ProbabilityTheory.variance_eq_sub hcomp_mem]
  simp only [Pi.pow_apply, id_eq]; rw [integral_measure_comp hint_sq, hEn1]
  rw [show (fun x ↦ ∫ y, y ^ 2 ∂(skTauRockIsomKernel c₁ c₂ XT s ε τ x)) = fun x ↦
      (mInf + a * (x - mInf)) ^ 2 + b ^ 2 * (max (c₁ * x * τ) 0 + max (c₂ * (XT - x) * τ) 0) from
      funext fun x ↦ (skTauRockIsomKernel_moments hsum hs hε τ x).2.2]
  dsimp only [P, μn]
  rw [integral_add haff_sq ((integrable_clampedRates c₁ c₂ XT τ hint_μn).const_mul _),
    integral_const_mul]
  linarith [integral_affine_sq_sub mInf a hμn]

/-- The clamped Poisson chain `skTauRockIsomChain` has absolutely stable mean and variance
unconditionally under `τ ρ ≤ β s²`, `ε > 0`, `τ > 0`, and `c₁ + c₂ > 0`
(Section 4, Theorem 4.3, ``). -/
theorem skTauRockIsomChain_isAbsStableMeanAndVar {c₁ c₂ XT : ℝ} (hsum : 0 < c₁ + c₂) {s : ℕ}
    (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 < τ)
    (hstab : τ * |reversibleIsomerizationLambda c₁ c₂| ≤ rkcBeta ε * (s : ℝ) ^ 2)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) :
    IsAbsStableMeanAndVar (fun n (ω : ℕ → ℝ) ↦ ω n) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) := by
  refine isAbsStable_of_var_sqrt_bound
    (stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂)) c₁ c₂ XT τ
    (abs_stabA_lt_one_of_tau_rho_le hs hε hsum hτ hstab)
    (skTauRockIsomChain_tendsto_mean (XT := XT) hsum hs hε hτ hstab hν)
    fun n M0 hM0 ↦ ?_
  have hint_le := integral_clampedRates_le c₁ c₂ XT τ
    (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n)
  rw [skTauRockIsomChain_variance_step hsum hs hε τ hν n]
  gcongr; exact hint_le.trans (by gcongr)

private theorem skTauRockIsomChain_variance_step_of_ae_mem_Icc {c₁ c₂ XT : ℝ} (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 < ε)
    (hτ : 0 ≤ τ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (n : ℕ)
    (hsupp : ∀ᵐ ω ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ), 0 ≤ ω n ∧ ω n ≤ XT) :
    ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω (n + 1)) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω n) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          (c₁ * (∫ ω, ω n ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ)) * τ +
            c₂ * (XT - ∫ ω, ω n ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ)) * τ) := by
  let P := skTauRockIsomChain ν c₁ c₂ XT s ε τ
  have hvarn := skTauRockIsomChain_variance_step hsum hs hε τ hν n (XT := XT)
  have hae_max : (fun ω : ℕ → ℝ ↦ max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0)
      =ᵐ[P] fun ω ↦ c₁ * ω n * τ + c₂ * (XT - ω n) * τ := by
    filter_upwards [hsupp] with ω ⟨h0, hXT⟩
    rw [max_eq_left (mul_nonneg (mul_nonneg hc₁ h0) hτ),
      max_eq_left (mul_nonneg (mul_nonneg hc₂ (sub_nonneg.mpr hXT)) hτ)]
  have hintn := (skTauRockIsomChain_memLp_two XT hsum hs hε τ hν n).integrable one_le_two
  have hint1 : Integrable (fun ω : ℕ → ℝ ↦ c₁ * ω n * τ) P := (hintn.const_mul c₁).mul_const τ
  have hint2 : Integrable (fun ω : ℕ → ℝ ↦ c₂ * (XT - ω n) * τ) P :=
    (((integrable_const XT).sub hintn).const_mul c₂).mul_const τ
  have hE_eq : ∫ ω, (max (c₁ * ω n * τ) 0 + max (c₂ * (XT - ω n) * τ) 0) ∂P =
      c₁ * (∫ ω, ω n ∂P) * τ + c₂ * (XT - ∫ ω, ω n ∂P) * τ := by
    rw [integral_congr_ae hae_max, integral_add hint1 hint2, integral_mul_const, integral_const_mul,
      integral_mul_const, integral_const_mul, integral_sub (integrable_const XT) hintn,
      integral_const, probReal_univ, one_smul]
  rwa [hE_eq] at hvarn

/-- Exact step-one variance formula for `skTauRockIsomChain` when `ν` is supported in `[0, XT]`
and `0 ≤ c₁, c₂, τ`. -/
theorem skTauRockIsomChain_variance_step_one {c₁ c₂ XT : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hsum : 0 < c₁ + c₂) {s : ℕ} (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 < ε) (hτ : 0 ≤ τ)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : MemLp id 2 ν)
    (hsupp : ∀ᵐ x ∂ν, 0 ≤ x ∧ x ≤ XT) :
    ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω 1) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) =
      stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          ProbabilityTheory.variance (fun ω : ℕ → ℝ ↦ ω 0) (skTauRockIsomChain ν c₁ c₂ XT s ε τ) +
        stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ^ 2 *
          (c₁ * (∫ ω, ω 0 ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ)) * τ +
            c₂ * (XT - ∫ ω, ω 0 ∂(skTauRockIsomChain ν c₁ c₂ XT s ε τ)) * τ) := by
  have hmap0 : (skTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ ω 0) = ν := by
    rw [skTauRockIsomChain_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
  exact skTauRockIsomChain_variance_step_of_ae_mem_Icc hc₁ hc₂ hsum hs hε hτ hν 0
    (ae_of_ae_map (measurable_pi_apply 0).aemeasurable (by rwa [hmap0]))

private lemma isomPoissonKernel_singleton_pos {c₁ c₂ XT τ x : ℝ} (c : Fin 2 → ℕ)
    (h₀ : c 0 = 0 ∨ 0 < c₁ * x * τ) (h₁ : c 1 = 0 ∨ 0 < c₂ * (XT - x) * τ) :
    0 < isomPoissonKernel c₁ c₂ XT τ x {c} := by
  rw [isomPoissonKernel_apply, ChemicalReactionNetwork.poissonCountsMeasure_def]
  have hset : ({c} : Set (Fin 2 → ℕ)) = Set.pi Set.univ fun j : Fin 2 ↦ {c j} := by
    ext d; simp [funext_iff]
  rw [hset, Measure.pi_pi, Fin.prod_univ_two]
  refine ENNReal.mul_pos ?_ ?_
  · rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    rcases h₀ with hc0 | hr0
    · exact Or.inr hc0
    · exact Or.inl (ne_of_gt (Real.toNNReal_pos.mpr (by simpa using hr0)))
  · rw [TauCeti.Probability.poissonMeasure_singleton_ne_zero_iff]
    rcases h₁ with hc1 | hr1
    · exact Or.inr hc1
    · exact Or.inl (ne_of_gt (Real.toNNReal_pos.mpr (by simpa using hr1)))

private lemma skTauRockIsomKernel_compl_Icc_pos {c₁ c₂ XT : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hXT : 0 < XT) {s : ℕ} (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hB : stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ≠ 0) (x : ℝ) :
    0 < skTauRockIsomKernel c₁ c₂ XT s ε τ x (Set.Icc 0 XT)ᶜ := by
  have hsum : 0 < c₁ + c₂ := add_pos hc₁ hc₂
  set lin := stationaryMean c₁ c₂ XT +
    stabA s ε (τ * reversibleIsomerizationLambda c₁ c₂) * (x - stationaryMean c₁ c₂ XT)
  set B := stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂)
  set r₀ := max (c₁ * x * τ) 0
  set r₁ := max (c₂ * (XT - x) * τ) 0
  have hup_eq : ∀ c : Fin 2 → ℕ, skTauRockIsomUpdate c₁ c₂ XT s ε τ x c =
      lin + B * (((c 1 : ℝ) - r₁) - ((c 0 : ℝ) - r₀)) := fun c ↦ by
    rw [skTauRockIsomUpdate_def, skTauRockStep_isom_lin hsum hs hε τ x _, isomClampedNoise_def]
  have hBpos : 0 < |B| := abs_pos.mpr hB
  obtain ⟨k, hk⟩ := exists_nat_gt ((|lin + B * (r₀ - r₁)| + XT + 1) / |B|)
  have hk_mul : |lin + B * (r₀ - r₁)| + XT + 1 < |B| * (k : ℝ) := by
    rwa [div_lt_iff₀' hBpos] at hk
  have hk_abs : XT + 1 < |skTauRockIsomUpdate c₁ c₂ XT s ε τ x ![k, 0]| ∧
      XT + 1 < |skTauRockIsomUpdate c₁ c₂ XT s ε τ x ![0, k]| := by
    have h1 : skTauRockIsomUpdate c₁ c₂ XT s ε τ x ![k, 0] =
        (lin + B * (r₀ - r₁)) - B * (k : ℝ) := by
      rw [hup_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]; ring
    have h2 : skTauRockIsomUpdate c₁ c₂ XT s ε τ x ![0, k] =
        (lin + B * (r₀ - r₁)) + B * (k : ℝ) := by
      rw [hup_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero]; ring
    rw [h1, h2]
    have ha1 : |B| * (k : ℝ) - |lin + B * (r₀ - r₁)| ≤
        |(lin + B * (r₀ - r₁)) - B * (k : ℝ)| := by
      have hsub := abs_sub_abs_le_abs_sub (B * (k : ℝ)) (lin + B * (r₀ - r₁))
      rw [abs_mul, Nat.abs_cast, abs_sub_comm] at hsub
      exact hsub
    have ha2 : |B| * (k : ℝ) - |lin + B * (r₀ - r₁)| ≤
        |(lin + B * (r₀ - r₁)) + B * (k : ℝ)| := by
      have hsub := abs_sub_abs_le_abs_sub (B * (k : ℝ)) (-(lin + B * (r₀ - r₁)))
      rw [abs_mul, Nat.abs_cast, abs_neg, sub_neg_eq_add, add_comm (B * (k : ℝ))] at hsub
      exact hsub
    exact ⟨by linarith, by linarith⟩
  have hout : ∀ y : ℝ, XT + 1 < |y| → y ∈ (Set.Icc 0 XT)ᶜ := fun y hy hmem ↦ by
    rw [Set.mem_Icc] at hmem
    rw [abs_of_nonneg hmem.1] at hy
    linarith
  have hup_meas : Measurable (skTauRockIsomUpdate c₁ c₂ XT s ε τ x) :=
    (measurable_skTauRockIsomUpdate c₁ c₂ XT s ε τ).comp measurable_prodMk_left
  rw [skTauRockIsomKernel_apply, Measure.map_apply hup_meas measurableSet_Icc.compl]
  rcases lt_or_ge 0 x with hx | hx
  · have hmem : (![k, 0] : Fin 2 → ℕ) ∈
        skTauRockIsomUpdate c₁ c₂ XT s ε τ x ⁻¹' (Set.Icc 0 XT)ᶜ :=
      hout _ hk_abs.1
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hmem))
    exact isomPoissonKernel_singleton_pos ![k, 0]
      (Or.inr (mul_pos (mul_pos hc₁ hx) hτ)) (Or.inl rfl)
  · have hmem : (![0, k] : Fin 2 → ℕ) ∈
        skTauRockIsomUpdate c₁ c₂ XT s ε τ x ⁻¹' (Set.Icc 0 XT)ᶜ :=
      hout _ hk_abs.2
    refine lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hmem))
    exact isomPoissonKernel_singleton_pos ![0, k]
      (Or.inl rfl) (Or.inr (mul_pos (mul_pos hc₂ (by linarith)) hτ))

/-- For any positive rate constants `c₁, c₂ > 0`, `XT > 0`, `τ > 0`, `1 ≤ s`, `0 ≤ ε` with
`stabB s ε (τ * λ) ≠ 0`, and any probability measure `ν` on `ℝ`, `skTauRockIsomChain` exits
`[0, XT]` at step `1` with strictly positive probability (so almost-sure `[0, XT]` invariance
past `n = 0` cannot hold in the non-degenerate reversible regime). -/
theorem not_ae_mem_Icc_step_one_of_pos {c₁ c₂ XT : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hXT : 0 < XT) {s : ℕ} (hs : 1 ≤ s) {ε τ : ℝ} (hε : 0 ≤ ε) (hτ : 0 < τ)
    (hB : stabB s ε (τ * reversibleIsomerizationLambda c₁ c₂) ≠ 0)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    0 < (skTauRockIsomChain ν c₁ c₂ XT s ε τ) {ω | ω 1 ∉ Set.Icc 0 XT} := by
  have hset : ({ω : ℕ → ℝ | ω 1 ∉ Set.Icc 0 XT} : Set (ℕ → ℝ)) =
      (fun ω : ℕ → ℝ ↦ ω 1) ⁻¹' (Set.Icc 0 XT)ᶜ := rfl
  have hmap1 : (skTauRockIsomChain ν c₁ c₂ XT s ε τ).map (fun ω ↦ ω 1) =
      skTauRockIsomKernel c₁ c₂ XT s ε τ ∘ₘ ν := by
    rw [skTauRockIsomChain_def,
      show (fun ω : ℕ → ℝ ↦ ω 1) = fun ω ↦ ω (0 + 1) from rfl,
      TauCeti.Probability.markovChainLaw_map_eval_succ,
      TauCeti.Probability.markovChainLaw_map_eval_zero]
  have hmeas_coe : Measurable fun x : ℝ ↦
      skTauRockIsomKernel c₁ c₂ XT s ε τ x (Set.Icc 0 XT)ᶜ :=
    (Measure.measurable_coe measurableSet_Icc.compl).comp
      (ProbabilityTheory.Kernel.measurable _)
  have heq : (skTauRockIsomChain ν c₁ c₂ XT s ε τ) {ω | ω 1 ∉ Set.Icc 0 XT} =
      ∫⁻ x, skTauRockIsomKernel c₁ c₂ XT s ε τ x (Set.Icc 0 XT)ᶜ ∂ν := by
    rw [hset, ← Measure.map_apply (measurable_pi_apply 1) measurableSet_Icc.compl, hmap1,
      Measure.bind_apply measurableSet_Icc.compl
        (ProbabilityTheory.Kernel.measurable _).aemeasurable]
  rw [heq, pos_iff_ne_zero]
  intro hzero
  have hae : (fun x : ℝ ↦ skTauRockIsomKernel c₁ c₂ XT s ε τ x (Set.Icc 0 XT)ᶜ) =ᵐ[ν] 0 :=
    (lintegral_eq_zero_iff hmeas_coe).mp hzero
  obtain ⟨x, hx⟩ := hae.exists
  exact (skTauRockIsomKernel_compl_Icc_pos hc₁ hc₂ hXT hs hε hτ hB x).ne' hx

end Papers.arxiv_2106_09339
