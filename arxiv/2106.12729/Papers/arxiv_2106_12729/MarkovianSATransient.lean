module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Papers.arxiv_2106_12729.LpSmoothness
public import Papers.arxiv_2106_12729.MatrixMixing
public import TauCeti.Probability.MarkovChain.Filtered.Basic

/-!
# Markovian Stochastic Approximation: Recursion, Measurability, and Transient Bounds

Generic constant-stepsize Markovian stochastic approximation recursion $x_{k+1} = x_k +
\alpha (F(x_k, Y_k) - x_k)$, stationary expected operator $\bar{F}$, filtration adaptation and
finite-horizon $L^2$ integrability, transient $[0, \tau]$ error bounds, and the $[k - \tau, k]$
window $L^2$-difference bounds needed for the weighted-$\ell_p$ Lyapunov drift analysis of
`arXiv:2106.12729v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.saIter`, `Papers.arxiv_2106_12729.expectedSAOp`,
  `Papers.arxiv_2106_12729.offPolicyTDAlg_const_eq_saIter`,
  `Papers.arxiv_2106_12729.integral_probVecMeasure_eq_expectedSAOp`: constant-stepsize SA
  recursion, stationary expectation operator, equivalence with `offPolicyTDAlg`, and measure
  integral identity.
* `Papers.arxiv_2106_12729.stronglyMeasurable_saIter`,
  `Papers.arxiv_2106_12729.integrable_sq_weightedLpNorm_saIter_sub`: filtration adaptation
  and finite-$k$ $L^2$ integrability of SA iterates driven by a finite-state Markov chain.
* `Papers.arxiv_2106_12729.saIter_L2_step_fwd`,
  `Papers.arxiv_2106_12729.saIter_tau_sq_le_of_resL2`,
  `Papers.arxiv_2106_12729.saIter_tau_norm_le_of_pointwise`,
  `Papers.arxiv_2106_12729.saIter_tau_sq_le_of_pointwise`,
  `Papers.arxiv_2106_12729.saIter_tau_norm_le_of_pointwise_small`,
  `Papers.arxiv_2106_12729.saIter_tau_sq_le_of_pointwise_small`,
  `Papers.arxiv_2106_12729.saIter_window_L2_diff_le`: one-step $L^2$ growth bound, transient
  error bounds at time $\tau$, and sliding $[k - \tau, k]$ window $L^2$-difference estimates.

## Source correspondence

Corresponds to `appendix.tex` (`arXiv:2106.12729v1`):
* Appendix A.6 (`\label{pf:thm:main}`, `appendix.tex:199-235`): `saIter`, `expectedSAOp`,
  `offPolicyTDAlg_const_eq_saIter`, and transient / window estimates for the First Approach.
* Appendix A.6.1 (`\label{thm:chen}`, `appendix.tex:238-259`): transient bounds for Theorem 2.1.
* Appendix B (`\label{thm:linear_SA}`, `appendix.tex:316-329`): sharpened small-step transient
  bound `saIter_tau_sq_le_of_pointwise_small`.

## Formalization Notes

None in this transient-bounds module.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators ENNReal
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Generic SA recursion, stationary operator, and measurability -/

section RecursionAndMeasurability

/-- Generic constant-stepsize Markovian stochastic approximation recursion
$x_{k+1} = x_k + \alpha (F(x_k, Y_k) - x_k)$. -/
def saIter {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ)
    (Y : ℕ → 𝓨) : ℕ → d → ℝ
  | 0 => x₀
  | k + 1 =>
      let xk := saIter F α x₀ Y k
      xk + α • (F xk (Y k) - xk)

/-- Definitional unfolding of `saIter` at zero. -/
@[simp, grind =]
lemma saIter_zero {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ)
    (Y : ℕ → 𝓨) : saIter F α x₀ Y 0 = x₀ := by rfl

/-- Step equation for `saIter` at successor index `k + 1`. -/
lemma saIter_succ {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ)
    (Y : ℕ → 𝓨) (k : ℕ) :
    saIter F α x₀ Y (k + 1) =
      saIter F α x₀ Y k + α • (F (saIter F α x₀ Y k) (Y k) - saIter F α x₀ Y k) := by rfl

/-- Coordinatewise step equation for `saIter`. -/
@[simp, grind =]
lemma saIter_succ_apply {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ)
    (Y : ℕ → 𝓨) (k : ℕ) (i : d) :
    saIter F α x₀ Y (k + 1) i =
      saIter F α x₀ Y k i +
        α * (F (saIter F α x₀ Y k) (Y k) i - saIter F α x₀ Y k i) := by
  rfl

/-- Equivalence between constant-stepsize `offPolicyTDAlg` and `saIter` applied to
`saUpdateOp` on `(n + 1)`-step trajectory windows. -/
lemma offPolicyTDAlg_const_eq_saIter {S A : Type*}
    (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (Q₀ : S × A → ℝ) (traj : ℕ → S × A)
    (k : ℕ) :
    offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ traj k =
      saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j (i : Fin (n + 1)) ↦ traj (j + i.1)) k := by
  induction k with
  | zero => rw [offPolicyTDAlg_zero, saIter_zero]
  | succ k ih => rw [offPolicyTDAlg_succ, saIter_succ, ih]

/-- Expected SA operator $\bar{F}(x) = \sum_{y \in \mathcal{Y}} \kappa(y) F(x, y)$. -/
def expectedSAOp {d 𝓨 : Type*} [Fintype 𝓨] (κ : 𝓨 → ℝ) (F : (d → ℝ) → 𝓨 → d → ℝ)
    (x : d → ℝ) : d → ℝ :=
  ∑ y : 𝓨, κ y • F x y

/-- Definitional unfolding of `expectedSAOp`. -/
lemma expectedSAOp_def {d 𝓨 : Type*} [Fintype 𝓨] (κ : 𝓨 → ℝ) (F : (d → ℝ) → 𝓨 → d → ℝ)
    (x : d → ℝ) : expectedSAOp κ F x = ∑ y : 𝓨, κ y • F x y := by rfl

/-- Coordinatewise evaluation of `expectedSAOp`. -/
@[simp, grind =]
lemma expectedSAOp_apply {d 𝓨 : Type*} [Fintype 𝓨] (κ : 𝓨 → ℝ) (F : (d → ℝ) → 𝓨 → d → ℝ)
    (x : d → ℝ) (i : d) : expectedSAOp κ F x i = ∑ y : 𝓨, κ y * F x y i := by
  simp [expectedSAOp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Integral against `probVecMeasure κ` equals `expectedSAOp κ F x` coordinatewise. -/
lemma integral_probVecMeasure_eq_expectedSAOp {d 𝓨 : Type*} [Fintype 𝓨]
    [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    (F : (d → ℝ) → 𝓨 → d → ℝ) (x : d → ℝ) (i : d) :
    ∫ y, F x y i ∂(probVecMeasure κ hκ.nonneg hκ.sum_eq_one) = expectedSAOp κ F x i := by
  rw [integral_fintype Integrable.of_finite, expectedSAOp_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, probVecMeasure_real_singleton]

private def saIterOfPrefix {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ)
    (x₀ : d → ℝ) : (k : ℕ) → (Fin k → 𝓨) → d → ℝ
  | 0, _ => x₀
  | k + 1, w =>
      let xk := saIterOfPrefix F α x₀ k (fun i ↦ w i.castSucc)
      xk + α • (F xk (w (Fin.last k)) - xk)

private lemma saIter_eq_saIterOfPrefix {d 𝓨 : Type*} (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ)
    (x₀ : d → ℝ) (Y : ℕ → 𝓨) (k : ℕ) :
    saIter F α x₀ Y k = saIterOfPrefix F α x₀ k (fun i : Fin k ↦ Y i.1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [saIter_succ, ih]; rfl

private def IsPrefix {Ω 𝓨 β : Type*} (Y : ℕ → Ω → 𝓨) (m : ℕ) (f : Ω → β) : Prop :=
  ∃ Φ : (Fin m → 𝓨) → β, ∀ ω, f ω = Φ (fun i : Fin m ↦ Y i.1 ω)

private lemma IsPrefix.mono {Ω 𝓨 β : Type*} {Y : ℕ → Ω → 𝓨} {m n : ℕ} (hmn : m ≤ n)
    {f : Ω → β} (hf : IsPrefix Y m f) : IsPrefix Y n f := by
  obtain ⟨Φ, hΦ⟩ := hf
  exact ⟨fun w ↦ Φ (fun i ↦ w ⟨i.1, lt_of_lt_of_le i.isLt hmn⟩), fun ω ↦ hΦ ω⟩

private lemma IsPrefix.comp {Ω 𝓨 β γ : Type*} {Y : ℕ → Ω → 𝓨} {m : ℕ} {f : Ω → β}
    (g : β → γ) (hf : IsPrefix Y m f) : IsPrefix Y m (fun ω ↦ g (f ω)) := by
  obtain ⟨Φ, hΦ⟩ := hf
  exact ⟨fun w ↦ g (Φ w), fun ω ↦ congrArg g (hΦ ω)⟩

private lemma IsPrefix.comp2 {Ω 𝓨 β γ δ : Type*} {Y : ℕ → Ω → 𝓨} {m : ℕ}
    {f : Ω → β} {f' : Ω → γ} (g : β → γ → δ) (hf : IsPrefix Y m f)
    (hf' : IsPrefix Y m f') : IsPrefix Y m (fun ω ↦ g (f ω) (f' ω)) := by
  obtain ⟨Φ, hΦ⟩ := hf
  obtain ⟨Ψ, hΨ⟩ := hf'
  exact ⟨fun w ↦ g (Φ w) (Ψ w), fun ω ↦ congrArg₂ g (hΦ ω) (hΨ ω)⟩

private lemma isPrefix_eval {Ω 𝓨 : Type*} (Y : ℕ → Ω → 𝓨) {j m : ℕ} (hj : j < m) :
    IsPrefix Y m (fun ω ↦ Y j ω) :=
  ⟨fun w ↦ w ⟨j, hj⟩, fun _ ↦ rfl⟩

private lemma isPrefix_saIter {Ω 𝓨 d : Type*} (Y : ℕ → Ω → 𝓨) (F : (d → ℝ) → 𝓨 → d → ℝ)
    (α : ℝ) (x₀ : d → ℝ) {j m : ℕ} (hj : j ≤ m) :
    IsPrefix Y m (fun ω ↦ saIter F α x₀ (fun t ↦ Y t ω) j) :=
  IsPrefix.mono hj ⟨saIterOfPrefix F α x₀ j,
    fun ω ↦ saIter_eq_saIterOfPrefix F α x₀ (fun t ↦ Y t ω) j⟩

private lemma measurableSingletonClass_fin_fun {𝓨 : Type*} [MeasurableSpace 𝓨]
    [MeasurableSingletonClass 𝓨] (m : ℕ) : MeasurableSingletonClass (Fin m → 𝓨) :=
  ⟨fun w ↦ by
    have heq : ({w} : Set (Fin m → 𝓨)) = ⋂ i : Fin m, Function.eval i ⁻¹' {w i} := by
      ext v; simp [funext_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (measurableSet_singleton (w i))⟩

private lemma IsPrefix.measurable_of_le {Ω 𝓨 β : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [MeasurableSpace β]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {m t : ℕ} (hmt : m ≤ t) {f : Ω → β} (hf : IsPrefix Y m f) :
    Measurable[ℱ t] f := by
  obtain ⟨Φ, hΦ⟩ := hf
  have heq : f = fun ω ↦ Φ (fun i : Fin m ↦ Y i.1 ω) := funext hΦ
  rw [heq]
  let _ : MeasurableSingletonClass (Fin m → 𝓨) := measurableSingletonClass_fin_fun m
  refine (measurable_of_countable Φ).comp ((@measurable_pi_iff Ω (Fin m) (fun _ ↦ 𝓨) (ℱ t) _
    (fun ω (i : Fin m) ↦ Y i.1 ω)).mpr fun i ↦ ?_)
  exact (hY i.1).mono (ℱ.mono (le_trans (Nat.le_of_lt i.isLt) hmt)) le_rfl

private lemma IsPrefix.integrable {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨]
    {ℱ : Filtration ℕ mΩ} (Prob : Measure Ω) [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y) {m : ℕ} {f : Ω → ℝ} (hf : IsPrefix Y m f) :
    Integrable f Prob := by
  have hm := (hf.measurable_of_le hY le_rfl).stronglyMeasurable
  obtain ⟨Φ, hΦ⟩ := hf
  let _ := Fintype.ofFinite 𝓨
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun w : Fin m → 𝓨 ↦ |Φ w|)
  refine Integrable.of_bound (hm.mono (ℱ.le m)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, hΦ ω]
  exact Finset.le_sup' (fun w : Fin m → 𝓨 ↦ |Φ w|) (Finset.mem_univ (fun i : Fin m ↦ Y i.1 ω))

/-- At step `k`, the SA iterate `saIter F α x₀ (fun j ↦ Y j ω) k` is strongly measurable with
respect to `ℱ k` (it depends only on `Y 0, ..., Y (k - 1)`). -/
theorem stronglyMeasurable_saIter {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Finite d]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ : d → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ saIter F α x₀ (fun j ↦ Y j ω) k) :=
  ((isPrefix_saIter Y F α x₀ le_rfl).measurable_of_le hY le_rfl).stronglyMeasurable

/-- On a finite state space `𝓨` and finite-dimensional space `d → ℝ`, the squared weighted
$\ell_p$ error `‖saIter ... k - xStar‖_{μ, p}^2` is integrable for every step `k`. -/
theorem integrable_sq_weightedLpNorm_saIter_sub {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y) (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ)
    (x₀ xStar : d → ℝ) (μ : d → ℝ) (p : ℝ) (k : ℕ) :
    Integrable (fun ω ↦
      (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2)
      Prob :=
  ((isPrefix_saIter Y F α x₀ le_rfl).comp
    (fun v ↦ (weightedLpNorm μ (v - xStar) (ENNReal.ofReal p)) ^ 2)).integrable Prob hY

end RecursionAndMeasurability

/-! ### 2. $L^2(\Omega)$ inequalities and elementary recurrence helpers -/

section Helpers

private lemma abs_integral_mul_le_sqrt_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} {f g : Ω → ℝ}
    (hf_int : Integrable (fun ω ↦ f ω ^ 2) Prob)
    (hg_int : Integrable (fun ω ↦ g ω ^ 2) Prob)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) Prob) :
    |∫ ω, f ω * g ω ∂Prob| ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g ω ^ 2 ∂Prob) := by
  set A : ℝ := ∫ ω, f ω ^ 2 ∂Prob
  set B : ℝ := ∫ ω, f ω * g ω ∂Prob
  set C : ℝ := ∫ ω, g ω ^ 2 ∂Prob
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    have hnn : 0 ≤ ∫ ω, (f ω - t * g ω) ^ 2 ∂Prob := integral_nonneg fun _ ↦ sq_nonneg _
    have heq_int : ∫ ω, (f ω - t * g ω) ^ 2 ∂Prob = A - 2 * t * B + t ^ 2 * C := by
      have h1 := integral_add (hf_int.sub (hfg_int.const_mul (2 * t))) (hg_int.const_mul (t ^ 2))
      have h2 := integral_sub hf_int (hfg_int.const_mul (2 * t))
      have h3 := integral_const_mul (2 * t) (fun ω ↦ f ω * g ω) (μ := Prob)
      have h4 := integral_const_mul (t ^ 2) (fun ω ↦ g ω ^ 2) (μ := Prob)
      have hcongr : ∫ ω, (f ω - t * g ω) ^ 2 ∂Prob =
          ∫ ω, (((fun ω ↦ f ω ^ 2) - fun ω ↦ 2 * t * (f ω * g ω)) +
            fun ω ↦ t ^ 2 * g ω ^ 2) ω ∂Prob :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Pi.add_apply, Pi.sub_apply]; ring)
      simp only [Pi.add_apply, Pi.sub_apply] at h1 hcongr
      linarith
    linarith
  have hBsq : B ^ 2 ≤ A * C := by
    by_cases hC0 : C = 0
    · have hB0 : B = 0 := by
        by_contra hBne
        have := hquad ((A + 1) / (2 * B))
        rw [hC0, mul_zero, add_zero] at this
        have hmul : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp [hBne]
        linarith
      rw [hB0, hC0]; norm_num
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hmin := hquad (B / C)
      have heq : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
        field_simp [hCpos.ne']; ring
      rw [heq, sub_nonneg, div_le_iff₀ hCpos] at hmin; linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hBsq
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

private lemma sqrt_integral_add_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} {f g : Ω → ℝ}
    (hf_int : Integrable (fun ω ↦ f ω ^ 2) Prob)
    (hg_int : Integrable (fun ω ↦ g ω ^ 2) Prob)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) Prob) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂Prob) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) + Real.sqrt (∫ ω, g ω ^ 2 ∂Prob) := by
  have heq : ∫ ω, (f ω + g ω) ^ 2 ∂Prob =
      ∫ ω, f ω ^ 2 ∂Prob + 2 * ∫ ω, f ω * g ω ∂Prob + ∫ ω, g ω ^ 2 ∂Prob := by
    calc ∫ ω, (f ω + g ω) ^ 2 ∂Prob
        = ∫ ω, (f ω ^ 2 + 2 * (f ω * g ω)) + g ω ^ 2 ∂Prob :=
          integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
      _ = ∫ ω, f ω ^ 2 + 2 * (f ω * g ω) ∂Prob + ∫ ω, g ω ^ 2 ∂Prob :=
          integral_add (hf_int.add (hfg_int.const_mul 2)) hg_int
      _ = (∫ ω, f ω ^ 2 ∂Prob + ∫ ω, 2 * (f ω * g ω) ∂Prob) + ∫ ω, g ω ^ 2 ∂Prob := by
          rw [integral_add hf_int (hfg_int.const_mul 2)]
      _ = ∫ ω, f ω ^ 2 ∂Prob + 2 * ∫ ω, f ω * g ω ∂Prob + ∫ ω, g ω ^ 2 ∂Prob := by
          rw [integral_const_mul]
  rw [heq]
  have hle := (le_abs_self (∫ ω, f ω * g ω ∂Prob)).trans
    (abs_integral_mul_le_sqrt_mul_sqrt hf_int hg_int hfg_int)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hA := Real.sq_sqrt (integral_nonneg (μ := Prob) fun ω ↦ sq_nonneg (f ω))
  have hC := Real.sq_sqrt (integral_nonneg (μ := Prob) fun ω ↦ sq_nonneg (g ω))
  nlinarith

private lemma sqrt_integral_sum_sq_le {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {Prob : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf_sq : ∀ i ∈ s, Integrable (fun ω ↦ f i ω ^ 2) Prob)
    (hf_mul : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ f i ω * f j ω) Prob) :
    Real.sqrt (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂Prob) ≤
      ∑ i ∈ s, Real.sqrt (∫ ω, f i ω ^ 2 ∂Prob) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_sq := hf_sq a (Finset.mem_insert_self a t)
      have ht_sq : Integrable (fun ω ↦ (∑ i ∈ t, f i ω) ^ 2) Prob := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        exact integrable_finsetSum t fun i hi ↦ integrable_finsetSum t fun j hj ↦
          hf_mul i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)
      have hat_mul : Integrable (fun ω ↦ f a ω * ∑ i ∈ t, f i ω) Prob := by
        simp_rw [Finset.mul_sum]
        exact integrable_finsetSum t fun i hi ↦
          hf_mul a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
      refine (sqrt_integral_add_sq_le ha_sq ht_sq hat_mul).trans ?_
      gcongr
      exact ih (fun i hi ↦ hf_sq i (Finset.mem_insert_of_mem hi))
        (fun i hi j hj ↦ hf_mul i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))

private lemma L2_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {Prob : Measure Ω}
    {c : ℝ} (hc : 0 ≤ c) (f : Ω → ℝ) :
    Real.sqrt (∫ ω, (c * f ω) ^ 2 ∂Prob) = c * Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) := by
  simp_rw [mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma L2_mono_add_of_isPrefix {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨]
    {ℱ : Filtration ℕ mΩ} (Prob : Measure Ω) [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y) {m : ℕ} {h f g : Ω → ℝ}
    (hh : IsPrefix Y m h) (hf : IsPrefix Y m f) (hg : IsPrefix Y m g)
    (hh_nn : ∀ ω, 0 ≤ h ω) (hle : ∀ ω, h ω ≤ f ω + g ω) :
    Real.sqrt (∫ ω, h ω ^ 2 ∂Prob) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) + Real.sqrt (∫ ω, g ω ^ 2 ∂Prob) :=
  (Real.sqrt_le_sqrt (integral_mono ((hh.comp (· ^ 2)).integrable Prob hY)
    (((hf.comp2 (· + ·) hg).comp (· ^ 2)).integrable Prob hY)
    fun ω ↦ pow_le_pow_left₀ (hh_nn ω) (hle ω) 2)).trans
    (sqrt_integral_add_sq_le ((hf.comp (· ^ 2)).integrable Prob hY)
      ((hg.comp (· ^ 2)).integrable Prob hY) ((hf.comp2 (· * ·) hg).integrable Prob hY))

private lemma L2_mono_sum_of_isPrefix {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨]
    {ℱ : Filtration ℕ mΩ} (Prob : Measure Ω) [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y) {m : ℕ} (s : Finset ℕ)
    {h : Ω → ℝ} {f : ℕ → Ω → ℝ}
    (hh : IsPrefix Y m h) (hf : ∀ i ∈ s, IsPrefix Y m (f i))
    (hh_nn : ∀ ω, 0 ≤ h ω) (hle : ∀ ω, h ω ≤ ∑ i ∈ s, f i ω) :
    Real.sqrt (∫ ω, h ω ^ 2 ∂Prob) ≤ ∑ i ∈ s, Real.sqrt (∫ ω, f i ω ^ 2 ∂Prob) := by
  have hsum : IsPrefix Y m (fun ω ↦ ∑ i ∈ s, f i ω) := by
    classical
    clear hh hh_nn hle
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, fun _ ↦ by simp⟩
    | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).comp2 (· + ·)
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  exact (Real.sqrt_le_sqrt (integral_mono ((hh.comp (· ^ 2)).integrable Prob hY)
    ((hsum.comp (· ^ 2)).integrable Prob hY) fun ω ↦ pow_le_pow_left₀ (hh_nn ω) (hle ω) 2)).trans
    (sqrt_integral_sum_sq_le s f
      (fun i hi ↦ ((hf i hi).comp (· ^ 2)).integrable Prob hY)
      (fun i hi j hj ↦ ((hf i hi).comp2 (· * ·) (hf j hj)).integrable Prob hY))

private lemma weightedLpNorm_sum_le {ι d : Type*} [Fintype d] (s : Finset ι)
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) (f : ι → d → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm μ (∑ i ∈ s, f i) p ≤ ∑ i ∈ s, weightedLpNorm μ (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedLpNorm_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (weightedLpNorm_add_le hμ (f a) (∑ i ∈ t, f i) hp).trans (add_le_add_right ih _)

private lemma one_add_pow_le_inv {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : (m : ℝ) * x < 1) :
    (1 + x) ^ m ≤ (1 - (m : ℝ) * x)⁻¹ := by
  have hpow : (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) :=
    (pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) m).trans_eq
      (Real.exp_nat_mul x m).symm
  refine hpow.trans ?_
  rw [le_inv_comm₀ (Real.exp_pos _) (sub_pos.mpr hm), ← Real.exp_neg]
  linarith [Real.add_one_le_exp (-((m : ℝ) * x))]

private lemma one_add_pow_sub_one_le_one {x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (m : ℝ) * x ≤ 1 / 2) : (1 + x) ^ m - 1 ≤ 1 := by
  have hle := one_add_pow_le_inv hx (lt_of_le_of_lt hm (by norm_num))
  have hinv : (1 - (m : ℝ) * x)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  linarith

private lemma one_add_pow_sub_one_le_two_mul {x : ℝ} (hx : 0 ≤ x) (m : ℕ)
    (hm : (m : ℝ) * x ≤ 1 / 2) : (1 + x) ^ m - 1 ≤ 2 * ((m : ℝ) * x) := by
  have hle := one_add_pow_le_inv hx (lt_of_le_of_lt hm (by norm_num))
  have h1mx : 0 < 1 - (m : ℝ) * x := by linarith
  have hinv_sub : (1 - (m : ℝ) * x)⁻¹ - 1 = (m : ℝ) * x / (1 - (m : ℝ) * x) := by
    field_simp [h1mx.ne']; ring
  have hdiv : (m : ℝ) * x / (1 - (m : ℝ) * x) ≤ 2 * ((m : ℝ) * x) := by
    rw [div_le_iff₀ h1mx]
    have hnn : 0 ≤ (m : ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx
    nlinarith
  linarith

private lemma geom_sum_step_mul (x : ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range m, x * (1 + x) ^ j = (1 + x) ^ m - 1 := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

private lemma linear_recurrence_le (u : ℕ → ℝ) (k₀ : ℕ) {r d : ℝ} (hr1 : 0 ≤ 1 + r)
    (hstep : ∀ t : ℕ, u (k₀ + t + 1) ≤ (1 + r) * u (k₀ + t) + d) :
    ∀ t : ℕ, u (k₀ + t) ≤ (1 + r) ^ t * u k₀ + d * ∑ i ∈ Finset.range t, (1 + r) ^ i := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
      rw [← Nat.add_assoc]
      have hs : (1 + r) * (d * ∑ i ∈ Finset.range t, (1 + r) ^ i) =
          d * ∑ i ∈ Finset.range t, (1 + r) ^ (i + 1) := by
        rw [← mul_assoc, mul_comm (1 + r) d, mul_assoc, Finset.mul_sum]
        exact congrArg (d * ·) (Finset.sum_congr rfl fun i _ ↦ (pow_succ' _ i).symm)
      calc u (k₀ + t + 1) ≤ (1 + r) * u (k₀ + t) + d := hstep t
        _ ≤ (1 + r) * ((1 + r) ^ t * u k₀ + d * ∑ i ∈ Finset.range t, (1 + r) ^ i) + d := by
            gcongr
        _ = (1 + r) ^ (t + 1) * u k₀ + d * (∑ i ∈ Finset.range t, (1 + r) ^ (i + 1) + 1) := by
            rw [mul_add, ← mul_assoc, ← pow_succ', hs]; ring
        _ = (1 + r) ^ (t + 1) * u k₀ + d * ∑ i ∈ Finset.range (t + 1), (1 + r) ^ i := by
            rw [Finset.sum_range_succ']; simp

private lemma weightedLpNorm_sub_self_le {𝓨 d : Type*} [Fintype d] {μ : d → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {p a₁ : ℝ} (hp : 1 ≤ p) {F : (d → ℝ) → 𝓨 → d → ℝ}
    (xStar : d → ℝ)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (u : d → ℝ) (y : 𝓨) :
    weightedLpNorm μ (F u y - u) (ENNReal.ofReal p) ≤
      (a₁ + 1) * weightedLpNorm μ (u - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have heq : F u y - u = (F u y - F xStar y) - (u - xStar) + (F xStar y - xStar) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [heq]
  have h1 := weightedLpNorm_add_le hμ ((F u y - F xStar y) - (u - xStar)) (F xStar y - xStar) hp1
  have h2 := weightedLpNorm_add_le hμ (F u y - F xStar y) (-(u - xStar)) hp1
  rw [← sub_eq_add_neg, weightedLpNorm_neg] at h2
  linarith [hLip u xStar y]

end Helpers

/-! ### 3. Transient $[0, \tau]$ and window $[k - \tau, k]$ bounds -/

section TransientBounds

/-- One-step $L^2(\Omega)$ forward growth bound for SA iterates:
$\|x_{j+1} - x^*\|_{L^2(\mu, p)} \le (1 + \alpha a_1) \|x_j - x^*\|_{L^2(\mu, p)} +
\alpha r_{\mathrm{bd}}$. -/
theorem saIter_L2_step_fwd {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ rBound α : ℝ}
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound) (hα_pos : 0 < α) (hα1 : α ≤ 1)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (x₀ : d → ℝ) (j : ℕ) :
    Real.sqrt (∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun t ↦ Y t ω) (j + 1) - xStar)
        (ENNReal.ofReal p)) ^ 2 ∂Prob) ≤
      (1 + α * a₁) * Real.sqrt (∫ ω, (weightedLpNorm μ
        (saIter F α x₀ (fun t ↦ Y t ω) j - xStar) (ENNReal.ofReal p)) ^ 2 ∂Prob) +
        α * rBound := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  let x := fun t ω ↦ saIter F α x₀ (fun s ↦ Y s ω) t
  let e := fun t ω ↦ x t ω - xStar
  let N := fun v ↦ weightedLpNorm μ v (ENNReal.ofReal p)
  have hpt (ω : Ω) : N (e (j + 1) ω) ≤
      (1 + α * a₁) * N (e j ω) + α * N (F xStar (Y j ω) - xStar) := by
    have hvec : e (j + 1) ω = (1 - α) • e j ω +
        α • (F (x j ω) (Y j ω) - F xStar (Y j ω)) + α • (F xStar (Y j ω) - xStar) := by
      ext i; simp only [e, x, saIter_succ_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
    dsimp only [N]; rw [hvec]
    have h1 := weightedLpNorm_add_le hμ
      ((1 - α) • e j ω + α • (F (x j ω) (Y j ω) - F xStar (Y j ω)))
      (α • (F xStar (Y j ω) - xStar)) hp1
    have h2 := weightedLpNorm_add_le hμ ((1 - α) • e j ω)
      (α • (F (x j ω) (Y j ω) - F xStar (Y j ω))) hp1
    rw [weightedLpNorm_smul hμ, weightedLpNorm_smul hμ, abs_of_nonneg (sub_nonneg.mpr hα1),
      abs_of_nonneg hα_pos.le] at h2
    rw [weightedLpNorm_smul hμ, abs_of_nonneg hα_pos.le] at h1
    have hL := mul_le_mul_of_nonneg_left (hLip (x j ω) xStar (Y j ω)) hα_pos.le
    have h1α : (1 - α) * N (e j ω) ≤ 1 * N (e j ω) :=
      mul_le_mul_of_nonneg_right (by linarith) (weightedLpNorm_nonneg hμ _ _)
    dsimp only [N] at h1 h2 hL h1α; linarith
  have hsqrt := L2_mono_add_of_isPrefix Prob hY
    ((isPrefix_saIter Y F α x₀ (by omega : j + 1 ≤ j + 1)).comp fun v ↦ N (v - xStar))
    ((isPrefix_saIter Y F α x₀ (by omega : j ≤ j + 1)).comp fun v ↦ (1 + α * a₁) * N (v - xStar))
    ((isPrefix_eval Y (by omega : j < j + 1)).comp fun y ↦ α * N (F xStar y - xStar))
    (fun ω ↦ weightedLpNorm_nonneg hμ _ _) hpt
  rw [L2_const_mul (by positivity : 0 ≤ 1 + α * a₁), L2_const_mul hα_pos.le] at hsqrt
  have hg_bd : Real.sqrt (∫ ω, N (F xStar (Y j ω) - xStar) ^ 2 ∂Prob) ≤ rBound :=
    (Real.sqrt_le_sqrt (hResL2 j)).trans_eq (Real.sqrt_sq hrBound)
  have hmul := mul_le_mul_of_nonneg_left hg_bd hα_pos.le
  linarith

/-- Transient $L^2$ error bound at time $\tau$ under an $L^2$-residual bound `rBound`:
for $\alpha (a_1 + 1) \tau \le 1/4$,
$\mathbb{E}[\|x_\tau - x^*\|_{\mu, p}^2] \le
((1 + \alpha a_1)^\tau \|x_0 - x^*\|_{\mu, p} + 2 \alpha \tau r_{\mathrm{bd}})^2$. -/
theorem saIter_tau_sq_le_of_resL2 {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ rBound α : ℝ} {τ : ℕ}
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound) (hα_pos : 0 < α)
    (hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 4)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (x₀ : d → ℝ) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) τ - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      ((1 + α * a₁) ^ τ * weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        2 * α * (τ : ℝ) * rBound) ^ 2 := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  let E : ℕ → ℝ := fun j ↦ Real.sqrt (∫ ω,
    (weightedLpNorm μ (saIter F α x₀ (fun t ↦ Y t ω) j - xStar) (ENNReal.ofReal p)) ^ 2 ∂Prob)
  rcases Nat.eq_zero_or_pos τ with rfl | hτpos
  · simp
  · have hα1 : α ≤ 1 := by
      have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτpos
      have h1 : 1 ≤ (a₁ + 1) * (τ : ℝ) := by nlinarith
      nlinarith
    have hrec := linear_recurrence_le E 0 (r := α * a₁) (d := α * rBound) (by positivity)
      (fun t ↦ by
        simpa [Nat.zero_add] using
          saIter_L2_step_fwd hY hμ_nn hp ha₁ hrBound hα_pos hα1 hLip hResL2 x₀ t) τ
    have hE0 : E 0 = weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) := by
      simp [E, Real.sqrt_sq (weightedLpNorm_nonneg hμ_nn _ _)]
    have hsum_le : ∑ i ∈ Finset.range τ, (1 + α * a₁) ^ i ≤ 2 * (τ : ℝ) := by
      have hpt : ∀ i ∈ Finset.range τ, (1 + α * a₁) ^ i ≤ (2 : ℝ) := fun i hi ↦ by
        have hi_le : (i : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le
        have hmx : (i : ℝ) * (α * a₁) ≤ 1 / 4 := by
          have : (i : ℝ) * (α * a₁) ≤ (τ : ℝ) * (α * (a₁ + 1)) := by gcongr; linarith
          linarith
        have hinv := one_add_pow_le_inv (mul_nonneg hα_pos.le ha₁) (by linarith)
        have h2 : (1 - (i : ℝ) * (α * a₁))⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        exact hinv.trans h2
      have hconst : ∑ _i ∈ Finset.range τ, (2 : ℝ) = 2 * (τ : ℝ) := by simp [mul_comm]
      exact (Finset.sum_le_sum hpt).trans_eq hconst
    rw [Nat.zero_add, hE0] at hrec
    have hmul : α * rBound * ∑ i ∈ Finset.range τ, (1 + α * a₁) ^ i ≤ α * rBound * (2 * τ) :=
      mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hα_pos.le hrBound)
    have hfin : E τ ≤ (1 + α * a₁) ^ τ * weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        2 * α * (τ : ℝ) * rBound := by linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq

private lemma saIter_tau_diff_le_of_pointwise {𝓨 d : Type*} [Fintype d]
    (Y : ℕ → 𝓨) {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {a₁ b₁ α : ℝ} (τ : ℕ)
    (ha₁ : 0 ≤ a₁) (hα_pos : 0 < α)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (x₀ : d → ℝ) :
    weightedLpNorm μ (saIter F α x₀ Y τ - x₀) (ENNReal.ofReal p) ≤
      ((1 + α * (a₁ + 1)) ^ τ - 1) *
        (weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hA1_pos : 0 < a₁ + 1 := by linarith
  let u : ℕ → ℝ := fun j ↦ weightedLpNorm μ (saIter F α x₀ Y j) (ENNReal.ofReal p)
  have hF_bd (x : d → ℝ) (y : 𝓨) :
      weightedLpNorm μ (F x y) (ENNReal.ofReal p) ≤
        a₁ * weightedLpNorm μ x (ENNReal.ofReal p) + b₁ := by
    have h1 := weightedLpNorm_add_le hμ_nn (F x y - F 0 y) (F 0 y) hp1
    rw [sub_add_cancel] at h1
    have h2 := hLip x 0 y; rw [sub_zero] at h2; linarith [hb₁_bd y]
  have hdiff (j : ℕ) :
      weightedLpNorm μ (saIter F α x₀ Y (j + 1) - saIter F α x₀ Y j) (ENNReal.ofReal p) ≤
        α * ((a₁ + 1) * (u j + b₁ / (a₁ + 1))) := by
    have heq : saIter F α x₀ Y (j + 1) - saIter F α x₀ Y j =
        α • (F (saIter F α x₀ Y j) (Y j) - saIter F α x₀ Y j) := by
      ext i; simp only [saIter_succ_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, weightedLpNorm_smul hμ_nn, abs_of_nonneg hα_pos.le]
    have htri := weightedLpNorm_add_le hμ_nn
      (F (saIter F α x₀ Y j) (Y j)) (-saIter F α x₀ Y j) hp1
    rw [← sub_eq_add_neg, weightedLpNorm_neg] at htri
    have hf := hF_bd (saIter F α x₀ Y j) (Y j)
    rw [show (a₁ + 1) * (u j + b₁ / (a₁ + 1)) = (a₁ + 1) * u j + b₁ by field_simp [hA1_pos.ne']]
    refine mul_le_mul_of_nonneg_left ?_ hα_pos.le
    change weightedLpNorm μ (F (saIter F α x₀ Y j) (Y j) - saIter F α x₀ Y j)
      (ENNReal.ofReal p) ≤ (a₁ + 1) * u j + b₁
    linarith
  have hu_pow (j : ℕ) :
      u j + b₁ / (a₁ + 1) ≤ (1 + α * (a₁ + 1)) ^ j * (u 0 + b₁ / (a₁ + 1)) := by
    induction j with
    | zero => simp
    | succ j ih =>
        have hadd := weightedLpNorm_add_le hμ_nn (saIter F α x₀ Y j)
          (saIter F α x₀ Y (j + 1) - saIter F α x₀ Y j) hp1
        rw [add_sub_cancel] at hadd
        have hrec : u (j + 1) + b₁ / (a₁ + 1) ≤ (1 + α * (a₁ + 1)) * (u j + b₁ / (a₁ + 1)) := by
          have := hdiff j; linarith
        exact hrec.trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq
          (by rw [pow_succ', mul_assoc]))
  have htele : saIter F α x₀ Y τ - x₀ =
      ∑ j ∈ Finset.range τ, (saIter F α x₀ Y (j + 1) - saIter F α x₀ Y j) := by
    rw [Finset.sum_range_sub (fun j ↦ saIter F α x₀ Y j) τ, saIter_zero]
  rw [htele]
  calc weightedLpNorm μ (∑ j ∈ Finset.range τ,
          (saIter F α x₀ Y (j + 1) - saIter F α x₀ Y j)) (ENNReal.ofReal p)
      ≤ ∑ j ∈ Finset.range τ, α * ((a₁ + 1) * (u j + b₁ / (a₁ + 1))) :=
        (weightedLpNorm_sum_le (Finset.range τ) hμ_nn _ hp1).trans
          (Finset.sum_le_sum fun j _ ↦ hdiff j)
    _ ≤ ∑ j ∈ Finset.range τ, α * ((a₁ + 1) * ((1 + α * (a₁ + 1)) ^ j *
          (u 0 + b₁ / (a₁ + 1)))) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hu_pow j) hA1_pos.le) hα_pos.le
    _ = ((1 + α * (a₁ + 1)) ^ τ - 1) * (u 0 + b₁ / (a₁ + 1)) := by
        rw [← geom_sum_step_mul (α * (a₁ + 1)) τ, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Pointwise deterministic transient error bound at time $\tau$ under Lipschitz and
boundedness conditions `‖F x₁ y - F x₂ y‖ ≤ a₁ ‖x₁ - x₂‖` and `‖F 0 y‖ ≤ b₁`: for
$\alpha (a_1 + 1) \tau \le 1/2$,
$\|x_\tau - x^*\|_{\mu, p} \le \|x_0 - x^*\|_{\mu, p} + \|x_0\|_{\mu, p} + b_1 / (a_1 + 1)$. -/
theorem saIter_tau_norm_le_of_pointwise {𝓨 d : Type*} [Fintype d]
    (Y : ℕ → 𝓨)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ b₁ α : ℝ} {τ : ℕ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hα_pos : 0 < α)
    (hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (x₀ : d → ℝ) :
    weightedLpNorm μ (saIter F α x₀ Y τ - xStar) (ENNReal.ofReal p) ≤
      weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hA1_pos : 0 < a₁ + 1 := by linarith
  have hdiff := saIter_tau_diff_le_of_pointwise Y hμ hp τ ha₁ hα_pos hLip hb₁_bd x₀
  have hpow := one_add_pow_sub_one_le_one (mul_nonneg hα_pos.le hA1_pos.le) τ (by linarith)
  have hτ_diff : weightedLpNorm μ (saIter F α x₀ Y τ - x₀) (ENNReal.ofReal p) ≤
      weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1) :=
    hdiff.trans ((mul_le_mul_of_nonneg_right hpow
      (add_nonneg (weightedLpNorm_nonneg hμ_nn _ _) (div_nonneg hb₁ hA1_pos.le))).trans_eq
      (one_mul _))
  have hsplit : saIter F α x₀ Y τ - xStar = (saIter F α x₀ Y τ - x₀) + (x₀ - xStar) := by abel
  have htri := hsplit ▸ weightedLpNorm_add_le hμ_nn (saIter F α x₀ Y τ - x₀) (x₀ - xStar) hp1
  linarith

/-- Sharp squared transient error bound at time $\tau$ under pointwise `(a₁, b₁)` bounds. -/
theorem saIter_tau_sq_le_of_pointwise {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ b₁ α : ℝ} {τ : ℕ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hα_pos : 0 < α)
    (hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (x₀ : d → ℝ) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) τ - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  exact (integral_mono (integrable_sq_weightedLpNorm_saIter_sub hY F α x₀ xStar μ p τ)
    (integrable_const _) fun ω ↦ pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_nn _ _)
      (saIter_tau_norm_le_of_pointwise (fun j ↦ Y j ω) hμ hp ha₁ hb₁ hα_pos hα_small hLip hb₁_bd
        x₀) 2).trans_eq (by simp)

/-- Small-stepsize sharpening of `saIter_tau_norm_le_of_pointwise` replacing $b_1 / (a_1 + 1)$
with $2 \alpha \tau b_1$ via $(1 + \alpha(a_1+1))^\tau - 1 \le 2 \alpha (a_1+1) \tau$ when
$\alpha (a_1 + 1) \tau \le 1/2$. -/
theorem saIter_tau_norm_le_of_pointwise_small {𝓨 d : Type*} [Fintype d]
    (Y : ℕ → 𝓨)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ b₁ α : ℝ} {τ : ℕ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hα_pos : 0 < α)
    (hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (x₀ : d → ℝ) :
    weightedLpNorm μ (saIter F α x₀ Y τ - xStar) (ENNReal.ofReal p) ≤
      weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + 2 * α * (τ : ℝ) * b₁ := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hA1_pos : 0 < a₁ + 1 := by linarith
  have hdiff := saIter_tau_diff_le_of_pointwise Y hμ hp τ ha₁ hα_pos hLip hb₁_bd x₀
  have hpow1 := one_add_pow_sub_one_le_one (mul_nonneg hα_pos.le hA1_pos.le) τ (by linarith)
  have hpow2 := one_add_pow_sub_one_le_two_mul (mul_nonneg hα_pos.le hA1_pos.le) τ (by linarith)
  have hx₀_le : ((1 + α * (a₁ + 1)) ^ τ - 1) * weightedLpNorm μ x₀ (ENNReal.ofReal p) ≤
      weightedLpNorm μ x₀ (ENNReal.ofReal p) :=
    (mul_le_mul_of_nonneg_right hpow1 (weightedLpNorm_nonneg hμ_nn _ _)).trans_eq (one_mul _)
  have hb_le : ((1 + α * (a₁ + 1)) ^ τ - 1) * (b₁ / (a₁ + 1)) ≤ 2 * α * (τ : ℝ) * b₁ := by
    have hmul := mul_le_mul_of_nonneg_right hpow2 (div_nonneg hb₁ hA1_pos.le)
    refine hmul.trans_eq ?_
    field_simp [hA1_pos.ne']
  have hsplit : saIter F α x₀ Y τ - xStar = (saIter F α x₀ Y τ - x₀) + (x₀ - xStar) := by abel
  have htri := hsplit ▸ weightedLpNorm_add_le hμ_nn (saIter F α x₀ Y τ - x₀) (x₀ - xStar) hp1
  rw [mul_add] at hdiff
  linarith

/-- Small-stepsize squared transient bound at time $\tau$ with $2 \alpha \tau b_1$ offset. -/
theorem saIter_tau_sq_le_of_pointwise_small {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ b₁ α : ℝ} {τ : ℕ}
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (hα_pos : 0 < α)
    (hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (x₀ : d → ℝ) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) τ - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + 2 * α * (τ : ℝ) * b₁) ^ 2 := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  exact (integral_mono (integrable_sq_weightedLpNorm_saIter_sub hY F α x₀ xStar μ p τ)
    (integrable_const _) fun ω ↦ pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_nn _ _)
      (saIter_tau_norm_le_of_pointwise_small (fun j ↦ Y j ω) hμ hp ha₁ hb₁ hα_pos hα_small hLip
        hb₁_bd x₀) 2).trans_eq (by simp)

/-- Sliding-window $[k - \tau, k]$ $L^2$ comparability and drift-difference bounds:
when $\alpha (a_1 + 1) \tau \le 1 / 456$ and $1 \le \tau \le k$,
$\|x_{k-\tau} - x^*\|_{L^2} \le \frac{6}{5} \|x_k - x^*\|_{L^2} + 2 \alpha \tau r_{\mathrm{bd}}$
and $\|x_k - x_{k-\tau}\|_{L^2} \le \frac{3}{2} \alpha \tau (a_1 + 1) \|x_k - x^*\|_{L^2} +
2 \alpha \tau r_{\mathrm{bd}}$. -/
theorem saIter_window_L2_diff_le {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨] [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y)
    {μ : d → ℝ} (hμ_nn : ∀ i, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ} {a₁ rBound α : ℝ} {τ k : ℕ}
    (hτ : 1 ≤ τ) (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound) (hα_pos : 0 < α) (hk : τ ≤ k)
    (hαA₁τ : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 456)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (x₀ : d → ℝ) :
    let x := fun j ω ↦ saIter F α x₀ (fun t ↦ Y t ω) j
    let N := fun v ↦ weightedLpNorm μ v (ENNReal.ofReal p)
    let E := fun j ↦ Real.sqrt (∫ ω, N (x j ω - xStar) ^ 2 ∂Prob)
    E (k - τ) ≤ (6 / 5 : ℝ) * E k + 2 * α * (τ : ℝ) * rBound ∧
      Real.sqrt (∫ ω, N (x k ω - x (k - τ) ω) ^ 2 ∂Prob) ≤
        (3 / 2 : ℝ) * α * (τ : ℝ) * (a₁ + 1) * E k + 2 * α * (τ : ℝ) * rBound := by
  intro x N E
  have hp1_en : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  set A₁ : ℝ := a₁ + 1
  have hA₁ : 1 ≤ A₁ := by linarith
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hαA₁ : α * A₁ ≤ 1 / 456 := by nlinarith
  have hα1 : α ≤ 1 := by nlinarith
  let e := fun j ω ↦ x j ω - xStar
  let r : 𝓨 → ℝ := fun y ↦ N (F xStar y - xStar)
  have hF_x_lip := weightedLpNorm_sub_self_le hμ_nn hp xStar hLip
  have hE_step_fwd (j : ℕ) : E (j + 1) ≤ (1 + α * A₁) * E j + α * rBound := by
    have h1 := saIter_L2_step_fwd hY hμ_nn hp ha₁ hrBound hα_pos hα1 hLip hResL2 x₀ j
    have h2 : (1 + α * a₁) * E j ≤ (1 + α * A₁) * E j :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact h1.trans (add_le_add h2 le_rfl)
  have hE_step_bwd {j : ℕ} (hj : j < k) : E j ≤ E (j + 1) + α * A₁ * E j + α * rBound := by
    let f : Ω → ℝ := fun ω ↦ N (e (j + 1) ω)
    let g₁ : Ω → ℝ := fun ω ↦ α * A₁ * N (e j ω)
    let g₂ : Ω → ℝ := fun ω ↦ α * r (Y j ω)
    have hpt (ω : Ω) : N (e j ω) ≤ f ω + (g₁ ω + g₂ ω) := by
      have heq : e j ω = e (j + 1) ω - α • (F (x j ω) (Y j ω) - x j ω) := by
        ext i; simp only [e, x, saIter_succ_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      have h1 := weightedLpNorm_add_le hμ_nn (e (j + 1) ω)
        (-(α • (F (x j ω) (Y j ω) - x j ω))) hp1_en
      rw [← sub_eq_add_neg, weightedLpNorm_neg, weightedLpNorm_smul hμ_nn,
        abs_of_nonneg hα_pos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left (hF_x_lip (x j ω) (Y j ω)) hα_pos.le
      dsimp only [f, g₁, g₂, e, r, N] at h1 ⊢; linarith
    have pxj1 := isPrefix_saIter Y F α x₀ (by omega : j + 1 ≤ k + 1)
    have pxj := isPrefix_saIter Y F α x₀ (by omega : j ≤ k + 1)
    have pyj := isPrefix_eval Y (by omega : j < k + 1)
    have pf : IsPrefix Y (k + 1) f := pxj1.comp fun v ↦ N (v - xStar)
    have pg1 : IsPrefix Y (k + 1) g₁ := pxj.comp fun v ↦ α * A₁ * N (v - xStar)
    have pg2 : IsPrefix Y (k + 1) g₂ := pyj.comp fun y ↦ α * r y
    have hs1 := L2_mono_add_of_isPrefix Prob hY (pxj.comp fun v ↦ N (v - xStar))
      pf (pg1.comp2 (· + ·) pg2) (fun ω ↦ weightedLpNorm_nonneg hμ_nn _ _) hpt
    have hs2 := L2_mono_add_of_isPrefix Prob hY (pg1.comp2 (· + ·) pg2) pg1 pg2
      (fun ω ↦ add_nonneg (mul_nonneg (by positivity) (weightedLpNorm_nonneg hμ_nn _ _))
        (mul_nonneg hα_pos.le (weightedLpNorm_nonneg hμ_nn _ _))) (fun _ ↦ le_rfl)
    rw [L2_const_mul (by positivity : 0 ≤ α * A₁), L2_const_mul hα_pos.le] at hs2
    have hr_bd : Real.sqrt (∫ ω, r (Y j ω) ^ 2 ∂Prob) ≤ rBound :=
      (Real.sqrt_le_sqrt (hResL2 j)).trans_eq (Real.sqrt_sq hrBound)
    have hmul : α * Real.sqrt (∫ ω, r (Y j ω) ^ 2 ∂Prob) ≤ α * rBound :=
      mul_le_mul_of_nonneg_left hr_bd hα_pos.le
    change E j ≤ E (j + 1) + α * A₁ * E j + α * rBound
    have hf_eq : Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) = E (j + 1) := rfl
    linarith
  have hE_win_fwd (m : ℕ) (hm : m ≤ τ) :
      E (k - τ + m) ≤ (5 / 4 : ℝ) * E (k - τ) + (5 / 4 : ℝ) * α * (τ : ℝ) * rBound := by
    have hind := linear_recurrence_le E (k - τ) (r := α * A₁) (d := α * rBound) (by positivity)
      (fun t ↦ by rw [Nat.add_assoc]; exact hE_step_fwd (k - τ + t)) m
    have hpow54 {t : ℕ} (ht : t ≤ τ) : (1 + α * A₁) ^ t ≤ (5 / 4 : ℝ) := by
      have hmx : (t : ℝ) * (α * A₁) ≤ 1 / 456 := by
        have ht_le : (t : ℝ) ≤ (τ : ℝ) := by exact_mod_cast ht
        nlinarith [mul_nonneg hα_pos.le (zero_le_one.trans hA₁)]
      have hinv := one_add_pow_le_inv (mul_nonneg hα_pos.le (zero_le_one.trans hA₁))
        (lt_of_le_of_lt hmx (by norm_num))
      have h2 : (1 - (t : ℝ) * (α * A₁))⁻¹ ≤ (5 / 4 : ℝ) := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      exact hinv.trans h2
    have hsum54 : ∑ i ∈ Finset.range m, (1 + α * A₁) ^ i ≤ (5 / 4 : ℝ) * (τ : ℝ) := by
      calc ∑ i ∈ Finset.range m, (1 + α * A₁) ^ i
          ≤ ∑ _i ∈ Finset.range m, (5 / 4 : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ hpow54 (le_trans (Finset.mem_range.mp hi).le hm)
        _ = (m : ℝ) * (5 / 4 : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 / 4 : ℝ) * (τ : ℝ) := by rw [mul_comm]; gcongr
    have h2 : (1 + α * A₁) ^ m * E (k - τ) ≤ (5 / 4 : ℝ) * E (k - τ) :=
      mul_le_mul_of_nonneg_right (hpow54 hm) (Real.sqrt_nonneg _)
    have h3 : α * rBound * ∑ i ∈ Finset.range m, (1 + α * A₁) ^ i ≤
        (5 / 4 : ℝ) * α * (τ : ℝ) * rBound := by
      calc α * rBound * ∑ i ∈ Finset.range m, (1 + α * A₁) ^ i
          ≤ α * rBound * ((5 / 4 : ℝ) * (τ : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum54 (mul_nonneg hα_pos.le hrBound)
        _ = (5 / 4 : ℝ) * α * (τ : ℝ) * rBound := by ring
    linarith
  have hE_bwd : E (k - τ) ≤ (6 / 5 : ℝ) * E k + 2 * α * (τ : ℝ) * rBound := by
    have hstep_m (m : ℕ) (hm : m ∈ Finset.range τ) :
        E (k - τ + m) - E (k - τ + (m + 1)) ≤
          α * A₁ * ((5 / 4 : ℝ) * E (k - τ) + (5 / 4 : ℝ) * α * (τ : ℝ) * rBound) +
            α * rBound := by
      have hm_lt : m < τ := Finset.mem_range.mp hm
      have hb := hE_step_bwd (j := k - τ + m) (by have hk' := Nat.sub_add_cancel hk; omega)
      have hmul := mul_le_mul_of_nonneg_left (hE_win_fwd m hm_lt.le) (by positivity : 0 ≤ α * A₁)
      rw [Nat.add_assoc] at hb; linarith
    have htele : E (k - τ) - E k =
        ∑ m ∈ Finset.range τ, (E (k - τ + m) - E (k - τ + (m + 1))) := by
      rw [Finset.sum_range_sub' (fun m ↦ E (k - τ + m)) τ, Nat.add_zero, Nat.sub_add_cancel hk]
    have hs := (Finset.sum_le_sum hstep_m).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
    rw [← htele] at hs
    have hc1 : (5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) * E (k - τ) ≤ (1 / 100 : ℝ) * E (k - τ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    have hc2 : ((5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) + 1) * (α * (τ : ℝ) * rBound) ≤
        (101 / 100 : ℝ) * (α * (τ : ℝ) * rBound) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hsum_le : E (k - τ) - E k ≤ (5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) * E (k - τ) +
        ((5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) + 1) * (α * (τ : ℝ) * rBound) := by
      calc E (k - τ) - E k ≤ _ := hs
        _ = (5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) * E (k - τ) +
              ((5 / 4 : ℝ) * (α * A₁ * (τ : ℝ)) + 1) * (α * (τ : ℝ) * rBound) := by ring
    have hEk_nn : 0 ≤ E k := Real.sqrt_nonneg _
    have har_nn : 0 ≤ α * (τ : ℝ) * rBound := by positivity
    linarith
  refine ⟨hE_bwd, ?_⟩
  have hE_win (m : ℕ) (hm : m ≤ τ) :
      E (k - τ + m) ≤ (3 / 2 : ℝ) * E k + 4 * α * (τ : ℝ) * rBound := by
    have hr_nn : 0 ≤ α * (τ : ℝ) * rBound := by positivity
    linarith [hE_win_fwd m hm]
  let term : ℕ → Ω → ℝ := fun m ω ↦ α * (A₁ * N (e (k - τ + m) ω) + r (Y (k - τ + m) ω))
  have hpt (ω : Ω) : N (x k ω - x (k - τ) ω) ≤ ∑ m ∈ Finset.range τ, term m ω := by
    have htele : x k ω - x (k - τ) ω =
        ∑ m ∈ Finset.range τ, (x (k - τ + m + 1) ω - x (k - τ + m) ω) := by
      have hs := Finset.sum_range_sub (fun m ↦ x (k - τ + m) ω) τ
      simp only [Nat.add_zero, Nat.sub_add_cancel hk] at hs
      exact hs.symm.trans (Finset.sum_congr rfl fun m _ ↦ by rw [Nat.add_assoc])
    rw [htele]
    refine (weightedLpNorm_sum_le (Finset.range τ) hμ_nn _ hp1_en).trans
      (Finset.sum_le_sum fun m _ ↦ ?_)
    have hstep : x (k - τ + m + 1) ω - x (k - τ + m) ω =
        α • (F (x (k - τ + m) ω) (Y (k - τ + m) ω) - x (k - τ + m) ω) := by
      ext i; simp only [x, saIter_succ_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hstep, weightedLpNorm_smul hμ_nn, abs_of_nonneg hα_pos.le]
    exact mul_le_mul_of_nonneg_left (hF_x_lip (x (k - τ + m) ω) (Y (k - τ + m) ω)) hα_pos.le
  have hmink := L2_mono_sum_of_isPrefix Prob hY (Finset.range τ)
    (((isPrefix_saIter Y F α x₀ (by omega : k ≤ k + 1)).comp2 (· - ·)
      (isPrefix_saIter Y F α x₀ (by omega : k - τ ≤ k + 1))).comp N)
    (fun m hm ↦ (isPrefix_saIter Y F α x₀
      (by have hm_lt := Finset.mem_range.mp hm; have hk' := Nat.sub_add_cancel hk; omega :
        k - τ + m ≤ k + 1)).comp2
      (fun u y ↦ α * (A₁ * N (u - xStar) + r y))
      (isPrefix_eval Y
        (by have hm_lt := Finset.mem_range.mp hm; have hk' := Nat.sub_add_cancel hk; omega :
          k - τ + m < k + 1)))
    (fun ω ↦ weightedLpNorm_nonneg hμ_nn _ _) hpt
  have hterm_norm (m : ℕ) (hm : m ∈ Finset.range τ) :
      Real.sqrt (∫ ω, term m ω ^ 2 ∂Prob) ≤
        α * (A₁ * ((3 / 2 : ℝ) * E k + 4 * α * (τ : ℝ) * rBound) + rBound) := by
    have hm_lt : m < τ := Finset.mem_range.mp hm
    have hk' := Nat.sub_add_cancel hk
    have pxm := isPrefix_saIter Y F α x₀ (by omega : k - τ + m ≤ k + 1)
    have pym := isPrefix_eval Y (by omega : k - τ + m < k + 1)
    have hs := L2_mono_add_of_isPrefix Prob hY
      (pxm.comp2 (fun u y ↦ A₁ * N (u - xStar) + r y) pym)
      (pxm.comp fun u ↦ A₁ * N (u - xStar)) (pym.comp r)
      (fun ω ↦ add_nonneg (mul_nonneg (by positivity) (weightedLpNorm_nonneg hμ_nn _ _))
        (weightedLpNorm_nonneg hμ_nn _ _)) (fun _ ↦ le_rfl)
    rw [L2_const_mul (zero_le_one.trans hA₁)] at hs
    have hs2 : Real.sqrt (∫ ω, r (Y (k - τ + m) ω) ^ 2 ∂Prob) ≤ rBound :=
      (Real.sqrt_le_sqrt (hResL2 (k - τ + m))).trans_eq (Real.sqrt_sq hrBound)
    have hAE := mul_le_mul_of_nonneg_left (hE_win m hm_lt.le) (zero_le_one.trans hA₁)
    change Real.sqrt (∫ ω, (α * (A₁ * N (e (k - τ + m) ω) + r (Y (k - τ + m) ω))) ^ 2 ∂Prob) ≤ _
    rw [L2_const_mul hα_pos.le]
    exact mul_le_mul_of_nonneg_left (hs.trans (by linarith)) hα_pos.le
  have hsum_bd :
      ∑ m ∈ Finset.range τ, Real.sqrt (∫ ω, term m ω ^ 2 ∂Prob) ≤
        (τ : ℝ) * (α * (A₁ * ((3 / 2 : ℝ) * E k + 4 * α * (τ : ℝ) * rBound) + rBound)) :=
    (Finset.sum_le_sum hterm_norm).trans_eq (by simp)
  dsimp only [term] at hsum_bd
  have halg : (τ : ℝ) * (α * (A₁ * ((3 / 2 : ℝ) * E k + 4 * α * (τ : ℝ) * rBound) + rBound)) =
      (3 / 2 : ℝ) * α * (τ : ℝ) * A₁ * E k +
        (4 * (α * A₁ * (τ : ℝ)) + 1) * (α * (τ : ℝ) * rBound) := by ring
  have htail : (4 * (α * A₁ * (τ : ℝ)) + 1) * (α * (τ : ℝ) * rBound) ≤
      2 * (α * (τ : ℝ) * rBound) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end TransientBounds

end Papers.arxiv_2106_12729

end
