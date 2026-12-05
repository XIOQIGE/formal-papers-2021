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

public import Papers.arxiv_2106_12729.MarkovianSATransient

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Markovian Stochastic Approximation in Weighted $\ell_p$ Norms

Finite-sample convergence bounds for constant-stepsize Markovian stochastic approximation
$x_{k+1} = x_k + \alpha (F(x_k, Y_k) - x_k)$ under weighted $\ell_p$-norm ($p \ge 2$)
contraction of $\bar{F}(x) = \mathbb{E}_{Y \sim \kappa_Y}[F(x, Y)]$, proved via the First
Approach using $(p - 1)$-smoothness of $W(x) = \frac{1}{2} \|x\|_{\mu, p}^2$ under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_general`,
  `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_general_sharp`,
  `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_general_full`: general $L^2$-residual +
  mixing-bias drift bounds for any lag $\tau \ge 1$ (with sharp variance constant `18` as well as
  Theorem 2.1 constant `228`).
* `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_with_lag`,
  `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_with_lag_sharp`,
  `Papers.arxiv_2106_12729.saIter_weightedLp_sq_bound_with_lag_small`: arbitrary-lag pointwise
  total-variation bounds under `M_Y.maxTvDist κ τ ≤ α`.
* `Papers.arxiv_2106_12729.chen2021_lyapunov_thm_2_1`: weighted-$\ell_p$ Theorem 2.1 of
  Chen–Maguluri–Shakkottai (`\label{thm:chen}`, `appendix.tex:238-259`), guarded by `2 ≤ p` and
  `1 ≤ M_Y.mixingTime κ_Y α`.

## Source correspondence

Corresponds to `appendix.tex` (`arXiv:2106.12729v1`):
* Appendix A.6.1 (`\label{pf:thm:main}`, First Approach, `appendix.tex:223-235`):
  `saIter_weightedLp_sq_bound_general`, `saIter_weightedLp_sq_bound_general_sharp`,
  `saIter_weightedLp_sq_bound_general_full`, `saIter_weightedLp_sq_bound_with_lag`,
  `saIter_weightedLp_sq_bound_with_lag_sharp`, `saIter_weightedLp_sq_bound_with_lag_small`.
* Appendix A.6.1 (`\label{thm:chen}`, `appendix.tex:238-259`): `chen2021_lyapunov_thm_2_1`.

## Formalization Notes

In `appendix.tex`, the hypotheses omit the lower bound $p \ge 2$ required
for $(p - 1)$-smoothness of $\frac{1}{2}\|\cdot\|_{\mu, p}^2$ (and omit the explicit lag guard
$t_\alpha(\mathcal{MC}_Y) \ge 1$ under which $\alpha t_\alpha \le \cdots$ controls $\alpha$
and yields a nonzero asymptotic variance floor). Both `2 ≤ p` and `1 ≤ τ` are enforced as
explicit hypotheses here. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Filter Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Finite-horizon measurability, $L^2(\Omega)$ inequalities, and conditional mixing -/

section Helpers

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
  | zero => rw [saIter_zero]; rfl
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
      calc ∫ ω, (f ω - t * g ω) ^ 2 ∂Prob
          = ∫ ω, (f ω ^ 2 - 2 * t * (f ω * g ω)) + t ^ 2 * g ω ^ 2 ∂Prob :=
            integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by ring)
        _ = ∫ ω, f ω ^ 2 - 2 * t * (f ω * g ω) ∂Prob + ∫ ω, t ^ 2 * g ω ^ 2 ∂Prob :=
            integral_add (hf_int.sub (hfg_int.const_mul (2 * t))) (hg_int.const_mul (t ^ 2))
        _ = (A - ∫ ω, 2 * t * (f ω * g ω) ∂Prob) + ∫ ω, t ^ 2 * g ω ^ 2 ∂Prob := by
            rw [integral_sub hf_int (hfg_int.const_mul (2 * t))]
        _ = A - 2 * t * B + t ^ 2 * C := by
            rw [integral_const_mul (2 * t), integral_const_mul (t ^ 2)]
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

private lemma integral_mul_le_L2_of_isPrefix {Ω 𝓨 : Type*} {mΩ : MeasurableSpace Ω}
    [Finite 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨] [Nonempty 𝓨]
    {ℱ : Filtration ℕ mΩ} (Prob : Measure Ω) [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} (hY : Adapted ℱ Y) {m : ℕ} {f g : Ω → ℝ}
    (hf : IsPrefix Y m f) (hg : IsPrefix Y m g) :
    ∫ ω, f ω * g ω ∂Prob ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g ω ^ 2 ∂Prob) :=
  (le_abs_self _).trans (abs_integral_mul_le_sqrt_mul_sqrt
    ((hf.comp (· ^ 2)).integrable Prob hY) ((hg.comp (· ^ 2)).integrable Prob hY)
    ((hf.comp2 (· * ·) hg).integrable Prob hY))

private lemma weightedLpNorm_sum_le {ι d : Type*} [Fintype d] (s : Finset ι)
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) (f : ι → d → ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    weightedLpNorm μ (∑ i ∈ s, f i) p ≤ ∑ i ∈ s, weightedLpNorm μ (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedLpNorm_zero]
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (weightedLpNorm_add_le hμ (f a) (∑ i ∈ t, f i) hp).trans (add_le_add_right ih _)

private lemma integral_stochasticMatrixKernel_pow_apply {𝓨 : Type*}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y) (τ : ℕ) (y₀ : 𝓨) (f : 𝓨 → ℝ) :
    ∫ y, f y ∂((stochasticMatrixKernel M_Y hM.nonneg hM.row_sum ^ τ) y₀) =
      ∑ y : 𝓨, (M_Y ^ τ) y₀ y * f y := by
  let κ := stochasticMatrixKernel M_Y hM.nonneg hM.row_sum
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul]
  congr 1
  have hreal : ((κ ^ τ) y₀).real {y} = ((κ ^ τ).toMatrix y₀ y : ℝ) := by
    rw [Measure.real, ← Kernel.coe_toMatrix_apply, ENNReal.coe_toReal]
  have hmat : NNReal.toRealHom.mapMatrix κ.toMatrix = M_Y := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, NNReal.coe_toRealHom,
      Kernel.toMatrix_apply, κ, stochasticMatrixKernel_apply_singleton]
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hM.nonneg a b)]
  have hpow : ((κ ^ τ).toMatrix y₀ y : ℝ) = (M_Y ^ τ) y₀ y := by
    rw [Kernel.toMatrix_pow]
    have hm := congrArg (fun M : Matrix 𝓨 𝓨 ℝ ↦ M y₀ y)
      ((map_pow NNReal.toRealHom.mapMatrix κ.toMatrix τ).trans (by rw [hmat]))
    simpa [RingHom.mapMatrix_apply, Matrix.map_apply, NNReal.coe_toRealHom] using hm
  exact hreal.trans hpow

private lemma mixing_bias_tv_bound {𝓨 d : Type*} [Fintype 𝓨] [DecidableEq 𝓨] [Nonempty 𝓨]
    [Fintype d] {M_Y : Matrix 𝓨 𝓨 ℝ} (κ : 𝓨 → ℝ)
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p γ_c a₁ b₁ α : ℝ} (hp : 1 ≤ p)
    (hγc : γ_c ≤ 1)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁ : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    {τ : ℕ} (hTv : M_Y.maxTvDist κ τ ≤ α) (y₀ : 𝓨) (x : d → ℝ) :
    weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
      (ENNReal.ofReal p) ≤
      α * (2 * (a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
        2 * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁)) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have hF_pt (y : 𝓨) :
      weightedLpNorm μ (F x y - expectedSAOp κ F x) (ENNReal.ofReal p) ≤
        (a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
          ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) := by
    have hdecomp : F x y - expectedSAOp κ F x =
        (F x y - F xStar y) + (F xStar y - F 0 y) + F 0 y -
          (expectedSAOp κ F x - expectedSAOp κ F xStar) - xStar := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply, hFix]; ring
    rw [hdecomp]
    have h1 := weightedLpNorm_add_le hμ
      ((F x y - F xStar y) + (F xStar y - F 0 y) + F 0 y -
        (expectedSAOp κ F x - expectedSAOp κ F xStar)) (-xStar) hp1
    have h2 := weightedLpNorm_add_le hμ
      ((F x y - F xStar y) + (F xStar y - F 0 y) + F 0 y)
      (-(expectedSAOp κ F x - expectedSAOp κ F xStar)) hp1
    have h3 := weightedLpNorm_add_le hμ
      ((F x y - F xStar y) + (F xStar y - F 0 y)) (F 0 y) hp1
    have h4 := weightedLpNorm_add_le hμ (F x y - F xStar y) (F xStar y - F 0 y) hp1
    simp only [← sub_eq_add_neg, weightedLpNorm_neg] at h1 h2
    have hL2 := hLip xStar 0 y
    rw [sub_zero] at hL2
    have hL4 := (hContr x xStar).trans (mul_le_mul_of_nonneg_right hγc
      (weightedLpNorm_nonneg hμ (x - xStar) (ENNReal.ofReal p)))
    have ha1_pos : a₁ * weightedLpNorm μ xStar (ENNReal.ofReal p) ≤
        (a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) := by
      have hxnn := weightedLpNorm_nonneg hμ xStar (ENNReal.ofReal p); linarith
    linarith [hLip x xStar y, hb₁ y]
  have hsum_abs : ∑ y : 𝓨, |(M_Y ^ τ) y₀ y - κ y| ≤ 2 * α := by
    have htv : tvDistVec ((M_Y ^ τ) y₀) κ ≤ α :=
      ((Finset.le_sup' (fun z : 𝓨 ↦ tvDistVec ((M_Y ^ τ) z) κ) (Finset.mem_univ y₀)).trans_eq
        (Matrix.maxTvDist_eq_sup' M_Y κ τ).symm).trans hTv
    rw [tvDistVec_apply] at htv; linarith
  have hR_nn : 0 ≤ (a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
      ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) :=
    (weightedLpNorm_nonneg hμ _ _).trans (hF_pt (Classical.arbitrary 𝓨))
  calc weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
        (ENNReal.ofReal p)
      ≤ ∑ y : 𝓨, |(M_Y ^ τ) y₀ y - κ y| *
          weightedLpNorm μ (F x y - expectedSAOp κ F x) (ENNReal.ofReal p) :=
        (weightedLpNorm_sum_le Finset.univ hμ _ hp1).trans_eq
          (Finset.sum_congr rfl fun y _ ↦ weightedLpNorm_smul hμ _ _ _)
    _ ≤ (∑ y : 𝓨, |(M_Y ^ τ) y₀ y - κ y|) *
          ((a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
            ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hF_pt y) (abs_nonneg _)
    _ ≤ (2 * α) * ((a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
          ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁)) :=
        mul_le_mul_of_nonneg_right hsum_abs hR_nn
    _ = α * (2 * (a₁ + 1) * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) +
          2 * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁)) := by ring

private lemma condExp_mixing_identity {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsFiniteMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    (μ : d → ℝ) (p : ℝ) (F : (d → ℝ) → 𝓨 → d → ℝ) (α : ℝ) (x₀ xStar : d → ℝ)
    {τ k : ℕ} (hk : τ ≤ k) :
    let x := fun j ω ↦ saIter F α x₀ (fun t ↦ Y t ω) j
    let e := fun j ω ↦ x j ω - xStar
    let Fbar := expectedSAOp κ F
    ∫ ω, ∑ i : d, lyapGrad μ p (e (k - τ) ω) i *
        (F (x (k - τ) ω) (Y k ω) i - Fbar (x (k - τ) ω) i) ∂Prob =
      ∫ ω, ∑ i : d, lyapGrad μ p (e (k - τ) ω) i *
        (∑ y : 𝓨, ((M_Y ^ τ) (Y (k - τ) ω) y - κ y) •
          (F (x (k - τ) ω) y - Fbar (x (k - τ) ω))) i ∂Prob := by
  intro x e Fbar
  have : Nonempty 𝓨 := hκ.nonempty
  set m : ℕ := k - τ
  have hm_add : m + τ = k := Nat.sub_add_cancel hk
  let h : 𝓨 → Ω → ℝ := fun y ω ↦
    ∑ i : d, lyapGrad μ p (e m ω) i * (F (x m ω) y i - Fbar (x m ω) i)
  let ind : 𝓨 → Ω → ℝ := fun y ω ↦ ({y} : Set 𝓨).indicator (fun _ ↦ (1 : ℝ)) (Y k ω)
  have h_pref (y : 𝓨) : IsPrefix Y m (h y) :=
    (isPrefix_saIter Y F α x₀ le_rfl).comp fun u ↦
      ∑ i : d, lyapGrad μ p (u - xStar) i * (F u y i - Fbar u i)
  have h_sm (y : 𝓨) : StronglyMeasurable[ℱ m] (h y) :=
    ((h_pref y).measurable_of_le hMC.adapted le_rfl).stronglyMeasurable
  have ind_pref (y : 𝓨) : IsPrefix Y (k + 1) (ind y) :=
    (isPrefix_eval Y (Nat.lt_succ_self k)).comp fun z ↦ ({y} : Set 𝓨).indicator (fun _ ↦ 1) z
  have h_int (y : 𝓨) : Integrable (fun ω ↦ h y ω * ind y ω) Prob :=
    (((h_pref y).mono (by omega : m ≤ k + 1)).comp2 (· * ·) (ind_pref y)).integrable Prob
      hMC.adapted
  have ind_int (y : 𝓨) : Integrable (ind y) Prob := (ind_pref y).integrable Prob hMC.adapted
  have hLHS : (fun ω ↦ ∑ i : d, lyapGrad μ p (e m ω) i *
      (F (x m ω) (Y k ω) i - Fbar (x m ω) i)) = fun ω ↦ ∑ y : 𝓨, h y ω * ind y ω := by
    ext ω
    rw [Finset.sum_eq_single (Y k ω)]
    · simp [ind, h]
    · intro y _ hy; simp [ind, Set.indicator_apply, hy.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hLHS, integral_finsetSum Finset.univ fun y _ ↦ h_int y]
  have hstep (y : 𝓨) :
      ∫ ω, h y ω * ind y ω ∂Prob = ∫ ω, h y ω * (M_Y ^ τ) (Y m ω) y ∂Prob := by
    rw [show (fun ω ↦ h y ω * ind y ω) = h y * ind y from rfl, ← integral_condExp (ℱ.le m)]
    have hpull := condExp_mul_of_stronglyMeasurable_left (h_sm y) (h_int y) (ind_int y)
    have hmc : Prob[ind y | ℱ m] =ᵐ[Prob] fun ω ↦ (M_Y ^ τ) (Y m ω) y := by
      have hind_eq : ind y = (Y (m + τ) ⁻¹' {y}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω'; simp [ind, hm_add, Set.indicator]
      rw [hind_eq]
      filter_upwards [hMC.condExp_indicator_add m τ (measurableSet_singleton y)] with ω hω
      rw [hω]
      have hker := integral_stochasticMatrixKernel_pow_apply hM τ (Y m ω)
        (fun z ↦ if z = y then (1 : ℝ) else 0)
      have hkern : ((stochasticMatrixKernel M_Y hM.nonneg hM.row_sum ^ τ) (Y m ω)).real {y} =
          ∫ z, (if z = y then (1 : ℝ) else 0) ∂((stochasticMatrixKernel M_Y hM.nonneg hM.row_sum ^
            τ) (Y m ω)) := by
        rw [integral_fintype Integrable.of_finite]; simp [smul_eq_mul]
      rw [hkern, hker]; simp
    refine integral_congr_ae ?_
    filter_upwards [hpull, hmc] with ω hp hm'
    simpa [Pi.mul_apply, hm'] using hp
  simp_rw [hstep]
  have hκ_zero (ω : Ω) : ∑ y : 𝓨, h y ω * κ y = 0 := by
    simp_rw [h, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner : ∑ y : 𝓨, lyapGrad μ p (e m ω) i * (F (x m ω) y i - Fbar (x m ω) i) * κ y =
        lyapGrad μ p (e m ω) i * ∑ y : 𝓨, (κ y * F (x m ω) y i - κ y * Fbar (x m ω) i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hκ.sum_eq_one, one_mul,
      ← expectedSAOp_apply κ F (x m ω) i, sub_self, mul_zero]
  have hRHS_int (y : 𝓨) : Integrable (fun ω ↦ h y ω * (M_Y ^ τ) (Y m ω) y) Prob :=
    (((h_pref y).mono (by omega : m ≤ k + 1)).comp2 (· * ·)
      ((isPrefix_eval Y (by omega : m < k + 1)).comp fun z ↦ (M_Y ^ τ) z y)).integrable Prob
      hMC.adapted
  rw [← integral_finsetSum Finset.univ fun y _ ↦ hRHS_int y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  calc ∑ y : 𝓨, h y ω * (M_Y ^ τ) (Y m ω) y
      = ∑ y : 𝓨, h y ω * (M_Y ^ τ) (Y m ω) y - ∑ y : 𝓨, h y ω * κ y := by rw [hκ_zero, sub_zero]
    _ = ∑ y : 𝓨, h y ω * ((M_Y ^ τ) (Y m ω) y - κ y) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = ∑ i : d, lyapGrad μ p (e m ω) i *
          (∑ y : 𝓨, ((M_Y ^ τ) (Y m ω) y - κ y) • (F (x m ω) y - Fbar (x m ω))) i := by
        simp_rw [h, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by
          simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

end Helpers

/-! ### 2. One-step Lyapunov drift and finite-sample convergence theorems -/

section LyapunovDrift

private lemma geom_recurrence_le {u : ℕ → ℝ} {τ : ℕ} {q B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hB : 0 ≤ B)
    (hstep : ∀ m : ℕ, u (τ + m + 1) ≤ q * u (τ + m) + B) :
    ∀ k : ℕ, τ ≤ k → u k ≤ u τ * q ^ (k - τ) + B / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hind (m : ℕ) : u (τ + m) ≤ u τ * q ^ m + B / (1 - q) := by
    induction m with
    | zero => simp only [Nat.add_zero, pow_zero, mul_one]; linarith [div_nonneg hB h1q.le]
    | succ m ih =>
        calc u (τ + (m + 1)) = u (τ + m + 1) := by ring_nf
          _ ≤ q * u (τ + m) + B := hstep m
          _ ≤ q * (u τ * q ^ m + B / (1 - q)) + B := by gcongr
          _ = u τ * q ^ (m + 1) + (q * (B / (1 - q)) + B) := by rw [pow_succ]; ring
          _ = u τ * q ^ (m + 1) + B / (1 - q) := by congr 1; field_simp [h1q.ne']; ring
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa [Nat.add_sub_cancel_left] using hind m

private lemma step_alpha_A1_tau_le {p γ_c a₁ α : ℝ} {τ : ℕ}
    (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1) (ha₁ : 0 ≤ a₁) (hp : 2 ≤ p)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2)) :
    α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 456 := by
  have h1γ_le : 1 - γ_c ≤ 1 := by linarith [hγc.1]
  have hdenom : 456 * (a₁ + 1) ≤ 228 * p * (a₁ + 1) ^ 2 := by nlinarith
  have hstep1 : α * (τ : ℝ) ≤ 1 / (456 * (a₁ + 1)) :=
    hα_step.trans ((div_le_div_of_nonneg_right h1γ_le (by positivity)).trans
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hdenom))
  calc α * (a₁ + 1) * (τ : ℝ) = (α * (τ : ℝ)) * (a₁ + 1) := by ring
    _ ≤ (1 / (456 * (a₁ + 1))) * (a₁ + 1) := mul_le_mul_of_nonneg_right hstep1 (by positivity)
    _ = 1 / 456 := by field_simp [show a₁ + 1 ≠ 0 by linarith]

private lemma step_alpha_contr_le {p γ_c a₁ α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1) (ha₁ : 0 ≤ a₁) (hp : 2 ≤ p)
    (hα_pos : 0 < α) (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2)) :
    0 ≤ 1 - (1 - γ_c) * α := by
  have h1 : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 456 := step_alpha_A1_tau_le hγc ha₁ hp hα_step
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have h1τ : 1 ≤ (a₁ + 1) * (τ : ℝ) := by nlinarith
  have hα1 : α ≤ 1 / 456 := by nlinarith [hα_pos.le]
  have h1γ_le : 1 - γ_c ≤ 1 := by linarith [hγc.1]
  nlinarith [hα_pos.le]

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

private lemma weightedLpNorm_sub_Fbar_le {𝓨 d : Type*} [Fintype 𝓨] [Fintype d]
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p γ_c a₁ : ℝ} (hp : 1 ≤ p) (hγc : γ_c ≤ 1)
    {κ : 𝓨 → ℝ} {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (u : d → ℝ) (y : 𝓨) :
    weightedLpNorm μ (F u y - expectedSAOp κ F u) (ENNReal.ofReal p) ≤
      (a₁ + 1) * weightedLpNorm μ (u - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have heq : F u y - expectedSAOp κ F u =
      (F u y - F xStar y) + (F xStar y - xStar) -
        (expectedSAOp κ F u - expectedSAOp κ F xStar) := by
    ext i; simp only [Pi.sub_apply, Pi.add_apply, hFix]; ring
  rw [heq]
  have h1 := weightedLpNorm_add_le hμ ((F u y - F xStar y) + (F xStar y - xStar))
    (-(expectedSAOp κ F u - expectedSAOp κ F xStar)) hp1
  rw [← sub_eq_add_neg, weightedLpNorm_neg] at h1
  have h2 := weightedLpNorm_add_le hμ (F u y - F xStar y) (F xStar y - xStar) hp1
  have h4 := (hContr u xStar).trans
    (mul_le_mul_of_nonneg_right hγc (weightedLpNorm_nonneg hμ _ _))
  linarith [hLip u xStar y]

private lemma weightedLpNorm_F_sub_Fbar_diff_le {𝓨 d : Type*} [Fintype 𝓨] [Fintype d]
    {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p γ_c a₁ : ℝ} (hp : 1 ≤ p) (hγc : γ_c ≤ 1)
    {κ : 𝓨 → ℝ} {F : (d → ℝ) → 𝓨 → d → ℝ}
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (u₁ u₂ : d → ℝ) (y : 𝓨) :
    weightedLpNorm μ
      ((F u₁ y - expectedSAOp κ F u₁) - (F u₂ y - expectedSAOp κ F u₂)) (ENNReal.ofReal p) ≤
      (a₁ + 1) * weightedLpNorm μ (u₁ - u₂) (ENNReal.ofReal p) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
  have heq : (F u₁ y - expectedSAOp κ F u₁) - (F u₂ y - expectedSAOp κ F u₂) =
      (F u₁ y - F u₂ y) - (expectedSAOp κ F u₁ - expectedSAOp κ F u₂) := by
    ext i; simp only [Pi.sub_apply]; ring
  rw [heq]
  have h1 := weightedLpNorm_add_le hμ (F u₁ y - F u₂ y)
    (-(expectedSAOp κ F u₁ - expectedSAOp κ F u₂)) hp1
  rw [← sub_eq_add_neg, weightedLpNorm_neg] at h1
  have h3 := (hContr u₁ u₂).trans
    (mul_le_mul_of_nonneg_right hγc (weightedLpNorm_nonneg hμ _ _))
  linarith [hLip u₁ u₂ y]

private lemma lyap_one_step_drift {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ rBound cMixA cMixB α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1)
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound)
    (hcMixA : cMixA ≤ 2 * (a₁ + 1)) (hcMixB : cMixB ≤ 2 * rBound)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hMix : ∀ (y₀ : 𝓨) (x : d → ℝ),
      weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
        (ENNReal.ofReal p) ≤
        α * (cMixA * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) + cMixB))
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, lyapFun μ p (saIter F α x₀ (fun j ↦ Y j ω) (k + 1) - xStar) ∂Prob ≤
      (1 - (1 - γ_c) * α) *
        ∫ ω, lyapFun μ p (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) ∂Prob +
        9 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hp1 : 1 ≤ p := by linarith
  set A₁ : ℝ := a₁ + 1
  have hA₁ : 1 ≤ A₁ := by linarith
  have hτ_pos : (0 : ℝ) < τ := by exact_mod_cast (by omega : 0 < τ)
  have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
  have hαA₁τ : α * A₁ * (τ : ℝ) ≤ 1 / 456 := step_alpha_A1_tau_le hγc ha₁ hp hα_step
  let Fbar := expectedSAOp κ F
  let x : ℕ → Ω → d → ℝ := fun j ω ↦ saIter F α x₀ (fun t ↦ Y t ω) j
  let e : ℕ → Ω → d → ℝ := fun j ω ↦ x j ω - xStar
  let N : (d → ℝ) → ℝ := fun v ↦ weightedLpNorm μ v (ENNReal.ofReal p)
  let r : 𝓨 → ℝ := fun y ↦ N (F xStar y - xStar)
  let E : ℕ → ℝ := fun j ↦ Real.sqrt (∫ ω, (N (e j ω)) ^ 2 ∂Prob)
  obtain ⟨hE_bwd, hdiff_L2⟩ := saIter_window_L2_diff_le hMC.adapted hμ_nn hp1 hτ ha₁ hrBound
    hα_pos hk hαA₁τ hLip hResL2 x₀
  change E (k - τ) ≤ (6 / 5 : ℝ) * E k + 2 * α * (τ : ℝ) * rBound at hE_bwd
  change Real.sqrt (∫ ω, N (x k ω - x (k - τ) ω) ^ 2 ∂Prob) ≤
    (3 / 2 : ℝ) * α * (τ : ℝ) * A₁ * E k + 2 * α * (τ : ℝ) * rBound at hdiff_L2
  have hF_x_lip := weightedLpNorm_sub_self_le hμ_nn hp1 xStar hLip
  have hF_Fbar_lip := weightedLpNorm_sub_Fbar_le hμ_nn hp1 hγc.2.le hLip hFix hContr
  have hF_Fbar_diff := weightedLpNorm_F_sub_Fbar_diff_le hμ_nn hp1 hγc.2.le hLip hContr
  have hEk_sq : E k ^ 2 = 2 * ∫ ω, lyapFun μ p (e k ω) ∂Prob := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    simp_rw [show ∀ ω, N (e k ω) ^ 2 = 2 * lyapFun μ p (e k ω)
      from fun ω ↦ (two_mul_lyapFun μ p _).symm, integral_const_mul]
  have pxk1 : IsPrefix Y (k + 1) (x (k + 1)) := isPrefix_saIter Y F α x₀ le_rfl
  have pxk : IsPrefix Y (k + 1) (x k) := isPrefix_saIter Y F α x₀ (by omega)
  have pxkt : IsPrefix Y (k + 1) (x (k - τ)) := isPrefix_saIter Y F α x₀ (by omega)
  have pyk : IsPrefix Y (k + 1) (fun ω ↦ Y k ω) := isPrefix_eval Y (Nat.lt_succ_self k)
  have pykt : IsPrefix Y (k + 1) (fun ω ↦ Y (k - τ) ω) := isPrefix_eval Y (by omega)
  let W_k1 : Ω → ℝ := fun ω ↦ lyapFun μ p (e (k + 1) ω)
  let W_k : Ω → ℝ := fun ω ↦ lyapFun μ p (e k ω)
  let Tdet : Ω → ℝ := fun ω ↦ (1 - 2 * (1 - γ_c) * α) * W_k ω
  let T1 : Ω → ℝ := fun ω ↦ ∑ i : d, (lyapGrad μ p (e k ω) i - lyapGrad μ p (e (k - τ) ω) i) *
    (F (x k ω) (Y k ω) i - Fbar (x k ω) i)
  let T2 : Ω → ℝ := fun ω ↦ ∑ i : d, lyapGrad μ p (e (k - τ) ω) i *
    ((F (x k ω) (Y k ω) i - Fbar (x k ω) i) - (F (x (k - τ) ω) (Y k ω) i - Fbar (x (k - τ) ω) i))
  let T3 : Ω → ℝ := fun ω ↦
    ∑ i : d, lyapGrad μ p (e (k - τ) ω) i * (F (x (k - τ) ω) (Y k ω) i - Fbar (x (k - τ) ω) i)
  let TA : Ω → ℝ := fun ω ↦ ((p - 1) / 2) * α ^ 2 * N (F (x k ω) (Y k ω) - x k ω) ^ 2
  have hpt_lyap (ω : Ω) : W_k1 ω ≤ Tdet ω + α * T1 ω + α * T2 ω + α * T3 ω + TA ω := by
    have hsm := lyapFun_smooth hμ hp (e k ω) (e (k + 1) ω)
    have hdiff_vec (i : d) : e (k + 1) ω i - e k ω i = α * (F (x k ω) (Y k ω) i - x k ω i) := by
      simp only [e, x, saIter_succ_apply, Pi.sub_apply]; ring
    have hdiff_norm :
        N (e (k + 1) ω - e k ω) ^ 2 = α ^ 2 * N (F (x k ω) (Y k ω) - x k ω) ^ 2 := by
      have hv : e (k + 1) ω - e k ω = α • (F (x k ω) (Y k ω) - x k ω) := by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; exact hdiff_vec i
      dsimp only [N]; rw [hv, weightedLpNorm_smul hμ_nn, abs_of_nonneg hα_pos.le, mul_pow]
    have hF_split : ∑ i : d, lyapGrad μ p (e k ω) i * (e (k + 1) ω i - e k ω i) =
        α * ((∑ i : d, lyapGrad μ p (e k ω) i * (Fbar (x k ω) i - Fbar xStar i)) -
          (∑ i : d, lyapGrad μ p (e k ω) i * e k ω i) + (T1 ω + T2 ω + T3 ω)) := by
      have h1 (i : d) : lyapGrad μ p (e k ω) i * (e (k + 1) ω i - e k ω i) =
          α * (lyapGrad μ p (e k ω) i * (Fbar (x k ω) i - Fbar xStar i) -
            lyapGrad μ p (e k ω) i * e k ω i +
            ((lyapGrad μ p (e k ω) i - lyapGrad μ p (e (k - τ) ω) i) *
              (F (x k ω) (Y k ω) i - Fbar (x k ω) i) +
            lyapGrad μ p (e (k - τ) ω) i * ((F (x k ω) (Y k ω) i - Fbar (x k ω) i) -
              (F (x (k - τ) ω) (Y k ω) i - Fbar (x (k - τ) ω) i)) +
            lyapGrad μ p (e (k - τ) ω) i *
              (F (x (k - τ) ω) (Y k ω) i - Fbar (x (k - τ) ω) i))) := by
        rw [hdiff_vec i]; have hfx : Fbar xStar i = xStar i := congrFun hFix i
        simp only [e, Pi.sub_apply, hfx]; ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]; rfl
    have hcontr_in :
        ∑ i : d, lyapGrad μ p (e k ω) i * (Fbar (x k ω) i - Fbar xStar i) ≤
          γ_c * N (e k ω) ^ 2 := by
      have h1 := (le_abs_self _).trans
        (abs_dotProduct_lyapGrad_le hμ hp1 (e k ω) (Fbar (x k ω) - Fbar xStar))
      have h2 := mul_le_mul_of_nonneg_left (hContr (x k ω) xStar)
        (weightedLpNorm_nonneg hμ_nn (e k ω) (ENNReal.ofReal p))
      simp only [Pi.sub_apply] at h1; dsimp only [N]; nlinarith
    have heuler := dotProduct_lyapGrad_self hμ hp1 (e k ω)
    have hTA_eq : ((p - 1) / 2 : ℝ) * (α ^ 2 * N (F (x k ω) (Y k ω) - x k ω) ^ 2) = TA ω := by
      dsimp only [TA]; ring
    rw [show weightedLpNorm μ (e (k + 1) ω - e k ω) (ENNReal.ofReal p) ^ 2 =
      N (e (k + 1) ω - e k ω) ^ 2 from rfl, hdiff_norm, hF_split, hTA_eq] at hsm
    have hdet_le : W_k ω + α * ((∑ i : d, lyapGrad μ p (e k ω) i *
        (Fbar (x k ω) i - Fbar xStar i)) - (∑ i : d, lyapGrad μ p (e k ω) i * e k ω i)) ≤
        Tdet ω := by
      dsimp only [Tdet, W_k]; rw [heuler, lyapFun_def μ p (e k ω)]
      have hmul := mul_le_mul_of_nonneg_left (show (∑ i : d, lyapGrad μ p (e k ω) i *
        (Fbar (x k ω) i - Fbar xStar i)) - N (e k ω) ^ 2 ≤ -(1 - γ_c) * N (e k ω) ^ 2 by
        dsimp only [N]; linarith) hα_pos.le
      dsimp only [N] at hmul; linarith
    have hW_eq : lyapFun μ p (e k ω) = W_k ω := rfl
    have hWk1_eq : lyapFun μ p (e (k + 1) ω) = W_k1 ω := rfl
    linarith
  have hWk1_int := (pxk1.comp fun v ↦ lyapFun μ p (v - xStar)).integrable Prob hMC.adapted
  have hWk_int := (pxk.comp fun v ↦ lyapFun μ p (v - xStar)).integrable Prob hMC.adapted
  have hTdet_int := hWk_int.const_mul (1 - 2 * (1 - γ_c) * α)
  have pT1 : IsPrefix Y (k + 1) T1 := (pxk.comp2 Prod.mk pxkt).comp2
    (fun (uk, ukt) y ↦ ∑ i : d, (lyapGrad μ p (uk - xStar) i - lyapGrad μ p (ukt - xStar) i) *
      (F uk y i - Fbar uk i)) pyk
  have pT2 : IsPrefix Y (k + 1) T2 := (pxk.comp2 Prod.mk pxkt).comp2
    (fun (uk, ukt) y ↦ ∑ i : d, lyapGrad μ p (ukt - xStar) i *
      ((F uk y i - Fbar uk i) - (F ukt y i - Fbar ukt i))) pyk
  have pT3 : IsPrefix Y (k + 1) T3 := pxkt.comp2
    (fun ukt y ↦ ∑ i : d, lyapGrad μ p (ukt - xStar) i * (F ukt y i - Fbar ukt i)) pyk
  have pTA : IsPrefix Y (k + 1) TA := pxk.comp2
    (fun uk y ↦ ((p - 1) / 2) * α ^ 2 * N (F uk y - uk) ^ 2) pyk
  have hT1_int := pT1.integrable Prob hMC.adapted
  have hT2_int := pT2.integrable Prob hMC.adapted
  have hT3_int := pT3.integrable Prob hMC.adapted
  have hTA_int := pTA.integrable Prob hMC.adapted
  have hint_main :
      ∫ ω, W_k1 ω ∂Prob ≤
        ∫ ω, Tdet ω ∂Prob + α * ∫ ω, T1 ω ∂Prob + α * ∫ ω, T2 ω ∂Prob +
          α * ∫ ω, T3 ω ∂Prob + ∫ ω, TA ω ∂Prob := by
    have h1 : Integrable (fun ω ↦ Tdet ω + α * T1 ω) Prob := hTdet_int.add (hT1_int.const_mul α)
    have h2 : Integrable (fun ω ↦ (Tdet ω + α * T1 ω) + α * T2 ω) Prob :=
      h1.add (hT2_int.const_mul α)
    have h3 : Integrable (fun ω ↦ ((Tdet ω + α * T1 ω) + α * T2 ω) + α * T3 ω) Prob :=
      h2.add (hT3_int.const_mul α)
    have h4 :
        Integrable (fun ω ↦ (((Tdet ω + α * T1 ω) + α * T2 ω) + α * T3 ω) + TA ω) Prob :=
      h3.add hTA_int
    calc
      ∫ ω, W_k1 ω ∂Prob
          ≤ ∫ ω, (((Tdet ω + α * T1 ω) + α * T2 ω) + α * T3 ω) + TA ω ∂Prob :=
            integral_mono hWk1_int h4 hpt_lyap
      _ = ∫ ω, ((Tdet ω + α * T1 ω) + α * T2 ω) + α * T3 ω ∂Prob + ∫ ω, TA ω ∂Prob :=
            integral_add h3 hTA_int
      _ = (∫ ω, (Tdet ω + α * T1 ω) + α * T2 ω ∂Prob + ∫ ω, α * T3 ω ∂Prob) +
              ∫ ω, TA ω ∂Prob := by rw [integral_add h2 (hT3_int.const_mul α)]
      _ = ((∫ ω, Tdet ω + α * T1 ω ∂Prob + ∫ ω, α * T2 ω ∂Prob) + ∫ ω, α * T3 ω ∂Prob) +
              ∫ ω, TA ω ∂Prob := by rw [integral_add h1 (hT2_int.const_mul α)]
      _ = (((∫ ω, Tdet ω ∂Prob + ∫ ω, α * T1 ω ∂Prob) + ∫ ω, α * T2 ω ∂Prob) +
              ∫ ω, α * T3 ω ∂Prob) + ∫ ω, TA ω ∂Prob := by
            rw [integral_add hTdet_int (hT1_int.const_mul α)]
      _ = _ := by simp only [integral_const_mul]
  have hW_nn : 0 ≤ ∫ ω, W_k ω ∂Prob := integral_nonneg fun _ ↦ lyapFun_nonneg _ _ _
  have pNek : IsPrefix Y (k + 1) (fun ω ↦ N (e k ω)) := pxk.comp fun v ↦ N (v - xStar)
  have pNekt : IsPrefix Y (k + 1) (fun ω ↦ N (e (k - τ) ω)) := pxkt.comp fun v ↦ N (v - xStar)
  have pdiff : IsPrefix Y (k + 1) (fun ω ↦ N (x k ω - x (k - τ) ω)) :=
    (pxk.comp2 (· - ·) pxkt).comp N
  have prk : IsPrefix Y (k + 1) (fun ω ↦ r (Y k ω)) := pyk.comp r
  have hTA_bd : ∫ ω, TA ω ∂Prob ≤
      2 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
    have hpt_A (ω : Ω) : N (F (x k ω) (Y k ω) - x k ω) ^ 2 ≤
        2 * A₁ ^ 2 * N (e k ω) ^ 2 + 2 * r (Y k ω) ^ 2 := by
      have h1 := pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_nn _ _) (hF_x_lip (x k ω) (Y k ω)) 2
      nlinarith only [h1, sq_nonneg (A₁ * N (e k ω) - r (Y k ω))]
    have hNek_sq := integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob)
      hMC.adapted F α x₀ xStar μ p k
    have hrk_sq := (prk.comp (· ^ 2)).integrable Prob hMC.adapted
    have hNf_sq := (pxk.comp2 (fun uk y ↦ N (F uk y - uk) ^ 2) pyk).integrable Prob hMC.adapted
    have hmono :
        ∫ ω, N (F (x k ω) (Y k ω) - x k ω) ^ 2 ∂Prob ≤
          2 * A₁ ^ 2 * ∫ ω, N (e k ω) ^ 2 ∂Prob + 2 * ∫ ω, r (Y k ω) ^ 2 ∂Prob := by
      have hsum_int :
          Integrable (fun ω ↦ 2 * A₁ ^ 2 * N (e k ω) ^ 2 + 2 * r (Y k ω) ^ 2) Prob :=
        (hNek_sq.const_mul (2 * A₁ ^ 2)).add (hrk_sq.const_mul 2)
      calc ∫ ω, N (F (x k ω) (Y k ω) - x k ω) ^ 2 ∂Prob
          ≤ ∫ ω, 2 * A₁ ^ 2 * N (e k ω) ^ 2 + 2 * r (Y k ω) ^ 2 ∂Prob :=
            integral_mono hNf_sq hsum_int hpt_A
        _ = ∫ ω, 2 * A₁ ^ 2 * N (e k ω) ^ 2 ∂Prob + ∫ ω, 2 * r (Y k ω) ^ 2 ∂Prob :=
            integral_add (hNek_sq.const_mul (2 * A₁ ^ 2)) (hrk_sq.const_mul 2)
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    have hW_eq : ∫ ω, N (e k ω) ^ 2 ∂Prob = 2 * ∫ ω, W_k ω ∂Prob := by
      simp_rw [show ∀ ω, N (e k ω) ^ 2 = 2 * W_k ω from fun ω ↦ (two_mul_lyapFun μ p _).symm,
        integral_const_mul]
    have hTA_eq : ∫ ω, TA ω ∂Prob =
        ((p - 1) / 2) * α ^ 2 * ∫ ω, N (F (x k ω) (Y k ω) - x k ω) ^ 2 ∂Prob := by
      simp_rw [TA, integral_const_mul]
    have hr_le : ∫ ω, r (Y k ω) ^ 2 ∂Prob ≤ rBound ^ 2 := hResL2 k
    have h2_le : ∫ ω, N (F (x k ω) (Y k ω) - x k ω) ^ 2 ∂Prob ≤
        2 * A₁ ^ 2 * (2 * ∫ ω, W_k ω ∂Prob) + 2 * rBound ^ 2 := by
      rw [hW_eq] at hmono
      linarith only [hmono, hr_le]
    have hcore := mul_le_mul_of_nonneg_left h2_le (by positivity : 0 ≤ ((p - 1) / 2) * α ^ 2)
    rw [← hTA_eq, show ((p - 1) / 2) * α ^ 2 * (2 * A₁ ^ 2 * (2 * ∫ ω, W_k ω ∂Prob) +
        2 * rBound ^ 2) = 2 * (p - 1) * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob +
        (p - 1) * rBound ^ 2 * α ^ 2 by ring] at hcore
    have hmul_τ1 : 2 * (p - 1) * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob ≤
        2 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob := by
      have h2 : 2 * (p - 1) ≤ 2 * p * (τ : ℝ) := by nlinarith only [hp, hτ1]
      nlinarith only [h2, mul_nonneg (sq_nonneg A₁) (mul_nonneg (sq_nonneg α) hW_nn)]
    have hmul_τ2 : (p - 1) * rBound ^ 2 * α ^ 2 ≤ p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
      have h2 : p - 1 ≤ p * (τ : ℝ) := by nlinarith only [hp, hτ1]
      nlinarith only [h2, mul_nonneg (sq_nonneg rBound) (sq_nonneg α)]
    linarith only [hcore, hmul_τ1, hmul_τ2]
  have hT1_bd : α * ∫ ω, T1 ω ∂Prob ≤
      8 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        4 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
    let g1 : Ω → ℝ := fun ω ↦ N (x k ω - x (k - τ) ω)
    let g2 : Ω → ℝ := fun ω ↦ A₁ * N (e k ω) + r (Y k ω)
    have hpt1 (ω : Ω) : T1 ω ≤ (p - 1) * (g1 ω * g2 ω) := by
      have hgrad := abs_dotProduct_lyapGrad_sub_le hμ hp (e k ω) (e (k - τ) ω)
        (F (x k ω) (Y k ω) - Fbar (x k ω))
      have he_eq : e k ω - e (k - τ) ω = x k ω - x (k - τ) ω := by
        ext i; simp only [e, Pi.sub_apply]; ring
      rw [he_eq] at hgrad
      have h3 : (p - 1) * N (x k ω - x (k - τ) ω) * N (F (x k ω) (Y k ω) - Fbar (x k ω)) ≤
          (p - 1) * (g1 ω * g2 ω) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hF_Fbar_lip (x k ω) (Y k ω)) (weightedLpNorm_nonneg hμ_nn _ _)) (by linarith)
      exact ((le_abs_self (T1 ω)).trans hgrad).trans h3
    have pg2A := pNek.comp (A₁ * ·)
    have pg2 : IsPrefix Y (k + 1) g2 := pg2A.comp2 (· + ·) prk
    have hcs := integral_mul_le_L2_of_isPrefix Prob hMC.adapted pdiff pg2
    have hg2_bd : Real.sqrt (∫ ω, g2 ω ^ 2 ∂Prob) ≤ A₁ * E k + rBound := by
      have hs := L2_mono_add_of_isPrefix Prob hMC.adapted pg2 pg2A prk
        (fun ω ↦ add_nonneg (mul_nonneg (by positivity) (weightedLpNorm_nonneg hμ_nn _ _))
          (weightedLpNorm_nonneg hμ_nn _ _)) (fun _ ↦ le_rfl)
      rw [L2_const_mul (zero_le_one.trans hA₁)] at hs
      have hr_le : ∫ ω, r (Y k ω) ^ 2 ∂Prob ≤ rBound ^ 2 := hResL2 k
      have hs2 : Real.sqrt (∫ ω, r (Y k ω) ^ 2 ∂Prob) ≤ rBound :=
        (Real.sqrt_le_sqrt hr_le).trans_eq (Real.sqrt_sq hrBound)
      have hEk_def : Real.sqrt (∫ ω, N (e k ω) ^ 2 ∂Prob) = E k := rfl
      linarith
    have hprod_bd : Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g2 ω ^ 2 ∂Prob) ≤
        α * (τ : ℝ) * (4 * (A₁ * E k) ^ 2 + 4 * rBound ^ 2) := by
      have hmul := mul_le_mul hdiff_L2 hg2_bd (Real.sqrt_nonneg _) (by positivity)
      have hquad : (3 / 2 : ℝ) * (A₁ * E k) ^ 2 + (7 / 2 : ℝ) * (A₁ * E k) * rBound +
          2 * rBound ^ 2 ≤ 4 * (A₁ * E k) ^ 2 + 4 * rBound ^ 2 := by
        nlinarith only [sq_nonneg (A₁ * E k - rBound), sq_nonneg (A₁ * E k), sq_nonneg rBound]
      calc Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g2 ω ^ 2 ∂Prob)
          ≤ ((3 / 2 : ℝ) * α * (τ : ℝ) * A₁ * E k + 2 * α * (τ : ℝ) * rBound) *
              (A₁ * E k + rBound) := hmul
        _ = α * (τ : ℝ) * ((3 / 2 : ℝ) * (A₁ * E k) ^ 2 +
              (7 / 2 : ℝ) * (A₁ * E k) * rBound + 2 * rBound ^ 2) := by ring
        _ ≤ α * (τ : ℝ) * (4 * (A₁ * E k) ^ 2 + 4 * rBound ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
    have hint1 : ∫ ω, T1 ω ∂Prob ≤ (p - 1) * ∫ ω, g1 ω * g2 ω ∂Prob := by
      have hm := integral_mono hT1_int
        (((pdiff.comp2 (· * ·) pg2).comp ((p - 1) * ·)).integrable Prob hMC.adapted) hpt1
      rwa [integral_const_mul] at hm
    have hmul_p : α * ∫ ω, T1 ω ∂Prob ≤
        (p - 1) * α ^ 2 * (τ : ℝ) * (4 * (A₁ * E k) ^ 2 + 4 * rBound ^ 2) := by
      have h1 := hint1.trans (mul_le_mul_of_nonneg_left (hcs.trans hprod_bd) (by linarith))
      exact (mul_le_mul_of_nonneg_left h1 hα_pos.le).trans_eq (by ring)
    have heq1 : (p - 1) * α ^ 2 * (τ : ℝ) * (4 * (A₁ * E k) ^ 2 + 4 * rBound ^ 2) =
        8 * (p - 1) * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
          4 * (p - 1) * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
      rw [show (A₁ * E k) ^ 2 = A₁ ^ 2 * E k ^ 2 by ring, hEk_sq]; ring
    have hrhs : 8 * (p - 1) * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        4 * (p - 1) * rBound ^ 2 * α ^ 2 * (τ : ℝ) ≤
        8 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
          4 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by gcongr <;> linarith
    linarith
  have hT2_bd : α * ∫ ω, T2 ω ∂Prob ≤
      5 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        3 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
    let g1 : Ω → ℝ := fun ω ↦ A₁ * N (e (k - τ) ω)
    let g2 : Ω → ℝ := fun ω ↦ N (x k ω - x (k - τ) ω)
    have hpt2 (ω : Ω) : T2 ω ≤ g1 ω * g2 ω := by
      have hgrad := abs_dotProduct_lyapGrad_le hμ hp1 (e (k - τ) ω)
        ((F (x k ω) (Y k ω) - Fbar (x k ω)) - (F (x (k - τ) ω) (Y k ω) - Fbar (x (k - τ) ω)))
      have h3 := mul_le_mul_of_nonneg_left (hF_Fbar_diff (x k ω) (x (k - τ) ω) (Y k ω))
        (weightedLpNorm_nonneg hμ_nn (e (k - τ) ω) (ENNReal.ofReal p))
      have h1 := (le_abs_self (T2 ω)).trans hgrad
      dsimp only [g1, g2]; linarith
    have pg1 := pNekt.comp (A₁ * ·)
    have hcs := integral_mul_le_L2_of_isPrefix Prob hMC.adapted pg1 pdiff
    have hg1_bd : Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) ≤ (3 / 2 : ℝ) * A₁ * E k + rBound := by
      have hL2 : Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) = A₁ * E (k - τ) :=
        L2_const_mul (zero_le_one.trans hA₁) _
      have hAE : A₁ * E (k - τ) ≤ (6 / 5 : ℝ) * (A₁ * E k) + 2 * (α * A₁ * (τ : ℝ)) * rBound :=
        (mul_le_mul_of_nonneg_left hE_bwd (zero_le_one.trans hA₁)).trans_eq (by ring)
      have hsmall : 2 * (α * A₁ * (τ : ℝ)) * rBound ≤ rBound :=
        (mul_le_mul_of_nonneg_right (by linarith only [hαA₁τ]) hrBound).trans_eq (one_mul rBound)
      have hEk_nn : 0 ≤ A₁ * E k := mul_nonneg (zero_le_one.trans hA₁) (Real.sqrt_nonneg _)
      linarith only [hL2, hAE, hsmall, hEk_nn]
    have hprod_bd : Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g2 ω ^ 2 ∂Prob) ≤
        α * (τ : ℝ) * (5 * (A₁ * E k) ^ 2 + 5 * rBound ^ 2) := by
      have hmul := mul_le_mul hg1_bd hdiff_L2 (Real.sqrt_nonneg _) (by positivity)
      have hquad : (9 / 4 : ℝ) * (A₁ * E k) ^ 2 + (9 / 2 : ℝ) * (A₁ * E k) * rBound +
          2 * rBound ^ 2 ≤ 5 * (A₁ * E k) ^ 2 + 5 * rBound ^ 2 := by
        nlinarith only [sq_nonneg (A₁ * E k - rBound), sq_nonneg (A₁ * E k), sq_nonneg rBound]
      calc Real.sqrt (∫ ω, g1 ω ^ 2 ∂Prob) * Real.sqrt (∫ ω, g2 ω ^ 2 ∂Prob)
          ≤ ((3 / 2 : ℝ) * A₁ * E k + rBound) *
              ((3 / 2 : ℝ) * α * (τ : ℝ) * A₁ * E k + 2 * α * (τ : ℝ) * rBound) := hmul
        _ = α * (τ : ℝ) * ((9 / 4 : ℝ) * (A₁ * E k) ^ 2 +
              (9 / 2 : ℝ) * (A₁ * E k) * rBound + 2 * rBound ^ 2) := by ring
        _ ≤ α * (τ : ℝ) * (5 * (A₁ * E k) ^ 2 + 5 * rBound ^ 2) :=
            mul_le_mul_of_nonneg_left hquad (by positivity)
    have h1 := (integral_mono hT2_int ((pg1.comp2 (· * ·) pdiff).integrable Prob hMC.adapted)
      hpt2).trans (hcs.trans hprod_bd)
    have h2 : α * ∫ ω, T2 ω ∂Prob ≤ α ^ 2 * (τ : ℝ) * (5 * (A₁ * E k) ^ 2 + 5 * rBound ^ 2) :=
      (mul_le_mul_of_nonneg_left h1 hα_pos.le).trans_eq (by ring)
    have heq1 : α ^ 2 * (τ : ℝ) * (5 * (A₁ * E k) ^ 2 + 5 * rBound ^ 2) =
        10 * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob + 5 * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
      rw [show (A₁ * E k) ^ 2 = A₁ ^ 2 * E k ^ 2 by ring, hEk_sq]; ring
    have hrhs : 10 * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        5 * rBound ^ 2 * α ^ 2 * (τ : ℝ) ≤
        5 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
          3 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
      have hp10 : (10 : ℝ) ≤ 5 * p := by linarith
      have hp5 : (5 : ℝ) ≤ 3 * p := by linarith
      gcongr
    linarith
  have hT3_bd : α * ∫ ω, T3 ω ∂Prob ≤
      9 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob +
        p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
    let rhs3 : Ω → ℝ := fun ω ↦ ∑ i : d, lyapGrad μ p (e (k - τ) ω) i *
      (∑ y : 𝓨, ((M_Y ^ τ) (Y (k - τ) ω) y - κ y) • (F (x (k - τ) ω) y - Fbar (x (k - τ) ω))) i
    have hce : ∫ ω, T3 ω ∂Prob = ∫ ω, rhs3 ω ∂Prob :=
      condExp_mixing_identity hM hMC hκ μ p F α x₀ xStar hk
    have prhs3 : IsPrefix Y (k + 1) rhs3 := pxkt.comp2 (fun u y₀ ↦
      ∑ i : d, lyapGrad μ p (u - xStar) i *
        (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F u y - Fbar u)) i) pykt
    have hpt3 (ω : Ω) :
        rhs3 ω ≤ 2 * α * A₁ * N (e (k - τ) ω) ^ 2 + 2 * α * rBound * N (e (k - τ) ω) := by
      have hgrad := abs_dotProduct_lyapGrad_le hμ hp1 (e (k - τ) ω)
        (∑ y : 𝓨, ((M_Y ^ τ) (Y (k - τ) ω) y - κ y) • (F (x (k - τ) ω) y - Fbar (x (k - τ) ω)))
      have hm2 : α * (cMixA * N (e (k - τ) ω) + cMixB) ≤
          α * (2 * A₁ * N (e (k - τ) ω) + 2 * rBound) := by
        have hN_nn := weightedLpNorm_nonneg hμ_nn (e (k - τ) ω) (ENNReal.ofReal p); gcongr
      have h3 := mul_le_mul_of_nonneg_left ((hMix (Y (k - τ) ω) (x (k - τ) ω)).trans hm2)
        (weightedLpNorm_nonneg hμ_nn (e (k - τ) ω) (ENNReal.ofReal p))
      have h1 := (le_abs_self (rhs3 ω)).trans hgrad
      linarith
    have hNkt_sq := (pNekt.comp (· ^ 2)).integrable Prob hMC.adapted
    have hNkt := pNekt.integrable Prob hMC.adapted
    have hmono :
        ∫ ω, rhs3 ω ∂Prob ≤
          2 * α * A₁ * ∫ ω, N (e (k - τ) ω) ^ 2 ∂Prob +
            2 * α * rBound * ∫ ω, N (e (k - τ) ω) ∂Prob := by
      have hsum_int :
          Integrable (fun ω ↦ 2 * α * A₁ * N (e (k - τ) ω) ^ 2 +
            2 * α * rBound * N (e (k - τ) ω)) Prob :=
        (hNkt_sq.const_mul (2 * α * A₁)).add (hNkt.const_mul (2 * α * rBound))
      calc ∫ ω, rhs3 ω ∂Prob
          ≤ ∫ ω, 2 * α * A₁ * N (e (k - τ) ω) ^ 2 + 2 * α * rBound * N (e (k - τ) ω) ∂Prob :=
            integral_mono (prhs3.integrable Prob hMC.adapted) hsum_int hpt3
        _ = ∫ ω, 2 * α * A₁ * N (e (k - τ) ω) ^ 2 ∂Prob +
              ∫ ω, 2 * α * rBound * N (e (k - τ) ω) ∂Prob :=
            integral_add (hNkt_sq.const_mul (2 * α * A₁)) (hNkt.const_mul (2 * α * rBound))
        _ = _ := by rw [integral_const_mul, integral_const_mul]
    have hL1_L2 : ∫ ω, N (e (k - τ) ω) ∂Prob ≤ E (k - τ) := by
      simpa using integral_mul_le_L2_of_isPrefix Prob hMC.adapted pNekt
        (⟨fun _ ↦ (1 : ℝ), fun _ ↦ rfl⟩ : IsPrefix Y (k + 1) (fun _ ↦ (1 : ℝ)))
    have hint3 : ∫ ω, T3 ω ∂Prob ≤ 2 * α * A₁ * E (k - τ) ^ 2 + 2 * α * rBound * E (k - τ) := by
      have hsq : ∫ ω, N (e (k - τ) ω) ^ 2 ∂Prob = E (k - τ) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg (μ := Prob) fun _ ↦ sq_nonneg _)).symm
      have h2 := mul_le_mul_of_nonneg_left hL1_L2
        (mul_nonneg (mul_nonneg zero_le_two hα_pos.le) hrBound)
      rw [← hce, hsq] at hmono
      linarith only [hmono, h2]
    have hEkt_sq : E (k - τ) ^ 2 ≤ 3 * E k ^ 2 + 8 * (α * (τ : ℝ) * rBound) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hE_bwd 2
      have h2 : ((6 / 5 : ℝ) * E k + 2 * α * (τ : ℝ) * rBound) ^ 2 ≤
          2 * ((6 / 5 : ℝ) * E k) ^ 2 + 2 * (2 * α * (τ : ℝ) * rBound) ^ 2 := by
        nlinarith only [sq_nonneg ((6 / 5 : ℝ) * E k - 2 * α * (τ : ℝ) * rBound)]
      nlinarith only [h1, h2, sq_nonneg (E k)]
    have hcore : α * ∫ ω, T3 ω ∂Prob ≤ 3 * α ^ 2 * A₁ ^ 2 * E (k - τ) ^ 2 + α ^ 2 * rBound ^ 2 := by
      have hE1 : E (k - τ) ≤ A₁ * E (k - τ) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hA₁
      have hcross : 2 * α * rBound * E (k - τ) ≤ α * A₁ ^ 2 * E (k - τ) ^ 2 + α * rBound ^ 2 := by
        have hsq : 2 * (A₁ * E (k - τ)) * rBound ≤ (A₁ * E (k - τ)) ^ 2 + rBound ^ 2 := by
          nlinarith only [sq_nonneg (A₁ * E (k - τ) - rBound)]
        have hE_mul : 2 * rBound * E (k - τ) ≤ 2 * (A₁ * E (k - τ)) * rBound := by
          have h := mul_le_mul_of_nonneg_left hE1 (mul_nonneg zero_le_two hrBound)
          exact h.trans_eq (by ring)
        calc 2 * α * rBound * E (k - τ) = α * (2 * rBound * E (k - τ)) := by ring
          _ ≤ α * ((A₁ * E (k - τ)) ^ 2 + rBound ^ 2) :=
              mul_le_mul_of_nonneg_left (hE_mul.trans hsq) hα_pos.le
          _ = α * A₁ ^ 2 * E (k - τ) ^ 2 + α * rBound ^ 2 := by ring
      have hT3_le : ∫ ω, T3 ω ∂Prob ≤ 3 * α * A₁ ^ 2 * E (k - τ) ^ 2 + α * rBound ^ 2 := by
        have h2a : 2 * α * A₁ * E (k - τ) ^ 2 ≤ 2 * α * A₁ ^ 2 * E (k - τ) ^ 2 := by
          have hA1sq : A₁ ≤ A₁ ^ 2 := by nlinarith only [hA₁]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA1sq
            (mul_nonneg zero_le_two hα_pos.le)) (sq_nonneg _)
        linarith only [hint3, hcross, h2a]
      exact (mul_le_mul_of_nonneg_left hT3_le hα_pos.le).trans_eq (by ring)
    have hcore2 : 3 * α ^ 2 * A₁ ^ 2 * E (k - τ) ^ 2 + α ^ 2 * rBound ^ 2 ≤
        18 * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob + 2 * α ^ 2 * rBound ^ 2 := by
      have hnn : 0 ≤ α * A₁ * (τ : ℝ) := by positivity
      have htail : 24 * (α * A₁ * (τ : ℝ)) ^ 2 ≤ 1 := by nlinarith only [hαA₁τ, hnn]
      have h3 : 9 * A₁ ^ 2 * α ^ 2 * E k ^ 2 = 18 * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob := by
        rw [hEk_sq]; ring
      have hmul : 3 * α ^ 2 * A₁ ^ 2 * E (k - τ) ^ 2 ≤
          18 * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob +
            24 * (α * A₁ * (τ : ℝ)) ^ 2 * (α ^ 2 * rBound ^ 2) := by
        have hm := mul_le_mul_of_nonneg_left hEkt_sq (by positivity : 0 ≤ 3 * α ^ 2 * A₁ ^ 2)
        calc 3 * α ^ 2 * A₁ ^ 2 * E (k - τ) ^ 2
            ≤ 3 * α ^ 2 * A₁ ^ 2 * (3 * E k ^ 2 + 8 * (α * (τ : ℝ) * rBound) ^ 2) := hm
          _ = 9 * A₁ ^ 2 * α ^ 2 * E k ^ 2 +
                24 * (α * A₁ * (τ : ℝ)) ^ 2 * (α ^ 2 * rBound ^ 2) := by ring
          _ = 18 * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob +
                24 * (α * A₁ * (τ : ℝ)) ^ 2 * (α ^ 2 * rBound ^ 2) := by rw [h3]
      have h2 : 24 * (α * A₁ * (τ : ℝ)) ^ 2 * (α ^ 2 * rBound ^ 2) ≤ 1 * (α ^ 2 * rBound ^ 2) :=
        mul_le_mul_of_nonneg_right htail (by positivity)
      linarith only [hmul, h2]
    have hterm1 : 18 * A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob ≤
        9 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ) * ∫ ω, W_k ω ∂Prob := by
      have hp18 : 18 ≤ 9 * p * (τ : ℝ) := by nlinarith only [hp, hτ1]
      exact ((mul_le_mul_of_nonneg_right hp18
        (by positivity : 0 ≤ A₁ ^ 2 * α ^ 2 * ∫ ω, W_k ω ∂Prob)).trans_eq' (by ring)).trans_eq
        (by ring)
    have hterm2 : 2 * α ^ 2 * rBound ^ 2 ≤ p * rBound ^ 2 * α ^ 2 * (τ : ℝ) := by
      have hp2 : 2 ≤ p * (τ : ℝ) := by nlinarith only [hp, hτ1]
      exact ((mul_le_mul_of_nonneg_right hp2
        (by positivity : 0 ≤ rBound ^ 2 * α ^ 2)).trans_eq' (by ring)).trans_eq (by ring)
    linarith only [hcore, hcore2, hterm1, hterm2]
  have hTdet_eq : ∫ ω, Tdet ω ∂Prob = (1 - 2 * (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := by
    simp_rw [Tdet, integral_const_mul]
  rw [hTdet_eq] at hint_main
  have hle : 228 * p * A₁ ^ 2 * (τ : ℝ) * α ≤ 1 - γ_c := by
    have hmul := (mul_le_mul_of_nonneg_left hα_step
      (by positivity : 0 ≤ 228 * p * A₁ ^ 2)).trans_eq
      (mul_div_cancel₀ (1 - γ_c) (by positivity : (228 * p * A₁ ^ 2 : ℝ) ≠ 0))
    exact hmul.trans_eq' (by ring)
  have h24 : 24 * p * A₁ ^ 2 * (τ : ℝ) * α ≤ 1 - γ_c := by
    have hpnn : 0 ≤ p * A₁ ^ 2 * (τ : ℝ) * α := by positivity
    linarith only [hle, hpnn]
  have hcombine :
      (1 - 2 * (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob +
          (24 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ)) * ∫ ω, W_k ω ∂Prob ≤
        (1 - (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := by
    have h24_mul : (24 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ)) * ∫ ω, W_k ω ∂Prob ≤
        ((1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := by
      have h := mul_le_mul_of_nonneg_right h24 (mul_nonneg hα_pos.le hW_nn)
      calc (24 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ)) * ∫ ω, W_k ω ∂Prob
          = (24 * p * A₁ ^ 2 * (τ : ℝ) * α) * (α * ∫ ω, W_k ω ∂Prob) := by ring
        _ ≤ (1 - γ_c) * (α * ∫ ω, W_k ω ∂Prob) := h
        _ = ((1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := by ring
    calc (1 - 2 * (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob +
            (24 * p * A₁ ^ 2 * α ^ 2 * (τ : ℝ)) * ∫ ω, W_k ω ∂Prob
        ≤ (1 - 2 * (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob +
            ((1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := add_le_add le_rfl h24_mul
      _ = (1 - (1 - γ_c) * α) * ∫ ω, W_k ω ∂Prob := by ring
  linarith

/-- Sharp **General Weighted-$\ell_p$ Markovian SA Drift Theorem** ($2 \le p$, lag $\tau \ge 1$)
with exact First-Approach variance constant `18`: under an $L^2$-residual bound `rBound` and
conditional mixing-bias bound `(cMixA, cMixB)`, for any step size `α > 0` with
`α * τ ≤ (1 - γ_c) / (228 * p * (a₁ + 1)^2)` and all `k ≥ τ`,
$$\mathbb{E}[\|x_k - x^*\|_{\mu,p}^2] \le
\mathbb{E}[\|x_\tau - x^*\|_{\mu,p}^2] (1 - (1 - \gamma_c)\alpha)^{k-\tau} +
\frac{18 p \, r_{\mathrm{bd}}^2}{1 - \gamma_c} \alpha \tau.$$ -/
theorem saIter_weightedLp_sq_bound_general_sharp {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ rBound cMixA cMixB α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1)
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound)
    (hcMixA : cMixA ≤ 2 * (a₁ + 1)) (hcMixB : cMixB ≤ 2 * rBound)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hMix : ∀ (y₀ : 𝓨) (x : d → ℝ),
      weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
        (ENNReal.ofReal p) ≤
        α * (cMixA * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) + cMixB))
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) τ - xStar) (ENNReal.ofReal p)) ^ 2
          ∂Prob) * (1 - (1 - γ_c) * α) ^ (k - τ) +
        (18 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by
  let u : ℕ → ℝ := fun j ↦
    ∫ ω, lyapFun μ p (saIter F α x₀ (fun t ↦ Y t ω) j - xStar) ∂Prob
  have h1γ : 0 < 1 - γ_c := sub_pos.mpr hγc.2
  have hq0 : 0 ≤ 1 - (1 - γ_c) * α := step_alpha_contr_le hτ hγc ha₁ hp hα_pos hα_step
  have hq1 : 1 - (1 - γ_c) * α < 1 := by nlinarith
  have hrec : ∀ m : ℕ,
      u (τ + m + 1) ≤ (1 - (1 - γ_c) * α) * u (τ + m) + 9 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) :=
    fun m ↦ lyap_one_step_drift hM hMC hκ hμ hp hτ hγc ha₁ hrBound hcMixA hcMixB hLip hResL2
      hFix hContr hMix hα_pos hα_step x₀ (by omega)
  have hgeom := geom_recurrence_le hq0 hq1 (by positivity) hrec k hk
  have h2u (j : ℕ) :
      ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun t ↦ Y t ω) j - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob = 2 * u j := by
    dsimp only [u]; simp_rw [← two_mul_lyapFun μ p, integral_const_mul]
  rw [h2u k, h2u τ]
  have hdiv : 2 * (9 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) / (1 - (1 - (1 - γ_c) * α))) =
      (18 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by
    rw [show 1 - (1 - (1 - γ_c) * α) = (1 - γ_c) * α by ring]
    field_simp [h1γ.ne', hα_pos.ne']; ring
  calc 2 * u k ≤ 2 * (u τ * (1 - (1 - γ_c) * α) ^ (k - τ) +
          9 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) / (1 - (1 - (1 - γ_c) * α))) := by linarith
    _ = (2 * u τ) * (1 - (1 - γ_c) * α) ^ (k - τ) +
          2 * (9 * p * rBound ^ 2 * α ^ 2 * (τ : ℝ) / (1 - (1 - (1 - γ_c) * α))) := by ring
    _ = (2 * u τ) * (1 - (1 - γ_c) * α) ^ (k - τ) +
          (18 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by rw [hdiv]

/-- **General Weighted-$\ell_p$ Markovian SA Drift Theorem** ($2 \le p$, lag $\tau \ge 1$) with
Theorem 2.1 variance constant `228`:
$$\mathbb{E}[\|x_k - x^*\|_{\mu,p}^2] \le
\mathbb{E}[\|x_\tau - x^*\|_{\mu,p}^2] (1 - (1 - \gamma_c)\alpha)^{k-\tau} +
\frac{228 p \, r_{\mathrm{bd}}^2}{1 - \gamma_c} \alpha \tau.$$ -/
theorem saIter_weightedLp_sq_bound_general {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ rBound cMixA cMixB α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1)
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound)
    (hcMixA : cMixA ≤ 2 * (a₁ + 1)) (hcMixB : cMixB ≤ 2 * rBound)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hMix : ∀ (y₀ : 𝓨) (x : d → ℝ),
      weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
        (ENNReal.ofReal p) ≤
        α * (cMixA * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) + cMixB))
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) τ - xStar) (ENNReal.ofReal p)) ^ 2
          ∂Prob) * (1 - (1 - γ_c) * α) ^ (k - τ) +
        (228 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by
  have hsharp := saIter_weightedLp_sq_bound_general_sharp hM hMC hκ hμ hp hτ hγc ha₁ hrBound
    hcMixA hcMixB hLip hResL2 hFix hContr hMix hα_pos hα_step x₀ hk
  have h1γ : 0 < 1 - γ_c := sub_pos.mpr hγc.2
  have hcoeff : 0 ≤ (p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by positivity
  refine hsharp.trans (add_le_add le_rfl ?_)
  rw [show (18 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) =
        18 * ((p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ)) from by ring,
      show (228 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) =
        228 * ((p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ)) from by ring]
  linarith

/-- Full **General Weighted-$\ell_p$ Markovian SA Drift Theorem** ($2 \le p$, lag $\tau \ge 1$)
including the transient $[0, \tau]$ bound under an $L^2$-residual bound `rBound`:
$$\mathbb{E}[\|x_k - x^*\|_{\mu,p}^2] \le
\bigl((1 + \alpha a_1)^\tau \|x_0 - x^*\|_{\mu, p} + 2 \alpha \tau r_{\mathrm{bd}}\bigr)^2
(1 - (1 - \gamma_c)\alpha)^{k-\tau} +
\frac{228 p \, r_{\mathrm{bd}}^2}{1 - \gamma_c} \alpha \tau.$$ -/
theorem saIter_weightedLp_sq_bound_general_full {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ rBound cMixA cMixB α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1)
    (ha₁ : 0 ≤ a₁) (hrBound : 0 ≤ rBound)
    (hcMixA : cMixA ≤ 2 * (a₁ + 1)) (hcMixB : cMixB ≤ 2 * rBound)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hResL2 : ∀ j : ℕ, ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hMix : ∀ (y₀ : 𝓨) (x : d → ℝ),
      weightedLpNorm μ (∑ y : 𝓨, ((M_Y ^ τ) y₀ y - κ y) • (F x y - expectedSAOp κ F x))
        (ENNReal.ofReal p) ≤
        α * (cMixA * weightedLpNorm μ (x - xStar) (ENNReal.ofReal p) + cMixB))
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      ((1 + α * a₁) ^ τ * weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        2 * α * (τ : ℝ) * rBound) ^ 2 * (1 - (1 - γ_c) * α) ^ (k - τ) +
        (228 * p * rBound ^ 2 / (1 - γ_c)) * α * (τ : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  have hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 4 :=
    (step_alpha_A1_tau_le hγc ha₁ hp hα_step).trans (by norm_num)
  have hq0 : 0 ≤ 1 - (1 - γ_c) * α := step_alpha_contr_le hτ hγc ha₁ hp hα_pos hα_step
  have hgen := saIter_weightedLp_sq_bound_general hM hMC hκ hμ hp hτ hγc ha₁ hrBound hcMixA hcMixB
    hLip hResL2 hFix hContr hMix hα_pos hα_step x₀ hk
  have htau := saIter_tau_sq_le_of_resL2 hMC.adapted hμ (by linarith) ha₁ hrBound hα_pos hα_small
    hLip hResL2 x₀
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right htau (pow_nonneg hq0 (k - τ))) le_rfl)

/-- Sharp arbitrary-lag weighted-$\ell_p$ Markovian SA convergence bound ($2 \le p$, $1 \le \tau$)
with First-Approach variance constant `18`, under pointwise `(a₁, b₁)` bounds and
`M_Y.maxTvDist κ τ ≤ α`. -/
theorem saIter_weightedLp_sq_bound_with_lag_sharp {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ b₁ α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hTv : M_Y.maxTvDist κ τ ≤ α)
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
          (1 - (1 - γ_c) * α) ^ (k - τ) +
        (18 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (τ : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  let rBound : ℝ := (a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁
  have hrBound : 0 ≤ rBound :=
    add_nonneg (mul_nonneg (by linarith) (weightedLpNorm_nonneg hμ_nn _ _)) hb₁
  have hRes_pt (y : 𝓨) : weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) ≤ rBound := by
    have heq : F xStar y - xStar = (F xStar y - F 0 y) + F 0 y - xStar := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    have h1 := weightedLpNorm_add_le hμ_nn ((F xStar y - F 0 y) + F 0 y) (-xStar) hp1
    rw [← sub_eq_add_neg, weightedLpNorm_neg] at h1
    have h2 := weightedLpNorm_add_le hμ_nn (F xStar y - F 0 y) (F 0 y) hp1
    have h3 := hLip xStar 0 y; rw [sub_zero] at h3
    change weightedLpNorm μ (F xStar y - F 0 y + F 0 y - xStar) (ENNReal.ofReal p) ≤ rBound
    dsimp only [rBound]; linarith [hb₁_bd y]
  have hResL2 (j : ℕ) : ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2 := by
    have hint := ((isPrefix_eval Y (Nat.lt_succ_self j)).comp fun y ↦
      weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) ^ 2).integrable Prob hMC.adapted
    exact (integral_mono hint (integrable_const _) fun ω ↦
      pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_nn _ _) (hRes_pt (Y j ω)) 2).trans_eq (by simp)
  have hMix (y₀ : 𝓨) (x : d → ℝ) :=
    mixing_bias_tv_bound κ hμ_nn (by linarith) hγc.2.le hLip hb₁_bd hFix hContr hTv y₀ x
  have hgen := saIter_weightedLp_sq_bound_general_sharp hM hMC hκ hμ hp hτ hγc ha₁ hrBound le_rfl
    le_rfl hLip hResL2 hFix hContr hMix hα_pos hα_step x₀ hk
  have hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2 :=
    (step_alpha_A1_tau_le hγc ha₁ hp hα_step).trans (by norm_num)
  have htau := saIter_tau_sq_le_of_pointwise (Prob := Prob) (xStar := xStar) hMC.adapted hμ
    (by linarith) ha₁ hb₁ hα_pos hα_small hLip hb₁_bd x₀
  have hq0 : 0 ≤ 1 - (1 - γ_c) * α := step_alpha_contr_le hτ hγc ha₁ hp hα_pos hα_step
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right htau (pow_nonneg hq0 (k - τ))) le_rfl)

/-- Arbitrary-lag weighted-$\ell_p$ Markovian SA convergence bound ($2 \le p$, $1 \le \tau$)
under pointwise `(a₁, b₁)` bounds and TV lag condition `M_Y.maxTvDist κ τ ≤ α`. -/
theorem saIter_weightedLp_sq_bound_with_lag {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ b₁ α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hTv : M_Y.maxTvDist κ τ ≤ α)
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
          (1 - (1 - γ_c) * α) ^ (k - τ) +
        (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (τ : ℝ) := by
  have hsharp := saIter_weightedLp_sq_bound_with_lag_sharp hM hMC hκ hμ hp hτ hγc ha₁ hb₁ hLip
    hb₁_bd hFix hContr hTv hα_pos hα_step x₀ hk
  have h1γ : 0 < 1 - γ_c := sub_pos.mpr hγc.2
  have hcoeff : 0 ≤ (p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
      (1 - γ_c)) * α * (τ : ℝ) := by positivity
  refine hsharp.trans (add_le_add le_rfl ?_)
  rw [show (18 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
        (1 - γ_c)) * α * (τ : ℝ) =
        18 * ((p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (τ : ℝ)) from by ring,
      show (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
        (1 - γ_c)) * α * (τ : ℝ) =
        228 * ((p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (τ : ℝ)) from by ring]
  linarith

/-- Small-stepsize arbitrary-lag weighted-$\ell_p$ Markovian SA convergence bound ($2 \le p$,
$1 \le \tau$) replacing the transient offset $b_1 / (a_1 + 1)$ by $2 \alpha \tau b_1$, used for
linear SA (`thm:linear_SA`). -/
theorem saIter_weightedLp_sq_bound_with_lag_small {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ : 𝓨 → ℝ} (hκ : IsProbDist κ)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ b₁ α : ℝ} {τ : ℕ}
    (hτ : 1 ≤ τ) (hγc : γ_c ∈ Set.Ico (0 : ℝ) 1) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (hFix : expectedSAOp κ F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ F x₁ - expectedSAOp κ F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hTv : M_Y.maxTvDist κ τ ≤ α)
    (hα_pos : 0 < α)
    (hα_step : α * (τ : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : τ ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + 2 * α * (τ : ℝ) * b₁) ^ 2 *
          (1 - (1 - γ_c) * α) ^ (k - τ) +
        (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (τ : ℝ) := by
  have : Nonempty 𝓨 := hκ.nonempty
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr (by linarith)
  let rBound : ℝ := (a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁
  have hrBound : 0 ≤ rBound :=
    add_nonneg (mul_nonneg (by linarith) (weightedLpNorm_nonneg hμ_nn _ _)) hb₁
  have hRes_pt (y : 𝓨) : weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) ≤ rBound := by
    have heq : F xStar y - xStar = (F xStar y - F 0 y) + F 0 y - xStar := by
      ext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]
    have h1 := weightedLpNorm_add_le hμ_nn ((F xStar y - F 0 y) + F 0 y) (-xStar) hp1
    rw [← sub_eq_add_neg, weightedLpNorm_neg] at h1
    have h2 := weightedLpNorm_add_le hμ_nn (F xStar y - F 0 y) (F 0 y) hp1
    have h3 := hLip xStar 0 y; rw [sub_zero] at h3
    change weightedLpNorm μ (F xStar y - F 0 y + F 0 y - xStar) (ENNReal.ofReal p) ≤ rBound
    dsimp only [rBound]; linarith [hb₁_bd y]
  have hResL2 (j : ℕ) : ∫ ω, (weightedLpNorm μ (F xStar (Y j ω) - xStar)
      (ENNReal.ofReal p)) ^ 2 ∂Prob ≤ rBound ^ 2 := by
    have hint := ((isPrefix_eval Y (Nat.lt_succ_self j)).comp fun y ↦
      weightedLpNorm μ (F xStar y - xStar) (ENNReal.ofReal p) ^ 2).integrable Prob hMC.adapted
    exact (integral_mono hint (integrable_const _) fun ω ↦
      pow_le_pow_left₀ (weightedLpNorm_nonneg hμ_nn _ _) (hRes_pt (Y j ω)) 2).trans_eq (by simp)
  have hMix (y₀ : 𝓨) (x : d → ℝ) :=
    mixing_bias_tv_bound κ hμ_nn (by linarith) hγc.2.le hLip hb₁_bd hFix hContr hTv y₀ x
  have hgen := saIter_weightedLp_sq_bound_general hM hMC hκ hμ hp hτ hγc ha₁ hrBound le_rfl le_rfl
    hLip hResL2 hFix hContr hMix hα_pos hα_step x₀ hk
  have hα_small : α * (a₁ + 1) * (τ : ℝ) ≤ 1 / 2 :=
    (step_alpha_A1_tau_le hγc ha₁ hp hα_step).trans (by norm_num)
  have htau := saIter_tau_sq_le_of_pointwise_small (Prob := Prob) (xStar := xStar)
    hMC.adapted hμ (by linarith) ha₁ hb₁ hα_pos hα_small hLip hb₁_bd x₀
  have hq0 : 0 ≤ 1 - (1 - γ_c) * α := step_alpha_contr_le hτ hγc ha₁ hp hα_pos hα_step
  exact hgen.trans (add_le_add (mul_le_mul_of_nonneg_right htau (pow_nonneg hq0 (k - τ))) le_rfl)

/-- **Theorem 2.1 of Chen–Maguluri–Shakkottai (`thm:chen`, `appendix.tex:238-259`)**
for weighted-$\ell_p$ Markovian stochastic approximation, guarded by `2 ≤ p` and
`1 ≤ M_Y.mixingTime κ_Y α` and proved under standard Lean axioms via $(p - 1)$-smoothness:
$$\mathbb{E}[\|x_k - x^*\|_{\mu,p}^2] \le
\tilde{c}_1 (1 - (1 - \gamma_c)\alpha)^{k - t_\alpha(\mathcal{MC}_Y)} +
\frac{228 p \, \tilde{c}_2}{1 - \gamma_c} \alpha t_\alpha(\mathcal{MC}_Y)$$
for all $k \ge t_\alpha(\mathcal{MC}_Y)$, where
$\tilde{c}_1 = (\|x_0 - x^*\|_{\mu, p} + \|x_0\|_{\mu, p} + b_1 / (a_1 + 1))^2$ and
$\tilde{c}_2 = ((a_1 + 1)\|x^*\|_{\mu, p} + b_1)^2$. -/
theorem chen2021_lyapunov_thm_2_1 {Ω 𝓨 d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype 𝓨] [DecidableEq 𝓨] [MeasurableSpace 𝓨] [MeasurableSingletonClass 𝓨]
    [Fintype d]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {Y : ℕ → Ω → 𝓨} {M_Y : Matrix 𝓨 𝓨 ℝ} (hM : IsStochasticMatrix M_Y)
    (hMC : IsMarkovChain ℱ Y (stochasticMatrixKernel M_Y hM.nonneg hM.row_sum) Prob)
    {κ_Y : 𝓨 → ℝ} (hκ : IsProbDist κ_Y)
    {C₁ σ₁ : ℝ} (hC₁ : 0 < C₁) (hσ₁ : σ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hTv_geom : ∀ k : ℕ, M_Y.maxTvDist κ_Y k ≤ C₁ * σ₁ ^ k)
    {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    {F : (d → ℝ) → 𝓨 → d → ℝ} {xStar : d → ℝ}
    {γ_c a₁ b₁ α : ℝ}
    (hγc : γ_c ∈ Set.Ioo (0 : ℝ) 1) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hLip : ∀ x₁ x₂ y, weightedLpNorm μ (F x₁ y - F x₂ y) (ENNReal.ofReal p) ≤
      a₁ * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hb₁_bd : ∀ y, weightedLpNorm μ (F 0 y) (ENNReal.ofReal p) ≤ b₁)
    (hFix : expectedSAOp κ_Y F xStar = xStar)
    (hContr : ∀ x₁ x₂, weightedLpNorm μ (expectedSAOp κ_Y F x₁ - expectedSAOp κ_Y F x₂)
      (ENNReal.ofReal p) ≤ γ_c * weightedLpNorm μ (x₁ - x₂) (ENNReal.ofReal p))
    (hα_pos : 0 < α)
    (hτ : 1 ≤ M_Y.mixingTime κ_Y α)
    (hα_step : α * (M_Y.mixingTime κ_Y α : ℝ) ≤ (1 - γ_c) / (228 * p * (a₁ + 1) ^ 2))
    (x₀ : d → ℝ) {k : ℕ} (hk : M_Y.mixingTime κ_Y α ≤ k) :
    ∫ ω, (weightedLpNorm μ (saIter F α x₀ (fun j ↦ Y j ω) k - xStar) (ENNReal.ofReal p)) ^ 2
        ∂Prob ≤
      (weightedLpNorm μ (x₀ - xStar) (ENNReal.ofReal p) +
        weightedLpNorm μ x₀ (ENNReal.ofReal p) + b₁ / (a₁ + 1)) ^ 2 *
          (1 - (1 - γ_c) * α) ^ (k - M_Y.mixingTime κ_Y α) +
        (228 * p * ((a₁ + 1) * weightedLpNorm μ xStar (ENNReal.ofReal p) + b₁) ^ 2 /
          (1 - γ_c)) * α * (M_Y.mixingTime κ_Y α : ℝ) := by
  have hex : ∃ t : ℕ, M_Y.maxTvDist κ_Y t ≤ α := by
    obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (div_pos hα_pos hC₁) hσ₁.2
    refine ⟨t, (hTv_geom t).trans ?_⟩
    exact ((mul_lt_mul_of_pos_left ht hC₁).trans_eq (mul_div_cancel₀ α hC₁.ne')).le
  exact saIter_weightedLp_sq_bound_with_lag hM hMC hκ hμ hp hτ ⟨hγc.1.le, hγc.2⟩ ha₁.le hb₁.le
    hLip hb₁_bd hFix hContr (Matrix.maxTvDist_mixingTime_le hex) hα_pos hα_step x₀ hk

end LyapunovDrift

end Papers.arxiv_2106_12729

end
