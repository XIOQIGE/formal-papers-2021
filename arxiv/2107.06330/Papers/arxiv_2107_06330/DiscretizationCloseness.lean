module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Papers.arxiv_2107_06330.SemiDiscreteSwitching
public import Papers.arxiv_2107_06330.ContinuousIBP
public import Papers.arxiv_2107_06330.IbpMoments
public import Papers.arxiv_2107_06330.ShiftFiltration
public import Papers.arxiv_2107_06330.GaussianLaws

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.TimeMeasure

/-!
# Regime-Wise `L²` Euler Discretization Closeness (Subsection 4.1)

Proves `O(η²)` second-moment closeness between the continuous Ornstein–Uhlenbeck IBP increment
`contExpInc` and its geometric Euler–Maruyama counterpart `discExpSum` on any constant-regime
interval `[k₀ η, K η]` with `K η ≤ 1`, together with the resulting `L²` bounds for `ouZero`
vs `discConstBeta₀` needed in the proof of the `Ω(√η)` discretization lower bound for Subsection 4.1
of Lin–Wang–Zhang (`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».exp_neg_sub_one_sub_le_sq_div_two`,
  `Papers.«arxiv-2107.06330».one_sub_exp_neg_ge_half_of_le_one`,
  `Papers.«arxiv-2107.06330».abs_exp_neg_mul_sub_one_sub_pow_le`,
  `Papers.«arxiv-2107.06330».one_sub_inv_sq_pow_ge_half`: elementary exponential vs geometric
  decay inequalities.
* `Papers.«arxiv-2107.06330».discExpSum`, `Papers.«arxiv-2107.06330».contExpInc`,
  `Papers.«arxiv-2107.06330».integral_sq_exp_neg_ibpPrim_sub_brownian_le`,
  `Papers.«arxiv-2107.06330».integral_sq_contExpInc_sub_discExpSum_le`: one-step Itô-isometry
  and multi-step martingale-orthogonal `L²` closeness `≤ 3 η²`.
* `Papers.«arxiv-2107.06330».ouZero`, `Papers.«arxiv-2107.06330».discConstBeta₀`,
  `Papers.«arxiv-2107.06330».ouZero_eq_ouPathSeq_zero`,
  `Papers.«arxiv-2107.06330».discConstBeta₀_eq_discGridBeta_of_zeroState`,
  `Papers.«arxiv-2107.06330».integral_sq_ouZero_sub_discConstBeta₀_le`,
  `Papers.«arxiv-2107.06330».hasLaw_ouZero`: coordinate OU vs zero-state discrete Euler
  closeness and exact Gaussian law.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, `\label{full_discretization}`, lines 337–390).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Elementary Exponential vs Geometric Bounds -/

section ElementaryBounds

/-- For `x ≥ 0`, `exp(-x) - (1 - x) ≤ x² / 2`. -/
theorem exp_neg_sub_one_sub_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)) (-1 + t + Real.exp (-t)) t := by
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y + y ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun y : ℝ ↦ 1 - y) (0 - 1) t :=
        (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) (2 * t ^ 1 / 2) t :=
        (hasDerivAt_pow 2 t).div_const 2
      convert ha.fun_add hb using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert h1.fun_sub h2 using 1
    ring
  have hmono : MonotoneOn (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop : Continuous fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - Real.exp (-y)).continuousOn
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt) fun t _ ↦ ?_
    rw [(hderiv t).deriv]
    linarith [Real.add_one_le_exp (-t)]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  norm_num at h0
  linarith

/-- For `0 ≤ x ≤ 1`, `x / 2 ≤ 1 - exp(-x)`. -/
theorem one_sub_exp_neg_ge_half_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 := exp_neg_sub_one_sub_le_sq_div_two hx0
  have h2 : x ^ 2 ≤ x := by nlinarith
  linarith

/-- For `0 ≤ η ≤ 1 / 2` and `j : ℕ`, `0 ≤ exp(-j η) - (1 - η)^j ≤ j * (η² / 2)`. -/
theorem abs_exp_neg_mul_sub_one_sub_pow_le {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (j : ℕ) :
    0 ≤ Real.exp (-((j : ℝ) * η)) - (1 - η) ^ j ∧
      Real.exp (-((j : ℝ) * η)) - (1 - η) ^ j ≤ (j : ℝ) * (η ^ 2 / 2) := by
  have hd0 : 0 ≤ 1 - η := by linarith
  have hdc : 1 - η ≤ Real.exp (-η) := by linarith [Real.add_one_le_exp (-η)]
  have hc1 : Real.exp (-η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hdiff : Real.exp (-η) - (1 - η) ≤ η ^ 2 / 2 := exp_neg_sub_one_sub_le_sq_div_two hη0
  induction j with
  | zero => simp
  | succ j ih =>
    have ha1 : Real.exp (-((j : ℝ) * η)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg j) hη0))
    have hb0 : 0 ≤ (1 - η) ^ j := pow_nonneg hd0 j
    have hb1 : (1 - η) ^ j ≤ 1 := pow_le_one₀ hd0 (by linarith)
    have hsplit : Real.exp (-(((j + 1 : ℕ) : ℝ) * η)) - (1 - η) ^ (j + 1) =
        Real.exp (-η) * (Real.exp (-((j : ℝ) * η)) - (1 - η) ^ j) +
          (Real.exp (-η) - (1 - η)) * (1 - η) ^ j := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, neg_add, Real.exp_add, pow_succ']
      ring
    rw [hsplit]
    refine ⟨add_nonneg (mul_nonneg (Real.exp_pos _).le ih.1)
        (mul_nonneg (sub_nonneg.mpr hdc) hb0), ?_⟩
    calc Real.exp (-η) * (Real.exp (-((j : ℝ) * η)) - (1 - η) ^ j) +
            (Real.exp (-η) - (1 - η)) * (1 - η) ^ j
        ≤ 1 * ((j : ℝ) * (η ^ 2 / 2)) + (η ^ 2 / 2) * 1 :=
          add_le_add (mul_le_mul hc1 ih.2 ih.1 zero_le_one)
            (mul_le_mul hdiff hb1 hb0 (by positivity))
      _ = (((j + 1 : ℕ) : ℝ) * (η ^ 2 / 2)) := by push_cast; ring

/-- For `N ≥ 4`, `(1 - (N⁻¹)²) ^ N ≥ 1 / 2`. -/
theorem one_sub_inv_sq_pow_ge_half {N : ℕ} (hN : 4 ≤ N) :
    (1 / 2 : ℝ) ≤ (1 - ((N : ℝ)⁻¹) ^ 2) ^ N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_le : (N : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [one_div, inv_le_inv₀ hNpos (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast hN
  have hge : (-2 : ℝ) ≤ -(((N : ℝ)⁻¹) ^ 2) := by
    nlinarith [hinv_le, inv_nonneg.mpr hNpos.le]
  have hbern := one_add_mul_le_pow hge N
  rw [← sub_eq_add_neg] at hbern
  have hcalc : (1 / 2 : ℝ) ≤ 1 + (N : ℝ) * -(((N : ℝ)⁻¹) ^ 2) := by
    have hmul : (N : ℝ) * ((N : ℝ)⁻¹) ^ 2 = (N : ℝ)⁻¹ := by
      rw [sq, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]
    linarith
  exact hcalc.trans hbern

end ElementaryBounds

/-! ### 2. Continuous vs Discrete Step Increments and `L²` Closeness -/

section StepError

private lemma memLp_finset_range_sum {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
    (n : ℕ) (f : ℕ → α → ℝ) (hf : ∀ m < n, MemLp (f m) p μ) :
    MemLp (fun x ↦ ∑ m ∈ Finset.range n, f m x) p μ := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact MemLp.zero
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [show (fun x ↦ ∑ m ∈ Finset.range n, f m x + f n x) =
        (fun x ↦ ∑ m ∈ Finset.range n, f m x) + f n from rfl]
    exact (ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).add (hf n (Nat.lt_succ_self n))

private lemma integral_finset_range_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (n : ℕ) (f : ℕ → α → ℝ) (hf : ∀ m < n, MemLp (f m) 2 μ) :
    ∫ x, (∑ m ∈ Finset.range n, f m x) ∂μ = ∑ m ∈ Finset.range n, ∫ x, f m x ∂μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hint_s : Integrable (fun x ↦ ∑ m ∈ Finset.range n, f m x) μ :=
      (memLp_finset_range_sum n f fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).integrable one_le_two
    have hint_n : Integrable (f n) μ := (hf n (Nat.lt_succ_self n)).integrable one_le_two
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hint_s hint_n, ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)]

private lemma hasLaw_reLDBrownian_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    HasLaw (fun ω : ReLDSpace d ↦ reLDBrownian d j t ω - reLDBrownian d j s ω)
      (gaussianReal 0 (t - s)) (reLDMeasure d) := by
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d))
      (reLDMeasure d) (multiWienerMeasure (Fin 2 × Fin d)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  rw [show (fun ω : ReLDSpace d ↦ reLDBrownian d j t ω - reLDBrownian d j s ω) =
      (multiWienerCoord j t - multiWienerCoord j s) ∘ Prod.fst by
    ext ω; simp only [Function.comp_apply, Pi.sub_apply, reLDBrownian_apply]]
  exact (hasLaw_sub_multiWienerCoord j hst).comp hmp.hasLaw

private lemma memLp_reLDBrownian_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω : ReLDSpace d ↦ reLDBrownian d j t ω - reLDBrownian d j s ω) 2
      (reLDMeasure d) := by
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d))
      (reLDMeasure d) (multiWienerMeasure (Fin 2 × Fin d)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  have h := (memLp_sub_multiWienerCoord j hst 2).comp_measurePreserving hmp
  simpa only [reLDBrownian_def, Function.comp_def, ENNReal.coe_ofNat] using h

private lemma integral_reLDBrownian_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω : ReLDSpace d, (reLDBrownian d j t ω - reLDBrownian d j s ω) ∂reLDMeasure d = 0 := by
  rw [(hasLaw_reLDBrownian_sub j hst).integral_eq, integral_id_gaussianReal]

/-- Discrete geometric-decay Brownian increment sum from grid index `k₀` to `K`. -/
def discExpSum {d : ℕ} (η : ℝ) (i : Fin 2 × Fin d) (k₀ K : ℕ) (ω : ReLDSpace d) : ℝ :=
  ∑ m ∈ Finset.range (K - k₀),
    (1 - η) ^ (K - k₀ - 1 - m) *
      (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
        reLDBrownian d i (gridTime η (k₀ + m)) ω)

/-- Definitional unfolding of `discExpSum`. -/
theorem discExpSum_def {d : ℕ} (η : ℝ) (i : Fin 2 × Fin d) (k₀ K : ℕ) (ω : ReLDSpace d) :
    discExpSum η i k₀ K ω =
      ∑ m ∈ Finset.range (K - k₀),
        (1 - η) ^ (K - k₀ - 1 - m) *
          (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
            reLDBrownian d i (gridTime η (k₀ + m)) ω) := by rfl

/-- Discounted continuous OU IBP increment from grid index `k₀` to `K`. -/
def contExpInc {d : ℕ} (η : ℝ) (i : Fin 2 × Fin d) (k₀ K : ℕ) (ω : ReLDSpace d) : ℝ :=
  Real.exp (-(gridTime η K : ℝ)) *
    (ibpPrim i (gridTime η K) ω - ibpPrim i (gridTime η k₀) ω)

/-- Definitional unfolding of `contExpInc`. -/
theorem contExpInc_def {d : ℕ} (η : ℝ) (i : Fin 2 × Fin d) (k₀ K : ℕ) (ω : ReLDSpace d) :
    contExpInc η i k₀ K ω =
      Real.exp (-(gridTime η K : ℝ)) *
        (ibpPrim i (gridTime η K) ω - ibpPrim i (gridTime η k₀) ω) := by rfl

/-- `discExpSum η i k₀ K` is `reLDFullClockFiltration d (gridTime η K)`-measurable when `0 ≤ η`
and `k₀ ≤ K`. -/
theorem measurable_discExpSum {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (i : Fin 2 × Fin d) {k₀ K : ℕ}
    (hk : k₀ ≤ K) :
    Measurable[reLDFullClockFiltration d (gridTime η K)] (discExpSum η i k₀ K) := by
  let _ : MeasurableSpace (ReLDSpace d) := reLDFullClockFiltration d (gridTime η K)
  rw [show discExpSum η i k₀ K = fun ω ↦ ∑ m ∈ Finset.range (K - k₀),
      (1 - η) ^ (K - k₀ - 1 - m) *
        (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
          reLDBrownian d i (gridTime η (k₀ + m)) ω) from funext (discExpSum_def η i k₀ K)]
  refine Finset.measurable_fun_sum _ fun m hm ↦ ?_
  have hm_lt : m < K - k₀ := Finset.mem_range.mp hm
  have h1 : k₀ + m + 1 ≤ K := by omega
  have h0 : k₀ + m ≤ K := by omega
  have hW (k : ℕ) (hkle : k ≤ K) :
      Measurable[reLDFullClockFiltration d (gridTime η K)]
        (reLDBrownian d i (gridTime η k)) :=
    ((isFilteredIndepPreBrownian_reLD d 1).2.2.1 i (gridTime η k)).mono
      ((reLDFiltration_le_reLDFullClockFiltration d 1 _).trans
        ((reLDFullClockFiltration d).mono (monotone_gridTime hη hkle)))
      le_rfl
  exact measurable_const.mul ((hW (k₀ + m + 1) h1).sub (hW (k₀ + m) h0))

private lemma gridTime_add {η : ℝ} (hη : 0 ≤ η) (a b : ℕ) :
    gridTime η (a + b) = gridTime η a + gridTime η b := by
  apply NNReal.coe_injective
  rw [NNReal.coe_add, gridTime_coe_of_nonneg hη, gridTime_coe_of_nonneg hη,
    gridTime_coe_of_nonneg hη, Nat.cast_add]
  ring

/-- `discExpSum η i k₀ K` is measurable with respect to the post-`gridTime η k₀` Brownian shift
`reLDShiftSigma d i (gridTime η k₀)` when `0 ≤ η`. -/
theorem measurable_discExpSum_shiftSigma {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (i : Fin 2 × Fin d)
    (k₀ K : ℕ) :
    Measurable[reLDShiftSigma d i (gridTime η k₀)] (discExpSum η i k₀ K) := by
  let s₀ := gridTime η k₀
  let Φ : ReLDSpace d → ℝ≥0 → ℝ := fun ω u ↦
    multiWienerCoord i (s₀ + u) ω.1 - multiWienerCoord i s₀ ω.1
  have hΦ_m (u : ℝ≥0) : Measurable[reLDShiftSigma d i s₀] (fun ω ↦ Φ ω u) := by
    have h1 : @Measurable (MultiWienerSpace (Fin 2 × Fin d)) (ℝ≥0 → ℝ)
        (multiWienerShiftSigma (Fin 2 × Fin d) i s₀) inferInstance
        (fun ω₁ u' ↦ multiWienerCoord i (s₀ + u') ω₁ - multiWienerCoord i s₀ ω₁) := by
      rw [multiWienerShiftSigma_def]
      exact comap_measurable _
    have h2 : @Measurable (ReLDSpace d) (MultiWienerSpace (Fin 2 × Fin d))
        (reLDShiftSigma d i s₀) (multiWienerShiftSigma (Fin 2 × Fin d) i s₀) Prod.fst := by
      rw [reLDShiftSigma_def]
      exact comap_measurable Prod.fst
    exact ((measurable_pi_apply u).comp h1).comp h2
  let _ : MeasurableSpace (ReLDSpace d) := reLDShiftSigma d i s₀
  have heq : discExpSum η i k₀ K = fun ω ↦ ∑ m ∈ Finset.range (K - k₀),
      (1 - η) ^ (K - k₀ - 1 - m) * (Φ ω (gridTime η (m + 1)) - Φ ω (gridTime η m)) := by
    ext ω
    simp only [discExpSum_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Φ, reLDBrownian_apply, s₀, ← gridTime_add hη k₀ (m + 1),
      ← gridTime_add hη k₀ m]
    ring
  rw [heq]
  exact Finset.measurable_fun_sum _ fun m _ ↦
    measurable_const.mul ((hΦ_m (gridTime η (m + 1))).sub (hΦ_m (gridTime η m)))

/-- `discExpSum η i k₀ K` belongs to `L²(reLDMeasure d)`. -/
theorem memLp_discExpSum {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (i : Fin 2 × Fin d) (k₀ K : ℕ) :
    MemLp (discExpSum η i k₀ K) 2 (reLDMeasure d) := by
  rw [show discExpSum η i k₀ K = fun ω ↦ ∑ m ∈ Finset.range (K - k₀),
      (1 - η) ^ (K - k₀ - 1 - m) *
        (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
          reLDBrownian d i (gridTime η (k₀ + m)) ω) from funext (discExpSum_def η i k₀ K)]
  exact memLp_finset_range_sum (K - k₀) _ fun m _ ↦
    (memLp_reLDBrownian_sub i (monotone_gridTime hη (Nat.le_succ (k₀ + m)))).const_mul _

/-- `discExpSum η i k₀ K` has mean `0` under `reLDMeasure d`. -/
theorem integral_discExpSum {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (i : Fin 2 × Fin d) (k₀ K : ℕ) :
    ∫ ω, discExpSum η i k₀ K ω ∂reLDMeasure d = 0 := by
  rw [show discExpSum η i k₀ K = fun ω ↦ ∑ m ∈ Finset.range (K - k₀),
      (1 - η) ^ (K - k₀ - 1 - m) *
        (reLDBrownian d i (gridTime η (k₀ + m + 1)) ω -
          reLDBrownian d i (gridTime η (k₀ + m)) ω) from funext (discExpSum_def η i k₀ K),
    integral_finset_range_sum (K - k₀) _ fun m _ ↦
      (memLp_reLDBrownian_sub i (monotone_gridTime hη (Nat.le_succ (k₀ + m)))).const_mul _]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [integral_const_mul,
    integral_reLDBrownian_sub i (monotone_gridTime hη (Nat.le_succ (k₀ + m))), mul_zero]

/-- One-step `L²` difference between `exp(-t) (ibpPrim j t - ibpPrim j s)` and
`W_j(t) - W_j(s)` is bounded by `(t - s)³`. -/
theorem integral_sq_exp_neg_ibpPrim_sub_brownian_le {d : ℕ} (j : Fin 2 × Fin d)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω) -
        (reLDBrownian d j t ω - reLDBrownian d j s ω)) ^ 2 ∂reLDMeasure d ≤
      ((t : ℝ) - (s : ℝ)) ^ 3 := by
  let P := reLDMeasure d
  let ℱ := reLDFiltration d 1
  let hW := (isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j
  have hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ reLDBrownian d j u ω) :=
    .of_forall (continuous_reLDBrownian d j)
  let H₀ : ℝ≥0 → ReLDSpace d → ℝ := fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0
  let H₁ : ℝ≥0 → ReLDSpace d → ℝ :=
    fun u _ ↦ if u ≤ t then Real.exp ((u : ℝ) - (t : ℝ)) else 0
  let H₂ : ℝ≥0 → ReLDSpace d → ℝ := fun _ _ ↦ (1 : ℝ)
  let H : ℝ≥0 → ReLDSpace d → ℝ := H₁ - H₂
  have hH₀ : BrownianIntegrable ℱ P H₀ := brownianIntegrable_exp_ite_le ℱ P t
  have hH₁_eq : (fun u ω ↦ Real.exp (-(t : ℝ)) * H₀ u ω) = H₁ := by
    ext u _
    dsimp only [H₀, H₁]
    split_ifs
    · rw [← Real.exp_add]; congr 1; ring
    · rw [mul_zero]
  have hH₁ : BrownianIntegrable ℱ P H₁ := hH₁_eq ▸ hH₀.const_mul (Real.exp (-(t : ℝ)))
  have hH₂ : BrownianIntegrable ℱ P H₂ :=
    brownianIntegrable_of_bound stronglyMeasurable_const (K := 1) fun _ _ ↦ by norm_num
  have hH : BrownianIntegrable ℱ P H := hH₁.sub hH₂
  have hae : (fun ω ↦ Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω) -
        (reLDBrownian d j t ω - reLDBrownian d j s ω)) =ᵐ[P]
      fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω := by
    filter_upwards [ae_ibpPrim_eq_itoIntegral 1 j t,
      (hW.itoIntegral_const_mul_indist hc hH₀ (Real.exp (-(t : ℝ)))).ae_eq_eval t,
      (hW.itoIntegral_const_mul_indist hc hH₀ (Real.exp (-(t : ℝ)))).ae_eq_eval s,
      (hW.itoIntegral_one_indist hc).ae_eq_eval t,
      (hW.itoIntegral_one_indist hc).ae_eq_eval s,
      (hW.itoIntegral_sub_indist hc hH₁ hH₂).ae_eq_eval t,
      (hW.itoIntegral_sub_indist hc hH₁ hH₂).ae_eq_eval s] with
      ω hibp hc_t hc_s h1_t h1_s hsub_t hsub_s
    have hmul_t : hW.itoIntegral H₁ t ω = Real.exp (-(t : ℝ)) * hW.itoIntegral H₀ t ω := by
      simpa [hH₁_eq] using hc_t
    have hmul_s : hW.itoIntegral H₁ s ω = Real.exp (-(t : ℝ)) * hW.itoIntegral H₀ s ω := by
      simpa [hH₁_eq] using hc_s
    have hst1 : hW.itoIntegral H₂ t ω = reLDBrownian d j t ω := h1_t
    have hst2 : hW.itoIntegral H₂ s ω = reLDBrownian d j s ω := h1_s
    have hst3 : hW.itoIntegral H t ω = hW.itoIntegral H₁ t ω - hW.itoIntegral H₂ t ω := hsub_t
    have hst4 : hW.itoIntegral H s ω = hW.itoIntegral H₁ s ω - hW.itoIntegral H₂ s ω := hsub_s
    rw [hibp t le_rfl, hibp s hst, hst3, hst4, hmul_t, hmul_s, hst1, hst2]
    ring
  have hae2 : (fun ω ↦ (Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω) -
      (reLDBrownian d j t ω - reLDBrownian d j s ω)) ^ 2) =ᵐ[P]
      fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) ^ 2 :=
    hae.mono fun _ h ↦ congrArg (· ^ 2) h
  rw [integral_congr_ae hae2, hW.integral_sq_itoIntegral_sub hc hH hst]
  have htime_prod (u : ℝ≥0) :
      ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) =
        ∫ v in Set.Ioc 0 u, (H v (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2 ∂nnvolume := by
    have hsm : Measurable (fun v : ℝ≥0 ↦ (H v (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2) := by
      refine Measurable.pow_const ?_ 2
      exact (Measurable.ite measurableSet_Iic
        (Real.continuous_exp.comp (NNReal.continuous_coe.sub continuous_const)).measurable
        measurable_const).sub measurable_const
    have hint_t : Integrable (fun p : ℝ≥0 × ReLDSpace d ↦ (H p.1 p.2) ^ 2)
        ((timeMeasure u).prod P) := by
      refine Integrable.of_bound ((hsm.comp measurable_fst).aestronglyMeasurable.congr
        (.of_forall fun p ↦ rfl)) ((1 + Real.exp (u : ℝ)) ^ 2 + 1) ?_
      have hnull : ((timeMeasure u).prod P) ((Set.Ioc 0 u)ᶜ ×ˢ (Set.univ : Set (ReLDSpace d))) =
          0 := by
        rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
          Set.compl_inter_self, measure_empty, zero_mul]
      refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun ⟨v, _⟩ hv ↦ ?_
      have hv_le : v ≤ u := (by simpa using hv : v ∈ Set.Ioc 0 u).2
      dsimp only [H, H₁, H₂, Pi.sub_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs with hvt
      · have hexp : 0 ≤ Real.exp ((v : ℝ) - (t : ℝ)) ∧ Real.exp ((v : ℝ) - (t : ℝ)) ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
            (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hvt))⟩
        have hsq : (Real.exp ((v : ℝ) - (t : ℝ)) - 1) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (1 + Real.exp (u : ℝ))]
      · norm_num; positivity
    rw [show (fun p : ℝ≥0 × ReLDSpace d ↦ (H p.1 p.2) ^ 2) =
        fun p ↦ (H p.1 (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2 by ext ⟨v, _⟩; rfl]
    rw [integral_prod _ (by convert hint_t using 1),
      show (fun v : ℝ≥0 ↦ ∫ _ : ReLDSpace d,
          (H v (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2 ∂P) =
        fun v ↦ (H v (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2 by
      ext v; simp [integral_const, probReal_univ]]
    rw [timeMeasure_def, ← nnvolume_def]
  rw [htime_prod t, htime_prod s]
  let g : ℝ≥0 → ℝ := fun v ↦ (H v (0, (fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0))) ^ 2
  have hg_int (u : ℝ≥0) : IntegrableOn g (Set.Ioc 0 u) nnvolume := by
    refine IntegrableOn.of_bound (by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top) ?_ 1 ?_
    · refine ((Measurable.pow_const ((Measurable.ite measurableSet_Iic
        (Real.continuous_exp.comp (NNReal.continuous_coe.sub continuous_const)).measurable
        measurable_const).sub measurable_const) 2).aestronglyMeasurable)
    · filter_upwards with v
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [g, H, H₁, H₂, Pi.sub_apply]
      split_ifs with hvt
      · have hexp : 0 ≤ Real.exp ((v : ℝ) - (t : ℝ)) ∧ Real.exp ((v : ℝ) - (t : ℝ)) ≤ 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
            (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hvt))⟩
        nlinarith
      · norm_num
  have hsplit : (∫ v in Set.Ioc 0 t, g v ∂nnvolume) =
      (∫ v in Set.Ioc 0 s, g v ∂nnvolume) + ∫ v in Set.Ioc s t, g v ∂nnvolume := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hg_int s) ((hg_int t).mono_set (Set.Ioc_subset_Ioc_left zero_le)),
      Set.Ioc_union_Ioc_eq_Ioc zero_le hst]
  rw [hsplit, add_sub_cancel_left]
  have hbd : ∀ v ∈ Set.Ioc s t, g v ≤ ((t : ℝ) - (s : ℝ)) ^ 2 := by
    intro v hv
    have hvt : v ≤ t := hv.2
    have hsv : (s : ℝ) ≤ (v : ℝ) := NNReal.coe_le_coe.mpr hv.1.le
    have hv_le_t : (v : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hvt
    dsimp only [g, H, H₁, H₂, Pi.sub_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvt h]
    have h1 : 1 + ((v : ℝ) - (t : ℝ)) ≤ Real.exp ((v : ℝ) - (t : ℝ)) := by
      linarith [Real.add_one_le_exp ((v : ℝ) - (t : ℝ))]
    have h2 : Real.exp ((v : ℝ) - (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have habs : |Real.exp ((v : ℝ) - (t : ℝ)) - 1| ≤ (t : ℝ) - (s : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hmono := setIntegral_mono_on ((hg_int t).mono_set (Set.Ioc_subset_Ioc_left zero_le))
    (integrableOn_const (hs := by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top)) measurableSet_Ioc
    hbd
  rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal,
    NNReal.coe_sub hst] at hmono
  exact hmono.trans_eq (by ring)

private lemma orthogonal_sum_sq_integral {d : ℕ} {η : ℝ} (hη : 0 < η) (i : Fin 2 × Fin d)
    (k₀ : ℕ) (δ : ℕ → ReLDSpace d → ℝ)
    (hδ_m1 : ∀ m, Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))] (δ m))
    (hδ_m2 : ∀ m, Measurable[reLDShiftSigma d i (gridTime η (k₀ + m))] (δ m))
    (hδ_lp : ∀ m, MemLp (δ m) 2 (reLDMeasure d))
    (hδ_zero : ∀ m, ∫ ω, δ m ω ∂reLDMeasure d = 0) (n : ℕ) :
    ∫ ω, (∑ m ∈ Finset.range n, δ m ω) ^ 2 ∂reLDMeasure d =
      ∑ m ∈ Finset.range n, ∫ ω, (δ m ω) ^ 2 ∂reLDMeasure d := by
  let P := reLDMeasure d
  induction n with
  | zero => simp
  | succ n ih =>
    let S : ReLDSpace d → ℝ := fun ω ↦ ∑ m ∈ Finset.range n, δ m ω
    have hS_m : Measurable[reLDFullClockFiltration d (gridTime η (k₀ + n))] S := by
      let _ : MeasurableSpace (ReLDSpace d) := reLDFullClockFiltration d (gridTime η (k₀ + n))
      refine Finset.measurable_fun_sum _ fun m hm ↦ ?_
      have hle : k₀ + m + 1 ≤ k₀ + n := Nat.succ_le_of_lt (Finset.mem_range.mp hm) |> fun h ↦ by
        omega
      exact (hδ_m1 m).mono
        ((reLDFullClockFiltration d).mono (monotone_gridTime hη.le hle)) le_rfl
    have hS_lp : MemLp S 2 P := memLp_finset_range_sum n δ fun m _ ↦ hδ_lp m
    have hind : IndepFun S (δ n) P := by
      rw [IndepFun_iff_Indep]
      exact (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (indep_reLDShiftSigma_reLDFullClock d i (gridTime η (k₀ + n)))
          (hδ_m2 n).comap_le)
        hS_m.comap_le).symm
    have hcross : ∫ ω, S ω * δ n ω ∂P = 0 := by
      rw [show (fun ω ↦ S ω * δ n ω) = S * δ n from rfl,
        hind.integral_mul_eq_mul_integral (hS_lp.aestronglyMeasurable)
          ((hδ_lp n).aestronglyMeasurable), hδ_zero n, mul_zero]
    have hsplit : (fun ω ↦ (∑ m ∈ Finset.range (n + 1), δ m ω) ^ 2) =
        fun ω ↦ (S ω ^ 2 + 2 * (S ω * δ n ω)) + δ n ω ^ 2 := by
      ext ω; simp only [Finset.sum_range_succ, S]; ring
    have hS2_int : Integrable (fun ω ↦ S ω ^ 2) P := hS_lp.integrable_sq
    have hSδ_int : Integrable (fun ω ↦ 2 * (S ω * δ n ω)) P :=
      (hS_lp.integrable_mul (hδ_lp n)).const_mul 2
    have h12_int : Integrable (fun ω ↦ S ω ^ 2 + 2 * (S ω * δ n ω)) P := by
      rw [show (fun ω ↦ S ω ^ 2 + 2 * (S ω * δ n ω)) =
          (fun ω ↦ S ω ^ 2) + (fun ω ↦ 2 * (S ω * δ n ω)) from rfl]
      exact hS2_int.add hSδ_int
    rw [hsplit, integral_add h12_int (hδ_lp n).integrable_sq, integral_add hS2_int hSδ_int,
      integral_const_mul, hcross, mul_zero, add_zero, ih, Finset.sum_range_succ]

/-- Multi-step `L²` closeness: on any constant-regime interval `[k₀ η, K η]` with `K η ≤ 1` and
`0 < η ≤ 1 / 2`, `E[(contExpInc η i k₀ K - discExpSum η i k₀ K)²] ≤ 3 η²`. -/
theorem integral_sq_contExpInc_sub_discExpSum_le {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    (hη1 : η ≤ 1 / 2) (i : Fin 2 × Fin d) {k₀ K : ℕ} (hk : k₀ ≤ K) (hKη : (K : ℝ) * η ≤ 1) :
    ∫ ω, (contExpInc η i k₀ K ω - discExpSum η i k₀ K ω) ^ 2 ∂reLDMeasure d ≤ 3 * η ^ 2 := by
  let P := reLDMeasure d
  let n := K - k₀
  let j (m : ℕ) : ℕ := n - 1 - m
  let Y (m : ℕ) (ω : ReLDSpace d) : ℝ :=
    Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)) *
      (ibpPrim i (gridTime η (k₀ + m + 1)) ω - ibpPrim i (gridTime η (k₀ + m)) ω)
  let ΔW (m : ℕ) (ω : ReLDSpace d) : ℝ :=
    reLDBrownian d i (gridTime η (k₀ + m + 1)) ω - reLDBrownian d i (gridTime η (k₀ + m)) ω
  let δ (m : ℕ) (ω : ReLDSpace d) : ℝ :=
    Real.exp (-((j m : ℝ) * η)) * Y m ω - (1 - η) ^ (j m) * ΔW m ω
  have heq : (fun ω ↦ contExpInc η i k₀ K ω - discExpSum η i k₀ K ω) =
      fun ω ↦ ∑ m ∈ Finset.range n, δ m ω := by
    ext ω
    have htele : ibpPrim i (gridTime η K) ω - ibpPrim i (gridTime η k₀) ω =
        ∑ m ∈ Finset.range n,
          (ibpPrim i (gridTime η (k₀ + m + 1)) ω - ibpPrim i (gridTime η (k₀ + m)) ω) := by
      have hsub := Finset.sum_range_sub (fun m ↦ ibpPrim i (gridTime η (k₀ + m)) ω) n
      simp only [Nat.add_zero, show k₀ + n = K by omega] at hsub
      exact hsub.symm
    rw [contExpInc_def, htele, Finset.mul_sum, discExpSum_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hexp : Real.exp (-(gridTime η K : ℝ)) =
        Real.exp (-((j m : ℝ) * η)) * Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      rw [gridTime_coe_of_nonneg hη0.le, gridTime_coe_of_nonneg hη0.le]
      have hj_coe : (j m : ℝ) = (K : ℝ) - ((k₀ + m + 1 : ℕ) : ℝ) := by
        dsimp only [j, n]
        have hle : k₀ + m + 1 ≤ K := by omega
        push_cast [show K - k₀ - 1 - m = K - (k₀ + m + 1) by omega]
        exact (Nat.cast_sub hle).trans (by push_cast; ring)
      rw [hj_coe]
      ring
    dsimp only [δ, Y, ΔW]
    rw [hexp, mul_assoc]
  have hY_m1 (m : ℕ) :
      Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))] (Y m) := by
    let _ : MeasurableSpace (ReLDSpace d) :=
      reLDFullClockFiltration d (gridTime η (k₀ + m + 1))
    have heqY : Y m = fun ω ↦ Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)) *
        (ibpPrimW i (gridTime η (k₀ + m + 1)) ω.1 - ibpPrimW i (gridTime η (k₀ + m)) ω.1) := by
      ext ω; simp only [Y, ibpPrim_eq_ibpPrimW]
    have hm1 : Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))]
        (fun ω : ReLDSpace d ↦ ibpPrimW i (gridTime η (k₀ + m + 1)) ω.1) :=
      (measurable_ibpPrimW_of_le i le_rfl).comp
        ((comap_measurable Prod.fst).mono
          (reLDFullClockFiltration_apply d _ ▸ le_sup_left) le_rfl)
    have hm0 : Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))]
        (fun ω : ReLDSpace d ↦ ibpPrimW i (gridTime η (k₀ + m)) ω.1) :=
      (measurable_ibpPrimW_of_le i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).comp
        ((comap_measurable Prod.fst).mono
          (reLDFullClockFiltration_apply d _ ▸ le_sup_left) le_rfl)
    rw [heqY]
    exact measurable_const.mul (hm1.sub hm0)
  have hW_m1 (m : ℕ) :
      Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))] (ΔW m) := by
    let _ : MeasurableSpace (ReLDSpace d) :=
      reLDFullClockFiltration d (gridTime η (k₀ + m + 1))
    have hw1 : Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))]
        (reLDBrownian d i (gridTime η (k₀ + m + 1))) :=
      ((isFilteredIndepPreBrownian_reLD d 1).2.2.1 i _).mono
        (reLDFiltration_le_reLDFullClockFiltration d 1 _) le_rfl
    have hw0 : Measurable[reLDFullClockFiltration d (gridTime η (k₀ + m + 1))]
        (reLDBrownian d i (gridTime η (k₀ + m))) :=
      ((isFilteredIndepPreBrownian_reLD d 1).2.2.1 i _).mono
        ((reLDFiltration_le_reLDFullClockFiltration d 1 _).trans
          ((reLDFullClockFiltration d).mono (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))))
        le_rfl
    exact hw1.sub hw0
  have hY_m2 (m : ℕ) :
      Measurable[reLDShiftSigma d i (gridTime η (k₀ + m))] (Y m) :=
    (measurable_ibpPrim_sub_shiftSigma i
      (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).const_mul _
  have hW_m2 (m : ℕ) :
      Measurable[reLDShiftSigma d i (gridTime η (k₀ + m))] (ΔW m) := by
    let s₀ := gridTime η (k₀ + m)
    have hs1 : gridTime η (k₀ + m + 1) = s₀ + gridTime η 1 := gridTime_add hη0.le (k₀ + m) 1
    have heqW : ΔW m = ((fun (f : ℝ≥0 → ℝ) ↦ f (gridTime η 1)) ∘
        (fun ω₁ u ↦ multiWienerCoord i (s₀ + u) ω₁ - multiWienerCoord i s₀ ω₁)) ∘ Prod.fst := by
      ext ω; simp only [Function.comp_apply, ΔW, reLDBrownian_apply, hs1, s₀]
    rw [heqW, reLDShiftSigma_def, multiWienerShiftSigma_def]
    exact ((measurable_pi_apply (gridTime η 1)).comp (comap_measurable _)).comp
      (comap_measurable Prod.fst)
  have hδ_lp (m : ℕ) : MemLp (δ m) 2 P := by
    have hY : MemLp (fun ω ↦ Real.exp (-((j m : ℝ) * η)) * Y m ω) 2 P :=
      ((memLp_ibpPrim_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).const_mul
        (Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)))).const_mul (Real.exp (-((j m : ℝ) * η)))
    have hW : MemLp (fun ω ↦ (1 - η) ^ (j m) * ΔW m ω) 2 P :=
      (memLp_reLDBrownian_sub i
        (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).const_mul ((1 - η) ^ (j m))
    rw [show δ m = (fun ω ↦ Real.exp (-((j m : ℝ) * η)) * Y m ω) -
        (fun ω ↦ (1 - η) ^ (j m) * ΔW m ω) from rfl]
    exact hY.sub hW
  have hδ_zero (m : ℕ) : ∫ ω, δ m ω ∂P = 0 := by
    have hY_lp : MemLp (Y m) 2 P :=
      (memLp_ibpPrim_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).const_mul
        (Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)))
    have hW_lp : MemLp (ΔW m) 2 P :=
      memLp_reLDBrownian_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))
    have hY_int : ∫ ω, Y m ω ∂P = 0 := by
      rw [show Y m = fun ω ↦ Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)) *
          (ibpPrim i (gridTime η (k₀ + m + 1)) ω - ibpPrim i (gridTime η (k₀ + m)) ω) by rfl,
        integral_const_mul,
        integral_ibpPrim_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m))), mul_zero]
    have hW_int : ∫ ω, ΔW m ω ∂P = 0 :=
      integral_reLDBrownian_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))
    have hδ_eq : (fun ω ↦ δ m ω) = fun ω ↦
        Real.exp (-((j m : ℝ) * η)) * Y m ω - (1 - η) ^ (j m) * ΔW m ω := rfl
    rw [hδ_eq, integral_sub
        ((hY_lp.const_mul (Real.exp (-((j m : ℝ) * η)))).integrable one_le_two)
        ((hW_lp.const_mul ((1 - η) ^ (j m))).integrable one_le_two),
      integral_const_mul (Real.exp (-((j m : ℝ) * η))) (Y m),
      integral_const_mul ((1 - η) ^ (j m)) (ΔW m), hY_int, hW_int, mul_zero, mul_zero, sub_zero]
  rw [show (fun ω ↦ (contExpInc η i k₀ K ω - discExpSum η i k₀ K ω) ^ 2) =
      fun ω ↦ (∑ m ∈ Finset.range n, δ m ω) ^ 2 by ext ω; rw [congrFun heq ω],
    orthogonal_sum_sq_integral hη0 i k₀ δ
      (fun m ↦ ((hY_m1 m).const_mul _).sub ((hW_m1 m).const_mul _))
      (fun m ↦ ((hY_m2 m).const_mul _).sub ((hW_m2 m).const_mul _))
      hδ_lp hδ_zero n]
  have hterm (m : ℕ) (hm : m ∈ Finset.range n) : ∫ ω, (δ m ω) ^ 2 ∂P ≤ 3 * η ^ 3 := by
    have hm_lt : m < n := Finset.mem_range.mp hm
    have hstep_coe : (gridTime η (k₀ + m + 1) : ℝ) - (gridTime η (k₀ + m) : ℝ) = η := by
      rw [gridTime_succ hη0.le]; ring
    have hY_sq : ∫ ω, (Y m ω) ^ 2 ∂P ≤ η := by
      rw [show (fun ω ↦ (Y m ω) ^ 2) = fun ω ↦
          (Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)) *
            (ibpPrim i (gridTime η (k₀ + m + 1)) ω - ibpPrim i (gridTime η (k₀ + m)) ω)) ^ 2 by
        rfl, integral_sq_exp_neg_ibpPrim_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m))),
        hstep_coe]
      linarith [Real.add_one_le_exp (-2 * η)]
    have hdiff_sq : ∫ ω, (Y m ω - ΔW m ω) ^ 2 ∂P ≤ η ^ 3 := by
      simpa only [Y, ΔW, hstep_coe] using integral_sq_exp_neg_ibpPrim_sub_brownian_le i
        (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))
    have hpow := abs_exp_neg_mul_sub_one_sub_pow_le hη0.le hη1 (j m)
    have hjη : (j m : ℝ) * η ≤ 1 := by
      have hjle : (j m : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (show j m ≤ K by dsimp [j, n]; omega)
      exact (mul_le_mul_of_nonneg_right hjle hη0.le).trans hKη
    have hc_le : (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 ≤ η ^ 2 / 4 := by
      have hle : Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m) ≤ η / 2 :=
        hpow.2.trans (by nlinarith [hjη, hη0])
      nlinarith [hpow.1]
    have h1η_sq : ((1 - η) ^ (j m)) ^ 2 ≤ 1 := by
      have h0 : 0 ≤ (1 - η) ^ (j m) := pow_nonneg (by linarith) _
      have h1 : (1 - η) ^ (j m) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      nlinarith
    have hY_lp : MemLp (Y m) 2 P :=
      (memLp_ibpPrim_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))).const_mul
        (Real.exp (-(gridTime η (k₀ + m + 1) : ℝ)))
    have hW_lp : MemLp (ΔW m) 2 P :=
      memLp_reLDBrownian_sub i (monotone_gridTime hη0.le (Nat.le_succ (k₀ + m)))
    have hYW_lp : MemLp (fun ω ↦ Y m ω - ΔW m ω) 2 P := by
      rw [show (fun ω ↦ Y m ω - ΔW m ω) = Y m - ΔW m from rfl]
      exact hY_lp.sub hW_lp
    have hint1 : Integrable (fun ω ↦
        2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2) P := by
      rw [show (fun ω ↦ 2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2) =
          fun ω ↦ (2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2) * (Y m ω) ^ 2 by
        ext ω; ring]
      exact hY_lp.integrable_sq.const_mul _
    have hint2 : Integrable (fun ω ↦
        2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) P := by
      rw [show (fun ω ↦ 2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) =
          fun ω ↦ (2 * ((1 - η) ^ (j m)) ^ 2) * (Y m ω - ΔW m ω) ^ 2 by
        ext ω; ring]
      exact hYW_lp.integrable_sq.const_mul _
    have hint12 : Integrable (fun ω ↦
        2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2 +
          2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) P := by
      rw [show (fun ω ↦ 2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2 +
            2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) =
          (fun ω ↦ 2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2) +
            (fun ω ↦ 2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) from rfl]
      exact hint1.add hint2
    have hpw (ω : ReLDSpace d) : (δ m ω) ^ 2 ≤
        2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2 +
          2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2 := by
      have hid : δ m ω =
          (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) * Y m ω +
            (1 - η) ^ (j m) * (Y m ω - ΔW m ω) := by
        dsimp only [δ]; ring
      rw [hid]
      nlinarith [sq_nonneg ((Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) * Y m ω -
        (1 - η) ^ (j m) * (Y m ω - ΔW m ω))]
    calc ∫ ω, (δ m ω) ^ 2 ∂P
        ≤ ∫ ω, (2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * (Y m ω) ^ 2 +
            2 * ((1 - η) ^ (j m)) ^ 2 * (Y m ω - ΔW m ω) ^ 2) ∂P :=
          integral_mono (hδ_lp m).integrable_sq hint12 hpw
      _ = 2 * (Real.exp (-((j m : ℝ) * η)) - (1 - η) ^ (j m)) ^ 2 * ∫ ω, (Y m ω) ^ 2 ∂P +
            2 * ((1 - η) ^ (j m)) ^ 2 * ∫ ω, (Y m ω - ΔW m ω) ^ 2 ∂P := by
          rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * (η ^ 2 / 4) * η + 2 * 1 * η ^ 3 :=
          add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left hc_le zero_le_two) hY_sq
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
            (mul_le_mul (mul_le_mul_of_nonneg_left h1η_sq zero_le_two) hdiff_sq
              (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity))
      _ ≤ 3 * η ^ 3 := by nlinarith [pow_pos hη0 3]
  have hnK : (n : ℝ) * η ≤ 1 := by
    have hle : (n : ℝ) ≤ (K : ℝ) := by exact_mod_cast (Nat.sub_le K k₀ : n ≤ K)
    exact (mul_le_mul_of_nonneg_right hle hη0.le).trans hKη
  calc ∑ m ∈ Finset.range n, ∫ ω, (δ m ω) ^ 2 ∂P
      ≤ ∑ _m ∈ Finset.range n, (3 * η ^ 3) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (3 * η ^ 3) := by simp
    _ = 3 * ((n : ℝ) * η) * η ^ 2 := by ring
    _ ≤ 3 * 1 * η ^ 2 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnK zero_le_three) (sq_nonneg η)
    _ = 3 * η ^ 2 := by ring

end StepError

/-! ### 3. Coordinate OU and Zero-State Discrete Euler Processes -/

section ZeroRegimeCloseness

/-- Regime-0 continuous OU coordinate started at `β₀ = 0`:
`(M_0)_{ii} e^{-t} \mathrm{ibpPrim}_i(t)`. -/
def ouZero {d : ℕ} (τ₁ τ₂ : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) (i : Fin 2 × Fin d) : ℝ :=
  (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i * (Real.exp (-(t : ℝ)) * ibpPrim i t ω)

/-- Definitional unfolding of `ouZero`. -/
theorem ouZero_def {d : ℕ} (τ₁ τ₂ : ℝ) (t : ℝ≥0) (ω : ReLDSpace d) (i : Fin 2 × Fin d) :
    ouZero τ₁ τ₂ t ω i =
      (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i * (Real.exp (-(t : ℝ)) * ibpPrim i t ω) := by rfl

/-- Regime-0 discrete Euler coordinate started at `β₀ = 0`: `(M_0)_{ii} \mathrm{discExpSum}`. -/
def discConstBeta₀ {d : ℕ} (η τ₁ τ₂ : ℝ) (k : ℕ) (ω : ReLDSpace d) (i : Fin 2 × Fin d) : ℝ :=
  (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i * discExpSum η i 0 k ω

/-- Definitional unfolding of `discConstBeta₀`. -/
theorem discConstBeta₀_def {d : ℕ} (η τ₁ τ₂ : ℝ) (k : ℕ) (ω : ReLDSpace d)
    (i : Fin 2 × Fin d) :
    discConstBeta₀ η τ₁ τ₂ k ω i =
      (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i * discExpSum η i 0 k ω := by rfl

/-- Agreement of `ouZero` with `(ouPathSeq τ₁ τ₂ r 0 0 t ω).ofLp i`. -/
theorem ouZero_eq_ouPathSeq_zero {d : ℕ} (τ₁ τ₂ r : ℝ) (t : ℝ≥0) (ω : ReLDSpace d)
    (i : Fin 2 × Fin d) :
    (ouPathSeq τ₁ τ₂ r 0 0 t ω).ofLp i = ouZero τ₁ τ₂ t ω i := by
  have h := ouPathSeq_zero_step_coord τ₁ τ₂ r 0 0 t i ω
  have h0 : (ouPathSeq τ₁ τ₂ r 0 0 0 ω).ofLp i = 0 := by
    simp [ouPathSeq_def, ouPathFromState_def]
  rw [h, h0, mul_zero, zero_add, ibpPrim_zero, sub_zero, ouZero_def]

/-- Agreement of `discConstBeta₀` with `(discGridBeta η τ₁ τ₂ r 0 K ω).ofLp i` whenever
`discGridState` stays at `0` before `K`. -/
theorem discConstBeta₀_eq_discGridBeta_of_zeroState {d : ℕ} {η : ℝ} (hη : 0 ≤ η) (τ₁ τ₂ r : ℝ)
    {K : ℕ} {ω : ReLDSpace d} (hconst : ∀ k < K, discGridState η τ₁ τ₂ r 0 k ω = 0)
    (i : Fin 2 × Fin d) :
    (discGridBeta η τ₁ τ₂ r 0 K ω).ofLp i = discConstBeta₀ η τ₁ τ₂ K ω i := by
  have h := discGridBeta_coord_constState hη τ₁ τ₂ r (0 : EuclideanSpace ℝ (Fin 2 × Fin d))
    (Nat.zero_le K) (fun k _ hk ↦ hconst k hk) i
  simp only [discGridBeta_zero, WithLp.ofLp_zero, Pi.zero_apply, mul_zero, zero_add, Nat.sub_zero,
    zero_add] at h
  rw [h, discConstBeta₀_def, discExpSum_def, Nat.sub_zero]
  simp_rw [zero_add]

/-- `L²` closeness between `ouZero τ₁ τ₂ (gridTime η K)` and `discConstBeta₀ η τ₁ τ₂ K` when
`0 < η ≤ 1 / 2` and `K η ≤ 1`. -/
theorem integral_sq_ouZero_sub_discConstBeta₀_le {d : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2)
    (τ₁ τ₂ : ℝ) {K : ℕ} (hKη : (K : ℝ) * η ≤ 1) (i : Fin 2 × Fin d) :
    ∫ ω, (ouZero τ₁ τ₂ (gridTime η K) ω i - discConstBeta₀ η τ₁ τ₂ K ω i) ^ 2 ∂reLDMeasure d ≤
      ((twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i) ^ 2 * (3 * η ^ 2) := by
  have hcont : (fun ω ↦ ouZero τ₁ τ₂ (gridTime η K) ω i - discConstBeta₀ η τ₁ τ₂ K ω i) =
      fun ω ↦ (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i *
        (contExpInc η i 0 K ω - discExpSum η i 0 K ω) := by
    ext ω
    simp only [ouZero_def, discConstBeta₀_def, contExpInc_def, gridTime_zero, ibpPrim_zero,
      sub_zero]
    ring
  rw [show (fun ω ↦ (ouZero τ₁ τ₂ (gridTime η K) ω i - discConstBeta₀ η τ₁ τ₂ K ω i) ^ 2) =
      fun ω ↦ ((twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i) ^ 2 *
        (contExpInc η i 0 K ω - discExpSum η i 0 K ω) ^ 2 by
    ext ω; rw [congrFun hcont ω, mul_pow]]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (integral_sq_contExpInc_sub_discExpSum_le hη0 hη1 i (Nat.zero_le K) hKη)
    (sq_nonneg _)

/-- Exact Gaussian law of `ouZero τ₁ τ₂ (gridTime η k) · i` under `reLDMeasure d`. -/
theorem hasLaw_ouZero {d : ℕ} (η τ₁ τ₂ : ℝ) (k : ℕ) (i : Fin 2 × Fin d) :
    HasLaw (fun ω : ReLDSpace d ↦ ouZero τ₁ τ₂ (gridTime η k) ω i)
      (gaussianReal 0
        (NNReal.mk (((twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i) ^ 2) (sq_nonneg _) *
          ((1 - Real.exp (-2 * (gridTime η k : ℝ))) / 2).toNNReal))
      (reLDMeasure d) := by
  have hbase := hasLaw_exp_neg_ibpPrim_sub_gaussianReal (d := d) i (s := 0) (t := gridTime η k)
    zero_le
  simp only [ibpPrim_zero, sub_zero, NNReal.coe_zero] at hbase
  have hmul := gaussianReal_const_mul hbase ((twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i)
  rwa [mul_zero] at hmul

end ZeroRegimeCloseness

end

end

end Papers.arxiv_2107_06330
