module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Na Tang, Hongying Tang, Tho Le-Ngoc,
   Baoqing Li, and Xiaobing Yuan, "Lifetime Maximization for UAV-Enabled Cognitive-NOMA IoT
   Networks: Joint Location, Power, and Decoding Order Optimization", arXiv:2110.01133 (v1),
   https://arxiv.org/abs/2110.01133. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01133.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Notation

/-!
# Primary-User Outage Constraint, Sufficiency, and Channel-Gain Model Discrepancy

Formalization of the probabilistic interference outage constraint for the primary user, the
sufficient instantaneous allowable-power bound under an additive exponential channel-gain error
model, and an explicit counterexample showing that the literal complex-Gaussian amplitude error
model does not satisfy that bound.

## Main declarations

* `Papers.arxiv_2110_01133.IsFeasibleP1Outage`, `isFeasibleP1Outage_def`: feasibility predicate
  for the max-min lifetime problem with the primary-user interference outage constraint.
* `Papers.arxiv_2110_01133.expMeasure_real_Ici`: upper tail probability
  `exp(−r * x)` for an exponential distribution of rate `r > 0` at `x ≥ 0`.
* `Papers.arxiv_2110_01133.outage_of_le_allowablePower`,
  `isFeasibleP1_implies_isFeasibleP1Outage`: sufficiency of `allowablePower` under additive
  exponential power-gain uncertainty.
* `Papers.arxiv_2110_01133.outage_complex_gaussian_counterexample`: Case-1 counterexample
  for the literal complex-Gaussian amplitude decomposition.
* `Papers.arxiv_2110_01133.exists_intended_feasibleP1Outage_fin2`: non-vacuous two-device
  witness for `IsFeasibleP1Outage`.

## Source correspondence

Read against `IEEEtran.tex` (`arXiv:2110.01133v1`):

* `\label{equ: threshold1}`, `\label{equ: problem31}`: `IsFeasibleP1Outage`.
* `\label{equ: threshold2}`, `\label{equ: problem33}`: `outage_of_le_allowablePower`,
  `isFeasibleP1_implies_isFeasibleP1Outage`.
* Channel uncertainty model (L342–350) vs. sufficient bound (L407–413):
  `outage_complex_gaussian_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`: under the literal additive complex-Gaussian amplitude error
model
`c_{p,k} = č_{p,k} + Δc_{p,k}` with `z_k = |c_{p,k}|^2`, `z̃_k = |č_{p,k}|^2`, the cross-term
`2 Re(č_{p,k} conj(Δc_{p,k}))` prevents `Δz_k = z_k - z̃_k` from being exponentially
distributed; `outage_complex_gaussian_counterexample` shows that `allowablePower` can violate
the outage constraint when `č_{p,k}` is large. Under the corrected additive exponential
power-gain error model `z_k = ẑ_k + Δz_k` with `Δz_k ~ Exp(ε_p^{-2})`, sufficiency holds
(`outage_of_le_allowablePower`, `isFeasibleP1_implies_isFeasibleP1Outage`).
-/

public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2110_01133

/-! ### 1. Outage-Constrained Problem Feasibility -/

section OutageFeasibility

/-- Feasibility predicate for the max-min lifetime problem with the probabilistic primary-user
interference outage constraint `(μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ` on a
probability space `(Ω, μ)`. -/
def IsFeasibleP1Outage {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin K → Ω → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E : Fin K → ℝ) (P_max I_th ϱ P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) : Prop :=
  IsProbabilityMeasure μ ∧
    (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
    (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_max) ∧
    (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
    IsChannelSorted w H ρ₀ q π ∧
    (∀ m : Fin K, (μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ)

/-- Defining equivalence for `IsFeasibleP1Outage`. -/
theorem isFeasibleP1Outage_def {K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : Fin K → Ω → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E : Fin K → ℝ) (P_max I_th ϱ P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K)) :
    IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π ↔
      IsProbabilityMeasure μ ∧
      (∀ m : Fin K, η ≤ lifetime (E (π m)) P_c (p (π m))) ∧
      (∀ m : Fin K, 0 ≤ p (π m) ∧ p (π m) ≤ P_max) ∧
      (∀ m : Fin K, r_star ≤ Real.logb 2 (1 + sinr w H ρ₀ sigmaSq q p π m)) ∧
      IsChannelSorted w H ρ₀ q π ∧
      (∀ m : Fin K, (μ {ω | I_th ≤ p (π m) * Z (π m) ω}).toReal ≤ ϱ) := by
  rfl

end OutageFeasibility

/-! ### 2. Exponential Tail Probability -/

section ExponentialTail

private lemma expMeasure_singleton_eq_zero (r x : ℝ) :
    (ProbabilityTheory.expMeasure r) {x} = 0 := by
  have hac : ProbabilityTheory.expMeasure r ≪ volume := by
    change ProbabilityTheory.gammaMeasure 1 r ≪ volume
    exact withDensity_absolutelyContinuous _ _
  exact hac Real.volume_singleton

/-- Upper tail probability of an exponential distribution of rate `r > 0` at `x ≥ 0`. -/
theorem expMeasure_real_Ici {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    (ProbabilityTheory.expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure r) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hr
  have hnull : (ProbabilityTheory.expMeasure r) {x} = 0 := expMeasure_singleton_eq_zero r x
  have hIci_eq : (ProbabilityTheory.expMeasure r) (Set.Ici x) =
      (ProbabilityTheory.expMeasure r) (Set.Ioi x) := by
    have hset : Set.Ici x = {x} ∪ Set.Ioi x := by
      ext y
      simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioi]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    rw [hset, measure_union (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioi,
      hnull, zero_add]
  rw [measureReal_def, hIci_eq, ← Set.compl_Iic,
    ← measureReal_def, measureReal_compl measurableSet_Iic, probReal_univ,
    ← ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_expMeasure_eq hr x,
    ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
  ring

end ExponentialTail

/-! ### 3. Outage Sufficiency Under Additive Exponential Power-Gain Error -/

section OutageSufficiency

/-- Under an additive exponential channel-gain error `Z ω = z_hat + ΔZ ω` with `ΔZ ~ Exp(ε_sq⁻¹)`,
any transmit power `0 ≤ p ≤ allowablePower P_max I_th ε_sq ϱ z_hat` satisfies the outage bound
`Pr{I_th ≤ p * Z} ≤ ϱ`. -/
theorem outage_of_le_allowablePower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z ΔZ : Ω → ℝ) {z_hat ε_sq ϱ I_th P_max p : ℝ}
    (hmap : Measure.map ΔZ μ = ProbabilityTheory.expMeasure (ε_sq⁻¹))
    (hZ : ∀ ω, Z ω = z_hat + ΔZ ω)
    (hz : 0 ≤ z_hat) (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1)
    (hIth : 0 < I_th) (hp0 : 0 ≤ p)
    (hp_le : p ≤ allowablePower P_max I_th ε_sq ϱ z_hat) :
    μ.real {ω | I_th ≤ p * Z ω} ≤ ϱ := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · have hemp : {ω | I_th ≤ 0 * Z ω} = ∅ := by
      ext ω
      simp [not_le.mpr hIth]
    rw [hemp, measureReal_empty]
    exact hϱ0.le
  · have hlog_neg : Real.log ϱ < 0 := Real.log_neg hϱ0 hϱ1
    have hden_pos : 0 < z_hat - ε_sq * Real.log ϱ := by
      have : 0 < -(ε_sq * Real.log ϱ) := neg_pos.mpr (mul_neg_of_pos_of_neg hε hlog_neg)
      linarith
    have hp_allow : p ≤ I_th / (z_hat - ε_sq * Real.log ϱ) := by
      rw [allowablePower_apply] at hp_le
      exact hp_le.trans (min_le_right _ _)
    have hmul_le : p * (z_hat - ε_sq * Real.log ϱ) ≤ I_th :=
      (le_div_iff₀ hden_pos).mp hp_allow
    have hdiv_ge : z_hat - ε_sq * Real.log ϱ ≤ I_th / p :=
      (le_div_iff₀' hp_pos).mpr hmul_le
    let thresh : ℝ := I_th / p - z_hat
    have hthresh_ge : -(ε_sq * Real.log ϱ) ≤ thresh := by
      dsimp [thresh]
      linarith
    have hthresh_nonneg : 0 ≤ thresh := by
      have : 0 < -(ε_sq * Real.log ϱ) := neg_pos.mpr (mul_neg_of_pos_of_neg hε hlog_neg)
      linarith
    have hset : {ω | I_th ≤ p * Z ω} = ΔZ ⁻¹' Set.Ici thresh := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, hZ ω, thresh]
      constructor
      · intro h
        have : I_th / p ≤ z_hat + ΔZ ω := (div_le_iff₀' hp_pos).mpr h
        linarith
      · intro h
        have : I_th / p ≤ z_hat + ΔZ ω := by linarith
        exact (div_le_iff₀' hp_pos).mp this
    have hae : AEMeasurable ΔZ μ := by
      by_contra hnot
      by_cases hμ0 : μ = 0
      · have h0 : Measure.map ΔZ μ = 0 := by simp [hμ0]
        rw [hmap] at h0
        have hprob := ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr hε)
        have huniv : (ProbabilityTheory.expMeasure (ε_sq⁻¹)) Set.univ = 1 := measure_univ
        rw [h0] at huniv
        simp at huniv
      · have hdir := Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0
        rw [hmap] at hdir
        have hval := congrArg (fun ν : Measure ℝ ↦ ν {Classical.ofNonempty}) hdir
        rw [expMeasure_singleton_eq_zero,
          Measure.dirac_apply_of_mem (Set.mem_singleton _)] at hval
        exact zero_ne_one hval
    rw [hset, ← map_measureReal_apply_of_aemeasurable hae measurableSet_Ici, hmap,
      expMeasure_real_Ici (inv_pos.mpr hε) hthresh_nonneg]
    calc
      Real.exp (-(ε_sq⁻¹ * thresh)) ≤ Real.exp (Real.log ϱ) := by
        apply Real.exp_le_exp.mpr
        have hmul : ε_sq⁻¹ * (-(ε_sq * Real.log ϱ)) ≤ ε_sq⁻¹ * thresh :=
          mul_le_mul_of_nonneg_left hthresh_ge (inv_pos.mpr hε).le
        have hsimpl : ε_sq⁻¹ * (-(ε_sq * Real.log ϱ)) = -Real.log ϱ := by
          field_simp [hε.ne']
        linarith
      _ = ϱ := Real.exp_log hϱ0

/-- Any solution to `IsFeasibleP1` with `P_tilde k = allowablePower P_max I_th ε_sq ϱ (z_hat k)`
satisfies the probabilistic outage-constrained formulation `IsFeasibleP1Outage` under additive
exponential channel-gain uncertainty. -/
theorem isFeasibleP1_implies_isFeasibleP1Outage {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z ΔZ : Fin K → Ω → ℝ) (z_hat : Fin K → ℝ)
    (w : Fin K → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
    (E P_tilde : Fin K → ℝ) (P_max I_th ϱ ε_sq P_c r_star : ℝ)
    (η : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (p : Fin K → ℝ) (π : Equiv.Perm (Fin K))
    (hP_tilde : ∀ k, P_tilde k = allowablePower P_max I_th ε_sq ϱ (z_hat k))
    (hmap : ∀ k, Measure.map (ΔZ k) μ = ProbabilityTheory.expMeasure (ε_sq⁻¹))
    (hZ : ∀ k ω, Z k ω = z_hat k + ΔZ k ω)
    (hz : ∀ k, 0 ≤ z_hat k) (hε : 0 < ε_sq) (hϱ0 : 0 < ϱ) (hϱ1 : ϱ < 1) (hIth : 0 < I_th)
    (hfeas : IsFeasibleP1 w H ρ₀ sigmaSq E P_tilde P_c r_star η q p π) :
    IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  rw [isFeasibleP1_def] at hfeas
  rw [isFeasibleP1Outage_def]
  rcases hfeas with ⟨hlife, hp, hqos, hsort⟩
  refine ⟨inferInstance, hlife, fun m ↦ ?_, hqos, hsort, fun m ↦ ?_⟩
  · refine ⟨(hp m).1, ?_⟩
    have hle := (hp m).2
    rw [hP_tilde (π m), allowablePower_apply] at hle
    exact hle.trans (min_le_left _ _)
  · have hle := (hp m).2
    rw [hP_tilde (π m)] at hle
    exact outage_of_le_allowablePower μ (Z (π m)) (ΔZ (π m))
      (hmap (π m)) (hZ (π m)) (hz (π m)) hε hϱ0 hϱ1 hIth (hp m).1 hle

end OutageSufficiency

/-! ### 4. Counterexample for the Literal Complex-Gaussian Amplitude Model -/

section ComplexGaussianCounterexample

/-- Under the literal complex-Gaussian amplitude decomposition `c = c_hat + Δc` with
`Δc ~ CN(0, ε_sq)` (modeled by independent real/imaginary parts `N(0, ε_sq / 2)`), choosing
`p = allowablePower P_max I_th ε_sq ϱ (‖c_hat‖^2)` does not guarantee the outage bound
`Pr{I_th ≤ p * ‖c‖^2} ≤ ϱ`. -/
theorem outage_complex_gaussian_counterexample :
    let v : ℝ≥0 := 1 / 200
    let μ : Measure (ℝ × ℝ) :=
      (ProbabilityTheory.gaussianReal 0 v).prod (ProbabilityTheory.gaussianReal 0 v)
    let c_hat : ℂ := 10
    let ε_sq : ℝ := 1 / 100
    let ϱ : ℝ := 1 / 1000
    let I_th : ℝ := 1
    let P_max : ℝ := 1
    let p : ℝ := allowablePower P_max I_th ε_sq ϱ (‖c_hat‖ ^ 2)
    0 < p ∧ p ≤ allowablePower P_max I_th ε_sq ϱ (‖c_hat‖ ^ 2) ∧
      ϱ < μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := by
  intro v μ c_hat ε_sq ϱ I_th P_max p
  have hlog_pos : 0 < -Real.log ϱ := by
    have hϱ0 : 0 < ϱ := by dsimp [ϱ]; norm_num
    have hϱ1 : ϱ < 1 := by dsimp [ϱ]; norm_num
    exact neg_pos.mpr (Real.log_neg hϱ0 hϱ1)
  have hlog_lt : -Real.log ϱ < 10 := by
    have h1000 : -Real.log ϱ = Real.log 1000 := by
      dsimp [ϱ]
      rw [one_div, Real.log_inv, neg_neg]
    rw [h1000, Real.log_lt_iff_lt_exp (by norm_num)]
    have hexp1 : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hexp10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at hexp10
    have h1000_lt : (1000 : ℝ) < (2 : ℝ) ^ 10 := by norm_num
    have hexp_eq : Real.exp ((10 : ℕ) * (1 : ℝ)) = Real.exp 10 := by norm_num
    rw [hexp_eq] at hexp10
    exact h1000_lt.trans hexp10
  have hnorm_sq : ‖c_hat‖ ^ 2 = 100 := by
    dsimp [c_hat]
    norm_num
  have hden_gt : 100 < ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ := by
    rw [hnorm_sq]
    have : 0 < ε_sq * (-Real.log ϱ) := mul_pos (by dsimp [ε_sq]; norm_num) hlog_pos
    linarith
  have hden_lt : ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ < 100 + 1 / 10 := by
    rw [hnorm_sq]
    dsimp [ε_sq]
    linarith
  have hp_eq : p = 1 / (‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ) := by
    dsimp [p]
    rw [allowablePower_apply]
    dsimp [P_max, I_th]
    have hdiv_le : 1 / (‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    exact min_eq_right hdiv_le
  have hp_pos : 0 < p := by
    rw [hp_eq]
    exact div_pos zero_lt_one (by linarith)
  refine ⟨hp_pos, le_rfl, ?_⟩
  let S : Set (ℝ × ℝ) := Set.Icc (1 / 100 : ℝ) (1 / 10) ×ˢ Set.univ
  have hsub : S ⊆ {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := by
    rintro ⟨x, y⟩ ⟨⟨hx1, _⟩, _⟩
    have hre : (10 + x) ^ 2 ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp [c_hat]
      nlinarith [sq_nonneg y]
    have hlow : 100 + 1 / 5 ≤ (10 + x) ^ 2 := by
      nlinarith
    have hden_pos : 0 < ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ := by linarith
    have hge : ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 :=
      le_of_lt <| calc
        ‖c_hat‖ ^ 2 - ε_sq * Real.log ϱ < 100 + 1 / 10 := hden_lt
        _ ≤ 100 + 1 / 5 := by norm_num
        _ ≤ (10 + x) ^ 2 := hlow
        _ ≤ ‖c_hat + (⟨x, y⟩ : ℂ)‖ ^ 2 := hre
    dsimp [I_th]
    rw [hp_eq, one_div, inv_mul_eq_div, le_div_iff₀ hden_pos]
    linarith
  have hg_prob : IsProbabilityMeasure (ProbabilityTheory.gaussianReal 0 v) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 v
  have hprod_prob : IsProbabilityMeasure μ := inferInstance
  have hμ_mono : μ.real S ≤ μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} :=
    measureReal_mono hsub
  have hμ_S :
      μ.real S = (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) := by
    dsimp [S, μ]
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have hv_ne : v ≠ 0 := by
    dsimp [v]
    norm_num
  have hv_coe : (v : ℝ) = 1 / 200 := rfl
  have hgauss_eq :
      (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) =
        ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x := by
    rw [measureReal_def, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv_ne,
      ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc fun x _ ↦
      ProbabilityTheory.gaussianPDFReal_nonneg 0 v x
  have hpdf_lb : ∀ x ∈ Set.Icc (1 / 100 : ℝ) (1 / 10),
      (5 / 3 : ℝ) ≤ ProbabilityTheory.gaussianPDFReal 0 v x := by
    intro x ⟨hx1, hx2⟩
    rw [ProbabilityTheory.gaussianPDFReal]
    have h2pv : (2 : ℝ) * Real.pi * v = Real.pi / 100 := by
      rw [hv_coe]
      ring
    have hsqrt_lt : Real.sqrt (2 * Real.pi * v) < 1 / 5 := by
      rw [h2pv, show (Real.pi / 100 : ℝ) = Real.pi * (1 / 10) ^ 2 by ring,
        Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq (by norm_num)]
      have hpi_sqrt : Real.sqrt Real.pi < 2 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
        exact Real.pi_lt_four
      linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi * v) := by
      rw [Real.sqrt_pos, hv_coe]
      have := Real.pi_pos
      positivity
    have hinv_gt : (5 : ℝ) < (Real.sqrt (2 * Real.pi * v))⁻¹ := by
      rw [show (5 : ℝ) = (1 / 5 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by norm_num) hsqrt_pos).mpr hsqrt_lt
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * v)) := by
      have harg : -1 ≤ -(x - 0) ^ 2 / (2 * v) := by
        rw [hv_coe, sub_zero, show -x ^ 2 / (2 * (1 / 200 : ℝ)) = -100 * x ^ 2 by ring]
        have hxsq : x ^ 2 ≤ 1 / 100 := by nlinarith
        linarith
      have hexp_inv : (1 / 3 : ℝ) < Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact (inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)).mpr Real.exp_one_lt_three
      exact hexp_inv.le.trans (Real.exp_le_exp.mpr harg)
    nlinarith [Real.exp_pos (-(x - 0) ^ 2 / (2 * v))]
  have hint_lb : (5 / 3 : ℝ) * volume.real (Set.Icc (1 / 100 : ℝ) (1 / 10)) ≤
      ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x :=
    setIntegral_ge_of_const_le_real measurableSet_Icc (by simp [Real.volume_Icc])
      hpdf_lb (ProbabilityTheory.integrable_gaussianPDFReal 0 v).integrableOn
  have hvol : volume.real (Set.Icc (1 / 100 : ℝ) (1 / 10)) = 9 / 100 := by
    rw [Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  rw [hvol] at hint_lb
  have hfinal : ϱ < (5 / 3 : ℝ) * (9 / 100) := by
    dsimp [ϱ]
    norm_num
  calc
    ϱ < (5 / 3 : ℝ) * (9 / 100) := hfinal
    _ ≤ ∫ x in Set.Icc (1 / 100 : ℝ) (1 / 10), ProbabilityTheory.gaussianPDFReal 0 v x := hint_lb
    _ = (ProbabilityTheory.gaussianReal 0 v).real (Set.Icc (1 / 100 : ℝ) (1 / 10)) := hgauss_eq.symm
    _ = μ.real S := hμ_S.symm
    _ ≤ μ.real {ω : ℝ × ℝ | I_th ≤ p * ‖c_hat + (⟨ω.1, ω.2⟩ : ℂ)‖ ^ 2} := hμ_mono

end ComplexGaussianCounterexample

/-! ### 5. Concrete Non-Vacuity Witness for `IsFeasibleP1Outage` -/

section NonVacuity

private def outageWitnessPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma outageWitnessPt_norm_sq (x₀ y₀ x₁ y₁ : ℝ) :
    ‖outageWitnessPt x₀ y₀ - outageWitnessPt x₁ y₁‖ ^ 2 = (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [outageWitnessPt, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Non-vacuous intended-domain witness with two distinct ground devices (`w 0 ≠ w 1`), strictly
positive system parameters, `0 < ϱ < 1`, and a product exponential uncertainty law satisfying
`IsFeasibleP1Outage`. -/
theorem exists_intended_feasibleP1Outage_fin2 :
    ∃ (μ : Measure (ℝ × ℝ)) (Z : Fin 2 → (ℝ × ℝ) → ℝ)
      (w : Fin 2 → EuclideanSpace ℝ (Fin 2)) (H ρ₀ sigmaSq : ℝ)
      (E : Fin 2 → ℝ) (P_max I_th ϱ P_c r_star η : ℝ)
      (q : EuclideanSpace ℝ (Fin 2)) (p : Fin 2 → ℝ) (π : Equiv.Perm (Fin 2)),
      w 0 ≠ w 1 ∧ 0 < H ∧ 0 < ρ₀ ∧ 0 < sigmaSq ∧ (∀ k, 0 < E k) ∧ 0 < P_max ∧
      0 < I_th ∧ 0 < ϱ ∧ ϱ < 1 ∧ 0 < P_c ∧ 0 < r_star ∧ 0 < η ∧
      IsFeasibleP1Outage μ Z w H ρ₀ sigmaSq E P_max I_th ϱ P_c r_star η q p π := by
  have hexp_prob : IsProbabilityMeasure (ProbabilityTheory.expMeasure (1 : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let μ : Measure (ℝ × ℝ) :=
    (ProbabilityTheory.expMeasure (1 : ℝ)).prod (ProbabilityTheory.expMeasure (1 : ℝ))
  let ΔZ : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
  let z_hat : Fin 2 → ℝ := ![0, 0]
  let Z : Fin 2 → (ℝ × ℝ) → ℝ := fun k ω ↦ z_hat k + ΔZ k ω
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![outageWitnessPt 0 0, outageWitnessPt 1 0]
  let q : EuclideanSpace ℝ (Fin 2) := outageWitnessPt 0 0
  let E : Fin 2 → ℝ := ![10, 10]
  let P_tilde : Fin 2 → ℝ := fun k ↦ allowablePower 1 100 1 (1 / 2) (z_hat k)
  let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let π : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  refine ⟨μ, Z, w, 1, 10, 1, E, 1, 100, 1 / 2, 1 / 2, 1, 1, q, p, π,
    ?_, by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · intro h
    have h0 : ‖w 0 - w 1‖ ^ 2 = (0 : ℝ) := by simp [h]
    have h1 : ‖w 0 - w 1‖ ^ 2 = (1 : ℝ) := by
      dsimp [w]
      rw [outageWitnessPt_norm_sq]
      norm_num
    linarith
  · rw [Fin.forall_fin_two]
    simp [E]
  have hP_tilde_one : ∀ k : Fin 2, P_tilde k = 1 := by
    have hz_eq : ∀ k : Fin 2, z_hat k = 0 := by
      rw [Fin.forall_fin_two]
      simp [z_hat]
    intro k
    rw [show P_tilde k = allowablePower 1 100 1 (1 / 2) (z_hat k) from rfl,
      hz_eq k, allowablePower_apply]
    have hlog2_pos : 0 < -Real.log (1 / 2 : ℝ) :=
      neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
    have hlog2_lt : -Real.log (1 / 2 : ℝ) < 1 := by
      rw [one_div, Real.log_inv, neg_neg, Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hdiv : (1 : ℝ) ≤ 100 / (0 - 1 * Real.log (1 / 2)) := by
      rw [one_le_div (by linarith)]
      linarith
    exact min_eq_left hdiv
  have hsq0 : ‖q - w 0‖ ^ 2 = 0 := by
    dsimp [q, w]; rw [outageWitnessPt_norm_sq]; norm_num
  have hsq1 : ‖q - w 1‖ ^ 2 = 1 := by
    dsimp [q, w]; rw [outageWitnessPt_norm_sq]; norm_num
  have hP1 : IsFeasibleP1 w 1 10 1 E P_tilde (1 / 2) 1 1 q p π := by
    rw [isFeasibleP1_def, isChannelSorted_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Fin.forall_fin_two]
      simp [π, lifetime_apply, E, p]
      norm_num
    · rw [Fin.forall_fin_two, hP_tilde_one (π 0), hP_tilde_one (π 1)]
      simp [π, p]
      norm_num
    · rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · have hint : interferencePower w 1 10 q p π 0 = 5 / 2 := by
          rw [interferencePower_apply, Fin.sum_univ_two]
          simp [π, p, channelGain_apply, distSq_apply, hsq1]
          norm_num
        have hsinr : sinr w 1 10 1 q p π 0 = 10 / 7 := by
          rw [sinr_apply, hint]
          simp [π, p, channelGain_apply, distSq_apply, hsq0]
          norm_num
        rw [hsinr, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        norm_num
      · have hint : interferencePower w 1 10 q p π 1 = 0 := by
          rw [interferencePower_apply, Fin.sum_univ_two]
          simp
        have hsinr : sinr w 1 10 1 q p π 1 = 5 / 2 := by
          rw [sinr_apply, hint]
          simp [π, p, channelGain_apply, distSq_apply, hsq1]
          norm_num
        rw [hsinr, Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
        norm_num
    · rw [Fin.forall_fin_two]
      constructor <;> rw [Fin.forall_fin_two]
      · refine ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩
        simp [π, channelGain_apply, distSq_apply, hsq0, hsq1]
        norm_num
      · refine ⟨fun h ↦ False.elim (by simp at h), fun _ ↦ le_rfl⟩
  have hmap : ∀ k : Fin 2,
      Measure.map (ΔZ k) μ = ProbabilityTheory.expMeasure ((1 : ℝ)⁻¹) := by
    rw [Fin.forall_fin_two, inv_one]
    exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hz0 : ∀ k : Fin 2, 0 ≤ z_hat k := by
    rw [Fin.forall_fin_two]
    simp [z_hat]
  exact isFeasibleP1_implies_isFeasibleP1Outage μ Z ΔZ z_hat w 1 10 1 E P_tilde
    1 100 (1 / 2) (1 : ℝ) (1 / 2) 1 1 q p π (fun _ ↦ rfl) (by simpa using hmap)
    (fun _ _ ↦ rfl) hz0 zero_lt_one (by norm_num) (by norm_num) (by norm_num) hP1

end NonVacuity

end Papers.arxiv_2110_01133
