module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Linear Control Model, Costs, and Integrating-Factor SDE Solver

Shared foundation for the formalization of Jacob Carruth, Maximilian F. Eggl, Charles Fefferman,
Clarence W. Rowley, and Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded
Multiplicative Regret"* (`arXiv:2109.06350`):

1. **Strategy parameters and epoch levels**: constants `C0 = 4`, `ellSharp = 12`, `C1 = 2 ^ 12`,
   and threshold sequence `epochLevel` ($q_{-1} = 0$, $q_\nu = 2^\nu$ for $\nu \ge 0$).
2. **Causal strategies and admissible controlled SDE pairs**: `CausalStrategy` (pathwise feedback
   adapted to trajectory history), `SolvesPathwiseLinearControlSDE`, and
   `IsAdmissibleControlPair` on an arbitrary continuous filtered Brownian space `(ℱ, W, P)` solving
   $q(t) = \int_0^t (a\,q(s) + u(s))\,ds + W_t$, together with the bridge to `IsItoProcess`.
3. **Extended-nonnegative and real quadratic expected costs**: `pathCostENN`, `expectedCostENN`,
   `expectedCost`, and equivalences with `L^2((timeMeasure T).prod P)` membership.
4. **Integrating-factor linear SDE solver (`linSol`)**: closed-form solution
   $\mathrm{linSol}(b, y_0, \delta w, \tau) = e^{b\tau} y_0 + \delta w(\tau)
   + b \int_0^\tau e^{b(\tau - u)} \delta w(u)\,du$, pathwise integral equation, uniqueness,
   exponential integrating-factor identity, and negative-drift stability bound.

## Main declarations

* `Papers.arxiv_2109_06350.C0`, `Papers.arxiv_2109_06350.ellSharp`,
  `Papers.arxiv_2109_06350.C1`, `Papers.arxiv_2109_06350.epochLevel`
* `Papers.arxiv_2109_06350.CausalStrategy`,
  `Papers.arxiv_2109_06350.ImplementsCausalStrategy`,
  `Papers.arxiv_2109_06350.SolvesPathwiseLinearControlSDE`,
  `Papers.arxiv_2109_06350.IsAdmissibleControlPair`
* `Papers.arxiv_2109_06350.pathCostENN`, `Papers.arxiv_2109_06350.expectedCostENN`,
  `Papers.arxiv_2109_06350.expectedCost`
* `Papers.arxiv_2109_06350.linSol`, `Papers.arxiv_2109_06350.linSol_integral_eq`,
  `Papers.arxiv_2109_06350.eq_linSol_of_integral_eq`,
  `Papers.arxiv_2109_06350.exp_neg_mul_linSol_sub`,
  `Papers.arxiv_2109_06350.abs_linSol_le_of_neg`

## Source correspondence

* `bounded_regret.tex`:
  * Section 1.1 (``, ``): `CausalStrategy`,
    `SolvesPathwiseLinearControlSDE`, `IsAdmissibleControlPair`, `expectedCostENN`, `expectedCost`.
  * Section 1.2 & Section 3 (``--``,
    ``): `C0`, `ellSharp`, `C1`, `epochLevel`.
  * Section 3 (``, ``): `linSol`, `linSol_integral_eq`,
    `eq_linSol_of_integral_eq`, `exp_neg_mul_linSol_sub`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Strategy Constants and Epoch Levels -/

section Constants

/-- Gain margin constant $C_0 = 4$ in the adaptive strategy $\sigma_*$. -/
def C0 : ℝ := 4

/-- Exponential step parameter $\ell_\# = 12$ in the adaptive strategy $\sigma_*$. -/
def ellSharp : ℕ := 12

/-- Recursive amplification constant $C_1 = 2^{\ell_\#} = 2^{12}$ in the adaptive strategy. -/
def C1 : ℝ := (2 : ℝ) ^ ellSharp

/-- Threshold level $q_\nu$ for integer index $\nu \ge -1$: $q_\nu = 2^\nu$ for $\nu \ge 0$ and
$q_\nu = 0$ for $\nu < 0$. -/
def epochLevel (ν : ℤ) : ℝ :=
  if ν < 0 then 0 else (2 : ℝ) ^ ν.toNat

/-- Definitional unfolding of `C0`. -/
theorem C0_def : C0 = 4 := rfl

/-- Definitional unfolding of `ellSharp`. -/
theorem ellSharp_def : ellSharp = 12 := rfl

/-- Definitional unfolding of `C1`. -/
theorem C1_def : C1 = (2 : ℝ) ^ ellSharp := rfl

/-- Definitional unfolding of `epochLevel`. -/
theorem epochLevel_def (ν : ℤ) :
    epochLevel ν = if ν < 0 then 0 else (2 : ℝ) ^ ν.toNat := rfl

/-- Value of `epochLevel` at index `-1`. -/
@[simp, grind =]
theorem epochLevel_neg_one : epochLevel (-1) = 0 := rfl

/-- Value of `epochLevel` at nonnegative integer `(n : ℕ)`. -/
@[simp, grind =]
theorem epochLevel_natCast (n : ℕ) : epochLevel (n : ℤ) = (2 : ℝ) ^ n := by
  simp [epochLevel_def]

/-- Strict positivity of `epochLevel ν` for `0 ≤ ν`. -/
theorem epochLevel_pos {ν : ℤ} (hν : 0 ≤ ν) : 0 < epochLevel ν := by
  rw [epochLevel_def, ite_eq_right (not_lt.mpr hν)]
  positivity

/-- Nonnegativity of `epochLevel ν` for every `ν : ℤ`. -/
theorem epochLevel_nonneg (ν : ℤ) : 0 ≤ epochLevel ν := by
  rw [epochLevel_def]
  split_ifs <;> positivity

/-- Positivity of `C0`. -/
theorem C0_pos : 0 < C0 := by norm_num [C0_def]

/-- Positivity of `C1`. -/
theorem C1_pos : 0 < C1 := by rw [C1_def]; positivity

end Constants

/-! ### 2. Causal Strategies, Admissible Controlled Pairs, and Quadratic Costs -/

section ControlModel

/-- Pathwise causal feedback control strategy: a map `control t q` depending solely on the
trajectory history `(q s)_{0 ≤ s ≤ t}`. -/
@[ext]
structure CausalStrategy where
  /-- Control value prescribed at time `t : ℝ≥0` from trajectory `q : ℝ≥0 → ℝ`. -/
  control : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ
  /-- Non-anticipativity: paths agreeing on `[0, t]` receive identical controls at time `t`. -/
  causal : ∀ t q₁ q₂, (∀ s ≤ t, q₁ s = q₂ s) → control t q₁ = control t q₂

/-- Relation asserting that process `(q, u)` executes feedback law `σ : CausalStrategy` pathwise. -/
def ImplementsCausalStrategy {Ω : Type*} (σ : CausalStrategy) (q u : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t ω, u t ω = σ.control t (fun s ↦ q s ω)

/-- Characterization of `ImplementsCausalStrategy`. -/
@[simp, grind =]
theorem implementsCausalStrategy_iff {Ω : Type*} {σ : CausalStrategy} {q u : ℝ≥0 → Ω → ℝ} :
    ImplementsCausalStrategy σ q u ↔ ∀ t ω, u t ω = σ.control t (fun s ↦ q s ω) := Iff.rfl

/-- Pathwise integral formulation of the controlled linear additive-noise SDE
$q(t) = \int_0^t (a\,q(s) + u_0(s))\,ds + w(t)$ along a driving path `w : ℝ≥0 → ℝ`. -/
def SolvesPathwiseLinearControlSDE (a : ℝ) (u₀ w q : ℝ≥0 → ℝ) : Prop :=
  Continuous q ∧ q 0 = 0 ∧
    (∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ a * q s + u₀ s) (Ioc 0 t) nnvolume) ∧
    ∀ t : ℝ≥0, q t = (∫ s in Ioc 0 t, (a * q s + u₀ s) ∂nnvolume) + w t

/-- Characterization of `SolvesPathwiseLinearControlSDE`. -/
@[simp, grind =]
theorem solvesPathwiseLinearControlSDE_iff {a : ℝ} {u₀ w q : ℝ≥0 → ℝ} :
    SolvesPathwiseLinearControlSDE a u₀ w q ↔ Continuous q ∧ q 0 = 0 ∧
      (∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 ↦ a * q s + u₀ s) (Ioc 0 t) nnvolume) ∧
      ∀ t : ℝ≥0, q t = (∫ s in Ioc 0 t, (a * q s + u₀ s) ∂nnvolume) + w t := Iff.rfl

/-- Admissible controlled state-control pair `(q, u)` for linear drift `a` on a continuous
filtered Brownian space `(ℱ, W, P)`: `q` and `u` are strongly predictable, `q` has continuous
paths starting at `0`, and `q(t) = ∫_0^t (a q(s) + u(s)) ds + W_t` almost surely. -/
structure IsAdmissibleControlPair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a : ℝ) (q u : ℝ≥0 → Ω → ℝ) : Prop where
  /-- Driving noise `W` is a filtered pre-Brownian motion under `(ℱ, P)`. -/
  isFilteredPreBrownian : IsFilteredPreBrownianReal ℱ W P
  /-- `W` has `P`-almost-surely continuous paths. -/
  ae_continuous_W : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- `W` starts at `0` `P`-almost surely. -/
  ae_zero_W : ∀ᵐ ω ∂P, W 0 ω = 0
  /-- Controlled state `q` is `ℱ`-strongly predictable. -/
  isStronglyPredictable_q : IsStronglyPredictable ℱ q
  /-- Control input `u` is `ℱ`-strongly predictable. -/
  isStronglyPredictable_u : IsStronglyPredictable ℱ u
  /-- State trajectory `q` has `P`-almost-surely continuous paths. -/
  ae_continuous_q : ∀ᵐ ω ∂P, Continuous (fun t ↦ q t ω)
  /-- State trajectory starts at `0` `P`-almost surely. -/
  ae_zero_q : ∀ᵐ ω ∂P, q 0 ω = 0
  /-- Drift `a q + u` is locally integrable on `(0, T]` `P`-almost surely. -/
  ae_integrableOn_drift :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ a * q s ω + u s ω) (Ioc 0 T) nnvolume
  /-- Integral equation $q(t) = \int_0^t (a\,q(s) + u(s))\,ds + W_t$ holds `P`-a.s. for all `t`. -/
  eq_sde : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    q t ω = (∫ s in Ioc 0 t, (a * q s ω + u s ω) ∂nnvolume) + W t ω

/-- Bridge from `IsAdmissibleControlPair` to `ProbabilityTheory.IsItoProcess` with drift
`a * q + u` and unit diffusion `1`. -/
theorem IsAdmissibleControlPair.isItoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a : ℝ} {q u : ℝ≥0 → Ω → ℝ}
    (h : IsAdmissibleControlPair ℱ W P a q u) :
    IsItoProcess ℱ W P q (fun t ω ↦ a * q t ω + u t ω) 1 := by
  have := (h.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨h.isFilteredPreBrownian, h.ae_continuous_W, h.isStronglyPredictable_q,
    h.ae_continuous_q, (h.isStronglyPredictable_q.const_mul a).add h.isStronglyPredictable_u,
    h.ae_integrableOn_drift,
    (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const, ?_⟩
  filter_upwards [h.ae_zero_q, h.eq_sde,
    h.isFilteredPreBrownian.localItoIntegral_one_indist h.ae_continuous_W] with ω hq0 hsde hloc t
  have h1 : h.isFilteredPreBrownian.localItoIntegral 1 t ω = W t ω := hloc t
  rw [hq0, zero_add, h1]
  exact hsde t

/-- Pathwise quadratic cost on `[0, T]` as an extended nonnegative real `ℝ≥0∞`. -/
def pathCostENN {Ω : Type*} (T : ℝ≥0) (q u : ℝ≥0 → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ s in Ioc 0 T, ENNReal.ofReal (q s ω ^ 2 + u s ω ^ 2) ∂nnvolume

/-- Expected quadratic cost on `[0, T]` as an extended nonnegative real `ℝ≥0∞`. -/
def expectedCostENN {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, pathCostENN T q u ω ∂P

/-- Real-valued expected quadratic cost `(expectedCostENN T q u P).toReal`. -/
def expectedCost {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : ℝ :=
  (expectedCostENN T q u P).toReal

/-- Definitional unfolding of `pathCostENN`. -/
theorem pathCostENN_def {Ω : Type*} (T : ℝ≥0) (q u : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    pathCostENN T q u ω =
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (q s ω ^ 2 + u s ω ^ 2) ∂nnvolume := rfl

/-- Definitional unfolding of `expectedCostENN`. -/
theorem expectedCostENN_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    expectedCostENN T q u P = ∫⁻ ω, pathCostENN T q u ω ∂P := rfl

/-- Definitional unfolding of `expectedCost`. -/
theorem expectedCost_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    expectedCost T q u P = (expectedCostENN T q u P).toReal := rfl

/-- Nonnegativity of `expectedCost`. -/
theorem expectedCost_nonneg {Ω : Type*} [MeasurableSpace Ω] (T : ℝ≥0)
    (q u : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : 0 ≤ expectedCost T q u P :=
  ENNReal.toReal_nonneg

/-- Joint product-measure `lintegral` representation of `expectedCostENN` for strongly predictable
processes `q` and `u`. -/
theorem expectedCostENN_eq_lintegral_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0) {q u : ℝ≥0 → Ω → ℝ}
    (hq : IsStronglyPredictable ℱ q) (hu : IsStronglyPredictable ℱ u)
    (P : Measure Ω) [SFinite P] :
    expectedCostENN T q u P =
      ∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
        ∂((timeMeasure T).prod P) := by
  have hmeas : Measurable (fun p : ℝ≥0 × Ω ↦ ENNReal.ofReal (q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)) :=
    (((((hq.mono ℱ.predictable_le_prod).pow 2).add
      ((hu.mono ℱ.predictable_le_prod).pow 2)).measurable).ennreal_ofReal)
  rw [expectedCostENN_def, lintegral_prod_symm _ hmeas.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  rw [pathCostENN_def, timeMeasure_def, ← nnvolume_def]

/-- Finite expected cost `expectedCostENN T q u P < ⊤` for strongly predictable `(q, u)` is
equivalent to joint `L²((timeMeasure T).prod P)` membership of both `q` and `u`. -/
theorem expectedCostENN_lt_top_iff_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {q u : ℝ≥0 → Ω → ℝ}
    (hq : IsStronglyPredictable ℱ q) (hu : IsStronglyPredictable ℱ u)
    {P : Measure Ω} [SFinite P] :
    expectedCostENN T q u P < ⊤ ↔
      MemLp (Function.uncurry q) 2 ((timeMeasure T).prod P) ∧
      MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P) := by
  rw [expectedCostENN_eq_lintegral_prod T hq hu P]
  have hqm : AEStronglyMeasurable (Function.uncurry q) ((timeMeasure T).prod P) :=
    (hq.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hum : AEStronglyMeasurable (Function.uncurry u) ((timeMeasure T).prod P) :=
    (hu.mono ℱ.predictable_le_prod).aestronglyMeasurable
  have hq_sq : Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2) ((timeMeasure T).prod P) ↔
      MemLp (Function.uncurry q) 2 ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq hqm).symm
  have hu_sq : Integrable (fun p : ℝ≥0 × Ω ↦ u p.1 p.2 ^ 2) ((timeMeasure T).prod P) ↔
      MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P) :=
    (memLp_two_iff_integrable_sq hum).symm
  have hsum_meas : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
      ((timeMeasure T).prod P) :=
    (hqm.pow 2).add (hum.pow 2)
  have hnonneg : ∀ p : ℝ≥0 × Ω, |q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2| = q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2 :=
    fun p ↦ abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hlt_iff : (∫⁻ p : ℝ≥0 × Ω, ENNReal.ofReal (q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
      ∂((timeMeasure T).prod P)) < ⊤ ↔
      Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
        ((timeMeasure T).prod P) := by
    refine ⟨fun hlt ↦ ⟨hsum_meas, ?_⟩, fun hint ↦ ?_⟩
    · simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, hnonneg] using hlt
    · simpa only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs, hnonneg] using hint.hasFiniteIntegral
  rw [hlt_iff, ← hq_sq, ← hu_sq]
  refine ⟨fun hsum ↦ ?_, fun ⟨hqi, hui⟩ ↦ hqi.add hui⟩
  have hqi : Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2) ((timeMeasure T).prod P) :=
    hsum.mono' (hqm.pow 2) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have hui : Integrable (fun p : ℝ≥0 × Ω ↦ u p.1 p.2 ^ 2) ((timeMeasure T).prod P) :=
    hsum.mono' (hum.pow 2) (.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact le_add_of_nonneg_left (sq_nonneg _))
  exact ⟨hqi, hui⟩

/-- When `q` and `u` belong to `L²((timeMeasure T).prod P)`, `expectedCost T q u P` equals the
Bochner integral `∫ p, (q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2) ∂((timeMeasure T).prod P)`. -/
theorem expectedCost_eq_integral_prod {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {q u : ℝ≥0 → Ω → ℝ}
    (hq_pred : IsStronglyPredictable ℱ q) (hu_pred : IsStronglyPredictable ℱ u)
    {P : Measure Ω} (hq : MemLp (Function.uncurry q) 2 ((timeMeasure T).prod P))
    (hu : MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P)) [SFinite P] :
    expectedCost T q u P =
      ∫ p : ℝ≥0 × Ω, (q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2) ∂((timeMeasure T).prod P) := by
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
      ((timeMeasure T).prod P) :=
    hq.integrable_sq.add hu.integrable_sq
  rw [expectedCost_def, expectedCostENN_eq_lintegral_prod T hq_pred hu_pred P]
  exact (integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    hint.aestronglyMeasurable).symm

/-- Iterated Bochner integral formula for `expectedCost T q u P` when `q` and `u` belong to
`L²((timeMeasure T).prod P)`. -/
theorem expectedCost_eq_integral_omega {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {q u : ℝ≥0 → Ω → ℝ}
    (hq_pred : IsStronglyPredictable ℱ q) (hu_pred : IsStronglyPredictable ℱ u)
    {P : Measure Ω} (hq : MemLp (Function.uncurry q) 2 ((timeMeasure T).prod P))
    (hu : MemLp (Function.uncurry u) 2 ((timeMeasure T).prod P)) [SFinite P] :
    expectedCost T q u P =
      ∫ ω, (∫ s in Ioc 0 T, (q s ω ^ 2 + u s ω ^ 2) ∂nnvolume) ∂P := by
  have hint : Integrable (fun p : ℝ≥0 × Ω ↦ q p.1 p.2 ^ 2 + u p.1 p.2 ^ 2)
      ((timeMeasure T).prod P) :=
    hq.integrable_sq.add hu.integrable_sq
  rw [expectedCost_eq_integral_prod hq_pred hu_pred hq hu, integral_prod_symm _ hint]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  rw [timeMeasure_def, ← nnvolume_def]

end ControlModel

/-! ### 3. Integrating-Factor Linear Additive-Noise SDE Solver (`linSol`) -/

section LinearSDESolver

/-- Closed-form integrating-factor solution to $d\tilde{q} = b\tilde{q}\,dt + d(\delta w)$ with
initial value $\tilde{q}(0) = y_0$:
$$\mathrm{linSol}(b, y_0, \delta w, \tau)
  = e^{b\tau} y_0 + \delta w(\tau) + b \int_0^\tau e^{b(\tau - u)}\,\delta w(u)\,du.$$ -/
def linSol (b y₀ : ℝ) (δw : ℝ≥0 → ℝ) (τ : ℝ≥0) : ℝ :=
  Real.exp (b * (τ : ℝ)) * y₀ + δw τ +
    b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal

/-- Definitional unfolding of `linSol`. -/
theorem linSol_def (b y₀ : ℝ) (δw : ℝ≥0 → ℝ) (τ : ℝ≥0) :
    linSol b y₀ δw τ = Real.exp (b * (τ : ℝ)) * y₀ + δw τ +
      b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal := rfl

/-- Initial value of `linSol` when `δw 0 = 0`. -/
@[simp, grind =]
theorem linSol_zero {b y₀ : ℝ} {δw : ℝ≥0 → ℝ} (h0 : δw 0 = 0) :
    linSol b y₀ δw 0 = y₀ := by
  simp [linSol_def, h0]

private theorem exp_mul_sub_integral_eq (b : ℝ) (δw : ℝ≥0 → ℝ) (τ : ℝ) :
    ∫ u in (0 : ℝ)..τ, Real.exp (b * (τ - u)) * δw u.toNNReal =
      Real.exp (b * τ) * ∫ u in (0 : ℝ)..τ, Real.exp (-b * u) * δw u.toNNReal := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add, show b * (τ - u) = b * τ + -b * u by ring]

/-- Sample-path continuity of `linSol b y₀ δw` for any continuous driving path `δw`. -/
theorem continuous_linSol (b y₀ : ℝ) {δw : ℝ≥0 → ℝ} (hδw : Continuous δw) :
    Continuous (linSol b y₀ δw) := by
  have heq : linSol b y₀ δw = fun τ : ℝ≥0 ↦
      Real.exp (b * (τ : ℝ)) *
          (y₀ + b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal) +
        δw τ := by
    ext τ
    rw [linSol_def, exp_mul_sub_integral_eq]
    ring
  rw [heq]
  have hint_fn : Continuous fun x : ℝ ↦ Real.exp (-b * x) * δw x.toNNReal :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      (hδw.comp continuous_real_toNNReal)
  have hint_prim : Continuous fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, Real.exp (-b * u) * δw u.toNNReal :=
    intervalIntegral.continuous_primitive (fun a c ↦ hint_fn.intervalIntegrable a c) 0
  exact ((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    (continuous_const.add (continuous_const.mul (hint_prim.comp NNReal.continuous_coe)))).add hδw

/-- Integral equation satisfied by `linSol b y₀ δw`:
$$\mathrm{linSol}(b, y_0, \delta w, \tau)
  = y_0 + \int_0^\tau b\,\mathrm{linSol}(b, y_0, \delta w, u)\,du + \delta w(\tau).$$ -/
theorem linSol_integral_eq (b y₀ : ℝ) {δw : ℝ≥0 → ℝ} (hδw : Continuous δw) (τ : ℝ≥0) :
    linSol b y₀ δw τ = y₀ + (∫ u in (0 : ℝ)..(τ : ℝ), b * linSol b y₀ δw u.toNNReal) + δw τ := by
  let k : ℝ → ℝ := fun u ↦ Real.exp (-b * u) * δw u.toNNReal
  have hk_cont : Continuous k :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
      (hδw.comp continuous_real_toNNReal)
  let I : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, k u
  let g : ℝ → ℝ := fun r ↦ Real.exp (b * r) * (y₀ + b * I r)
  have hI_deriv (r : ℝ) : HasDerivAt I (k r) r :=
    (hk_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  have hg_deriv (r : ℝ) : HasDerivAt g (b * (g r + δw r.toNNReal)) r := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (b * x)) (Real.exp (b * r) * b) r := by
      simpa using ((hasDerivAt_id' r).const_mul b).exp
    have hfac : HasDerivAt (fun x : ℝ ↦ y₀ + b * I x) (b * k r) r := by
      simpa using ((hI_deriv r).const_mul b).const_add y₀
    refine (hexp.mul hfac).congr_deriv ?_
    have hexp_cancel : Real.exp (b * r) * Real.exp (-b * r) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [g, k]
    calc Real.exp (b * r) * b * (y₀ + b * I r) +
            Real.exp (b * r) * (b * (Real.exp (-b * r) * δw r.toNNReal))
        = b * (Real.exp (b * r) * (y₀ + b * I r)) +
            b * ((Real.exp (b * r) * Real.exp (-b * r)) * δw r.toNNReal) := by ring
      _ = b * (g r + δw r.toNNReal) := by rw [hexp_cancel]; ring
  have hg_eq (u : ℝ) (hu : 0 ≤ u) : g u + δw u.toNNReal = linSol b y₀ δw u.toNNReal := by
    rw [linSol_def, Real.coe_toNNReal u hu, exp_mul_sub_integral_eq]
    dsimp only [g, I, k]
    ring
  have hg'_cont : Continuous fun r : ℝ ↦ b * (g r + δw r.toNNReal) :=
    continuous_const.mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
        (continuous_const.add (continuous_const.mul
          (intervalIntegral.continuous_primitive
            (fun a c ↦ hk_cont.intervalIntegrable a c) 0)))).add
        (hδw.comp continuous_real_toNNReal))
  have hftc : ∫ u in (0 : ℝ)..(τ : ℝ), b * (g u + δw u.toNNReal) = g (τ : ℝ) - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ hg_deriv u) (hg'_cont.intervalIntegrable 0 (τ : ℝ))
  have hint_congr : ∫ u in (0 : ℝ)..(τ : ℝ), b * linSol b y₀ δw u.toNNReal =
      ∫ u in (0 : ℝ)..(τ : ℝ), b * (g u + δw u.toNNReal) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le τ.coe_nonneg] at hu
      rw [hg_eq u hu.1]
  have hg0 : g 0 = y₀ := by simp [g, I]
  have hgtau : linSol b y₀ δw τ = g (τ : ℝ) + δw τ := by
    simpa [Real.toNNReal_coe] using (hg_eq (τ : ℝ) τ.coe_nonneg).symm
  rw [hint_congr, hftc, hg0] at *
  linarith

/-- Uniqueness on `[0, T]`: any continuous function satisfying the integral equation
`y τ = y₀ + (∫ u in (0:ℝ)..τ, b * y u.toNNReal) + δw τ` on `[0, T]` equals `linSol b y₀ δw`
on `[0, T]`. -/
theorem eq_linSol_of_integral_eq {b y₀ : ℝ} {δw y : ℝ≥0 → ℝ} (hδw : Continuous δw)
    (hy : Continuous y) {T : ℝ≥0}
    (heq : ∀ τ ≤ T, y τ = y₀ + (∫ u in (0 : ℝ)..(τ : ℝ), b * y u.toNNReal) + δw τ) :
    ∀ τ ≤ T, y τ = linSol b y₀ δw τ := by
  let h : ℝ → ℝ := fun r ↦ y₀ + ∫ u in (0 : ℝ)..r, b * y u.toNNReal
  have hby_cont : Continuous fun u : ℝ ↦ b * y u.toNNReal :=
    continuous_const.mul (hy.comp continuous_real_toNNReal)
  have hh_deriv (r : ℝ) : HasDerivAt h (b * y r.toNNReal) r :=
    (hby_cont.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add y₀
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-b * r) * h r
  have hφ_deriv (r : ℝ) :
      HasDerivAt φ (Real.exp (-b * r) * (b * y r.toNNReal - b * h r)) r := by
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-b * x)) (Real.exp (-b * r) * (-b)) r := by
      simpa using ((hasDerivAt_id' r).const_mul (-b)).exp
    refine (hexp.mul (hh_deriv r)).congr_deriv ?_
    ring
  have hφ_deriv_on (r : ℝ) (hr : r ∈ uIcc (0 : ℝ) (T : ℝ)) :
      HasDerivAt φ (Real.exp (-b * r) * (b * δw r.toNNReal)) r := by
    rw [uIcc_of_le T.coe_nonneg] at hr
    have hr_nn : r.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
    have hsub : y r.toNNReal - h r = δw r.toNNReal := by
      have hyr := heq r.toNNReal hr_nn
      dsimp only [h]
      rw [Real.coe_toNNReal r hr.1] at hyr
      linarith
    have heq_mul : b * y r.toNNReal - b * h r = b * δw r.toNNReal := by
      rw [← mul_sub, hsub]
    simpa [heq_mul] using hφ_deriv r
  intro τ hτ
  have hftc : ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * (b * δw u.toNNReal) = φ τ - φ 0 := by
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hφ_deriv_on r ?_)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id')).mul
        (continuous_const.mul (hδw.comp continuous_real_toNNReal))).intervalIntegrable
        0 (τ : ℝ))).symm.symm
    rw [uIcc_of_le τ.coe_nonneg] at hr
    rw [uIcc_of_le T.coe_nonneg]
    exact ⟨hr.1, hr.2.trans (NNReal.coe_le_coe.mpr hτ)⟩
  have hφ0 : φ 0 = y₀ := by simp [φ, h]
  have hφτ : φ τ = Real.exp (-b * τ) * (y τ - δw τ) := by
    have hyτ := heq τ hτ
    have hdiff : h (τ : ℝ) = y τ - δw τ := by dsimp only [h]; linarith
    simp only [φ, hdiff]
  have hint_rw : ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * (b * δw u.toNNReal) =
      b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  rw [hφ0, hφτ, hint_rw] at hftc
  have hprod : Real.exp (b * τ) * Real.exp (-b * τ) = 1 := by rw [← Real.exp_add]; simp
  have hmul := congrArg (Real.exp (b * τ) * ·) hftc
  have hlhs : Real.exp (b * τ) * (Real.exp (-b * τ) * (y τ - δw τ) - y₀) =
      y τ - δw τ - Real.exp (b * τ) * y₀ := by
    calc Real.exp (b * τ) * (Real.exp (-b * τ) * (y τ - δw τ) - y₀)
        = (Real.exp (b * τ) * Real.exp (-b * τ)) * (y τ - δw τ) - Real.exp (b * τ) * y₀ := by ring
      _ = y τ - δw τ - Real.exp (b * τ) * y₀ := by rw [hprod, one_mul]
  have hint_swap :
      b * (Real.exp (b * (τ : ℝ)) *
          ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal) =
        Real.exp (b * (τ : ℝ)) *
          (b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal) := by
    ring
  rw [linSol_def, exp_mul_sub_integral_eq]
  linarith

/-- Integrating-factor identity:
$$e^{-b\tau}\,\mathrm{linSol}(b, y_0, \delta w, \tau) - y_0
  = e^{-b\tau}\,\delta w(\tau) + b \int_0^\tau e^{-bu}\,\delta w(u)\,du.$$ -/
theorem exp_neg_mul_linSol_sub (b y₀ : ℝ) (δw : ℝ≥0 → ℝ) (τ : ℝ≥0) :
    Real.exp (-b * (τ : ℝ)) * linSol b y₀ δw τ - y₀ =
      Real.exp (-b * (τ : ℝ)) * δw τ +
        b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal := by
  rw [linSol_def, exp_mul_sub_integral_eq]
  have hprod : Real.exp (-b * (τ : ℝ)) * Real.exp (b * (τ : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  calc Real.exp (-b * (τ : ℝ)) * (Real.exp (b * (τ : ℝ)) * y₀ + δw τ +
          b * (Real.exp (b * (τ : ℝ)) *
            ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal)) - y₀
      = (Real.exp (-b * (τ : ℝ)) * Real.exp (b * (τ : ℝ))) * y₀ +
          Real.exp (-b * (τ : ℝ)) * δw τ +
          b * ((Real.exp (-b * (τ : ℝ)) * Real.exp (b * (τ : ℝ))) *
            ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal) - y₀ := by ring
    _ = Real.exp (-b * (τ : ℝ)) * δw τ +
          b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (-b * u) * δw u.toNNReal := by
        rw [hprod]; ring

/-- Negative-drift bound for `linSol`: when `b < 0` and `|δw u| ≤ M` on `[0, τ]`,
`|linSol b y₀ δw τ| ≤ |y₀| + 2 * M`. -/
theorem abs_linSol_le_of_neg {b y₀ M : ℝ} (hb : b < 0) (hM : 0 ≤ M)
    {δw : ℝ≥0 → ℝ} (hδw : Continuous δw) {τ : ℝ≥0} (hbdd : ∀ u ≤ τ, |δw u| ≤ M) :
    |linSol b y₀ δw τ| ≤ |y₀| + 2 * M := by
  rw [linSol_def]
  have hτ_nn : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hexp_le : Real.exp (b * (τ : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hb.le hτ_nn)
  have h1 : |Real.exp (b * (τ : ℝ)) * y₀| ≤ |y₀| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) hexp_le
  have h2 : |δw τ| ≤ M := hbdd τ le_rfl
  have hint_exp : ∫ u in (0 : ℝ)..(τ : ℝ), M * Real.exp (b * ((τ : ℝ) - u)) =
      M * ((1 - Real.exp (b * (τ : ℝ))) / (-b)) := by
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) (τ : ℝ),
        HasDerivAt (fun x : ℝ ↦ Real.exp (b * ((τ : ℝ) - x)) / (-b))
          (Real.exp (b * ((τ : ℝ) - u))) u := fun u _ ↦ by
      have hd1 : HasDerivAt (fun x : ℝ ↦ b * ((τ : ℝ) - x)) (-b) u := by
        simpa using ((hasDerivAt_id' u).const_sub (τ : ℝ)).const_mul b
      exact (hd1.exp.div_const (-b)).congr_deriv (by field_simp [hb.ne])
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id'))).intervalIntegrable 0 (τ : ℝ))]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    ring
  have h3 : |b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal| ≤ M := by
    rw [abs_mul, abs_of_neg hb]
    have hnorm : |∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal| ≤
        ∫ u in (0 : ℝ)..(τ : ℝ), M * Real.exp (b * ((τ : ℝ) - u)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hτ_nn).trans ?_
      refine intervalIntegral.integral_mono_on hτ_nn
        (((Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id'))).mul
          (hδw.comp continuous_real_toNNReal)).abs.intervalIntegrable 0 (τ : ℝ))
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_id')))).intervalIntegrable 0 (τ : ℝ)) ?_
      intro u hu
      rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
      exact hbdd u.toNNReal (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]; exact hu.2)
    have hmul := mul_le_mul_of_nonneg_left (hnorm.trans_eq hint_exp) (neg_pos.mpr hb).le
    have hsimp : (-b) * (M * ((1 - Real.exp (b * (τ : ℝ))) / (-b))) =
        M * (1 - Real.exp (b * (τ : ℝ))) := by
      field_simp [hb.ne]
    rw [hsimp] at hmul
    exact hmul.trans (mul_le_of_le_one_right hM (by linarith [Real.exp_pos (b * (τ : ℝ))]))
  calc |Real.exp (b * (τ : ℝ)) * y₀ + δw τ +
          b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal|
      ≤ |Real.exp (b * (τ : ℝ)) * y₀ + δw τ| +
          |b * ∫ u in (0 : ℝ)..(τ : ℝ), Real.exp (b * ((τ : ℝ) - u)) * δw u.toNNReal| :=
        abs_add_le _ _
    _ ≤ (|Real.exp (b * (τ : ℝ)) * y₀| + |δw τ|) + M :=
        add_le_add (abs_add_le _ _) h3
    _ ≤ (|y₀| + M) + M := by linarith [h1, h2]
    _ = |y₀| + 2 * M := by ring

end LinearSDESolver

end Papers.arxiv_2109_06350

end
