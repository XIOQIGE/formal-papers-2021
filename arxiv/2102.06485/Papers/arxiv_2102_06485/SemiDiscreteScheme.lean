module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez and Sabrina Francesca
   Pellegrino, "A space-time discretization of a nonlinear peridynamic model on a 2D lamina",
   arXiv:2102.06485 (v1), https://arxiv.org/abs/2102.06485. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2102_06485.PeridynamicModel
public import Papers.arxiv_2102_06485.SpectralProjection

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Evolution Operator, Spectral Semi-Discrete Schemes, and Projection Error

This module formalizes the $L^2$-realized periodic peridynamic operator, the continuous and
spectral semi-discrete evolution predicates (`\eqref{eq:nonlinperid}`,
`\eqref{eq:scheme}`--`\eqref{eq:initial_scheme}`), the inconsistency counterexample for
unprojected external loading $b(t) \notin S_N$, the $X_1$ spatial projection error bound, and
the counterexample showing that the right-hand side of Theorem 1 (`\label{th:convergence}`,
`\eqref{eq:order_conv}`) requires the $H^s_p(V)$ norm rather than the $L^2(V)$ norm, from
Luciano Lopez and Sabrina Francesca Pellegrino, *"A space-time discretization of a nonlinear
peridynamic model on a 2D lamina"* (`arXiv:2102.06485v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.06485».periodicPeridynamicL2`,
  `Papers.«arxiv-2102.06485».IsPeriodicPeridynamicSolution`,
  `Papers.«arxiv-2102.06485».IsUnprojectedSpectralSemiDiscreteSolution`,
  `Papers.«arxiv-2102.06485».IsProjectedSpectralSemiDiscreteSolution`:
  the $L^2$-realized periodic peridynamic operator, the continuous periodic evolution problem
  `\eqref{eq:nonlinperid}`, the printed unprojected spectral scheme `\eqref{eq:scheme}`, and the
  projected spectral scheme `\eqref{eq:scheme}`--`\eqref{eq:initial_scheme}`.
* `Papers.«arxiv-2102.06485».exists_no_unprojected_spectral_solution`:
  counterexample proving that when $b(t) \notin S_N$ (such as $\cos(2\pi (N+1) x_1 / L)$), no
  $S_N$-valued trajectory can satisfy the printed unprojected equation `\eqref{eq:scheme}`.
* `Papers.«arxiv-2102.06485».projErrorCLM`,
  `Papers.«arxiv-2102.06485».exists_evolutionNorm_projErrorCLM_le`,
  `Papers.«arxiv-2102.06485».exists_not_theorem1_L2_rhs_norm`:
  the $X_1$ projection error operator and bound, and the counterexample proving that replacing
  the $H^s_p(V)$ norm on the right-hand side of `\eqref{eq:order_conv}` by the $L^2(V)$ norm
  fails for every $s > 1$ as the spatial mode $k \to \infty$ at fixed $N = 1$.

## Source correspondence

* `arXiv:2102.06485v1`, Section 2.1 (`\label{sec:spectral}`, lines 490--540):
  * `\eqref{eq:scheme}`--`\eqref{eq:initial_scheme}`:
    `IsUnprojectedSpectralSemiDiscreteSolution`, `IsProjectedSpectralSemiDiscreteSolution`,
    `exists_no_unprojected_spectral_solution`
  * `\label{th:convergence}` (`\eqref{eq:order_conv}`):
    `exists_evolutionNorm_projErrorCLM_le`, `exists_not_theorem1_L2_rhs_norm`

## Formalization Notes

* In `\eqref{eq:scheme}`, the printed semi-discrete equation
  $\partial_{tt}^2 u^N = P_N \mathcal{L}(u^N) + b$ omits the projection $P_N$ on the external load
  $b$ (present in the commented-out expression $= \mathcal{L}_N(u^N) + P_N b$); since
  $u^N(\cdot, t) \in S_N$ and $P_N \mathcal{L}(u^N) \in S_N$, any forcing $b(t) \notin S_N$
  renders `\eqref{eq:scheme}` inconsistent (`exists_no_unprojected_spectral_solution`).
* In `\eqref{eq:order_conv}`, the norm $\norm{u}_{X_s}$ defined on line 492 using the unsubscripted
  symbol $\norm{\cdot}$ (introduced on line 463 as the $L^2(V)$ norm) must be interpreted as the
  $H^s_p(V)$ Sobolev norm rather than the $L^2(V)$ norm; under the $L^2(V)$ interpretation,
  $\norm{u - u^N}_{X_1}$ grows as $O(k)$ for high-frequency modes $k > N$ while $\norm{u}_{X_0}$
  remains $O(1)$ (`exists_not_theorem1_L2_rhs_norm`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2102_06485

/-! ### Part 1. Periodic Peridynamic Evolution Operator and Spectral Semi-Discrete Schemes -/

section EvolutionSchemes

/-- Continuity of `periodicPeridynamicOp L C r wCont` on `UnitAddTorus (Fin 2)` for integrable
`C` and continuous `wCont` (`0 < L`). -/
theorem continuous_periodicPeridynamicOp {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (r : ℕ) {wCont : UnitAddTorus (Fin 2) → ℝ} (hw : Continuous wCont) :
    Continuous (periodicPeridynamicOp L C r wCont) := by
  have hC_vol : Integrable C (MeasureTheory.volume : Measure (UnitAddTorus (Fin 2))) := by
    have hne : ENNReal.ofReal (L ^ 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; exact not_le.2 (pow_pos hL 2)
    rwa [periodicBoxMeasure_def, integrable_smul_measure hne ENNReal.ofReal_ne_top] at hInt
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hrew : periodicPeridynamicOp L C r wCont =
      fun x ↦ L ^ 2 * ∫ z : UnitAddTorus (Fin 2), C z * (wCont (x + z) - wCont x) ^ r := by
    ext x
    rw [periodicPeridynamicOp_apply, integral_periodicBoxMeasure_real hL.le]
    congr 1
    have hshift := integral_add_right_eq_self (μ := MeasureTheory.volume)
      (fun z : UnitAddTorus (Fin 2) ↦ C (z - x) * (wCont z - wCont x) ^ r) x
    refine hshift.symm.trans (integral_congr_ae (Eventually.of_forall fun z ↦ ?_))
    dsimp only; rw [add_sub_cancel_right, add_comm z x]
  rw [hrew]
  refine continuous_const.mul (continuous_of_dominated
    (bound := fun z ↦ |C z| * (2 * M) ^ r)
    (fun x ↦ (hC_vol.aestronglyMeasurable.mul
      (((hw.comp (continuous_const.add continuous_id)).sub continuous_const).pow
        r).aestronglyMeasurable))
    (fun x ↦ Eventually.of_forall fun z ↦ ?_)
    (hC_vol.norm.mul_const _)
    (Eventually.of_forall fun z ↦ ?_))
  · change |C z * (wCont (x + z) - wCont x) ^ r| ≤ |C z| * (2 * M) ^ r
    rw [abs_mul, abs_pow]
    have hdiff : |wCont (x + z) - wCont x| ≤ 2 * M := by
      have h1 : |wCont (x + z)| ≤ M := by
        simpa [Real.norm_eq_abs] using hM (x + z) (Set.mem_univ _)
      have h2 : |wCont x| ≤ M := by
        simpa [Real.norm_eq_abs] using hM x (Set.mem_univ _)
      exact (abs_sub _ _).trans (by linarith)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff r) (abs_nonneg _)
  · exact continuous_const.mul
      (((hw.comp (continuous_id.add continuous_const)).sub hw).pow r)

/-- `periodicPeridynamicOp L C r wCont` belongs to `MemLp _ 2 (periodicBoxMeasure 2 L)`. -/
theorem memLp_periodicPeridynamicOp {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (r : ℕ) {wCont : UnitAddTorus (Fin 2) → ℝ} (hw : Continuous wCont) :
    MemLp (periodicPeridynamicOp L C r wCont) 2 (periodicBoxMeasure 2 L) :=
  (continuous_periodicPeridynamicOp hL hInt r hw).memLp_of_hasCompactSupport (.of_compactSpace _)

private def linearPeridynamicL2 {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (w : Lp ℝ 2 (periodicBoxMeasure 2 L)) : Lp ℝ 2 (periodicBoxMeasure 2 L) :=
  ofRealFourierCoeffs hL
    (fun k ↦ peridynamicSymbol L C k * torusCosCoeff w k)
    (fun k ↦ peridynamicSymbol L C k * torusSinCoeff w k)
    (by
      let B : ℝ := 2 * ∫ z, |C z| ∂(periodicBoxMeasure 2 L)
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
        ((hasSum_norm_sq_periodicBoxMeasure hL w).summable.mul_left ((L ^ 2)⁻¹ * B ^ 2))
      have hsym : |peridynamicSymbol L C k| ≤ B := abs_peridynamicSymbol_le hInt k
      have hsq : peridynamicSymbol L C k ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hsym 2
      have hL2 : (L ^ 2)⁻¹ * (L ^ 2) = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hL.ne')
      calc (peridynamicSymbol L C k * torusCosCoeff w k) ^ 2 +
              (peridynamicSymbol L C k * torusSinCoeff w k) ^ 2
          = peridynamicSymbol L C k ^ 2 * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) := by ring
        _ ≤ B ^ 2 * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2) :=
              mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = ((L ^ 2)⁻¹ * L ^ 2) *
              (B ^ 2 * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)) := by
              rw [hL2, one_mul]
        _ = (L ^ 2)⁻¹ * B ^ 2 * (L ^ 2 * (torusCosCoeff w k ^ 2 + torusSinCoeff w k ^ 2)) := by
              ring)

/-- Canonical `L²(periodicBoxMeasure 2 L)` realization of the periodic peridynamic operator
`periodicPeridynamicOp L C r`: uses the exact bounded Fourier multiplier for `r = 1` and evaluates
`periodicPeridynamicOp L C r` on the continuous representative when `r ≠ 1`. -/
def periodicPeridynamicL2 (L : ℝ) (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (w : Lp ℝ 2 (periodicBoxMeasure 2 L)) : Lp ℝ 2 (periodicBoxMeasure 2 L) := by
  classical
  exact if hL : 0 < L then
    if hInt : Integrable C (periodicBoxMeasure 2 L) then
      if r = 1 then linearPeridynamicL2 hL hInt w
      else if hCont : ∃ wCont : C(UnitAddTorus (Fin 2), ℝ),
          (w : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] wCont then
        (memLp_periodicPeridynamicOp hL hInt r hCont.choose.continuous).toLp _
      else 0
    else 0
  else 0

/-- For `r = 1` and `u : PeriodicSobolev 2 L 1`, `periodicPeridynamicL2 L C 1 u.val` agrees
with `(linearPeridynamicCLM C hInt 1 u).val`. -/
theorem periodicPeridynamicL2_one_eq {L : ℝ} [hL : Fact (0 < L)]
    {C : UnitAddTorus (Fin 2) → ℝ} (hInt : Integrable C (periodicBoxMeasure 2 L))
    (u : PeriodicSobolev 2 L 1) :
    periodicPeridynamicL2 L C 1 u.val = (linearPeridynamicCLM C hInt 1 u).val := by
  classical
  simp only [periodicPeridynamicL2, hL.out, ↓reduceDIte, hInt, ↓reduceIte]
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · dsimp only [linearPeridynamicL2]
    rw [torusCosCoeff_ofRealFourierCoeffs _ _ _
      (fun j ↦ by rw [peridynamicSymbol_neg, torusCosCoeff_neg])
      (fun j ↦ by rw [peridynamicSymbol_neg, torusSinCoeff_neg]; ring),
      torusCosCoeff_linearPeridynamicCLM]
  · dsimp only [linearPeridynamicL2]
    rw [torusSinCoeff_ofRealFourierCoeffs _ _ _
      (fun j ↦ by rw [peridynamicSymbol_neg, torusCosCoeff_neg])
      (fun j ↦ by rw [peridynamicSymbol_neg, torusSinCoeff_neg]; ring),
      torusSinCoeff_linearPeridynamicCLM]

/-- Whenever `w` admits a continuous representative `wCont`, `periodicPeridynamicL2 L C r w` agrees
`periodicBoxMeasure 2 L`-a.e. with `periodicPeridynamicOp L C r wCont` (`0 < L`, `1 ≤ r`, even
integrable `C`). -/
theorem periodicPeridynamicL2_ae_eq_of_continuous {L : ℝ} (hL : 0 < L)
    {C : UnitAddTorus (Fin 2) → ℝ} (hC_even : ∀ z, C (-z) = C z)
    (hInt : Integrable C (periodicBoxMeasure 2 L))
    {r : ℕ} (hr : 1 ≤ r) {w : Lp ℝ 2 (periodicBoxMeasure 2 L)}
    {wCont : C(UnitAddTorus (Fin 2), ℝ)}
    (hw : (w : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] wCont) :
    (periodicPeridynamicL2 L C r w : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L]
      periodicPeridynamicOp L C r wCont := by
  classical
  simp only [periodicPeridynamicL2, hL, ↓reduceDIte, hInt]
  by_cases hr1 : r = 1
  · subst hr1
    simp only [↓reduceIte]
    have hmem := memLp_periodicPeridynamicOp hL hInt 1 wCont.continuous
    have heq : linearPeridynamicL2 hL hInt w = hmem.toLp (periodicPeridynamicOp L C 1 wCont) := by
      refine eq_of_torusCoeff_eq_periodic hL (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp only [linearPeridynamicL2]
        rw [torusCosCoeff_ofRealFourierCoeffs _ _ _
          (fun j ↦ by rw [peridynamicSymbol_neg, torusCosCoeff_neg])
          (fun j ↦ by rw [peridynamicSymbol_neg, torusSinCoeff_neg]; ring),
          torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hmem.coeFn_toLp),
          torusCosCoeff_periodicPeridynamicOp_one hL hC_even hInt wCont.continuous k,
          torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hw) k, peridynamicSymbol_def]
      · dsimp only [linearPeridynamicL2]
        rw [torusSinCoeff_ofRealFourierCoeffs _ _ _
          (fun j ↦ by rw [peridynamicSymbol_neg, torusCosCoeff_neg])
          (fun j ↦ by rw [peridynamicSymbol_neg, torusSinCoeff_neg]; ring),
          torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hmem.coeFn_toLp),
          torusSinCoeff_periodicPeridynamicOp_one hL hC_even hInt wCont.continuous k,
          torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL).1 hw) k, peridynamicSymbol_def]
    rw [heq]; exact hmem.coeFn_toLp
  · have hex : ∃ fCont : C(UnitAddTorus (Fin 2), ℝ),
        (w : UnitAddTorus (Fin 2) → ℝ) =ᵐ[periodicBoxMeasure 2 L] fCont := ⟨wCont, hw⟩
    simp only [hr1, ↓reduceIte, hex, ↓reduceDIte]
    have hae_eq : (hex.choose : UnitAddTorus (Fin 2) → ℝ) =ᵐ[volume] wCont :=
      (ae_periodicBoxMeasure_iff hL).1 (hex.choose_spec.symm.trans hw)
    have hfun_eq : (hex.choose : UnitAddTorus (Fin 2) → ℝ) = wCont :=
      Continuous.ae_eq_iff_eq volume hex.choose.continuous wCont.continuous |>.1 hae_eq
    refine (memLp_periodicPeridynamicOp hL hInt r hex.choose.continuous).coeFn_toLp.trans
      (.of_forall fun x ↦ ?_)
    rw [hfun_eq]

/-- Strong evolution solution predicate for the continuous periodic 2D peridynamic model
`\eqref{eq:nonlinperid}` on `[0, T]` with `u ∈ X_s = C^1([0, T]; H^s_p(V))` (`1 ≤ s`). -/
def IsPeriodicPeridynamicSolution (T L s : ℝ) [Fact (0 < L)] (h1s : 1 ≤ s)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolevReal 2 L s) (u : ℝ → PeriodicSobolevReal 2 L s) : Prop :=
  0 < T ∧ MemEvolutionC1 T u ∧
    ContDiffOn ℝ 2
      (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)))
      (Set.Icc 0 T) ∧
    u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
    ∀ t ∈ Set.Icc 0 T,
      (iteratedDerivWithin 2
        (fun t' ↦ PeriodicSobolevReal.equivNat 2 L 1
          (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t')))
        (Set.Icc 0 T) t).val =
        periodicPeridynamicL2 L C r (u t).val + b t

/-- Definitional expansion of `IsPeriodicPeridynamicSolution`. -/
theorem isPeriodicPeridynamicSolution_def (T L s : ℝ) [Fact (0 < L)] (h1s : 1 ≤ s)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolevReal 2 L s) (u : ℝ → PeriodicSobolevReal 2 L s) :
    IsPeriodicPeridynamicSolution T L s h1s C r b u₀ v₀ u ↔
      0 < T ∧ MemEvolutionC1 T u ∧
        ContDiffOn ℝ 2
          (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)))
          (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2
            (fun t' ↦ PeriodicSobolevReal.equivNat 2 L 1
              (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t')))
            (Set.Icc 0 T) t).val =
            periodicPeridynamicL2 L C r (u t).val + b t := by rfl

/-- Equivalence characterization of `IsPeriodicPeridynamicSolution`. -/
@[simp, grind =]
theorem isPeriodicPeridynamicSolution_iff (T L s : ℝ) [Fact (0 < L)] (h1s : 1 ≤ s)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolevReal 2 L s) (u : ℝ → PeriodicSobolevReal 2 L s) :
    IsPeriodicPeridynamicSolution T L s h1s C r b u₀ v₀ u ↔
      0 < T ∧ MemEvolutionC1 T u ∧
        ContDiffOn ℝ 2
          (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
            (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)))
          (Set.Icc 0 T) ∧
        u 0 = u₀ ∧ derivWithin u (Set.Icc 0 T) 0 = v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2
            (fun t' ↦ PeriodicSobolevReal.equivNat 2 L 1
              (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t')))
            (Set.Icc 0 T) t).val =
            periodicPeridynamicL2 L C r (u t).val + b t := by rfl

/-- Printed unprojected spectral semi-discrete scheme
`\eqref{eq:scheme}`--`\eqref{eq:initial_scheme}`:
`u^N(t) ∈ S_N`, `∂²_t u^N(t) = P_N L(u^N(t)) + b(t)` with unprojected forcing `b(t)`. -/
def IsUnprojectedSpectralSemiDiscreteSolution (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
    uN 0 = projSNSobolev N u₀ ∧
    derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
    ∀ t ∈ Set.Icc 0 T,
      (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
        projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + b t

/-- Definitional expansion of `IsUnprojectedSpectralSemiDiscreteSolution`. -/
theorem isUnprojectedSpectralSemiDiscreteSolution_def (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) :
    IsUnprojectedSpectralSemiDiscreteSolution T L N C r b u₀ v₀ uN ↔
      0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
        uN 0 = projSNSobolev N u₀ ∧
        derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
            projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + b t := by rfl

/-- Equivalence characterization of `IsUnprojectedSpectralSemiDiscreteSolution`. -/
@[simp, grind =]
theorem isUnprojectedSpectralSemiDiscreteSolution_iff (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) :
    IsUnprojectedSpectralSemiDiscreteSolution T L N C r b u₀ v₀ uN ↔
      0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
        uN 0 = projSNSobolev N u₀ ∧
        derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
            projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + b t := by rfl

/-- Projected spectral semi-discrete scheme `\eqref{eq:scheme}`--`\eqref{eq:initial_scheme}`:
`u^N(t) ∈ S_N`, `∂²_t u^N(t) = P_N L(u^N(t)) + P_N b(t)` with projected forcing `P_N b(t) ∈ S_N`. -/
def IsProjectedSpectralSemiDiscreteSolution (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) : Prop :=
  0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
    (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
    uN 0 = projSNSobolev N u₀ ∧
    derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
    ∀ t ∈ Set.Icc 0 T,
      (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
        projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + projSNL2 N (b t)

/-- Definitional expansion of `IsProjectedSpectralSemiDiscreteSolution`. -/
theorem isProjectedSpectralSemiDiscreteSolution_def (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) :
    IsProjectedSpectralSemiDiscreteSolution T L N C r b u₀ v₀ uN ↔
      0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
        uN 0 = projSNSobolev N u₀ ∧
        derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
            projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + projSNL2 N (b t) := by rfl

/-- Equivalence characterization of `IsProjectedSpectralSemiDiscreteSolution`. -/
@[simp, grind =]
theorem isProjectedSpectralSemiDiscreteSolution_iff (T L : ℝ) [Fact (0 < L)] (N : ℕ)
    (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L))
    (u₀ v₀ : PeriodicSobolev 2 L 1) (uN : ℝ → PeriodicSobolev 2 L 1) :
    IsProjectedSpectralSemiDiscreteSolution T L N C r b u₀ v₀ uN ↔
      0 < T ∧ ContDiffOn ℝ 2 uN (Set.Icc 0 T) ∧
        (∀ t ∈ Set.Icc 0 T, MemTrigPoly N (uN t).val) ∧
        uN 0 = projSNSobolev N u₀ ∧
        derivWithin uN (Set.Icc 0 T) 0 = projSNSobolev N v₀ ∧
        ∀ t ∈ Set.Icc 0 T,
          (iteratedDerivWithin 2 uN (Set.Icc 0 T) t).val =
            projSNL2 N (periodicPeridynamicL2 L C r (uN t).val) + projSNL2 N (b t) := by rfl

private theorem hasDerivWithinAt_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {f : ℝ → E} {f' : E}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun τ ↦ L (f τ)) (L f') s t :=
  L.hasFDerivAt.comp_hasDerivWithinAt t hf

private theorem memTrigPoly_derivWithin {T L : ℝ} [Fact (0 < L)] (hT : 0 < T) (N : ℕ)
    {u : ℝ → PeriodicSobolev 2 L 1} (hu_diff : ContDiffOn ℝ 1 u (Set.Icc 0 T))
    (hu_trig : ∀ t ∈ Set.Icc 0 T, MemTrigPoly N (u t).val)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemTrigPoly N (derivWithin u (Set.Icc 0 T) t).val := by
  have hudiff := uniqueDiffOn_Icc hT
  rw [memTrigPoly_iff]
  intro k hk
  have hcos_zero : ∀ τ ∈ Set.Icc 0 T, PeriodicSobolev.cosCoeffCLM k (u τ) = 0 := fun τ hτ ↦ by
    rw [PeriodicSobolev.cosCoeffCLM_apply]
    exact ((memTrigPoly_iff N (u τ).val).1 (hu_trig τ hτ) k hk).1
  have hsin_zero : ∀ τ ∈ Set.Icc 0 T, PeriodicSobolev.sinCoeffCLM k (u τ) = 0 := fun τ hτ ↦ by
    rw [PeriodicSobolev.sinCoeffCLM_apply]
    exact ((memTrigPoly_iff N (u τ).val).1 (hu_trig τ hτ) k hk).2
  have hd_u : HasDerivWithinAt u (derivWithin u (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
    (hu_diff.differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hd_cos := hasDerivWithinAt_clm_comp (PeriodicSobolev.cosCoeffCLM k) hd_u
  have hd_sin := hasDerivWithinAt_clm_comp (PeriodicSobolev.sinCoeffCLM k) hd_u
  refine ⟨?_, ?_⟩
  · rw [← PeriodicSobolev.cosCoeffCLM_apply, ← hd_cos.derivWithin (hudiff t ht),
      derivWithin_congr hcos_zero (hcos_zero t ht),
      congrFun (derivWithin_fun_const (Set.Icc 0 T) (0 : ℝ)) t]; rfl
  · rw [← PeriodicSobolev.sinCoeffCLM_apply, ← hd_sin.derivWithin (hudiff t ht),
      derivWithin_congr hsin_zero (hsin_zero t ht),
      congrFun (derivWithin_fun_const (Set.Icc 0 T) (0 : ℝ)) t]; rfl

private theorem memTrigPoly_iteratedDerivWithin_two {T L : ℝ} [Fact (0 < L)] (hT : 0 < T) (N : ℕ)
    {u : ℝ → PeriodicSobolev 2 L 1} (hu_diff : ContDiffOn ℝ 2 u (Set.Icc 0 T))
    (hu_trig : ∀ t ∈ Set.Icc 0 T, MemTrigPoly N (u t).val)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    MemTrigPoly N (iteratedDerivWithin 2 u (Set.Icc 0 T) t).val := by
  have hudiff := uniqueDiffOn_Icc hT
  have h1_diff : ContDiffOn ℝ 1 (derivWithin u (Set.Icc 0 T)) (Set.Icc 0 T) :=
    ((contDiffOn_succ_iff_derivWithin hudiff).1 hu_diff).2.2
  have h1_trig : ∀ τ ∈ Set.Icc 0 T, MemTrigPoly N (derivWithin u (Set.Icc 0 T) τ).val :=
    fun τ hτ ↦ memTrigPoly_derivWithin hT N (hu_diff.of_le one_le_two) hu_trig hτ
  rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
  exact memTrigPoly_derivWithin hT N h1_diff h1_trig ht

private theorem singleCosModeL2_even (k₀ : Fin 2 → ℤ) (k : Fin 2 → ℤ) :
    (if -k = k₀ ∨ -k = -k₀ then (1 : ℝ) else 0) = if k = k₀ ∨ k = -k₀ then 1 else 0 := by
  by_cases h1 : k = k₀
  · rw [h1, ite_eq_left (Or.inr rfl), ite_eq_left (Or.inl rfl)]
  · by_cases h2 : k = -k₀
    · rw [h2, neg_neg, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
    · have h3 : -k ≠ k₀ := fun h ↦ h2 (by rw [← h, neg_neg])
      have h4 : -k ≠ -k₀ := fun h ↦ h1 (neg_inj.1 h)
      rw [ite_eq_right (not_or.2 ⟨h3, h4⟩), ite_eq_right (not_or.2 ⟨h1, h2⟩)]

private def singleCosModeL2 {L : ℝ} [hL : Fact (0 < L)] (k₀ : Fin 2 → ℤ) :
    Lp ℝ 2 (periodicBoxMeasure 2 L) :=
  ofRealFourierCoeffs hL.out
    (fun k ↦ if k = k₀ ∨ k = -k₀ then 1 else 0) (fun _ ↦ 0)
    (summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [ite_eq_right (not_or.2 hk), zero_pow two_ne_zero, add_zero])

/-- **Inconsistency of the unprojected printed semi-discrete scheme `\eqref{eq:scheme}`**:
when `b(t) = cos(2π (N + 1) x₁ / L) ∉ S_N`, no `S_N`-valued trajectory `u^N` can satisfy
`∂²_t u^N(t) = P_N L(u^N(t)) + b(t)`. -/
theorem exists_no_unprojected_spectral_solution {T L : ℝ} [hL : Fact (0 < L)] (hT : 0 < T)
    (N : ℕ) (C : UnitAddTorus (Fin 2) → ℝ) (r : ℕ)
    (u₀ v₀ : PeriodicSobolev 2 L 1) :
    ∃ b : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 L),
      ¬ ∃ uN : ℝ → PeriodicSobolev 2 L 1,
        IsUnprojectedSpectralSemiDiscreteSolution T L N C r b u₀ v₀ uN := by
  let kHi : Fin 2 → ℤ := ![((N : ℤ) + 1), 0]
  have hkHi_notMem : kHi ∉ freqBox 2 N := by
    rw [mem_freqBox_iff]; push Not; exact ⟨0, fun _ ↦ by simp [kHi]⟩
  refine ⟨fun _ ↦ singleCosModeL2 kHi, ?_⟩
  rintro ⟨uN, -, hu_diff, hu_trig, -, -, hpde⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.2 hT.le
  have hacc_trig := memTrigPoly_iteratedDerivWithin_two hT N hu_diff hu_trig h0_mem
  have hacc_c : torusCosCoeff (iteratedDerivWithin 2 uN (Set.Icc 0 T) 0).val kHi = 0 :=
    ((memTrigPoly_iff N _).1 hacc_trig kHi hkHi_notMem).1
  have heq := congrArg (fun w : Lp ℝ 2 (periodicBoxMeasure 2 L) ↦ torusCosCoeff w kHi)
    (hpde 0 h0_mem)
  rw [hacc_c, torusCosCoeff_add_periodic hL.out, torusCosCoeff_projSNL2,
    ite_eq_right hkHi_notMem, zero_add] at heq
  have hb_c : torusCosCoeff (singleCosModeL2 (L := L) kHi) kHi = 1 := by
    dsimp only [singleCosModeL2]
    rw [torusCosCoeff_ofRealFourierCoeffs _ _ _
      (singleCosModeL2_even kHi) (fun _ ↦ (neg_zero (G := ℝ)).symm),
      ite_eq_left (Or.inl rfl)]
  linarith

end EvolutionSchemes

/-! ### Part 2. Evolution Norm Calculus, Spatial Projection Error, and Norm Discrepancy -/

section NormDiscrepancyAndProjection

/-- Subadditivity of `evolutionNorm T` on `C¹([0, T]; E)` (`0 < T`). -/
theorem evolutionNorm_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {f g : ℝ → E}
    (hf : MemEvolutionC1 T f) (hg : MemEvolutionC1 T g) :
    evolutionNorm T (f + g) ≤ evolutionNorm T f + evolutionNorm T g := by
  have hnn : 0 ≤ evolutionNorm T f + evolutionNorm T g :=
    add_nonneg (evolutionNorm_nonneg hT hf) (evolutionNorm_nonneg hT hg)
  refine evolutionNorm_le_of_sq_le hT.le hnn fun t ht ↦ ?_
  have hdf : DifferentiableWithinAt ℝ f (Set.Icc 0 T) t :=
    ((memEvolutionC1_iff T f).1 hf).differentiableOn (by norm_num) t ht
  have hdg : DifferentiableWithinAt ℝ g (Set.Icc 0 T) t :=
    ((memEvolutionC1_iff T g).1 hg).differentiableOn (by norm_num) t ht
  have hval : ‖(f + g) t‖ ≤ ‖f t‖ + ‖g t‖ := norm_add_le (f t) (g t)
  have hder : ‖derivWithin (f + g) (Set.Icc 0 T) t‖ ≤
      ‖derivWithin f (Set.Icc 0 T) t‖ + ‖derivWithin g (Set.Icc 0 T) t‖ := by
    rw [derivWithin_add hdf hdg]; exact norm_add_le _ _
  let a₁ : ℝ := ‖f t‖; let b₁ : ℝ := ‖derivWithin f (Set.Icc 0 T) t‖
  let a₂ : ℝ := ‖g t‖; let b₂ : ℝ := ‖derivWithin g (Set.Icc 0 T) t‖
  let Nf : ℝ := evolutionNorm T f; let Ng : ℝ := evolutionNorm T g
  have hf_sq : a₁ ^ 2 + b₁ ^ 2 ≤ Nf ^ 2 := by
    have h1 := sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hf ht
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hg_sq : a₂ ^ 2 + b₂ ^ 2 ≤ Ng ^ 2 := by
    have h1 := sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hg ht
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ Nf * Ng := by
    have hprod : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (Nf * Ng) ^ 2 := by
      have h1 : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ * b₂ - b₁ * a₂)]
      calc (a₁ * a₂ + b₁ * b₂) ^ 2
          ≤ (a₁ ^ 2 + b₁ ^ 2) * (a₂ ^ 2 + b₂ ^ 2) := h1
        _ ≤ Nf ^ 2 * Ng ^ 2 := mul_le_mul hf_sq hg_sq (by positivity) (sq_nonneg Nf)
        _ = (Nf * Ng) ^ 2 := by ring
    have hNfNg : 0 ≤ Nf * Ng :=
      mul_nonneg (evolutionNorm_nonneg hT hf) (evolutionNorm_nonneg hT hg)
    have hsum_nn : 0 ≤ a₁ * a₂ + b₁ * b₂ :=
      add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith
  calc ‖(f + g) t‖ ^ 2 + ‖derivWithin (f + g) (Set.Icc 0 T) t‖ ^ 2
      ≤ (a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hval 2)
          (pow_le_pow_left₀ (norm_nonneg _) hder 2)
    _ = (a₁ ^ 2 + b₁ ^ 2) + (a₂ ^ 2 + b₂ ^ 2) + 2 * (a₁ * a₂ + b₁ * b₂) := by ring
    _ ≤ Nf ^ 2 + Ng ^ 2 + 2 * (Nf * Ng) := by linarith
    _ = (Nf + Ng) ^ 2 := by ring

/-- Homogeneity of `evolutionNorm T` under nonnegative scalar multiplication
(`0 ≤ c`, `0 < T`). -/
theorem evolutionNorm_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T c : ℝ} (hT : 0 < T) (hc : 0 ≤ c) {f : ℝ → E} (hf : MemEvolutionC1 T f) :
    evolutionNorm T (fun t ↦ c • f t) = c * evolutionNorm T f := by
  refine le_antisymm ?_ ?_
  · refine evolutionNorm_le_of_sq_le hT.le (mul_nonneg hc (evolutionNorm_nonneg hT hf))
      fun t ht ↦ ?_
    have hdf : DifferentiableWithinAt ℝ f (Set.Icc 0 T) t :=
      ((memEvolutionC1_iff T f).1 hf).differentiableOn (by norm_num) t ht
    change ‖(c • f) t‖ ^ 2 + ‖derivWithin (c • f) (Set.Icc 0 T) t‖ ^ 2 ≤
      (c * evolutionNorm T f) ^ 2
    rw [derivWithin_const_smul c hdf, Pi.smul_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hc]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hf ht) 2
    rw [Real.sq_sqrt (by positivity)] at h1
    calc (c * ‖f t‖) ^ 2 + (c * ‖derivWithin f (Set.Icc 0 T) t‖) ^ 2
        = c ^ 2 * (‖f t‖ ^ 2 + ‖derivWithin f (Set.Icc 0 T) t‖ ^ 2) := by ring
      _ ≤ c ^ 2 * evolutionNorm T f ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg c)
      _ = (c * evolutionNorm T f) ^ 2 := by ring
  · rcases eq_or_lt_of_le hc with rfl | hc_pos
    · have h0 : (fun t ↦ (0 : ℝ) • f t) = 0 := funext fun _ ↦ zero_smul ℝ _
      have h0_c1 : MemEvolutionC1 T (0 : ℝ → E) := (memEvolutionC1_iff T _).2 contDiffOn_const
      rw [h0, zero_mul]
      exact evolutionNorm_nonneg hT h0_c1
    · rw [← le_div_iff₀' hc_pos]
      have hcf : MemEvolutionC1 T (fun t ↦ c • f t) :=
        (memEvolutionC1_iff T _).2 (((memEvolutionC1_iff T f).1 hf).const_smul c)
      refine evolutionNorm_le_of_sq_le hT.le
        (div_nonneg (evolutionNorm_nonneg hT hcf) hc_pos.le) fun t ht ↦ ?_
      have hdf : DifferentiableWithinAt ℝ f (Set.Icc 0 T) t :=
        ((memEvolutionC1_iff T f).1 hf).differentiableOn (by norm_num) t ht
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hcf ht) 2
      rw [Real.sq_sqrt (by positivity)] at h1
      change ‖(c • f) t‖ ^ 2 + ‖derivWithin (c • f) (Set.Icc 0 T) t‖ ^ 2 ≤
        evolutionNorm T (fun t ↦ c • f t) ^ 2 at h1
      rw [derivWithin_const_smul c hdf, Pi.smul_apply, norm_smul,
        norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos] at h1
      have h2 : c ^ 2 * (‖f t‖ ^ 2 + ‖derivWithin f (Set.Icc 0 T) t‖ ^ 2) ≤
          evolutionNorm T (fun t ↦ c • f t) ^ 2 := by linarith
      calc ‖f t‖ ^ 2 + ‖derivWithin f (Set.Icc 0 T) t‖ ^ 2
          = (c ^ 2 * (‖f t‖ ^ 2 + ‖derivWithin f (Set.Icc 0 T) t‖ ^ 2)) / c ^ 2 := by
              field_simp [hc_pos.ne']
        _ ≤ evolutionNorm T (fun t ↦ c • f t) ^ 2 / c ^ 2 :=
              div_le_div_of_nonneg_right h2 (sq_nonneg c)
        _ = (evolutionNorm T (fun t ↦ c • f t) / c) ^ 2 := by ring

/-- Bounded linear operator mapping `w : PeriodicSobolevReal 2 L s` (`1 ≤ s`) to its `H^1_p`
projection error `w₁ - P_N w₁ : PeriodicSobolev 2 L 1`. -/
def projErrorCLM {L s : ℝ} [Fact (0 < L)] (h1s : 1 ≤ s) (N : ℕ) :
    PeriodicSobolevReal 2 L s →L[ℝ] PeriodicSobolev 2 L 1 :=
  (PeriodicSobolevReal.equivNat 2 L 1).toLinearIsometry.toContinuousLinearMap.comp
    ((ContinuousLinearMap.id ℝ (PeriodicSobolevReal 2 L ((1 : ℕ) : ℝ)) - projSNReal N).comp
      (PeriodicSobolevReal.toLower (by exact_mod_cast h1s)))

@[simp, grind =]
theorem projErrorCLM_apply {L s : ℝ} [Fact (0 < L)] (h1s : 1 ≤ s) (N : ℕ)
    (w : PeriodicSobolevReal 2 L s) :
    projErrorCLM h1s N w =
      PeriodicSobolevReal.equivNat 2 L 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) w -
          projSNReal N (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) w)) := by
  simp [projErrorCLM]

/-- Spatial projection error in `X_1`:
`‖u₁ - P_N u₁‖_{X_1} ≤ M_proj * ((b - a) / N)^{s - 1} * ‖u‖_{X_s}`
for `a < b`, `0 < T`, `1 ≤ s`, and all `1 ≤ N`. -/
theorem exists_evolutionNorm_projErrorCLM_le {a b T s : ℝ} (hab : a < b) (hT : 0 < T)
    (h1s : 1 ≤ s) :
    have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    ∃ M_proj > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {u : ℝ → PeriodicSobolevReal 2 (b - a) s},
      MemEvolutionC1 T u →
        evolutionNorm T (fun t ↦ projErrorCLM h1s N (u t)) ≤
          M_proj * ((b - a) / (N : ℝ)) ^ (s - 1) * evolutionNorm T u := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  have h1s_nat : ((1 : ℕ) : ℝ) ≤ s := by exact_mod_cast h1s
  obtain ⟨M_proj, hM_pos, hbd⟩ := exists_norm_sub_projSNReal_mesh_le (d := 2) hab h1s_nat
  refine ⟨M_proj, hM_pos, fun {N} hN {u} hu ↦ ?_⟩
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN)
  have hmesh_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.2 hab) hN_pos
  let c : ℝ := M_proj * ((b - a) / (N : ℝ)) ^ (s - 1)
  have hc_pos : 0 < c := mul_pos hM_pos (Real.rpow_pos_of_pos hmesh_pos _)
  refine evolutionNorm_le_of_sq_le hT.le (mul_nonneg hc_pos.le (evolutionNorm_nonneg hT hu))
    fun t ht ↦ ?_
  have hudiff := uniqueDiffOn_Icc hT
  have hd_u : HasDerivWithinAt u (derivWithin u (Set.Icc 0 T) t) (Set.Icc 0 T) t :=
    (((memEvolutionC1_iff T u).1 hu).differentiableOn (by norm_num) t ht).hasDerivWithinAt
  have hd_err := hasDerivWithinAt_clm_comp (projErrorCLM h1s N) hd_u
  rw [hd_err.derivWithin (hudiff t ht)]
  have hw_norm (w : PeriodicSobolevReal 2 (b - a) s) : ‖projErrorCLM h1s N w‖ ≤ c * ‖w‖ := by
    rw [projErrorCLM_apply, LinearIsometryEquiv.norm_map]
    simpa only [c, Nat.cast_one] using hbd hN w
  have h1 := hw_norm (u t)
  have h2 := hw_norm (derivWithin u (Set.Icc 0 T) t)
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hu ht) 2
  rw [Real.sq_sqrt (by positivity)] at h3
  calc ‖projErrorCLM h1s N (u t)‖ ^ 2 + ‖projErrorCLM h1s N (derivWithin u (Set.Icc 0 T) t)‖ ^ 2
      ≤ (c * ‖u t‖) ^ 2 + (c * ‖derivWithin u (Set.Icc 0 T) t‖) ^ 2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    _ = c ^ 2 * (‖u t‖ ^ 2 + ‖derivWithin u (Set.Icc 0 T) t‖ ^ 2) := by ring
    _ ≤ c ^ 2 * evolutionNorm T u ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg c)
    _ = (c * evolutionNorm T u) ^ 2 := by ring

private def singleCosModeReal {L : ℝ} [hL : Fact (0 < L)] (s : ℝ) (k₀ : Fin 2 → ℤ) :
    PeriodicSobolevReal 2 L s :=
  ⟨singleCosModeL2 k₀, (memPeriodicSobolevReal_iff L s _).2
    (summable_of_ne_finset_zero (s := {k₀, -k₀}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      dsimp only [singleCosModeL2]
      rw [torusCosCoeff_ofRealFourierCoeffs (c := fun j ↦ if j = k₀ ∨ j = -k₀ then 1 else 0)
          (s := fun _ ↦ 0) _ (singleCosModeL2_even k₀) (fun _ ↦ (neg_zero (G := ℝ)).symm),
        torusSinCoeff_ofRealFourierCoeffs (c := fun j ↦ if j = k₀ ∨ j = -k₀ then 1 else 0)
          (s := fun _ ↦ 0) _ (singleCosModeL2_even k₀) (fun _ ↦ (neg_zero (G := ℝ)).symm),
        ite_eq_right (not_or.2 hk)]
      ring)⟩

/-- **Refutation of the $L^2$-norm right-hand-side reading of `\eqref{eq:order_conv}`**:
if $\norm{u}_{X_s}$ on the right-hand side of `\eqref{eq:order_conv}` were interpreted as the
$L^2(V)$ evolution norm $\norm{u}_{X_0}$, then for every $s > 1$ and fixed $N = 1$, high-frequency
stationary modes $u_k(x, t) = \cos(2\pi k x_1 / L)$ ($k \ge 2$) satisfy $u^1 \equiv 0$,
$\norm{u_k}_{X_0} = \sqrt{2}(b - a)$, and $\norm{u_k - u^1}_{X_1} \ge 2\pi k \to \infty$, refuting
any mode-independent constant $M(T)$. -/
theorem exists_not_theorem1_L2_rhs_norm {a b T s : ℝ} (hab : a < b) (hT : 0 < T) (hs : 1 < s) :
    have : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
    let L := b - a
    let h1s : 1 ≤ s := by linarith
    ¬ ∃ M > 0, ∀ (u₀ v₀ : PeriodicSobolevReal 2 L s)
      (u : ℝ → PeriodicSobolevReal 2 L s) (uN : ℝ → PeriodicSobolev 2 L 1),
      IsPeriodicPeridynamicSolution T L s h1s 0 1 0 u₀ v₀ u →
      IsProjectedSpectralSemiDiscreteSolution T L 1 0 1 0
        (PeriodicSobolevReal.equivNat 2 L 1
          (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u₀))
        (PeriodicSobolevReal.equivNat 2 L 1
          (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) v₀)) uN →
      evolutionNorm T
        (fun t ↦ PeriodicSobolevReal.equivNat 2 L 1
          (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) (u t)) - uN t) ≤
        M * ((b - a) / (1 : ℕ)) ^ (s - 1) * evolutionNorm T (fun t ↦ (u t).val) := by
  let _ : Fact (0 < b - a) := ⟨sub_pos.2 hab⟩
  dsimp only
  rintro ⟨M, hM, hbound⟩
  have hL : 0 < b - a := sub_pos.2 hab
  have h1s : 1 ≤ s := by linarith
  let B : ℝ := M * ((b - a) / (1 : ℕ)) ^ (s - 1) * (2 * (b - a))
  obtain ⟨k0, hk0⟩ := exists_nat_gt (B / (2 * Real.pi))
  let k : ℕ := max k0 2
  have hk2 : 2 ≤ k := le_max_right _ _
  have hk_gt : B / (2 * Real.pi) < (k : ℝ) :=
    lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left k0 2)
  let kVec : Fin 2 → ℤ := ![(k : ℤ), 0]
  have hkVec_ne_neg : kVec ≠ -kVec := by
    intro h
    have h0 := congrFun h 0
    simp only [kVec, Matrix.cons_val_zero, Pi.neg_apply] at h0
    omega
  have hkVec_notMem : kVec ∉ freqBox 2 1 := by
    rw [mem_freqBox_iff]; push Not; exact ⟨0, fun _ ↦ by simp [kVec]; omega⟩
  let u₀ : PeriodicSobolevReal 2 (b - a) s := singleCosModeReal s kVec
  let u₁₀ : PeriodicSobolev 2 (b - a) 1 :=
    PeriodicSobolevReal.equivNat 2 (b - a) 1
      (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) u₀)
  let u : ℝ → PeriodicSobolevReal 2 (b - a) s := fun _ ↦ u₀
  let uN : ℝ → PeriodicSobolev 2 (b - a) 1 := fun _ ↦ 0
  have hcos_u₀ (n : Fin 2 → ℤ) :
      torusCosCoeff u₀.val n = if n = kVec ∨ n = -kVec then 1 else 0 := by
    dsimp only [u₀, singleCosModeReal, singleCosModeL2]
    exact torusCosCoeff_ofRealFourierCoeffs _ _ _
      (singleCosModeL2_even kVec) (fun _ ↦ (neg_zero (G := ℝ)).symm) _ n
  have hsin_u₀ (n : Fin 2 → ℤ) : torusSinCoeff u₀.val n = 0 := by
    dsimp only [u₀, singleCosModeReal, singleCosModeL2]
    exact torusSinCoeff_ofRealFourierCoeffs _ _ _
      (singleCosModeL2_even kVec) (fun _ ↦ (neg_zero (G := ℝ)).symm) _ n
  have hu10_val : u₁₀.val = u₀.val := by
    dsimp only [u₁₀]; rw [PeriodicSobolevReal.val_equivNat, PeriodicSobolevReal.val_toLower]
  have hu_sol : IsPeriodicPeridynamicSolution T (b - a) s h1s 0 1 0 u₀ 0 u := by
    refine ⟨hT, (memEvolutionC1_iff T _).2 contDiffOn_const, ?_, rfl, ?_, fun t _ ↦ ?_⟩
    · exact (contDiffOn_const : ContDiffOn ℝ 2 (fun _ : ℝ ↦ u₁₀) (Set.Icc 0 T))
    · rw [derivWithin_fun_const]; rfl
    · dsimp only [u]
      rw [iteratedDerivWithin_const, ite_eq_right (by decide), PeriodicSobolev.val_zero,
        ← hu10_val, periodicPeridynamicL2_one_eq (integrable_zero _ _ _)]
      refine eq_of_torusCoeff_eq_periodic hL (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [torusCosCoeff_zero_periodic hL, torusCosCoeff_add_periodic hL,
          torusCosCoeff_linearPeridynamicCLM,
          show (0 : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 (b - a))) t = 0 from rfl,
          torusCosCoeff_zero_periodic hL]
        simp [peridynamicSymbol_def]
      · rw [torusSinCoeff_zero_periodic hL, torusSinCoeff_add_periodic hL,
          torusSinCoeff_linearPeridynamicCLM,
          show (0 : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 (b - a))) t = 0 from rfl,
          torusSinCoeff_zero_periodic hL]
        simp [peridynamicSymbol_def]
  have hproj_u0 : projSNSobolev 1 u₁₀ = 0 := by
    apply PeriodicSobolev.ext
    refine eq_of_torusCoeff_eq_periodic hL (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [val_projSNSobolev, torusCosCoeff_projSNL2, PeriodicSobolev.val_zero,
        torusCosCoeff_zero_periodic hL, hu10_val, hcos_u₀]
      by_cases hn : n ∈ freqBox 2 1
      · have hne1 : n ≠ kVec := fun h ↦ hkVec_notMem (h ▸ hn)
        have hne2 : n ≠ -kVec := fun h ↦ hkVec_notMem (neg_mem_freqBox_iff.1 (h ▸ hn))
        rw [ite_eq_left hn, ite_eq_right (not_or.2 ⟨hne1, hne2⟩)]
      · rw [ite_eq_right hn]
    · rw [val_projSNSobolev, torusSinCoeff_projSNL2, PeriodicSobolev.val_zero,
        torusSinCoeff_zero_periodic hL, hu10_val, hsin_u₀, ite_self]
  have huN_sol : IsProjectedSpectralSemiDiscreteSolution T (b - a) 1 0 1 0 u₁₀
      (PeriodicSobolevReal.equivNat 2 (b - a) 1
        (PeriodicSobolevReal.toLower (by exact_mod_cast h1s) 0)) uN := by
    refine ⟨hT, contDiffOn_const, fun _ _ ↦ ?_, hproj_u0.symm, ?_, fun t _ ↦ ?_⟩
    · rw [memTrigPoly_iff]; intro n _
      change torusCosCoeff (0 : PeriodicSobolev 2 (b - a) 1).val n = 0 ∧
        torusSinCoeff (0 : PeriodicSobolev 2 (b - a) 1).val n = 0
      rw [PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL, torusSinCoeff_zero_periodic hL]
      exact ⟨rfl, rfl⟩
    · rw [derivWithin_fun_const]; simp only [map_zero]; rfl
    · dsimp only [uN]
      rw [iteratedDerivWithin_const, ite_eq_right (by decide), PeriodicSobolev.val_zero]
      have hop0 : periodicPeridynamicOp (b - a) 0 1 ⇑(0 : C(UnitAddTorus (Fin 2), ℝ)) = 0 := by
        ext x; simp [periodicPeridynamicOp_apply]
      have hae0 := (ae_periodicBoxMeasure_iff hL).1 (periodicPeridynamicL2_ae_eq_of_continuous hL
        (fun _ ↦ rfl) (integrable_zero _ _ _) le_rfl (wCont := 0) (Lp.coeFn_zero ℝ 2 _))
      refine eq_of_torusCoeff_eq_periodic hL (fun n ↦ ?_) (fun n ↦ ?_)
      · rw [torusCosCoeff_zero_periodic hL, torusCosCoeff_add_periodic hL, torusCosCoeff_projSNL2,
          torusCosCoeff_projSNL2,
          show (0 : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 (b - a))) t = 0 from rfl,
          torusCosCoeff_zero_periodic hL]
        by_cases hn : n ∈ freqBox 2 1
        · rw [ite_eq_left hn, ite_eq_left hn, torusCosCoeff_congr_ae hae0, hop0, torusCosCoeff_def]
          simp
        · rw [ite_eq_right hn, ite_eq_right hn, add_zero]
      · rw [torusSinCoeff_zero_periodic hL, torusSinCoeff_add_periodic hL, torusSinCoeff_projSNL2,
          torusSinCoeff_projSNL2,
          show (0 : ℝ → Lp ℝ 2 (periodicBoxMeasure 2 (b - a))) t = 0 from rfl,
          torusSinCoeff_zero_periodic hL]
        by_cases hn : n ∈ freqBox 2 1
        · rw [ite_eq_left hn, ite_eq_left hn, torusSinCoeff_congr_ae hae0, hop0, torusSinCoeff_def]
          simp
        · rw [ite_eq_right hn, ite_eq_right hn, add_zero]
  have hmain := hbound u₀ 0 u uN hu_sol huN_sol
  have hL2_norm : ‖u₀.val‖ ≤ 2 * (b - a) := by
    have hsq : ‖u₀.val‖ ^ 2 = 2 * (b - a) ^ 2 := by
      have hhs := hasSum_norm_sq_periodicBoxMeasure hL u₀.val
      rw [← hhs.tsum_eq,
        tsum_eq_sum (s := {kVec, -kVec}) fun n hn ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          rw [hcos_u₀, hsin_u₀, ite_eq_right (not_or.2 hn)]; ring,
        Finset.sum_pair hkVec_ne_neg, hcos_u₀, hsin_u₀, hcos_u₀, hsin_u₀,
        ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl)]
      ring
    nlinarith [norm_nonneg u₀.val, sq_nonneg (b - a)]
  have hrhs_le : evolutionNorm T (fun t ↦ (u t).val) ≤ 2 * (b - a) := by
    refine evolutionNorm_le_of_sq_le hT.le (by positivity) fun t _ ↦ ?_
    have hder0 : derivWithin (fun _ : ℝ ↦ u₀.val) (Set.Icc 0 T) t = 0 :=
      congrFun (derivWithin_fun_const (Set.Icc 0 T) u₀.val) t
    change ‖u₀.val‖ ^ 2 + ‖derivWithin (fun _ : ℝ ↦ u₀.val) (Set.Icc 0 T) t‖ ^ 2 ≤
      (2 * (b - a)) ^ 2
    rw [hder0, norm_zero]
    nlinarith [norm_nonneg u₀.val]
  have hlhs_ge : 2 * Real.pi * (k : ℝ) ≤
      evolutionNorm T (fun t ↦ u₁₀ - uN t) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.2 hT.le
    have hdiff_c1 : MemEvolutionC1 T (fun t ↦ u₁₀ - uN t) :=
      (memEvolutionC1_iff T _).2
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ ↦ u₁₀ - (0 : PeriodicSobolev 2 (b - a) 1)) _)
    have h1 := sqrt_norm_sq_add_derivWithin_sq_le_evolutionNorm hT hdiff_c1 h0_mem
    have h2 : ‖u₁₀ - uN 0‖ ≤
        Real.sqrt (‖u₁₀ - uN 0‖ ^ 2 +
          ‖derivWithin (fun t ↦ u₁₀ - uN t) (Set.Icc 0 T) 0‖ ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h3 : 2 * Real.pi * (k : ℝ) ≤ ‖u₁₀‖ := by
      have hsq_ge : (2 * Real.pi * (k : ℝ)) ^ 2 ≤ ‖u₁₀‖ ^ 2 := by
        rw [PeriodicSobolev.norm_sq_eq_tsum]
        have hterm := ((memPeriodicSobolev_iff (b - a) 1 _).1 u₁₀.mem).le_tsum kVec
          fun j _ ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos (b - a) 1 j).le (by positivity)
        rw [hu10_val, hcos_u₀, hsin_u₀, ite_eq_left (Or.inl rfl)] at hterm
        have hfreq : (2 * Real.pi * (k : ℝ) / (b - a)) ^ 2 ≤
            (1 + periodicFreqSq (b - a) kVec) ^ 1 := by
          rw [pow_one, periodicFreqSq_def, Fin.sum_univ_two]
          simp only [kVec, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, mul_zero,
            zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          exact le_add_of_nonneg_left zero_le_one
        have hmul := mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_right hfreq (by positivity)) hterm)
          (sq_nonneg (b - a))
        rw [hu10_val]
        calc (2 * Real.pi * (k : ℝ)) ^ 2
            = (b - a) ^ 2 * ((2 * Real.pi * (k : ℝ) / (b - a)) ^ 2 * (1 ^ 2 + 0 ^ 2)) := by
              field_simp [hL.ne']; ring
          _ ≤ _ := hmul
      nlinarith [norm_nonneg u₁₀, Real.pi_pos]
    calc 2 * Real.pi * (k : ℝ) ≤ ‖u₁₀‖ := h3
      _ = ‖u₁₀ - uN 0‖ := by simp [uN]
      _ ≤ _ := h2.trans h1
  have hrhs_le_B : M * ((b - a) / (1 : ℕ)) ^ (s - 1) * evolutionNorm T (fun t ↦ (u t).val) ≤ B :=
    mul_le_mul_of_nonneg_left hrhs_le
      (mul_nonneg hM.le (Real.rpow_nonneg (by positivity) _))
  have hpi : B < 2 * Real.pi * (k : ℝ) := by
    have h := (div_lt_iff₀' (by positivity : 0 < 2 * Real.pi)).1 hk_gt
    linarith
  linarith

end NormDiscrepancyAndProjection


end Papers.arxiv_2102_06485
