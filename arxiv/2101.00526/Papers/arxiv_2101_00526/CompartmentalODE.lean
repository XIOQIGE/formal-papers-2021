module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rodriguez Lucatero, "Analysis of
   some Epidemic Models in complex networks and some ideas about isolation strategies",
   arXiv:2101.00526 (v1), https://arxiv.org/abs/2101.00526. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Classical SIR and SIS Compartmental ODE Models

This module formalizes under standard Lean axioms the continuous-time compartmental
epidemiological initial-value models formulated on $[0, \infty)$ in Carlos Rodriguez Lucatero,
*Analysis of some Epidemic Models in complex networks and some ideas about isolation strategies*
(`arXiv:2101.00526v1`):

1. **Exponential infectious waiting law**: survival fraction $P(t) = e^{-\gamma t}$, derivative
   $-\gamma e^{-\gamma t}$, monotonicity, memoryless law, decay as $t \to +\infty$, integrability
   on $(0, \infty)$, and mean waiting time $\int_0^\infty e^{-\gamma t}\,dt = 1 / \gamma$.
2. **Classical epidemic SIR model and normalized fraction form on $[0, \infty)$**: population
   conservation $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ for $t \ge 0$, equivalence with the
   normalized $(s, i)$ fraction ODEs when $N > 0$ and $S(0) + I(0) + R(0) = N$, monotonicity of $S$
   and $R$, forward and interior outbreak/acme derivative thresholds
   $\frac{dI}{dt} > 0 \iff 1 < (\beta / \gamma)(S / N)$, and the Kermack–McKendrick first integral
   $i(t) + s(t) - (\gamma / \beta)\log s(t)$ for $\beta > 0$ and $s(t) > 0$.
3. **Endemic SIR model with vital dynamics and normalized form on $[0, \infty)$**: reduction to the
   epidemic SIR model at $\mu = 0$, exact relaxation
   $S(t) + I(t) + R(t) - N = (S(0) + I(0) + R(0) - N)e^{-\mu t}$ and convergence to $N$ for
   $\mu > 0$, equivalence with the normalized $(s, i)$ endemic system, explicit disease-free
   trajectories valid for all initial data (including boundary $S_0 = 0$), and characterization of
   constant disease-free and endemic equilibria.
4. **Classical epidemic SIS model, closed-form logistic trajectories, and subcritical extinction**:
   population conservation $S(t) + I(t) = S(0) + I(0)$ on $[0, \infty)$, equilibrium
   characterization and the $(1 / 10, 1 / 10)$ stationary point at $(\beta, \gamma, N) =
   (1, 1 / 10, 1)$, closed-form supercritical logistic trajectories for every $I_0 > 0$ (both
   increasing below-equilibrium $0 < I_0 < (1 - \gamma / \beta) N$ and decreasing-$I(t)$,
   increasing-$S(t)$ above-equilibrium $(1 - \gamma / \beta) N < I_0 \le N$) converging to
   $((\gamma / \beta) N, (1 - \gamma / \beta) N)$, subcritical exponential extinction for
   $0 \le \beta < \gamma$, and explicit non-constant subcritical trajectories for all
   $0 \le \beta < \gamma$ and $0 < I_0 \le N$.

## Main declarations

- `Papers.arxiv_2101_00526.infectiousSurvival`, `hasDerivAt_infectiousSurvival`,
  `antitone_infectiousSurvival`, `tendsto_infectiousSurvival_atTop`,
  `integrableOn_Ioi_infectiousSurvival`, `integral_Ioi_infectiousSurvival`.
- `Papers.arxiv_2101_00526.IsSIREpidemicSolution`, `IsNormalizedSIREpidemicSolution`,
  `sir_epidemic_conservation`, `sir_epidemic_sum_eq`, `isSIREpidemicSolution_iff_normalized`,
  `sir_epidemic_antitoneOn_S`, `sir_epidemic_monotoneOn_R`,
  `sir_epidemic_derivWithin_I_pos_iff`, `sir_epidemic_derivWithin_I_eq_zero_iff`,
  `sir_epidemic_deriv_I_pos_iff`, `sir_epidemic_deriv_I_eq_zero_iff`,
  `sir_epidemic_first_integral`.
- `Papers.arxiv_2101_00526.IsSIREndemicSolution`, `IsNormalizedSIREndemicSolution`,
  `isSIREndemicSolution_zero_iff`, `sir_endemic_population_relaxation`,
  `sir_endemic_tendsto_sum_atTop`, `isSIREndemicSolution_iff_normalized`,
  `sir_endemic_disease_free_trajectory`, `sir_endemic_disease_free_trajectory_nonneg`,
  `sir_endemic_disease_free_equilibrium`, `isNormalizedSIREndemicSolution_pos_equilibrium_iff`,
  `exists_sir_endemic_pos_equilibrium_iff`.
- `Papers.arxiv_2101_00526.IsSISEpidemicSolution`, `sis_epidemic_conservation`,
  `sis_epidemic_equilibrium_one_tenth`, `sisLogisticI`, `sisLogisticS`,
  `sisLogisticDenom_pos`, `sisLogisticDenom_pos_of_nonneg`, `isSISEpidemicSolution_sisLogistic`,
  `sisLogisticS_nonneg`, `strictMonoOn_sisLogisticI`, `strictAntiOn_sisLogisticI`,
  `strictMonoOn_sisLogisticS`, `tendsto_sisLogisticI_atTop`, `tendsto_sisLogisticS_atTop`,
  `sis_epidemic_subcritical_bound`, `sis_epidemic_subcritical_tendsto_zero`,
  `sis_epidemic_subcritical_extinction_of_sum_eq`, `isSISEpidemicSolution_sisLogistic_subcritical`.

## Source correspondence

- `SpreadIsolCRL.tex`, Section , Subsection
   (lines 122–220):
  - Exponential infective survival law $P(t) = e^{-\gamma t}$ and mean waiting time $1 / \gamma$
    (lines 130–131): `infectiousSurvival`, `hasDerivAt_infectiousSurvival`,
    `integral_Ioi_infectiousSurvival`.
  - Classical epidemic SIR model, Equation , and normalized system, Equation
     (lines 138–156, 196): `IsSIREpidemicSolution`,
    `IsNormalizedSIREpidemicSolution`, `sir_epidemic_conservation`,
    `isSIREpidemicSolution_iff_normalized`, `sir_epidemic_antitoneOn_S`,
    `sir_epidemic_monotoneOn_R`, `sir_epidemic_derivWithin_I_pos_iff`,
    `sir_epidemic_deriv_I_pos_iff`, `sir_epidemic_first_integral`.
  - Endemic SIR model with vital dynamics, Equation , and normalized system,
    Equation  (lines 160–180): `IsSIREndemicSolution`,
    `IsNormalizedSIREndemicSolution`, `sir_endemic_population_relaxation`,
    `isSIREndemicSolution_iff_normalized`, `sir_endemic_disease_free_trajectory`,
    `isNormalizedSIREndemicSolution_pos_equilibrium_iff`.
  - Classical epidemic SIS model, Equation , and Figure
     simulation discussion (lines 200–220): `IsSISEpidemicSolution`,
    `sis_epidemic_conservation`, `sis_epidemic_equilibrium_one_tenth`, `sisLogisticI`,
    `sisLogisticS`, `isSISEpidemicSolution_sisLogistic`, `strictAntiOn_sisLogisticI`,
    `strictMonoOn_sisLogisticS`, `sis_epidemic_subcritical_extinction_of_sum_eq`,
    `isSISEpidemicSolution_sisLogistic_subcritical`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2101_00526

private lemma monotoneOn_Ici_of_hasDerivWithinAt_nonneg {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici (0 : ℝ)) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Set.Ici (0 : ℝ)) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    (fun s hs ↦ (hf s hs).continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hf' s (interior_subset hs))

private lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Set.Ici (0 : ℝ)) t)
    (hf' : ∀ t : ℝ, 0 ≤ t → f' t ≤ 0) :
    AntitoneOn f (Set.Ici (0 : ℝ)) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs ↦ (hf s hs).continuousWithinAt)
    (fun s hs ↦ (hf s (interior_subset hs)).mono interior_subset)
    (fun s hs ↦ hf' s (interior_subset hs))

private lemma eq_apply_zero_of_hasDerivWithinAt_Ici_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f 0 (Set.Ici (0 : ℝ)) t)
    {t : ℝ} (ht : 0 ≤ t) : f t = f 0 :=
  le_antisymm
    (antitoneOn_Ici_of_hasDerivWithinAt_nonpos hf (fun _ _ ↦ le_rfl)
      (le_rfl : (0 : ℝ) ≤ 0) ht ht)
    (monotoneOn_Ici_of_hasDerivWithinAt_nonneg hf (fun _ _ ↦ le_rfl)
      (le_rfl : (0 : ℝ) ≤ 0) ht ht)

private lemma hasDerivWithinAt_Ici_const_iff {t : ℝ} (ht : 0 ≤ t) (c d : ℝ) :
    HasDerivWithinAt (fun _ : ℝ ↦ c) d (Set.Ici (0 : ℝ)) t ↔ d = 0 :=
  ⟨fun h ↦ (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h ((hasDerivAt_const t c).hasDerivWithinAt),
    fun hd ↦ hd ▸ (hasDerivAt_const t c).hasDerivWithinAt⟩

private lemma hasDerivAt_exp_const_mul (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (a * s)) (a * Real.exp (a * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * s) a t := by
    simpa using (hasDerivAt_id t).const_mul a
  convert hlin.exp using 1
  ring

/-! ### 1. Exponential Infectious Waiting Law -/

/-- Survival fraction $P(t) = e^{-\gamma t}$ of individuals remaining in the infective compartment
$t$ time units after infection at recovery rate $\gamma$. -/
noncomputable def infectiousSurvival (γ t : ℝ) : ℝ := Real.exp (-γ * t)

/-- Definitional unfolding of `infectiousSurvival`. -/
theorem infectiousSurvival_def (γ t : ℝ) : infectiousSurvival γ t = Real.exp (-γ * t) := rfl

@[simp, grind =]
theorem infectiousSurvival_zero (γ : ℝ) : infectiousSurvival γ 0 = 1 := by
  simp [infectiousSurvival]

/-- The infective survival fraction $e^{-\gamma t}$ is strictly positive for all $\gamma, t$. -/
theorem infectiousSurvival_pos (γ t : ℝ) : 0 < infectiousSurvival γ t :=
  Real.exp_pos (-γ * t)

/-- Memoryless law $P(t_1 + t_2) = P(t_1) P(t_2)$ for the exponential infective waiting time. -/
theorem infectiousSurvival_add (γ t₁ t₂ : ℝ) :
    infectiousSurvival γ (t₁ + t₂) = infectiousSurvival γ t₁ * infectiousSurvival γ t₂ := by
  rw [infectiousSurvival, infectiousSurvival, infectiousSurvival, ← Real.exp_add]
  ring_nf

/-- Derivative $\frac{d}{dt} e^{-\gamma t} = -\gamma e^{-\gamma t}$ of the infective survival
function, matching the compartmental exit transfer rate $\gamma I$. -/
theorem hasDerivAt_infectiousSurvival (γ t : ℝ) :
    HasDerivAt (infectiousSurvival γ) (-γ * infectiousSurvival γ t) t :=
  hasDerivAt_exp_const_mul (-γ) t

/-- For $\gamma \ge 0$, the infective survival fraction is nonincreasing in time. -/
theorem antitone_infectiousSurvival {γ : ℝ} (hγ : 0 ≤ γ) :
    Antitone (infectiousSurvival γ) := fun _ _ ht ↦
  Real.exp_le_exp.mpr (by nlinarith)

/-- For $\gamma > 0$, the infective survival fraction is strictly decreasing in time. -/
theorem strictAnti_infectiousSurvival {γ : ℝ} (hγ : 0 < γ) :
    StrictAnti (infectiousSurvival γ) := fun _ _ ht ↦
  Real.exp_lt_exp.mpr (by nlinarith)

/-- For $\gamma > 0$, the infective survival fraction decays to $0$ as $t \to +\infty$. -/
theorem tendsto_infectiousSurvival_atTop {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (infectiousSurvival γ) Filter.atTop (nhds 0) := by
  have hpos : Filter.Tendsto (fun t : ℝ ↦ γ * t) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hγ Filter.tendsto_id
  have hlin : Filter.Tendsto (fun t : ℝ ↦ -γ * t) Filter.atTop Filter.atBot := by
    convert Filter.tendsto_neg_atTop_atBot.comp hpos using 1
    ext t
    dsimp only [Function.comp_apply]
    ring
  exact Real.tendsto_exp_atBot.comp hlin

/-- For $\gamma > 0$, the infective survival function is integrable over $(0, \infty)$. -/
theorem integrableOn_Ioi_infectiousSurvival {γ : ℝ} (hγ : 0 < γ) :
    MeasureTheory.IntegrableOn (infectiousSurvival γ) (Set.Ioi (0 : ℝ)) :=
  integrableOn_exp_mul_Ioi (a := -γ) (by linarith) 0

/-- For $\gamma > 0$, the mean waiting time in the infective compartment is
$\int_0^\infty e^{-\gamma t}\,dt = 1 / \gamma$. -/
theorem integral_Ioi_infectiousSurvival {γ : ℝ} (hγ : 0 < γ) :
    (∫ t in Set.Ioi (0 : ℝ), infectiousSurvival γ t) = 1 / γ := by
  have h := integral_exp_mul_Ioi (a := -γ) (by linarith) 0
  simp only [infectiousSurvival_def, mul_zero, Real.exp_zero] at h ⊢
  rw [h, neg_div_neg_eq]

/-! ### 2. Classical Epidemic SIR ODE and Normalized Form -/

/-- Predicate stating that $(S, I, R)$ solves the classical epidemic SIR compartmental ODE system
with contact rate $\beta$, recovery rate $\gamma$, and population scale $N$ on the forward-time ray
$[0, \infty)$. -/
def IsSIREpidemicSolution (β γ N : ℝ) (S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt S (-β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt R (γ * I t) (Set.Ici (0 : ℝ)) t

/-- Definitional unfolding of `IsSIREpidemicSolution`. -/
theorem isSIREpidemicSolution_def (β γ N : ℝ) (S I R : ℝ → ℝ) :
    IsSIREpidemicSolution β γ N S I R = ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (-β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt R (γ * I t) (Set.Ici (0 : ℝ)) t := rfl

@[simp, grind =]
theorem isSIREpidemicSolution_iff {β γ N : ℝ} {S I R : ℝ → ℝ} :
    IsSIREpidemicSolution β γ N S I R ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (-β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt R (γ * I t) (Set.Ici (0 : ℝ)) t := Iff.rfl

/-- Predicate stating that $(s, i)$ solves the normalized classical epidemic SIR ODE system for the
susceptible and infected population fractions on $[0, \infty)$. -/
def IsNormalizedSIREpidemicSolution (β γ : ℝ) (s i : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt s (-β * (i t * s t)) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt i (β * (i t * s t) - γ * i t) (Set.Ici (0 : ℝ)) t

/-- Definitional unfolding of `IsNormalizedSIREpidemicSolution`. -/
theorem isNormalizedSIREpidemicSolution_def (β γ : ℝ) (s i : ℝ → ℝ) :
    IsNormalizedSIREpidemicSolution β γ s i = ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt s (-β * (i t * s t)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt i (β * (i t * s t) - γ * i t) (Set.Ici (0 : ℝ)) t := rfl

@[simp, grind =]
theorem isNormalizedSIREpidemicSolution_iff {β γ : ℝ} {s i : ℝ → ℝ} :
    IsNormalizedSIREpidemicSolution β γ s i ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt s (-β * (i t * s t)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt i (β * (i t * s t) - γ * i t) (Set.Ici (0 : ℝ)) t := Iff.rfl

/-- Total population conservation along any forward-time solution of the classical epidemic SIR ODE:
$S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ for all $t \ge 0$. -/
theorem sir_epidemic_conservation {β γ N : ℝ} {S I R : ℝ → ℝ}
    (hSIR : IsSIREpidemicSolution β γ N S I R) {t : ℝ} (ht : 0 ≤ t) :
    S t + I t + R t = S 0 + I 0 + R 0 := by
  refine eq_apply_zero_of_hasDerivWithinAt_Ici_zero
    (f := fun u ↦ S u + I u + R u) (fun u hu ↦ ?_) ht
  obtain ⟨hS, hI, hR⟩ := hSIR u hu
  convert (hS.add hI).add hR using 1
  ring

/-- When $S(0) + I(0) + R(0) = N$, any forward-time solution of the classical epidemic SIR ODE
satisfies $S(t) + I(t) + R(t) = N$ for all $t \ge 0$. -/
theorem sir_epidemic_sum_eq {β γ N : ℝ} {S I R : ℝ → ℝ}
    (hSIR : IsSIREpidemicSolution β γ N S I R) (hN : S 0 + I 0 + R 0 = N)
    {t : ℝ} (ht : 0 ≤ t) :
    S t + I t + R t = N :=
  (sir_epidemic_conservation hSIR ht).trans hN

/-- Dividing a classical epidemic SIR solution with initial total population $N > 0$ by $N$ yields
a solution of the normalized $(s, i)$ fraction ODEs with $R(t) / N = 1 - s(t) - i(t)$ on
$[0, \infty)$. -/
theorem isNormalizedSIREpidemicSolution_of_epidemic {β γ N : ℝ} {S I R : ℝ → ℝ}
    (hN : 0 < N) (hSIR : IsSIREpidemicSolution β γ N S I R) (hsum : S 0 + I 0 + R 0 = N) :
    IsNormalizedSIREpidemicSolution β γ (fun t ↦ S t / N) (fun t ↦ I t / N) ∧
      ∀ t : ℝ, 0 ≤ t → R t / N = 1 - S t / N - I t / N := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hS, hI, _⟩ := hSIR t ht
    refine ⟨?_, ?_⟩
    · convert hS.div_const N using 1; field_simp
    · convert hI.div_const N using 1; field_simp
  · have htot := sir_epidemic_sum_eq hSIR hsum ht
    field_simp; linarith

/-- Rescaling any normalized epidemic SIR solution $(s, i)$ by $N > 0$ with
$R(t) = N (1 - s(t) - i(t))$ yields a forward-time solution of the classical epidemic SIR ODE with
total population $N$. -/
theorem isSIREpidemicSolution_of_normalized {β γ N : ℝ} {s i : ℝ → ℝ}
    (hN : 0 < N) (hnorm : IsNormalizedSIREpidemicSolution β γ s i) :
    IsSIREpidemicSolution β γ N
        (fun t ↦ N * s t) (fun t ↦ N * i t) (fun t ↦ N * (1 - s t - i t)) ∧
      ∀ t : ℝ, 0 ≤ t → N * s t + N * i t + N * (1 - s t - i t) = N := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun t ht ↦ ?_, fun _ _ ↦ by ring⟩
  obtain ⟨hs, hi⟩ := hnorm t ht
  refine ⟨?_, ?_, ?_⟩
  · convert hs.const_mul N using 1; field_simp
  · convert hi.const_mul N using 1; field_simp
  · have h1 : HasDerivWithinAt (fun u ↦ 1 - s u - i u) (γ * i t) (Set.Ici (0 : ℝ)) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).sub hs).sub hi using 1; ring
    convert h1.const_mul N using 1; ring

/-- Exact equivalence between the classical epidemic SIR ODE on $[0, \infty)$ with initial total
population $N > 0$ and the normalized fraction SIR system coupled with
$R(t) / N = 1 - S(t) / N - I(t) / N$ for all $t \ge 0$. -/
theorem isSIREpidemicSolution_iff_normalized {β γ N : ℝ} {S I R : ℝ → ℝ} (hN : 0 < N) :
    (IsSIREpidemicSolution β γ N S I R ∧ S 0 + I 0 + R 0 = N) ↔
      (IsNormalizedSIREpidemicSolution β γ (fun t ↦ S t / N) (fun t ↦ I t / N) ∧
        ∀ t : ℝ, 0 ≤ t → R t / N = 1 - S t / N - I t / N) := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun ⟨hSIR, hsum⟩ ↦ isNormalizedSIREpidemicSolution_of_epidemic hN hSIR hsum, ?_⟩
  rintro ⟨hnorm, hR⟩
  have hscaled := (isSIREpidemicSolution_of_normalized hN hnorm).1
  have hS_eq : (fun t ↦ N * (S t / N)) = S := funext fun t ↦ mul_div_cancel₀ (S t) hN_ne
  have hI_eq : (fun t ↦ N * (I t / N)) = I := funext fun t ↦ mul_div_cancel₀ (I t) hN_ne
  rw [hS_eq, hI_eq] at hscaled
  refine ⟨fun t ht ↦ ?_, by have h0 := hR 0 le_rfl; field_simp at h0; linarith⟩
  obtain ⟨hS, hI, hR_sc⟩ := hscaled t ht
  refine ⟨hS, hI, hR_sc.congr_of_mem (fun u hu ↦ ?_) ht⟩
  rw [← hR u hu, mul_div_cancel₀ (R u) hN_ne]

/-- Along any nonnegative classical epidemic SIR trajectory on $[0, \infty)$ with $\beta \ge 0$ and
$N > 0$, the susceptible population $S$ is nonincreasing on $[0, \infty)$. -/
theorem sir_epidemic_antitoneOn_S {β γ N : ℝ} {S I R : ℝ → ℝ}
    (hβ : 0 ≤ β) (hN : 0 < N)
    (hS : ∀ t : ℝ, 0 ≤ t → 0 ≤ S t) (hI : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    AntitoneOn S (Set.Ici (0 : ℝ)) := by
  refine antitoneOn_Ici_of_hasDerivWithinAt_nonpos (fun t ht ↦ (hSIR t ht).1) (fun t ht ↦ ?_)
  have hprod : 0 ≤ β * (I t * S t / N) :=
    mul_nonneg hβ (div_nonneg (mul_nonneg (hI t ht) (hS t ht)) hN.le)
  linarith

/-- Along any classical epidemic SIR trajectory on $[0, \infty)$ with $\gamma \ge 0$ and
$I(t) \ge 0$ for $t \ge 0$, the recovered population $R$ is nondecreasing on $[0, \infty)$. -/
theorem sir_epidemic_monotoneOn_R {β γ N : ℝ} {S I R : ℝ → ℝ}
    (hγ : 0 ≤ γ) (hI : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    MonotoneOn R (Set.Ici (0 : ℝ)) :=
  monotoneOn_Ici_of_hasDerivWithinAt_nonneg (fun t ht ↦ (hSIR t ht).2.2)
    (fun t ht ↦ mul_nonneg hγ (hI t ht))

/-- Forward-time outbreak threshold criterion for the classical epidemic SIR model: for $t \ge 0$,
$N > 0$, $\gamma > 0$, and $I(t) > 0$, the forward derivative of $I$ within $[0, \infty)$ is
strictly positive if and only if the effective replacement number $(\beta / \gamma)(S(t) / N)$
exceeds $1$. -/
theorem sir_epidemic_derivWithin_I_pos_iff {β γ N : ℝ} {S I R : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hN : 0 < N) (hγ : 0 < γ) (hIt : 0 < I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    0 < derivWithin I (Set.Ici (0 : ℝ)) t ↔ 1 < (β / γ) * (S t / N) := by
  rw [(hSIR t ht).2.1.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hfac : β * (I t * S t / N) - γ * I t = (γ * I t) * ((β / γ) * (S t / N) - 1) := by
    field_simp
  rw [hfac, mul_pos_iff_of_pos_left (mul_pos hγ hIt), sub_pos]

/-- Forward-time epidemic acme (peak) criterion for the classical epidemic SIR model: for $t \ge 0$,
$N > 0$, $\gamma > 0$, and $I(t) > 0$, the forward derivative of $I$ within $[0, \infty)$ vanishes
if and only if $(\beta / \gamma)(S(t) / N) = 1$. -/
theorem sir_epidemic_derivWithin_I_eq_zero_iff {β γ N : ℝ} {S I R : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hN : 0 < N) (hγ : 0 < γ) (hIt : 0 < I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    derivWithin I (Set.Ici (0 : ℝ)) t = 0 ↔ (β / γ) * (S t / N) = 1 := by
  rw [(hSIR t ht).2.1.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hN_ne : N ≠ 0 := hN.ne'
  have hfac : β * (I t * S t / N) - γ * I t = (γ * I t) * ((β / γ) * (S t / N) - 1) := by
    field_simp
  rw [hfac, mul_eq_zero, or_iff_right (mul_pos hγ hIt).ne', sub_eq_zero]

/-- Interior outbreak threshold criterion for the classical epidemic SIR model: for $t > 0$,
$N > 0$, $\gamma > 0$, and $I(t) > 0$, the two-sided derivative $\frac{dI}{dt}(t)$ is strictly
positive if and only if $(\beta / \gamma)(S(t) / N) > 1$. -/
theorem sir_epidemic_deriv_I_pos_iff {β γ N : ℝ} {S I R : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hN : 0 < N) (hγ : 0 < γ) (hIt : 0 < I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    0 < deriv I t ↔ 1 < (β / γ) * (S t / N) := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact sir_epidemic_derivWithin_I_pos_iff ht.le hN hγ hIt hSIR

/-- Interior epidemic acme (peak) criterion for the classical epidemic SIR model: for $t > 0$,
$N > 0$, $\gamma > 0$, and $I(t) > 0$, the two-sided derivative $\frac{dI}{dt}(t)$ vanishes if and
only if $(\beta / \gamma)(S(t) / N) = 1$. -/
theorem sir_epidemic_deriv_I_eq_zero_iff {β γ N : ℝ} {S I R : ℝ → ℝ} {t : ℝ}
    (ht : 0 < t) (hN : 0 < N) (hγ : 0 < γ) (hIt : 0 < I t)
    (hSIR : IsSIREpidemicSolution β γ N S I R) :
    deriv I t = 0 ↔ (β / γ) * (S t / N) = 1 := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact sir_epidemic_derivWithin_I_eq_zero_iff ht.le hN hγ hIt hSIR

/-- Kermack–McKendrick conserved quantity along any forward-time solution of the normalized epidemic
SIR system with $\beta > 0$ and strictly positive susceptible fraction $s(t) > 0$ on $[0, \infty)$:
$i(t) + s(t) - (\gamma / \beta) \log s(t) = i(0) + s(0) - (\gamma / \beta) \log s(0)$ for all
$t \ge 0$. -/
theorem sir_epidemic_first_integral {β γ : ℝ} {s i : ℝ → ℝ}
    (hβ : 0 < β) (hs : ∀ t : ℝ, 0 ≤ t → 0 < s t)
    (hSIR : IsNormalizedSIREpidemicSolution β γ s i) {t : ℝ} (ht : 0 ≤ t) :
    i t + s t - (γ / β) * Real.log (s t) = i 0 + s 0 - (γ / β) * Real.log (s 0) := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  refine eq_apply_zero_of_hasDerivWithinAt_Ici_zero
    (f := fun u ↦ i u + s u - (γ / β) * Real.log (s u)) (fun u hu ↦ ?_) ht
  obtain ⟨hsu, hiu⟩ := hSIR u hu
  have hsu_ne : s u ≠ 0 := (hs u hu).ne'
  have hlog : HasDerivWithinAt (fun v ↦ (γ / β) * Real.log (s v))
      ((γ / β) * (-β * (i u * s u) / s u)) (Set.Ici (0 : ℝ)) u :=
    (hsu.log hsu_ne).const_mul (γ / β)
  convert (hiu.add hsu).sub hlog using 1
  field_simp
  ring

/-! ### 3. Endemic SIR ODE with Vital Dynamics and Normalized Form -/

/-- Predicate stating that $(S, I, R)$ solves the endemic SIR compartmental ODE system with contact
rate $\beta$, recovery rate $\gamma$, equal birth/death rate $\mu$, and population scale $N$ on
$[0, \infty)$. -/
def IsSIREndemicSolution (β γ μ N : ℝ) (S I R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt S (μ * N - μ * S t - β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt I (β * (I t * S t / N) - γ * I t - μ * I t) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt R (γ * I t - μ * R t) (Set.Ici (0 : ℝ)) t

/-- Definitional unfolding of `IsSIREndemicSolution`. -/
theorem isSIREndemicSolution_def (β γ μ N : ℝ) (S I R : ℝ → ℝ) :
    IsSIREndemicSolution β γ μ N S I R = ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (μ * N - μ * S t - β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t - μ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt R (γ * I t - μ * R t) (Set.Ici (0 : ℝ)) t := rfl

@[simp, grind =]
theorem isSIREndemicSolution_iff {β γ μ N : ℝ} {S I R : ℝ → ℝ} :
    IsSIREndemicSolution β γ μ N S I R ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (μ * N - μ * S t - β * (I t * S t / N)) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t - μ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt R (γ * I t - μ * R t) (Set.Ici (0 : ℝ)) t := Iff.rfl

/-- Predicate stating that $(s, i)$ solves the normalized endemic SIR ODE system with vital-dynamics
rate $\mu$ on $[0, \infty)$. -/
def IsNormalizedSIREndemicSolution (β γ μ : ℝ) (s i : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt s (-β * (i t * s t) + μ - μ * s t) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt i (β * (i t * s t) - (γ + μ) * i t) (Set.Ici (0 : ℝ)) t

/-- Definitional unfolding of `IsNormalizedSIREndemicSolution`. -/
theorem isNormalizedSIREndemicSolution_def (β γ μ : ℝ) (s i : ℝ → ℝ) :
    IsNormalizedSIREndemicSolution β γ μ s i = ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt s (-β * (i t * s t) + μ - μ * s t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt i (β * (i t * s t) - (γ + μ) * i t) (Set.Ici (0 : ℝ)) t := rfl

@[simp, grind =]
theorem isNormalizedSIREndemicSolution_iff {β γ μ : ℝ} {s i : ℝ → ℝ} :
    IsNormalizedSIREndemicSolution β γ μ s i ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt s (-β * (i t * s t) + μ - μ * s t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt i (β * (i t * s t) - (γ + μ) * i t) (Set.Ici (0 : ℝ)) t := Iff.rfl

/-- At zero birth/death rate $\mu = 0$, the endemic SIR ODE reduces identically to the classical
epidemic SIR ODE. -/
theorem isSIREndemicSolution_zero_iff {β γ N : ℝ} {S I R : ℝ → ℝ} :
    IsSIREndemicSolution β γ 0 N S I R ↔ IsSIREpidemicSolution β γ N S I R := by
  simp only [isSIREndemicSolution_iff, isSIREpidemicSolution_iff,
    zero_mul, sub_zero, zero_sub, neg_mul]

/-- At zero birth/death rate $\mu = 0$, the normalized endemic SIR ODE reduces identically to the
normalized epidemic SIR ODE. -/
theorem isNormalizedSIREndemicSolution_zero_iff {β γ : ℝ} {s i : ℝ → ℝ} :
    IsNormalizedSIREndemicSolution β γ 0 s i ↔ IsNormalizedSIREpidemicSolution β γ s i := by
  simp only [isNormalizedSIREndemicSolution_iff, isNormalizedSIREpidemicSolution_iff,
    add_zero, zero_mul, sub_zero]

/-- Exact relaxation of total population toward $N$ along any forward-time solution of the endemic
SIR ODE: $S(t) + I(t) + R(t) - N = (S(0) + I(0) + R(0) - N) e^{-\mu t}$ for all $t \ge 0$. -/
theorem sir_endemic_population_relaxation {β γ μ N : ℝ} {S I R : ℝ → ℝ}
    (hSIR : IsSIREndemicSolution β γ μ N S I R) {t : ℝ} (ht : 0 ≤ t) :
    S t + I t + R t - N = (S 0 + I 0 + R 0 - N) * Real.exp (-μ * t) := by
  have hconst : (S t + I t + R t - N) * Real.exp (μ * t) =
      (S 0 + I 0 + R 0 - N) * Real.exp (μ * 0) := by
    refine eq_apply_zero_of_hasDerivWithinAt_Ici_zero
      (f := fun u ↦ (S u + I u + R u - N) * Real.exp (μ * u)) (fun u hu ↦ ?_) ht
    obtain ⟨hS, hI, hR⟩ := hSIR u hu
    have hD : HasDerivWithinAt (fun v ↦ S v + I v + R v - N)
        (-μ * (S u + I u + R u - N)) (Set.Ici (0 : ℝ)) u := by
      convert ((hS.add hI).add hR).sub ((hasDerivAt_const u N).hasDerivWithinAt) using 1
      ring
    convert hD.mul (hasDerivAt_exp_const_mul μ u).hasDerivWithinAt using 1
    ring
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  have hexp0 : μ * t + -μ * t = 0 := by ring
  calc
    S t + I t + R t - N
        = ((S t + I t + R t - N) * Real.exp (μ * t)) * Real.exp (-μ * t) := by
          rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
    _ = (S 0 + I 0 + R 0 - N) * Real.exp (-μ * t) := by rw [hconst]

/-- Forward-time invariance of the total population hyperplane $S + I + R = N$ under the endemic SIR
ODE. -/
theorem sir_endemic_sum_eq {β γ μ N : ℝ} {S I R : ℝ → ℝ}
    (hSIR : IsSIREndemicSolution β γ μ N S I R) (hsum : S 0 + I 0 + R 0 = N)
    {t : ℝ} (ht : 0 ≤ t) :
    S t + I t + R t = N := by
  have h := sir_endemic_population_relaxation hSIR ht
  rw [hsum, sub_self, zero_mul] at h
  linarith

/-- For $\mu > 0$, the total population $S(t) + I(t) + R(t)$ of any forward-time endemic SIR
solution converges to $N$ as $t \to +\infty$. -/
theorem sir_endemic_tendsto_sum_atTop {β γ μ N : ℝ} {S I R : ℝ → ℝ}
    (hμ : 0 < μ) (hSIR : IsSIREndemicSolution β γ μ N S I R) :
    Filter.Tendsto (fun t ↦ S t + I t + R t) Filter.atTop (nhds N) := by
  have hlim : Filter.Tendsto
      (fun t ↦ N + (S 0 + I 0 + R 0 - N) * infectiousSurvival μ t) Filter.atTop (nhds N) := by
    simpa using
      ((tendsto_infectiousSurvival_atTop hμ).const_mul (S 0 + I 0 + R 0 - N)).const_add N
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have h := sir_endemic_population_relaxation hSIR ht
  rw [infectiousSurvival_def]
  linarith

/-- Dividing an endemic SIR solution with initial total population $N > 0$ by $N$ yields a solution
of the normalized endemic SIR fraction system with $R(t) / N = 1 - s(t) - i(t)$ on
$[0, \infty)$. -/
theorem isNormalizedSIREndemicSolution_of_endemic {β γ μ N : ℝ} {S I R : ℝ → ℝ}
    (hN : 0 < N) (hSIR : IsSIREndemicSolution β γ μ N S I R) (hsum : S 0 + I 0 + R 0 = N) :
    IsNormalizedSIREndemicSolution β γ μ (fun t ↦ S t / N) (fun t ↦ I t / N) ∧
      ∀ t : ℝ, 0 ≤ t → R t / N = 1 - S t / N - I t / N := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hS, hI, _⟩ := hSIR t ht
    refine ⟨?_, ?_⟩
    · convert hS.div_const N using 1; field_simp; ring
    · convert hI.div_const N using 1; field_simp; ring
  · have htot := sir_endemic_sum_eq hSIR hsum ht
    field_simp; linarith

/-- Rescaling any normalized endemic SIR solution $(s, i)$ by $N > 0$ with
$R(t) = N (1 - s(t) - i(t))$ yields a forward-time endemic SIR solution with constant total
population $N$. -/
theorem isSIREndemicSolution_of_normalized {β γ μ N : ℝ} {s i : ℝ → ℝ}
    (hN : 0 < N) (hnorm : IsNormalizedSIREndemicSolution β γ μ s i) :
    IsSIREndemicSolution β γ μ N
        (fun t ↦ N * s t) (fun t ↦ N * i t) (fun t ↦ N * (1 - s t - i t)) ∧
      ∀ t : ℝ, 0 ≤ t → N * s t + N * i t + N * (1 - s t - i t) = N := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun t ht ↦ ?_, fun _ _ ↦ by ring⟩
  obtain ⟨hs, hi⟩ := hnorm t ht
  refine ⟨?_, ?_, ?_⟩
  · convert hs.const_mul N using 1; field_simp; ring
  · convert hi.const_mul N using 1; field_simp; ring
  · have h1 : HasDerivWithinAt (fun u ↦ 1 - s u - i u)
        (γ * i t - μ * (1 - s t - i t)) (Set.Ici (0 : ℝ)) t := by
      convert (((hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt).sub hs).sub hi using 1; ring
    convert h1.const_mul N using 1; ring

/-- Exact equivalence between the endemic SIR ODE on $[0, \infty)$ with initial total population
$N > 0$ and the normalized endemic SIR fraction system coupled with
$R(t) / N = 1 - S(t) / N - I(t) / N$ for all $t \ge 0$. -/
theorem isSIREndemicSolution_iff_normalized {β γ μ N : ℝ} {S I R : ℝ → ℝ} (hN : 0 < N) :
    (IsSIREndemicSolution β γ μ N S I R ∧ S 0 + I 0 + R 0 = N) ↔
      (IsNormalizedSIREndemicSolution β γ μ (fun t ↦ S t / N) (fun t ↦ I t / N) ∧
        ∀ t : ℝ, 0 ≤ t → R t / N = 1 - S t / N - I t / N) := by
  have hN_ne : N ≠ 0 := hN.ne'
  refine ⟨fun ⟨hSIR, hsum⟩ ↦ isNormalizedSIREndemicSolution_of_endemic hN hSIR hsum, ?_⟩
  rintro ⟨hnorm, hR⟩
  have hscaled := (isSIREndemicSolution_of_normalized hN hnorm).1
  have hS_eq : (fun t ↦ N * (S t / N)) = S := funext fun t ↦ mul_div_cancel₀ (S t) hN_ne
  have hI_eq : (fun t ↦ N * (I t / N)) = I := funext fun t ↦ mul_div_cancel₀ (I t) hN_ne
  rw [hS_eq, hI_eq] at hscaled
  refine ⟨fun t ht ↦ ?_, by have h0 := hR 0 le_rfl; field_simp at h0; linarith⟩
  obtain ⟨hS, hI, hR_sc⟩ := hscaled t ht
  have hR_eq : ∀ u : ℝ, 0 ≤ u → R u = N * (1 - S u / N - I u / N) := fun u hu ↦ by
    rw [← hR u hu, mul_div_cancel₀ (R u) hN_ne]
  refine ⟨hS, hI, (hR_sc.congr_of_mem hR_eq ht).congr_deriv ?_⟩
  dsimp only; rw [← hR_eq t ht]

/-- Explicit closed-form forward-time disease-free trajectory
$S(t) = N + (S_0 - N) e^{-\mu t}$, $I(t) = 0$, $R(t) = R_0 e^{-\mu t}$ of the endemic SIR ODE,
valid for arbitrary initial values $(S_0, R_0)$ including boundary states $S_0 = 0$. -/
theorem sir_endemic_disease_free_trajectory (β γ μ N S₀ R₀ : ℝ) :
    IsSIREndemicSolution β γ μ N
      (fun t ↦ N + (S₀ - N) * Real.exp (-μ * t))
      (fun _ ↦ 0)
      (fun t ↦ R₀ * Real.exp (-μ * t)) := by
  intro t _
  have hexp := (hasDerivAt_exp_const_mul (-μ) t).hasDerivWithinAt (s := Set.Ici (0 : ℝ))
  refine ⟨?_, ?_, ?_⟩
  · convert (hexp.const_mul (S₀ - N)).const_add N using 1; ring
  · convert (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt using 1; ring
  · convert hexp.const_mul R₀ using 1; ring

/-- Forward-time nonnegativity of `sir_endemic_disease_free_trajectory` on $[0, \infty)$ for any
nonnegative initial values $S_0, R_0 \ge 0$ (including boundary initial states $S_0 = 0$) when
$\mu \ge 0$ and $N \ge 0$. -/
theorem sir_endemic_disease_free_trajectory_nonneg {μ N S₀ R₀ t : ℝ}
    (hμ : 0 ≤ μ) (hN : 0 ≤ N) (hS₀ : 0 ≤ S₀) (hR₀ : 0 ≤ R₀) (ht : 0 ≤ t) :
    0 ≤ N + (S₀ - N) * Real.exp (-μ * t) ∧ 0 ≤ R₀ * Real.exp (-μ * t) := by
  let e : ℝ := Real.exp (-μ * t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hconv : N + (S₀ - N) * e = (1 - e) * N + e * S₀ := by ring
  refine ⟨?_, mul_nonneg hR₀ he_pos.le⟩
  rw [hconv]
  exact add_nonneg (mul_nonneg (by linarith) hN) (mul_nonneg he_pos.le hS₀)

/-- Algebraic characterization of constant equilibrium solutions $(s_0, i_0)$ of the normalized
endemic SIR ODE system on $[0, \infty)$. -/
theorem isNormalizedSIREndemicSolution_const_iff {β γ μ s₀ i₀ : ℝ} :
    IsNormalizedSIREndemicSolution β γ μ (fun _ ↦ s₀) (fun _ ↦ i₀) ↔
      -β * (i₀ * s₀) + μ - μ * s₀ = 0 ∧ β * (i₀ * s₀) - (γ + μ) * i₀ = 0 := by
  rw [isNormalizedSIREndemicSolution_iff]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · have h0 := h 0 le_rfl
    rwa [hasDerivWithinAt_Ici_const_iff le_rfl, hasDerivWithinAt_Ici_const_iff le_rfl] at h0
  · rwa [hasDerivWithinAt_Ici_const_iff ht, hasDerivWithinAt_Ici_const_iff ht]

/-- The disease-free state $(s, i) = (1, 0)$ is always a constant equilibrium solution of the
normalized endemic SIR system. -/
theorem sir_endemic_disease_free_equilibrium (β γ μ : ℝ) :
    IsNormalizedSIREndemicSolution β γ μ (fun _ ↦ 1) (fun _ ↦ 0) := by
  rw [isNormalizedSIREndemicSolution_const_iff]
  constructor <;> ring

/-- For $\mu \ne 0$, $(1, 0)$ is the unique disease-free ($i_0 = 0$) constant equilibrium of the
normalized endemic SIR system. -/
theorem isNormalizedSIREndemicSolution_zero_infected_iff {β γ μ s₀ : ℝ} (hμ : μ ≠ 0) :
    IsNormalizedSIREndemicSolution β γ μ (fun _ ↦ s₀) (fun _ ↦ 0) ↔ s₀ = 1 := by
  rw [isNormalizedSIREndemicSolution_const_iff]
  refine ⟨fun ⟨h1, _⟩ ↦ ?_, fun hs₀ ↦ ?_⟩
  · have hμs : μ * (1 - s₀) = 0 := by linarith
    rcases mul_eq_zero.mp hμs with h | h
    · exact absurd h hμ
    · linarith
  · subst hs₀
    constructor <;> ring

/-- Complete characterization of endemic ($i_0 > 0$) constant equilibria of the normalized endemic
SIR system for $\beta > 0$, $\mu > 0$, and $\gamma \ge 0$: a constant solution with $i_0 > 0$
exists at $(s_0, i_0)$ if and only if $\gamma + \mu < \beta$, with unique coordinates
$s_0 = (\gamma + \mu) / \beta$ and $i_0 = (\mu / (\gamma + \mu))(1 - (\gamma + \mu) / \beta)$. -/
theorem isNormalizedSIREndemicSolution_pos_equilibrium_iff {β γ μ s₀ i₀ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hγ : 0 ≤ γ) :
    (IsNormalizedSIREndemicSolution β γ μ (fun _ ↦ s₀) (fun _ ↦ i₀) ∧ 0 < i₀) ↔
      (γ + μ < β ∧ s₀ = (γ + μ) / β ∧ i₀ = (μ / (γ + μ)) * (1 - (γ + μ) / β)) := by
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hγμ_pos : 0 < γ + μ := by linarith
  have hγμ_ne : γ + μ ≠ 0 := hγμ_pos.ne'
  rw [isNormalizedSIREndemicSolution_const_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨heq1, heq2⟩, hi₀⟩
    have hfac : i₀ * (β * s₀ - (γ + μ)) = 0 := by linarith
    have hbs : β * s₀ = γ + μ := by
      rcases mul_eq_zero.mp hfac with h | h
      · exact absurd h hi₀.ne'
      · linarith
    have hs₀ : s₀ = (γ + μ) / β := by
      field_simp
      linarith
    have hprod : β * (i₀ * s₀) = (γ + μ) * i₀ := by
      calc
        β * (i₀ * s₀) = i₀ * (β * s₀) := by ring
        _ = (γ + μ) * i₀ := by rw [hbs]; ring
    have hi_eq : (γ + μ) * i₀ = μ * (1 - s₀) := by linarith
    have hi₀_val : i₀ = (μ / (γ + μ)) * (1 - (γ + μ) / β) := by
      rw [← hs₀]
      field_simp
      linarith
    have h1s : 0 < 1 - s₀ :=
      (mul_pos_iff_of_pos_left hμ).mp (hi_eq ▸ mul_pos hγμ_pos hi₀)
    have hlt : γ + μ < β := (div_lt_one hβ).mp (by linarith)
    exact ⟨hlt, hs₀, hi₀_val⟩
  · rintro ⟨hlt, rfl, rfl⟩
    have hs_lt : (γ + μ) / β < 1 := (div_lt_one hβ).mpr hlt
    refine ⟨⟨by field_simp; ring, by field_simp; ring⟩, ?_⟩
    exact mul_pos (div_pos hμ hγμ_pos) (by linarith)

/-- For $\beta > 0$, $\mu > 0$, and $\gamma \ge 0$, the normalized endemic SIR system admits a
constant equilibrium with $i_0 > 0$ if and only if $1 < \beta / (\gamma + \mu)$, and at this
equilibrium $(s_0, i_0)$ lies strictly in $(0, 1)^2$ with $s_0 + i_0 \le 1$. -/
theorem exists_sir_endemic_pos_equilibrium_iff {β γ μ : ℝ}
    (hβ : 0 < β) (hμ : 0 < μ) (hγ : 0 ≤ γ) :
    (∃ s₀ i₀ : ℝ, 0 < i₀ ∧ s₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ i₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ s₀ + i₀ ≤ 1 ∧
      IsNormalizedSIREndemicSolution β γ μ (fun _ ↦ s₀) (fun _ ↦ i₀)) ↔
        1 < β / (γ + μ) := by
  have hγμ_pos : 0 < γ + μ := by linarith
  have hγμ_ne : γ + μ ≠ 0 := hγμ_pos.ne'
  rw [one_lt_div hγμ_pos]
  refine ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨s₀, i₀, hi₀, _, _, _, hsol⟩
    exact ((isNormalizedSIREndemicSolution_pos_equilibrium_iff hβ hμ hγ).mp ⟨hsol, hi₀⟩).1
  · let s₀ := (γ + μ) / β
    let i₀ := (μ / (γ + μ)) * (1 - (γ + μ) / β)
    have hsol_pos := (isNormalizedSIREndemicSolution_pos_equilibrium_iff hβ hμ hγ).mpr
      ⟨hlt, rfl, rfl⟩
    have hs₀_pos : 0 < s₀ := div_pos hγμ_pos hβ
    have hs₀_lt : s₀ < 1 := (div_lt_one hβ).mpr hlt
    have hsum_le : s₀ + i₀ ≤ 1 := by
      have hrem : 1 - (s₀ + i₀) = (γ / (γ + μ)) * (1 - s₀) := by
        dsimp only [s₀, i₀]
        field_simp
        ring
      have hnonneg : 0 ≤ (γ / (γ + μ)) * (1 - s₀) :=
        mul_nonneg (div_nonneg hγ hγμ_pos.le) (by linarith)
      linarith
    have hi₀_lt : i₀ < 1 := by linarith
    exact ⟨s₀, i₀, hsol_pos.2, ⟨hs₀_pos, hs₀_lt⟩, ⟨hsol_pos.2, hi₀_lt⟩, hsum_le, hsol_pos.1⟩

/-! ### 4. Classical SIS ODE, Explicit Closed-Form Logistic Trajectories, and Extinction -/

/-- Predicate stating that $(S, I)$ solves the classical epidemic SIS compartmental ODE system with
contact rate $\beta$, recovery rate $\gamma$, and population scale $N$ on $[0, \infty)$. -/
def IsSISEpidemicSolution (β γ N : ℝ) (S I : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt S (-β * (I t * S t / N) + γ * I t) (Set.Ici (0 : ℝ)) t ∧
    HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t

/-- Definitional unfolding of `IsSISEpidemicSolution`. -/
theorem isSISEpidemicSolution_def (β γ N : ℝ) (S I : ℝ → ℝ) :
    IsSISEpidemicSolution β γ N S I = ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (-β * (I t * S t / N) + γ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t := rfl

@[simp, grind =]
theorem isSISEpidemicSolution_iff {β γ N : ℝ} {S I : ℝ → ℝ} :
    IsSISEpidemicSolution β γ N S I ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt S (-β * (I t * S t / N) + γ * I t) (Set.Ici (0 : ℝ)) t ∧
      HasDerivWithinAt I (β * (I t * S t / N) - γ * I t) (Set.Ici (0 : ℝ)) t := Iff.rfl

/-- Total population conservation along any forward-time solution of the classical SIS ODE:
$S(t) + I(t) = S(0) + I(0)$ for all $t \ge 0$. -/
theorem sis_epidemic_conservation {β γ N : ℝ} {S I : ℝ → ℝ}
    (hSIS : IsSISEpidemicSolution β γ N S I) {t : ℝ} (ht : 0 ≤ t) :
    S t + I t = S 0 + I 0 := by
  refine eq_apply_zero_of_hasDerivWithinAt_Ici_zero (f := fun u ↦ S u + I u) (fun u hu ↦ ?_) ht
  obtain ⟨hS, hI⟩ := hSIS u hu
  convert hS.add hI using 1
  ring

/-- Characterization of constant equilibrium solutions $(S_0, I_0)$ of the classical SIS ODE on
$[0, \infty)$ for $N > 0$: either $I_0 = 0$ (disease-free) or $\beta S_0 = \gamma N$. -/
theorem isSISEpidemicSolution_const_iff {β γ N S₀ I₀ : ℝ} (hN : 0 < N) :
    IsSISEpidemicSolution β γ N (fun _ ↦ S₀) (fun _ ↦ I₀) ↔
      I₀ = 0 ∨ β * S₀ = γ * N := by
  have hN_ne : N ≠ 0 := hN.ne'
  rw [isSISEpidemicSolution_iff]
  refine ⟨fun h ↦ ?_, fun h t ht ↦ ?_⟩
  · have h0 := h 0 le_rfl
    rw [hasDerivWithinAt_Ici_const_iff le_rfl, hasDerivWithinAt_Ici_const_iff le_rfl] at h0
    have h2 := h0.2
    have hfac : I₀ * (β * S₀ - γ * N) = 0 := by
      field_simp at h2
      linarith
    rcases mul_eq_zero.mp hfac with hI₀ | hS₀
    · exact Or.inl hI₀
    · exact Or.inr (by linarith)
  · rw [hasDerivWithinAt_Ici_const_iff ht, hasDerivWithinAt_Ici_const_iff ht]
    rcases h with rfl | hS₀
    · constructor <;> ring
    · refine ⟨?_, ?_⟩
      · have h1 : -β * (I₀ * S₀ / N) + γ * I₀ = (-I₀ / N) * (β * S₀ - γ * N) := by
          field_simp
          ring
        rw [h1, hS₀, sub_self, mul_zero]
      · have h2 : β * (I₀ * S₀ / N) - γ * I₀ = (I₀ / N) * (β * S₀ - γ * N) := by
          field_simp
        rw [h2, hS₀, sub_self, mul_zero]

/-- Explicit verification of the constant stationary point $(S, I) = (1 / 10, 1 / 10)$ for the
classical SIS ODE at parameters $\beta = 1$, $\gamma = 1 / 10$, and $N = 1$. -/
theorem sis_epidemic_equilibrium_one_tenth :
    IsSISEpidemicSolution 1 (1 / 10) 1 (fun _ ↦ 1 / 10) (fun _ ↦ 1 / 10) := by
  rw [isSISEpidemicSolution_const_iff zero_lt_one]
  right
  norm_num

/-- Closed-form logistic infected trajectory
$$
  I(t) = \frac{(\beta - \gamma) N I_0}{\beta I_0 + ((\beta - \gamma) N - \beta I_0)
  e^{-(\beta - \gamma) t}}
$$
for the classical SIS model. -/
noncomputable def sisLogisticI (β γ N I₀ t : ℝ) : ℝ :=
  ((β - γ) * N * I₀) /
    (β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t))

/-- Definitional unfolding of `sisLogisticI`. -/
theorem sisLogisticI_def (β γ N I₀ t : ℝ) :
    sisLogisticI β γ N I₀ t =
      ((β - γ) * N * I₀) /
        (β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t)) := rfl

/-- Closed-form susceptible trajectory $S(t) = N - I(t)$ paired with `sisLogisticI`. -/
noncomputable def sisLogisticS (β γ N I₀ t : ℝ) : ℝ :=
  N - sisLogisticI β γ N I₀ t

/-- Definitional unfolding of `sisLogisticS`. -/
theorem sisLogisticS_def (β γ N I₀ t : ℝ) :
    sisLogisticS β γ N I₀ t = N - sisLogisticI β γ N I₀ t := rfl

private lemma beta_mul_lt_carrying {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hI₀_lt : I₀ < (1 - γ / β) * N) :
    0 < (β - γ) * N - β * I₀ := by
  have hβ : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hmul : β * I₀ < β * ((1 - γ / β) * N) := mul_lt_mul_of_pos_left hI₀_lt hβ
  have hrhs : β * ((1 - γ / β) * N) = (β - γ) * N := by field_simp
  linarith

private lemma carrying_lt_beta_mul {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hI₀_gt : (1 - γ / β) * N < I₀) :
    (β - γ) * N - β * I₀ < 0 := by
  have hβ : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hmul : β * ((1 - γ / β) * N) < β * I₀ := mul_lt_mul_of_pos_left hI₀_gt hβ
  have hlhs : β * ((1 - γ / β) * N) = (β - γ) * N := by field_simp
  linarith

private lemma hasDerivAt_sisLogistic_of_denom_ne_zero {β γ N I₀ t : ℝ} (hN_ne : N ≠ 0)
    (hDt_ne : β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) ≠ 0) :
    HasDerivAt (sisLogisticS β γ N I₀)
        (-β * (sisLogisticI β γ N I₀ t * sisLogisticS β γ N I₀ t / N) +
          γ * sisLogisticI β γ N I₀ t) t ∧
      HasDerivAt (sisLogisticI β γ N I₀)
        (β * (sisLogisticI β γ N I₀ t * sisLogisticS β γ N I₀ t / N) -
          γ * sisLogisticI β γ N I₀ t) t := by
  let D : ℝ → ℝ := fun u ↦ β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * u)
  have hD_deriv : HasDerivAt D
      (((β - γ) * N - β * I₀) * (-(β - γ) * Real.exp (-(β - γ) * t))) t :=
    ((hasDerivAt_exp_const_mul (-(β - γ)) t).const_mul
      ((β - γ) * N - β * I₀)).const_add (β * I₀)
  have hI_deriv : HasDerivAt (sisLogisticI β γ N I₀)
      (β * (sisLogisticI β γ N I₀ t * sisLogisticS β γ N I₀ t / N) -
        γ * sisLogisticI β γ N I₀ t) t := by
    have hquot : HasDerivAt (fun u ↦ ((β - γ) * N * I₀) * (D u)⁻¹)
        (((β - γ) * N * I₀) *
          (-(((β - γ) * N - β * I₀) * (-(β - γ) * Real.exp (-(β - γ) * t))) / D t ^ 2)) t :=
      (hD_deriv.inv hDt_ne).const_mul ((β - γ) * N * I₀)
    have hfun : (fun u ↦ ((β - γ) * N * I₀) * (D u)⁻¹) = sisLogisticI β γ N I₀ :=
      funext fun u ↦ by rw [sisLogisticI_def, div_eq_mul_inv]
    rw [hfun] at hquot
    convert hquot using 1
    rw [sisLogisticS_def, sisLogisticI_def]
    change β * (((β - γ) * N * I₀ / D t) * (N - (β - γ) * N * I₀ / D t) / N) -
        γ * ((β - γ) * N * I₀ / D t) =
      (β - γ) * N * I₀ *
        (-(((β - γ) * N - β * I₀) * (-(β - γ) * Real.exp (-(β - γ) * t))) / D t ^ 2)
    have hD_exp : ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) = D t - β * I₀ := by
      dsimp only [D]
      ring
    have hrhs : -(((β - γ) * N - β * I₀) * (-(β - γ) * Real.exp (-(β - γ) * t))) =
        (β - γ) * (D t - β * I₀) := by
      linear_combination (β - γ) * hD_exp
    have hDt_ne' : D t ≠ 0 := hDt_ne
    rw [hrhs]
    field_simp
    ring
  have hS_deriv : HasDerivAt (sisLogisticS β γ N I₀)
      (-β * (sisLogisticI β γ N I₀ t * sisLogisticS β γ N I₀ t / N) +
        γ * sisLogisticI β γ N I₀ t) t := by
    convert hI_deriv.const_sub N using 1
    · rfl
    · ring
  exact ⟨hS_deriv, hI_deriv⟩

/-- For $0 \le \gamma < \beta$ and $0 < I_0 < (1 - \gamma / \beta) N$, the denominator of
`sisLogisticI` is strictly positive for every $t \in \mathbb{R}$. -/
theorem sisLogisticDenom_pos {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hI₀ : 0 < I₀)
    (hI₀_lt : I₀ < (1 - γ / β) * N) (t : ℝ) :
    0 < β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) := by
  have hβ : 0 < β := by linarith
  have hgap := beta_mul_lt_carrying hγ hβγ hI₀_lt
  exact add_pos (mul_pos hβ hI₀) (mul_pos hgap (Real.exp_pos _))

/-- For $0 \le \gamma < \beta$, $N > 0$, and every $I_0 > 0$ (both below and above the endemic
equilibrium $(1 - \gamma / \beta) N$), the denominator of `sisLogisticI` is strictly positive for
all forward times $t \ge 0$. -/
theorem sisLogisticDenom_pos_of_nonneg {β γ N I₀ t : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀) (ht : 0 ≤ t) :
    0 < β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) := by
  have hβ : 0 < β := by linarith
  let e : ℝ := Real.exp (-(β - γ) * t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hconv : β * I₀ + ((β - γ) * N - β * I₀) * e =
      (1 - e) * (β * I₀) + e * ((β - γ) * N) := by ring
  rw [hconv]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by linarith) (mul_pos hβ hI₀).le)
    (mul_pos he_pos (mul_pos (by linarith) hN))

/-- Initial condition $I(0) = I_0$ of `sisLogisticI` when $\gamma \ne \beta$ and $N \ne 0$. -/
theorem sisLogisticI_zero {β γ N I₀ : ℝ} (hβγ : γ ≠ β) (hN : N ≠ 0) :
    sisLogisticI β γ N I₀ 0 = I₀ := by
  have hsub : β - γ ≠ 0 := sub_ne_zero.mpr hβγ.symm
  rw [sisLogisticI_def]
  simp only [mul_zero, Real.exp_zero, mul_one]
  have hden : β * I₀ + ((β - γ) * N - β * I₀) = (β - γ) * N := by ring
  rw [hden, mul_div_cancel_left₀ I₀ (mul_ne_zero hsub hN)]

/-- Initial condition $S(0) = N - I_0$ of `sisLogisticS` when $\gamma \ne \beta$ and $N \ne 0$. -/
theorem sisLogisticS_zero {β γ N I₀ : ℝ} (hβγ : γ ≠ β) (hN : N ≠ 0) :
    sisLogisticS β γ N I₀ 0 = N - I₀ := by
  rw [sisLogisticS_def, sisLogisticI_zero hβγ hN]

/-- For $0 \le \gamma < \beta$, $N > 0$, and every $I_0 > 0$, the closed-form pair
`(sisLogisticS, sisLogisticI)` solves `IsSISEpidemicSolution` on $[0, \infty)$. -/
theorem isSISEpidemicSolution_sisLogistic {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀) :
    IsSISEpidemicSolution β γ N (sisLogisticS β γ N I₀) (sisLogisticI β γ N I₀) := by
  intro t ht
  have hden := (sisLogisticDenom_pos_of_nonneg hγ hβγ hN hI₀ ht).ne'
  obtain ⟨hS, hI⟩ := hasDerivAt_sisLogistic_of_denom_ne_zero hN.ne' hden
  exact ⟨hS.hasDerivWithinAt, hI.hasDerivWithinAt⟩

/-- For $0 \le \gamma < \beta$, $N > 0$, and any initial infected population $0 < I_0 \le N$,
`sisLogisticI` stays strictly positive and `sisLogisticS` stays nonnegative for all $t \ge 0$. -/
theorem sisLogisticS_nonneg {β γ N I₀ t : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀) (hI₀_le : I₀ ≤ N) (ht : 0 ≤ t) :
    0 ≤ sisLogisticS β γ N I₀ t ∧ 0 < sisLogisticI β γ N I₀ t := by
  have hden := sisLogisticDenom_pos_of_nonneg hγ hβγ hN hI₀ ht
  have hK : 0 < (β - γ) * N * I₀ := mul_pos (mul_pos (by linarith) hN) hI₀
  have hI_pos : 0 < sisLogisticI β γ N I₀ t := by
    rw [sisLogisticI_def]
    exact div_pos hK hden
  refine ⟨?_, hI_pos⟩
  rw [sisLogisticS_def, sub_nonneg, sisLogisticI_def, div_le_iff₀ hden]
  let e : ℝ := Real.exp (-(β - γ) * t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hgap : N * (β * I₀ + ((β - γ) * N - β * I₀) * e) - (β - γ) * N * I₀ =
      N * (γ * I₀ * (1 - e) + (β - γ) * (N - I₀) * e) := by ring
  have hinner : 0 ≤ γ * I₀ * (1 - e) + (β - γ) * (N - I₀) * e :=
    add_nonneg
      (mul_nonneg (mul_nonneg hγ hI₀.le) (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) he_pos.le)
  have hprod : 0 ≤ N * (γ * I₀ * (1 - e) + (β - γ) * (N - I₀) * e) :=
    mul_nonneg hN.le hinner
  linarith

/-- For $0 \le \gamma < \beta$, $N > 0$, and $0 < I_0 < (1 - \gamma / \beta) N$, the closed-form
trajectory `sisLogisticI` stays strictly inside $(0, (1 - \gamma / \beta) N)$ for all
$t \in \mathbb{R}$. -/
theorem sisLogisticI_mem_Ioo {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀)
    (hI₀_lt : I₀ < (1 - γ / β) * N) (t : ℝ) :
    0 < sisLogisticI β γ N I₀ t ∧ sisLogisticI β γ N I₀ t < (1 - γ / β) * N := by
  have hβ : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hK : 0 < (β - γ) * N := mul_pos (by linarith) hN
  have hden := sisLogisticDenom_pos hγ hβγ hI₀ hI₀_lt t
  have hgap := beta_mul_lt_carrying hγ hβγ hI₀_lt
  rw [sisLogisticI_def]
  refine ⟨div_pos (mul_pos hK hI₀) hden, ?_⟩
  have hcap : (1 - γ / β) * N = ((β - γ) * N) / β := by field_simp
  rw [hcap, div_lt_div_iff₀ hden hβ]
  have hexp_pos : 0 < ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) :=
    mul_pos hgap (Real.exp_pos _)
  nlinarith

/-- Below-equilibrium supercritical regime: for $0 \le \gamma < \beta$, $N > 0$, and
$0 < I_0 < (1 - \gamma / \beta) N$, `sisLogisticI` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_sisLogisticI {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀)
    (hI₀_lt : I₀ < (1 - γ / β) * N) :
    StrictMonoOn (sisLogisticI β γ N I₀) (Set.Ici (0 : ℝ)) := by
  intro t₁ _ t₂ _ ht
  have hK : 0 < (β - γ) * N * I₀ := mul_pos (mul_pos (by linarith) hN) hI₀
  have hgap := beta_mul_lt_carrying hγ hβγ hI₀_lt
  have hden₂ := sisLogisticDenom_pos hγ hβγ hI₀ hI₀_lt t₂
  have hexp : Real.exp (-(β - γ) * t₂) < Real.exp (-(β - γ) * t₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hden_lt :
      β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t₂) <
        β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t₁) := by
    linarith [mul_lt_mul_of_pos_left hexp hgap]
  rw [sisLogisticI_def, sisLogisticI_def]
  exact div_lt_div_of_pos_left hK hden₂ hden_lt

/-- Non-constancy witness for the below-equilibrium supercritical closed-form SIS trajectory:
`sisLogisticI` takes distinct values at $t = 0$ and $t = 1$. -/
theorem sisLogisticI_zero_ne_one {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀ : 0 < I₀)
    (hI₀_lt : I₀ < (1 - γ / β) * N) :
    sisLogisticI β γ N I₀ 0 ≠ sisLogisticI β γ N I₀ 1 :=
  (strictMonoOn_sisLogisticI hγ hβγ hN hI₀ hI₀_lt (le_rfl : (0 : ℝ) ≤ 0) zero_le_one zero_lt_one).ne

/-- Above-equilibrium supercritical regime: for $0 \le \gamma < \beta$, $N > 0$, and
$(1 - \gamma / \beta) N < I_0$, the infected trajectory `sisLogisticI` is strictly decreasing on
$[0, \infty)$ toward $(1 - \gamma / \beta) N$. -/
theorem strictAntiOn_sisLogisticI {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀_gt : (1 - γ / β) * N < I₀) :
    StrictAntiOn (sisLogisticI β γ N I₀) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ _ ht
  have hβ : 0 < β := by linarith
  have hcap_pos : 0 < (1 - γ / β) * N := mul_pos (sub_pos.mpr ((div_lt_one hβ).mpr hβγ)) hN
  have hI₀ : 0 < I₀ := hcap_pos.trans hI₀_gt
  have hK : 0 < (β - γ) * N * I₀ := mul_pos (mul_pos (by linarith) hN) hI₀
  have hgap := carrying_lt_beta_mul hγ hβγ hI₀_gt
  have hden₁ := sisLogisticDenom_pos_of_nonneg hγ hβγ hN hI₀ ht₁
  have hexp : Real.exp (-(β - γ) * t₂) < Real.exp (-(β - γ) * t₁) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hden_lt :
      β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t₁) <
        β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t₂) := by
    linarith [mul_lt_mul_of_neg_left hexp hgap]
  rw [sisLogisticI_def, sisLogisticI_def]
  exact div_lt_div_of_pos_left hK hden₁ hden_lt

/-- Above-equilibrium supercritical regime: for $0 \le \gamma < \beta$, $N > 0$, and
$(1 - \gamma / \beta) N < I_0$, the susceptible trajectory `sisLogisticS` is strictly increasing on
$[0, \infty)$ toward $(\gamma / \beta) N$. -/
theorem strictMonoOn_sisLogisticS {β γ N I₀ : ℝ}
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hN : 0 < N) (hI₀_gt : (1 - γ / β) * N < I₀) :
    StrictMonoOn (sisLogisticS β γ N I₀) (Set.Ici (0 : ℝ)) := by
  intro t₁ ht₁ t₂ ht₂ ht
  have hI := strictAntiOn_sisLogisticI hγ hβγ hN hI₀_gt ht₁ ht₂ ht
  rw [sisLogisticS_def, sisLogisticS_def]
  linarith

/-- As $t \to +\infty$, for $0 \le \gamma < \beta$ and $I_0 > 0$, the supercritical infected
trajectory `sisLogisticI` converges to $(1 - \gamma / \beta) N$. -/
theorem tendsto_sisLogisticI_atTop {β γ I₀ : ℝ} (N : ℝ)
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hI₀ : 0 < I₀) :
    Filter.Tendsto (sisLogisticI β γ N I₀) Filter.atTop (nhds ((1 - γ / β) * N)) := by
  have hβ : 0 < β := by linarith
  have hβ_ne : β ≠ 0 := hβ.ne'
  have hI₀_ne : I₀ ≠ 0 := hI₀.ne'
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-(β - γ) * t)) Filter.atTop (nhds 0) :=
    tendsto_infectiousSurvival_atTop (γ := β - γ) (by linarith)
  have hden : Filter.Tendsto
      (fun t : ℝ ↦ β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t))
      Filter.atTop (nhds (β * I₀)) := by
    simpa using (hexp.const_mul ((β - γ) * N - β * I₀)).const_add (β * I₀)
  have hlim : Filter.Tendsto (sisLogisticI β γ N I₀) Filter.atTop
      (nhds (((β - γ) * N * I₀) / (β * I₀))) :=
    tendsto_const_nhds.div hden (mul_ne_zero hβ_ne hI₀_ne)
  have heq : ((β - γ) * N * I₀) / (β * I₀) = (1 - γ / β) * N := by field_simp
  rwa [heq] at hlim

/-- As $t \to +\infty$, for $0 \le \gamma < \beta$ and $I_0 > 0$, the supercritical susceptible
trajectory `sisLogisticS` converges to $(\gamma / \beta) N$. -/
theorem tendsto_sisLogisticS_atTop {β γ I₀ : ℝ} (N : ℝ)
    (hγ : 0 ≤ γ) (hβγ : γ < β) (hI₀ : 0 < I₀) :
    Filter.Tendsto (sisLogisticS β γ N I₀) Filter.atTop (nhds ((γ / β) * N)) := by
  have hI := tendsto_sisLogisticI_atTop N hγ hβγ hI₀
  have hlim : Filter.Tendsto (fun t ↦ N - sisLogisticI β γ N I₀ t) Filter.atTop
      (nhds (N - (1 - γ / β) * N)) :=
    tendsto_const_nhds.sub hI
  have heq : N - (1 - γ / β) * N = (γ / β) * N := by ring
  rwa [heq] at hlim

/-- At $\gamma = 0$ and $N = 1$, `(sisLogisticS β 0 1 i₀, sisLogisticI β 0 1 i₀)` furnishes an
explicit non-constant solution of `IsNormalizedSIREpidemicSolution β 0` on $[0, \infty)$ with
strictly positive susceptible fraction $s(t) > 0$ for all $t \ge 0$. -/
theorem isNormalizedSIREpidemicSolution_si_logistic {β i₀ : ℝ}
    (hβ : 0 < β) (hi₀ : 0 < i₀) (hi₀_lt : i₀ < 1) :
    IsNormalizedSIREpidemicSolution β 0 (sisLogisticS β 0 1 i₀) (sisLogisticI β 0 1 i₀) ∧
      ∀ t : ℝ, 0 ≤ t → 0 < sisLogisticS β 0 1 i₀ t := by
  have hi₀_cap : i₀ < (1 - 0 / β) * 1 := by simpa using hi₀_lt
  have hsis := isSISEpidemicSolution_sisLogistic le_rfl hβ zero_lt_one hi₀
  refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · obtain ⟨hS, hI⟩ := hsis t ht
    exact ⟨by simpa using hS, by simpa using hI⟩
  · have hb := (sisLogisticI_mem_Ioo le_rfl hβ zero_lt_one hi₀ hi₀_cap t).2
    simp only [zero_div, sub_zero, mul_one] at hb
    rw [sisLogisticS_def]
    linarith

/-- Explicit forward-time solution of `IsSISEpidemicSolution 0 γ N` via pure exponential recovery
$I(t) = I_0 e^{-\gamma t}$ and $S(t) = N - I_0 e^{-\gamma t}$. -/
theorem isSISEpidemicSolution_zero_beta (γ N I₀ : ℝ) :
    IsSISEpidemicSolution 0 γ N
      (fun t ↦ N - I₀ * infectiousSurvival γ t) (fun t ↦ I₀ * infectiousSurvival γ t) := by
  intro t _
  have hexp := ((hasDerivAt_infectiousSurvival γ t).const_mul I₀).hasDerivWithinAt
    (s := Set.Ici (0 : ℝ))
  refine ⟨?_, ?_⟩
  · convert ((hasDerivAt_const t N).hasDerivWithinAt).sub hexp using 1; ring
  · convert hexp using 1; ring

/-- Exponential comparison bound for the classical SIS model on $[0, \infty)$: if $\beta \ge 0$,
$N > 0$, and along a solution $(S, I)$ we have $S(t) \le N$ and $0 \le I(t)$ for all $t \ge 0$, then
$I(t) \le I(0) e^{-(\gamma - \beta) t}$ for all $t \ge 0$. -/
theorem sis_epidemic_subcritical_bound {β γ N : ℝ} {S I : ℝ → ℝ}
    (hβ : 0 ≤ β) (hN : 0 < N)
    (hS : ∀ t : ℝ, 0 ≤ t → S t ≤ N) (hI : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hSIS : IsSISEpidemicSolution β γ N S I) {t : ℝ} (ht : 0 ≤ t) :
    I t ≤ I 0 * Real.exp (-(γ - β) * t) := by
  let g : ℝ → ℝ := fun u ↦ I u * Real.exp ((γ - β) * u)
  have hg_deriv : ∀ u : ℝ, 0 ≤ u → HasDerivWithinAt g
      ((β * I u * ((S u - N) / N)) * Real.exp ((γ - β) * u)) (Set.Ici (0 : ℝ)) u := by
    intro u hu
    have hN_ne : N ≠ 0 := hN.ne'
    convert ((hSIS u hu).2).mul (hasDerivAt_exp_const_mul (γ - β) u).hasDerivWithinAt using 1
    field_simp; ring
  have hg_anti : AntitoneOn g (Set.Ici (0 : ℝ)) := by
    refine antitoneOn_Ici_of_hasDerivWithinAt_nonpos hg_deriv (fun u hu ↦ ?_)
    have hSN : (S u - N) / N ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [hS u hu]) hN.le
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hβ (hI u hu)) hSN) (Real.exp_pos _).le
  have hle : g t ≤ g 0 := hg_anti (le_rfl : (0 : ℝ) ≤ 0) ht ht
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, mul_one] at hle
  have hexp0 : (γ - β) * t + -(γ - β) * t = 0 := by ring
  calc
    I t = (I t * Real.exp ((γ - β) * t)) * Real.exp (-(γ - β) * t) := by
      rw [mul_assoc, ← Real.exp_add, hexp0, Real.exp_zero, mul_one]
    _ ≤ I 0 * Real.exp (-(γ - β) * t) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Subcritical exponential extinction for the classical SIS model: if $0 \le \beta < \gamma$,
$N > 0$, and $0 \le I(t)$ and $S(t) \le N$ for all $t \ge 0$, then $I(t) \to 0$ as
$t \to +\infty$. -/
theorem sis_epidemic_subcritical_tendsto_zero {β γ N : ℝ} {S I : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (hN : 0 < N)
    (hS : ∀ t : ℝ, 0 ≤ t → S t ≤ N) (hI : ∀ t : ℝ, 0 ≤ t → 0 ≤ I t)
    (hSIS : IsSISEpidemicSolution β γ N S I) :
    Filter.Tendsto I Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun t : ℝ ↦ I 0 * infectiousSurvival (γ - β) t)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_infectiousSurvival_atTop (γ := γ - β) (by linarith)).const_mul (I 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht using hI t ht
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    rw [infectiousSurvival_def]
    exact sis_epidemic_subcritical_bound hβ hN hS hI hSIS ht

/-- Subcritical extinction and full susceptible recovery under population conservation: if
$0 \le \beta < \gamma$, $N > 0$, $S(0) + I(0) = N$, and $S(t), I(t) \ge 0$ for all $t \ge 0$, then
$I(t) \to 0$ and $S(t) \to N$ as $t \to +\infty$. -/
theorem sis_epidemic_subcritical_extinction_of_sum_eq {β γ N : ℝ} {S I : ℝ → ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (hN : 0 < N) (hsum : S 0 + I 0 = N)
    (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ S t ∧ 0 ≤ I t)
    (hSIS : IsSISEpidemicSolution β γ N S I) :
    Filter.Tendsto I Filter.atTop (nhds 0) ∧ Filter.Tendsto S Filter.atTop (nhds N) := by
  have hS_le : ∀ t : ℝ, 0 ≤ t → S t ≤ N := fun t ht ↦ by
    linarith [sis_epidemic_conservation hSIS ht, (hnonneg t ht).2]
  have hI_tendsto := sis_epidemic_subcritical_tendsto_zero hβ hβγ hN hS_le
    (fun t ht ↦ (hnonneg t ht).2) hSIS
  have hlim : Filter.Tendsto (fun t ↦ N - I t) Filter.atTop (nhds N) := by
    simpa using tendsto_const_nhds.sub hI_tendsto
  refine ⟨hI_tendsto, hlim.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  linarith [sis_epidemic_conservation hSIS ht]

private lemma sisLogisticPosDenom_ge_of_subcritical {β γ N I₀ t : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (hN : 0 < N) (hI₀ : 0 < I₀) (ht : 0 ≤ t) :
    (γ - β) * N ≤
      (γ - β) * N * Real.exp (-(β - γ) * t) + β * I₀ * (Real.exp (-(β - γ) * t) - 1) := by
  let E : ℝ := Real.exp (-(β - γ) * t)
  have hE_ge : 1 ≤ E := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (by nlinarith : (0 : ℝ) ≤ -(β - γ) * t)
  have h1 : (γ - β) * N ≤ (γ - β) * N * E :=
    le_mul_of_one_le_right (mul_pos (by linarith) hN).le hE_ge
  have h2 : 0 ≤ β * I₀ * (E - 1) := mul_nonneg (mul_nonneg hβ hI₀.le) (by linarith)
  linarith

/-- Explicit non-constant closed-form subcritical SIS trajectory for every $0 \le \beta < \gamma$,
$N > 0$, and $0 < I_0 \le N$ (including $0 < \beta < \gamma$): `(sisLogisticS, sisLogisticI)` solves
`IsSISEpidemicSolution` on $[0, \infty)$ with total population $N$, satisfies $S(t) \ge 0$ and
$I(t) > 0$ for all $t \ge 0$, is strictly decreasing between $t = 0$ and $t = 1$, and satisfies
$I(t) \to 0$ and $S(t) \to N$ as $t \to +\infty$. -/
theorem isSISEpidemicSolution_sisLogistic_subcritical {β γ N I₀ : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ) (hN : 0 < N) (hI₀ : 0 < I₀) (hI₀_le : I₀ ≤ N) :
    IsSISEpidemicSolution β γ N (sisLogisticS β γ N I₀) (sisLogisticI β γ N I₀) ∧
      sisLogisticS β γ N I₀ 0 + sisLogisticI β γ N I₀ 0 = N ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ sisLogisticS β γ N I₀ t ∧ 0 < sisLogisticI β γ N I₀ t) ∧
      sisLogisticI β γ N I₀ 1 < sisLogisticI β γ N I₀ 0 ∧
      (Filter.Tendsto (sisLogisticI β γ N I₀) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (sisLogisticS β γ N I₀) Filter.atTop (nhds N)) := by
  have hGN_pos : 0 < (γ - β) * N := mul_pos (by linarith) hN
  have hA_pos : 0 < (γ - β) * N * I₀ := mul_pos hGN_pos hI₀
  let B : ℝ → ℝ := fun t ↦
    (γ - β) * N * Real.exp (-(β - γ) * t) + β * I₀ * (Real.exp (-(β - γ) * t) - 1)
  have hden_eq : ∀ t : ℝ,
      β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) = -B t := fun _ ↦ by
    dsimp only [B]; ring
  have hpos_form : ∀ t : ℝ, sisLogisticI β γ N I₀ t = ((γ - β) * N * I₀) / B t := fun t ↦ by
    rw [sisLogisticI_def, hden_eq t]
    have hnum : (β - γ) * N * I₀ = -((γ - β) * N * I₀) := by ring
    rw [hnum, neg_div_neg_eq]
  have hsol : IsSISEpidemicSolution β γ N (sisLogisticS β γ N I₀) (sisLogisticI β γ N I₀) := by
    intro t ht
    have hB_ge : (γ - β) * N ≤ B t := sisLogisticPosDenom_ge_of_subcritical hβ hβγ hN hI₀ ht
    have hden_ne : β * I₀ + ((β - γ) * N - β * I₀) * Real.exp (-(β - γ) * t) ≠ 0 := by
      rw [hden_eq t]; linarith
    obtain ⟨hS, hI⟩ := hasDerivAt_sisLogistic_of_denom_ne_zero hN.ne' hden_ne
    exact ⟨hS.hasDerivWithinAt, hI.hasDerivWithinAt⟩
  have hI0 : sisLogisticI β γ N I₀ 0 = I₀ := sisLogisticI_zero hβγ.ne' hN.ne'
  have hsum : sisLogisticS β γ N I₀ 0 + sisLogisticI β γ N I₀ 0 = N := by
    rw [sisLogisticS_zero hβγ.ne' hN.ne', hI0]; ring
  have hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ sisLogisticS β γ N I₀ t ∧ 0 < sisLogisticI β γ N I₀ t := by
    intro t ht
    have hB_ge : (γ - β) * N ≤ B t := sisLogisticPosDenom_ge_of_subcritical hβ hβγ hN hI₀ ht
    have hI_pos : 0 < sisLogisticI β γ N I₀ t := by
      rw [hpos_form t]; exact div_pos hA_pos (hGN_pos.trans_le hB_ge)
    have hI_le : sisLogisticI β γ N I₀ t ≤ I₀ := by
      rw [hpos_form t]
      exact (div_le_div_of_nonneg_left hA_pos.le hGN_pos hB_ge).trans_eq
        (mul_div_cancel_left₀ I₀ hGN_pos.ne')
    rw [sisLogisticS_def]
    exact ⟨by linarith, hI_pos⟩
  have hstrict : sisLogisticI β γ N I₀ 1 < sisLogisticI β γ N I₀ 0 := by
    rw [hpos_form 1, hI0]
    have hE₁_gt : 1 < Real.exp (-(β - γ) * 1) := by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (by linarith : (0 : ℝ) < -(β - γ) * 1)
    have hB₁_gt : (γ - β) * N < B 1 := by
      dsimp only [B]
      have h1 : (γ - β) * N < (γ - β) * N * Real.exp (-(β - γ) * 1) :=
        lt_mul_of_one_lt_right hGN_pos hE₁_gt
      have h2 : 0 ≤ β * I₀ * (Real.exp (-(β - γ) * 1) - 1) :=
        mul_nonneg (mul_nonneg hβ hI₀.le) (by linarith)
      linarith
    exact (div_lt_div_of_pos_left hA_pos hGN_pos hB₁_gt).trans_eq
      (mul_div_cancel_left₀ I₀ hGN_pos.ne')
  have hext := sis_epidemic_subcritical_extinction_of_sum_eq hβ hβγ hN hsum
    (fun t ht ↦ ⟨(hnonneg t ht).1, (hnonneg t ht).2.le⟩) hsol
  exact ⟨hsol, hsum, hnonneg, hstrict, hext⟩

end Papers.arxiv_2101_00526
