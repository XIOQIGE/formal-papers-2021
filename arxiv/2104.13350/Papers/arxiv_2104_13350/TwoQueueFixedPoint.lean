module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "Queues with
   Updating Information: Finding the Amplitude of Oscillations", arXiv:2104.13350 (v1),
   https://arxiv.org/abs/2104.13350, DOI: https://doi.org/10.1142/S0218127422300063. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_13350.Model
public import Papers.arxiv_2104_13350.TwoQueueApproximations

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Queue Fixed-Point Characterization, Difference Map, and Bifurcation Uniqueness

Formalizes the algebraic fixed-point reduction and bifurcation/uniqueness theory of Section 2.1 in
Philip Doldo and Jamol Pender, *Queues with Updating Information: Finding the Amplitude of
Oscillations* (`arXiv:2104.13350v1`):

1. **Two-queue scalar step map and alternating algebraic system**:
   reduction of `updatingQueueStep` on the conservation slice $\{(x, \rho - x)\}$ to
   `twoQueueStepMap`, reflection symmetry across $\rho / 2$, and exact equivalence of the
   two-variable alternating system (`IsTwoQueueAlternatingPair`) with $L + U = \rho$ plus the
   scalar fixed-point equation $\rho - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta,
   L)$.
2. **Difference-coordinate decoupling ($d = q_1 - q_2$)**:
   exact decoupling via `twoQueueDiffStep`, oddness, and proof that every period-$2$ point of
   `twoQueueDiffStep` is strictly anti-periodic ($\psi(d) = -d$), ruling out asymmetric $2$-cycles.
3. **Supercritical bifurcation, uniqueness, and canonical steady-state amplitude**:
   existence and uniqueness of the oscillating root $L^* \in (0, \rho / 2)$ when
   $\lambda\theta / (2\mu) > 1$ and $\Delta > \Delta_{\mathrm{cr}}$, global uniqueness of the
   equilibrium root $\rho / 2$ when $\lambda\theta / (2\mu) \le 1$ or $\Delta \le
   \Delta_{\mathrm{cr}}$, supercritical triviality of the equilibrium Taylor expansion, and
   canonical definitions `twoQueueSteadyStateMin` and `twoQueueSteadyStateAmplitude`.

## Main declarations

- Two-queue step reduction and alternating pair:
  `Papers.arxiv_2104_13350.logitChoice_two_zero_eq_twoQueueLogit`,
  `Papers.arxiv_2104_13350.logitChoice_two_one_eq_twoQueueLogit`,
  `Papers.arxiv_2104_13350.twoQueueStepMap`,
  `Papers.arxiv_2104_13350.twoQueueStepMap_sub_symm`,
  `Papers.arxiv_2104_13350.updatingQueueStep_two_sum_rho`,
  `Papers.arxiv_2104_13350.IsTwoQueueAlternatingPair`,
  `Papers.arxiv_2104_13350.isTwoQueueAlternatingPair_iff_updatingQueueStep`,
  `Papers.arxiv_2104_13350.isTwoQueueAlternatingPair_iff_fixedPt`.
- Difference-coordinate map:
  `Papers.arxiv_2104_13350.twoQueueDiffStep`,
  `Papers.arxiv_2104_13350.updatingQueueStep_two_diff`,
  `Papers.arxiv_2104_13350.twoQueueDiffStep_neg`,
  `Papers.arxiv_2104_13350.twoQueueDiffStep_eq_neg_of_iter_two`,
  `Papers.arxiv_2104_13350.sub_eq_twoQueueStepMap_iff_twoQueueDiffStep`.
- Bifurcation and canonical steady-state amplitude:
  `Papers.arxiv_2104_13350.twoQueueFixedPt_mem_Ioo`,
  `Papers.arxiv_2104_13350.existsUnique_twoQueueFixedPt_Iio_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueFixedPt_eq_half_rho_of_le`,
  `Papers.arxiv_2104_13350.equilibriumTaylor_eq_half_rho_of_supercritical`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateMin`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateAmplitude`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateMin_eq_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateAmplitude_eq_zero`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateMin_mem_and_solves`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateMin_pos`,
  `Papers.arxiv_2104_13350.eq_twoQueueSteadyStateMin_of_lt_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateMin_lt_half_rho`,
  `Papers.arxiv_2104_13350.twoQueueSteadyStateAmplitude_pos`.

## Source correspondence

`deterministic_update_system.tex` (`arXiv:2104.13350v1`),
Section 2.1, lines 247–301 and 462–470:
- Alternating equations `` (line 266), `` (line 274),
  ``–`` (lines 280–281), conservation $L + U = \rho$ (line 286),
  scalar fixed-point equation `` (lines 251, 292), and amplitude formula
  `` (lines 255, 297).
- Equilibrium Taylor expansion remark in the supercritical regime (lines 462–470).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2104_13350

/-! ### 1. Two-Queue Scalar Step Map and Alternating System -/

section TwoQueueStepAndAlternating

/-- On the two-queue conservation slice $(x, \rho - x)$, the first multinomial logit choice weight
equals `twoQueueLogit θ ρ x`. -/
theorem logitChoice_two_zero_eq_twoQueueLogit (θ ρ x : ℝ) :
    logitChoice θ ![x, ρ - x] 0 = twoQueueLogit θ ρ x := by
  rw [(logitChoice_finTwo θ x (ρ - x)).1, twoQueueLogit_def]

/-- On the two-queue conservation slice $(x, \rho - x)$, the second multinomial logit choice weight
equals $1 - \mathrm{twoQueueLogit}(\theta, \rho, x)$. -/
theorem logitChoice_two_one_eq_twoQueueLogit (θ ρ x : ℝ) :
    logitChoice θ ![x, ρ - x] 1 = 1 - twoQueueLogit θ ρ x := by
  rw [(logitChoice_finTwo θ x (ρ - x)).2, ← twoQueueLogit_sub_symm θ ρ x, twoQueueLogit_def]
  have hsub : ρ - (ρ - x) = x := by ring
  rw [hsub, add_comm]

/-- Scalar one-step update map
$x \mapsto x e^{-\mu\Delta} + \frac{\lambda}{\mu} f(x) (1 - e^{-\mu\Delta})$
for the first queue on the invariant slice $q_1 + q_2 = \lambda / \mu$. -/
noncomputable def twoQueueStepMap (lam μ θ Δ x : ℝ) : ℝ :=
  x * Real.exp (-μ * Δ) + (lam / μ) * twoQueueLogit θ (lam / μ) x * (1 - Real.exp (-μ * Δ))

lemma twoQueueStepMap_def (lam μ θ Δ x : ℝ) :
    twoQueueStepMap lam μ θ Δ x =
      x * Real.exp (-μ * Δ) +
        (lam / μ) * twoQueueLogit θ (lam / μ) x * (1 - Real.exp (-μ * Δ)) := by rfl

@[simp, grind =]
lemma twoQueueStepMap_apply (lam μ θ Δ x : ℝ) :
    twoQueueStepMap lam μ θ Δ x =
      x * Real.exp (-μ * Δ) +
        (lam / μ) * twoQueueLogit θ (lam / μ) x * (1 - Real.exp (-μ * Δ)) := by rfl

/-- Evaluation of `twoQueueStepMap` at the symmetric equilibrium $(\lambda / \mu) / 2$. -/
theorem twoQueueStepMap_half_rho (lam μ θ Δ : ℝ) :
    twoQueueStepMap lam μ θ Δ ((lam / μ) / 2) = (lam / μ) / 2 := by
  rw [twoQueueStepMap_apply, twoQueueLogit_half_rho]
  ring

/-- Reflection symmetry of `twoQueueStepMap` across $(\lambda / \mu) / 2$:
evaluating at $(\lambda / \mu) - x$ reflects the output across $(\lambda / \mu) / 2$. -/
theorem twoQueueStepMap_sub_symm (lam μ θ Δ x : ℝ) :
    twoQueueStepMap lam μ θ Δ ((lam / μ) - x) = (lam / μ) - twoQueueStepMap lam μ θ Δ x := by
  rw [twoQueueStepMap_apply, twoQueueStepMap_apply, twoQueueLogit_sub_symm]
  ring

/-- On the invariant total-queue-length slice $(x, \lambda / \mu - x)$, the two-dimensional step
map `updatingQueueStep` reduces directly to `twoQueueStepMap`. -/
theorem updatingQueueStep_two_sum_rho (lam μ θ Δ x : ℝ) :
    updatingQueueStep lam μ θ Δ ![x, (lam / μ) - x] =
      ![twoQueueStepMap lam μ θ Δ x, (lam / μ) - twoQueueStepMap lam μ θ Δ x] := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, updatingQueueStep_apply,
      logitChoice_two_zero_eq_twoQueueLogit, twoQueueStepMap_apply]
  · rw [Fin.mk_one, updatingQueueStep_apply, logitChoice_two_one_eq_twoQueueLogit,
      twoQueueStepMap_apply]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Two-variable alternating nonlinear system relating the steady-state lower and upper queue
lengths $(L, U)$ across consecutive $\Delta$-intervals in the two-queue model. -/
def IsTwoQueueAlternatingPair (lam μ θ Δ L U : ℝ) : Prop :=
  L = U * Real.exp (-μ * Δ) +
      (lam / μ) * (Real.exp (-θ * U) / (Real.exp (-θ * U) + Real.exp (-θ * L))) *
        (1 - Real.exp (-μ * Δ)) ∧
    U = L * Real.exp (-μ * Δ) +
      (lam / μ) * (Real.exp (-θ * L) / (Real.exp (-θ * L) + Real.exp (-θ * U))) *
        (1 - Real.exp (-μ * Δ))

lemma isTwoQueueAlternatingPair_def (lam μ θ Δ L U : ℝ) :
    IsTwoQueueAlternatingPair lam μ θ Δ L U =
      (L = U * Real.exp (-μ * Δ) +
          (lam / μ) * (Real.exp (-θ * U) / (Real.exp (-θ * U) + Real.exp (-θ * L))) *
            (1 - Real.exp (-μ * Δ)) ∧
        U = L * Real.exp (-μ * Δ) +
          (lam / μ) * (Real.exp (-θ * L) / (Real.exp (-θ * L) + Real.exp (-θ * U))) *
            (1 - Real.exp (-μ * Δ))) := by rfl

@[simp, grind =]
lemma isTwoQueueAlternatingPair_iff {lam μ θ Δ L U : ℝ} :
    IsTwoQueueAlternatingPair lam μ θ Δ L U ↔
      L = U * Real.exp (-μ * Δ) +
          (lam / μ) * (Real.exp (-θ * U) / (Real.exp (-θ * U) + Real.exp (-θ * L))) *
            (1 - Real.exp (-μ * Δ)) ∧
        U = L * Real.exp (-μ * Δ) +
          (lam / μ) * (Real.exp (-θ * L) / (Real.exp (-θ * L) + Real.exp (-θ * U))) *
            (1 - Real.exp (-μ * Δ)) := by rfl

/-- Equivalence between `IsTwoQueueAlternatingPair` and mutual permutation of $(U, L)$ and $(L, U)$
under the discrete step map `updatingQueueStep`. -/
theorem isTwoQueueAlternatingPair_iff_updatingQueueStep {lam μ θ Δ L U : ℝ} :
    IsTwoQueueAlternatingPair lam μ θ Δ L U ↔
      updatingQueueStep lam μ θ Δ ![U, L] = ![L, U] ∧
        updatingQueueStep lam μ θ Δ ![L, U] = ![U, L] := by
  rw [isTwoQueueAlternatingPair_iff]
  constructor
  · rintro ⟨hL, hU⟩
    constructor
    · ext i
      fin_cases i
      · rw [Fin.zero_eta, updatingQueueStep_apply, (logitChoice_finTwo θ U L).1]
        simpa using hL.symm
      · rw [Fin.mk_one, updatingQueueStep_apply, (logitChoice_finTwo θ U L).2,
          add_comm (Real.exp (-θ * U))]
        simpa using hU.symm
    · ext i
      fin_cases i
      · rw [Fin.zero_eta, updatingQueueStep_apply, (logitChoice_finTwo θ L U).1]
        simpa using hU.symm
      · rw [Fin.mk_one, updatingQueueStep_apply, (logitChoice_finTwo θ L U).2,
          add_comm (Real.exp (-θ * L))]
        simpa using hL.symm
  · rintro ⟨h1, _⟩
    have h10 := congr_fun h1 0
    have h11 := congr_fun h1 1
    rw [updatingQueueStep_apply, (logitChoice_finTwo θ U L).1] at h10
    rw [updatingQueueStep_apply, (logitChoice_finTwo θ U L).2,
      add_comm (Real.exp (-θ * U))] at h11
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h10 h11
    exact ⟨h10.symm, h11.symm⟩

/-- Whenever $\mu \neq 0$ and $\Delta \neq 0$, the alternating pair $(L, U)$ is equivalent to the
conservation identity $L + U = \lambda / \mu$ together with the scalar fixed-point equation
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$. -/
theorem isTwoQueueAlternatingPair_iff_fixedPt {lam μ θ Δ L U : ℝ}
    (hμ : μ ≠ 0) (hΔ : Δ ≠ 0) :
    IsTwoQueueAlternatingPair lam μ θ Δ L U ↔
      L + U = lam / μ ∧ (lam / μ) - L = twoQueueStepMap lam μ θ Δ L := by
  have hem_ne : 1 - Real.exp (-μ * Δ) ≠ 0 := by
    intro h0
    have hexp : Real.exp (-μ * Δ) = Real.exp 0 := by
      rw [Real.exp_zero]
      linarith
    have hprod : -μ * Δ = 0 := Real.exp_injective hexp
    rcases mul_eq_zero.mp hprod with hneg | hΔ0
    · exact hμ (neg_eq_zero.mp hneg)
    · exact hΔ hΔ0
  constructor
  · intro hpair
    have hstep := (isTwoQueueAlternatingPair_iff_updatingQueueStep.mp hpair).1
    have hsum := sum_updatingQueueStep_sub_rho (N := 2) lam μ θ Δ ![U, L]
    rw [hstep] at hsum
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hsum
    have hfac : (L + U - lam / μ) * (1 - Real.exp (-μ * Δ)) = 0 := by
      linear_combination hsum
    have hLU : L + U = lam / μ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hem_ne)
    refine ⟨hLU, ?_⟩
    have hU_eq : U = (lam / μ) - L := by linarith
    have hU := (isTwoQueueAlternatingPair_iff.mp hpair).2
    rw [hU_eq] at hU
    rw [twoQueueStepMap_apply, twoQueueLogit_def]
    exact hU
  · rintro ⟨hLU, hfp⟩
    have hU_eq : U = (lam / μ) - L := by linarith
    rw [isTwoQueueAlternatingPair_iff_updatingQueueStep, hU_eq]
    have hsym := twoQueueStepMap_sub_symm lam μ θ Δ L
    constructor
    · have h0 : updatingQueueStep lam μ θ Δ ![(lam / μ) - L, L] =
          updatingQueueStep lam μ θ Δ ![(lam / μ) - L, (lam / μ) - ((lam / μ) - L)] := by
        congr 1
        ext i
        fin_cases i <;> simp
      rw [h0, updatingQueueStep_two_sum_rho, hsym, ← hfp]
      ext i
      fin_cases i <;> simp
    · rw [updatingQueueStep_two_sum_rho, ← hfp]
      ext i
      fin_cases i <;> simp

end TwoQueueStepAndAlternating

/-! ### 2. Difference-Coordinate Decoupling and Absence of Asymmetric 2-Cycles -/

section DifferenceCoordinate

/-- Scalar one-step evolution map
$\psi(d) = d e^{-\mu\Delta} - \frac{\lambda}{\mu} \tanh(\theta d / 2) (1 - e^{-\mu\Delta})$
for the queue-length difference $d = q_1 - q_2$ across one update interval. -/
noncomputable def twoQueueDiffStep (lam μ θ Δ d : ℝ) : ℝ :=
  d * Real.exp (-μ * Δ) - (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ))

lemma twoQueueDiffStep_def (lam μ θ Δ d : ℝ) :
    twoQueueDiffStep lam μ θ Δ d =
      d * Real.exp (-μ * Δ) -
        (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) := by rfl

@[simp, grind =]
lemma twoQueueDiffStep_apply (lam μ θ Δ d : ℝ) :
    twoQueueDiffStep lam μ θ Δ d =
      d * Real.exp (-μ * Δ) -
        (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) := by rfl

/-- Exact decoupling of the queue-length difference $x_0 - x_1$ under `updatingQueueStep` for any
two-queue state $x \in \mathbb{R}^2$ (even off the invariant sum slice). -/
theorem updatingQueueStep_two_diff (lam μ θ Δ : ℝ) (x : Fin 2 → ℝ) :
    updatingQueueStep lam μ θ Δ x 0 - updatingQueueStep lam μ θ Δ x 1 =
      twoQueueDiffStep lam μ θ Δ (x 0 - x 1) := by
  rw [updatingQueueStep_apply, updatingQueueStep_apply, logitChoice_apply, logitChoice_apply,
    Fin.sum_univ_two, twoQueueDiffStep_apply]
  set m : ℝ := -θ * (x 0 + x 1) / 2
  set u : ℝ := θ * (x 0 - x 1) / 2
  have hx0 : -θ * x 0 = m + -u := by dsimp only [m, u]; ring
  have hx1 : -θ * x 1 = m + u := by dsimp only [m, u]; ring
  have he0 : Real.exp (-θ * x 0) = Real.exp m * Real.exp (-u) := by rw [hx0, Real.exp_add]
  have he1 : Real.exp (-θ * x 1) = Real.exp m * Real.exp u := by rw [hx1, Real.exp_add]
  have hratio :
      Real.exp (-θ * x 0) / (Real.exp (-θ * x 0) + Real.exp (-θ * x 1)) -
          Real.exp (-θ * x 1) / (Real.exp (-θ * x 0) + Real.exp (-θ * x 1)) =
        -Real.tanh u := by
    rw [he0, he1, Real.tanh_eq]
    have hm : Real.exp m ≠ 0 := Real.exp_ne_zero m
    have hden1 : Real.exp m * Real.exp (-u) + Real.exp m * Real.exp u ≠ 0 := by positivity
    have hden2 : Real.exp u + Real.exp (-u) ≠ 0 := by positivity
    field_simp [hm, hden1, hden2]
    ring
  linear_combination (lam / μ) * (1 - Real.exp (-μ * Δ)) * hratio

/-- Oddness of the difference-coordinate step map `twoQueueDiffStep`. -/
theorem twoQueueDiffStep_neg (lam μ θ Δ d : ℝ) :
    twoQueueDiffStep lam μ θ Δ (-d) = -twoQueueDiffStep lam μ θ Δ d := by
  rw [twoQueueDiffStep_apply, twoQueueDiffStep_apply,
    show θ * (-d) / 2 = -(θ * d / 2) by ring, Real.tanh_neg]
  ring

private lemma hasDerivAt_twoQueueDiffStep (lam μ θ Δ c : ℝ) :
    HasDerivAt (twoQueueDiffStep lam μ θ Δ)
      (Real.exp (-μ * Δ) -
        (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ))) c := by
  have heq : twoQueueDiffStep lam μ θ Δ = fun d ↦
      d * Real.exp (-μ * Δ) - (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)) := by
    ext d; rw [twoQueueDiffStep_apply]
  rw [heq]
  have hd1 : HasDerivAt (fun d : ℝ ↦ d * Real.exp (-μ * Δ)) (Real.exp (-μ * Δ)) c := by
    simpa using (hasDerivAt_id c).mul_const (Real.exp (-μ * Δ))
  have hin : HasDerivAt (fun d : ℝ ↦ θ * d / 2) (θ / 2) c := by
    have h := ((hasDerivAt_id c).const_mul θ).div_const 2
    simpa using h
  have htanh : HasDerivAt (fun d : ℝ ↦ Real.tanh (θ * d / 2))
      ((1 / Real.cosh (θ * c / 2) ^ 2) * (θ / 2)) c := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_tanh (θ * c / 2)).comp c hin
  have hd2 : HasDerivAt
      (fun d : ℝ ↦ (lam / μ) * Real.tanh (θ * d / 2) * (1 - Real.exp (-μ * Δ)))
      ((lam / μ) * ((1 / Real.cosh (θ * c / 2) ^ 2) * (θ / 2)) * (1 - Real.exp (-μ * Δ))) c :=
    (htanh.const_mul (lam / μ)).mul_const (1 - Real.exp (-μ * Δ))
  convert hd1.sub hd2 using 1
  rw [one_div, inv_pow]
  ring

/-- Every period-$2$ point of `twoQueueDiffStep` (for $\lambda \ge 0$, $\mu > 0$, $\theta \ge 0$,
$\Delta > 0$) is anti-periodic ($\psi(d) = -d$), ruling out asymmetric $2$-cycles. -/
theorem twoQueueDiffStep_eq_neg_of_iter_two {lam μ θ Δ d : ℝ}
    (hlam : 0 ≤ lam) (hμ : 0 < μ) (hθ : 0 ≤ θ) (hΔ : 0 < Δ)
    (hiter : twoQueueDiffStep lam μ θ Δ (twoQueueDiffStep lam μ θ Δ d) = d) :
    twoQueueDiffStep lam μ θ Δ d = -d := by
  set ψ := twoQueueDiffStep lam μ θ Δ
  set y : ℝ := -ψ d
  have hψy : ψ y = -d := by
    change twoQueueDiffStep lam μ θ Δ (-twoQueueDiffStep lam μ θ Δ d) = -d
    rw [twoQueueDiffStep_neg]
    exact congrArg Neg.neg hiter
  have hdiff_eq : ψ d - ψ y = d - y := by
    rw [hψy]
    dsimp only [y]
    ring
  have hderiv_lt_one : ∀ c : ℝ, deriv ψ c < 1 := fun c ↦ by
    rw [(hasDerivAt_twoQueueDiffStep lam μ θ Δ c).deriv]
    have he_lt : Real.exp (-μ * Δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hnonneg : 0 ≤ (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 *
        (1 - Real.exp (-μ * Δ)) := by
      have hρ : 0 ≤ lam / μ := div_nonneg hlam hμ.le
      have hem : 0 ≤ 1 - Real.exp (-μ * Δ) := by linarith
      positivity
    linarith
  have hcont : Continuous ψ :=
    continuous_iff_continuousAt.mpr fun c ↦ (hasDerivAt_twoQueueDiffStep lam μ θ Δ c).continuousAt
  have hslope_absurd : ∀ {a b : ℝ}, a < b → ψ b - ψ a = b - a → False := by
    intro a b hab heq
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope ψ hab hcont.continuousOn fun z _ ↦
      (hasDerivAt_twoQueueDiffStep lam μ θ Δ z).differentiableAt.differentiableWithinAt
    rw [heq, div_self (sub_ne_zero.mpr hab.ne')] at hc
    linarith [hderiv_lt_one c]
  rcases lt_trichotomy d y with hdy | hdy | hyd
  · exact False.elim (hslope_absurd hdy (by linarith [hdiff_eq]))
  · dsimp only [y] at hdy
    linarith
  · exact False.elim (hslope_absurd hyd hdiff_eq)

/-- Algebraic equivalence between the scalar fixed-point equation
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$ and
anti-periodicity of `twoQueueDiffStep` at $d = (\lambda / \mu) - 2L$. -/
theorem sub_eq_twoQueueStepMap_iff_twoQueueDiffStep {lam μ θ Δ L : ℝ} :
    (lam / μ) - L = twoQueueStepMap lam μ θ Δ L ↔
      twoQueueDiffStep lam μ θ Δ ((lam / μ) - 2 * L) = -((lam / μ) - 2 * L) := by
  have hsum := updatingQueueStep_two_sum_rho lam μ θ Δ L
  have hdiff := updatingQueueStep_two_diff lam μ θ Δ ![L, (lam / μ) - L]
  rw [hsum] at hdiff
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hdiff
  have harg : L - ((lam / μ) - L) = -((lam / μ) - 2 * L) := by ring
  rw [harg, twoQueueDiffStep_neg] at hdiff
  constructor <;> intro h <;> linarith

end DifferenceCoordinate

/-! ### 3. Supercritical Bifurcation, Uniqueness, and Steady-State Amplitude -/

section BifurcationAndUniqueness

private lemma cosh_lt_cosh_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) :
    Real.cosh u < Real.cosh v := by
  obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope Real.cosh huv Real.continuous_cosh.continuousOn
    fun z _ ↦ (Real.hasDerivAt_cosh z).differentiableAt.differentiableWithinAt
  rw [(Real.hasDerivAt_cosh c).deriv, eq_div_iff (sub_pos.mpr huv).ne'] at hc
  have hc_pos : 0 < c := hu.trans_lt hc_mem.1
  have hsinh_pos : 0 < Real.sinh c := by
    rw [Real.sinh_eq]
    have hgt : 1 < Real.exp c := Real.one_lt_exp_iff.mpr hc_pos
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  nlinarith [sub_pos.mpr huv]

private noncomputable def antiPeriodicGap (lam μ θ Δ d : ℝ) : ℝ :=
  d + twoQueueDiffStep lam μ θ Δ d

private lemma hasDerivAt_antiPeriodicGap (lam μ θ Δ c : ℝ) :
    HasDerivAt (antiPeriodicGap lam μ θ Δ)
      (1 + Real.exp (-μ * Δ) -
        (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ))) c := by
  have h1 : HasDerivAt (fun d : ℝ ↦ d) 1 c := hasDerivAt_id c
  have hadd := h1.fun_add (hasDerivAt_twoQueueDiffStep lam μ θ Δ c)
  exact hadd.congr_deriv (by ring)

private lemma deriv_antiPeriodicGap_strictMonoOn {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) :
    StrictMonoOn (fun c ↦ 1 + Real.exp (-μ * Δ) -
      (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ)))
      (Ici (0 : ℝ)) := by
  intro a (ha : 0 ≤ a) b _ hab
  have hua : 0 ≤ θ * a / 2 := by positivity
  have hub : θ * a / 2 < θ * b / 2 := by nlinarith
  have hcosh_lt : Real.cosh (θ * a / 2) < Real.cosh (θ * b / 2) :=
    cosh_lt_cosh_of_nonneg hua hub
  have hinv_lt : (Real.cosh (θ * b / 2))⁻¹ < (Real.cosh (θ * a / 2))⁻¹ :=
    inv_strictAnti₀ (Real.cosh_pos _) hcosh_lt
  have hsq_lt : (Real.cosh (θ * b / 2))⁻¹ ^ 2 < (Real.cosh (θ * a / 2))⁻¹ ^ 2 :=
    pow_lt_pow_left₀ hinv_lt (inv_nonneg.mpr (Real.cosh_pos _).le) two_ne_zero
  have hcoef_pos : 0 < (lam / μ) * (θ / 2) * (1 - Real.exp (-μ * Δ)) := by
    have hρ : 0 < lam / μ := div_pos hlam hμ
    have hem : 0 < 1 - Real.exp (-μ * Δ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    positivity
  nlinarith

private lemma deriv_antiPeriodicGap_zero (lam μ θ Δ : ℝ) :
    1 + Real.exp (-μ * Δ) -
        (lam / μ) * (θ / 2) * (Real.cosh (θ * 0 / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ)) =
      transversalMultiplier lam μ θ Δ 2 + 1 := by
  rw [transversalMultiplier_apply, show θ * 0 / 2 = 0 by ring, Real.cosh_zero]
  push_cast
  ring

/-- Every real root $L$ of the two-queue fixed-point equation
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$ with
$\lambda, \mu, \Delta > 0$ lies strictly in $(0, \lambda / \mu)$. -/
theorem twoQueueFixedPt_mem_Ioo {lam μ θ Δ L : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (heq : (lam / μ) - L = twoQueueStepMap lam μ θ Δ L) :
    L ∈ Ioo 0 (lam / μ) := by
  rw [twoQueueStepMap_apply] at heq
  have hpos : 0 < L := exactFixedPt_pos hlam hμ hΔ heq
  have hsym := twoQueueStepMap_sub_symm lam μ θ Δ L
  rw [twoQueueStepMap_apply, twoQueueStepMap_apply] at hsym
  have heq' : (lam / μ) - ((lam / μ) - L) =
      ((lam / μ) - L) * Real.exp (-μ * Δ) +
        (lam / μ) * twoQueueLogit θ (lam / μ) ((lam / μ) - L) * (1 - Real.exp (-μ * Δ)) := by
    linarith
  have hpos' : 0 < (lam / μ) - L := exactFixedPt_pos hlam hμ hΔ heq'
  exact ⟨hpos, by linarith⟩

/-- Supercritical existence and uniqueness on $(-\infty, \rho / 2)$: when
$\lambda, \mu, \theta > 0$, $\lambda\theta / (2\mu) > 1$, and $\Delta > \Delta_{\mathrm{cr}}$, there
exists a unique solution $L < (\lambda / \mu) / 2$ to
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$. -/
theorem existsUnique_twoQueueFixedPt_Iio_half_rho {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    ∃! L : ℝ, L < (lam / μ) / 2 ∧ (lam / μ) - L = twoQueueStepMap lam μ θ Δ L := by
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  set g := antiPeriodicGap lam μ θ Δ
  set g' := fun c : ℝ ↦ 1 + Real.exp (-μ * Δ) -
    (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ))
  have hg0 : g 0 = 0 := by simp [g, antiPeriodicGap]
  have hg_cont : Continuous g :=
    continuous_iff_continuousAt.mpr fun c ↦ (hasDerivAt_antiPeriodicGap lam μ θ Δ c).continuousAt
  have hg'_zero_neg : g' 0 < 0 := by
    dsimp [g']
    rw [deriv_antiPeriodicGap_zero]
    linarith [(transversalMultiplier_lt_neg_one_iff hμ hcrit).mpr hΔ]
  have hg'_cont : Continuous g' := by
    refine (continuous_const.sub ?_)
    refine ((continuous_const.mul ?_).mul continuous_const)
    refine ((Real.continuous_cosh.comp
      ((continuous_const.mul continuous_id).div_const 2)).inv₀ ?_).pow 2
    intro x
    exact (Real.cosh_pos _).ne'
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.mp
    (hg'_cont.continuousAt.eventually (gt_mem_nhds hg'_zero_neg))
  set ρ := lam / μ
  have hρ : 0 < ρ := div_pos hlam hμ
  set d₁ : ℝ := min (δ / 2) (ρ / 2)
  have hd₁_pos : 0 < d₁ := lt_min (half_pos hδ_pos) (half_pos hρ)
  have hd₁_lt_ρ : d₁ < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hgd₁_neg : g d₁ < 0 := by
    obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope g hd₁_pos hg_cont.continuousOn fun z _ ↦
      (hasDerivAt_antiPeriodicGap lam μ θ Δ z).differentiableAt.differentiableWithinAt
    rw [(hasDerivAt_antiPeriodicGap lam μ θ Δ c).deriv] at hc
    simp only [hg0, sub_zero] at hc
    rw [eq_div_iff hd₁_pos.ne'] at hc
    have hc_dist : dist c 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
      have hc_le : d₁ ≤ δ / 2 := min_le_left _ _
      linarith [hc_mem.2, half_lt_self hδ_pos]
    have hgc_neg : g' c < 0 := hδ_lt hc_dist
    change g' c * d₁ = g d₁ at hc
    nlinarith
  have hgρ_pos : 0 < g ρ := by
    change 0 < ρ + (ρ * Real.exp (-μ * Δ) - ρ * Real.tanh (θ * ρ / 2) * (1 - Real.exp (-μ * Δ)))
    have htanh_lt : Real.tanh (θ * ρ / 2) < 1 := Real.tanh_lt_one _
    have hem_pos : 0 < 1 - Real.exp (-μ * Δ) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hexp_pos : 0 < Real.exp (-μ * Δ) := Real.exp_pos _
    have hmul_lt : ρ * Real.tanh (θ * ρ / 2) * (1 - Real.exp (-μ * Δ)) <
        ρ * 1 * (1 - Real.exp (-μ * Δ)) :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left htanh_lt hρ) hem_pos
    nlinarith
  obtain ⟨d₀, hd₀_mem, hgd₀⟩ :=
    intermediate_value_Icc hd₁_lt_ρ.le hg_cont.continuousOn ⟨hgd₁_neg.le, hgρ_pos.le⟩
  have hd₀_pos : 0 < d₀ := hd₁_pos.trans_le hd₀_mem.1
  have huniq_d : ∀ {a b : ℝ}, 0 < a → a < b → g a = 0 → g b = 0 → False := by
    intro a b ha hab hga hgb
    obtain ⟨c₁, hc₁_mem, hc₁⟩ := exists_deriv_eq_slope g ha hg_cont.continuousOn fun z _ ↦
      (hasDerivAt_antiPeriodicGap lam μ θ Δ z).differentiableAt.differentiableWithinAt
    obtain ⟨c₂, hc₂_mem, hc₂⟩ := exists_deriv_eq_slope g hab hg_cont.continuousOn fun z _ ↦
      (hasDerivAt_antiPeriodicGap lam μ θ Δ z).differentiableAt.differentiableWithinAt
    rw [(hasDerivAt_antiPeriodicGap lam μ θ Δ c₁).deriv, hga, hg0, sub_zero, zero_div] at hc₁
    rw [(hasDerivAt_antiPeriodicGap lam μ θ Δ c₂).deriv, hgb, hga, sub_self, zero_div] at hc₂
    have hlt := deriv_antiPeriodicGap_strictMonoOn hlam hμ hθ hΔ0
      (le_of_lt hc₁_mem.1) (le_of_lt (hc₁_mem.1.trans (hc₁_mem.2.trans hc₂_mem.1)))
      (hc₁_mem.2.trans hc₂_mem.1)
    change g' c₁ < g' c₂ at hlt
    change g' c₁ = 0 at hc₁
    change g' c₂ = 0 at hc₂
    linarith
  refine ⟨(ρ - d₀) / 2, ⟨by linarith, ?_⟩, ?_⟩
  · rw [sub_eq_twoQueueStepMap_iff_twoQueueDiffStep]
    have harg : ρ - 2 * ((ρ - d₀) / 2) = d₀ := by ring
    change twoQueueDiffStep lam μ θ Δ (ρ - 2 * ((ρ - d₀) / 2)) = -(ρ - 2 * ((ρ - d₀) / 2))
    rw [harg]
    change d₀ + twoQueueDiffStep lam μ θ Δ d₀ = 0 at hgd₀
    linarith
  · rintro L ⟨hL_lt, hL_eq⟩
    rw [sub_eq_twoQueueStepMap_iff_twoQueueDiffStep] at hL_eq
    set d := ρ - 2 * L
    have hd_pos : 0 < d := by dsimp only [d, ρ]; linarith
    have hgd : g d = 0 := by
      change d + twoQueueDiffStep lam μ θ Δ d = 0
      linarith
    have hd_eq : d = d₀ := by
      rcases lt_trichotomy d d₀ with hlt | heq | hgt
      · exact False.elim (huniq_d hd_pos hlt hgd hgd₀)
      · exact heq
      · exact False.elim (huniq_d hd₀_pos hgt hgd₀ hgd)
    dsimp only [d] at hd_eq
    linarith

/-- Subcritical and critical uniqueness: when $\lambda, \mu, \theta, \Delta > 0$ and either
$\lambda\theta / (2\mu) \le 1$ or $\Delta \le \Delta_{\mathrm{cr}}$, the symmetric equilibrium
$(\lambda / \mu) / 2$ is the unique real solution of
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$. -/
theorem twoQueueFixedPt_eq_half_rho_of_le {lam μ θ Δ L : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2) :
    (lam / μ) - L = twoQueueStepMap lam μ θ Δ L ↔ L = (lam / μ) / 2 := by
  constructor
  · intro heq
    rw [sub_eq_twoQueueStepMap_iff_twoQueueDiffStep] at heq
    set d := (lam / μ) - 2 * L
    have hg0_nn : 0 ≤ transversalMultiplier lam μ θ Δ 2 + 1 := by
      rcases le_or_gt (lam * θ / (μ * (2 : ℕ))) 1 with hle1 | hgt1
      · have habs := abs_transversalMultiplier_lt_one_of_le_one hμ hΔ (by positivity) hle1
        linarith [(abs_lt.mp habs).1]
      · rcases hsub with hle1 | hΔ_le
        · linarith
        · rcases hΔ_le.lt_or_eq with hΔ_lt | hΔ_eq
          · linarith [(neg_one_lt_transversalMultiplier_iff hμ hgt1).mpr hΔ_lt]
          · linarith [(transversalMultiplier_eq_neg_one_iff hμ hgt1).mpr hΔ_eq]
    have hg_pos_of_pos : ∀ {x : ℝ}, 0 < x → 0 < antiPeriodicGap lam μ θ Δ x := by
      intro x hx
      have hg_cont : Continuous (antiPeriodicGap lam μ θ Δ) :=
        continuous_iff_continuousAt.mpr fun c ↦
          (hasDerivAt_antiPeriodicGap lam μ θ Δ c).continuousAt
      obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope (antiPeriodicGap lam μ θ Δ) hx
        hg_cont.continuousOn fun z _ ↦
          (hasDerivAt_antiPeriodicGap lam μ θ Δ z).differentiableAt.differentiableWithinAt
      have hg0_val : antiPeriodicGap lam μ θ Δ 0 = 0 := by simp [antiPeriodicGap]
      rw [(hasDerivAt_antiPeriodicGap lam μ θ Δ c).deriv] at hc
      simp only [hg0_val, sub_zero] at hc
      rw [eq_div_iff hx.ne'] at hc
      have hmono := deriv_antiPeriodicGap_strictMonoOn hlam hμ hθ hΔ
        (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hc_mem.1) hc_mem.1
      dsimp only at hmono
      rw [deriv_antiPeriodicGap_zero] at hmono
      have hc_pos : 0 < 1 + Real.exp (-μ * Δ) -
          (lam / μ) * (θ / 2) * (Real.cosh (θ * c / 2))⁻¹ ^ 2 * (1 - Real.exp (-μ * Δ)) :=
        hg0_nn.trans_lt hmono
      nlinarith
    have hgd : antiPeriodicGap lam μ θ Δ d = 0 := by
      change d + twoQueueDiffStep lam μ θ Δ d = 0
      linarith
    rcases lt_trichotomy d 0 with hneg | hd0 | hpos
    · have hpos' : 0 < -d := by linarith
      have hg_neg : antiPeriodicGap lam μ θ Δ (-d) = 0 := by
        dsimp only [antiPeriodicGap]
        rw [twoQueueDiffStep_neg]
        change d + twoQueueDiffStep lam μ θ Δ d = 0 at hgd
        linarith
      linarith [hg_pos_of_pos hpos']
    · dsimp only [d] at hd0
      linarith
    · linarith [hg_pos_of_pos hpos]
  · rintro rfl
    rw [twoQueueStepMap_half_rho]
    ring

/-- In the supercritical regime ($\mu > 0$, $\lambda\theta / (2\mu) > 1$, and
$\Delta > \Delta_{\mathrm{cr}}$), the second-order Taylor fixed-point equation around the symmetric
equilibrium $\rho / 2$ admits only the trivial root $L = \rho / 2$ (zero amplitude). -/
theorem equilibriumTaylor_eq_half_rho_of_supercritical {lam μ θ Δ L : ℝ}
    (hμ : 0 < μ) (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    let ρ := lam / μ
    (ρ - L = L * Real.exp (-μ * Δ) +
      ρ * (twoQueueLogit θ ρ (ρ / 2) + deriv (twoQueueLogit θ ρ) (ρ / 2) * (L - ρ / 2) +
        ((deriv^[2] (twoQueueLogit θ ρ)) (ρ / 2) / 2) * (L - ρ / 2) ^ 2) *
        (1 - Real.exp (-μ * Δ))) ↔
      L = ρ / 2 := by
  intro ρ
  rw [deriv_twoQueueLogit, iteratedDeriv_two_twoQueueLogit]
  have hmult : transversalMultiplier lam μ θ Δ 2 < -1 :=
    (transversalMultiplier_lt_neg_one_iff hμ hcrit).mpr hΔ
  have hnoncrit : 1 + Real.exp (-μ * Δ) -
      (lam / μ) * (θ / 2) * (1 - Real.exp (-μ * Δ)) ≠ 0 := by
    have heq : 1 + Real.exp (-μ * Δ) - (lam / μ) * (θ / 2) * (1 - Real.exp (-μ * Δ)) =
        transversalMultiplier lam μ θ Δ 2 + 1 := by
      rw [transversalMultiplier_apply]; push_cast; ring
    linarith
  constructor
  · exact equilibriumLinearSol_eq_half_rho hnoncrit
  · rintro rfl
    rw [twoQueueLogit_half_rho, twoQueueLogitDeriv_half_rho, twoQueueLogitSecondDeriv_half_rho]
    ring

/-- Canonical two-queue steady-state minimum queue length $L^*$, defined as the infimum of all
solutions in $[0, (\lambda / \mu) / 2]$ of the scalar fixed-point equation
$(\lambda / \mu) - L = \mathrm{twoQueueStepMap}(\lambda, \mu, \theta, \Delta, L)$. -/
noncomputable def twoQueueSteadyStateMin (lam μ θ Δ : ℝ) : ℝ :=
  sInf {L ∈ Icc 0 ((lam / μ) / 2) | (lam / μ) - L = twoQueueStepMap lam μ θ Δ L}

lemma twoQueueSteadyStateMin_def (lam μ θ Δ : ℝ) :
    twoQueueSteadyStateMin lam μ θ Δ =
      sInf {L ∈ Icc 0 ((lam / μ) / 2) | (lam / μ) - L = twoQueueStepMap lam μ θ Δ L} := by rfl

/-- Canonical two-queue steady-state oscillation amplitude
$A = (\lambda / \mu) / 2 - L^*$. -/
noncomputable def twoQueueSteadyStateAmplitude (lam μ θ Δ : ℝ) : ℝ :=
  (lam / μ) / 2 - twoQueueSteadyStateMin lam μ θ Δ

lemma twoQueueSteadyStateAmplitude_def (lam μ θ Δ : ℝ) :
    twoQueueSteadyStateAmplitude lam μ θ Δ =
      (lam / μ) / 2 - twoQueueSteadyStateMin lam μ θ Δ := by rfl

/-- For $\lambda, \mu, \theta, \Delta > 0$ in the subcritical or critical regime
($\lambda\theta / (2\mu) \le 1$ or $\Delta \le \Delta_{\mathrm{cr}}$), `twoQueueSteadyStateMin`
equals the symmetric equilibrium $(\lambda / \mu) / 2$. -/
theorem twoQueueSteadyStateMin_eq_half_rho {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2) :
    twoQueueSteadyStateMin lam μ θ Δ = (lam / μ) / 2 := by
  rw [twoQueueSteadyStateMin_def]
  have hset : {L ∈ Icc 0 ((lam / μ) / 2) | (lam / μ) - L = twoQueueStepMap lam μ θ Δ L} =
      {(lam / μ) / 2} := by
    ext L
    simp only [mem_ofPred_eq, mem_Icc, mem_singleton_iff,
      twoQueueFixedPt_eq_half_rho_of_le hlam hμ hθ hΔ hsub]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨⟨by positivity, le_rfl⟩, rfl⟩
  rw [hset, csInf_singleton]

/-- For $\lambda, \mu, \theta, \Delta > 0$ in the subcritical or critical regime, the steady-state
oscillation amplitude is zero. -/
theorem twoQueueSteadyStateAmplitude_eq_zero {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2) :
    twoQueueSteadyStateAmplitude lam μ θ Δ = 0 := by
  rw [twoQueueSteadyStateAmplitude_def, twoQueueSteadyStateMin_eq_half_rho hlam hμ hθ hΔ hsub,
    sub_self]

/-- For all $\lambda, \mu, \theta, \Delta > 0$, `twoQueueSteadyStateMin` lies in
$[0, (\lambda / \mu) / 2]$ and solves the scalar fixed-point equation. -/
theorem twoQueueSteadyStateMin_mem_and_solves {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) :
    twoQueueSteadyStateMin lam μ θ Δ ∈ Icc 0 ((lam / μ) / 2) ∧
      (lam / μ) - twoQueueSteadyStateMin lam μ θ Δ =
        twoQueueStepMap lam μ θ Δ (twoQueueSteadyStateMin lam μ θ Δ) := by
  by_cases hsub : lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2
  · rw [twoQueueSteadyStateMin_eq_half_rho hlam hμ hθ hΔ hsub, twoQueueStepMap_half_rho]
    exact ⟨⟨by positivity, le_rfl⟩, by ring⟩
  · push Not at hsub
    obtain ⟨L₀, ⟨hL₀_lt, hL₀_eq⟩, hL₀_uniq⟩ :=
      existsUnique_twoQueueFixedPt_Iio_half_rho hlam hμ hθ hsub.1 hsub.2
    have hL₀_pos : 0 < L₀ := (twoQueueFixedPt_mem_Ioo hlam hμ hΔ hL₀_eq).1
    have hleast : IsLeast
        {L ∈ Icc 0 ((lam / μ) / 2) | (lam / μ) - L = twoQueueStepMap lam μ θ Δ L} L₀ := by
      refine ⟨⟨⟨hL₀_pos.le, hL₀_lt.le⟩, hL₀_eq⟩, ?_⟩
      rintro L ⟨⟨_, hL_le⟩, hL_eq⟩
      rcases hL_le.eq_or_lt with rfl | hL_lt
      · exact hL₀_lt.le
      · rw [hL₀_uniq L ⟨hL_lt, hL_eq⟩]
    rw [twoQueueSteadyStateMin_def, hleast.csInf_eq]
    exact ⟨⟨hL₀_pos.le, hL₀_lt.le⟩, hL₀_eq⟩

/-- For all $\lambda, \mu, \theta, \Delta > 0$, `twoQueueSteadyStateMin` is strictly positive. -/
theorem twoQueueSteadyStateMin_pos {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ) :
    0 < twoQueueSteadyStateMin lam μ θ Δ :=
  (twoQueueFixedPt_mem_Ioo hlam hμ hΔ (twoQueueSteadyStateMin_mem_and_solves hlam hμ hθ hΔ).2).1

/-- Any solution $L < (\lambda / \mu) / 2$ of the scalar fixed-point equation with
$\lambda, \mu, \theta, \Delta > 0$ coincides with `twoQueueSteadyStateMin`. -/
theorem eq_twoQueueSteadyStateMin_of_lt_half_rho {lam μ θ Δ L : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ) (hΔ : 0 < Δ)
    (hL : L < (lam / μ) / 2)
    (heq : (lam / μ) - L = twoQueueStepMap lam μ θ Δ L) :
    L = twoQueueSteadyStateMin lam μ θ Δ := by
  have hnot_sub : ¬ (lam * θ / (μ * (2 : ℕ)) ≤ 1 ∨ Δ ≤ criticalDelay lam μ θ 2) := by
    intro hsub
    have hhalf := (twoQueueFixedPt_eq_half_rho_of_le hlam hμ hθ hΔ hsub).mp heq
    linarith
  push Not at hnot_sub
  obtain ⟨L₀, ⟨hL₀_lt, hL₀_eq⟩, hL₀_uniq⟩ :=
    existsUnique_twoQueueFixedPt_Iio_half_rho hlam hμ hθ hnot_sub.1 hnot_sub.2
  have hL₀_pos : 0 < L₀ := (twoQueueFixedPt_mem_Ioo hlam hμ hΔ hL₀_eq).1
  have hleast : IsLeast
      {x ∈ Icc 0 ((lam / μ) / 2) | (lam / μ) - x = twoQueueStepMap lam μ θ Δ x} L₀ := by
    refine ⟨⟨⟨hL₀_pos.le, hL₀_lt.le⟩, hL₀_eq⟩, ?_⟩
    rintro x ⟨⟨_, hx_le⟩, hx_eq⟩
    rcases hx_le.eq_or_lt with rfl | hx_lt
    · exact hL₀_lt.le
    · rw [hL₀_uniq x ⟨hx_lt, hx_eq⟩]
  rw [twoQueueSteadyStateMin_def, hleast.csInf_eq]
  exact hL₀_uniq L ⟨hL, heq⟩

/-- In the supercritical regime ($\lambda\theta / (2\mu) > 1$ and $\Delta > \Delta_{\mathrm{cr}}$),
`twoQueueSteadyStateMin` is strictly below $(\lambda / \mu) / 2$. -/
theorem twoQueueSteadyStateMin_lt_half_rho {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    twoQueueSteadyStateMin lam μ θ Δ < (lam / μ) / 2 := by
  have hΔ0 : 0 < Δ := (criticalDelay_pos hμ hcrit).trans hΔ
  obtain ⟨L₀, ⟨hL₀_lt, hL₀_eq⟩, _⟩ :=
    existsUnique_twoQueueFixedPt_Iio_half_rho hlam hμ hθ hcrit hΔ
  rw [← eq_twoQueueSteadyStateMin_of_lt_half_rho hlam hμ hθ hΔ0 hL₀_lt hL₀_eq]
  exact hL₀_lt

/-- In the supercritical regime ($\lambda\theta / (2\mu) > 1$ and $\Delta > \Delta_{\mathrm{cr}}$),
the steady-state oscillation amplitude `twoQueueSteadyStateAmplitude` is strictly positive. -/
theorem twoQueueSteadyStateAmplitude_pos {lam μ θ Δ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) (hθ : 0 < θ)
    (hcrit : 1 < lam * θ / (μ * (2 : ℕ))) (hΔ : criticalDelay lam μ θ 2 < Δ) :
    0 < twoQueueSteadyStateAmplitude lam μ θ Δ := by
  rw [twoQueueSteadyStateAmplitude_def]
  linarith [twoQueueSteadyStateMin_lt_half_rho hlam hμ hθ hcrit hΔ]

end BifurcationAndUniqueness

end Papers.arxiv_2104_13350
