module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannah Scanlon and John Gemmer, "Epidemic Conditions with Temporary Link Deactivation on a
Network SIR Disease Model", arXiv:2107.10940 (v1, 2021-07-22), https://arxiv.org/abs/2107.10940.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2107_10940.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Classic Compartment Models, Pairwise SIS Reduction, and Moment Closure Derivation

Formalizes the classical baseline epidemiological models and background derivations from
Scanlon and Gemmer (`arXiv:2107.10940v1`, 2021-07-22):

1. **Appendix moment closure derivation**: algebraic derivation of `momentClosure k ab bc b`
   from conditional edge-type proportions and ordered edge-pair counting around a center node.
2. **Classic 3-compartment SIR model**: state space `SIRState`, vector field `classicSIRField`,
   basic reproduction number `classicR0`, total population conservation, `C^∞` regularity,
   maximal ODE solutions, exact first and second derivatives, and the `I₀ → 0` normalized
   velocity and acceleration limits at `classicSIRInit I₀`, together with a concrete ODE
   solution counterexample showing `ddot I(0) > 0` for `classicR0 β γ < 1`.
3. **Classic 2-compartment SIS model**: state space `SISState`, vector field `classicSISField`,
   and population conservation.
4. **Static-network pairwise SIS 5-ODE model**: unclosed and moment-closed 5-ODE systems,
   node and undirected edge conservation, and exact reduction to `classicSISField` under the
   well-mixed closure `[SI] = S * I`.

## Main declarations

- **Appendix moment closure**: `Papers.arxiv_2107_10940.appendix_momentClosure_derivation`.
- **Classic SIR model**: `Papers.arxiv_2107_10940.SIRIndex`,
  `Papers.arxiv_2107_10940.SIRState`, `Papers.arxiv_2107_10940.classicSIRField`,
  `Papers.arxiv_2107_10940.classicR0`, `Papers.arxiv_2107_10940.classicSIRField_sum_eq_zero`,
  `Papers.arxiv_2107_10940.classicSIR_total_eq_const`,
  `Papers.arxiv_2107_10940.contDiff_classicSIRField`,
  `Papers.arxiv_2107_10940.classicSIR_exists_maximalSolution`,
  `Papers.arxiv_2107_10940.classicSIR_hasDerivAt_S`,
  `Papers.arxiv_2107_10940.classicSIR_hasDerivAt_I`,
  `Papers.arxiv_2107_10940.classicSIR_hasDerivAt_R`,
  `Papers.arxiv_2107_10940.classicSIR_hasDerivAt_deriv_S`,
  `Papers.arxiv_2107_10940.classicSIR_hasDerivAt_deriv_I`,
  `Papers.arxiv_2107_10940.classicSIRInit`, `Papers.arxiv_2107_10940.classicSIRInitDerivI`,
  `Papers.arxiv_2107_10940.classicSIRInitSecondDerivS`,
  `Papers.arxiv_2107_10940.classicSIRInitSecondDerivI`,
  `Papers.arxiv_2107_10940.tendsto_classicSIR_initDerivI_div`,
  `Papers.arxiv_2107_10940.tendsto_classicSIR_initSecondDerivS_div`,
  `Papers.arxiv_2107_10940.tendsto_classicSIR_initSecondDerivI_div`,
  `Papers.arxiv_2107_10940.classicSIR_initSecondDerivI_limit_nonneg`,
  `Papers.arxiv_2107_10940.classicSIR_initSecondDerivI_limit_pos_iff`,
  `Papers.arxiv_2107_10940.classicSIR_counterexample_secondDerivI_pos_of_R0_lt_one`.
- **Classic SIS model**: `Papers.arxiv_2107_10940.SISIndex`,
  `Papers.arxiv_2107_10940.SISState`, `Papers.arxiv_2107_10940.classicSISField`,
  `Papers.arxiv_2107_10940.classicSISField_sum_eq_zero`.
- **Pairwise SIS 5-ODE model**: `Papers.arxiv_2107_10940.PairwiseSISIndex`,
  `Papers.arxiv_2107_10940.PairwiseSISState`,
  `Papers.arxiv_2107_10940.pairwiseSISUnclosedField`,
  `Papers.arxiv_2107_10940.pairwiseSISClosedField`,
  `Papers.arxiv_2107_10940.pairwiseSISUnclosedField_nodes_sum_eq_zero`,
  `Papers.arxiv_2107_10940.pairwiseSISUnclosedField_edges_sum_eq_zero`,
  `Papers.arxiv_2107_10940.pairwiseSIS_wellMixed_reduces_to_classicSIS`.

## Source correspondence

- Classic SIR ODEs: Section 1.1, Eq. (1).
- Classic SIS ODEs: Section 1.1, Eq. (2).
- Classic basic reproduction number `R₀ = β / γ`: Section 1.1.
- Static-network pairwise SIS 5-ODE system and well-mixed reduction: Section 1.2, Equation (3).
- Moment closure derivation: Equation (4) and Appendix.
- Statement regarding `R₀ = 1` and sign changes of `\dot{I}(0)` and `\ddot{I}(0)`: Section 4.

## Formalization Notes

- Section 4 states that in the standard SIR model, `R₀ = 1` is the condition in which both
  `\dot{I}(0)` and `\ddot{I}(0)` change sign. As established by
  `tendsto_classicSIR_initSecondDerivI_div`, the `I₀ → 0` normalized initial acceleration
  `lim_{I₀ → 0} I₀⁻¹ \ddot{I}(0) = (β - γ)²` is nonnegative and strictly positive whenever
  `classicR0 β γ ≠ 1` (touching `0` at `R₀ = 1` without changing sign), and
  `classicSIR_counterexample_secondDerivI_pos_of_R0_lt_one` constructs an explicit solution with
  `classicR0 β γ = 1 / 2 < 1`, `\dot{I}(0) < 0`, and `\ddot{I}(0) > 0`.
-/

@[expose] public section

namespace Papers.arxiv_2107_10940

open Filter Topology

/-! ### 1. Moment closure counting derivation -/

/-- Algebraic counting derivation of the pairwise moment closure: around a node of status `B` in
a network with average degree `k ≠ 0` and `b ≠ 0` nodes of status `B`, the expected proportions of
incident `[AB]` and `[BC]` edges are `ab / (k * b)` and `bc / (k * b)`. Multiplying the product
`(ab / (k * b)) * (bc / (k * b))` by the `k * (k - 1)` ordered pairs of distinct neighbors of a
`B`-node and by `b` recovers `momentClosure k ab bc b`. -/
theorem appendix_momentClosure_derivation (ab bc : ℝ) {k b : ℝ} (hk : k ≠ 0) (hb : b ≠ 0) :
    k * (k - 1) * (ab / (k * b)) * (bc / (k * b)) * b = momentClosure k ab bc b := by
  rw [momentClosure_def]
  field_simp

/-! ### 2. Classic 3-compartment SIR model and initial acceleration analysis -/

/-- The 3 compartments of the classic SIR ODE model (`S`, `I`, `R`). -/
inductive SIRIndex : Type
  /-- Susceptible fraction/count (`S`). -/
  | S
  /-- Infected fraction/count (`I`). -/
  | I
  /-- Recovered fraction/count (`R`). -/
  | R
  deriving DecidableEq

/-- Finite enumeration of the 3 classic SIR compartments. -/
instance instFintypeSIRIndex : Fintype SIRIndex where
  elems := ⟨([.S, .I, .R] : List SIRIndex), by decide⟩
  complete c := by cases c <;> decide

/-- 3-dimensional Euclidean state space for the classic SIR model. -/
abbrev SIRState := EuclideanSpace ℝ SIRIndex

/-- There are 3 compartments in the classic SIR model. -/
@[simp]
theorem card_SIRIndex : Fintype.card SIRIndex = 3 := rfl

/-- Vector field of the classic 3-compartment SIR ODE system with infection rate `β` and recovery
rate `γ`. -/
noncomputable def classicSIRField (β γ : ℝ) (x : SIRState) : SIRState :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => -β * x .S * x .I
    | .I => β * x .S * x .I - γ * x .I
    | .R => γ * x .I

theorem classicSIRField_def (β γ : ℝ) (x : SIRState) :
    classicSIRField β γ x = WithLp.toLp 2 (fun c ↦ match c with
      | .S => -β * x .S * x .I
      | .I => β * x .S * x .I - γ * x .I
      | .R => γ * x .I) :=
  rfl

@[simp, grind =]
theorem classicSIRField_S (β γ : ℝ) (x : SIRState) :
    classicSIRField β γ x .S = -β * x .S * x .I := rfl

@[simp, grind =]
theorem classicSIRField_I (β γ : ℝ) (x : SIRState) :
    classicSIRField β γ x .I = β * x .S * x .I - γ * x .I := rfl

@[simp, grind =]
theorem classicSIRField_R (β γ : ℝ) (x : SIRState) :
    classicSIRField β γ x .R = γ * x .I := rfl

/-- Basic reproduction number `R₀ = β / γ` of the classic SIR and SIS compartment models. -/
noncomputable def classicR0 (β γ : ℝ) : ℝ :=
  β / γ

theorem classicR0_def (β γ : ℝ) : classicR0 β γ = β / γ := rfl

/-- The components of `classicSIRField` sum identically to `0`, reflecting conservation of total
population. -/
theorem classicSIRField_sum_eq_zero (β γ : ℝ) (x : SIRState) :
    classicSIRField β γ x .S + classicSIRField β γ x .I + classicSIRField β γ x .R = 0 := by
  simp only [classicSIRField_S, classicSIRField_I, classicSIRField_R]
  ring

/-- Derivative of the `S`-component along a classic SIR ODE solution at `t`. -/
theorem classicSIR_hasDerivAt_S {β γ t : ℝ} {z : ℝ → SIRState}
    (hz : HasDerivAt z (classicSIRField β γ (z t)) t) :
    HasDerivAt (fun s ↦ z s .S) (-β * z t .S * z t .I) t := by
  let projS : SIRState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .S
  have h : HasDerivAt (fun s ↦ z s .S) (projS (classicSIRField β γ (z t))) t :=
    projS.hasFDerivAt.comp_hasDerivAt t hz
  simpa only [projS, EuclideanSpace.coe_proj, classicSIRField_S] using h

/-- Derivative of the `I`-component along a classic SIR ODE solution at `t`. -/
theorem classicSIR_hasDerivAt_I {β γ t : ℝ} {z : ℝ → SIRState}
    (hz : HasDerivAt z (classicSIRField β γ (z t)) t) :
    HasDerivAt (fun s ↦ z s .I) (β * z t .S * z t .I - γ * z t .I) t := by
  let projI : SIRState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .I
  have h : HasDerivAt (fun s ↦ z s .I) (projI (classicSIRField β γ (z t))) t :=
    projI.hasFDerivAt.comp_hasDerivAt t hz
  simpa only [projI, EuclideanSpace.coe_proj, classicSIRField_I] using h

/-- Derivative of the `R`-component along a classic SIR ODE solution at `t`. -/
theorem classicSIR_hasDerivAt_R {β γ t : ℝ} {z : ℝ → SIRState}
    (hz : HasDerivAt z (classicSIRField β γ (z t)) t) :
    HasDerivAt (fun s ↦ z s .R) (γ * z t .I) t := by
  let projR : SIRState →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .R
  have h : HasDerivAt (fun s ↦ z s .R) (projR (classicSIRField β γ (z t))) t :=
    projR.hasFDerivAt.comp_hasDerivAt t hz
  simpa only [projR, EuclideanSpace.coe_proj, classicSIRField_R] using h

/-- Total population `S + I + R` is conserved along any solution of the classic SIR ODE on an
order-connected set `J`. -/
theorem classicSIR_total_eq_const {β γ t₀ : ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    {z : ℝ → SIRState} (hz : ∀ t ∈ J, HasDerivAt z (classicSIRField β γ (z t)) t) :
    ∀ t ∈ J, z t .S + z t .I + z t .R = z t₀ .S + z t₀ .I + z t₀ .R := by
  intro t ht
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  · let f : ℝ → ℝ := fun s ↦ z s .S + z s .I + z s .R
    have hsub : Set.Icc (min t₀ t) (max t₀ t) ⊆ J := fun s hs ↦
      hJ.uIcc_subset ht₀ ht (by simpa [Set.uIcc] using hs)
    have hdiff : DifferentiableOn ℝ f (Set.Icc (min t₀ t) (max t₀ t)) := fun s hs ↦ by
      have hzs := hz s (hsub hs)
      have hS := classicSIR_hasDerivAt_S hzs
      have hI := classicSIR_hasDerivAt_I hzs
      have hR := classicSIR_hasDerivAt_R hzs
      exact ((hS.add hI).add hR).differentiableAt.differentiableWithinAt
    have hzero :
        ∀ s ∈ Set.Icc (min t₀ t) (max t₀ t),
          fderivWithin ℝ f (Set.Icc (min t₀ t) (max t₀ t)) s = 0 := fun s hs ↦ by
      have hzs := hz s (hsub hs)
      have hS := classicSIR_hasDerivAt_S hzs
      have hI := classicSIR_hasDerivAt_I hzs
      have hR := classicSIR_hasDerivAt_R hzs
      have hsum : HasDerivAt f 0 s := by
        have hadd := (hS.add hI).add hR
        have hzero_val : (-β * z s .S * z s .I + (β * z s .S * z s .I - γ * z s .I) +
            γ * z s .I) = 0 := by ring
        rwa [hzero_val] at hadd
      have hf := hsum.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc (min_lt_max.mpr hne.symm) s hs)
      simpa only [ContinuousLinearMap.toSpanSingleton_zero] using hf
    exact (convex_Icc (min t₀ t) (max t₀ t)).is_const_of_fderivWithin_eq_zero hdiff hzero
      ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩

/-- The classic SIR vector field is `C^∞` on `SIRState`. -/
theorem contDiff_classicSIRField (β γ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (classicSIRField β γ) := by
  have hS : ContDiff ℝ (⊤ : ℕ∞) (fun x : SIRState ↦ -β * x .S * x .I) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .S).contDiff).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .I).contDiff)
  have hI : ContDiff ℝ (⊤ : ℕ∞) (fun x : SIRState ↦ β * x .S * x .I - γ * x .I) :=
    ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .S).contDiff).mul
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .I).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .I).contDiff)
  have hR : ContDiff ℝ (⊤ : ℕ∞) (fun x : SIRState ↦ γ * x .I) :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := SIRIndex) .I).contDiff
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : SIRState ↦ fun c : SIRIndex ↦ match c with
      | .S => -β * x .S * x .I
      | .I => β * x .S * x .I - γ * x .I
      | .R => γ * x .I) :=
    contDiff_pi.mpr fun c ↦ match c with
      | .S => hS
      | .I => hI
      | .R => hR
  have heq : classicSIRField β γ =
      (EuclideanSpace.equiv SIRIndex ℝ).symm ∘
        (fun x : SIRState ↦ fun c : SIRIndex ↦ match c with
          | .S => -β * x .S * x .I
          | .I => β * x .S * x .I - γ * x .I
          | .R => γ * x .I) := by
    ext x c
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv SIRIndex ℝ).symm.contDiff.comp hpi

/-- Existence and uniqueness of a maximal open-interval solution to the classic SIR ODE
starting from any initial state `x₀`. -/
theorem classicSIR_exists_maximalSolution (β γ : ℝ) (x₀ : SIRState) :
    ∃ (J : Set ℝ) (z : ℝ → SIRState),
      IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ z 0 = x₀ ∧
      (∀ t ∈ J, HasDerivAt z (classicSIRField β γ (z t)) t) ∧
      (∀ (I : Set ℝ) (w : ℝ → SIRState), IsOpen I → I.OrdConnected → (0 : ℝ) ∈ I → w 0 = x₀ →
        (∀ t ∈ I, HasDerivAt w (classicSIRField β γ (w t)) t) → I ⊆ J ∧ Set.EqOn w z I) := by
  obtain ⟨J, z, hJ_open, hJ_ord, h0J, hz0, hz_sol, huniq, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ
      (((contDiff_classicSIRField β γ).of_le (by simp)).contDiffOn) (Set.mem_univ x₀)
  refine ⟨J, z, hJ_open, hJ_ord, h0J, hz0, fun t ht ↦ (hz_sol t ht).2, ?_⟩
  intro I w hI_open hI_ord h0I hw0 hw
  exact huniq I w hI_open hI_ord h0I hw0 fun t ht ↦ ⟨Set.mem_univ _, hw t ht⟩

/-- Exact second derivative formula for the `S`-component along a classic SIR ODE solution on an
open set `J`. -/
theorem classicSIR_hasDerivAt_deriv_S {β γ : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {z : ℝ → SIRState} (hz : ∀ s ∈ J, HasDerivAt z (classicSIRField β γ (z s)) s)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv fun s ↦ z s .S)
      (-β * (classicSIRField β γ (z t) .S * z t .I + z t .S * classicSIRField β γ (z t) .I))
      t := by
  have hS : HasDerivAt (fun s ↦ z s .S) (classicSIRField β γ (z t) .S) t := by
    simpa only [classicSIRField_S] using classicSIR_hasDerivAt_S (hz t ht)
  have hI : HasDerivAt (fun s ↦ z s .I) (classicSIRField β γ (z t) .I) t := by
    simpa only [classicSIRField_I] using classicSIR_hasDerivAt_I (hz t ht)
  have hprod :
      HasDerivAt (fun s ↦ -β * z s .S * z s .I)
        (-β * (classicSIRField β γ (z t) .S * z t .I + z t .S * classicSIRField β γ (z t) .I))
        t := by
    have h1 := ((hS.const_mul (-β)).mul hI)
    convert h1 using 1
    ring
  have hev : (deriv fun s ↦ z s .S) =ᶠ[𝓝 t] fun s ↦ -β * z s .S * z s .I := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (classicSIR_hasDerivAt_S (hz s hs)).deriv
  exact hprod.congr_of_eventuallyEq hev

/-- Exact second derivative formula for the `I`-component along a classic SIR ODE solution on an
open set `J`. -/
theorem classicSIR_hasDerivAt_deriv_I {β γ : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {z : ℝ → SIRState} (hz : ∀ s ∈ J, HasDerivAt z (classicSIRField β γ (z s)) s)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivAt (deriv fun s ↦ z s .I)
      (β * (classicSIRField β γ (z t) .S * z t .I + z t .S * classicSIRField β γ (z t) .I) -
        γ * classicSIRField β γ (z t) .I)
      t := by
  have hS : HasDerivAt (fun s ↦ z s .S) (classicSIRField β γ (z t) .S) t := by
    simpa only [classicSIRField_S] using classicSIR_hasDerivAt_S (hz t ht)
  have hI : HasDerivAt (fun s ↦ z s .I) (classicSIRField β γ (z t) .I) t := by
    simpa only [classicSIRField_I] using classicSIR_hasDerivAt_I (hz t ht)
  have hprod :
      HasDerivAt (fun s ↦ β * z s .S * z s .I - γ * z s .I)
        (β * (classicSIRField β γ (z t) .S * z t .I + z t .S * classicSIRField β γ (z t) .I) -
          γ * classicSIRField β γ (z t) .I)
        t := by
    have h1 := ((hS.const_mul β).mul hI).sub (hI.const_mul γ)
    convert h1 using 1
    ring
  have hev : (deriv fun s ↦ z s .I) =ᶠ[𝓝 t] fun s ↦ β * z s .S * z s .I - γ * z s .I := by
    filter_upwards [hJ.mem_nhds ht] with s hs
    exact (classicSIR_hasDerivAt_I (hz s hs)).deriv
  exact hprod.congr_of_eventuallyEq hev

/-- Normalized initial condition `(1 - I₀, I₀, 0)` for the classic SIR model. -/
noncomputable def classicSIRInit (I₀ : ℝ) : SIRState :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => 1 - I₀
    | .I => I₀
    | .R => 0

theorem classicSIRInit_def (I₀ : ℝ) :
    classicSIRInit I₀ = WithLp.toLp 2 (fun c ↦ match c with
      | .S => 1 - I₀
      | .I => I₀
      | .R => 0) :=
  rfl

@[simp, grind =] theorem classicSIRInit_S (I₀ : ℝ) : classicSIRInit I₀ .S = 1 - I₀ := rfl
@[simp, grind =] theorem classicSIRInit_I (I₀ : ℝ) : classicSIRInit I₀ .I = I₀ := rfl
@[simp, grind =] theorem classicSIRInit_R (I₀ : ℝ) : classicSIRInit I₀ .R = 0 := rfl

/-- The normalized initial state `classicSIRInit I₀` has total population `1`. -/
theorem classicSIRInit_sum_eq_one (I₀ : ℝ) :
    classicSIRInit I₀ .S + classicSIRInit I₀ .I + classicSIRInit I₀ .R = 1 := by
  simp only [classicSIRInit_S, classicSIRInit_I, classicSIRInit_R]
  ring

/-- Closed-form initial velocity `\dot{I}(0) = (β (1 - I₀) - γ) I₀` at `classicSIRInit I₀`. -/
noncomputable def classicSIRInitDerivI (β γ I₀ : ℝ) : ℝ :=
  (β * (1 - I₀) - γ) * I₀

theorem classicSIRInitDerivI_def (β γ I₀ : ℝ) :
    classicSIRInitDerivI β γ I₀ = (β * (1 - I₀) - γ) * I₀ :=
  rfl

/-- Closed-form initial acceleration `\ddot{S}(0)` at `classicSIRInit I₀`. -/
noncomputable def classicSIRInitSecondDerivS (β γ I₀ : ℝ) : ℝ :=
  -β * I₀ * (-β * (1 - I₀) * I₀ + (1 - I₀) * (β * (1 - I₀) - γ))

theorem classicSIRInitSecondDerivS_def (β γ I₀ : ℝ) :
    classicSIRInitSecondDerivS β γ I₀ =
      -β * I₀ * (-β * (1 - I₀) * I₀ + (1 - I₀) * (β * (1 - I₀) - γ)) :=
  rfl

/-- Closed-form initial acceleration `\ddot{I}(0)` at `classicSIRInit I₀`. -/
noncomputable def classicSIRInitSecondDerivI (β γ I₀ : ℝ) : ℝ :=
  I₀ * (-β ^ 2 * (1 - I₀) * I₀ + (β * (1 - I₀) - γ) ^ 2)

theorem classicSIRInitSecondDerivI_def (β γ I₀ : ℝ) :
    classicSIRInitSecondDerivI β γ I₀ =
      I₀ * (-β ^ 2 * (1 - I₀) * I₀ + (β * (1 - I₀) - γ) ^ 2) :=
  rfl

/-- At `t = 0`, any classic SIR solution starting at `classicSIRInit I₀` has infected velocity
equal to `classicSIRInitDerivI β γ I₀`. -/
theorem classicSIR_deriv_I_at_zero {β γ I₀ : ℝ} {z : ℝ → SIRState}
    (hz0 : z 0 = classicSIRInit I₀)
    (hz : HasDerivAt z (classicSIRField β γ (z 0)) 0) :
    deriv (fun s ↦ z s .I) 0 = classicSIRInitDerivI β γ I₀ := by
  rw [(classicSIR_hasDerivAt_I hz).deriv, hz0, classicSIRInitDerivI_def]
  simp only [classicSIRInit_S, classicSIRInit_I]
  ring

/-- At `t = 0`, any classic SIR solution on an open neighborhood of `0` starting at
`classicSIRInit I₀` has susceptible acceleration equal to `classicSIRInitSecondDerivS β γ I₀`. -/
theorem classicSIR_secondDeriv_S_at_zero {β γ I₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    {z : ℝ → SIRState} (hz0 : z 0 = classicSIRInit I₀)
    (hz : ∀ s ∈ J, HasDerivAt z (classicSIRField β γ (z s)) s) :
    deriv (deriv fun s ↦ z s .S) 0 = classicSIRInitSecondDerivS β γ I₀ := by
  rw [(classicSIR_hasDerivAt_deriv_S hJ hz h0).deriv, hz0, classicSIRInitSecondDerivS_def]
  simp only [classicSIRField_S, classicSIRField_I, classicSIRInit_S, classicSIRInit_I]
  ring

/-- At `t = 0`, any classic SIR solution on an open neighborhood of `0` starting at
`classicSIRInit I₀` has infected acceleration equal to `classicSIRInitSecondDerivI β γ I₀`. -/
theorem classicSIR_secondDeriv_I_at_zero {β γ I₀ : ℝ} {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    {z : ℝ → SIRState} (hz0 : z 0 = classicSIRInit I₀)
    (hz : ∀ s ∈ J, HasDerivAt z (classicSIRField β γ (z s)) s) :
    deriv (deriv fun s ↦ z s .I) 0 = classicSIRInitSecondDerivI β γ I₀ := by
  rw [(classicSIR_hasDerivAt_deriv_I hJ hz h0).deriv, hz0, classicSIRInitSecondDerivI_def]
  simp only [classicSIRField_S, classicSIRField_I, classicSIRInit_S, classicSIRInit_I]
  ring

/-- Limit of the normalized initial infected velocity `I₀⁻¹ \dot{I}(0)` as `I₀ → 0` is `β - γ`. -/
theorem tendsto_classicSIR_initDerivI_div (β γ : ℝ) :
    Tendsto (fun I₀ ↦ classicSIRInitDerivI β γ I₀ / I₀) (𝓝[≠] 0) (𝓝 (β - γ)) := by
  have hcont : Continuous (fun I₀ : ℝ ↦ β * (1 - I₀) - γ) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).sub continuous_const
  have htend : Tendsto (fun I₀ : ℝ ↦ β * (1 - I₀) - γ) (𝓝[≠] 0) (𝓝 (β - γ)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
      (hcont.continuousAt (x := (0 : ℝ))))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I₀ hI₀
  have hne : I₀ ≠ 0 := hI₀
  rw [classicSIRInitDerivI_def]
  field_simp

/-- For `γ > 0`, `β - γ > 0` holds if and only if `classicR0 β γ > 1`. -/
theorem sub_pos_iff_one_lt_classicR0 (β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < β - γ ↔ 1 < classicR0 β γ := by
  rw [classicR0_def, one_lt_div hγ, sub_pos]

/-- For `γ > 0`, `β - γ < 0` holds if and only if `classicR0 β γ < 1`. -/
theorem sub_neg_iff_classicR0_lt_one (β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    β - γ < 0 ↔ classicR0 β γ < 1 := by
  rw [classicR0_def, div_lt_one hγ, sub_neg]

/-- Limit of the normalized initial susceptible acceleration `I₀⁻¹ \ddot{S}(0)` as `I₀ → 0` is
`-β * (β - γ)`. -/
theorem tendsto_classicSIR_initSecondDerivS_div (β γ : ℝ) :
    Tendsto (fun I₀ ↦ classicSIRInitSecondDerivS β γ I₀ / I₀)
      (𝓝[≠] 0) (𝓝 (-β * (β - γ))) := by
  let g : ℝ → ℝ := fun I₀ ↦ -β * (-β * (1 - I₀) * I₀ + (1 - I₀) * (β * (1 - I₀) - γ))
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have htend : Tendsto g (𝓝[≠] 0) (𝓝 (-β * (β - γ))) := by
    simpa [g] using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
      (hcont.continuousAt (x := (0 : ℝ))))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I₀ hI₀
  have hne : I₀ ≠ 0 := hI₀
  rw [classicSIRInitSecondDerivS_def]
  dsimp only [g]
  field_simp

/-- For `β > 0` and `γ > 0`, `-β * (β - γ) < 0` holds if and only if `classicR0 β γ > 1`. -/
theorem neg_mul_sub_neg_iff_one_lt_classicR0 {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    -β * (β - γ) < 0 ↔ 1 < classicR0 β γ := by
  rw [← sub_pos_iff_one_lt_classicR0 β hγ, neg_mul, neg_lt_zero]
  exact mul_pos_iff_of_pos_left hβ

/-- For `β > 0` and `γ > 0`, `-β * (β - γ) > 0` holds if and only if `classicR0 β γ < 1`. -/
theorem neg_mul_sub_pos_iff_classicR0_lt_one {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < -β * (β - γ) ↔ classicR0 β γ < 1 := by
  rw [← sub_neg_iff_classicR0_lt_one β hγ, neg_mul, neg_pos, mul_neg_iff]
  constructor
  · rintro (⟨-, h2⟩ | ⟨h1, -⟩)
    · exact h2
    · exact False.elim (hβ.not_gt h1)
  · intro h
    exact Or.inl ⟨hβ, h⟩

/-- Limit of the normalized initial infected acceleration `I₀⁻¹ \ddot{I}(0)` as `I₀ → 0` is
`(β - γ) ^ 2`. -/
theorem tendsto_classicSIR_initSecondDerivI_div (β γ : ℝ) :
    Tendsto (fun I₀ ↦ classicSIRInitSecondDerivI β γ I₀ / I₀)
      (𝓝[≠] 0) (𝓝 ((β - γ) ^ 2)) := by
  let g : ℝ → ℝ := fun I₀ ↦ -β ^ 2 * (1 - I₀) * I₀ + (β * (1 - I₀) - γ) ^ 2
  have hcont : Continuous g := by
    dsimp only [g]
    fun_prop
  have htend : Tendsto g (𝓝[≠] 0) (𝓝 ((β - γ) ^ 2)) := by
    simpa [g] using (tendsto_nhdsWithin_of_tendsto_nhds (s := ({0}ᶜ : Set ℝ))
      (hcont.continuousAt (x := (0 : ℝ))))
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with I₀ hI₀
  have hne : I₀ ≠ 0 := hI₀
  rw [classicSIRInitSecondDerivI_def]
  dsimp only [g]
  field_simp

/-- The limit `(β - γ) ^ 2` of `I₀⁻¹ \ddot{I}(0)` is always nonnegative. -/
theorem classicSIR_initSecondDerivI_limit_nonneg (β γ : ℝ) : 0 ≤ (β - γ) ^ 2 :=
  sq_nonneg (β - γ)

/-- For `γ > 0`, the limit `(β - γ) ^ 2` of `I₀⁻¹ \ddot{I}(0)` is strictly positive if and only
if `classicR0 β γ ≠ 1`, so `\ddot{I}(0)` does not change sign across `R₀ = 1`. -/
theorem classicSIR_initSecondDerivI_limit_pos_iff (β : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 < (β - γ) ^ 2 ↔ classicR0 β γ ≠ 1 := by
  rw [sq_pos_iff, sub_ne_zero, classicR0_def]
  exact not_iff_not.mpr (div_eq_one_iff_eq hγ.ne').symm

/-- Concrete classic SIR ODE solution counterexample for `β = 1 / 10`, `γ = 1 / 5`,
`I₀ = 1 / 100`: here `classicR0 β γ = 1 / 2 < 1` and `\dot{I}(0) < 0`, yet `\ddot{I}(0) > 0`,
demonstrating that `\ddot{I}(0)` does not change sign at `R₀ = 1`. -/
theorem classicSIR_counterexample_secondDerivI_pos_of_R0_lt_one :
    let β : ℝ := 1 / 10
    let γ : ℝ := 1 / 5
    let I₀ : ℝ := 1 / 100
    0 < β ∧ 0 < γ ∧ 0 < I₀ ∧ I₀ < 1 ∧ classicR0 β γ = 1 / 2 ∧ classicR0 β γ < 1 ∧
      ∃ (J : Set ℝ) (z : ℝ → SIRState),
        IsOpen J ∧ J.OrdConnected ∧ (0 : ℝ) ∈ J ∧ z 0 = classicSIRInit I₀ ∧
        (∀ t ∈ J, HasDerivAt z (classicSIRField β γ (z t)) t) ∧
        deriv (fun s ↦ z s .I) 0 < 0 ∧
        0 < deriv (deriv (fun s ↦ z s .I)) 0 := by
  intro β γ I₀
  have hR0 : classicR0 β γ = 1 / 2 := by
    rw [classicR0_def]
    norm_num [β, γ]
  refine ⟨by norm_num [β], by norm_num [γ], by norm_num [I₀], by norm_num [I₀], hR0,
    by linarith, ?_⟩
  obtain ⟨J, z, hJ_open, hJ_ord, h0J, hz0, hz, -⟩ :=
    classicSIR_exists_maximalSolution β γ (classicSIRInit I₀)
  refine ⟨J, z, hJ_open, hJ_ord, h0J, hz0, hz, ?_, ?_⟩
  · rw [classicSIR_deriv_I_at_zero hz0 (hz 0 h0J), classicSIRInitDerivI_def]
    norm_num [β, γ, I₀]
  · rw [classicSIR_secondDeriv_I_at_zero hJ_open h0J hz0 hz, classicSIRInitSecondDerivI_def]
    norm_num [β, γ, I₀]

/-! ### 3. Classic 2-compartment SIS model -/

/-- The 2 compartments of the classic SIS ODE model (`S`, `I`). -/
inductive SISIndex : Type
  /-- Susceptible fraction/count (`S`). -/
  | S
  /-- Infected fraction/count (`I`). -/
  | I
  deriving DecidableEq

/-- Finite enumeration of the 2 classic SIS compartments. -/
instance instFintypeSISIndex : Fintype SISIndex where
  elems := ⟨([.S, .I] : List SISIndex), by decide⟩
  complete c := by cases c <;> decide

/-- 2-dimensional Euclidean state space for the classic SIS model. -/
abbrev SISState := EuclideanSpace ℝ SISIndex

/-- There are 2 compartments in the classic SIS model. -/
@[simp]
theorem card_SISIndex : Fintype.card SISIndex = 2 := rfl

/-- Vector field of the classic 2-compartment SIS ODE system with infection rate `β` and recovery
rate `γ`. -/
noncomputable def classicSISField (β γ : ℝ) (x : SISState) : SISState :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => -β * x .S * x .I + γ * x .I
    | .I => β * x .S * x .I - γ * x .I

theorem classicSISField_def (β γ : ℝ) (x : SISState) :
    classicSISField β γ x = WithLp.toLp 2 (fun c ↦ match c with
      | .S => -β * x .S * x .I + γ * x .I
      | .I => β * x .S * x .I - γ * x .I) :=
  rfl

@[simp, grind =]
theorem classicSISField_S (β γ : ℝ) (x : SISState) :
    classicSISField β γ x .S = -β * x .S * x .I + γ * x .I := rfl

@[simp, grind =]
theorem classicSISField_I (β γ : ℝ) (x : SISState) :
    classicSISField β γ x .I = β * x .S * x .I - γ * x .I := rfl

/-- The components of `classicSISField` sum identically to `0`, reflecting conservation of total
population. -/
theorem classicSISField_sum_eq_zero (β γ : ℝ) (x : SISState) :
    classicSISField β γ x .S + classicSISField β γ x .I = 0 := by
  simp only [classicSISField_S, classicSISField_I]
  ring

/-! ### 4. Static-network pairwise SIS 5-ODE model and well-mixed reduction -/

/-- The 5 compartments of the static-network pairwise SIS ODE model (`S`, `I`, `[SS]`, `[SI]`,
`[II]`). -/
inductive PairwiseSISIndex : Type
  /-- Susceptible nodes (`S`). -/
  | S
  /-- Infected nodes (`I`). -/
  | I
  /-- Susceptible-susceptible edges (`[SS]`). -/
  | SS
  /-- Susceptible-infected edges (`[SI]`). -/
  | SI
  /-- Infected-infected edges (`[II]`). -/
  | II
  deriving DecidableEq

/-- Finite enumeration of the 5 pairwise SIS compartments. -/
instance instFintypePairwiseSISIndex : Fintype PairwiseSISIndex where
  elems := ⟨([.S, .I, .SS, .SI, .II] : List PairwiseSISIndex), by decide⟩
  complete c := by cases c <;> decide

/-- 5-dimensional Euclidean state space for the static-network pairwise SIS ODE model. -/
abbrev PairwiseSISState := EuclideanSpace ℝ PairwiseSISIndex

/-- There are 5 compartments in the pairwise SIS ODE model. -/
@[simp]
theorem card_pairwiseSISIndex : Fintype.card PairwiseSISIndex = 5 := rfl

/-- Unclosed 5-ODE vector field of the static-network pairwise SIS model, driven by infection
rate `β`, recovery rate `γ`, and triple-link quantities `tSSI` (`[SSI]`) and `tISI` (`[ISI]`). -/
noncomputable def pairwiseSISUnclosedField (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    PairwiseSISState :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => -β * x .SI + γ * x .I
    | .I => β * x .SI - γ * x .I
    | .SS => γ * x .SI - β * tSSI
    | .SI => β * (tSSI - x .SI - tISI) - γ * (x .SI - 2 * x .II)
    | .II => β * (x .SI + tISI) - 2 * γ * x .II

theorem pairwiseSISUnclosedField_def (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x = WithLp.toLp 2 (fun c ↦ match c with
      | .S => -β * x .SI + γ * x .I
      | .I => β * x .SI - γ * x .I
      | .SS => γ * x .SI - β * tSSI
      | .SI => β * (tSSI - x .SI - tISI) - γ * (x .SI - 2 * x .II)
      | .II => β * (x .SI + tISI) - 2 * γ * x .II) :=
  rfl

@[simp, grind =]
theorem pairwiseSISUnclosedField_S (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .S = -β * x .SI + γ * x .I := rfl

@[simp, grind =]
theorem pairwiseSISUnclosedField_I (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .I = β * x .SI - γ * x .I := rfl

@[simp, grind =]
theorem pairwiseSISUnclosedField_SS (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .SS = γ * x .SI - β * tSSI := rfl

@[simp, grind =]
theorem pairwiseSISUnclosedField_SI (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .SI =
      β * (tSSI - x .SI - tISI) - γ * (x .SI - 2 * x .II) :=
  rfl

@[simp, grind =]
theorem pairwiseSISUnclosedField_II (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .II = β * (x .SI + tISI) - 2 * γ * x .II := rfl

/-- Moment-closed 5-ODE vector field of the static-network pairwise SIS model, closing `[SSI]`
and `[ISI]` via `momentClosure` at average degree `k`. -/
noncomputable def pairwiseSISClosedField (β γ k : ℝ) (x : PairwiseSISState) :
    PairwiseSISState :=
  pairwiseSISUnclosedField β γ
    (momentClosure k (x .SS) (x .SI) (x .S))
    (momentClosure k (x .SI) (x .SI) (x .S))
    x

theorem pairwiseSISClosedField_def (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x =
      pairwiseSISUnclosedField β γ
        (momentClosure k (x .SS) (x .SI) (x .S))
        (momentClosure k (x .SI) (x .SI) (x .S))
        x :=
  rfl

@[simp, grind =]
theorem pairwiseSISClosedField_S (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .S = -β * x .SI + γ * x .I := rfl

@[simp, grind =]
theorem pairwiseSISClosedField_I (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .I = β * x .SI - γ * x .I := rfl

@[simp, grind =]
theorem pairwiseSISClosedField_SS (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .SS =
      γ * x .SI - β * momentClosure k (x .SS) (x .SI) (x .S) :=
  rfl

@[simp, grind =]
theorem pairwiseSISClosedField_SI (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .SI =
      β * (momentClosure k (x .SS) (x .SI) (x .S) - x .SI -
        momentClosure k (x .SI) (x .SI) (x .S)) - γ * (x .SI - 2 * x .II) :=
  rfl

@[simp, grind =]
theorem pairwiseSISClosedField_II (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .II =
      β * (x .SI + momentClosure k (x .SI) (x .SI) (x .S)) - 2 * γ * x .II :=
  rfl

/-- Total node density `S + I` is conserved by `pairwiseSISUnclosedField`. -/
theorem pairwiseSISUnclosedField_nodes_sum_eq_zero (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .S +
      pairwiseSISUnclosedField β γ tSSI tISI x .I = 0 := by
  simp only [pairwiseSISUnclosedField_S, pairwiseSISUnclosedField_I]
  ring

/-- Total node density `S + I` is conserved by `pairwiseSISClosedField`. -/
theorem pairwiseSISClosedField_nodes_sum_eq_zero (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .S + pairwiseSISClosedField β γ k x .I = 0 :=
  pairwiseSISUnclosedField_nodes_sum_eq_zero β γ _ _ x

/-- Total edge density `[SS] + [SI] + [II]` is conserved by `pairwiseSISUnclosedField`. -/
theorem pairwiseSISUnclosedField_edges_sum_eq_zero (β γ tSSI tISI : ℝ) (x : PairwiseSISState) :
    pairwiseSISUnclosedField β γ tSSI tISI x .SS +
      pairwiseSISUnclosedField β γ tSSI tISI x .SI +
      pairwiseSISUnclosedField β γ tSSI tISI x .II = 0 := by
  simp only [pairwiseSISUnclosedField_SS, pairwiseSISUnclosedField_SI, pairwiseSISUnclosedField_II]
  ring

/-- Total edge density `[SS] + [SI] + [II]` is conserved by `pairwiseSISClosedField`. -/
theorem pairwiseSISClosedField_edges_sum_eq_zero (β γ k : ℝ) (x : PairwiseSISState) :
    pairwiseSISClosedField β γ k x .SS + pairwiseSISClosedField β γ k x .SI +
      pairwiseSISClosedField β γ k x .II = 0 :=
  pairwiseSISUnclosedField_edges_sum_eq_zero β γ _ _ x

/-- Under the well-mixed closure `[SI] = S * I`, the node components of
`pairwiseSISUnclosedField` reduce identically to `classicSISField`. -/
theorem pairwiseSIS_wellMixed_reduces_to_classicSIS
    (β γ tSSI tISI : ℝ) {x : PairwiseSISState} (hwm : x .SI = x .S * x .I) :
    let y : SISState := WithLp.toLp 2 fun i ↦ match i with | .S => x .S | .I => x .I
    pairwiseSISUnclosedField β γ tSSI tISI x .S = classicSISField β γ y .S ∧
      pairwiseSISUnclosedField β γ tSSI tISI x .I = classicSISField β γ y .I := by
  intro y
  constructor <;> simp [y, hwm, mul_assoc]

end Papers.arxiv_2107_10940
