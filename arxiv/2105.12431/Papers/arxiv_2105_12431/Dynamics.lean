module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kordonis, Athanasios-Rafail Lagos,
   George P. Papavassilopoulos, "Dynamic Games of Social Distancing during an Epidemic: Analysis
   of Asymmetric Solutions", arXiv:2105.12431 (v1), https://arxiv.org/abs/2105.12431. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12431.Model
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Individual Infection Dynamics, Saturated Step Field, and Cost Equivalence

This module formalizes the individual compartment SIR/SIRD ODE system
(equations (1)–(2)), the continuous-time payoff equivalence
(equations (3) and (6)), and the saturated $L^1([0,1),\mathbb{R}^2)$
step vector field of Appendix A.1 (equations (20)–(21)) of
`arXiv:2105.12431v1`:

- `satB`, `clampUnit`, and `satBound`: the saturation map $\mathrm{sat}_B(z) = \max(\min(z, B), -B)$
  with bound $B = r u_M^2 + \max_j \alpha_j$, unit-interval clamping, and $1$-Lipschitz bounds.
- `satStepField` and `lipschitzWith_satStepField`: the Banach-space step vector field
  $f_k : L^1([0, 1), \mathbb{R}^2) \to L^1([0, 1), \mathbb{R}^2)$
  (equation (21)) and its global Lipschitz bound
  $L = 4 r u_M^2 + \max_j \alpha_j$.
- `IsIndividualDynamicsSol`, `stepPublicDensity`, `integrableOn_I_mul_act`,
  `integrableOn_I_mul_evalAction`: solution predicate with integrability and step-density
  continuity well-posedness conditions for equations (1)–(2).
- `terminal_susceptible_eq`, `terminal_susceptible_deviation_eq`, `contPayoff`,
  `contPayoff_eq_playerCost`, `contPayoff_deviation_eq_playerCost`, and
  `gronwall_integral_eq_zero`: closed-form terminal susceptible identities, equivalence between
  payoff (3) and `playerCost` (6), and scalar Gronwall lemma.

## Main declarations

- `Papers.arxiv_2105_12431.satB`, `Papers.arxiv_2105_12431.clampUnit`,
  `Papers.arxiv_2105_12431.satBound`, `Papers.arxiv_2105_12431.lipschitzWith_satB`:
  saturation nonlinearities and bounds.
- `Papers.arxiv_2105_12431.unitAgentMeasure`, `Papers.arxiv_2105_12431.satStepField`,
  `Papers.arxiv_2105_12431.lipschitzWith_satStepField`: $L^1([0,1),\mathbb{R}^2)$ step field.
- `Papers.arxiv_2105_12431.IsIndividualDynamicsSol`,
  `Papers.arxiv_2105_12431.stepPublicDensity`,
  `Papers.arxiv_2105_12431.integrableOn_I_mul_evalAction`: continuum ODE solution predicate
  and integrability guards.
- `Papers.arxiv_2105_12431.contPayoff`, `Papers.arxiv_2105_12431.terminal_susceptible_eq`,
  `Papers.arxiv_2105_12431.contPayoff_eq_playerCost`,
  `Papers.arxiv_2105_12431.contPayoff_deviation_eq_playerCost`,
  `Papers.arxiv_2105_12431.gronwall_integral_eq_zero`: continuous-time payoff, terminal
  susceptible identity, and Gronwall helper.

## Source correspondence

- Equations (1)–(3) and (6) (`dynamicGame_.tex:167-198`): `IsIndividualDynamicsSol`,
  `contPayoff`, `terminal_susceptible_eq`, `contPayoff_eq_playerCost`.
- Appendix A.1 (`dynamicGame_.tex:587-610`):
  `satB`, `clampUnit`, `satBound`, `satStepField`, `lipschitzWith_satStepField`.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_12431

private lemma prod_norm_le_add (p : ℝ × ℝ) : ‖p‖ ≤ ‖p.1‖ + ‖p.2‖ :=
  max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)

private lemma fst_norm_le_prod (p : ℝ × ℝ) : ‖p.1‖ ≤ ‖p‖ :=
  le_max_left _ _

private lemma snd_norm_le_prod (p : ℝ × ℝ) : ‖p.2‖ ≤ ‖p‖ :=
  le_max_right _ _

public section

/-- Saturation function $\mathrm{sat}_B(z) = \max(\min(z, B), -B)$
(`\eqref{individual_dynamics_sat}`). -/
@[expose] def satB (B z : ℝ) : ℝ :=
  max (min z B) (-B)

/-- Definitional equality for `satB`. -/
lemma satB_def (B z : ℝ) : satB B z = max (min z B) (-B) :=
  rfl

/-- When $\lvert z \rvert \le B$, $\mathrm{sat}_B(z) = z$. -/
lemma satB_eq_self_of_abs_le {B z : ℝ} (hz : |z| ≤ B) : satB B z = z := by
  rw [abs_le] at hz
  simp [satB, min_eq_left hz.2, max_eq_left hz.1]

/-- When $0 \le B$, $\lvert \mathrm{sat}_B(z) \rvert \le B$ for every $z \in \mathbb{R}$. -/
lemma abs_satB_le {B : ℝ} (hB : 0 ≤ B) (z : ℝ) : |satB B z| ≤ B := by
  rw [abs_le]
  refine ⟨le_max_right _ _, max_le ?_ (by linarith)⟩
  exact min_le_right z B

/-- `satB B` is $1$-Lipschitz on $\mathbb{R}$. -/
lemma lipschitzWith_satB (B : ℝ) : LipschitzWith 1 (satB B) := by
  convert (LipschitzWith.id.const_max (-B)).comp (LipschitzWith.id.const_min B) using 1
  · exact (one_mul 1).symm
  · ext z
    simp [satB, max_comm, min_comm]

/-- Clamp a real number to $[0, 1]$ so the saturated step vector field is globally Lipschitz on
all of $L^1([0, 1), \mathbb{R}^2)$ while coinciding identically with `\eqref{individual_dynamics}`
on the invariant $[0, 1]^2$ state set (`\label{ProofExistenceDE}`). -/
@[expose] def clampUnit (z : ℝ) : ℝ :=
  max (min z 1) 0

/-- Definitional equality for `clampUnit`. -/
lemma clampUnit_def (z : ℝ) : clampUnit z = max (min z 1) 0 :=
  rfl

/-- `0 ≤ clampUnit z` for every $z \in \mathbb{R}$. -/
lemma clampUnit_nonneg (z : ℝ) : 0 ≤ clampUnit z :=
  le_max_right _ _

/-- `clampUnit z ≤ 1` for every $z \in \mathbb{R}$. -/
lemma clampUnit_le_one (z : ℝ) : clampUnit z ≤ 1 :=
  max_le (min_le_right z 1) zero_le_one

/-- `|clampUnit z| ≤ 1` for every $z \in \mathbb{R}$. -/
lemma abs_clampUnit_le_one (z : ℝ) : |clampUnit z| ≤ 1 :=
  abs_le.mpr ⟨by linarith [clampUnit_nonneg z], clampUnit_le_one z⟩

/-- When $z \in [0, 1]$, `clampUnit z = z`. -/
lemma clampUnit_eq_self {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : clampUnit z = z := by
  simp [clampUnit, min_eq_left hz1, max_eq_left hz0]

/-- `clampUnit` is $1$-Lipschitz on $\mathbb{R}$. -/
lemma lipschitzWith_clampUnit : LipschitzWith 1 clampUnit := by
  convert (LipschitzWith.id.const_max 0).comp (LipschitzWith.id.const_min 1) using 1
  · exact (one_mul 1).symm
  · ext z
    simp [clampUnit, max_comm, min_comm]

/-- Saturation threshold $B = r u_M^2 + \max_j \alpha_j > 0$ (`\label{ProofExistenceDE}`). -/
noncomputable def satBound (P : GameParams) : ℝ :=
  P.r * P.u_M ^ 2 + Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α

/-- Strict positivity of `satBound P`. -/
lemma satBound_pos (P : GameParams) : 0 < satBound P := by
  have h1 : 0 < P.r * P.u_M ^ 2 := mul_pos P.hr (sq_pos_of_pos (lt_trans P.hum P.hu_lt))
  have h2 : 0 < Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α :=
    lt_of_lt_of_le (P.hα_pos ⟨0, P.hM⟩)
      (Finset.le_sup' P.α (Finset.mem_univ (⟨0, P.hM⟩ : Fin P.M)))
  exact add_pos h1 h2

/-- Every type's removal rate $\alpha_j$ is bounded above by `satBound P`. -/
lemma α_le_satBound (P : GameParams) (j : Fin P.M) : P.α j ≤ satBound P := by
  have h1 : 0 ≤ P.r * P.u_M ^ 2 := mul_nonneg (le_of_lt P.hr) (sq_nonneg _)
  have h2 : P.α j ≤ Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α :=
    Finset.le_sup' P.α (Finset.mem_univ j)
  dsimp only [satBound]
  linarith

/-- The quadratic infection bound $r u_M^2$ is bounded above by `satBound P`. -/
lemma r_mul_u_M_sq_le_satBound (P : GameParams) : P.r * P.u_M ^ 2 ≤ satBound P := by
  have hα : 0 ≤ Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α :=
    le_trans (le_of_lt (P.hα_pos ⟨0, P.hM⟩))
      (Finset.le_sup' P.α (Finset.mem_univ (⟨0, P.hM⟩ : Fin P.M)))
  dsimp only [satBound]
  linarith

/-- Global Lipschitz constant $L = 4 r u_M^2 + \max_j \alpha_j > 0$ for the
$L^1([0,1), \mathbb{R}^2)$ step vector field $f_k$ (`\eqref{individual_dynamics_sat_compact}`). -/
noncomputable def stepLipschitzConst (P : GameParams) : ℝ≥0 :=
  ⟨4 * P.r * P.u_M ^ 2 + Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α, by
    have hr0 : 0 ≤ P.r := le_of_lt P.hr
    have hu0 : 0 ≤ P.u_M := le_of_lt (lt_trans P.hum P.hu_lt)
    have h1 : 0 ≤ 4 * P.r * P.u_M ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) hr0) (sq_nonneg _)
    have h2 : 0 ≤ Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α :=
      le_trans (le_of_lt (P.hα_pos ⟨0, P.hM⟩))
        (Finset.le_sup' P.α (Finset.mem_univ (⟨0, P.hM⟩ : Fin P.M)))
    linarith⟩

/-- Lebesgue measure restricted to the agent space $[0, 1)$. -/
noncomputable def unitAgentMeasure : Measure ℝ :=
  volume.restrict (Ico (0 : ℝ) 1)

/-- Definitional equality for `unitAgentMeasure`. -/
lemma unitAgentMeasure_def : unitAgentMeasure = volume.restrict (Ico (0 : ℝ) 1) := by
  rfl

/-- `unitAgentMeasure` is a probability measure on $\mathbb{R}$ supported on $[0, 1)$. -/
instance : IsProbabilityMeasure unitAgentMeasure where
  measure_univ := by
    simp [unitAgentMeasure, Real.volume_Ico]

/-- Pointwise saturated vector field on interval $k$:
$f_k(x)(i) = (\mathrm{sat}_B(-r u^i_k \tilde{S}^i \mathcal{M}_k x),\
\mathrm{sat}_B(r u^i_k \tilde{S}^i \mathcal{M}_k x - \alpha^i I^i))$
where $\tilde{S}^i = \mathrm{clamp}_{[0,1]}(S^i)$ and
$\mathcal{M}_k x = \int_{[0, 1)} \mathrm{clamp}_{[0,1]}(I^i) u^i_k \, \mu(di)$
(`\eqref{individual_dynamics_sat_compact}`). -/
noncomputable def satStepFun (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    (x : ℝ → ℝ × ℝ) (i : ℝ) : ℝ × ℝ :=
  let Mk : ℝ := ∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k
  (satB (satBound P) (-P.r * prof.act i k * clampUnit (x i).1 * Mk),
    satB (satBound P) (P.r * prof.act i k * clampUnit (x i).1 * Mk - P.αAgent i * (x i).2))

/-- Definitional expansion of `satStepFun`. -/
lemma satStepFun_def (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    (x : ℝ → ℝ × ℝ) (i : ℝ) :
    satStepFun P prof k x i =
      (satB (satBound P) (-P.r * prof.act i k * clampUnit (x i).1 *
          ∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k),
        satB (satBound P) (P.r * prof.act i k * clampUnit (x i).1 *
            (∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k) -
          P.αAgent i * (x i).2)) := by
  rfl

/-- For any measurable $x : \mathbb{R} \to \mathbb{R}^2$, `satStepFun P prof k x` is measurable
and uniformly bounded by `2 * satBound P`, hence belongs to $L^1([0, 1), \mathbb{R}^2)$. -/
lemma memLp_satStepFun (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    {x : ℝ → ℝ × ℝ} (hx : AEStronglyMeasurable x unitAgentMeasure) :
    MemLp (satStepFun P prof k x) 1 unitAgentMeasure := by
  have hB : 0 ≤ satBound P := le_of_lt (satBound_pos P)
  have hact_meas : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  have hclamp1 : AEStronglyMeasurable (fun i ↦ clampUnit (x i).1) unitAgentMeasure :=
    lipschitzWith_clampUnit.continuous.comp_aestronglyMeasurable
      (continuous_fst.comp_aestronglyMeasurable hx)
  have h1 : AEStronglyMeasurable (fun i ↦ satB (satBound P)
      (-P.r * prof.act i k * clampUnit (x i).1 *
        ∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k))
      unitAgentMeasure := by
    refine (lipschitzWith_satB (satBound P)).continuous.comp_aestronglyMeasurable ?_
    exact (((measurable_const.mul hact_meas).aestronglyMeasurable).mul hclamp1).mul
      aestronglyMeasurable_const
  have h2 : AEStronglyMeasurable (fun i ↦ satB (satBound P)
      (P.r * prof.act i k * clampUnit (x i).1 *
          (∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k) -
        P.αAgent i * (x i).2)) unitAgentMeasure := by
    have hsub : AEStronglyMeasurable (fun i ↦
        P.r * prof.act i k * clampUnit (x i).1 *
            (∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k) -
          P.αAgent i * (x i).2) unitAgentMeasure :=
      ((((measurable_const.mul hact_meas).aestronglyMeasurable).mul hclamp1).mul
          aestronglyMeasurable_const).sub
        (P.measurable_αAgent.aestronglyMeasurable.mul
          (continuous_snd.comp_aestronglyMeasurable hx))
    exact (lipschitzWith_satB (satBound P)).continuous.comp_aestronglyMeasurable hsub
  refine MemLp.of_bound (h1.prodMk h2) (satBound P + satBound P) ?_
  filter_upwards with i
  have hb1 := abs_satB_le hB (-P.r * prof.act i k * clampUnit (x i).1 *
      ∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k)
  have hb2 := abs_satB_le hB (P.r * prof.act i k * clampUnit (x i).1 *
      (∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k) - P.αAgent i * (x i).2)
  have hnorm : ‖satStepFun P prof k x i‖ ≤
      ‖(satStepFun P prof k x i).1‖ + ‖(satStepFun P prof k x i).2‖ :=
    prod_norm_le_add _
  simp only [satStepFun, Real.norm_eq_abs] at hnorm hb1 hb2 ⊢
  linarith

/-- The saturated step vector field $f_k : L^1([0, 1), \mathbb{R}^2) \to L^1([0, 1), \mathbb{R}^2)$
of `\eqref{individual_dynamics_sat_compact}`. -/
noncomputable def satStepField (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    (x : Lp (ℝ × ℝ) 1 unitAgentMeasure) : Lp (ℝ × ℝ) 1 unitAgentMeasure :=
  (memLp_satStepFun P prof k (Lp.aestronglyMeasurable x)).toLp (satStepFun P prof k x)

/-- Almost-everywhere equality between `satStepField P prof k x` and `satStepFun P prof k x`. -/
lemma satStepField_ae_eq (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    (x : Lp (ℝ × ℝ) 1 unitAgentMeasure) :
    (satStepField P prof k x : ℝ → ℝ × ℝ) =ᵐ[unitAgentMeasure] satStepFun P prof k x :=
  MemLp.coeFn_toLp (memLp_satStepFun P prof k (Lp.aestronglyMeasurable x))

/-- Uniform $L^1$ norm bound $\lVert f_k(x) \rVert \le 2 B$ for all
$x \in L^1([0, 1), \mathbb{R}^2)$. -/
lemma norm_satStepField_le (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N)
    (x : Lp (ℝ × ℝ) 1 unitAgentMeasure) :
    ‖satStepField P prof k x‖ ≤ 2 * satBound P := by
  have hB : 0 ≤ satBound P := le_of_lt (satBound_pos P)
  rw [L1.norm_eq_integral_norm]
  calc
    ∫ i, ‖satStepField P prof k x i‖ ∂unitAgentMeasure
      = ∫ i, ‖satStepFun P prof k x i‖ ∂unitAgentMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp
          (memLp_satStepFun P prof k (Lp.aestronglyMeasurable x))] with i hi
        simp only [satStepField, hi]
    _ ≤ ∫ _ : ℝ, (2 * satBound P) ∂unitAgentMeasure := by
        refine integral_mono_ae
          ((memLp_satStepFun P prof k (Lp.aestronglyMeasurable x)).integrable le_rfl).norm
          (integrable_const _) ?_
        filter_upwards with i
        have hb1 := abs_satB_le hB (-P.r * prof.act i k * clampUnit (x i).1 *
          ∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k)
        have hb2 := abs_satB_le hB (P.r * prof.act i k * clampUnit (x i).1 *
          (∫ a in Ico (0 : ℝ) 1, clampUnit (x a).2 * prof.act a k) - P.αAgent i * (x i).2)
        have hnorm := prod_norm_le_add (satStepFun P prof k x i)
        simp only [satStepFun, Real.norm_eq_abs] at hnorm hb1 hb2 ⊢
        linarith
    _ = 2 * satBound P := by simp

/-- $L^1$-Lipschitz continuity of `satStepField P prof k` on $L^1([0, 1), \mathbb{R}^2)$
(`\label{ProofExistenceDE}`, line 606). -/
lemma lipschitzWith_satStepField (P : GameParams) (prof : AdmissibleProfile P) (k : Fin P.N) :
    LipschitzWith (stepLipschitzConst P) (satStepField P prof k) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  have hr0 : 0 ≤ P.r := le_of_lt P.hr
  have huM_nonneg : 0 ≤ P.u_M := le_of_lt (lt_trans P.hum P.hu_lt)
  have hact_meas : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  have hact_bdd : ∀ᵐ a ∂unitAgentMeasure, ‖prof.act a k‖ ≤ P.u_M := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with a ha
    have hmem := prof.mem_actionSpace a ha k
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [P.hum], hmem.2⟩
  have hclamp_int : ∀ z : Lp (ℝ × ℝ) 1 unitAgentMeasure,
      Integrable (fun a ↦ clampUnit (z a).2 * prof.act a k) unitAgentMeasure := by
    intro z
    have hmeas : AEStronglyMeasurable (fun a ↦ clampUnit (z a).2 * prof.act a k)
        unitAgentMeasure :=
      (lipschitzWith_clampUnit.continuous.comp_aestronglyMeasurable
        ((Lp.memLp z).integrable le_rfl).snd.aestronglyMeasurable).mul
        hact_meas.aestronglyMeasurable
    refine Integrable.of_bound hmeas P.u_M ?_
    filter_upwards [hact_bdd] with a ha
    rw [Real.norm_eq_abs, abs_mul]
    rw [Real.norm_eq_abs] at ha
    calc
      |clampUnit (z a).2| * |prof.act a k| ≤ 1 * P.u_M :=
        mul_le_mul (abs_clampUnit_le_one _) ha (abs_nonneg _) zero_le_one
      _ = P.u_M := one_mul _
  have hx_int := hclamp_int x
  have hy_int := hclamp_int y
  let Mx : ℝ := ∫ a, clampUnit (x a).2 * prof.act a k ∂unitAgentMeasure
  let My : ℝ := ∫ a, clampUnit (y a).2 * prof.act a k ∂unitAgentMeasure
  have hMy_abs : |My| ≤ P.u_M := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ a, clampUnit (y a).2 * prof.act a k ∂unitAgentMeasure‖
        ≤ ∫ a, ‖clampUnit (y a).2 * prof.act a k‖ ∂unitAgentMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ, P.u_M ∂unitAgentMeasure := by
          refine integral_mono_ae hy_int.norm (integrable_const _) ?_
          filter_upwards [hact_bdd] with a ha
          rw [Real.norm_eq_abs, abs_mul]
          rw [Real.norm_eq_abs] at ha
          calc
            |clampUnit (y a).2| * |prof.act a k| ≤ 1 * P.u_M :=
              mul_le_mul (abs_clampUnit_le_one _) ha (abs_nonneg _) zero_le_one
            _ = P.u_M := one_mul _
      _ = P.u_M := by simp
  have hM_diff : |Mx - My| ≤ P.u_M * dist x y := by
    have hsub : Mx - My =
        ∫ a, (clampUnit (x a).2 - clampUnit (y a).2) * prof.act a k ∂unitAgentMeasure := by
      rw [← integral_sub hx_int hy_int]
      refine integral_congr_ae ?_
      filter_upwards with a
      ring
    rw [hsub, ← Real.norm_eq_abs]
    calc
      ‖∫ a, (clampUnit (x a).2 - clampUnit (y a).2) * prof.act a k ∂unitAgentMeasure‖
        ≤ ∫ a, ‖(clampUnit (x a).2 - clampUnit (y a).2) * prof.act a k‖ ∂unitAgentMeasure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ a, P.u_M * ‖(x - y) a‖ ∂unitAgentMeasure := by
          refine integral_mono_ae
            ((hx_int.sub hy_int).norm.congr (Filter.Eventually.of_forall fun a ↦ by simp [sub_mul]))
            (((Lp.memLp (x - y)).integrable le_rfl).norm.const_mul P.u_M) ?_
          filter_upwards [hact_bdd, Lp.coeFn_sub x y] with a ha hxy
          have hcl : ‖clampUnit (x a).2 - clampUnit (y a).2‖ ≤ ‖(x - y) a‖ := by
            have h1 := lipschitzWith_clampUnit.dist_le_mul (x a).2 (y a).2
            simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← Real.norm_eq_abs] at h1
            have h2 : ‖(x a).2 - (y a).2‖ ≤ ‖x a - y a‖ := snd_norm_le_prod (x a - y a)
            rw [hxy, Pi.sub_apply]
            exact le_trans h1 h2
          rw [norm_mul, mul_comm]
          exact mul_le_mul ha hcl (norm_nonneg _) huM_nonneg
      _ = P.u_M * ∫ a, ‖(x - y) a‖ ∂unitAgentMeasure := integral_const_mul _ _
      _ = P.u_M * dist x y := by
          rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hsat_lip := lipschitzWith_satB (satBound P)
  let αMax := Finset.univ.sup' ⟨⟨0, P.hM⟩, Finset.mem_univ _⟩ P.α
  have hpoint : ∀ᵐ i ∂unitAgentMeasure,
      ‖satStepFun P prof k x i - satStepFun P prof k y i‖ ≤
        2 * P.r * P.u_M ^ 2 * dist x y + (2 * P.r * P.u_M ^ 2 + αMax) * ‖(x - y) i‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ico, Lp.coeFn_sub x y] with i hi hxy
    have hmem := prof.mem_actionSpace i hi k
    have hact_abs : |prof.act i k| ≤ P.u_M := abs_le.mpr ⟨by linarith [P.hum], hmem.2⟩
    have hcl1_diff : |clampUnit (x i).1 - clampUnit (y i).1| ≤ ‖(x - y) i‖ := by
      have h1 := lipschitzWith_clampUnit.dist_le_mul (x i).1 (y i).1
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have h2 : |(x i).1 - (y i).1| ≤ ‖x i - y i‖ := fst_norm_le_prod (x i - y i)
      rw [hxy, Pi.sub_apply]
      exact le_trans h1 h2
    have hprod_diff : |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| ≤
        P.u_M * dist x y + P.u_M * ‖(x - y) i‖ := by
      calc
        |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My|
          = |clampUnit (x i).1 * (Mx - My) + (clampUnit (x i).1 - clampUnit (y i).1) * My| := by
              ring_nf
        _ ≤ |clampUnit (x i).1 * (Mx - My)| + |(clampUnit (x i).1 - clampUnit (y i).1) * My| :=
              abs_add_le _ _
        _ = |clampUnit (x i).1| * |Mx - My| + |clampUnit (x i).1 - clampUnit (y i).1| * |My| := by
              rw [abs_mul, abs_mul]
        _ ≤ 1 * (P.u_M * dist x y) + ‖(x - y) i‖ * P.u_M :=
              add_le_add
                (mul_le_mul (abs_clampUnit_le_one _) hM_diff (abs_nonneg _) zero_le_one)
                (mul_le_mul hcl1_diff hMy_abs (abs_nonneg _) (norm_nonneg _))
        _ = P.u_M * dist x y + P.u_M * ‖(x - y) i‖ := by ring
    have hterm_bound : P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| ≤
        P.r * P.u_M ^ 2 * dist x y + P.r * P.u_M ^ 2 * ‖(x - y) i‖ := by
      have h1 : P.r * |prof.act i k| ≤ P.r * P.u_M :=
        mul_le_mul_of_nonneg_left hact_abs hr0
      have h2 : P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| ≤
          (P.r * P.u_M) * (P.u_M * dist x y + P.u_M * ‖(x - y) i‖) :=
        mul_le_mul h1 hprod_diff (abs_nonneg _) (mul_nonneg hr0 huM_nonneg)
      calc
        P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My|
          ≤ (P.r * P.u_M) * (P.u_M * dist x y + P.u_M * ‖(x - y) i‖) := h2
        _ = P.r * P.u_M ^ 2 * dist x y + P.r * P.u_M ^ 2 * ‖(x - y) i‖ := by ring
    have hc1 : |satB (satBound P) (-P.r * prof.act i k * clampUnit (x i).1 * Mx) -
        satB (satBound P) (-P.r * prof.act i k * clampUnit (y i).1 * My)| ≤
        P.r * P.u_M ^ 2 * dist x y + P.r * P.u_M ^ 2 * ‖(x - y) i‖ := by
      have h1 := hsat_lip.dist_le_mul
        (-P.r * prof.act i k * clampUnit (x i).1 * Mx)
        (-P.r * prof.act i k * clampUnit (y i).1 * My)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have h2 : |-P.r * prof.act i k * clampUnit (x i).1 * Mx -
          -P.r * prof.act i k * clampUnit (y i).1 * My| =
          P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| := by
        rw [show -P.r * prof.act i k * clampUnit (x i).1 * Mx -
            -P.r * prof.act i k * clampUnit (y i).1 * My =
            -P.r * prof.act i k * (clampUnit (x i).1 * Mx - clampUnit (y i).1 * My) by ring,
          abs_mul, abs_mul, abs_neg, abs_of_pos P.hr]
      rw [h2] at h1
      linarith
    have hc2 : |satB (satBound P)
        (P.r * prof.act i k * clampUnit (x i).1 * Mx - P.αAgent i * (x i).2) -
        satB (satBound P)
        (P.r * prof.act i k * clampUnit (y i).1 * My - P.αAgent i * (y i).2)| ≤
        P.r * P.u_M ^ 2 * dist x y + (P.r * P.u_M ^ 2 + αMax) * ‖(x - y) i‖ := by
      have h1 := hsat_lip.dist_le_mul
        (P.r * prof.act i k * clampUnit (x i).1 * Mx - P.αAgent i * (x i).2)
        (P.r * prof.act i k * clampUnit (y i).1 * My - P.αAgent i * (y i).2)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      have htri : |(P.r * prof.act i k * clampUnit (x i).1 * Mx - P.αAgent i * (x i).2) -
          (P.r * prof.act i k * clampUnit (y i).1 * My - P.αAgent i * (y i).2)| ≤
          P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| +
            P.αAgent i * |(x i).2 - (y i).2| := by
        calc
          |(P.r * prof.act i k * clampUnit (x i).1 * Mx - P.αAgent i * (x i).2) -
              (P.r * prof.act i k * clampUnit (y i).1 * My - P.αAgent i * (y i).2)|
            = |P.r * prof.act i k * (clampUnit (x i).1 * Mx - clampUnit (y i).1 * My) -
                P.αAgent i * ((x i).2 - (y i).2)| := by
                ring_nf
          _ ≤ |P.r * prof.act i k * (clampUnit (x i).1 * Mx - clampUnit (y i).1 * My)| +
                |P.αAgent i * ((x i).2 - (y i).2)| :=
                abs_sub _ _
          _ = P.r * |prof.act i k| * |clampUnit (x i).1 * Mx - clampUnit (y i).1 * My| +
                P.αAgent i * |(x i).2 - (y i).2| := by
                have hα_pos : 0 < P.αAgent i := P.hα_pos (P.typeOf i)
                simp only [abs_mul, abs_of_pos P.hr, abs_of_pos hα_pos]
      have hα_le : P.αAgent i ≤ αMax :=
        Finset.le_sup' P.α (Finset.mem_univ (P.typeOf i))
      have hsnd : |(x i).2 - (y i).2| ≤ ‖(x - y) i‖ := by
        rw [hxy, Pi.sub_apply]
        exact snd_norm_le_prod (x i - y i)
      have hα_mul : P.αAgent i * |(x i).2 - (y i).2| ≤ αMax * ‖(x - y) i‖ :=
        mul_le_mul hα_le hsnd (abs_nonneg _)
          (le_trans (le_of_lt (P.hα_pos (P.typeOf i))) hα_le)
      linarith
    have hprod := prod_norm_le_add (satStepFun P prof k x i - satStepFun P prof k y i)
    unfold satStepFun at hprod ⊢
    dsimp only [Mx, My, unitAgentMeasure] at hc1 hc2
    simp only [Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs] at hprod
    exact (hprod.trans (add_le_add hc1 hc2)).trans_eq (by ring_nf; congr 1; exact mul_comm _ _)
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  have hcongr : ∫ i, ‖(satStepField P prof k x - satStepField P prof k y) i‖ ∂unitAgentMeasure =
      ∫ i, ‖satStepFun P prof k x i - satStepFun P prof k y i‖ ∂unitAgentMeasure := by
    refine integral_congr_ae ?_
    dsimp only [satStepField]
    filter_upwards [Lp.coeFn_sub
        ((memLp_satStepFun P prof k (Lp.aestronglyMeasurable x)).toLp (satStepFun P prof k x))
        ((memLp_satStepFun P prof k (Lp.aestronglyMeasurable y)).toLp (satStepFun P prof k y)),
      MemLp.coeFn_toLp (memLp_satStepFun P prof k (Lp.aestronglyMeasurable x)),
      MemLp.coeFn_toLp (memLp_satStepFun P prof k (Lp.aestronglyMeasurable y))] with i h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  rw [hcongr]
  calc
    ∫ i, ‖satStepFun P prof k x i - satStepFun P prof k y i‖ ∂unitAgentMeasure
      ≤ ∫ i, (2 * P.r * P.u_M ^ 2 * dist x y + (2 * P.r * P.u_M ^ 2 + αMax) * ‖(x - y) i‖)
          ∂unitAgentMeasure := by
        refine integral_mono_ae ?_ ?_ hpoint
        · exact ((memLp_satStepFun P prof k (Lp.aestronglyMeasurable x)).integrable le_rfl).sub
            ((memLp_satStepFun P prof k (Lp.aestronglyMeasurable y)).integrable le_rfl) |>.norm
        · exact (integrable_const _).add (((Lp.memLp (x - y)).integrable le_rfl).norm.const_mul _)
    _ = 2 * P.r * P.u_M ^ 2 * dist x y +
          (2 * P.r * P.u_M ^ 2 + αMax) * ∫ i, ‖(x - y) i‖ ∂unitAgentMeasure := by
        rw [integral_add (integrable_const _)
          (((Lp.memLp (x - y)).integrable le_rfl).norm.const_mul _),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    _ = 2 * P.r * P.u_M ^ 2 * dist x y + (2 * P.r * P.u_M ^ 2 + αMax) * dist x y := by
        rw [dist_eq_norm, L1.norm_eq_integral_norm]
    _ = (stepLipschitzConst P : ℝ) * dist x y := by
        change _ = (4 * P.r * P.u_M ^ 2 + αMax) * dist x y
        ring

/-- Public-place infected density $I^f(\tau) = \int_{[0, 1)} I^i(\tau) u^i(\tau) \, \mu(di)$
(`\eqref{I_F_def}`). -/
noncomputable def infectedPublicDensity (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ i in Ico (0 : ℝ) 1, I i τ * evalAction P (prof.act i) τ

/-- Definitional expansion of `infectedPublicDensity`. -/
lemma infectedPublicDensity_def (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (τ : ℝ) :
    infectedPublicDensity P prof I τ =
      ∫ i in Ico (0 : ℝ) 1, I i τ * evalAction P (prof.act i) τ := by
  rfl

/-- Step-restricted public-place infected density
$\int_{[0, 1)} I^i(\tau) u^i_k \, \mu(di)$ on interval $[t_k, t_{k+1}]$. -/
noncomputable def stepPublicDensity (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) (τ : ℝ) : ℝ :=
  ∫ i in Ico (0 : ℝ) 1, I i τ * prof.act i k

/-- Definitional expansion of `stepPublicDensity`. -/
lemma stepPublicDensity_def (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) (τ : ℝ) :
    stepPublicDensity P prof I k τ = ∫ i in Ico (0 : ℝ) 1, I i τ * prof.act i k := by
  rfl

/-- Integrated public-place infected density $I^f_k = \int_{t_k}^{t_{k+1}} I^f(\tau) \, d\tau$
on decision interval $k$ (line 219). -/
noncomputable def IfStep (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) : ℝ :=
  ∫ τ in Ioc (P.t k.castSucc) (P.t k.succ), infectedPublicDensity P prof I τ

/-- Definitional expansion of `IfStep`. -/
lemma IfStep_def (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) :
    IfStep P prof I k =
      ∫ τ in Ioc (P.t k.castSucc) (P.t k.succ), infectedPublicDensity P prof I τ := by
  rfl

/-- Solution predicate for the continuum individual infection ODE system
(`\eqref{individual_dynamics}`, lines 167–176) on $[0, T]$ under Assumptions 1–3, requiring
global integrability of $I^\cdot(\tau)$ on $[0, 1)$ (for well-definedness of `\eqref{I_F_def}`)
and continuity of step-wise public infected density on each $[t_k, t_{k+1}]$. -/
def IsIndividualDynamicsSol (P : GameParams) (prof : AdmissibleProfile P)
    (S I : ℝ → ℝ → ℝ) : Prop :=
  (∀ i ∈ Ico (0 : ℝ) 1, S i 0 = P.S0Agent i ∧ I i 0 = P.I0Agent i) ∧
  (∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (S i) (Icc 0 P.T) ∧ ContinuousOn (I i) (Icc 0 P.T)) ∧
  (∀ τ ∈ Icc 0 P.T, Measurable (fun i ↦ S i τ) ∧ Measurable (fun i ↦ I i τ)) ∧
  (∀ τ ∈ Icc 0 P.T, IntegrableOn (fun i ↦ I i τ) (Ico (0 : ℝ) 1) volume) ∧
  (∀ k : Fin P.N,
    ContinuousOn (stepPublicDensity P prof I k) (Icc (P.t k.castSucc) (P.t k.succ))) ∧
  (∀ (k : Fin P.N) (i : ℝ), i ∈ Ico (0 : ℝ) 1 →
    ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
      HasDerivAt (S i) (-P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ) τ ∧
      HasDerivAt (I i) (P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ -
        P.αAgent i * I i τ) τ)

/-- Definitional characterization of `IsIndividualDynamicsSol`. -/
lemma isIndividualDynamicsSol_iff (P : GameParams) (prof : AdmissibleProfile P)
    (S I : ℝ → ℝ → ℝ) :
    IsIndividualDynamicsSol P prof S I ↔
      (∀ i ∈ Ico (0 : ℝ) 1, S i 0 = P.S0Agent i ∧ I i 0 = P.I0Agent i) ∧
      (∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (S i) (Icc 0 P.T) ∧ ContinuousOn (I i) (Icc 0 P.T)) ∧
      (∀ τ ∈ Icc 0 P.T, Measurable (fun i ↦ S i τ) ∧ Measurable (fun i ↦ I i τ)) ∧
      (∀ τ ∈ Icc 0 P.T, IntegrableOn (fun i ↦ I i τ) (Ico (0 : ℝ) 1) volume) ∧
      (∀ k : Fin P.N,
        ContinuousOn (stepPublicDensity P prof I k) (Icc (P.t k.castSucc) (P.t k.succ))) ∧
      (∀ (k : Fin P.N) (i : ℝ), i ∈ Ico (0 : ℝ) 1 →
        ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
          HasDerivAt (S i) (-P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ) τ ∧
          HasDerivAt (I i) (P.r * prof.act i k * infectedPublicDensity P prof I τ * S i τ -
            P.αAgent i * I i τ) τ) :=
  Iff.rfl

/-- On $(t_k, t_{k+1})$, `infectedPublicDensity` agrees identically with `stepPublicDensity`. -/
lemma infectedPublicDensity_eqOn_Ioo (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) :
    EqOn (infectedPublicDensity P prof I) (stepPublicDensity P prof I k)
      (Ioo (P.t k.castSucc) (P.t k.succ)) := by
  intro τ hτ
  rw [infectedPublicDensity_def, stepPublicDensity_def]
  refine setIntegral_congr_fun measurableSet_Ico fun i _ ↦ ?_
  rw [evalAction_eq_of_mem_Ico P (prof.act i) k ⟨le_of_lt hτ.1, hτ.2⟩]

/-- Any measurable function on $[0, 1)$ bounded between $0$ and $1$ is integrable on $[0, 1)$. -/
lemma integrableOn_of_unit_bounds {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_b : ∀ i ∈ Ico (0 : ℝ) 1, 0 ≤ f i ∧ f i ≤ 1) :
    IntegrableOn f (Ico (0 : ℝ) 1) volume := by
  refine Integrable.of_bound hf_meas.aestronglyMeasurable 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_b i hi).1]
  exact (hf_b i hi).2

/-- Continuity of `stepPublicDensity P prof I k` on $[t_k, t_{k+1}]$ deduced from continuity,
measurability, and $[0, 1]$-bounds on $I$. -/
lemma continuousOn_stepPublicDensity_of_bounds (P : GameParams) (prof : AdmissibleProfile P)
    {I : ℝ → ℝ → ℝ}
    (hcont : ∀ i ∈ Ico (0 : ℝ) 1, ContinuousOn (I i) (Icc 0 P.T))
    (hmeas : ∀ τ ∈ Icc 0 P.T, Measurable (fun i ↦ I i τ))
    (hbounds : ∀ i ∈ Ico (0 : ℝ) 1, ∀ τ ∈ Icc 0 P.T, 0 ≤ I i τ ∧ I i τ ≤ 1)
    (k : Fin P.N) :
    ContinuousOn (stepPublicDensity P prof I k) (Icc (P.t k.castSucc) (P.t k.succ)) := by
  let a := P.t k.castSucc
  let b := P.t k.succ
  have ha0 : 0 ≤ a := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
  have hbT : b ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
  have hact_meas : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  intro τ₀ hτ₀
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨P.u_M, ?_⟩ ?_
  · rw [Filter.eventually_iff_exists_mem]
    refine ⟨Icc a b, self_mem_nhdsWithin, fun τ hτ ↦ ?_⟩
    have hτ0T : τ ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT hτ
    exact ((hmeas τ hτ0T).mul hact_meas).aestronglyMeasurable
  · rw [Filter.eventually_iff_exists_mem]
    refine ⟨Icc a b, self_mem_nhdsWithin, fun τ hτ ↦ ?_⟩
    have hτ0T : τ ∈ Icc (0 : ℝ) P.T := Icc_subset_Icc ha0 hbT hτ
    filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
    have hIb := hbounds i hi τ hτ0T
    have hub := prof.mem_actionSpace i hi k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hIb.1,
      abs_of_nonneg (le_trans (le_of_lt P.hum) hub.1)]
    calc
      I i τ * prof.act i k ≤ 1 * P.u_M :=
        mul_le_mul hIb.2 hub.2 (le_trans (le_of_lt P.hum) hub.1) zero_le_one
      _ = P.u_M := one_mul _
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
    exact ((hcont i hi).mono (Icc_subset_Icc ha0 hbT) τ₀ hτ₀).mul tendsto_const_nhds

/-- For every solution to `\eqref{individual_dynamics}`, `stepPublicDensity P prof I k`
is continuous on $[t_k, t_{k+1}]$. -/
lemma continuousOn_stepPublicDensity (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) (k : Fin P.N) :
    ContinuousOn (stepPublicDensity P prof I k) (Icc (P.t k.castSucc) (P.t k.succ)) :=
  hsol.2.2.2.2.1 k

/-- Integrability of $i \mapsto I^i(\tau) u^i_k$ on $[0, 1)$ whenever $i \mapsto I^i(\tau)$ is
measurable and integrable on $[0, 1)$. -/
lemma integrableOn_I_mul_act_of_integrableOn (P : GameParams) (prof : AdmissibleProfile P)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_int : IntegrableOn f (Ico (0 : ℝ) 1) volume)
    (k : Fin P.N) :
    IntegrableOn (fun i ↦ f i * prof.act i k) (Ico (0 : ℝ) 1) volume := by
  have hmeas_act : Measurable (fun i ↦ prof.act i k) :=
    (measurable_pi_apply k).comp prof.measurable_act
  refine Integrable.mono' (hf_int.norm.const_mul P.u_M)
    (hf_meas.mul hmeas_act).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with i hi
  have hub := prof.mem_actionSpace i hi k
  have hu_nn : 0 ≤ prof.act i k := le_trans (le_of_lt P.hum) hub.1
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu_nn, mul_comm P.u_M, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hub.2 (abs_nonneg _)

/-- Well-definedness guard for `stepPublicDensity`: for any solution `(S, I)` to
`\eqref{individual_dynamics}`, $i \mapsto I^i(\tau) u^i_k$ is integrable on $[0, 1)$. -/
lemma integrableOn_I_mul_act (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {τ : ℝ} (hτ : τ ∈ Icc 0 P.T) (k : Fin P.N) :
    IntegrableOn (fun i ↦ I i τ * prof.act i k) (Ico (0 : ℝ) 1) volume :=
  integrableOn_I_mul_act_of_integrableOn P prof (hsol.2.2.1 τ hτ).2 (hsol.2.2.2.1 τ hτ) k

/-- Well-definedness guard for `\eqref{I_F_def}`: for any solution `(S, I)` to
`\eqref{individual_dynamics}`, $i \mapsto I^i(\tau) u^i(\tau)$ is integrable on $[0, 1)$. -/
lemma integrableOn_I_mul_evalAction (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {τ : ℝ} (hτ : τ ∈ Icc 0 P.T) :
    IntegrableOn (fun i ↦ I i τ * evalAction P (prof.act i) τ) (Ico (0 : ℝ) 1) volume := by
  simp_rw [evalAction_def]
  exact integrableOn_I_mul_act P prof hsol hτ (P.stepOfTime τ)

/-- On interval $k$, `IfStep P prof I k` equals $\int_{t_k}^{t_{k+1}} \text{stepPublicDensity}$. -/
lemma IfStep_eq_integral_stepPublicDensity (P : GameParams) (prof : AdmissibleProfile P)
    (I : ℝ → ℝ → ℝ) (k : Fin P.N) :
    IfStep P prof I k =
      ∫ τ in (P.t k.castSucc)..(P.t k.succ), stepPublicDensity P prof I k τ := by
  have hab : P.t k.castSucc ≤ P.t k.succ := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
  rw [intervalIntegral.integral_of_le hab, IfStep_def]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  have hae : ∀ᵐ τ ∂volume, τ ∉ ({P.t k.succ} : Set ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [hae] with τ hne hτ
  have hτ_oo : τ ∈ Ioo (P.t k.castSucc) (P.t k.succ) :=
    ⟨hτ.1, lt_of_le_of_ne hτ.2 (by simpa using hne)⟩
  exact infectedPublicDensity_eqOn_Ioo P prof I k hτ_oo

/-- Integrating-factor closed form on $[a, b]$: if $\dot{S}_i(t) = -r u g(t) S_i(t)$ with $g$
continuous on $[a, b]$ and $S_i$ continuous on $[a, b]$, then
$S_i(t) = S_i(a) \exp(-r u \int_a^t g(s)\,ds)$. -/
lemma step_susceptible_integrating_factor {a b r u : ℝ} (_hab : a ≤ b)
    {S_i g : ℝ → ℝ} (hS_cont : ContinuousOn S_i (Icc a b))
    (hg_cont : ContinuousOn g (Icc a b))
    (hS_deriv : ∀ τ ∈ Ioo a b, HasDerivAt S_i (-r * u * g τ * S_i τ) τ)
    {t : ℝ} (ht : t ∈ Icc a b) :
    S_i t = S_i a * Real.exp (-r * u * ∫ s in a..t, g s) := by
  have hg_intOn : IntegrableOn g (uIcc a t) volume := by
    rw [uIcc_of_le ht.1]
    exact (hg_cont.mono (Icc_subset_Icc le_rfl ht.2)).integrableOn_Icc
  let F : ℝ → ℝ := fun τ ↦ S_i τ * Real.exp (r * u * ∫ s in a..τ, g s)
  have hF_cont : ContinuousOn F (Icc a t) := by
    refine (hS_cont.mono (Icc_subset_Icc le_rfl ht.2)).mul ?_
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    rw [← uIcc_of_le ht.1]
    exact intervalIntegral.continuousOn_primitive_interval hg_intOn
  have hF_deriv : ∀ τ ∈ Ioo a t, HasDerivAt F 0 τ := by
    intro τ hτ
    have hτ_ab : τ ∈ Ioo a b := Ioo_subset_Ioo le_rfl ht.2 hτ
    have hS := hS_deriv τ hτ_ab
    have hτ_sub : uIcc a τ ⊆ Icc a b := by
      rw [uIcc_of_le (le_of_lt hτ.1)]
      exact Icc_subset_Icc le_rfl (le_trans (le_of_lt hτ.2) ht.2)
    have hInt : HasDerivAt (fun s ↦ ∫ x in a..s, g x) (g τ) τ := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hg_cont.mono hτ_sub).intervalIntegrable ?_
        (hg_cont.continuousAt (Icc_mem_nhds hτ_ab.1 hτ_ab.2))
      exact ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) τ hτ_ab
    have hExp : HasDerivAt (fun s ↦ Real.exp (r * u * ∫ x in a..s, g x))
        (Real.exp (r * u * ∫ x in a..τ, g x) * (r * u * g τ)) τ :=
      (hInt.const_mul (r * u)).exp
    convert hS.mul hExp using 1
    ring
  have hF_mono : MonotoneOn F (Icc a t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a t) hF_cont
      (fun τ hτ ↦
        (hF_deriv τ (interior_Icc (a := a) (b := t) ▸ hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by rw [(hF_deriv τ (interior_Icc (a := a) (b := t) ▸ hτ)).deriv])
  have hF_anti : AntitoneOn F (Icc a t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a t) hF_cont
      (fun τ hτ ↦
        (hF_deriv τ (interior_Icc (a := a) (b := t) ▸ hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ by rw [(hF_deriv τ (interior_Icc (a := a) (b := t) ▸ hτ)).deriv])
  have hFt_eq_Fa : F t = F a :=
    le_antisymm (hF_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
      (hF_mono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1)
  simp only [F, intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one] at hFt_eq_Fa
  calc
    S_i t = (S_i t * Real.exp (r * u * ∫ s in a..t, g s)) *
        Real.exp (-r * u * ∫ s in a..t, g s) := by
      rw [mul_assoc, ← Real.exp_add]
      have h0 : (r * u * ∫ s in a..t, g s) + (-r * u * ∫ s in a..t, g s) = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    _ = S_i a * Real.exp (-r * u * ∫ s in a..t, g s) := by rw [hFt_eq_Fa]

/-- General exponential terminal susceptible identity along a piecewise-continuous density `g`:
if $\dot{S}(t) = -r u_k g_k(t) S(t)$ on each $(t_k, t_{k+1})$, then
$S(T) = S(0) \exp(-r \sum_{k=0}^{N-1} u_k \int_{t_k}^{t_{k+1}} g_k(\tau)\,d\tau)$. -/
lemma terminal_susceptible_of_hasDerivAt (P : GameParams) (u : Fin P.N → ℝ)
    (g : Fin P.N → ℝ → ℝ)
    (hg_cont : ∀ k : Fin P.N, ContinuousOn (g k) (Icc (P.t k.castSucc) (P.t k.succ)))
    {S_i : ℝ → ℝ} {S0 : ℝ} (hS0 : S_i 0 = S0) (hS_cont : ContinuousOn S_i (Icc 0 P.T))
    (hS_deriv : ∀ k : Fin P.N, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
      HasDerivAt S_i (-P.r * u k * g k τ * S_i τ) τ) :
    S_i P.T =
      S0 * Real.exp (-P.r * ∑ k : Fin P.N, u k * ∫ τ in (P.t k.castSucc)..(P.t k.succ), g k τ) :=
  by
  have hstep : ∀ k : Fin P.N, S_i (P.t k.succ) =
      S_i (P.t k.castSucc) *
        Real.exp (-P.r * u k * ∫ s in (P.t k.castSucc)..(P.t k.succ), g k s) := by
    intro k
    have hab : P.t k.castSucc ≤ P.t k.succ := le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)
    have ha0 : 0 ≤ P.t k.castSucc := by rw [← P.ht0]; exact P.ht_strictMono.monotone (Fin.zero_le _)
    have hbT : P.t k.succ ≤ P.T := by rw [← P.htN]; exact P.ht_strictMono.monotone (Fin.le_last _)
    exact step_susceptible_integrating_factor hab (hS_cont.mono (Icc_subset_Icc ha0 hbT))
      (hg_cont k) (hS_deriv k) ⟨hab, le_rfl⟩
  have hprod_fin : ∀ (m : ℕ) (hm : m ≤ P.N),
      S_i (P.t ⟨m, Nat.lt_succ_of_le hm⟩) =
        S_i 0 * Real.exp (-P.r * ∑ k : Fin m,
          u ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ *
            ∫ τ in (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm⟩ : Fin P.N).castSucc)..
              (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm⟩ : Fin P.N).succ),
              g ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ τ) := by
    intro m hm
    induction m with
    | zero =>
      have ht_zero : P.t ⟨0, Nat.lt_succ_of_le hm⟩ = 0 := P.ht0
      rw [ht_zero]
      simp
    | succ m ih =>
      have hm' : m ≤ P.N := Nat.le_of_succ_le hm
      have ih' := ih hm'
      let km : Fin P.N := ⟨m, hm⟩
      have hcast : km.castSucc = ⟨m, Nat.lt_succ_of_le hm'⟩ := rfl
      have hsucc : km.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := rfl
      have hSm : S_i (P.t km.castSucc) = S_i 0 * Real.exp (-P.r * ∑ k : Fin m,
          u ⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ *
            ∫ τ in (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ : Fin P.N).castSucc)..
              (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ : Fin P.N).succ),
              g ⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ τ) := by
        rw [hcast]; exact ih'
      rw [← hsucc, hstep km, hSm, mul_assoc, ← Real.exp_add]
      congr 2
      rw [Fin.sum_univ_castSucc]
      have h_last :
          u ⟨(Fin.last m).val, lt_of_lt_of_le (Fin.last m).isLt hm⟩ *
              ∫ τ in (P.t (⟨(Fin.last m).val, lt_of_lt_of_le (Fin.last m).isLt hm⟩ :
                  Fin P.N).castSucc)..
                (P.t (⟨(Fin.last m).val, lt_of_lt_of_le (Fin.last m).isLt hm⟩ :
                  Fin P.N).succ),
                g ⟨(Fin.last m).val, lt_of_lt_of_le (Fin.last m).isLt hm⟩ τ =
            u km * ∫ s in (P.t km.castSucc)..(P.t km.succ), g km s := rfl
      have h_rest :
          (∑ x : Fin m,
            u ⟨x.castSucc.val, lt_of_lt_of_le x.castSucc.isLt hm⟩ *
              ∫ τ in (P.t (⟨x.castSucc.val, lt_of_lt_of_le x.castSucc.isLt hm⟩ :
                  Fin P.N).castSucc)..
                (P.t (⟨x.castSucc.val, lt_of_lt_of_le x.castSucc.isLt hm⟩ :
                  Fin P.N).succ),
                g ⟨x.castSucc.val, lt_of_lt_of_le x.castSucc.isLt hm⟩ τ) =
          (∑ k : Fin m,
            u ⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ *
              ∫ τ in (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ : Fin P.N).castSucc)..
                (P.t (⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ : Fin P.N).succ),
                g ⟨k.val, lt_of_lt_of_le k.isLt hm'⟩ τ) := rfl
      rw [h_last, h_rest]
      exact (fun a b : ℝ ↦ show -P.r * a + -P.r * u km * b = -P.r * (a + u km * b) by ring) _ _
  have hN := hprod_fin P.N le_rfl
  have htN_eq : P.t ⟨P.N, Nat.lt_succ_self P.N⟩ = P.T := P.htN
  rw [htN_eq, hS0] at hN
  exact hN

/-- Exact exponential terminal susceptible identity (`\eqref{nonlinear_costs}`, line 197):
$$S^i(T) = S^i(0) \exp\!\left(-r \sum_{k=0}^{N-1} u^i_k I^f_k\right).$$ -/
lemma terminal_susceptible_eq (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) :
    S i P.T = P.S0Agent i * Real.exp (-P.r * ∑ k : Fin P.N, prof.act i k * IfStep P prof I k) := by
  have hIf_cont := continuousOn_stepPublicDensity P prof hsol
  obtain ⟨hinit, hcont, _, _, _, hderiv⟩ := hsol
  have hterm := terminal_susceptible_of_hasDerivAt P (prof.act i)
    (fun k ↦ stepPublicDensity P prof I k) hIf_cont (hinit i hi).1 (hcont i hi).1
    fun k τ hτ ↦ by
      have hd := (hderiv k i hi τ hτ).1
      rwa [infectedPublicDensity_eqOn_Ioo P prof I k hτ] at hd
  simpa only [← IfStep_eq_integral_stepPublicDensity P prof I] using hterm

/-- Terminal susceptible identity for any unilateral deviation action $u \in \mathbb{R}^N$
evolving against the population public infected density $I^f(\tau)$. -/
lemma terminal_susceptible_deviation_eq (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {i : ℝ} (_hi : i ∈ Ico (0 : ℝ) 1) (u : Fin P.N → ℝ) {S_dev : ℝ → ℝ}
    (hS0 : S_dev 0 = P.S0Agent i) (hS_cont : ContinuousOn S_dev (Icc 0 P.T))
    (hS_deriv : ∀ k : Fin P.N, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
      HasDerivAt S_dev (-P.r * u k * infectedPublicDensity P prof I τ * S_dev τ) τ) :
    S_dev P.T = P.S0Agent i * Real.exp (-P.r * ∑ k : Fin P.N, u k * IfStep P prof I k) := by
  have hIf_cont := continuousOn_stepPublicDensity P prof hsol
  have hterm := terminal_susceptible_of_hasDerivAt P u
    (fun k ↦ stepPublicDensity P prof I k) hIf_cont hS0 hS_cont
    fun k τ hτ ↦ by
      have hd := hS_deriv k τ hτ
      rwa [infectedPublicDensity_eqOn_Ioo P prof I k hτ] at hd
  simpa only [← IfStep_eq_integral_stepPublicDensity P prof I] using hterm

/-- Scalar integral Gronwall uniqueness lemma: if $D : [a, b] \to \mathbb{R}_{\ge 0}$ is
continuous and $D(t) \le C \int_a^t D(s)\,ds$ with $C \ge 0$, then $D(t) = 0$ on $[a, b]$. -/
lemma gronwall_integral_eq_zero {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {D : ℝ → ℝ} (hD_cont : ContinuousOn D (Icc a b))
    (hD_nonneg : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD_le : ∀ t ∈ Icc a b, D t ≤ C * ∫ s in a..t, D s) :
    ∀ t ∈ Icc a b, D t = 0 := by
  let G : ℝ → ℝ := fun t ↦ Real.exp (-C * (t - a)) * ∫ s in a..t, D s
  have hD_intOn : IntegrableOn D (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hD_cont.integrableOn_Icc
  have hG_cont : ContinuousOn G (Icc a b) := by
    refine (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.sub continuous_const))).continuousOn.mul ?_
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval hD_intOn
  have hG_deriv : ∀ t ∈ Ioo a b, HasDerivAt G
      (Real.exp (-C * (t - a)) * (D t - C * ∫ s in a..t, D s)) t := by
    intro t ht
    have ht_sub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le (le_of_lt ht.1)]
      exact Icc_subset_Icc le_rfl (le_of_lt ht.2)
    have hInt : HasDerivAt (fun τ ↦ ∫ s in a..τ, D s) (D t) t := by
      refine intervalIntegral.integral_hasDerivAt_right
        (hD_cont.mono ht_sub).intervalIntegrable ?_
        (hD_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact ((hD_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo) t ht
    have hExp : HasDerivAt (fun τ ↦ Real.exp (-C * (τ - a)))
        (Real.exp (-C * (t - a)) * (-C)) t := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ -C * (τ - a)) (-C) t := by
        simpa using ((hasDerivAt_id t).sub_const a).const_mul (-C)
      exact hlin.exp
    convert hExp.mul hInt using 1
    ring
  have hG_anti : AntitoneOn G (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hG_cont
      (fun t ht ↦
        (hG_deriv t (interior_Icc (a := a) (b := b) ▸ ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht' : t ∈ Ioo a b := interior_Icc (a := a) (b := b) ▸ ht
        rw [(hG_deriv t ht').deriv]
        have hle := hD_le t (Ioo_subset_Icc_self ht')
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith))
  intro t ht
  have hGa : G a = 0 := by simp [G]
  have hGt_le : G t ≤ 0 := hGa ▸ hG_anti ⟨le_rfl, hab⟩ ht ht.1
  have hInt_nonpos : ∫ s in a..t, D s ≤ 0 :=
    nonpos_of_mul_nonpos_right hGt_le (Real.exp_pos _)
  have hDt_le : D t ≤ 0 :=
    le_trans (hD_le t ht) (mul_nonpos_of_nonneg_of_nonpos hC hInt_nonpos)
  exact le_antisymm hDt_le (hD_nonneg t ht)

/-- Continuous-time payoff functional $J^i$ (`\eqref{payoffs}`, `dynamicGame_.tex:182`):
$$J^i = G^i(1 - S^i(T)) - s^i \int_0^T u^i(t) \tilde{u}(t)\,dt
  - s^i \int_0^T \kappa u^i(t)\,dt.$$ -/
noncomputable def contPayoff (P : GameParams) (prof : AdmissibleProfile P)
    (ST : ℝ) (i : ℝ) (u : Fin P.N → ℝ) : ℝ :=
  P.GAgent i * (1 - ST) -
    P.sAgent i * (∫ τ in (0 : ℝ)..P.T, evalAction P u τ * meanActionAt P prof τ) -
    P.sAgent i * (∫ τ in (0 : ℝ)..P.T, P.κ * evalAction P u τ)

/-- Definitional expansion of `contPayoff`. -/
lemma contPayoff_def (P : GameParams) (prof : AdmissibleProfile P)
    (ST : ℝ) (i : ℝ) (u : Fin P.N → ℝ) :
    contPayoff P prof ST i u =
      P.GAgent i * (1 - ST) -
        P.sAgent i * (∫ τ in (0 : ℝ)..P.T, evalAction P u τ * meanActionAt P prof τ) -
        P.sAgent i * (∫ τ in (0 : ℝ)..P.T, P.κ * evalAction P u τ) := by
  rfl

/-- Continuous-time infection exposure integral $\int_0^T u(\tau) I^f(\tau)\,d\tau$
equals $\sum_{k=0}^{N-1} u_k I^f_k$. -/
lemma integral_evalAction_mul_infectedPublicDensity (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I) (u : Fin P.N → ℝ) :
    ∫ τ in (0 : ℝ)..P.T, evalAction P u τ * infectedPublicDensity P prof I τ =
      ∑ k : Fin P.N, u k * IfStep P prof I k := by
  have hIf_cont := continuousOn_stepPublicDensity P prof hsol
  have heqOn : ∀ k : Fin P.N,
      EqOn (fun τ ↦ evalAction P u τ * infectedPublicDensity P prof I τ)
        (fun τ ↦ u k * stepPublicDensity P prof I k τ) (Ioo (P.t k.castSucc) (P.t k.succ)) := by
    intro k τ hτ
    dsimp only
    rw [evalAction_eq_of_mem_Ico P u k ⟨le_of_lt hτ.1, hτ.2⟩,
      infectedPublicDensity_eqOn_Ioo P prof I k hτ]
  rw [integral_eq_sum_intervalIntegral P fun k ↦ intervalIntegrable_of_eqOn_Ioo
    (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k)
    ((continuousOn_const.mul (hIf_cont k)).intervalIntegrable_of_Icc
      (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral_congr_eqOn_Ioo (le_of_lt (P.ht_strictMono Fin.castSucc_lt_succ)) (heqOn k),
    intervalIntegral.integral_const_mul, ← IfStep_eq_integral_stepPublicDensity P prof I k]

/-- Equivalence between `\eqref{nonlinear_costs}` (written in continuous-time integrals of
$I^f(\tau)$ and $\bar{u}(\tau)$) and `playerCost`. -/
lemma playerCost_eq_contIntegral (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    (i : ℝ) (u : Fin P.N → ℝ) :
    P.GAgent i * (1 - P.S0Agent i * Real.exp (-P.r *
        (∫ τ in (0 : ℝ)..P.T, evalAction P u τ * infectedPublicDensity P prof I τ))) -
      P.sAgent i * (∫ τ in (0 : ℝ)..P.T, evalAction P u τ * ubarAt P prof τ) =
    playerCost (P.GAgent i) (P.sAgent i) P.r (P.S0Agent i) (ubarStep P prof)
      (IfStep P prof I) u := by
  rw [integral_evalAction_mul_infectedPublicDensity P prof hsol u,
    integral_evalAction_mul_ubarAt P prof u]
  rfl

/-- Exact equivalence between the continuous-time payoff `\eqref{payoffs}` (`contPayoff`) and
the discrete-sum cost `\eqref{nonlinear_costs}` (`playerCost`) along any continuum solution `(S, I)`
to `\eqref{individual_dynamics}` (`dynamicGame_.tex:182-198`). -/
theorem contPayoff_eq_playerCost (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {i : ℝ} (hi : i ∈ Ico (0 : ℝ) 1) :
    contPayoff P prof (S i P.T) i (prof.act i) =
      playerCost (P.GAgent i) (P.sAgent i) P.r (P.S0Agent i) (ubarStep P prof)
        (IfStep P prof I) (prof.act i) := by
  rw [contPayoff_def, terminal_susceptible_eq P prof hsol hi,
    integral_evalAction_mul_meanActionAt P prof (prof.act i),
    integral_evalAction_mul_kappa P (prof.act i)]
  simp only [playerCost_def, ubarStep_def]
  rw [sub_sub, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Equivalence between `contPayoff` and `playerCost` for any unilateral deviation action
$u \in \mathbb{R}^N$ and susceptible response trajectory `S_dev` against `infectedPublicDensity`. -/
theorem contPayoff_deviation_eq_playerCost (P : GameParams) (prof : AdmissibleProfile P)
    {S I : ℝ → ℝ → ℝ} (hsol : IsIndividualDynamicsSol P prof S I)
    {i : ℝ} (_hi : i ∈ Ico (0 : ℝ) 1) (u : Fin P.N → ℝ) {S_dev : ℝ → ℝ}
    (hS0 : S_dev 0 = P.S0Agent i) (hS_cont : ContinuousOn S_dev (Icc 0 P.T))
    (hS_deriv : ∀ k : Fin P.N, ∀ τ ∈ Ioo (P.t k.castSucc) (P.t k.succ),
      HasDerivAt S_dev (-P.r * u k * infectedPublicDensity P prof I τ * S_dev τ) τ) :
    contPayoff P prof (S_dev P.T) i u =
      playerCost (P.GAgent i) (P.sAgent i) P.r (P.S0Agent i) (ubarStep P prof)
        (IfStep P prof I) u := by
  rw [contPayoff_def, terminal_susceptible_deviation_eq P prof hsol _hi u hS0 hS_cont hS_deriv,
    integral_evalAction_mul_meanActionAt P prof u, integral_evalAction_mul_kappa P u]
  simp only [playerCost_def, ubarStep_def]
  rw [sub_sub, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end

end Papers.arxiv_2105_12431
