module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.MeasureTheory.MeasurableSpace.List

/-!
# Definitions for Critical Galton–Watson Processes with Overlapping Generations

Formalizes the core definitions, canonical Ulam–Harris tree probability space, population process
$Z(t)$, survival and extinction probabilities $Q(t)$ and $P(t)$, and Section 3 auxiliary
functionals $\Phi(z)$, $W(t)$, $D(u,t)$, $\mathrm{E}_u(X)$, $\phi(t)$, $m(t)$, and $M(t)$ from
Serik Sagitov, *Critical branching as a pure death process coming down from infinity*
(`arXiv:2111.04274`).

## Main declarations

- `Papers.arxiv_2111_04274.gwoSubtree`, `Papers.arxiv_2111_04274.gwoTreeMeasure`:
  Ulam–Harris subtree shift and infinite-product GWO tree measure on `List ℕ → ℕ × List ℕ`.
- `Papers.arxiv_2111_04274.IsOrderedBirthLife`, `Papers.arxiv_2111_04274.IsGWOLifeLaw`,
  `Papers.arxiv_2111_04274.IsCriticalGWOLaw`,
  `Papers.arxiv_2111_04274.HasLifespanTailIndex`,
  `Papers.arxiv_2111_04274.HasFiniteGenerationLength`:
  life-record ordering $1 \le \tau_1 \le \dots \le \tau_N \le L$, criticality condition (1.1),
  lifespan tail condition (1.3), and finite mean generation length $a < \infty$.
- `Papers.arxiv_2111_04274.meanGenerationLength`, `Papers.arxiv_2111_04274.offspringMean`,
  `Papers.arxiv_2111_04274.offspringHalfVar`,
  `Papers.arxiv_2111_04274.asymptoticSurvivalConst`,
  `Papers.arxiv_2111_04274.gwoCompoundParam`:
  parameters $a$, $\mathrm{E}(N)$, $b = \frac{1}{2}\mathrm{Var}(N)$,
  $h = \frac{a + \sqrt{a^2 + 4bd}}{2b}$, and $c = 4bd a^{-2}$.
- `Papers.arxiv_2111_04274.gwoPop`, `Papers.arxiv_2111_04274.gwoPopReal`,
  `Papers.arxiv_2111_04274.gwoExtinctionProb`, `Papers.arxiv_2111_04274.gwoSurvivalProb`:
  population size $Z(t)$ and extinction/survival probabilities $P(t)$ and $Q(t)$.
- `Papers.arxiv_2111_04274.gwoPhi`, `Papers.arxiv_2111_04274.gwoTruncExpect`,
  `Papers.arxiv_2111_04274.gwoW`, `Papers.arxiv_2111_04274.gwoD`,
  `Papers.arxiv_2111_04274.gwoPhiRem`, `Papers.arxiv_2111_04274.gwoLogRem`,
  `Papers.arxiv_2111_04274.gwoMaxLogRem`,
  `Papers.arxiv_2111_04274.gwoProdCoeff`, `Papers.arxiv_2111_04274.gwoProdRem`:
  Section 3 functionals (3.3)–(3.6), (3.9), (3.13), $M(t)$, and Lemma 4 quantities.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Ulam–Harris Tree Space and GWO Life Laws -/

/-- Ulam–Harris subtree shift $\theta_v \omega$ at word $v \in \mathrm{List}\;\mathbb{N}$ on the
GWO configuration space $\mathrm{List}\;\mathbb{N} \to \mathbb{N} \times \mathrm{List}\;\mathbb{N}$,
defined by $(\theta_v \omega)(u) = \omega(v \mathbin{++} u)$. -/
def gwoSubtree (v : List ℕ) (ω : List ℕ → ℕ × List ℕ) : List ℕ → ℕ × List ℕ :=
  fun u ↦ ω (v ++ u)

/-- Definitional unfolding of `gwoSubtree`. -/
theorem gwoSubtree_def (v : List ℕ) (ω : List ℕ → ℕ × List ℕ) :
    gwoSubtree v ω = fun u ↦ ω (v ++ u) := by rfl

/-- Pointwise evaluation of `gwoSubtree`. -/
@[simp, grind =]
theorem gwoSubtree_apply (v : List ℕ) (ω : List ℕ → ℕ × List ℕ) (u : List ℕ) :
    gwoSubtree v ω u = ω (v ++ u) := by rfl

/-- Shifting at the root word `[]` is the identity. -/
@[simp, grind =]
theorem gwoSubtree_nil (ω : List ℕ → ℕ × List ℕ) :
    gwoSubtree [] ω = ω := by rfl

/-- Composition law for `gwoSubtree`:
$\theta_{v \mathbin{++} w} \omega = \theta_w (\theta_v \omega)$. -/
@[simp, grind =]
theorem gwoSubtree_append (v w : List ℕ) (ω : List ℕ → ℕ × List ℕ) :
    gwoSubtree (v ++ w) ω = gwoSubtree w (gwoSubtree v ω) :=
  funext fun u ↦ by simp [gwoSubtree_apply, List.append_assoc]

/-- Measurability of `gwoSubtree v` with respect to the product $\sigma$-algebra. -/
@[fun_prop]
theorem measurable_gwoSubtree (v : List ℕ) : Measurable (gwoSubtree v) :=
  measurable_pi_iff.mpr fun u ↦ measurable_pi_apply (v ++ u)

/-- Canonical infinite-product probability measure on Ulam–Harris GWO tree configurations
$\mathrm{List}\;\mathbb{N} \to \mathbb{N} \times \mathrm{List}\;\mathbb{N}$ assigning i.i.d.
life records with law $\mu$ to every node. -/
def gwoTreeMeasure (μ : Measure (ℕ × List ℕ)) : Measure (List ℕ → ℕ × List ℕ) :=
  Measure.infinitePi (fun _ : List ℕ ↦ μ)

/-- Definitional unfolding of `gwoTreeMeasure`. -/
theorem gwoTreeMeasure_def (μ : Measure (ℕ × List ℕ)) :
    gwoTreeMeasure μ = Measure.infinitePi (fun _ : List ℕ ↦ μ) := by rfl

/-- `gwoTreeMeasure μ` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureGwoTreeMeasure (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (gwoTreeMeasure μ) := by
  rw [gwoTreeMeasure_def]
  infer_instance

/-- Coordinate projection at node `u` is measure-preserving under `gwoTreeMeasure μ`. -/
theorem measurePreserving_eval_gwoTreeMeasure (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (u : List ℕ) :
    MeasurePreserving (fun ω : List ℕ → ℕ × List ℕ ↦ ω u) (gwoTreeMeasure μ) μ := by
  rw [gwoTreeMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : List ℕ ↦ μ) u

/-- Subtree shift `gwoSubtree v` is measure-preserving under `gwoTreeMeasure μ`. -/
theorem measurePreserving_gwoSubtree (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (v : List ℕ) :
    MeasurePreserving (gwoSubtree v) (gwoTreeMeasure μ) (gwoTreeMeasure μ) where
  measurable := measurable_gwoSubtree v
  map_eq := by
    rw [show gwoSubtree v = fun ω u ↦ ω (v ++ u) from rfl, gwoTreeMeasure_def]
    exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : List ℕ ↦ μ)
      (f := fun u ↦ v ++ u) (fun _ _ h ↦ List.append_cancel_left h)

/-- Life-record ordering condition from Section 1: a pair $r = (L, \tau)$ of death age
$L \in \mathbb{N}$ and birth ages $\tau = [\tau_1, \dots, \tau_N]$ satisfies $L \ge 1$ and
$1 \le \tau_1 \le \dots \le \tau_N \le L$. -/
def IsOrderedBirthLife (r : ℕ × List ℕ) : Prop :=
  1 ≤ r.1 ∧ r.2.Pairwise (· ≤ ·) ∧ ∀ s ∈ r.2, 1 ≤ s ∧ s ≤ r.1

/-- Definitional unfolding of `IsOrderedBirthLife`. -/
theorem isOrderedBirthLife_def (r : ℕ × List ℕ) :
    IsOrderedBirthLife r = (1 ≤ r.1 ∧ r.2.Pairwise (· ≤ ·) ∧ ∀ s ∈ r.2, 1 ≤ s ∧ s ≤ r.1) := by
  rfl

/-- Characterization of `IsOrderedBirthLife`. -/
@[simp, grind =]
theorem isOrderedBirthLife_iff (r : ℕ × List ℕ) :
    IsOrderedBirthLife r ↔ 1 ≤ r.1 ∧ r.2.Pairwise (· ≤ ·) ∧ ∀ s ∈ r.2, 1 ≤ s ∧ s ≤ r.1 := by
  rfl

/-- A probability measure $\mu$ on $\mathbb{N} \times \mathrm{List}\;\mathbb{N}$ is a GWO life law
if almost every life record $(L, \tau)$ satisfies $1 \le \tau_1 \le \dots \le \tau_N \le L$. -/
class IsGWOLifeLaw (μ : Measure (ℕ × List ℕ)) : Prop extends IsProbabilityMeasure μ where
  ae_orderedBirthLife : ∀ᵐ r ∂μ, IsOrderedBirthLife r

/-- Mean offspring number $\mathrm{E}(N) = \int \mathrm{length}(\tau) \, d\mu(L, \tau)$. -/
def offspringMean (μ : Measure (ℕ × List ℕ)) : ℝ :=
  ∫ r : ℕ × List ℕ, (r.2.length : ℝ) ∂μ

/-- Definitional unfolding of `offspringMean`. -/
theorem offspringMean_def (μ : Measure (ℕ × List ℕ)) :
    offspringMean μ = ∫ r : ℕ × List ℕ, (r.2.length : ℝ) ∂μ := by rfl

/-- Half-variance of the offspring number, $b := \frac{1}{2}\mathrm{Var}(N) =
\frac{1}{2}\int (N - 1)^2 \, d\mu$ in the critical regime $\mathrm{E}(N) = 1$. -/
def offspringHalfVar (μ : Measure (ℕ × List ℕ)) : ℝ :=
  (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) - 1) ^ 2 ∂μ) / 2

/-- Definitional unfolding of `offspringHalfVar`. -/
theorem offspringHalfVar_def (μ : Measure (ℕ × List ℕ)) :
    offspringHalfVar μ = (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) - 1) ^ 2 ∂μ) / 2 := by rfl

/-- Mean generation length $a := \mathrm{E}(\tau_1 + \dots + \tau_N) =
\int \mathrm{sum}(\tau) \, d\mu(L, \tau)$. -/
def meanGenerationLength (μ : Measure (ℕ × List ℕ)) : ℝ :=
  ∫ r : ℕ × List ℕ, (r.2.sum : ℝ) ∂μ

/-- Definitional unfolding of `meanGenerationLength`. -/
theorem meanGenerationLength_def (μ : Measure (ℕ × List ℕ)) :
    meanGenerationLength μ = ∫ r : ℕ × List ℕ, (r.2.sum : ℝ) ∂μ := by rfl

/-- Criticality and non-degenerate finite variance condition (1.1):
$\mathrm{E}(N) = 1$ and $0 < b < \infty$. -/
class IsCriticalGWOLaw (μ : Measure (ℕ × List ℕ)) : Prop extends IsGWOLifeLaw μ where
  integrable_offspringSq : Integrable (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) ^ 2)) μ
  offspringMean_eq_one : offspringMean μ = 1
  offspringHalfVar_pos : 0 < offspringHalfVar μ

/-- Lifespan tail condition (1.3):
$t^2 \mathrm{P}(L > t) \to d$ as $t \to \infty$ with $0 \le d < \infty$. -/
def HasLifespanTailIndex (μ : Measure (ℕ × List ℕ)) (d : ℝ) : Prop :=
  0 ≤ d ∧ Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1}) atTop (𝓝 d)

/-- Definitional unfolding of `HasLifespanTailIndex`. -/
theorem hasLifespanTailIndex_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) :
    HasLifespanTailIndex μ d =
      (0 ≤ d ∧
        Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1})
          atTop (𝓝 d)) :=
  by rfl

/-- Characterization of `HasLifespanTailIndex`. -/
@[simp, grind =]
theorem hasLifespanTailIndex_iff (μ : Measure (ℕ × List ℕ)) (d : ℝ) :
    HasLifespanTailIndex μ d ↔
      0 ≤ d ∧
        Tendsto (fun t : ℕ ↦ (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | t < r.1})
          atTop (𝓝 d) :=
  by rfl

/-- Finite mean generation length condition $a = \mathrm{E}(\tau_1 + \dots + \tau_N) < \infty$. -/
def HasFiniteGenerationLength (μ : Measure (ℕ × List ℕ)) : Prop :=
  Integrable (fun r : ℕ × List ℕ ↦ (r.2.sum : ℝ)) μ

/-- Definitional unfolding of `HasFiniteGenerationLength`. -/
theorem hasFiniteGenerationLength_def (μ : Measure (ℕ × List ℕ)) :
    HasFiniteGenerationLength μ = Integrable (fun r : ℕ × List ℕ ↦ (r.2.sum : ℝ)) μ := by rfl

/-- Characterization of `HasFiniteGenerationLength`. -/
@[simp, grind =]
theorem hasFiniteGenerationLength_iff (μ : Measure (ℕ × List ℕ)) :
    HasFiniteGenerationLength μ ↔ Integrable (fun r : ℕ × List ℕ ↦ (r.2.sum : ℝ)) μ := by rfl

/-- Asymptotic survival constant $h := \frac{a + \sqrt{a^2 + 4bd}}{2b}$ from (1.4). -/
def asymptoticSurvivalConst (μ : Measure (ℕ × List ℕ)) (d : ℝ) : ℝ :=
  (meanGenerationLength μ +
    Real.sqrt (meanGenerationLength μ ^ 2 + 4 * offspringHalfVar μ * d)) /
    (2 * offspringHalfVar μ)

/-- Definitional unfolding of `asymptoticSurvivalConst`. -/
theorem asymptoticSurvivalConst_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) :
    asymptoticSurvivalConst μ d =
      (meanGenerationLength μ +
        Real.sqrt (meanGenerationLength μ ^ 2 + 4 * offspringHalfVar μ * d)) /
        (2 * offspringHalfVar μ) := by rfl

/-- Compound parameter $c := 4 b d a^{-2}$ governing the limiting pure death process in
Theorem 1. -/
def gwoCompoundParam (μ : Measure (ℕ × List ℕ)) (d : ℝ) : ℝ :=
  4 * offspringHalfVar μ * d / (meanGenerationLength μ ^ 2)

/-- Definitional unfolding of `gwoCompoundParam`. -/
theorem gwoCompoundParam_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) :
    gwoCompoundParam μ d = 4 * offspringHalfVar μ * d / (meanGenerationLength μ ^ 2) := by rfl

/-! ### 2. Population Process $Z(t)$, Extinction $P(t)$, and Survival $Q(t)$ -/

/-- Population size $Z(\omega, t)$ of the GWO-process at discrete time $t \in \mathbb{N}$,
defined recursively via the branching decomposition (3.1):
$Z(t) = 1_{\{L > t\}} + \sum_{j=1}^N Z_j(t - \tau_j)$. -/
def gwoPop (ω : List ℕ → ℕ × List ℕ) (t : ℕ) : ℕ :=
  (if t < (ω []).1 then 1 else 0) +
    ∑ j ∈ Finset.range (ω []).2.length,
      if _h : 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t then
        gwoPop (gwoSubtree [j] ω) (t - (ω []).2.getD j 0)
      else 0
termination_by t
decreasing_by omega

/-- Branching unfolding equation (3.1) for `gwoPop`. -/
theorem gwoPop_def (ω : List ℕ → ℕ × List ℕ) (t : ℕ) :
    gwoPop ω t =
      (if t < (ω []).1 then 1 else 0) +
        ∑ j ∈ Finset.range (ω []).2.length,
          if 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t then
            gwoPop (gwoSubtree [j] ω) (t - (ω []).2.getD j 0)
          else 0 := by
  rw [gwoPop]
  simp only [dite_eq_ite]

/-- At time $t = 0$, $Z(\omega, 0) = 1$ whenever the founder has positive lifespan $L \ge 1$. -/
@[simp]
theorem gwoPop_zero_of_pos (ω : List ℕ → ℕ × List ℕ) (hL : 1 ≤ (ω []).1) :
    gwoPop ω 0 = 1 := by
  rw [gwoPop_def]
  have hsum : (∑ j ∈ Finset.range (ω []).2.length,
      if 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ 0 then
        gwoPop (gwoSubtree [j] ω) (0 - (ω []).2.getD j 0)
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · omega
    · rfl
  rw [hsum]
  have hpos : 0 < (ω []).1 := hL
  simp [hpos]

/-- Measurability of `gwoPop · t` on the Ulam–Harris product space for every $t \in \mathbb{N}$. -/
@[fun_prop]
theorem measurable_gwoPop (t : ℕ) : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ gwoPop ω t) := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    have hEq : (fun ω : List ℕ → ℕ × List ℕ ↦ gwoPop ω t) =
        fun ω ↦ (if t < (ω []).1 then 1 else 0) +
          ∑ j ∈ Finset.range (ω []).2.length,
            if 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t then
              gwoPop (gwoSubtree [j] ω) (t - (ω []).2.getD j 0)
            else 0 := funext fun ω ↦ gwoPop_def ω t
    rw [hEq]
    have hroot : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ ω []) := measurable_pi_apply []
    have h1 : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ if t < (ω []).1 then (1 : ℕ) else 0) :=
      (measurable_of_countable (fun r : ℕ × List ℕ ↦ if t < r.1 then (1 : ℕ) else 0)).comp hroot
    refine h1.add ?_
    have h2 : (fun ω : List ℕ → ℕ × List ℕ ↦
        ∑ j ∈ Finset.range (ω []).2.length,
          if 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t then
            gwoPop (gwoSubtree [j] ω) (t - (ω []).2.getD j 0)
          else 0) =
        (fun p : (ℕ × List ℕ) × (ℕ → ℕ → ℕ) ↦
          ∑ j ∈ Finset.range p.1.2.length,
            if 1 ≤ p.1.2.getD j 0 ∧ p.1.2.getD j 0 ≤ t then
              p.2 j (t - p.1.2.getD j 0)
            else 0) ∘
        (fun ω : List ℕ → ℕ × List ℕ ↦
          (ω [], fun (j : ℕ) (s : ℕ) ↦
            if s < t then gwoPop (gwoSubtree [j] ω) s else 0)) := by
      ext ω
      dsimp only [Function.comp_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with h1 h2
      · rfl
      · exfalso; omega
      · rfl
    rw [h2]
    have hf : Measurable (fun p : (ℕ × List ℕ) × (ℕ → ℕ → ℕ) ↦
        ∑ j ∈ Finset.range p.1.2.length,
          if 1 ≤ p.1.2.getD j 0 ∧ p.1.2.getD j 0 ≤ t then
            p.2 j (t - p.1.2.getD j 0)
          else 0) := by
      refine measurable_from_prod_countable_right fun r ↦ ?_
      refine Finset.measurable_sum (Finset.range r.2.length) fun j _ ↦ ?_
      by_cases h : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ t
      · simp only [h, and_self, ↓reduceIte]
        exact (measurable_pi_apply _).comp (measurable_pi_apply j)
      · simp only [h, ↓reduceIte]
        exact measurable_const
    have hg : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦
        (ω [], fun (j : ℕ) (s : ℕ) ↦
          if s < t then gwoPop (gwoSubtree [j] ω) s else 0)) := by
      refine hroot.prodMk (measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun s ↦ ?_)
      by_cases hs : s < t
      · simp only [hs, ↓reduceIte]
        exact (ih s hs).comp (measurable_gwoSubtree [j])
      · simp only [hs, ↓reduceIte]
        exact measurable_const
    exact hf.comp hg

/-- Real-time extension $Z(s)$ of the GWO population process for $s \in \mathbb{R}$, vanishing for
$s < 0$ (as specified below (3.1)) and equal to $Z(\lfloor s \rfloor)$ for $s \ge 0$. -/
def gwoPopReal (ω : List ℕ → ℕ × List ℕ) (s : ℝ) : ℕ :=
  if s < 0 then 0 else gwoPop ω (Nat.floor s)

/-- Definitional unfolding of `gwoPopReal`. -/
theorem gwoPopReal_def (ω : List ℕ → ℕ × List ℕ) (s : ℝ) :
    gwoPopReal ω s = if s < 0 then 0 else gwoPop ω (Nat.floor s) := by rfl

/-- Pointwise evaluation of `gwoPopReal` at a natural number $t \in \mathbb{N}$. -/
@[simp, grind =]
theorem gwoPopReal_natCast (ω : List ℕ → ℕ × List ℕ) (t : ℕ) :
    gwoPopReal ω (t : ℝ) = gwoPop ω t := by
  have h : ¬ ((t : ℝ) < 0) := not_lt.mpr (Nat.cast_nonneg t)
  simp [gwoPopReal_def, h]

/-- `gwoPopReal` vanishes at negative real times $s < 0$. -/
@[simp]
theorem gwoPopReal_of_lt_zero (ω : List ℕ → ℕ × List ℕ) {s : ℝ} (hs : s < 0) :
    gwoPopReal ω s = 0 := by
  simp [gwoPopReal_def, hs]

/-- `gwoPopReal` agrees with `gwoPop ω ⌊s⌋₊` for $s \ge 0$. -/
theorem gwoPopReal_of_nonneg (ω : List ℕ → ℕ × List ℕ) {s : ℝ} (hs : 0 ≤ s) :
    gwoPopReal ω s = gwoPop ω (Nat.floor s) := by
  have h : ¬ (s < 0) := not_lt.mpr hs
  simp [gwoPopReal_def, h]

/-- Measurability of `gwoPopReal · s` for any real time $s \in \mathbb{R}$. -/
@[fun_prop]
theorem measurable_gwoPopReal (s : ℝ) :
    Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ gwoPopReal ω s) := by
  by_cases hs : s < 0
  · simp only [gwoPopReal, hs, ↓reduceIte]
    exact measurable_const
  · simp only [gwoPopReal, hs, ↓reduceIte]
    exact measurable_gwoPop (Nat.floor s)

/-- Extinction probability $P(t) := \mathrm{P}(Z(t) = 0)$ at discrete time $t \in \mathbb{N}$. -/
def gwoExtinctionProb (μ : Measure (ℕ × List ℕ)) (t : ℕ) : ℝ :=
  (gwoTreeMeasure μ).real {ω | gwoPop ω t = 0}

/-- Definitional unfolding of `gwoExtinctionProb`. -/
theorem gwoExtinctionProb_def (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    gwoExtinctionProb μ t = (gwoTreeMeasure μ).real {ω | gwoPop ω t = 0} := by rfl

/-- Survival probability $Q(t) := \mathrm{P}(Z(t) > 0)$ at discrete time $t \in \mathbb{N}$. -/
def gwoSurvivalProb (μ : Measure (ℕ × List ℕ)) (t : ℕ) : ℝ :=
  (gwoTreeMeasure μ).real {ω | 0 < gwoPop ω t}

/-- Definitional unfolding of `gwoSurvivalProb`. -/
theorem gwoSurvivalProb_def (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    gwoSurvivalProb μ t = (gwoTreeMeasure μ).real {ω | 0 < gwoPop ω t} := by rfl

/-- Real-time extinction probability $P(s) := \mathrm{P}(Z(s) = 0)$ for $s \in \mathbb{R}$
(equal to $1$ for $s < 0$). -/
def gwoExtinctionProbReal (μ : Measure (ℕ × List ℕ)) (s : ℝ) : ℝ :=
  (gwoTreeMeasure μ).real {ω | gwoPopReal ω s = 0}

/-- Definitional unfolding of `gwoExtinctionProbReal`. -/
theorem gwoExtinctionProbReal_def (μ : Measure (ℕ × List ℕ)) (s : ℝ) :
    gwoExtinctionProbReal μ s = (gwoTreeMeasure μ).real {ω | gwoPopReal ω s = 0} := by rfl

/-- Real-time survival probability $Q(s) := \mathrm{P}(Z(s) > 0)$ for $s \in \mathbb{R}$
(equal to $0$ for $s < 0$). -/
def gwoSurvivalProbReal (μ : Measure (ℕ × List ℕ)) (s : ℝ) : ℝ :=
  (gwoTreeMeasure μ).real {ω | 0 < gwoPopReal ω s}

/-- Definitional unfolding of `gwoSurvivalProbReal`. -/
theorem gwoSurvivalProbReal_def (μ : Measure (ℕ × List ℕ)) (s : ℝ) :
    gwoSurvivalProbReal μ s = (gwoTreeMeasure μ).real {ω | 0 < gwoPopReal ω s} := by rfl

/-- `gwoExtinctionProbReal` at a natural number $t \in \mathbb{N}$ equals `gwoExtinctionProb`. -/
@[simp, grind =]
theorem gwoExtinctionProbReal_natCast (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    gwoExtinctionProbReal μ (t : ℝ) = gwoExtinctionProb μ t := by
  simp [gwoExtinctionProbReal_def, gwoExtinctionProb_def]

/-- `gwoSurvivalProbReal` at a natural number $t \in \mathbb{N}$ equals `gwoSurvivalProb`. -/
@[simp, grind =]
theorem gwoSurvivalProbReal_natCast (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    gwoSurvivalProbReal μ (t : ℝ) = gwoSurvivalProb μ t := by
  simp [gwoSurvivalProbReal_def, gwoSurvivalProb_def]

/-! ### 3. Section 3 Functionals $\Phi(z)$, $\mathrm{E}_u$, $W(t)$, $D(u,t)$, $\phi(t)$, $m(t)$ -/

/-- Generating-function remainder $\Phi(z) := \mathrm{E}((1 - z)^N - 1 + N z)$ from (3.3). -/
def gwoPhi (μ : Measure (ℕ × List ℕ)) (z : ℝ) : ℝ :=
  ∫ r : ℕ × List ℕ, ((1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) ∂μ

/-- Definitional unfolding of `gwoPhi`. -/
theorem gwoPhi_def (μ : Measure (ℕ × List ℕ)) (z : ℝ) :
    gwoPhi μ z =
      ∫ r : ℕ × List ℕ, ((1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) ∂μ := by
  rfl

/-- Value of `gwoPhi` at $z = 0$. -/
@[simp, grind =]
theorem gwoPhi_zero (μ : Measure (ℕ × List ℕ)) : gwoPhi μ 0 = 0 := by
  simp [gwoPhi_def]

/-- Truncated expectation $\mathrm{E}_u(X) := \mathrm{E}(X; L \le u)$ on the founder life space
from (3.6). -/
def gwoTruncExpect (μ : Measure (ℕ × List ℕ)) (u : ℝ) (X : ℕ × List ℕ → ℝ) : ℝ :=
  ∫ r in {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}, X r ∂μ

/-- Definitional unfolding of `gwoTruncExpect`. -/
theorem gwoTruncExpect_def (μ : Measure (ℕ × List ℕ)) (u : ℝ) (X : ℕ × List ℕ → ℝ) :
    gwoTruncExpect μ u X = ∫ r in {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}, X r ∂μ := by rfl

/-- Sum of daughter survival probabilities $\sum_{j=1}^N Q(t - \tau_j)$ for a founder record
$r = (L, \tau)$. -/
def gwoDaughterSurvivalSum (μ : Measure (ℕ × List ℕ)) (t : ℝ) (r : ℕ × List ℕ) : ℝ :=
  ∑ j ∈ Finset.range r.2.length, gwoSurvivalProbReal μ (t - (r.2.getD j 0 : ℝ))

/-- Definitional unfolding of `gwoDaughterSurvivalSum`. -/
theorem gwoDaughterSurvivalSum_def (μ : Measure (ℕ × List ℕ)) (t : ℝ) (r : ℕ × List ℕ) :
    gwoDaughterSurvivalSum μ t r =
      ∑ j ∈ Finset.range r.2.length, gwoSurvivalProbReal μ (t - (r.2.getD j 0 : ℝ)) := by rfl

/-- Product of daughter extinction probabilities $\prod_{j=1}^N P(t - \tau_j)$ for a founder record
$r = (L, \tau)$. -/
def gwoDaughterExtinctionProd (μ : Measure (ℕ × List ℕ)) (t : ℝ) (r : ℕ × List ℕ) : ℝ :=
  ∏ j ∈ Finset.range r.2.length, gwoExtinctionProbReal μ (t - (r.2.getD j 0 : ℝ))

/-- Definitional unfolding of `gwoDaughterExtinctionProd`. -/
theorem gwoDaughterExtinctionProd_def (μ : Measure (ℕ × List ℕ)) (t : ℝ) (r : ℕ × List ℕ) :
    gwoDaughterExtinctionProd μ t r =
      ∏ j ∈ Finset.range r.2.length, gwoExtinctionProbReal μ (t - (r.2.getD j 0 : ℝ)) := by rfl

/-- Random variable $W(t) := (1 - h t^{-1})^N + N h t^{-1} - \sum_{j=1}^N Q(t - \tau_j) -
\prod_{j=1}^N P(t - \tau_j)$ from (3.4). -/
def gwoW (μ : Measure (ℕ × List ℕ)) (d t : ℝ) (r : ℕ × List ℕ) : ℝ :=
  (1 - asymptoticSurvivalConst μ d * t⁻¹) ^ r.2.length +
    (r.2.length : ℝ) * asymptoticSurvivalConst μ d * t⁻¹ -
    gwoDaughterSurvivalSum μ t r -
    gwoDaughterExtinctionProd μ t r

/-- Definitional unfolding of `gwoW`. -/
theorem gwoW_def (μ : Measure (ℕ × List ℕ)) (d t : ℝ) (r : ℕ × List ℕ) :
    gwoW μ d t r =
      (1 - asymptoticSurvivalConst μ d * t⁻¹) ^ r.2.length +
        (r.2.length : ℝ) * asymptoticSurvivalConst μ d * t⁻¹ -
        gwoDaughterSurvivalSum μ t r -
        gwoDaughterExtinctionProd μ t r := by rfl

/-- Remainder functional $D(u, t) := \mathrm{E}(1 - \prod_{j=1}^N P(t - \tau_j); u < L \le t) +
\mathrm{E}((1 - h t^{-1})^N - 1 + N h t^{-1}; L > u)$ from (3.5). -/
def gwoD (μ : Measure (ℕ × List ℕ)) (d u t : ℝ) : ℝ :=
  (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t},
    (1 - gwoDaughterExtinctionProd μ t r) ∂μ) +
  (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
    ((1 - asymptoticSurvivalConst μ d * t⁻¹) ^ r.2.length - 1 +
      (r.2.length : ℝ) * asymptoticSurvivalConst μ d * t⁻¹) ∂μ)

/-- Definitional unfolding of `gwoD`. -/
theorem gwoD_def (μ : Measure (ℕ × List ℕ)) (d u t : ℝ) :
    gwoD μ d u t =
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ t},
        (1 - gwoDaughterExtinctionProd μ t r) ∂μ) +
      (∫ r in {r : ℕ × List ℕ | u < (r.1 : ℝ)},
        ((1 - asymptoticSurvivalConst μ d * t⁻¹) ^ r.2.length - 1 +
          (r.2.length : ℝ) * asymptoticSurvivalConst μ d * t⁻¹) ∂μ) := by rfl

/-- Rescaled survival remainder $\phi(t) := t Q(t) - h$ defined by (3.9):
$Q(t) = \frac{h + \phi(t)}{t}$ for $t \ge 1$. -/
def gwoPhiRem (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * gwoSurvivalProb μ t - asymptoticSurvivalConst μ d

/-- Definitional unfolding of `gwoPhiRem`. -/
theorem gwoPhiRem_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) :
    gwoPhiRem μ d t = (t : ℝ) * gwoSurvivalProb μ t - asymptoticSurvivalConst μ d := by rfl

/-- Logarithmic remainder $m(t) := |\phi(t)| \ln t$ from (3.13). -/
def gwoLogRem (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) : ℝ :=
  |gwoPhiRem μ d t| * Real.log (t : ℝ)

/-- Definitional unfolding of `gwoLogRem`. -/
theorem gwoLogRem_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) :
    gwoLogRem μ d t = |gwoPhiRem μ d t| * Real.log (t : ℝ) := by rfl

/-- Running maximum $M(t) := \max_{1 \le j \le t} m(j)$ from Section 3.4 (equal to $0$ at
$t = 0$). -/
def gwoMaxLogRem (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) : ℝ :=
  if ht : 1 ≤ t then
    ((Finset.Icc 1 t).image (gwoLogRem μ d)).max'
      (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ _)
  else 0

/-- Definitional unfolding of `gwoMaxLogRem`. -/
theorem gwoMaxLogRem_def (μ : Measure (ℕ × List ℕ)) (d : ℝ) (t : ℕ) :
    gwoMaxLogRem μ d t =
      if ht : 1 ≤ t then
        ((Finset.Icc 1 t).image (gwoLogRem μ d)).max'
          (Finset.Nonempty.image ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht⟩⟩ _)
      else 0 := by rfl

/-- Product-difference telescoping coefficient
$r_j := \prod_{i=1}^{j-1}(1 - g_i) \prod_{i=j+1}^k (1 - f_i)$ from Lemma 4. -/
def gwoProdCoeff (k : ℕ) (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.Ico 1 j, (1 - g i)) * (∏ i ∈ Finset.Icc (j + 1) k, (1 - f i))

/-- Definitional unfolding of `gwoProdCoeff`. -/
theorem gwoProdCoeff_def (k : ℕ) (f g : ℕ → ℝ) (j : ℕ) :
    gwoProdCoeff k f g j =
      (∏ i ∈ Finset.Ico 1 j, (1 - g i)) * (∏ i ∈ Finset.Icc (j + 1) k, (1 - f i)) := by rfl

/-- Second-order remainder $R_j$ in $1 - r_j = \sum_{i=1}^{j-1} g_i + \sum_{i=j+1}^k f_i - R_j$
from Lemma 4. -/
def gwoProdRem (k : ℕ) (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc (j + 1) k,
    f i * (1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m))) +
  (∑ i ∈ Finset.Ico 1 j,
    g i * (1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) * (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m))))

/-- Definitional unfolding of `gwoProdRem`. -/
theorem gwoProdRem_def (k : ℕ) (f g : ℕ → ℝ) (j : ℕ) :
    gwoProdRem k f g j =
      (∑ i ∈ Finset.Icc (j + 1) k,
        f i * (1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m))) +
      (∑ i ∈ Finset.Ico 1 j,
        g i * (1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) *
          (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m)))) := by rfl

end Papers.arxiv_2111_04274
