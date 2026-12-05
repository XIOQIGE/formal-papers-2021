module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration

import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Controlled Branching Processes: Definition, Filtration, and Criticality Hypotheses

This module formalizes the foundational setup of controlled branching processes (CBPs) from
Sections 1–2 of González, Martín-Chávez, and del Puerto (`arXiv:2112.09887`,
*Stochastic Models* 39(1), 2023, 232–248), together with a concrete non-degenerate realization:

1. **Controlled branching process (`ControlledBranchingProcess`)**: on a probability space
   $(\Omega, \mathcal{F}, P)$, an i.i.d. array $\{X_{n,j} : n, j \in \mathbb{N}\}$ of
   $\mathbb{N}$-valued offspring variables with finite mean $m$ and variance $\sigma^2$, a
   sequence of independent generation-level random control families
   $\{\phi_n(\cdot) : n \in \mathbb{N}\}$ of $\mathbb{N}$-valued control variables with stationary
   one-dimensional distributions $\phi_n(k) \stackrel{d}{=} \phi_0(k)$, finite mean
   $\varepsilon(k)$, and finite variance $\nu^2(k)$ (allowing arbitrary within-generation dependence
   across $k$, such as branching processes with random immigration $\phi_n(k) = k + I_n$), and an
   independent square-integrable initial population $Z_0 : \Omega \to \mathbb{N}$, generating the
   recursive process $Z_{n+1} = \sum_{j=0}^{\phi_n(Z_n)-1} X_{n,j}$
   (`ControlledBranchingProcess.gen`) and its natural filtration
   $\mathcal{F}_n = \sigma(Z_0, \dots, Z_n)$ (`ControlledBranchingProcess.natFiltration`).
2. **Criticality and control-variance growth (`IsCriticalCBP`)**: standing hypotheses (A1)
   $\tau_m(k) = m \varepsilon(k) k^{-1} = 1 + k^{-1}\alpha$ for $k \ge 1$ ($\alpha > 0$) with
   $\varepsilon(0) = \alpha m^{-1}$, and (A2) $\nu^2(k) = O(k^\beta)$ as $k \to \infty$ for some
   $\beta < 1$, together with the resulting positivity $m > 0$, exact formula
   $\varepsilon(k) = (k + \alpha) m^{-1}$ for all $k \in \mathbb{N}$, global power bound
   $\nu^2(k) \le C k^\beta$ (`IsCriticalCBP.exists_controlVar_le_rpow`), and linear variance bound
   $\nu^2(k) \le C k$ (`IsCriticalCBP.exists_controlVar_le_linear`) for $k \ge 1$.
3. **Intended-domain witness (`exists_nontrivial_criticalCBP`)**: explicit product-measure
   construction of a critical Bienaymé–Galton–Watson process with random immigration
   $\phi_n(k) = k + I_n$ ($I_n \in \{0, 2\}$ fair, $\nu^2(k) = 1 > 0$), fair $\{0, 2\}$-offspring
   with $m = 1, \sigma^2 = 1$, and random initial population $Z_0 \in \{0, 2\}$, $\alpha = 1$.

## Main declarations

* `Papers.arxiv_2112_09887.ControlledBranchingProcess`: bundled probabilistic data of a
  controlled branching process with square-integrable offspring, control, and initial variables.
* `Papers.arxiv_2112_09887.ControlledBranchingProcess.gen`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.genReal`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.offspringMean`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.offspringVar`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.controlMean`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.controlVar`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.meanGrowthRate`,
  `Papers.arxiv_2112_09887.ControlledBranchingProcess.natFiltration`.
* `Papers.arxiv_2112_09887.IsCriticalCBP`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.offspringMean_pos`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.controlMean_eq`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.exists_controlVar_le_rpow`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.exists_controlVar_le_linear`.
* `Papers.arxiv_2112_09887.exists_nontrivial_criticalCBP`: joint inhabitation witness with
  strictly positive control variance $\nu^2(k) = 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 1, eq. (1): `ControlledBranchingProcess`,
  `ControlledBranchingProcess.gen`, `ControlledBranchingProcess.genReal`.
* Section 2, eq. (4): `ControlledBranchingProcess.controlMean`,
  `ControlledBranchingProcess.controlVar`, `ControlledBranchingProcess.meanGrowthRate`,
  `ControlledBranchingProcess.natFiltration`.
* Section 2, hypotheses A1) and A2) (lines 145–158): `IsCriticalCBP`,
  `IsCriticalCBP.offspringMean_pos`, `IsCriticalCBP.controlMean_eq`,
  `IsCriticalCBP.exists_controlVar_le_rpow`, `IsCriticalCBP.exists_controlVar_le_linear`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2112_09887

/-! ### 1. Controlled branching processes and natural filtration -/

section Definition

/-- Index type labeling the mutually independent random ingredients of a controlled branching
process: `Sum.inl (n, j)` indexes offspring $X_{n,j}$, `Sum.inr (Sum.inl n)` indexes the entire
generation-$n$ control family $k \mapsto \phi_n(k)$, and `Sum.inr (Sum.inr ())` indexes the
initial population $Z_0$. -/
abbrev CBPIngredientIdx : Type := (ℕ × ℕ) ⊕ (ℕ ⊕ Unit)

/-- Dependent value type for each mutually independent ingredient of a controlled branching
process: $\mathbb{N}$ for individual offspring counts $X_{n,j}$ and the initial population $Z_0$,
and $\mathbb{N} \to \mathbb{N}$ for the generation-$n$ control family $\phi_n(\cdot)$. -/
def CBPIngredientVal : CBPIngredientIdx → Type
  | Sum.inl _ => ℕ
  | Sum.inr (Sum.inl _) => ℕ → ℕ
  | Sum.inr (Sum.inr _) => ℕ

/-- Canonical measurable space structure on `CBPIngredientVal i` (discrete on $\mathbb{N}$ and
product $\sigma$-algebra on $\mathbb{N} \to \mathbb{N}$). -/
scoped instance instMeasurableSpaceCBPIngredientVal :
    (i : CBPIngredientIdx) → MeasurableSpace (CBPIngredientVal i)
  | Sum.inl _ => inferInstanceAs (MeasurableSpace ℕ)
  | Sum.inr (Sum.inl _) => inferInstanceAs (MeasurableSpace (ℕ → ℕ))
  | Sum.inr (Sum.inr _) => inferInstanceAs (MeasurableSpace ℕ)

/-- A **controlled branching process** (CBP) on a probability space `(Ω, mΩ, P)` with
square-integrable offspring variables `X_{n,j}`, square-integrable generation-level control
families `φ_n(·)` with stationary one-dimensional distributions, and square-integrable initial
population `Z_0`, mutually independent across offspring indices, generations, and `Z_0`. -/
structure ControlledBranchingProcess (Ω : Type*) [mΩ : MeasurableSpace Ω] (P : Measure Ω) where
  /-- Offspring count `X_{n,j}` of the `j`-th individual in generation `n`. -/
  offspring : ℕ → ℕ → Ω → ℕ
  /-- Random control variable `φ_n(k)` determining the number of progenitors when `Z_n = k`. -/
  control : ℕ → ℕ → Ω → ℕ
  /-- Initial generation size `Z_0`. -/
  initPop : Ω → ℕ
  /-- Measurability of `offspring n j`. -/
  measurable_offspring : ∀ n j, Measurable (offspring n j)
  /-- Measurability of `control n k`. -/
  measurable_control : ∀ n k, Measurable (control n k)
  /-- Measurability of `initPop`. -/
  measurable_initPop : Measurable initPop
  /-- Mutual independence of all offspring variables, per-generation control families
  `k ↦ φ_n(k)`, and the initial population `Z_0`. -/
  iIndep : iIndepFun (β := CBPIngredientVal)
    (fun i ω ↦ match i with
      | Sum.inl (n, j) => offspring n j ω
      | Sum.inr (Sum.inl n) => fun k ↦ control n k ω
      | Sum.inr (Sum.inr ()) => initPop ω) P
  /-- Identical distribution of all offspring variables `X_{n,j}` with `X_{0,0}`. -/
  identDistrib_offspring : ∀ n j, IdentDistrib (offspring n j) (offspring 0 0) P P
  /-- Stationarity of one-dimensional control laws: `φ_n(k)` has the same law as `φ_0(k)`. -/
  identDistrib_control : ∀ n k, IdentDistrib (control n k) (control 0 k) P P
  /-- Finite second moment of offspring size `X_{0,0}`. -/
  memLp_offspring : MemLp (fun ω ↦ (offspring 0 0 ω : ℝ)) 2 P
  /-- Finite second moment of control size `φ_0(k)` for every `k : ℕ`. -/
  memLp_control : ∀ k, MemLp (fun ω ↦ (control 0 k ω : ℝ)) 2 P
  /-- Finite second moment of initial population size `Z_0`. -/
  memLp_initPop : MemLp (fun ω ↦ (initPop ω : ℝ)) 2 P

namespace ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The `n`-th generation size $Z_n$ of a controlled branching process, defined recursively by
$Z_0 = \mathrm{initPop}$ and $Z_{n+1} = \sum_{j=0}^{\phi_n(Z_n)-1} X_{n,j}$. -/
def gen (cbp : ControlledBranchingProcess Ω P) : ℕ → Ω → ℕ
  | 0, ω => cbp.initPop ω
  | n + 1, ω => ∑ j ∈ Finset.range (cbp.control n (cbp.gen n ω) ω), cbp.offspring n j ω

/-- Definitional recursion equation for `ControlledBranchingProcess.gen` at generation `0`. -/
@[simp, grind =]
lemma gen_zero (cbp : ControlledBranchingProcess Ω P) (ω : Ω) :
    cbp.gen 0 ω = cbp.initPop ω := rfl

/-- Recursive step equation for `ControlledBranchingProcess.gen`. -/
@[simp, grind =]
lemma gen_succ (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) :
    cbp.gen (n + 1) ω =
      ∑ j ∈ Finset.range (cbp.control n (cbp.gen n ω) ω), cbp.offspring n j ω := rfl

/-- Real-valued `n`-th generation size `(Z_n : ℝ)`. -/
def genReal (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) : ℝ :=
  (cbp.gen n ω : ℝ)

/-- Definitional unfolding of `ControlledBranchingProcess.genReal`. -/
lemma genReal_def (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) :
    cbp.genReal n ω = (cbp.gen n ω : ℝ) := rfl

/-- Pointwise evaluation of `ControlledBranchingProcess.genReal` at generation `0`. -/
@[simp, grind =]
lemma genReal_zero (cbp : ControlledBranchingProcess Ω P) (ω : Ω) :
    cbp.genReal 0 ω = (cbp.initPop ω : ℝ) := rfl

/-- Recursive step equation for `ControlledBranchingProcess.genReal`. -/
@[simp, grind =]
lemma genReal_succ (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) :
    cbp.genReal (n + 1) ω =
      ∑ j ∈ Finset.range (cbp.control n (cbp.gen n ω) ω), (cbp.offspring n j ω : ℝ) := by
  simp [genReal, gen_succ]

/-- Nonnegativity of `cbp.genReal n ω`. -/
theorem genReal_nonneg (cbp : ControlledBranchingProcess Ω P) (n : ℕ) (ω : Ω) :
    0 ≤ cbp.genReal n ω := Nat.cast_nonneg _

/-- Measurability of `cbp.gen n` for every generation `n : ℕ`. -/
theorem measurable_gen (cbp : ControlledBranchingProcess Ω P) :
    ∀ n : ℕ, Measurable (cbp.gen n)
  | 0 => cbp.measurable_initPop
  | n + 1 => by
      have ih := cbp.measurable_gen n
      have hctrl : Measurable (fun ω ↦ cbp.control n (cbp.gen n ω) ω) := by
        have hpair : Measurable (fun ω ↦ (cbp.gen n ω, ω)) := ih.prodMk measurable_id
        have heval : Measurable (fun p : ℕ × Ω ↦ cbp.control n p.1 p.2) :=
          measurable_from_prod_countable_right fun k ↦ cbp.measurable_control n k
        exact heval.comp hpair
      have hsum : Measurable (fun p : ℕ × Ω ↦ ∑ j ∈ Finset.range p.1, cbp.offspring n j p.2) :=
        measurable_from_prod_countable_right fun m ↦
          Finset.measurable_sum (Finset.range m) fun j _ ↦ cbp.measurable_offspring n j
      exact hsum.comp (hctrl.prodMk measurable_id)

/-- Measurability of `cbp.genReal n` for every generation `n : ℕ`. -/
theorem measurable_genReal (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Measurable (cbp.genReal n) :=
  measurable_from_top.comp (cbp.measurable_gen n)

/-- Offspring mean $m = E[X_{0,0}]$. -/
noncomputable def offspringMean (cbp : ControlledBranchingProcess Ω P) : ℝ :=
  ∫ ω, (cbp.offspring 0 0 ω : ℝ) ∂P

/-- Offspring variance $\sigma^2 = \mathrm{Var}[X_{0,0}]$. -/
noncomputable def offspringVar (cbp : ControlledBranchingProcess Ω P) : ℝ :=
  variance (fun ω ↦ (cbp.offspring 0 0 ω : ℝ)) P

/-- Control mean $\varepsilon(k) = E[\phi_0(k)]$. -/
noncomputable def controlMean (cbp : ControlledBranchingProcess Ω P) (k : ℕ) : ℝ :=
  ∫ ω, (cbp.control 0 k ω : ℝ) ∂P

/-- Control variance $\nu^2(k) = \mathrm{Var}[\phi_0(k)]$. -/
noncomputable def controlVar (cbp : ControlledBranchingProcess Ω P) (k : ℕ) : ℝ :=
  variance (fun ω ↦ (cbp.control 0 k ω : ℝ)) P

/-- Mean growth rate $\tau_m(k) = m \varepsilon(k) k^{-1}$ for generation size $k$. -/
noncomputable def meanGrowthRate (cbp : ControlledBranchingProcess Ω P) (k : ℕ) : ℝ :=
  cbp.offspringMean * cbp.controlMean k * (k : ℝ)⁻¹

/-- Definitional unfolding of `ControlledBranchingProcess.meanGrowthRate`. -/
lemma meanGrowthRate_def (cbp : ControlledBranchingProcess Ω P) (k : ℕ) :
    cbp.meanGrowthRate k = cbp.offspringMean * cbp.controlMean k * (k : ℝ)⁻¹ := rfl

/-- Nonnegativity of `cbp.offspringMean`. -/
theorem offspringMean_nonneg (cbp : ControlledBranchingProcess Ω P) :
    0 ≤ cbp.offspringMean :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Nonnegativity of `cbp.offspringVar`. -/
theorem offspringVar_nonneg (cbp : ControlledBranchingProcess Ω P) :
    0 ≤ cbp.offspringVar := variance_nonneg _ _

/-- Nonnegativity of `cbp.controlMean k`. -/
theorem controlMean_nonneg (cbp : ControlledBranchingProcess Ω P) (k : ℕ) :
    0 ≤ cbp.controlMean k :=
  integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Nonnegativity of `cbp.controlVar k`. -/
theorem controlVar_nonneg (cbp : ControlledBranchingProcess Ω P) (k : ℕ) :
    0 ≤ cbp.controlVar k := variance_nonneg _ _

/-- Natural filtration $\mathcal{F}_n = \sigma(Z_0, Z_1, \dots, Z_n)$ of the controlled branching
process. -/
noncomputable def natFiltration (cbp : ControlledBranchingProcess Ω P) : Filtration ℕ mΩ :=
  Filtration.natural cbp.genReal fun n ↦ (cbp.measurable_genReal n).stronglyMeasurable

/-- Definitional unfolding of `ControlledBranchingProcess.natFiltration`. -/
lemma natFiltration_def (cbp : ControlledBranchingProcess Ω P) :
    cbp.natFiltration =
      Filtration.natural cbp.genReal fun n ↦ (cbp.measurable_genReal n).stronglyMeasurable := rfl

/-- `cbp.genReal n` is `cbp.natFiltration n`-measurable. -/
theorem measurable_genReal_natFiltration (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Measurable[cbp.natFiltration n] (cbp.genReal n) :=
  (Filtration.stronglyAdapted_natural
    (fun k ↦ (cbp.measurable_genReal k).stronglyMeasurable) n).measurable

/-- `cbp.gen n` is `cbp.natFiltration n`-measurable. -/
theorem measurable_gen_natFiltration (cbp : ControlledBranchingProcess Ω P) (n : ℕ) :
    Measurable[cbp.natFiltration n] (cbp.gen n) := by
  intro s _
  rw [← Set.biUnion_preimage_singleton]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have heq : cbp.gen n ⁻¹' {k} = cbp.genReal n ⁻¹' {(k : ℝ)} := by
    ext ω
    simp [genReal_def]
  rw [heq]
  exact cbp.measurable_genReal_natFiltration n (measurableSet_singleton (k : ℝ))

/-- All offspring variables `X_{n,j}` have mean equal to `cbp.offspringMean`. -/
theorem integral_offspring_eq (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) :
    ∫ ω, (cbp.offspring n j ω : ℝ) ∂P = cbp.offspringMean := by
  have hid : IdentDistrib (fun ω ↦ (cbp.offspring n j ω : ℝ))
      (fun ω ↦ (cbp.offspring 0 0 ω : ℝ)) P P :=
    (cbp.identDistrib_offspring n j).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.integral_eq

/-- All offspring variables `X_{n,j}` belong to $L^2(P)$. -/
theorem memLp_offspring_at (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) :
    MemLp (fun ω ↦ (cbp.offspring n j ω : ℝ)) 2 P := by
  have hid : IdentDistrib (fun ω ↦ (cbp.offspring n j ω : ℝ))
      (fun ω ↦ (cbp.offspring 0 0 ω : ℝ)) P P :=
    (cbp.identDistrib_offspring n j).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.memLp_iff.mpr cbp.memLp_offspring

/-- All offspring variables `X_{n,j}` have variance equal to `cbp.offspringVar`. -/
theorem variance_offspring_eq (cbp : ControlledBranchingProcess Ω P) (n j : ℕ) :
    variance (fun ω ↦ (cbp.offspring n j ω : ℝ)) P = cbp.offspringVar := by
  have hid : IdentDistrib (fun ω ↦ (cbp.offspring n j ω : ℝ))
      (fun ω ↦ (cbp.offspring 0 0 ω : ℝ)) P P :=
    (cbp.identDistrib_offspring n j).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.variance_eq

/-- All control variables `φ_n(k)` have mean equal to `cbp.controlMean k`. -/
theorem integral_control_eq (cbp : ControlledBranchingProcess Ω P) (n k : ℕ) :
    ∫ ω, (cbp.control n k ω : ℝ) ∂P = cbp.controlMean k := by
  have hid : IdentDistrib (fun ω ↦ (cbp.control n k ω : ℝ))
      (fun ω ↦ (cbp.control 0 k ω : ℝ)) P P :=
    (cbp.identDistrib_control n k).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.integral_eq

/-- All control variables `φ_n(k)` belong to $L^2(P)$. -/
theorem memLp_control_at (cbp : ControlledBranchingProcess Ω P) (n k : ℕ) :
    MemLp (fun ω ↦ (cbp.control n k ω : ℝ)) 2 P := by
  have hid : IdentDistrib (fun ω ↦ (cbp.control n k ω : ℝ))
      (fun ω ↦ (cbp.control 0 k ω : ℝ)) P P :=
    (cbp.identDistrib_control n k).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.memLp_iff.mpr (cbp.memLp_control k)

/-- All control variables `φ_n(k)` have variance equal to `cbp.controlVar k`. -/
theorem variance_control_eq (cbp : ControlledBranchingProcess Ω P) (n k : ℕ) :
    variance (fun ω ↦ (cbp.control n k ω : ℝ)) P = cbp.controlVar k := by
  have hid : IdentDistrib (fun ω ↦ (cbp.control n k ω : ℝ))
      (fun ω ↦ (cbp.control 0 k ω : ℝ)) P P :=
    (cbp.identDistrib_control n k).comp (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))
  exact hid.variance_eq

end ControlledBranchingProcess

/-! ### 2. Criticality and control-variance growth hypotheses (A1 and A2) -/

/-- Standing criticality and control-variance growth assumptions (A1) and (A2) for a controlled
branching process:
- (A1) $\tau_m(k) = 1 + k^{-1}\alpha$ for all $k \ge 1$ with $\alpha > 0$, together with
  $\varepsilon(0) = \alpha m^{-1}$;
- (A2) $\nu^2(k) = O(k^\beta)$ as $k \to \infty$ for some $\beta < 1$. -/
structure IsCriticalCBP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (cbp : ControlledBranchingProcess Ω P) where
  /-- Critical drift rate $\alpha > 0$. -/
  α : ℝ
  /-- Strict positivity $\alpha > 0$. -/
  α_pos : 0 < α
  /-- Hypothesis (A1): $\tau_m(k) = 1 + k^{-1}\alpha$ for all $k \ge 1$. -/
  meanGrowthRate_eq : ∀ k : ℕ, 1 ≤ k → cbp.meanGrowthRate k = 1 + (k : ℝ)⁻¹ * α
  /-- Boundary normalization $\varepsilon(0) = \alpha m^{-1}$ at generation size $0$. -/
  controlMean_zero : cbp.controlMean 0 = α * cbp.offspringMean⁻¹
  /-- Sublinear variance exponent $\beta < 1$. -/
  β : ℝ
  /-- Sublinearity $\beta < 1$. -/
  β_lt_one : β < 1
  /-- Hypothesis (A2): $\nu^2(k) = O(k^\beta)$ as $k \to \infty$. -/
  controlVar_isBigO : (fun k : ℕ ↦ cbp.controlVar k) =O[atTop] fun k : ℕ ↦ (k : ℝ) ^ β

namespace IsCriticalCBP

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-- Under hypothesis (A1) with $\alpha > 0$, the offspring mean $m$ is strictly positive. -/
theorem offspringMean_pos (hcrit : IsCriticalCBP cbp) : 0 < cbp.offspringMean := by
  refine lt_of_le_of_ne cbp.offspringMean_nonneg fun hm0 ↦ ?_
  have h1 := hcrit.meanGrowthRate_eq 1 le_rfl
  rw [ControlledBranchingProcess.meanGrowthRate_def, ← hm0] at h1
  simp only [Nat.cast_one, inv_one, zero_mul, mul_one] at h1
  linarith [hcrit.α_pos]

/-- Under hypothesis (A1) and $\varepsilon(0) = \alpha m^{-1}$, the control mean satisfies
$\varepsilon(k) = (k + \alpha) m^{-1}$ for every $k \in \mathbb{N}$. -/
theorem controlMean_eq (hcrit : IsCriticalCBP cbp) (k : ℕ) :
    cbp.controlMean k = ((k : ℝ) + hcrit.α) * cbp.offspringMean⁻¹ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [hcrit.controlMean_zero]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
    have hm_pos : 0 < cbp.offspringMean := hcrit.offspringMean_pos
    have hτ := hcrit.meanGrowthRate_eq k hk1
    rw [ControlledBranchingProcess.meanGrowthRate_def] at hτ
    have hmul : cbp.offspringMean * cbp.controlMean k = (k : ℝ) + hcrit.α := by
      have h1 := congrArg (fun x : ℝ ↦ x * (k : ℝ)) hτ
      rw [mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one, add_mul, one_mul,
        mul_comm ((k : ℝ)⁻¹) hcrit.α, mul_assoc, inv_mul_cancel₀ hk_pos.ne', mul_one] at h1
      exact h1
    calc cbp.controlMean k
        = cbp.offspringMean⁻¹ * (cbp.offspringMean * cbp.controlMean k) := by
          rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      _ = ((k : ℝ) + hcrit.α) * cbp.offspringMean⁻¹ := by rw [hmul, mul_comm]

/-- Under hypothesis (A2) ($\nu^2(k) = O(k^\beta)$ as $k \to \infty$), there exists $C > 0$ such
that $\nu^2(k) \le C k^\beta$ for all $k \ge 1$. -/
theorem exists_controlVar_le_rpow (hcrit : IsCriticalCBP cbp) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → cbp.controlVar k ≤ C * (k : ℝ) ^ hcrit.β := by
  obtain ⟨C₀, hC₀⟩ := hcrit.controlVar_isBigO.bound
  rw [eventually_atTop] at hC₀
  obtain ⟨N, hN⟩ := hC₀
  let C : ℝ := max C₀ 0 + (∑ j ∈ Finset.Ico 1 N, cbp.controlVar j / (j : ℝ) ^ hcrit.β) + 1
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 N, cbp.controlVar j / (j : ℝ) ^ hcrit.β :=
    Finset.sum_nonneg fun j _ ↦
      div_nonneg (cbp.controlVar_nonneg j) (Real.rpow_nonneg (Nat.cast_nonneg j) _)
  have hC_pos : 0 < C := by
    have hmax_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
    dsimp only [C]
    linarith
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)
  have hrpow_pos : 0 < (k : ℝ) ^ hcrit.β := Real.rpow_pos_of_pos hk_pos hcrit.β
  by_cases hkN : k < N
  · have hmem : k ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨hk, hkN⟩
    have hterm_le : cbp.controlVar k / (k : ℝ) ^ hcrit.β ≤ C := by
      have hsingle := Finset.single_le_sum
        (fun j _ ↦ div_nonneg (cbp.controlVar_nonneg j)
          (Real.rpow_nonneg (Nat.cast_nonneg j) hcrit.β))
        hmem
      have hmax_nn : 0 ≤ max C₀ 0 := le_max_right C₀ 0
      dsimp only [C]
      linarith
    exact (div_le_iff₀ hrpow_pos).mp hterm_le
  · have hge : N ≤ k := Nat.le_of_not_lt hkN
    have hb := hN k hge
    rw [Real.norm_of_nonneg (cbp.controlVar_nonneg k), Real.norm_of_nonneg hrpow_pos.le] at hb
    have hC₀_le : C₀ ≤ C := by
      have hle_max : C₀ ≤ max C₀ 0 := le_max_left C₀ 0
      dsimp only [C]
      linarith
    exact hb.trans (mul_le_mul_of_nonneg_right hC₀_le hrpow_pos.le)

/-- Under hypothesis (A2) ($\beta < 1$), there exists $C > 0$ such that $\nu^2(k) \le C k$ for all
$k \ge 1$. -/
theorem exists_controlVar_le_linear (hcrit : IsCriticalCBP cbp) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → cbp.controlVar k ≤ C * (k : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := hcrit.exists_controlVar_le_rpow
  refine ⟨C, hC_pos, fun k hk ↦ (hC k hk).trans ?_⟩
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hrpow : (k : ℝ) ^ hcrit.β ≤ (k : ℝ) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hk_ge_one hcrit.β_lt_one.le
  rw [Real.rpow_one] at hrpow
  exact mul_le_mul_of_nonneg_left hrpow hC_pos.le

end IsCriticalCBP

/-! ### 3. Concrete intended-domain witness (critical BGW with random immigration) -/

section Witness

private noncomputable def twoPointLaw : Measure ℕ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 2

private instance instIsProbabilityMeasure_twoPointLaw : IsProbabilityMeasure twoPointLaw where
  measure_univ := by
    simp only [twoPointLaw, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private noncomputable def witnessCoordMeasure : CBPIngredientIdx → Measure ℕ :=
  fun _ ↦ twoPointLaw

private instance instIsProbabilityMeasure_witnessCoordMeasure (i : CBPIngredientIdx) :
    IsProbabilityMeasure (witnessCoordMeasure i) :=
  instIsProbabilityMeasure_twoPointLaw

private noncomputable def witnessSpaceMeasure : Measure (CBPIngredientIdx → ℕ) :=
  Measure.infinitePi witnessCoordMeasure

private instance instIsProbabilityMeasure_witnessSpaceMeasure :
    IsProbabilityMeasure witnessSpaceMeasure := by
  dsimp only [witnessSpaceMeasure]; infer_instance

private lemma integral_twoPointLaw (f : ℕ → ℝ) :
    ∫ x, f x ∂twoPointLaw = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f 2 := by
  simp only [twoPointLaw]
  rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  · norm_num [ENNReal.toReal_div]
  · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)
  · exact (integrable_dirac (by norm_num)).smul_measure (by norm_num)

private lemma memLp_eval_twoPointLaw (i : CBPIngredientIdx) :
    MemLp (fun ω : CBPIngredientIdx → ℕ ↦ (ω i : ℝ)) 2 witnessSpaceMeasure := by
  rw [show (fun ω : CBPIngredientIdx → ℕ ↦ (ω i : ℝ)) =
    (fun x : ℕ ↦ (x : ℝ)) ∘ (fun ω : CBPIngredientIdx → ℕ ↦ ω i) from rfl,
    ← memLp_map_measure_iff measurable_from_top.aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable]
  change MemLp (fun x : ℕ ↦ (x : ℝ)) 2
    ((Measure.infinitePi witnessCoordMeasure).map (fun ω ↦ ω i))
  rw [Measure.infinitePi_map_eval,
    memLp_two_iff_integrable_sq measurable_from_top.aestronglyMeasurable]
  simp only [witnessCoordMeasure, twoPointLaw]
  exact ((integrable_dirac (by norm_num)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by norm_num)).smul_measure (by norm_num))

private lemma identDistrib_eval_twoPointLaw (i : CBPIngredientIdx) :
    IdentDistrib (fun ω : CBPIngredientIdx → ℕ ↦ ω i) id witnessSpaceMeasure twoPointLaw :=
  ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable, by
    change (Measure.infinitePi witnessCoordMeasure).map (fun ω ↦ ω i) = twoPointLaw.map id
    rw [Measure.infinitePi_map_eval, Measure.map_id]
    rfl⟩

/-- **Intended-domain non-vacuity witness**: there exists a probability space supporting a
non-degenerate critical controlled branching process (`ControlledBranchingProcess` and
`IsCriticalCBP`) with random initial size $Z_0 \in \{0, 2\}$, i.i.d. offspring
$X_{n,j} \in \{0, 2\}$ of mean $m = 1$ and variance $\sigma^2 = 1$, and random immigration
control $\phi_n(k) = k + I_n$ with fair $I_n \in \{0, 2\}$, giving critical drift $\alpha = 1$
and strictly positive control variance $\nu^2(k) = 1$ for every $k \in \mathbb{N}$. -/
theorem exists_nontrivial_criticalCBP :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cbp : ControlledBranchingProcess Ω P),
      Nonempty (IsCriticalCBP cbp) ∧ cbp.offspringMean = 1 ∧ cbp.offspringVar = 1 ∧
        ∀ k, cbp.controlVar k = 1 := by
  let g : (i : CBPIngredientIdx) → ℕ → CBPIngredientVal i := fun i ↦
    match i with
    | Sum.inl _ => id
    | Sum.inr (Sum.inl _) => fun I k ↦ k + I
    | Sum.inr (Sum.inr ()) => id
  have hg_meas : ∀ i : CBPIngredientIdx, Measurable (g i) := fun i ↦ by
    rcases i with ⟨n, j⟩ | ⟨n | ⟨⟩⟩ <;> exact measurable_from_top
  let cbp : ControlledBranchingProcess (CBPIngredientIdx → ℕ) witnessSpaceMeasure :=
    { offspring := fun n j ω ↦ ω (Sum.inl (n, j))
      control := fun n k ω ↦ k + ω (Sum.inr (Sum.inl n))
      initPop := fun ω ↦ ω (Sum.inr (Sum.inr ()))
      measurable_offspring := fun n j ↦ measurable_pi_apply _
      measurable_control := fun n k ↦ measurable_const.add (measurable_pi_apply _)
      measurable_initPop := measurable_pi_apply _
      iIndep := by
        have hind : iIndepFun (fun i (x : CBPIngredientIdx → ℕ) ↦ x i) witnessSpaceMeasure :=
          TauCeti.Probability.iIndepFun_eval_infinitePi witnessCoordMeasure
        refine (hind.comp g hg_meas).congr fun i ↦ ?_
        rcases i with ⟨n, j⟩ | ⟨n | ⟨⟩⟩ <;> exact EventuallyEq.rfl
      identDistrib_offspring := fun n j ↦
        (identDistrib_eval_twoPointLaw (Sum.inl (n, j))).trans
          (identDistrib_eval_twoPointLaw (Sum.inl (0, 0))).symm
      identDistrib_control := fun n k ↦
        ((identDistrib_eval_twoPointLaw (Sum.inr (Sum.inl n))).trans
          (identDistrib_eval_twoPointLaw (Sum.inr (Sum.inl 0))).symm).comp
            (measurable_from_top : Measurable fun I : ℕ ↦ k + I)
      memLp_offspring := memLp_eval_twoPointLaw (Sum.inl (0, 0))
      memLp_control := fun k ↦ by
        have heq : (fun ω : CBPIngredientIdx → ℕ ↦ ((k + ω (Sum.inr (Sum.inl 0)) : ℕ) : ℝ)) =
            fun ω ↦ (k : ℝ) + (ω (Sum.inr (Sum.inl 0)) : ℝ) := by
          ext ω; simp
        rw [heq]
        exact (memLp_const (k : ℝ)).add (memLp_eval_twoPointLaw (Sum.inr (Sum.inl 0)))
      memLp_initPop := memLp_eval_twoPointLaw (Sum.inr (Sum.inr ())) }
  have hm : cbp.offspringMean = 1 := by
    have hid := ((identDistrib_eval_twoPointLaw (Sum.inl (0, 0))).comp
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))).integral_eq
    dsimp only [Function.comp_def, id_eq] at hid
    change ∫ ω, (ω (Sum.inl (0, 0)) : ℝ) ∂witnessSpaceMeasure = 1
    rw [hid, integral_twoPointLaw]
    norm_num
  have hσ : cbp.offspringVar = 1 := by
    have hid := ((identDistrib_eval_twoPointLaw (Sum.inl (0, 0))).comp
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ))).variance_eq
    dsimp only [Function.comp_def, id_eq] at hid
    change variance (fun ω ↦ (ω (Sum.inl (0, 0)) : ℝ)) witnessSpaceMeasure = 1
    rw [hid, variance_eq_integral measurable_from_top.aemeasurable,
      integral_twoPointLaw, integral_twoPointLaw]
    norm_num
  have hε : ∀ k : ℕ, cbp.controlMean k = (k : ℝ) + 1 := fun k ↦ by
    have hid := ((identDistrib_eval_twoPointLaw (Sum.inr (Sum.inl 0))).comp
      (measurable_from_top : Measurable fun x : ℕ ↦ ((k + x : ℕ) : ℝ))).integral_eq
    dsimp only [Function.comp_def, id_eq] at hid
    change ∫ ω, ((k + ω (Sum.inr (Sum.inl 0)) : ℕ) : ℝ) ∂witnessSpaceMeasure = (k : ℝ) + 1
    rw [hid, integral_twoPointLaw]
    push_cast
    ring
  have hν : ∀ k : ℕ, cbp.controlVar k = 1 := fun k ↦ by
    have hid := ((identDistrib_eval_twoPointLaw (Sum.inr (Sum.inl 0))).comp
      (measurable_from_top : Measurable fun x : ℕ ↦ ((k + x : ℕ) : ℝ))).variance_eq
    dsimp only [Function.comp_def, id_eq] at hid
    change variance (fun ω ↦ ((k + ω (Sum.inr (Sum.inl 0)) : ℕ) : ℝ)) witnessSpaceMeasure = 1
    rw [hid, variance_eq_integral measurable_from_top.aemeasurable,
      integral_twoPointLaw, integral_twoPointLaw]
    push_cast
    ring
  refine ⟨CBPIngredientIdx → ℕ, inferInstance, witnessSpaceMeasure,
    instIsProbabilityMeasure_witnessSpaceMeasure, cbp, ⟨?_⟩, hm, hσ, hν⟩
  exact
    { α := 1
      α_pos := zero_lt_one
      meanGrowthRate_eq := fun k hk ↦ by
        have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
        rw [ControlledBranchingProcess.meanGrowthRate_def, hm, hε k, one_mul, add_mul,
          mul_inv_cancel₀ hk_pos.ne', mul_one]
        ring
      controlMean_zero := by
        rw [hε 0, hm]
        norm_num
      β := 0
      β_lt_one := zero_lt_one
      controlVar_isBigO := IsBigO.of_bound 1 (Eventually.of_forall fun k ↦ by
        simp [hν k]) }

end Witness

end Definition

end Papers.arxiv_2112_09887
