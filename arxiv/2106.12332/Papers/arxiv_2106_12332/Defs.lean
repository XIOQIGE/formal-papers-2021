module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Operations

/-!
# Definitions for Single-Blockchain Strategic Mining Games and Griefing

Single-blockchain game-theoretic definitions and foundational API for `arXiv:2106.12332v1` (*From
Griefing to Stability in Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos,
Georgios Piliouras, and Shyam Sridhar):

- Proportional-reward mining payoffs (`miningPayoffRev`, `miningPayoff`), pure-strategy Nash
  equilibria via canonical `GameTheory.IsNashEquilibriumOn` (`IsMiningNashEquilibrium`), the
  active-miner cost threshold (`equilibriumCostThreshold`), and the equilibrium allocation
  (`nashAlloc`).
- Finite-population Evolutionary Stable Allocations (`IsESA`), pairwise and network griefing
  factors (`indivGriefingFactor`, `networkGriefingFactor`, `griefingFactorSup`), griefability
  predicates (`IsGriefable`, `IsIndividuallyGriefable`, `IsUpwardIndividuallyGriefable`),
  evolutionary relative payoffs (`relativePayoff`), scaled relative-equilibrium allocations
  (`nonGriefableAlloc`), expenditure and cost-variance functionals (`totalExpenditure`, `meanCost`,
  `costSampleVariance`), break-even over-mining increments (`breakevenIncrease`), and simultaneous
  Gradient Ascent / Best Response update maps (`gradientAscentStep`, `bestResponseStep`).

## Main declarations

- `Papers.arxiv_2106_12332.miningPayoff`, `Papers.arxiv_2106_12332.IsMiningNashEquilibrium`,
  `Papers.arxiv_2106_12332.equilibriumCostThreshold`, `Papers.arxiv_2106_12332.nashAlloc`
- `Papers.arxiv_2106_12332.IsESA`, `Papers.arxiv_2106_12332.indivGriefingFactor`,
  `Papers.arxiv_2106_12332.networkGriefingFactor`,
  `Papers.arxiv_2106_12332.griefingFactorSup`, `Papers.arxiv_2106_12332.IsGriefable`,
  `Papers.arxiv_2106_12332.IsIndividuallyGriefable`,
  `Papers.arxiv_2106_12332.IsUpwardIndividuallyGriefable`
- `Papers.arxiv_2106_12332.relativePayoff`, `Papers.arxiv_2106_12332.nonGriefableAlloc`,
  `Papers.arxiv_2106_12332.totalExpenditure`, `Papers.arxiv_2106_12332.costSampleVariance`,
  `Papers.arxiv_2106_12332.breakevenIncrease`
- `Papers.arxiv_2106_12332.gradientAscentStep`, `Papers.arxiv_2106_12332.bestResponseStep`

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{sec:model}`, `\label{eq:cstar}`:
    `miningStrategySet`, `totalAlloc`, `otherAlloc`, `miningPayoffRev`, `miningPayoff`,
    `IsMiningNashEquilibrium`, `equilibriumCostThreshold`, `nashAlloc`.
  - `\label{def:esa}`, `\label{eq:esa}`: `symmetricAlloc`, `IsESA`.
  - `\label{def:gf}`, `\label{def:griefable}`:
    `indivGriefingFactor`, `networkGriefingFactor`, `griefingFactorSup`, `IsGriefable`,
    `IsIndividuallyGriefable`, `IsUpwardIndividuallyGriefable`.
  - `\label{sec:part_1}`, `\label{obs:bound}`:
    `relativePayoff`, `nonGriefableAlloc`, `totalExpenditure`, `breakevenIncrease`, `meanCost`,
    `costSampleVariance`.
  - `\label{eq:ga}`, `\label{eq:br}`: `gradientAscentStep`, `rawBestResponseStep`,
    `bestResponseStep`.

## Formalization notes

None in definitions; statement discrepancies in compiled lemmas and observations are documented in
`Papers/arxiv_2106_12332/README.md` (`## Formalization Notes`) and proved with counterexamples in
downstream modules.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_12332

variable {ι : Type*}

/-- Nonnegative resource-allocation strategy sets $S_i = [0, \infty)$ for miners $i \in \iota$. -/
def miningStrategySet (ι : Type*) : ι → Set ℝ := fun _ ↦ Set.Ici 0

theorem miningStrategySet_def (ι : Type*) :
    miningStrategySet ι = fun _ ↦ Set.Ici (0 : ℝ) := by rfl

@[simp]
theorem miningStrategySet_apply (i : ι) : miningStrategySet ι i = Set.Ici (0 : ℝ) := by rfl

theorem mem_miningStrategySet_iff {i : ι} {s : ℝ} :
    s ∈ miningStrategySet ι i ↔ 0 ≤ s := by rfl

/-- Homogeneous resource allocation assigning the same scalar effort $s$ to every miner. -/
def symmetricAlloc (ι : Type*) (s : ℝ) : ι → ℝ := fun _ ↦ s

theorem symmetricAlloc_def (ι : Type*) (s : ℝ) :
    symmetricAlloc ι s = fun _ ↦ s := by rfl

@[simp]
theorem symmetricAlloc_apply (s : ℝ) (i : ι) : symmetricAlloc ι s i = s := by rfl

/-- Aggregate allocated mining resource $X = \sum_{i \in \iota} x_i$. -/
def totalAlloc [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, x i

theorem totalAlloc_def [Fintype ι] (x : ι → ℝ) : totalAlloc x = ∑ i, x i := by rfl

@[simp]
theorem totalAlloc_symmetricAlloc [Fintype ι] (s : ℝ) :
    totalAlloc (symmetricAlloc ι s) = (Fintype.card ι : ℝ) * s := by
  simp [totalAlloc]

theorem totalAlloc_nonneg [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    0 ≤ totalAlloc x :=
  Finset.sum_nonneg fun i _ ↦ hx i

theorem totalAlloc_pos_of_pos [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i)
    {i₀ : ι} (hi₀ : 0 < x i₀) : 0 < totalAlloc x :=
  Finset.sum_pos' (fun i _ ↦ hx i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩

/-- Aggregate allocated mining resource $X_{-i} = \sum_{j \neq i} x_j$ of miners other than $i$. -/
def otherAlloc [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, x j

theorem otherAlloc_def [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    otherAlloc x i = ∑ j ∈ Finset.univ.erase i, x j := by rfl

theorem otherAlloc_nonneg [Fintype ι] [DecidableEq ι] {x : ι → ℝ}
    (hx : ∀ j, 0 ≤ x j) (i : ι) : 0 ≤ otherAlloc x i :=
  Finset.sum_nonneg fun j _ ↦ hx j

theorem otherAlloc_add_self [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    otherAlloc x i + x i = totalAlloc x := by
  rw [otherAlloc, totalAlloc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem self_add_otherAlloc [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    x i + otherAlloc x i = totalAlloc x := by
  rw [add_comm, otherAlloc_add_self]

@[simp]
theorem otherAlloc_update_self [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) (y : ℝ) :
    otherAlloc (Function.update x i y) i = otherAlloc x i := by
  rw [otherAlloc, otherAlloc]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  exact Function.update_of_ne (Finset.ne_of_mem_erase hj) y x

theorem totalAlloc_update [Fintype ι] [DecidableEq ι] (x : ι → ℝ) (i : ι) (y : ℝ) :
    totalAlloc (Function.update x i y) = y + otherAlloc x i := by
  rw [← self_add_otherAlloc (Function.update x i y) i, Function.update_self,
    otherAlloc_update_self]

@[simp]
theorem otherAlloc_symmetricAlloc [Fintype ι] [DecidableEq ι] (s : ℝ) (i : ι) :
    otherAlloc (symmetricAlloc ι s) i = ((Fintype.card ι : ℝ) - 1) * s := by
  have h := otherAlloc_add_self (symmetricAlloc ι s) i
  rw [symmetricAlloc_apply, totalAlloc_symmetricAlloc] at h
  linarith

/-- Unnormalized proportional-reward mining payoff $\frac{x_i}{X} v - c_i x_i$ with block
revenue $v$ and per-unit mining cost $c_i$. -/
noncomputable def miningPayoffRev [Fintype ι] (v : ℝ) (c : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  v * x i / totalAlloc x - c i * x i

theorem miningPayoffRev_def [Fintype ι] (v : ℝ) (c : ι → ℝ) (i : ι) (x : ι → ℝ) :
    miningPayoffRev v c i x = v * x i / totalAlloc x - c i * x i := by rfl

/-- Normalized proportional-reward mining payoff $\Pi_i(x) = \frac{x_i}{X} - c_i x_i$ ($v = 1$). -/
noncomputable def miningPayoff [Fintype ι] (c : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  x i / totalAlloc x - c i * x i

theorem miningPayoff_def [Fintype ι] (c : ι → ℝ) (i : ι) (x : ι → ℝ) :
    miningPayoff c i x = x i / totalAlloc x - c i * x i := by rfl

@[simp]
theorem miningPayoffRev_one [Fintype ι] (c : ι → ℝ) (i : ι) (x : ι → ℝ) :
    miningPayoffRev 1 c i x = miningPayoff c i x := by
  simp [miningPayoffRev, miningPayoff]

theorem miningPayoffRev_eq_mul_miningPayoff [Fintype ι] {v : ℝ} (hv : v ≠ 0)
    (c : ι → ℝ) (i : ι) (x : ι → ℝ) :
    miningPayoffRev v c i x = v * miningPayoff (fun j ↦ c j / v) i x := by
  rw [miningPayoffRev, miningPayoff]
  field_simp

theorem miningPayoff_update_self [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (x : ι → ℝ)
    (i : ι) (y : ℝ) :
    miningPayoff c i (Function.update x i y) = y / (y + otherAlloc x i) - c i * y := by
  rw [miningPayoff, Function.update_self, totalAlloc_update]

theorem miningPayoff_update_of_ne [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (x : ι → ℝ)
    {i j : ι} (hji : j ≠ i) (y : ℝ) :
    miningPayoff c j (Function.update x i y) = x j / (y + otherAlloc x i) - c j * x j := by
  rw [miningPayoff, Function.update_of_ne hji, totalAlloc_update]

/-- Pure-strategy Nash equilibrium of the single-blockchain mining game on $[0, \infty)^\iota$,
expressed directly via canonical `GameTheory.IsNashEquilibriumOn`. -/
def IsMiningNashEquilibrium [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (x : ι → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (miningPayoff c) x

theorem isMiningNashEquilibrium_def [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (x : ι → ℝ) :
    IsMiningNashEquilibrium c x =
      GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (miningPayoff c) x := by rfl

@[simp]
theorem isMiningNashEquilibrium_iff [Fintype ι] [DecidableEq ι] {c : ι → ℝ} {x : ι → ℝ} :
    IsMiningNashEquilibrium c x ↔
      (∀ i, 0 ≤ x i) ∧
        ∀ i (y : ℝ), 0 ≤ y → miningPayoff c i (Function.update x i y) ≤ miningPayoff c i x := by
  simp [IsMiningNashEquilibrium, GameTheory.isNashEquilibriumOn_iff]

/-- Active-miner participation threshold $c^* = \frac{1}{n - 1} \sum_{i \in \iota} c_i$. -/
noncomputable def equilibriumCostThreshold [Fintype ι] (c : ι → ℝ) : ℝ :=
  (∑ i, c i) / ((Fintype.card ι : ℝ) - 1)

theorem equilibriumCostThreshold_def [Fintype ι] (c : ι → ℝ) :
    equilibriumCostThreshold c = (∑ i, c i) / ((Fintype.card ι : ℝ) - 1) := by rfl

theorem equilibriumCostThreshold_pos [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) : 0 < equilibriumCostThreshold c := by
  have hcard : 0 < Fintype.card ι := by omega
  have : Nonempty ι := Fintype.card_pos_iff.mp hcard
  have hnum : 0 < ∑ i, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  have hden : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    linarith
  exact div_pos hnum hden

@[simp]
theorem equilibriumCostThreshold_symmetricAlloc [Fintype ι] (s : ℝ) :
    equilibriumCostThreshold (symmetricAlloc ι s) =
      (Fintype.card ι : ℝ) * s / ((Fintype.card ι : ℝ) - 1) := by
  simp [equilibriumCostThreshold]

/-- Closed-form pure Nash equilibrium allocation $x_i^* = (1 - c_i / c^*) / c^*$. -/
noncomputable def nashAlloc [Fintype ι] (c : ι → ℝ) (i : ι) : ℝ :=
  (1 - c i / equilibriumCostThreshold c) / equilibriumCostThreshold c

theorem nashAlloc_def [Fintype ι] (c : ι → ℝ) :
    nashAlloc c = fun i ↦ (1 - c i / equilibriumCostThreshold c) / equilibriumCostThreshold c := by
  rfl

@[simp]
theorem nashAlloc_apply [Fintype ι] (c : ι → ℝ) (i : ι) :
    nashAlloc c i = (1 - c i / equilibriumCostThreshold c) / equilibriumCostThreshold c := by rfl

/-- Aggregate mining expenditure $E(x) = \sum_{i \in \iota} c_i x_i$. -/
def totalExpenditure [Fintype ι] (c x : ι → ℝ) : ℝ := ∑ i, c i * x i

theorem totalExpenditure_def [Fintype ι] (c x : ι → ℝ) :
    totalExpenditure c x = ∑ i, c i * x i := by rfl

/-- Arithmetic mean $\bar{c} = \frac{1}{n} \sum_{i \in \iota} c_i$ of per-unit mining costs. -/
noncomputable def meanCost [Fintype ι] (c : ι → ℝ) : ℝ :=
  (∑ i, c i) / (Fintype.card ι : ℝ)

theorem meanCost_def [Fintype ι] (c : ι → ℝ) :
    meanCost c = (∑ i, c i) / (Fintype.card ι : ℝ) := by rfl

/-- Sample variance $\sigma_c^2 = \frac{1}{n - 1} \sum_{i \in \iota} (c_i - \bar{c})^2$ of active
miners' per-unit mining costs. -/
noncomputable def costSampleVariance [Fintype ι] (c : ι → ℝ) : ℝ :=
  (∑ i, (c i - meanCost c) ^ 2) / ((Fintype.card ι : ℝ) - 1)

theorem costSampleVariance_def [Fintype ι] (c : ι → ℝ) :
    costSampleVariance c = (∑ i, (c i - meanCost c) ^ 2) / ((Fintype.card ι : ℝ) - 1) := by rfl

/-- Evolutionary Stable Allocation (ESA) in a finite-population mining game (Schaffer 1988;
Hehenkamp, Leininger, and Possajennikov 2004): a nonnegative symmetric effort $x_{\mathrm{ESA}}$
such that every unilateral deviation $x_i \ge 0$ with $x_i \neq x_{\mathrm{ESA}}$ gives the
deviator strictly smaller payoff than any non-deviating peer $j \neq i$. -/
def IsESA [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (xEsa : ℝ) : Prop :=
  0 ≤ xEsa ∧
    ∀ i j : ι, j ≠ i → ∀ xi : ℝ, 0 ≤ xi → xi ≠ xEsa →
      miningPayoff c i (Function.update (symmetricAlloc ι xEsa) i xi) <
        miningPayoff c j (Function.update (symmetricAlloc ι xEsa) i xi)

theorem isESA_def [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (xEsa : ℝ) :
    IsESA c xEsa =
      (0 ≤ xEsa ∧
        ∀ i j : ι, j ≠ i → ∀ xi : ℝ, 0 ≤ xi → xi ≠ xEsa →
          miningPayoff c i (Function.update (symmetricAlloc ι xEsa) i xi) <
            miningPayoff c j (Function.update (symmetricAlloc ι xEsa) i xi)) := by rfl

theorem isESA_iff [Fintype ι] [DecidableEq ι] {c : ι → ℝ} {xEsa : ℝ} :
    IsESA c xEsa ↔
      0 ≤ xEsa ∧
        ∀ i j : ι, j ≠ i → ∀ xi : ℝ, 0 ≤ xi → xi ≠ xEsa →
          miningPayoff c i (Function.update (symmetricAlloc ι xEsa) i xi) <
            miningPayoff c j (Function.update (symmetricAlloc ι xEsa) i xi) := by rfl

/-- Individual griefing factor $\mathrm{GF}_{ij}((x_i, x_{-i}^*); x^*)$ measuring miner $j$'s
utility loss divided by deviating miner $i$'s own utility loss. -/
noncomputable def indivGriefingFactor [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) (i j : ι) (xi : ℝ) : ℝ :=
  (miningPayoff c j xStar - miningPayoff c j (Function.update xStar i xi)) /
    (miningPayoff c i xStar - miningPayoff c i (Function.update xStar i xi))

theorem indivGriefingFactor_def [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) (i j : ι) (xi : ℝ) :
    indivGriefingFactor c xStar i j xi =
      (miningPayoff c j xStar - miningPayoff c j (Function.update xStar i xi)) /
        (miningPayoff c i xStar - miningPayoff c i (Function.update xStar i xi)) := by rfl

/-- Network griefing factor $\mathrm{GF}_i((x_i, x_{-i}^*); x^*)$ measuring aggregate utility loss
of all miners $j \neq i$ divided by deviating miner $i$'s own utility loss. -/
noncomputable def networkGriefingFactor [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) (i : ι) (xi : ℝ) : ℝ :=
  (∑ j ∈ Finset.univ.erase i,
      (miningPayoff c j xStar - miningPayoff c j (Function.update xStar i xi))) /
    (miningPayoff c i xStar - miningPayoff c i (Function.update xStar i xi))

theorem networkGriefingFactor_def [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) (i : ι) (xi : ℝ) :
    networkGriefingFactor c xStar i xi =
      (∑ j ∈ Finset.univ.erase i,
          (miningPayoff c j xStar - miningPayoff c j (Function.update xStar i xi))) /
        (miningPayoff c i xStar - miningPayoff c i (Function.update xStar i xi)) := by rfl

theorem networkGriefingFactor_eq_sum_indivGriefingFactor [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) (i : ι) (xi : ℝ) :
    networkGriefingFactor c xStar i xi =
      ∑ j ∈ Finset.univ.erase i, indivGriefingFactor c xStar i j xi := by
  simp_rw [networkGriefingFactor, indivGriefingFactor, div_eq_mul_inv, ← Finset.sum_mul]

/-- Extended-real supremum $\mathrm{GF}(x^*) = \sup_{i, x_i \ge 0, x_i \neq x_i^*}
\mathrm{GF}_i((x_i, x_{-i}^*); x^*)$ valued in `EReal` so unbounded griefing factors evaluate
honestly to `⊤` rather than junk `0`. -/
noncomputable def griefingFactorSup [Fintype ι] [DecidableEq ι]
    (c xStar : ι → ℝ) : EReal :=
  ⨆ (i : ι) (xi : {y : ℝ // 0 ≤ y ∧ y ≠ xStar i}),
    (networkGriefingFactor c xStar i xi.1 : EReal)

theorem griefingFactorSup_def [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) :
    griefingFactorSup c xStar =
      ⨆ (i : ι) (xi : {y : ℝ // 0 ≤ y ∧ y ≠ xStar i}),
        (networkGriefingFactor c xStar i xi.1 : EReal) := by rfl

/-- An allocation $x^*$ is griefable if $\mathrm{GF}(x^*) > 1$. -/
def IsGriefable [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) : Prop :=
  (1 : EReal) < griefingFactorSup c xStar

theorem isGriefable_def [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) :
    IsGriefable c xStar = ((1 : EReal) < griefingFactorSup c xStar) := by rfl

@[simp]
theorem isGriefable_iff [Fintype ι] [DecidableEq ι] {c xStar : ι → ℝ} :
    IsGriefable c xStar ↔
      ∃ i : ι, ∃ xi : ℝ, 0 ≤ xi ∧ xi ≠ xStar i ∧ 1 < networkGriefingFactor c xStar i xi := by
  simp only [IsGriefable, griefingFactorSup, lt_iSup_iff, Subtype.exists]
  constructor
  · rintro ⟨i, xi, ⟨h0, hne⟩, hlt⟩
    exact ⟨i, xi, h0, hne, EReal.coe_lt_coe_iff.mp hlt⟩
  · rintro ⟨i, xi, h0, hne, hlt⟩
    exact ⟨i, xi, ⟨h0, hne⟩, EReal.coe_lt_coe_iff.mpr hlt⟩

/-- An allocation $x^*$ is individually griefable if some miner $i$ has a unilateral deviation
$x_i \ge 0$, $x_i \neq x_i^*$ with pairwise griefing factor $\mathrm{GF}_{ij} > 1$ against some
other miner $j \neq i$. -/
def IsIndividuallyGriefable [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) : Prop :=
  ∃ i j : ι, j ≠ i ∧ ∃ xi : ℝ, 0 ≤ xi ∧ xi ≠ xStar i ∧ 1 < indivGriefingFactor c xStar i j xi

theorem isIndividuallyGriefable_def [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) :
    IsIndividuallyGriefable c xStar =
      (∃ i j : ι, j ≠ i ∧
        ∃ xi : ℝ, 0 ≤ xi ∧ xi ≠ xStar i ∧ 1 < indivGriefingFactor c xStar i j xi) := by rfl

@[simp]
theorem isIndividuallyGriefable_iff [Fintype ι] [DecidableEq ι] {c xStar : ι → ℝ} :
    IsIndividuallyGriefable c xStar ↔
      ∃ i j : ι, j ≠ i ∧
        ∃ xi : ℝ, 0 ≤ xi ∧ xi ≠ xStar i ∧ 1 < indivGriefingFactor c xStar i j xi := by rfl

/-- Upward individual griefability restricting deviations to resource increases $x_i^* + \Delta$
with $\Delta > 0$. -/
def IsUpwardIndividuallyGriefable [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) : Prop :=
  ∃ i j : ι, j ≠ i ∧ ∃ Δ : ℝ, 0 < Δ ∧ 1 < indivGriefingFactor c xStar i j (xStar i + Δ)

theorem isUpwardIndividuallyGriefable_def [Fintype ι] [DecidableEq ι] (c xStar : ι → ℝ) :
    IsUpwardIndividuallyGriefable c xStar =
      (∃ i j : ι, j ≠ i ∧ ∃ Δ : ℝ, 0 < Δ ∧ 1 < indivGriefingFactor c xStar i j (xStar i + Δ)) := by
  rfl

@[simp]
theorem isUpwardIndividuallyGriefable_iff [Fintype ι] [DecidableEq ι] {c xStar : ι → ℝ} :
    IsUpwardIndividuallyGriefable c xStar ↔
      ∃ i j : ι, j ≠ i ∧ ∃ Δ : ℝ, 0 < Δ ∧ 1 < indivGriefingFactor c xStar i j (xStar i + Δ) := by
  rfl

/-- Finite-population evolutionary relative payoff $\Pi_i(x) - \frac{1}{n - 1}\sum_{j \neq i}
\Pi_j(x)$ comparing miner $i$'s absolute payoff against the average payoff of all peers. -/
noncomputable def relativePayoff [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) (i : ι) (x : ι → ℝ) : ℝ :=
  miningPayoff c i x -
    (∑ j ∈ Finset.univ.erase i, miningPayoff c j x) / ((Fintype.card ι : ℝ) - 1)

theorem relativePayoff_def [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (i : ι) (x : ι → ℝ) :
    relativePayoff c i x =
      miningPayoff c i x -
        (∑ j ∈ Finset.univ.erase i, miningPayoff c j x) / ((Fintype.card ι : ℝ) - 1) := by rfl

/-- Scaled allocation $y_i = \frac{n}{n - 1} x_i^*$ arising from finite-population relative-payoff
stability. -/
noncomputable def nonGriefableAlloc [Fintype ι] (c : ι → ℝ) (i : ι) : ℝ :=
  ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * nashAlloc c i

theorem nonGriefableAlloc_def [Fintype ι] (c : ι → ℝ) :
    nonGriefableAlloc c =
      fun i ↦ ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * nashAlloc c i := by rfl

@[simp]
theorem nonGriefableAlloc_apply [Fintype ι] (c : ι → ℝ) (i : ι) :
    nonGriefableAlloc c i =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) * nashAlloc c i := by rfl

/-- Break-even over-mining resource increase $\Delta_i = \frac{1}{c_i} - \frac{1}{c^*}$ at which
deviating miner $i$'s own payoff reaches zero against $x_{-i}^*$. -/
noncomputable def breakevenIncrease [Fintype ι] (c : ι → ℝ) (i : ι) : ℝ :=
  1 / c i - 1 / equilibriumCostThreshold c

theorem breakevenIncrease_def [Fintype ι] (c : ι → ℝ) (i : ι) :
    breakevenIncrease c i = 1 / c i - 1 / equilibriumCostThreshold c := by rfl

/-- Simultaneous Gradient Ascent (GA) update step $x_i^{t+1} = x_i^t + \theta_i (X_{-i}^t / X^2 -
c_i)$ in the single-blockchain mining game. -/
noncomputable def gradientAscentStep [Fintype ι] [DecidableEq ι]
    (c θ x : ι → ℝ) (i : ι) : ℝ :=
  x i + θ i * (otherAlloc x i / totalAlloc x ^ 2 - c i)

theorem gradientAscentStep_def [Fintype ι] [DecidableEq ι] (c θ x : ι → ℝ) (i : ι) :
    gradientAscentStep c θ x i = x i + θ i * (otherAlloc x i / totalAlloc x ^ 2 - c i) := by rfl

/-- Unprojected Best Response (BR) formula $\sqrt{X_{-i} / c_i} - X_{-i}$. -/
noncomputable def rawBestResponseStep [Fintype ι] [DecidableEq ι]
    (c x : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (otherAlloc x i / c i) - otherAlloc x i

theorem rawBestResponseStep_def [Fintype ι] [DecidableEq ι] (c x : ι → ℝ) (i : ι) :
    rawBestResponseStep c x i = Real.sqrt (otherAlloc x i / c i) - otherAlloc x i := by rfl

/-- Nonnegativity-projected Best Response (BR) update $\max(0, \sqrt{X_{-i} / c_i} - X_{-i})$ on
$[0, \infty)$. -/
noncomputable def bestResponseStep [Fintype ι] [DecidableEq ι]
    (c x : ι → ℝ) (i : ι) : ℝ :=
  max 0 (rawBestResponseStep c x i)

theorem bestResponseStep_def [Fintype ι] [DecidableEq ι] (c x : ι → ℝ) (i : ι) :
    bestResponseStep c x i = max 0 (rawBestResponseStep c x i) := by rfl

end Papers.arxiv_2106_12332
