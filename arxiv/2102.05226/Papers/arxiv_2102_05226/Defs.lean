module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Adrian Chavez Velasco, Radhakrishna
   Tumbalam Gooty, Mohit Tawarmalani, Rakesh Agrawal, "Optimal Design of Membrane Cascades for
   Gaseous and Liquid Mixtures via MINLP", arXiv:2102.05226 (v1),
   https://arxiv.org/abs/2102.05226. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions and Structures for Membrane Cascade MINLP Design

Foundational crossflow permeator definitions, cascade superstructure records, and MINLP
constraint predicates formalized under standard Lean axioms for Jose Adrian Chavez Velasco,
Radhakrishna Tumbalam Gooty, Mohit Tawarmalani, and Rakesh Agrawal, *Optimal Design of Membrane
Cascades for Gaseous and Liquid Mixtures via MINLP* (`arXiv:2102.05226v1`).

Stages $1, \dots, N$ of an $N$-stage cascade superstructure are indexed by `Fin N`, with `0`
representing stage $1$, `1` representing stage $2$, `N - 2` representing stage $N - 1$, and
`N - 1` representing stage $N$.

## Main declarations

- **Single-stage driving parameter, flux-gap map, and crossflow DAE**:
  - `Papers.«arxiv-2102.05226».drivingParamK`, `Papers.«arxiv-2102.05226».fluxGapFactor`,
    `Papers.«arxiv-2102.05226».fluxGap`, `Papers.«arxiv-2102.05226».fluxGapMaxArg`,
    `Papers.«arxiv-2102.05226».zLowerBound`, `Papers.«arxiv-2102.05226».zUpperBound`,
    `Papers.«arxiv-2102.05226».minSelectivityPos`, `Papers.«arxiv-2102.05226».minSelectivityMono`,
    `Papers.«arxiv-2102.05226».MeetsMinSelectivity`,
    `Papers.«arxiv-2102.05226».retentateOfPermeate`,
    `Papers.«arxiv-2102.05226».crossflowStatePotential`,
    `Papers.«arxiv-2102.05226».crossflowPotential`,
    `Papers.«arxiv-2102.05226».IsCrossflowSolution`,
    `Papers.«arxiv-2102.05226».IsAnalyticalPermeator`,
    `Papers.«arxiv-2102.05226».IsPermeatorOverallBalance`.
- **Superstructure MINLP `(W)`, variable bounds, and valid linear cuts**:
  - `Papers.«arxiv-2102.05226».CascadeFlows`, `Papers.«arxiv-2102.05226».CascadeCompositions`,
    `Papers.«arxiv-2102.05226».CascadeRouting`, `Papers.«arxiv-2102.05226».CascadeBounds`.
  - `Papers.«arxiv-2102.05226».IsSuperstructureBalance`,
    `Papers.«arxiv-2102.05226».IsSingleArcRouting`,
    `Papers.«arxiv-2102.05226».IsBoxBounded`,
    `Papers.«arxiv-2102.05226».IsCascadeFeasible`,
    `Papers.«arxiv-2102.05226».IsStageMonotone`,
    `Papers.«arxiv-2102.05226».MeetsLinearCuts`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.05226v1`):
- Section 3 (`\label{diffpermmodel_1}`–`\label{eq:PM-OMB}`,
  `\label{eq:min-S1}`–`\label{eq:min-Selec}`): `drivingParamK`, `fluxGapFactor`, `fluxGap`,
  `minSelectivityPos`, `minSelectivityMono`, `MeetsMinSelectivity`, `retentateOfPermeate`,
  `crossflowStatePotential`, `crossflowPotential`, `IsCrossflowSolution`, `IsAnalyticalPermeator`,
  `IsPermeatorOverallBalance`.
- Section 4.2 (Property P5), Section 4.4 (`\label{feed_split_1}`–`\label{eq:z-bounds}`), and
  Section 4.5 (`\label{lin_val_cuts_1}`–`\label{lin_val_cuts_6}`): `CascadeFlows`,
  `CascadeCompositions`, `CascadeRouting`, `CascadeBounds`, `IsSuperstructureBalance`,
  `IsSingleArcRouting`, `IsBoxBounded`, `IsCascadeFeasible`, `IsStageMonotone`, `MeetsLinearCuts`,
  `fluxGapMaxArg`, `zLowerBound`, `zUpperBound`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05226

/-! ### 1. Single-stage driving parameter, flux-gap map, and crossflow DAE -/

/-- Unified driving-force parameter
$k(S, C_A, C_B, u) = ((S - 1) - (S e^{-C_A u} - e^{-C_B u})) / (S - 1)^2$. -/
noncomputable def drivingParamK (S CA CB u : ℝ) : ℝ :=
  ((S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u)))) / (S - 1) ^ 2

theorem drivingParamK_def (S CA CB : ℝ) :
    drivingParamK S CA CB =
      fun u ↦ ((S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u)))) / (S - 1) ^ 2 := rfl

@[simp, grind =]
lemma drivingParamK_apply (S CA CB u : ℝ) :
    drivingParamK S CA CB u =
      ((S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u)))) / (S - 1) ^ 2 := rfl

/-- Normalized local composition-gap factor $(S - 1)^2 y (1 - y) / (S - (S - 1) y)$ as a function
of selectivity $S$ and permeate mole fraction $y$. -/
noncomputable def fluxGapFactor (S y : ℝ) : ℝ :=
  (S - 1) ^ 2 * (y * (1 - y)) / (S - (S - 1) * y)

theorem fluxGapFactor_def (S : ℝ) :
    fluxGapFactor S = fun y ↦ (S - 1) ^ 2 * (y * (1 - y)) / (S - (S - 1) * y) := rfl

@[simp, grind =]
lemma fluxGapFactor_apply (S y : ℝ) :
    fluxGapFactor S y = (S - 1) ^ 2 * (y * (1 - y)) / (S - (S - 1) * y) := rfl

/-- Local permeate-to-retentate mole-fraction gap $z = y - x = k \cdot \mathrm{fluxGapFactor}(S, y)$
for selectivity $S$, driving-force parameter $k$, and permeate mole fraction $y$. -/
noncomputable def fluxGap (S k y : ℝ) : ℝ :=
  k * fluxGapFactor S y

theorem fluxGap_def (S k : ℝ) : fluxGap S k = fun y ↦ k * fluxGapFactor S y := rfl

@[simp, grind =]
lemma fluxGap_apply (S k y : ℝ) : fluxGap S k y = k * fluxGapFactor S y := rfl

/-- Unique interior maximizer $y^* = (S - \sqrt{S}) / (S - 1)$ of `fluxGapFactor S` on $[0, 1]$
for selectivity $S > 1$. -/
noncomputable def fluxGapMaxArg (S : ℝ) : ℝ :=
  (S - Real.sqrt S) / (S - 1)

theorem fluxGapMaxArg_def : fluxGapMaxArg = fun S ↦ (S - Real.sqrt S) / (S - 1) := rfl

@[simp, grind =]
lemma fluxGapMaxArg_apply (S : ℝ) : fluxGapMaxArg S = (S - Real.sqrt S) / (S - 1) := rfl

/-- Interval lower bound $\min\{\mathrm{fluxGap}(S, k^{\mathrm{lo}}, y^{\mathrm{lo}}),\,
\mathrm{fluxGap}(S, k^{\mathrm{lo}}, y^{\mathrm{up}})\}$ for the auxiliary composition-gap
variables on $[k^{\mathrm{lo}}, k^{\mathrm{up}}] \times [y^{\mathrm{lo}}, y^{\mathrm{up}}]$. -/
noncomputable def zLowerBound (S kLo yLo yUp : ℝ) : ℝ :=
  min (fluxGap S kLo yLo) (fluxGap S kLo yUp)

theorem zLowerBound_def (S kLo : ℝ) :
    zLowerBound S kLo = fun yLo yUp ↦ min (fluxGap S kLo yLo) (fluxGap S kLo yUp) := rfl

@[simp, grind =]
lemma zLowerBound_apply (S kLo yLo yUp : ℝ) :
    zLowerBound S kLo yLo yUp = min (fluxGap S kLo yLo) (fluxGap S kLo yUp) := rfl

/-- Piecewise interval upper bound for the auxiliary composition-gap variables on
$[k^{\mathrm{lo}}, k^{\mathrm{up}}] \times [y^{\mathrm{lo}}, y^{\mathrm{up}}]$, switching across
the interior maximizer `fluxGapMaxArg S`. -/
noncomputable def zUpperBound (S kUp yLo yUp : ℝ) : ℝ :=
  if yUp ≤ fluxGapMaxArg S then fluxGap S kUp yUp
  else if fluxGapMaxArg S ≤ yLo then fluxGap S kUp yLo
  else kUp * (Real.sqrt S - 1) ^ 2

theorem zUpperBound_def (S kUp : ℝ) :
    zUpperBound S kUp = fun yLo yUp ↦
      if yUp ≤ fluxGapMaxArg S then fluxGap S kUp yUp
      else if fluxGapMaxArg S ≤ yLo then fluxGap S kUp yLo
      else kUp * (Real.sqrt S - 1) ^ 2 := rfl

@[simp, grind =]
lemma zUpperBound_apply (S kUp yLo yUp : ℝ) :
    zUpperBound S kUp yLo yUp =
      if yUp ≤ fluxGapMaxArg S then fluxGap S kUp yUp
      else if fluxGapMaxArg S ≤ yLo then fluxGap S kUp yLo
      else kUp * (Real.sqrt S - 1) ^ 2 := rfl

/-- Pointwise selectivity threshold $(1 - e^{-C_B u}) / (1 - e^{-C_A u})$ ensuring $k > 0$ and
preventing negative rejection. -/
noncomputable def minSelectivityPos (CA CB u : ℝ) : ℝ :=
  (1 - Real.exp (-(CB * u))) / (1 - Real.exp (-(CA * u)))

theorem minSelectivityPos_def (CA CB : ℝ) :
    minSelectivityPos CA CB = fun u ↦ (1 - Real.exp (-(CB * u))) / (1 - Real.exp (-(CA * u))) :=
  rfl

@[simp, grind =]
lemma minSelectivityPos_apply (CA CB u : ℝ) :
    minSelectivityPos CA CB u = (1 - Real.exp (-(CB * u))) / (1 - Real.exp (-(CA * u))) := rfl

/-- Pointwise selectivity threshold $(C_B / C_A) e^{(C_A - C_B) u}$ ensuring $d k / d u > 0$ and
monotonicity of local permeate mole fraction with respect to driving force $u$. -/
noncomputable def minSelectivityMono (CA CB u : ℝ) : ℝ :=
  (CB / CA) * Real.exp ((CA - CB) * u)

theorem minSelectivityMono_def (CA CB : ℝ) :
    minSelectivityMono CA CB = fun u ↦ (CB / CA) * Real.exp ((CA - CB) * u) := rfl

@[simp, grind =]
lemma minSelectivityMono_apply (CA CB u : ℝ) :
    minSelectivityMono CA CB u = (CB / CA) * Real.exp ((CA - CB) * u) := rfl

/-- Minimum selectivity condition on $[u^{\mathrm{lo}}, u^{\mathrm{up}}]$: $S > 1$ and, for every
$u \in [u^{\mathrm{lo}}, u^{\mathrm{up}}]$, $S$ strictly exceeds both `minSelectivityPos CA CB u`
and `minSelectivityMono CA CB u`. -/
def MeetsMinSelectivity (S CA CB uLo uUp : ℝ) : Prop :=
  1 < S ∧ ∀ u ∈ Set.Icc uLo uUp,
    max (minSelectivityPos CA CB u) (minSelectivityMono CA CB u) < S

theorem meetsMinSelectivity_def (S CA CB uLo uUp : ℝ) :
    MeetsMinSelectivity S CA CB uLo uUp =
      (1 < S ∧ ∀ u ∈ Set.Icc uLo uUp,
        max (minSelectivityPos CA CB u) (minSelectivityMono CA CB u) < S) := rfl

@[simp, grind =]
lemma meetsMinSelectivity_iff (S CA CB uLo uUp : ℝ) :
    MeetsMinSelectivity S CA CB uLo uUp ↔
      1 < S ∧ ∀ u ∈ Set.Icc uLo uUp,
        max (minSelectivityPos CA CB u) (minSelectivityMono CA CB u) < S := Iff.rfl

/-- Explicit equilibrium retentate mole fraction $x(y) = y - \mathrm{fluxGap}(S, k, y)$ as a
function of local permeate mole fraction $y$. -/
noncomputable def retentateOfPermeate (S k y : ℝ) : ℝ :=
  y - fluxGap S k y

theorem retentateOfPermeate_def (S k : ℝ) :
    retentateOfPermeate S k = fun y ↦ y - fluxGap S k y := rfl

@[simp, grind =]
lemma retentateOfPermeate_apply (S k y : ℝ) :
    retentateOfPermeate S k y = y - fluxGap S k y := rfl

/-- Composition-only crossflow state potential
$\Phi(S, k, y) = S \ln y - \ln(1 - y) - k (S - 1)^2 \ln(\mathrm{fluxGap}(S, k, y))$. -/
noncomputable def crossflowStatePotential (S k y : ℝ) : ℝ :=
  S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y)

theorem crossflowStatePotential_def (S k : ℝ) :
    crossflowStatePotential S k =
      fun y ↦ S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y) := rfl

@[simp, grind =]
lemma crossflowStatePotential_apply (S k y : ℝ) :
    crossflowStatePotential S k y =
      S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y) := rfl

/-- Exact first integral (crossflow potential) of the crossflow differential-algebraic system:
$V(S, k, y, f) = \Phi(S, k, y) - k (S - 1)^2 \ln f$. -/
noncomputable def crossflowPotential (S k y f : ℝ) : ℝ :=
  S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y) -
    k * (S - 1) ^ 2 * Real.log f

theorem crossflowPotential_def (S k y f : ℝ) :
    crossflowPotential S k y f =
      S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y) -
        k * (S - 1) ^ 2 * Real.log f := rfl

@[simp, grind =]
lemma crossflowPotential_apply (S k y f : ℝ) :
    crossflowPotential S k y f =
      S * Real.log y - Real.log (1 - y) - k * (S - 1) ^ 2 * Real.log (fluxGap S k y) -
        k * (S - 1) ^ 2 * Real.log f := rfl

/-- Differentiable solution $(x(f), y(f))$ of the single-stage crossflow differential-algebraic
permeator equations on $[f^{\mathrm{out}}, f^{\mathrm{in}}]$ with selectivity $S > 1$ and positive
driving parameter $k > 0$. -/
structure IsCrossflowSolution (S k fIn fOut : ℝ) (x y : ℝ → ℝ) : Prop where
  /-- Membrane permselectivity strictly exceeds unity. -/
  selectivity_gt_one : 1 < S
  /-- Driving-force parameter $k$ is strictly positive. -/
  driving_pos : 0 < k
  /-- Exit retentate molar flowrate is strictly positive. -/
  flow_out_pos : 0 < fOut
  /-- Exit retentate flowrate does not exceed inlet flowrate. -/
  flow_le : fOut ≤ fIn
  /-- Local permeate mole fraction remains in the open interval $(0, 1)$. -/
  permeate_mem_Ioo : ∀ f ∈ Set.Icc fOut fIn, y f ∈ Set.Ioo (0 : ℝ) 1
  /-- Algebraic local flux-ratio equilibrium holds at every flowrate $f$. -/
  flux_eq : ∀ f ∈ Set.Icc fOut fIn, x f = retentateOfPermeate S k (y f)
  /-- Differential component-$A$ mass balance $d x / d f = (y(f) - x(f)) / f$ holds on
  $[f^{\mathrm{out}}, f^{\mathrm{in}}]$. -/
  hasDeriv_x : ∀ f ∈ Set.Icc fOut fIn, HasDerivAt x ((y f - x f) / f) f
  /-- Local permeate mole-fraction trajectory is differentiable on
  $[f^{\mathrm{out}}, f^{\mathrm{in}}]$. -/
  differentiable_y : ∀ f ∈ Set.Icc fOut fIn, DifferentiableAt ℝ y f

/-- Analytical crossflow permeator algebraic system in disaggregated-logarithm form linking
$(x^{\mathrm{in}}, x^{\mathrm{out}}, y^{\mathrm{in}}, y^{\mathrm{out}}, z^{\mathrm{in}},
z^{\mathrm{out}}, \theta)$ at selectivity $S$ and driving parameter $k$. -/
def IsAnalyticalPermeator (S k xIn xOut yIn yOut zIn zOut θ : ℝ) : Prop :=
  S * Real.log yOut - S * Real.log yIn - Real.log (1 - yOut) + Real.log (1 - yIn) -
      (S - 1) ^ 2 * (k * Real.log zOut) + (S - 1) ^ 2 * (k * Real.log zIn) =
    (S - 1) ^ 2 * (k * Real.log (1 - θ)) ∧
  zIn = yIn - xIn ∧
  zOut = yOut - xOut ∧
  zIn = fluxGap S k yIn ∧
  zOut = fluxGap S k yOut

theorem isAnalyticalPermeator_def (S k xIn xOut yIn yOut zIn zOut θ : ℝ) :
    IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ =
      (S * Real.log yOut - S * Real.log yIn - Real.log (1 - yOut) + Real.log (1 - yIn) -
          (S - 1) ^ 2 * (k * Real.log zOut) + (S - 1) ^ 2 * (k * Real.log zIn) =
        (S - 1) ^ 2 * (k * Real.log (1 - θ)) ∧
      zIn = yIn - xIn ∧
      zOut = yOut - xOut ∧
      zIn = fluxGap S k yIn ∧
      zOut = fluxGap S k yOut) := rfl

@[simp, grind =]
lemma isAnalyticalPermeator_iff (S k xIn xOut yIn yOut zIn zOut θ : ℝ) :
    IsAnalyticalPermeator S k xIn xOut yIn yOut zIn zOut θ ↔
      S * Real.log yOut - S * Real.log yIn - Real.log (1 - yOut) + Real.log (1 - yIn) -
          (S - 1) ^ 2 * (k * Real.log zOut) + (S - 1) ^ 2 * (k * Real.log zIn) =
        (S - 1) ^ 2 * (k * Real.log (1 - θ)) ∧
      zIn = yIn - xIn ∧
      zOut = yOut - xOut ∧
      zIn = fluxGap S k yIn ∧
      zOut = fluxGap S k yOut := Iff.rfl

/-- Single-stage stage-cut definition, overall molar balance, and component-$A$ molar balance:
$f^{\mathrm{per}} = \theta f^{\mathrm{in}}$, $f^{\mathrm{in}} = f^{\mathrm{out}} +
f^{\mathrm{per}}$, and $f^{\mathrm{in}} x^{\mathrm{in}} = f^{\mathrm{out}} x^{\mathrm{out}} +
f^{\mathrm{per}} y^{\mathrm{per}}$. -/
def IsPermeatorOverallBalance (fIn fOut fPer θ xIn xOut yPer : ℝ) : Prop :=
  fPer = θ * fIn ∧
  fIn = fOut + fPer ∧
  fIn * xIn = fOut * xOut + fPer * yPer

theorem isPermeatorOverallBalance_def (fIn fOut fPer θ xIn xOut yPer : ℝ) :
    IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer =
      (fPer = θ * fIn ∧ fIn = fOut + fPer ∧ fIn * xIn = fOut * xOut + fPer * yPer) := rfl

@[simp, grind =]
lemma isPermeatorOverallBalance_iff (fIn fOut fPer θ xIn xOut yPer : ℝ) :
    IsPermeatorOverallBalance fIn fOut fPer θ xIn xOut yPer ↔
      fPer = θ * fIn ∧ fIn = fOut + fPer ∧ fIn * xIn = fOut * xOut + fPer * yPer := Iff.rfl

/-! ### 2. Superstructure MINLP `(W)`, variable bounds, and valid linear cuts -/

/-- Molar flowrate variables across all arcs and stages of an $N$-stage membrane cascade
superstructure. -/
@[ext]
structure CascadeFlows (N : ℕ) where
  /-- Feed molar flowrate along the arc from splitter $\mathcal{F}$ to mixer $\mathcal{M}_j$. -/
  fFeed : Fin N → ℝ
  /-- Total molar flowrate entering membrane stage $j$ from mixer $\mathcal{M}_j$. -/
  fIn : Fin N → ℝ
  /-- Retentate molar flowrate leaving membrane stage $j$. -/
  fOut : Fin N → ℝ
  /-- Permeate molar flowrate leaving membrane stage $j$. -/
  fPer : Fin N → ℝ
  /-- Retentate molar flowrate from splitter $\mathcal{O}_{N-1}$ to mixer $\mathcal{M}_N$. -/
  fOut1 : ℝ
  /-- Retentate bypass molar flowrate from $\mathcal{O}_j$ to product mixer $\mathcal{R}$. -/
  fOutBypass : Fin N → ℝ
  /-- One-stage permeate recycle molar flowrate from $\mathcal{S}_j$ to $\mathcal{M}_{j-1}$. -/
  fRecy1 : Fin N → ℝ
  /-- Two-stage permeate recycle molar flowrate from $\mathcal{S}_j$ to $\mathcal{M}_{j-2}$. -/
  fRecy2 : Fin N → ℝ
  /-- Permeate bypass molar flowrate from $\mathcal{S}_j$ to product mixer $\mathcal{P}$. -/
  fPerBypass : Fin N → ℝ

/-- Component-$A$ mole-fraction variables across an $N$-stage membrane cascade superstructure. -/
@[ext]
structure CascadeCompositions (N : ℕ) where
  /-- Component-$A$ mole fraction entering stage $j$. -/
  xIn : Fin N → ℝ
  /-- Component-$A$ mole fraction in bulk retentate leaving stage $j$. -/
  xOut : Fin N → ℝ
  /-- Component-$A$ mole fraction in bulk permeate leaving stage $j$. -/
  yPer : Fin N → ℝ
  /-- Local permeate-side mole fraction at the entrance of stage $j$. -/
  yIn : Fin N → ℝ
  /-- Local permeate-side mole fraction at the exit of stage $j$. -/
  yOut : Fin N → ℝ

/-- Binary routing indicators regulating single-arc flow selection across splitters
$\mathcal{F}, \mathcal{S}_1, \dots, \mathcal{S}_N, \mathcal{O}_{N-1}, \mathcal{O}_N$. -/
@[ext]
structure CascadeRouting (N : ℕ) where
  /-- Binary indicator for feed arc $\mathcal{F} \to \mathcal{M}_j$. -/
  ωFeed : Fin N → ℝ
  /-- Binary indicator for recycle arc $\mathcal{S}_j \to \mathcal{M}_{j-1}$. -/
  ωRecy1 : Fin N → ℝ
  /-- Binary indicator for recycle arc $\mathcal{S}_j \to \mathcal{M}_{j-2}$. -/
  ωRecy2 : Fin N → ℝ
  /-- Binary indicator for product bypass arc $\mathcal{S}_j \to \mathcal{P}$. -/
  ωPerBypass : Fin N → ℝ
  /-- Binary indicator for retentate continuation arc $\mathcal{O}_{N-1} \to \mathcal{M}_N$. -/
  ωOut1 : ℝ
  /-- Binary indicator for retentate bypass arc $\mathcal{O}_{N-1} \to \mathcal{R}$. -/
  ωOutBypassPrev : ℝ
  /-- Binary indicator for final retentate arc $\mathcal{O}_N \to \mathcal{R}$. -/
  ωOutBypassLast : ℝ

/-- Hyperrectangle lower and upper bounds on continuous flow, driving-force, stage-cut,
mole-fraction, and composition-gap variables of an $N$-stage cascade MINLP. -/
@[ext]
structure CascadeBounds (N : ℕ) where
  /-- Upper bound on feed-splitter arc flow $f_j^F$. -/
  fFeedUp : Fin N → ℝ
  /-- Upper bound on one-stage recycle flow $f_j^{\mathrm{recy},1}$. -/
  fRecy1Up : Fin N → ℝ
  /-- Upper bound on two-stage recycle flow $f_j^{\mathrm{recy},2}$. -/
  fRecy2Up : Fin N → ℝ
  /-- Upper bound on permeate bypass flow $f_j^{\mathrm{per,bypass}}$. -/
  fPerBypassUp : Fin N → ℝ
  /-- Upper bound on retentate bypass flow $f_j^{\mathrm{out,bypass}}$. -/
  fOutBypassUp : Fin N → ℝ
  /-- Upper bound on continuation flow $f_{N-1}^{\mathrm{out},1}$. -/
  fOut1Up : ℝ
  /-- Upper bound on stage inlet flow $f_j^{\mathrm{in}}$. -/
  fInUp : Fin N → ℝ
  /-- Upper bound on stage retentate flow $f_j^{\mathrm{out}}$. -/
  fOutUp : Fin N → ℝ
  /-- Upper bound on stage permeate flow $f_j^{\mathrm{per}}$. -/
  fPerUp : Fin N → ℝ
  /-- Lower bound on unified driving force $u$. -/
  uLo : ℝ
  /-- Upper bound on unified driving force $u$. -/
  uUp : ℝ
  /-- Lower bound on driving parameter $k$. -/
  kLo : ℝ
  /-- Upper bound on driving parameter $k$. -/
  kUp : ℝ
  /-- Stagewise lower bound on stage cut $\theta_j$. -/
  θLo : Fin N → ℝ
  /-- Stagewise upper bound on stage cut $\theta_j$. -/
  θUp : Fin N → ℝ
  /-- Stagewise lower bound on inlet mole fraction $x_j^{\mathrm{in}}$. -/
  xInLo : Fin N → ℝ
  /-- Stagewise upper bound on inlet mole fraction $x_j^{\mathrm{in}}$. -/
  xInUp : Fin N → ℝ
  /-- Stagewise lower bound on retentate mole fraction $x_j^{\mathrm{out}}$. -/
  xOutLo : Fin N → ℝ
  /-- Stagewise upper bound on retentate mole fraction $x_j^{\mathrm{out}}$. -/
  xOutUp : Fin N → ℝ
  /-- Stagewise lower bound on bulk permeate mole fraction $y_j^{\mathrm{per}}$. -/
  yPerLo : Fin N → ℝ
  /-- Stagewise upper bound on bulk permeate mole fraction $y_j^{\mathrm{per}}$. -/
  yPerUp : Fin N → ℝ
  /-- Stagewise lower bound on entrance local permeate mole fraction $y_j^{\mathrm{in}}$. -/
  yInLo : Fin N → ℝ
  /-- Stagewise upper bound on entrance local permeate mole fraction $y_j^{\mathrm{in}}$. -/
  yInUp : Fin N → ℝ
  /-- Stagewise lower bound on exit local permeate mole fraction $y_j^{\mathrm{out}}$. -/
  yOutLo : Fin N → ℝ
  /-- Stagewise upper bound on exit local permeate mole fraction $y_j^{\mathrm{out}}$. -/
  yOutUp : Fin N → ℝ
  /-- Stagewise lower bound on entrance composition gap $z_j^{\mathrm{in}}$. -/
  zInLo : Fin N → ℝ
  /-- Stagewise upper bound on entrance composition gap $z_j^{\mathrm{in}}$. -/
  zInUp : Fin N → ℝ
  /-- Stagewise lower bound on exit composition gap $z_j^{\mathrm{out}}$. -/
  zOutLo : Fin N → ℝ
  /-- Stagewise upper bound on exit composition gap $z_j^{\mathrm{out}}$. -/
  zOutUp : Fin N → ℝ

/-- Overall mass balance and component-$A$ mass balance equations across feed splitter
$\mathcal{F}$, mixers $\mathcal{M}_j$, retentate splitters $\mathcal{O}_{N-1}, \mathcal{O}_N$,
permeate splitters $\mathcal{S}_j$, membrane stages $j = 1, \dots, N$, and product mixers
$\mathcal{R}, \mathcal{P}$ for an $N$-stage superstructure ($N \ge 2$). -/
structure IsSuperstructureBalance {N : ℕ} (hN : 2 ≤ N)
    (F XF FPer YPer FOut XOut : ℝ)
    (fl : CascadeFlows N) (comp : CascadeCompositions N) : Prop where
  /-- Overall mass balance around feed splitter $\mathcal{F}$. -/
  feed_split_omb : ∑ j : Fin N, fl.fFeed j = F
  /-- Overall mass balance around stage mixer $\mathcal{M}_j$. -/
  mixer_omb : ∀ j : Fin N,
    fl.fIn j =
      (if h : 1 ≤ j.val ∧ j.val + 1 < N then fl.fOut ⟨j.val - 1, by omega⟩ else 0) +
      (if j.val + 1 = N then fl.fOut1 else 0) +
      (if h : j.val + 1 < N then fl.fRecy1 ⟨j.val + 1, h⟩ else 0) +
      (if h : j.val + 2 < N then fl.fRecy2 ⟨j.val + 2, h⟩ else 0) +
      fl.fFeed j
  /-- Component-$A$ mass balance around stage mixer $\mathcal{M}_j$. -/
  mixer_cmb : ∀ j : Fin N,
    fl.fIn j * comp.xIn j =
      (if h : 1 ≤ j.val ∧ j.val + 1 < N then
          fl.fOut ⟨j.val - 1, by omega⟩ * comp.xOut ⟨j.val - 1, by omega⟩ else 0) +
      (if j.val + 1 = N then fl.fOut1 * comp.xOut ⟨N - 2, by omega⟩ else 0) +
      (if h : j.val + 1 < N then
          fl.fRecy1 ⟨j.val + 1, h⟩ * comp.yPer ⟨j.val + 1, h⟩ else 0) +
      (if h : j.val + 2 < N then
          fl.fRecy2 ⟨j.val + 2, h⟩ * comp.yPer ⟨j.val + 2, h⟩ else 0) +
      fl.fFeed j * XF
  /-- Overall mass balance around retentate splitter $\mathcal{O}_{N-1}$. -/
  ret_split_prev_omb :
    fl.fOut ⟨N - 2, by omega⟩ = fl.fOut1 + fl.fOutBypass ⟨N - 2, by omega⟩
  /-- Overall mass balance around retentate splitter $\mathcal{O}_N$. -/
  ret_split_last_omb :
    fl.fOut ⟨N - 1, by omega⟩ = fl.fOutBypass ⟨N - 1, by omega⟩
  /-- Overall mass balance around permeate splitter $\mathcal{S}_j$. -/
  perm_split_omb : ∀ j : Fin N,
    fl.fPer j =
      (if 1 ≤ j.val then fl.fRecy1 j else 0) +
      (if 2 ≤ j.val then fl.fRecy2 j else 0) +
      (if j.val ≤ 1 then fl.fPerBypass j else 0)
  /-- Overall mass balance around membrane stage $j$. -/
  stage_omb : ∀ j : Fin N, fl.fIn j = fl.fPer j + fl.fOut j
  /-- Component-$A$ mass balance around membrane stage $j$. -/
  stage_cmb : ∀ j : Fin N,
    fl.fIn j * comp.xIn j = fl.fPer j * comp.yPer j + fl.fOut j * comp.xOut j
  /-- Overall mass balance around retentate product mixer $\mathcal{R}$. -/
  ret_prod_omb :
    fl.fOutBypass ⟨N - 2, by omega⟩ + fl.fOutBypass ⟨N - 1, by omega⟩ = FOut
  /-- Component-$A$ mass balance around retentate product mixer $\mathcal{R}$. -/
  ret_prod_cmb :
    fl.fOutBypass ⟨N - 2, by omega⟩ * comp.xOut ⟨N - 2, by omega⟩ +
      fl.fOutBypass ⟨N - 1, by omega⟩ * comp.xOut ⟨N - 1, by omega⟩ = FOut * XOut
  /-- Overall mass balance around permeate product mixer $\mathcal{P}$. -/
  perm_prod_omb :
    fl.fPerBypass ⟨0, by omega⟩ + fl.fPerBypass ⟨1, by omega⟩ = FPer
  /-- Component-$A$ mass balance around permeate product mixer $\mathcal{P}$. -/
  perm_prod_cmb :
    fl.fPerBypass ⟨0, by omega⟩ * comp.yPer ⟨0, by omega⟩ +
      fl.fPerBypass ⟨1, by omega⟩ * comp.yPer ⟨1, by omega⟩ = FPer * YPer

/-- Binary splitter-routing and upper-bound flow-suppression constraints ensuring that each
splitter $\mathcal{F}, \mathcal{S}_1, \dots, \mathcal{S}_N, \mathcal{O}_{N-1}, \mathcal{O}_N$
directs material flow along a single active outgoing arc. -/
structure IsSingleArcRouting {N : ℕ} (hN : 2 ≤ N)
    (fl : CascadeFlows N) (rt : CascadeRouting N)
    (fFeedUp fRecy1Up fRecy2Up fPerBypassUp fOutBypassUp : Fin N → ℝ)
    (fOut1Up : ℝ) : Prop where
  /-- Feed arc indicators are binary. -/
  ωFeed_bin : ∀ j : Fin N, Optimization.IsBinary (rt.ωFeed j)
  /-- One-stage recycle indicators are binary for stages $j \ge 2$. -/
  ωRecy1_bin : ∀ j : Fin N, 1 ≤ j.val → Optimization.IsBinary (rt.ωRecy1 j)
  /-- Two-stage recycle indicators are binary for stages $j \ge 3$. -/
  ωRecy2_bin : ∀ j : Fin N, 2 ≤ j.val → Optimization.IsBinary (rt.ωRecy2 j)
  /-- Permeate product bypass indicators are binary for stages $j \in \{1, 2\}$. -/
  ωPerBypass_bin : ∀ j : Fin N, j.val ≤ 1 → Optimization.IsBinary (rt.ωPerBypass j)
  /-- Continuation indicator at $\mathcal{O}_{N-1}$ is binary. -/
  ωOut1_bin : Optimization.IsBinary rt.ωOut1
  /-- Product bypass indicator at $\mathcal{O}_{N-1}$ is binary. -/
  ωOutBypassPrev_bin : Optimization.IsBinary rt.ωOutBypassPrev
  /-- Exactly one feed arc from $\mathcal{F}$ is selected. -/
  feed_split_sum : ∑ j : Fin N, rt.ωFeed j = 1
  /-- Exactly one outgoing permeate arc from each $\mathcal{S}_j$ is selected. -/
  perm_split_sum : ∀ j : Fin N,
    (if 1 ≤ j.val then rt.ωRecy1 j else 0) +
      (if 2 ≤ j.val then rt.ωRecy2 j else 0) +
      (if j.val ≤ 1 then rt.ωPerBypass j else 0) = 1
  /-- Exactly one outgoing retentate arc from $\mathcal{O}_{N-1}$ is selected. -/
  ret_split_prev_sum : rt.ωOut1 + rt.ωOutBypassPrev = 1
  /-- Final stage retentate arc to $\mathcal{R}$ is selected. -/
  ret_split_last_one : rt.ωOutBypassLast = 1
  /-- Nonnegativity and indicator suppression of feed-splitter arc flows. -/
  feed_bounds : ∀ j : Fin N, 0 ≤ fl.fFeed j ∧ fl.fFeed j ≤ rt.ωFeed j * fFeedUp j
  /-- Nonnegativity and indicator suppression of one-stage recycle flows. -/
  recy1_bounds : ∀ j : Fin N, 1 ≤ j.val →
    0 ≤ fl.fRecy1 j ∧ fl.fRecy1 j ≤ rt.ωRecy1 j * fRecy1Up j
  /-- Nonnegativity and indicator suppression of two-stage recycle flows. -/
  recy2_bounds : ∀ j : Fin N, 2 ≤ j.val →
    0 ≤ fl.fRecy2 j ∧ fl.fRecy2 j ≤ rt.ωRecy2 j * fRecy2Up j
  /-- Nonnegativity and indicator suppression of permeate product bypass flows. -/
  perBypass_bounds : ∀ j : Fin N, j.val ≤ 1 →
    0 ≤ fl.fPerBypass j ∧ fl.fPerBypass j ≤ rt.ωPerBypass j * fPerBypassUp j
  /-- Nonnegativity and indicator suppression of stage-$(N-1)$ retentate bypass flow. -/
  outBypassPrev_bounds :
    0 ≤ fl.fOutBypass ⟨N - 2, by omega⟩ ∧
      fl.fOutBypass ⟨N - 2, by omega⟩ ≤ rt.ωOutBypassPrev * fOutBypassUp ⟨N - 2, by omega⟩
  /-- Nonnegativity and indicator suppression of stage-$N$ retentate bypass flow. -/
  outBypassLast_bounds :
    0 ≤ fl.fOutBypass ⟨N - 1, by omega⟩ ∧
      fl.fOutBypass ⟨N - 1, by omega⟩ ≤ rt.ωOutBypassLast * fOutBypassUp ⟨N - 1, by omega⟩
  /-- Nonnegativity and indicator suppression of stage-$(N-1)$ continuation flow. -/
  out1_bounds : 0 ≤ fl.fOut1 ∧ fl.fOut1 ≤ rt.ωOut1 * fOut1Up

/-- Hyperrectangle enclosure constraints on stage flows, driving-force variables $(u, k)$, stage
cuts $\theta_j$, mole fractions, and composition-gap variables $(z_j^{\mathrm{in}},
z_j^{\mathrm{out}})$. -/
structure IsBoxBounded {N : ℕ} (u k : ℝ) (fl : CascadeFlows N) (comp : CascadeCompositions N)
    (θ zIn zOut : Fin N → ℝ) (bnd : CascadeBounds N) : Prop where
  /-- Stage inlet flows lie in $[0, (f_j^{\mathrm{in}})^{\mathrm{up}}]$. -/
  fIn_mem : ∀ j : Fin N, fl.fIn j ∈ Set.Icc 0 (bnd.fInUp j)
  /-- Stage retentate flows lie in $[0, (f_j^{\mathrm{out}})^{\mathrm{up}}]$. -/
  fOut_mem : ∀ j : Fin N, fl.fOut j ∈ Set.Icc 0 (bnd.fOutUp j)
  /-- Stage permeate flows lie in $[0, (f_j^{\mathrm{per}})^{\mathrm{up}}]$. -/
  fPer_mem : ∀ j : Fin N, fl.fPer j ∈ Set.Icc 0 (bnd.fPerUp j)
  /-- Unified driving force $u$ lies in $[u^{\mathrm{lo}}, u^{\mathrm{up}}]$. -/
  u_mem : u ∈ Set.Icc bnd.uLo bnd.uUp
  /-- Driving parameter $k$ lies in $[k^{\mathrm{lo}}, k^{\mathrm{up}}]$. -/
  k_mem : k ∈ Set.Icc bnd.kLo bnd.kUp
  /-- Stage cuts $\theta_j$ lie in $[\theta_j^{\mathrm{lo}}, \theta_j^{\mathrm{up}}]$. -/
  θ_mem : ∀ j : Fin N, θ j ∈ Set.Icc (bnd.θLo j) (bnd.θUp j)
  /-- Stage inlet mole fractions lie in $[(x_j^{\mathrm{in}})^{\mathrm{lo}},
  (x_j^{\mathrm{in}})^{\mathrm{up}}]$. -/
  xIn_mem : ∀ j : Fin N, comp.xIn j ∈ Set.Icc (bnd.xInLo j) (bnd.xInUp j)
  /-- Stage retentate mole fractions lie in $[(x_j^{\mathrm{out}})^{\mathrm{lo}},
  (x_j^{\mathrm{out}})^{\mathrm{up}}]$. -/
  xOut_mem : ∀ j : Fin N, comp.xOut j ∈ Set.Icc (bnd.xOutLo j) (bnd.xOutUp j)
  /-- Bulk permeate mole fractions lie in $[(y_j^{\mathrm{per}})^{\mathrm{lo}},
  (y_j^{\mathrm{per}})^{\mathrm{up}}]$. -/
  yPer_mem : ∀ j : Fin N, comp.yPer j ∈ Set.Icc (bnd.yPerLo j) (bnd.yPerUp j)
  /-- Entrance local permeate mole fractions lie in $[(y_j^{\mathrm{in}})^{\mathrm{lo}},
  (y_j^{\mathrm{in}})^{\mathrm{up}}]$. -/
  yIn_mem : ∀ j : Fin N, comp.yIn j ∈ Set.Icc (bnd.yInLo j) (bnd.yInUp j)
  /-- Exit local permeate mole fractions lie in $[(y_j^{\mathrm{out}})^{\mathrm{lo}},
  (y_j^{\mathrm{out}})^{\mathrm{up}}]$. -/
  yOut_mem : ∀ j : Fin N, comp.yOut j ∈ Set.Icc (bnd.yOutLo j) (bnd.yOutUp j)
  /-- Entrance composition gaps lie in $[(z_j^{\mathrm{in}})^{\mathrm{lo}},
  (z_j^{\mathrm{in}})^{\mathrm{up}}]$. -/
  zIn_mem : ∀ j : Fin N, zIn j ∈ Set.Icc (bnd.zInLo j) (bnd.zInUp j)
  /-- Exit composition gaps lie in $[(z_j^{\mathrm{out}})^{\mathrm{lo}},
  (z_j^{\mathrm{out}})^{\mathrm{up}}]$. -/
  zOut_mem : ∀ j : Fin N, zOut j ∈ Set.Icc (bnd.zOutLo j) (bnd.zOutUp j)

/-- Complete constraint system of the $N$-stage membrane cascade MINLP `(W)`, combining
superstructure mass balances, driving-parameter equation, stage-cut definitions, analytical
crossflow permeator equations on every stage, single-arc binary splitter routing, and variable
box bounds. -/
structure IsCascadeFeasible {N : ℕ} (hN : 2 ≤ N)
    (S CA CB F XF FPer YPer FOut XOut u k : ℝ)
    (fl : CascadeFlows N) (comp : CascadeCompositions N) (rt : CascadeRouting N)
    (θ zIn zOut : Fin N → ℝ) (bnd : CascadeBounds N) : Prop where
  /-- Overall and component-$A$ mass balances across all nodes and stages. -/
  balance : IsSuperstructureBalance hN F XF FPer YPer FOut XOut fl comp
  /-- Defining equation $(S - 1)^2 k = (S - 1) - (S e^{-C_A u} - e^{-C_B u})$. -/
  driving_eq : (S - 1) ^ 2 * k =
    (S - 1) - (S * Real.exp (-(CA * u)) - Real.exp (-(CB * u)))
  /-- Stage-cut relation $f_j^{\mathrm{per}} = \theta_j f_j^{\mathrm{in}}$ on every stage. -/
  stage_cut_eq : ∀ j : Fin N, fl.fPer j = θ j * fl.fIn j
  /-- Analytical crossflow permeator equations on every stage. -/
  permeator : ∀ j : Fin N,
    IsAnalyticalPermeator S k (comp.xIn j) (comp.xOut j) (comp.yIn j) (comp.yOut j)
      (zIn j) (zOut j) (θ j)
  /-- Single-arc binary routing and flow suppression across all splitters. -/
  routing : IsSingleArcRouting hN fl rt bnd.fFeedUp bnd.fRecy1Up bnd.fRecy2Up
    bnd.fPerBypassUp bnd.fOutBypassUp bnd.fOut1Up
  /-- Hyperrectangle variable bounds. -/
  box_bounds : IsBoxBounded u k fl comp θ zIn zOut bnd

/-- Stagewise monotonicity of component-$A$ inlet, retentate, and bulk permeate mole fractions
from stage $1$ through stage $N$: $x_j^{\mathrm{in}} \le x_{j-1}^{\mathrm{in}}$,
$x_j^{\mathrm{out}} \le x_{j-1}^{\mathrm{out}}$, and
$y_j^{\mathrm{per}} \le y_{j-1}^{\mathrm{per}}$. -/
def IsStageMonotone {N : ℕ} (comp : CascadeCompositions N) : Prop :=
  ∀ j : Fin N, (hj : 1 ≤ j.val) →
    comp.xIn j ≤ comp.xIn ⟨j.val - 1, by omega⟩ ∧
    comp.xOut j ≤ comp.xOut ⟨j.val - 1, by omega⟩ ∧
    comp.yPer j ≤ comp.yPer ⟨j.val - 1, by omega⟩

theorem isStageMonotone_def {N : ℕ} (comp : CascadeCompositions N) :
    IsStageMonotone comp =
      (∀ j : Fin N, (hj : 1 ≤ j.val) →
        comp.xIn j ≤ comp.xIn ⟨j.val - 1, by omega⟩ ∧
        comp.xOut j ≤ comp.xOut ⟨j.val - 1, by omega⟩ ∧
        comp.yPer j ≤ comp.yPer ⟨j.val - 1, by omega⟩) := rfl

@[simp, grind =]
lemma isStageMonotone_iff {N : ℕ} (comp : CascadeCompositions N) :
    IsStageMonotone comp ↔
      ∀ j : Fin N, (hj : 1 ≤ j.val) →
        comp.xIn j ≤ comp.xIn ⟨j.val - 1, by omega⟩ ∧
        comp.xOut j ≤ comp.xOut ⟨j.val - 1, by omega⟩ ∧
        comp.yPer j ≤ comp.yPer ⟨j.val - 1, by omega⟩ := Iff.rfl

/-- Additional valid linear cut families ordering within-stage compositions, cross-stage
compositions, and product compositions for an $N$-stage membrane cascade ($N \ge 2$). -/
structure MeetsLinearCuts {N : ℕ} (hN : 2 ≤ N)
    (YPer XOut : ℝ) (comp : CascadeCompositions N) : Prop where
  /-- Within-stage enrichment ordering $x_j^{\mathrm{out}} \le x_j^{\mathrm{in}} \le
  y_j^{\mathrm{per}}$. -/
  stage_order : ∀ j : Fin N, comp.xOut j ≤ comp.xIn j ∧ comp.xIn j ≤ comp.yPer j
  /-- Local-to-bulk permeate ordering $y_j^{\mathrm{out}} \le y_j^{\mathrm{per}} \le
  y_j^{\mathrm{in}}$. -/
  local_permeate_order : ∀ j : Fin N, comp.yOut j ≤ comp.yPer j ∧ comp.yPer j ≤ comp.yIn j
  /-- Stagewise monotonicity of $x^{\mathrm{in}}$, $x^{\mathrm{out}}$, and $y^{\mathrm{per}}$. -/
  cascade_mono : IsStageMonotone comp
  /-- Stagewise monotonicity of local permeate mole fractions $y^{\mathrm{in}}$ and
  $y^{\mathrm{out}}$. -/
  local_cascade_mono : ∀ j : Fin N, (hj : 1 ≤ j.val) →
    comp.yIn j ≤ comp.yIn ⟨j.val - 1, by omega⟩ ∧
    comp.yOut j ≤ comp.yOut ⟨j.val - 1, by omega⟩
  /-- Permeate product purity is bounded above by stage-$1$ permeate mole fraction:
  $Y^{\mathrm{per}} \le y_1^{\mathrm{per}}$. -/
  permeate_product_le_first : YPer ≤ comp.yPer ⟨0, by omega⟩
  /-- Stage-$N$ retentate mole fraction does not exceed retentate product mole fraction:
  $x_N^{\mathrm{out}} \le X^{\mathrm{out}}$. -/
  last_retentate_le_product : comp.xOut ⟨N - 1, by omega⟩ ≤ XOut

end Papers.arxiv_2102_05226
