module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Lejarza, Jacob Calvert, Misty M
   Attwood, Daniel Evans, Qingqing Mao, "Optimal discharge of patients from intensive care via a
   data-driven policy learning framework", arXiv:2112.09315 (v1),
   https://arxiv.org/abs/2112.09315. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# ICU Discharge MDP Structure, $k$-Means Health-State Clustering, and Empirical Transitions

This module formalizes Sections 3 and 4 of Fernando Lejarza, Jacob Calvert, Misty M Attwood,
Daniel Evans, and Qingqing Mao, *"Optimal discharge of patients from intensive care via a
data-driven policy learning framework"* (`arXiv:2112.09315v1`):

1. **EHR feature preprocessing and $k$-means health-state clustering**: outlier percentile
clipping (`clipFeature`),
   min-max feature scaling (`minMaxScale`), and the Euclidean $k$-means within-cluster
   sum-of-squares clustering objective (`ehrKMeansObjective`) on `EuclideanSpace ℝ (Fin d)` bridged
   to `ProbabilityTheory.partitionWCSS`, with Pythagorean centroid optimality and one-step Lloyd
   descent (`ehrKMeansObjective_lloydStep_le`).
2. **Discharge MDP state and action spaces**: the discrete state space
   $\mathcal{S} = \{1, \dots, H, SD, UD\}$ (`DischargeState H`) comprising $H$ ICU physiological
   health states and two absorbing post-discharge outcome states ($SD$ for successful discharge and
   $UD$ for $T$-day readmission or post-discharge mortality), the ICU action space
   $\mathcal{A} = \{K, D\}$ (`IcuAction`), the extended action space
   $\mathcal{A} \cup \{\emptyset\}$ (`DischargeAction`), state-dependent admissible action sets
   $\mathcal{U}(x)$ (`admissibleActions`), and the equivalence between admissible stationary
   policies on $\mathcal{S}$ and decision rules `Fin H → IcuAction` (`icuPolicyEquiv`).
3. **Transition probabilities, costs, and Assumption 2**: the discharge
   MDP model (`DischargeMDPModel H`), full transition kernel $P(\tilde{x} \mid x, u)$
   (`transitionProb`), row-stochastic ICU action-indexed kernel (`icuTransitionKernel`,
   `isMDPTransitionKernel_icuTransitionKernel`), absorbing-state characterizations, stage cost
   function $g(x, u)$ (`stageCost`, `icuStageCost`), and uniform stage-cost boundedness
   (`exists_stageCost_bound`).
4. **Empirical transition probability estimation, mortality hedging, and first-exit
distribution**: empirical keep-transition estimator (`empiricalKeepProb`), unhedged and
   in-hospital-mortality-hedged unsuccessful-discharge probability estimators (`unhedgedUDProb`,
   `empiricalUDProb`, `empiricalSDProb`), the hedging inequality proving that incorporating
   in-hospital deaths weakly (and strictly under positive counts) increases $\hat{P}(UD \mid x, D)$
   (`unhedgedUDProb_le_empiricalUDProb`, `unhedgedUDProb_lt_empiricalUDProb`), empirical model
   construction (`DischargeMDPModel.ofEmpiricalCounts`), and the geometric first-exit residence-time
   distribution (`firstExitProb`, `hasSum_firstExitProb`).

## Main declarations

- `Papers.arxiv_2112_09315.clipFeature`, `Papers.arxiv_2112_09315.minMaxScale`,
  `Papers.arxiv_2112_09315.ehrKMeansObjective`,
  `Papers.arxiv_2112_09315.ehrKMeansObjective_lloydStep_le`
- `Papers.arxiv_2112_09315.DischargeState`, `Papers.arxiv_2112_09315.IcuAction`,
  `Papers.arxiv_2112_09315.DischargeAction`, `Papers.arxiv_2112_09315.admissibleActions`,
  `Papers.arxiv_2112_09315.IsAdmissibleStationaryPolicy`,
  `Papers.arxiv_2112_09315.icuPolicyEquiv`
- `Papers.arxiv_2112_09315.DischargeMDPModel`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.transitionProb`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.icuTransitionKernel`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.isMDPTransitionKernel_icuTransitionKernel`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.exists_stageCost_bound`
- `Papers.arxiv_2112_09315.empiricalKeepProb`, `Papers.arxiv_2112_09315.unhedgedUDProb`,
  `Papers.arxiv_2112_09315.empiricalUDProb`,
  `Papers.arxiv_2112_09315.unhedgedUDProb_le_empiricalUDProb`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.ofEmpiricalCounts`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.firstExitProb`,
  `Papers.arxiv_2112_09315.DischargeMDPModel.hasSum_firstExitProb`

## Source correspondence

- `discharge_paper_arxiv.tex`:
  - Section 3.1, Section 3.2,
  - Section 4.1,
  - Section 4.2,
  - Section 5.1, Assumption 2.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators

namespace Papers.arxiv_2112_09315

/-! ### 1. EHR Feature Preprocessing and $k$-Means Health-State Clustering -/

section PreprocessingAndClustering

/-- Outlier percentile clipping capping an aggregated clinical feature value `x` to `[low, high]`
(Section 3.1). -/
def clipFeature (low high x : ℝ) : ℝ :=
  max low (min high x)

/-- Definitional formula for `clipFeature`. -/
lemma clipFeature_def (low high x : ℝ) :
    clipFeature low high x = max low (min high x) := rfl

/-- When `low ≤ high`, `clipFeature low high x` lies in `[low, high]`. -/
theorem clipFeature_mem_Icc {low high : ℝ} (h : low ≤ high) (x : ℝ) :
    clipFeature low high x ∈ Set.Icc low high :=
  ⟨le_max_left low (min high x), max_le h (min_le_left high x)⟩

/-- Within `[low, high]`, `clipFeature low high` acts as the identity. -/
@[simp, grind =]
theorem clipFeature_of_mem_Icc {low high x : ℝ} (hlow : low ≤ x) (hhigh : x ≤ high) :
    clipFeature low high x = x := by
  rw [clipFeature_def, min_eq_right hhigh, max_eq_right hlow]

/-- `clipFeature low high` is monotone in the feature value `x`. -/
theorem monotone_clipFeature (low high : ℝ) : Monotone (clipFeature low high) :=
  fun _ _ hxy ↦ max_le_max_left low (min_le_min_left high hxy)

/-- Min-max feature scaler mapping a clinical variable `x` from `[xmin, xmax]` to `[0, 1]` prior to
$k$-means clustering (Section 4.1). -/
noncomputable def minMaxScale (xmin xmax x : ℝ) : ℝ :=
  (x - xmin) / (xmax - xmin)

/-- Definitional formula for `minMaxScale`. -/
lemma minMaxScale_def (xmin xmax x : ℝ) :
    minMaxScale xmin xmax x = (x - xmin) / (xmax - xmin) := rfl

/-- At `x = xmin`, `minMaxScale xmin xmax xmin = 0`. -/
@[simp, grind =]
lemma minMaxScale_self_left (xmin xmax : ℝ) :
    minMaxScale xmin xmax xmin = 0 := by
  simp [minMaxScale_def]

/-- At `x = xmax` with `xmin ≠ xmax`, `minMaxScale xmin xmax xmax = 1`. -/
lemma minMaxScale_self_right {xmin xmax : ℝ} (hne : xmin ≠ xmax) :
    minMaxScale xmin xmax xmax = 1 :=
  div_self (sub_ne_zero.mpr hne.symm)

/-- When `xmin < xmax` and `x ∈ [xmin, xmax]`, `minMaxScale xmin xmax x ∈ [0, 1]`. -/
theorem minMaxScale_mem_Icc {xmin xmax x : ℝ} (h : xmin < xmax) (hx : x ∈ Set.Icc xmin xmax) :
    minMaxScale xmin xmax x ∈ Set.Icc 0 1 := by
  have hpos : 0 < xmax - xmin := sub_pos.mpr h
  refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hpos.le, (div_le_one hpos).mpr ?_⟩
  linarith [hx.2]

/-- When `xmin < xmax`, `minMaxScale xmin xmax` is strictly monotone. -/
theorem strictMono_minMaxScale {xmin xmax : ℝ} (h : xmin < xmax) :
    StrictMono (minMaxScale xmin xmax) := by
  intro x y hxy
  rw [minMaxScale_def, minMaxScale_def]
  exact div_lt_div_of_pos_right (sub_lt_sub_right hxy xmin) (sub_pos.mpr h)

/-- Euclidean $k$-means clustering objective $\sum_{i=1}^H \sum_{\mathbf{y} \in Y_i}
\|\mathbf{y} - \mathbf{c}_i\|^2$ over $d$-dimensional scaled EHR vectors (Equation (3)). -/
noncomputable def ehrKMeansObjective {ι : Type*} (H d : ℕ) (Y : Fin H → Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin d)) (c : Fin H → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ProbabilityTheory.partitionWCSS Finset.univ Y y c

/-- Definitional formula for `ehrKMeansObjective`. -/
lemma ehrKMeansObjective_def {ι : Type*} (H d : ℕ) (Y : Fin H → Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin d)) (c : Fin H → EuclideanSpace ℝ (Fin d)) :
    ehrKMeansObjective H d Y y c = ProbabilityTheory.partitionWCSS Finset.univ Y y c := rfl

/-- Explicit double-sum expansion of Equation (3):
$\sum_{i=1}^H \sum_{m \in Y_i} \|y_m - c_i\|^2$. -/
theorem ehrKMeansObjective_eq_sum {ι : Type*} (H d : ℕ) (Y : Fin H → Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin d)) (c : Fin H → EuclideanSpace ℝ (Fin d)) :
    ehrKMeansObjective H d Y y c = ∑ i : Fin H, ∑ m ∈ Y i, ‖y m - c i‖ ^ 2 := by
  simp [ehrKMeansObjective_def, ProbabilityTheory.partitionWCSS_apply,
    ProbabilityTheory.clusterWCSS_apply]

/-- Nonnegativity of the $k$-means clustering objective. -/
theorem ehrKMeansObjective_nonneg {ι : Type*} (H d : ℕ) (Y : Fin H → Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin d)) (c : Fin H → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ehrKMeansObjective H d Y y c :=
  ProbabilityTheory.partitionWCSS_nonneg Finset.univ Y y c

/-- Empirical cluster centroids minimize the $k$-means objective for any
fixed cluster assignment family `Y`. -/
theorem ehrKMeansObjective_centroid_le {ι : Type*} (H d : ℕ) (Y : Fin H → Finset ι)
    (y : ι → EuclideanSpace ℝ (Fin d)) (c : Fin H → EuclideanSpace ℝ (Fin d)) :
    ehrKMeansObjective H d Y y (fun i ↦ (Y i).centroid ℝ y) ≤ ehrKMeansObjective H d Y y c :=
  ProbabilityTheory.partitionWCSS_centroid_le Finset.univ Y y c

/-- Voronoi nearest-centroid reassignment reduces or preserves the $k$-means objective. -/
theorem ehrKMeansObjective_voronoi_le {ι : Type*} [DecidableEq ι] {H d : ℕ}
    {S : Finset ι} {Y : Fin H → Finset ι}
    (hY : ProbabilityTheory.IsClusterPartition S Finset.univ Y)
    (assign : ι → Fin H) (y : ι → EuclideanSpace ℝ (Fin d))
    (c : Fin H → EuclideanSpace ℝ (Fin d))
    (hvor : ∀ m ∈ S, ∀ i : Fin H, ‖y m - c (assign m)‖ ≤ ‖y m - c i‖) :
    ehrKMeansObjective H d (ProbabilityTheory.voronoiCluster S assign) y c ≤
      ehrKMeansObjective H d Y y c :=
  ProbabilityTheory.partitionWCSS_voronoiCluster_le hY (fun _ _ ↦ Finset.mem_univ _) y c
    (fun m hm i _ ↦ hvor m hm i)

/-- **Lloyd one-step descent for EHR $k$-means clustering** (`\label{eq:k_means}`, Section 4.1):
reassigning each 12-hour EHR observation in `S` to its nearest cluster centroid followed by
recomputing the empirical cluster centroids monotonically decreases the $k$-means objective. -/
theorem ehrKMeansObjective_lloydStep_le {ι : Type*} [DecidableEq ι] {H d : ℕ}
    {S : Finset ι} {Y : Fin H → Finset ι}
    (hY : ProbabilityTheory.IsClusterPartition S Finset.univ Y)
    (assign : ι → Fin H) (y : ι → EuclideanSpace ℝ (Fin d))
    (c : Fin H → EuclideanSpace ℝ (Fin d))
    (hvor : ∀ m ∈ S, ∀ i : Fin H, ‖y m - c (assign m)‖ ≤ ‖y m - c i‖) :
    ehrKMeansObjective H d (ProbabilityTheory.voronoiCluster S assign) y
        (fun i ↦ (ProbabilityTheory.voronoiCluster S assign i).centroid ℝ y) ≤
      ehrKMeansObjective H d Y y c :=
  ProbabilityTheory.partitionWCSS_lloydStep_le hY (fun _ _ ↦ Finset.mem_univ _) y c
    (fun m hm i _ ↦ hvor m hm i)

end PreprocessingAndClustering

/-! ### 2. Discharge MDP State Space $\mathcal{S}$ and Action Space $\mathcal{A}$ -/

section StateAndActionSpaces

/-- The MDP state space $\mathcal{S} = \{1, 2, \dots, H, SD, UD\}$ (Section 3.2.2), consisting of
$H$ discrete ICU health states `icu i` (`i : Fin H`) together with the absorbing post-discharge
outcome states `sd` (successful discharge) and `ud` (unsuccessful discharge: $T$-day ICU
readmission or $T$-day post-discharge death). -/
inductive DischargeState (H : ℕ) : Type
  | icu (i : Fin H) : DischargeState H
  | sd : DischargeState H
  | ud : DischargeState H
  deriving DecidableEq

/-- Canonical equivalence between `DischargeState H` and `Fin H ⊕ Bool`. -/
def dischargeStateEquiv (H : ℕ) : DischargeState H ≃ Fin H ⊕ Bool where
  toFun
    | .icu i => Sum.inl i
    | .sd => Sum.inr true
    | .ud => Sum.inr false
  invFun
    | Sum.inl i => .icu i
    | Sum.inr true => .sd
    | Sum.inr false => .ud
  left_inv x := by cases x <;> rfl
  right_inv s := by rcases s with i | (_ | _) <;> rfl

/-- Finite-type instance on `DischargeState H` via `dischargeStateEquiv`. -/
instance instFintypeDischargeState (H : ℕ) : Fintype (DischargeState H) :=
  Fintype.ofEquiv (Fin H ⊕ Bool) (dischargeStateEquiv H).symm

/-- Nonemptiness of `DischargeState H` (witnessed by `.sd`). -/
instance instNonemptyDischargeState (H : ℕ) : Nonempty (DischargeState H) :=
  ⟨.sd⟩

/-- The state space $\mathcal{S} = \{1, \dots, H, SD, UD\}$ has cardinality $H + 2$. -/
@[simp, grind =]
theorem card_dischargeState (H : ℕ) : Fintype.card (DischargeState H) = H + 2 := by
  rw [Fintype.card_congr (dischargeStateEquiv H), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool]

/-- Sum decomposition over `DischargeState H` into the $H$ ICU health states plus `.sd` and `.ud`.
-/
theorem sum_dischargeState {H : ℕ} {M : Type*} [AddCommMonoid M] (f : DischargeState H → M) :
    (∑ x : DischargeState H, f x) = (∑ i : Fin H, f (.icu i)) + f .sd + f .ud := by
  rw [← (dischargeStateEquiv H).symm.sum_comp, Fintype.sum_sum_type, Fintype.sum_bool]
  simp only [dischargeStateEquiv, Equiv.coe_fn_symm_mk]
  abel

/-- Predicate identifying an in-hospital ICU physiological health state $x \in \{1, \dots, H\}$. -/
def DischargeState.IsIcu {H : ℕ} : DischargeState H → Prop
  | .icu _ => True
  | .sd => False
  | .ud => False

/-- Predicate identifying a post-discharge absorbing state $x \in \{SD, UD\}$. -/
def DischargeState.IsAbsorbing {H : ℕ} (x : DischargeState H) : Prop :=
  x = .sd ∨ x = .ud

/-- Characterization of `DischargeState.IsAbsorbing`. -/
@[grind =]
lemma DischargeState.isAbsorbing_iff {H : ℕ} (x : DischargeState H) :
    x.IsAbsorbing ↔ x = .sd ∨ x = .ud := Iff.rfl

/-- An ICU state `icu i` is not an absorbing post-discharge state. -/
@[simp]
lemma DischargeState.not_isAbsorbing_icu {H : ℕ} (i : Fin H) :
    ¬ (DischargeState.icu i).IsAbsorbing := by
  simp [DischargeState.IsAbsorbing]

/-- The successful discharge state `sd` is absorbing. -/
@[simp]
lemma DischargeState.isAbsorbing_sd {H : ℕ} : (DischargeState.sd : DischargeState H).IsAbsorbing :=
  Or.inl rfl

/-- The unsuccessful discharge state `ud` is absorbing. -/
@[simp]
lemma DischargeState.isAbsorbing_ud {H : ℕ} : (DischargeState.ud : DischargeState H).IsAbsorbing :=
  Or.inr rfl

/-- The binary ICU action space $\mathcal{A} = \{K, D\}$ available while a patient is in an ICU
health state $x \in \{1, \dots, H\}$ (Section 3.2.2): `keep` ($K$) keeps the patient in the ICU for
at least one more 12-hour period, and `discharge` ($D$) discharges the patient from the ICU. -/
inductive IcuAction : Type
  | keep : IcuAction
  | discharge : IcuAction
  deriving DecidableEq

/-- Canonical equivalence between `IcuAction` and `Bool`. -/
def icuActionEquivBool : IcuAction ≃ Bool where
  toFun
    | .keep => false
    | .discharge => true
  invFun
    | false => .keep
    | true => .discharge
  left_inv a := by cases a <;> rfl
  right_inv b := by cases b <;> rfl

/-- Finite-type instance on `IcuAction`. -/
instance instFintypeIcuAction : Fintype IcuAction :=
  Fintype.ofEquiv Bool icuActionEquivBool.symm

/-- Nonemptiness of `IcuAction`. -/
instance instNonemptyIcuAction : Nonempty IcuAction :=
  ⟨.keep⟩

/-- The ICU action space $\mathcal{A} = \{K, D\}$ has cardinality $2$. -/
@[simp, grind =]
theorem card_icuAction : Fintype.card IcuAction = 2 := by
  rw [Fintype.card_congr icuActionEquivBool, Fintype.card_bool]

/-- Sum over `IcuAction` expands to `f .keep + f .discharge`. -/
theorem sum_icuAction {M : Type*} [AddCommMonoid M] (f : IcuAction → M) :
    (∑ a : IcuAction, f a) = f .keep + f .discharge := by
  rw [← icuActionEquivBool.symm.sum_comp, Fintype.sum_bool]
  simp only [icuActionEquivBool, Equiv.coe_fn_symm_mk]
  exact add_comm (f .discharge) (f .keep)

/-- The extended action space $\mathcal{A} \cup \{\emptyset\}$ (Section 3.2.2), adding the null
action `none` ($\emptyset$) taken in the post-discharge absorbing states $SD$ and $UD$. -/
inductive DischargeAction : Type
  | keep : DischargeAction
  | discharge : DischargeAction
  | none : DischargeAction
  deriving DecidableEq

/-- Finite-type instance on `DischargeAction`. -/
instance instFintypeDischargeAction : Fintype DischargeAction where
  elems := {.keep, .discharge, .none}
  complete a := by cases a <;> simp

/-- Embedding of `IcuAction` into `DischargeAction`. -/
def IcuAction.toDischargeAction : IcuAction → DischargeAction
  | .keep => .keep
  | .discharge => .discharge

/-- `IcuAction.toDischargeAction` maps `.keep` to `.keep`. -/
@[simp, grind =]
lemma IcuAction.toDischargeAction_keep :
    IcuAction.keep.toDischargeAction = DischargeAction.keep := rfl

/-- `IcuAction.toDischargeAction` maps `.discharge` to `.discharge`. -/
@[simp, grind =]
lemma IcuAction.toDischargeAction_discharge :
    IcuAction.discharge.toDischargeAction = DischargeAction.discharge := rfl

/-- `IcuAction.toDischargeAction` is injective. -/
theorem IcuAction.toDischargeAction_injective :
    Function.Injective IcuAction.toDischargeAction := by
  intro a b h
  cases a <;> cases b <;> cases h <;> rfl

/-- State-dependent set of admissible actions $\mathcal{U}(x)$ (Section 3.2.2 and Equation (4)):
$\mathcal{U}(x) = \{K, D\}$ for $x \in \{1, \dots, H\}$ and $\mathcal{U}(x) = \{\emptyset\}$ for
$x \in \{SD, UD\}$. -/
def admissibleActions {H : ℕ} : DischargeState H → Finset DischargeAction
  | .icu _ => {.keep, .discharge}
  | .sd => {.none}
  | .ud => {.none}

/-- Admissible actions at an ICU state `icu i` are `{.keep, .discharge}`. -/
@[simp, grind =]
lemma admissibleActions_icu {H : ℕ} (i : Fin H) :
    admissibleActions (DischargeState.icu i) = {.keep, .discharge} := rfl

/-- Admissible actions at the successful discharge state `sd` are `{.none}`. -/
@[simp, grind =]
lemma admissibleActions_sd {H : ℕ} :
    admissibleActions (DischargeState.sd : DischargeState H) = {.none} := rfl

/-- Admissible actions at the unsuccessful discharge state `ud` are `{.none}`. -/
@[simp, grind =]
lemma admissibleActions_ud {H : ℕ} :
    admissibleActions (DischargeState.ud : DischargeState H) = {.none} := rfl

/-- For every state $x \in \mathcal{S}$, the admissible action set $\mathcal{U}(x)$ is nonempty. -/
theorem admissibleActions_nonempty {H : ℕ} (x : DischargeState H) :
    (admissibleActions x).Nonempty := by
  cases x <;> simp [admissibleActions]

/-- Membership in `admissibleActions (.icu i)` holds iff the action is `.keep` or `.discharge`. -/
@[grind =]
lemma mem_admissibleActions_icu_iff {H : ℕ} (i : Fin H) (u : DischargeAction) :
    u ∈ admissibleActions (DischargeState.icu i) ↔ u = .keep ∨ u = .discharge := by
  simp [admissibleActions]

/-- For every `a : IcuAction`, `a.toDischargeAction` is admissible at any ICU state `icu i`. -/
lemma toDischargeAction_mem_admissibleActions_icu {H : ℕ} (i : Fin H) (a : IcuAction) :
    a.toDischargeAction ∈ admissibleActions (DischargeState.icu i) := by
  cases a <;> simp

/-- An action is admissible at `icu i` iff it is of the form `a.toDischargeAction` for some
`a : IcuAction`. -/
lemma mem_admissibleActions_icu_iff_exists_icuAction {H : ℕ} (i : Fin H) (u : DischargeAction) :
    u ∈ admissibleActions (DischargeState.icu i) ↔ ∃ a : IcuAction, a.toDischargeAction = u := by
  rw [mem_admissibleActions_icu_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨.keep, rfl⟩
    · exact ⟨.discharge, rfl⟩
  · rintro ⟨a, rfl⟩
    cases a <;> simp

/-- A stationary policy $\mu : \mathcal{S} \to \mathcal{A} \cup \{\emptyset\}$ is admissible if
$\mu(x) \in \mathcal{U}(x)$ for every state $x \in \mathcal{S}$ (Section 3.2.2). -/
def IsAdmissibleStationaryPolicy {H : ℕ} (μ : DischargeState H → DischargeAction) : Prop :=
  ∀ x : DischargeState H, μ x ∈ admissibleActions x

/-- Definitional formula for `IsAdmissibleStationaryPolicy`. -/
lemma isAdmissibleStationaryPolicy_def {H : ℕ} (μ : DischargeState H → DischargeAction) :
    IsAdmissibleStationaryPolicy μ = (∀ x : DischargeState H, μ x ∈ admissibleActions x) := rfl

/-- Characterization of `IsAdmissibleStationaryPolicy`. -/
@[grind =]
lemma isAdmissibleStationaryPolicy_iff {H : ℕ} (μ : DischargeState H → DischargeAction) :
    IsAdmissibleStationaryPolicy μ ↔ ∀ x : DischargeState H, μ x ∈ admissibleActions x := Iff.rfl

/-- Extension of an ICU decision rule $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$ to a stationary
policy on $\mathcal{S} = \{1, \dots, H, SD, UD\}$ by assigning $\emptyset$ at $SD$ and $UD$. -/
def extendIcuPolicy {H : ℕ} (d : Fin H → IcuAction) : DischargeState H → DischargeAction
  | .icu i => (d i).toDischargeAction
  | .sd => .none
  | .ud => .none

/-- Evaluation of `extendIcuPolicy d` at an ICU state `icu i`. -/
@[simp, grind =]
lemma extendIcuPolicy_icu {H : ℕ} (d : Fin H → IcuAction) (i : Fin H) :
    extendIcuPolicy d (.icu i) = (d i).toDischargeAction := rfl

/-- Evaluation of `extendIcuPolicy d` at `sd`. -/
@[simp, grind =]
lemma extendIcuPolicy_sd {H : ℕ} (d : Fin H → IcuAction) :
    extendIcuPolicy d .sd = .none := rfl

/-- Evaluation of `extendIcuPolicy d` at `ud`. -/
@[simp, grind =]
lemma extendIcuPolicy_ud {H : ℕ} (d : Fin H → IcuAction) :
    extendIcuPolicy d .ud = .none := rfl

/-- For every ICU decision rule $d : \mathrm{Fin}\,H \to \mathrm{IcuAction}$, `extendIcuPolicy d`
is an admissible stationary policy on $\mathcal{S}$. -/
theorem isAdmissibleStationaryPolicy_extendIcuPolicy {H : ℕ} (d : Fin H → IcuAction) :
    IsAdmissibleStationaryPolicy (extendIcuPolicy d) := by
  intro x
  cases x with
  | icu i => exact toDischargeAction_mem_admissibleActions_icu i (d i)
  | sd => simp [admissibleActions]
  | ud => simp [admissibleActions]

/-- Restriction of a stationary policy $\mu : \mathcal{S} \to \mathcal{A} \cup \{\emptyset\}$ to an
ICU decision rule $\mathrm{Fin}\,H \to \mathrm{IcuAction}$. -/
def restrictToIcuPolicy {H : ℕ} (μ : DischargeState H → DischargeAction) (i : Fin H) : IcuAction :=
  match μ (.icu i) with
  | .discharge => .discharge
  | _ => .keep

/-- Restricting `extendIcuPolicy d` recovers `d`. -/
@[simp, grind =]
lemma restrictToIcuPolicy_extendIcuPolicy {H : ℕ} (d : Fin H → IcuAction) :
    restrictToIcuPolicy (extendIcuPolicy d) = d := by
  ext i
  cases h : d i <;> simp [restrictToIcuPolicy, extendIcuPolicy, h]

/-- Extending the restriction of any admissible stationary policy $\mu$ recovers $\mu$. -/
@[simp, grind =]
lemma extendIcuPolicy_restrictToIcuPolicy {H : ℕ} {μ : DischargeState H → DischargeAction}
    (hμ : IsAdmissibleStationaryPolicy μ) :
    extendIcuPolicy (restrictToIcuPolicy μ) = μ := by
  ext x
  cases x with
  | icu i =>
    have hi := hμ (.icu i)
    rw [mem_admissibleActions_icu_iff] at hi
    rcases hi with h | h <;> simp [extendIcuPolicy, restrictToIcuPolicy, h]
  | sd =>
    have hsd := hμ .sd
    simp only [admissibleActions_sd, Finset.mem_singleton] at hsd
    simp [extendIcuPolicy, hsd]
  | ud =>
    have hud := hμ .ud
    simp only [admissibleActions_ud, Finset.mem_singleton] at hud
    simp [extendIcuPolicy, hud]

/-- Canonical bijection between ICU decision rules `Fin H → IcuAction` and admissible stationary
policies on $\mathcal{S} = \{1, \dots, H, SD, UD\}$. -/
def icuPolicyEquiv (H : ℕ) :
    (Fin H → IcuAction) ≃ {μ : DischargeState H → DischargeAction // IsAdmissibleStationaryPolicy μ}
    where
  toFun d := ⟨extendIcuPolicy d, isAdmissibleStationaryPolicy_extendIcuPolicy d⟩
  invFun μ := restrictToIcuPolicy μ.1
  left_inv d := restrictToIcuPolicy_extendIcuPolicy d
  right_inv μ := Subtype.ext (extendIcuPolicy_restrictToIcuPolicy μ.2)

/-- A nonstationary policy $\pi = (\mu_0, \mu_1, \dots)$ is admissible if every stage policy
$\mu_t$ is an admissible stationary policy (Section 3.2.5). -/
def IsAdmissiblePolicy {H : ℕ} (π : ℕ → DischargeState H → DischargeAction) : Prop :=
  ∀ t : ℕ, IsAdmissibleStationaryPolicy (π t)

/-- Definitional formula for `IsAdmissiblePolicy`. -/
lemma isAdmissiblePolicy_def {H : ℕ} (π : ℕ → DischargeState H → DischargeAction) :
    IsAdmissiblePolicy π = (∀ t : ℕ, IsAdmissibleStationaryPolicy (π t)) := rfl

end StateAndActionSpaces

/-! ### 3. Discharge MDP Model, Transition Kernel, and Costs -/

section DischargeMDPModel

/-- Infinite-horizon discounted Markov decision process model for ICU patient discharge
(Section 3.2, `{\mathcal{S}, \mathcal{A}, P, g, \alpha}`):
- `keepProb i j`: transition probability $P(j \mid i, K)$ between ICU health states $i, j \in
  \{1, \dots, H\}$ when the patient is kept in the ICU;
- `udProb i`: probability $P(UD \mid i, D) \in [0, 1]$ of an unsuccessful discharge ($T$-day
  readmission or mortality) when discharged from ICU health state $i$, with complementary
  successful discharge probability $P(SD \mid i, D) = 1 - P(UD \mid i, D)$;
- `keepCost i`: immediate cost of care $g(i, K)$ for one 12-hour period in state $i$;
- `dischargeCost i`: immediate cost $g(i, D)$ at the discharge epoch from state $i$;
- `sdCost`: post-discharge stage cost/reward $g(SD)$ in absorbing state $SD$;
- `udCost`: post-discharge stage penalty $g(UD)$ in absorbing state $UD$;
- `discount`: discount factor $\alpha \in (0, 1)$. -/
@[ext]
structure DischargeMDPModel (H : ℕ) where
  /-- Transition probabilities $P(j \mid i, K)$ among ICU health states under action $K$. -/
  keepProb : Fin H → Fin H → ℝ
  /-- Nonnegativity $P(j \mid i, K) \ge 0$. -/
  keepProb_nonneg : ∀ i j : Fin H, 0 ≤ keepProb i j
  /-- Row-stochasticity $\sum_{j=1}^H P(j \mid i, K) = 1$. -/
  keepProb_sum_one : ∀ i : Fin H, ∑ j : Fin H, keepProb i j = 1
  /-- Unsuccessful discharge probabilities $P(UD \mid i, D)$ from each ICU health state $i$. -/
  udProb : Fin H → ℝ
  /-- Nonnegativity $P(UD \mid i, D) \ge 0$. -/
  udProb_nonneg : ∀ i : Fin H, 0 ≤ udProb i
  /-- Upper bound $P(UD \mid i, D) \le 1$. -/
  udProb_le_one : ∀ i : Fin H, udProb i ≤ 1
  /-- Per-period hospitalization cost $g(i, K)$ at ICU state $i$. -/
  keepCost : Fin H → ℝ
  /-- Immediate discharge action cost $g(i, D)$ at ICU state $i$. -/
  dischargeCost : Fin H → ℝ
  /-- Post-discharge absorbing cost/reward $g(SD)$. -/
  sdCost : ℝ
  /-- Post-discharge absorbing penalty $g(UD)$. -/
  udCost : ℝ
  /-- Discount factor $\alpha \in (0, 1)$. -/
  discount : ℝ
  /-- Strict positivity $0 < \alpha$ (Assumption 2). -/
  discount_pos : 0 < discount
  /-- Contractive upper bound $\alpha < 1$ (Assumption 2). -/
  discount_lt_one : discount < 1

variable {H : ℕ} (M : DischargeMDPModel H)

/-- Nonnegativity $0 \le \alpha$ of the discount factor. -/
lemma DischargeMDPModel.discount_nonneg : 0 ≤ M.discount :=
  M.discount_pos.le

/-- Positivity $0 < 1 - \alpha$ of the complementary discount factor. -/
lemma DischargeMDPModel.one_sub_discount_pos : 0 < 1 - M.discount :=
  sub_pos.mpr M.discount_lt_one

/-- Nonvanishing $1 - \alpha \ne 0$ of the complementary discount factor. -/
lemma DischargeMDPModel.one_sub_discount_ne_zero : 1 - M.discount ≠ 0 :=
  M.one_sub_discount_pos.ne'

/-- Successful discharge probability $P(SD \mid i, D) = 1 - P(UD \mid i, D)$ when a patient is
discharged from ICU health state $i$ (Section 4.2). -/
def DischargeMDPModel.sdProb (i : Fin H) : ℝ :=
  1 - M.udProb i

/-- Definitional formula for `DischargeMDPModel.sdProb`. -/
lemma DischargeMDPModel.sdProb_def (i : Fin H) :
    M.sdProb i = 1 - M.udProb i := rfl

/-- Nonnegativity $P(SD \mid i, D) \ge 0$. -/
lemma DischargeMDPModel.sdProb_nonneg (i : Fin H) : 0 ≤ M.sdProb i :=
  sub_nonneg.mpr (M.udProb_le_one i)

/-- Upper bound $P(SD \mid i, D) \le 1$. -/
lemma DischargeMDPModel.sdProb_le_one (i : Fin H) : M.sdProb i ≤ 1 :=
  sub_le_self 1 (M.udProb_nonneg i)

/-- Complementary outcome probabilities sum to unity: $P(SD \mid i, D) + P(UD \mid i, D) = 1$. -/
@[simp, grind =]
lemma DischargeMDPModel.sdProb_add_udProb (i : Fin H) :
    M.sdProb i + M.udProb i = 1 :=
  sub_add_cancel 1 (M.udProb i)

/-- Full state-action transition probability $P(\tilde{x} \mid x, u)$ on
$\mathcal{S} \times (\mathcal{A} \cup \{\emptyset\}) \times \mathcal{S}$ (Section 3.2.3):
- under $K$ at `icu i`, the patient transitions to `icu j` with probability $P(j \mid i, K)$ and
  cannot transition to $SD$ or $UD$;
- under $D$ at `icu i`, the patient transitions to $SD$ with probability $P(SD \mid i, D)$ and to
  $UD$ with probability $P(UD \mid i, D)$;
- at the absorbing states $SD$ and $UD$ (or under action $\emptyset$), the state remains fixed with
  probability $1$. -/
def DischargeMDPModel.transitionProb (x : DischargeState H) (u : DischargeAction)
    (x' : DischargeState H) : ℝ :=
  match x, u, x' with
  | .icu i, .keep, .icu j => M.keepProb i j
  | .icu _, .keep, .sd => 0
  | .icu _, .keep, .ud => 0
  | .icu _, .discharge, .icu _ => 0
  | .icu i, .discharge, .sd => M.sdProb i
  | .icu i, .discharge, .ud => M.udProb i
  | .icu i, .none, x' => if x' = .icu i then 1 else 0
  | .sd, _, x' => if x' = .sd then 1 else 0
  | .ud, _, x' => if x' = .ud then 1 else 0

/-- Under action $K$, the transition probability from `icu i` to `icu j` is `M.keepProb i j`. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_keep_icu (i j : Fin H) :
    M.transitionProb (.icu i) .keep (.icu j) = M.keepProb i j := rfl

/-- Under action $K$, a patient cannot transition to $SD$: $P(SD \mid x, K) = 0$ (Section 3.2.3). -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_keep_sd (i : Fin H) :
    M.transitionProb (.icu i) .keep .sd = 0 := rfl

/-- Under action $K$, a patient cannot transition to $UD$: $P(UD \mid x, K) = 0$ (Section 3.2.3). -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_keep_ud (i : Fin H) :
    M.transitionProb (.icu i) .keep .ud = 0 := rfl

/-- Under action $D$, a patient leaves the ICU health states: $P(\mathrm{icu}(j) \mid x, D) = 0$. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_discharge_icu (i j : Fin H) :
    M.transitionProb (.icu i) .discharge (.icu j) = 0 := rfl

/-- Under action $D$, the transition probability from `icu i` to $SD$ is `M.sdProb i`. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_discharge_sd (i : Fin H) :
    M.transitionProb (.icu i) .discharge .sd = M.sdProb i := rfl

/-- Under action $D$, the transition probability from `icu i` to $UD$ is `M.udProb i`. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_icu_discharge_ud (i : Fin H) :
    M.transitionProb (.icu i) .discharge .ud = M.udProb i := rfl

/-- At absorbing state $SD$, $P(\tilde{x} \mid SD, u) = \mathbf{1}_{\{\tilde{x} = SD\}}$. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_sd (u : DischargeAction) (x' : DischargeState H) :
    M.transitionProb .sd u x' = if x' = .sd then 1 else 0 := rfl

/-- At absorbing state $UD$, $P(\tilde{x} \mid UD, u) = \mathbf{1}_{\{\tilde{x} = UD\}}$. -/
@[simp, grind =]
lemma DischargeMDPModel.transitionProb_ud (u : DischargeAction) (x' : DischargeState H) :
    M.transitionProb .ud u x' = if x' = .ud then 1 else 0 := rfl

/-- Nonnegativity of all transition probabilities $P(\tilde{x} \mid x, u) \ge 0$. -/
theorem DischargeMDPModel.transitionProb_nonneg (x : DischargeState H) (u : DischargeAction)
    (x' : DischargeState H) :
    0 ≤ M.transitionProb x u x' := by
  cases x with
  | icu i =>
    cases u with
    | keep =>
      cases x' with
      | icu j => exact M.keepProb_nonneg i j
      | sd => exact le_rfl
      | ud => exact le_rfl
    | discharge =>
      cases x' with
      | icu j => exact le_rfl
      | sd => exact M.sdProb_nonneg i
      | ud => exact M.udProb_nonneg i
    | none =>
      dsimp only [DischargeMDPModel.transitionProb]
      split_ifs <;> norm_num
  | sd =>
    dsimp only [DischargeMDPModel.transitionProb]
    split_ifs <;> norm_num
  | ud =>
    dsimp only [DischargeMDPModel.transitionProb]
    split_ifs <;> norm_num

/-- Unit row-sum identity $\sum_{\tilde{x} \in \mathcal{S}} P(\tilde{x} \mid x, u) = 1$ for every
state $x \in \mathcal{S}$ and action $u$. -/
theorem DischargeMDPModel.sum_transitionProb_eq_one (x : DischargeState H) (u : DischargeAction) :
    ∑ x' : DischargeState H, M.transitionProb x u x' = 1 := by
  rw [sum_dischargeState]
  cases x with
  | icu i =>
    cases u with
    | keep =>
      simp [M.keepProb_sum_one i]
    | discharge =>
      simp [M.sdProb_add_udProb i]
    | none =>
      simp [DischargeMDPModel.transitionProb]
  | sd =>
    simp
  | ud =>
    simp

/-- Absorbing characterization at $SD$ and $UD$ (Section 3.2.3): when $0 < P(UD \mid i, D) < 1$
for all $i \in \{1, \dots, H\}$, for any absorbing outcome $\tilde{x} \in \{SD, UD\}$, state
$x \in \mathcal{S}$, and admissible action $u \in \mathcal{U}(x)$,
$P(\tilde{x} \mid x, u) = 1$ holds if and only if $x = \tilde{x}$ and $u = \emptyset$. -/
theorem DischargeMDPModel.transitionProb_absorbing_eq_one_iff
    (hpos : ∀ i : Fin H, 0 < M.udProb i) (hlt : ∀ i : Fin H, M.udProb i < 1)
    {x x' : DischargeState H} (hx' : x'.IsAbsorbing) {u : DischargeAction}
    (hu : u ∈ admissibleActions x) :
    M.transitionProb x u x' = 1 ↔ x = x' ∧ u = .none := by
  rcases hx' with rfl | rfl
  · cases x with
    | icu i =>
      rw [mem_admissibleActions_icu_iff] at hu
      rcases hu with rfl | rfl
      · simp
      · simp only [transitionProb_icu_discharge_sd, sdProb_def, reduceCtorEq, false_and, iff_false]
        linarith [hpos i]
    | sd =>
      simp only [admissibleActions_sd, Finset.mem_singleton] at hu
      simp [hu]
    | ud =>
      simp only [admissibleActions_ud, Finset.mem_singleton] at hu
      simp [hu]
  · cases x with
    | icu i =>
      rw [mem_admissibleActions_icu_iff] at hu
      rcases hu with rfl | rfl
      · simp
      · simp only [transitionProb_icu_discharge_ud, reduceCtorEq, false_and, iff_false]
        exact (hlt i).ne
    | sd =>
      simp only [admissibleActions_sd, Finset.mem_singleton] at hu
      simp [hu]
    | ud =>
      simp only [admissibleActions_ud, Finset.mem_singleton] at hu
      simp [hu]

/-- Canonical `IcuAction`-indexed transition kernel on `DischargeState H` connecting `M` directly
to `PaperLib.Probability.Control.BellmanDuality`: at any ICU state `icu i`, action `a`
transitions according to `M.transitionProb (.icu i) a.toDischargeAction`, while at the absorbing
states `sd` and `ud`, both actions self-loop with probability $1$ (corresponding to the unique
admissible action $\emptyset$). -/
def DischargeMDPModel.icuTransitionKernel (x : DischargeState H) (a : IcuAction)
    (x' : DischargeState H) : ℝ :=
  match x with
  | .icu i => M.transitionProb (.icu i) a.toDischargeAction x'
  | .sd => if x' = .sd then 1 else 0
  | .ud => if x' = .ud then 1 else 0

/-- At an ICU state `icu i`, `icuTransitionKernel` evaluates `transitionProb` at
`a.toDischargeAction`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuTransitionKernel_icu (i : Fin H) (a : IcuAction)
    (x' : DischargeState H) :
    M.icuTransitionKernel (.icu i) a x' = M.transitionProb (.icu i) a.toDischargeAction x' := rfl

/-- At absorbing state `sd`, `icuTransitionKernel` is the Kronecker delta at `sd`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuTransitionKernel_sd (a : IcuAction) (x' : DischargeState H) :
    M.icuTransitionKernel .sd a x' = if x' = .sd then 1 else 0 := rfl

/-- At absorbing state `ud`, `icuTransitionKernel` is the Kronecker delta at `ud`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuTransitionKernel_ud (a : IcuAction) (x' : DischargeState H) :
    M.icuTransitionKernel .ud a x' = if x' = .ud then 1 else 0 := rfl

/-- For any state $x \in \mathcal{S}$ and action $a \in \{K, D\}$, `icuTransitionKernel` agrees
with `transitionProb x a.toDischargeAction`. -/
lemma DischargeMDPModel.icuTransitionKernel_eq_transitionProb (x : DischargeState H)
    (a : IcuAction) (x' : DischargeState H) :
    M.icuTransitionKernel x a x' = M.transitionProb x a.toDischargeAction x' := by
  cases x <;> rfl

/-- `M.icuTransitionKernel` is a valid row-stochastic `ProbabilityTheory.IsMDPTransitionKernel` on
`DischargeState H`. -/
theorem DischargeMDPModel.isMDPTransitionKernel_icuTransitionKernel :
    ProbabilityTheory.IsMDPTransitionKernel M.icuTransitionKernel := by
  rw [ProbabilityTheory.isMDPTransitionKernel_iff]
  intro a
  refine ⟨fun x x' ↦ ?_, fun x ↦ ?_⟩
  · rw [M.icuTransitionKernel_eq_transitionProb]
    exact M.transitionProb_nonneg x a.toDischargeAction x'
  · simp_rw [M.icuTransitionKernel_eq_transitionProb]
    exact M.sum_transitionProb_eq_one x a.toDischargeAction

/-- Immediate stage cost $g(x, u)$ (Section 3.2.4):
- at `icu i` under `.keep`: `M.keepCost i` ($g(x, K)$);
- at `icu i` under `.discharge`: `M.dischargeCost i` ($g(x, D)$);
- at `sd`: `M.sdCost` ($g(SD)$);
- at `ud`: `M.udCost` ($g(UD)$). -/
def DischargeMDPModel.stageCost (x : DischargeState H) (u : DischargeAction) : ℝ :=
  match x, u with
  | .icu i, .keep => M.keepCost i
  | .icu i, .discharge => M.dischargeCost i
  | .icu i, .none => M.keepCost i
  | .sd, _ => M.sdCost
  | .ud, _ => M.udCost

/-- At `icu i` under `.keep`, `stageCost` equals `M.keepCost i`. -/
@[simp, grind =]
lemma DischargeMDPModel.stageCost_icu_keep (i : Fin H) :
    M.stageCost (.icu i) .keep = M.keepCost i := rfl

/-- At `icu i` under `.discharge`, `stageCost` equals `M.dischargeCost i`. -/
@[simp, grind =]
lemma DischargeMDPModel.stageCost_icu_discharge (i : Fin H) :
    M.stageCost (.icu i) .discharge = M.dischargeCost i := rfl

/-- At absorbing state `sd`, `stageCost` equals `M.sdCost` ($g(SD)$). -/
@[simp, grind =]
lemma DischargeMDPModel.stageCost_sd (u : DischargeAction) :
    M.stageCost .sd u = M.sdCost := rfl

/-- At absorbing state `ud`, `stageCost` equals `M.udCost` ($g(UD)$). -/
@[simp, grind =]
lemma DischargeMDPModel.stageCost_ud (u : DischargeAction) :
    M.stageCost .ud u = M.udCost := rfl

/-- Canonical `IcuAction`-indexed stage cost on `DischargeState H` connecting `M` to
`PaperLib.Probability.Control.BellmanDuality`. -/
def DischargeMDPModel.icuStageCost (x : DischargeState H) (a : IcuAction) : ℝ :=
  M.stageCost x a.toDischargeAction

/-- Definitional formula for `DischargeMDPModel.icuStageCost`. -/
lemma DischargeMDPModel.icuStageCost_def (x : DischargeState H) (a : IcuAction) :
    M.icuStageCost x a = M.stageCost x a.toDischargeAction := rfl

/-- At `icu i` under `.keep`, `icuStageCost` equals `M.keepCost i`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuStageCost_icu_keep (i : Fin H) :
    M.icuStageCost (.icu i) .keep = M.keepCost i := rfl

/-- At `icu i` under `.discharge`, `icuStageCost` equals `M.dischargeCost i`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuStageCost_icu_discharge (i : Fin H) :
    M.icuStageCost (.icu i) .discharge = M.dischargeCost i := rfl

/-- At `sd`, `icuStageCost` equals `M.sdCost`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuStageCost_sd (a : IcuAction) :
    M.icuStageCost .sd a = M.sdCost := rfl

/-- At `ud`, `icuStageCost` equals `M.udCost`. -/
@[simp, grind =]
lemma DischargeMDPModel.icuStageCost_ud (a : IcuAction) :
    M.icuStageCost .ud a = M.udCost := rfl

/-- **Assumption 2** holds automatically for every `DischargeMDPModel H`
because $\mathcal{S}$ and $\mathcal{A}$ are finite and $\alpha \in (0, 1)$: there exists a scalar
$B > 0$ such that $|g(x, u)| < B$ for all $(x, u) \in \mathcal{S} \times (\mathcal{A} \cup
\{\emptyset\})$, and $0 < \alpha < 1$. -/
theorem DischargeMDPModel.exists_stageCost_bound :
    ∃ B : ℝ, 0 < B ∧ (∀ x : DischargeState H, ∀ u : DischargeAction, |M.stageCost x u| < B) ∧
      0 < M.discount ∧ M.discount < 1 := by
  let S_costs : Finset ℝ :=
    Finset.univ.image (fun p : DischargeState H × DischargeAction ↦ |M.stageCost p.1 p.2|)
  have hsd_mem : |M.stageCost .sd .none| ∈ S_costs :=
    Finset.mem_image.mpr ⟨(.sd, .none), Finset.mem_univ _, rfl⟩
  have hne : S_costs.Nonempty := ⟨|M.stageCost .sd .none|, hsd_mem⟩
  let B : ℝ := S_costs.sup' hne id + 1
  have hB_pos : 0 < B := by
    have hle : |M.stageCost .sd .none| ≤ S_costs.sup' hne id := Finset.le_sup' id hsd_mem
    linarith [abs_nonneg (M.stageCost .sd .none)]
  refine ⟨B, hB_pos, fun x u ↦ ?_, M.discount_pos, M.discount_lt_one⟩
  have hmem : |M.stageCost x u| ∈ S_costs :=
    Finset.mem_image.mpr ⟨(x, u), Finset.mem_univ _, rfl⟩
  have hle : |M.stageCost x u| ≤ S_costs.sup' hne id := Finset.le_sup' id hmem
  linarith

end DischargeMDPModel

/-! ### 4. Empirical Transition Estimation, Mortality Hedging, and First-Exit Distribution -/

section EmpiricalTransitions

/-- Empirical transition probability estimator $\hat{P}(j \mid i, K) = N(i \xrightarrow{K} j) /
\sum_{k=1}^H N(i \xrightarrow{K} k)$ counting observed 12-hour transitions from cluster $i$ to
cluster $j$ among non-discharged observations (Section 4.2). -/
noncomputable def empiricalKeepProb {H : ℕ} (counts : Fin H → Fin H → ℝ) (i j : Fin H) : ℝ :=
  counts i j / ∑ k : Fin H, counts i k

/-- Definitional formula for `empiricalKeepProb`. -/
lemma empiricalKeepProb_def {H : ℕ} (counts : Fin H → Fin H → ℝ) (i j : Fin H) :
    empiricalKeepProb counts i j = counts i j / ∑ k : Fin H, counts i k := rfl

/-- Nonnegativity of `empiricalKeepProb` when transition counts are nonnegative. -/
theorem empiricalKeepProb_nonneg {H : ℕ} {counts : Fin H → Fin H → ℝ}
    (hcounts : ∀ i j : Fin H, 0 ≤ counts i j) (i j : Fin H) :
    0 ≤ empiricalKeepProb counts i j :=
  div_nonneg (hcounts i j) (Finset.sum_nonneg fun k _ ↦ hcounts i k)

/-- Row-stochasticity $\sum_{j=1}^H \hat{P}(j \mid i, K) = 1$ when state $i$ has a positive number
of non-discharged observations $\sum_{k=1}^H N(i \xrightarrow{K} k) > 0$. -/
theorem sum_empiricalKeepProb_eq_one {H : ℕ} {counts : Fin H → Fin H → ℝ} {i : Fin H}
    (hrow : 0 < ∑ k : Fin H, counts i k) :
    ∑ j : Fin H, empiricalKeepProb counts i j = 1 := by
  simp only [empiricalKeepProb_def, ← Finset.sum_div]
  exact div_self hrow.ne'

/-- Unhedged empirical unsuccessful-discharge probability estimator
$\hat{P}_{\mathrm{unhedged}}(UD \mid x, D) = (N_{\mathrm{RA}}(x) + N_{\mathrm{OHD}}(x)) / N_D(x)$
counting only $T$-day readmissions and $T$-day out-of-hospital deaths among $N_D(x)$ discharges. -/
noncomputable def unhedgedUDProb (readm outDeath totalDisch : ℝ) : ℝ :=
  (readm + outDeath) / totalDisch

/-- Definitional formula for `unhedgedUDProb`. -/
lemma unhedgedUDProb_def (readm outDeath totalDisch : ℝ) :
    unhedgedUDProb readm outDeath totalDisch = (readm + outDeath) / totalDisch := rfl

/-- Mortality-hedged empirical unsuccessful-discharge probability estimator
$\hat{P}(UD \mid x, D) = (N_{\mathrm{RA}}(x) + N_{\mathrm{OHD}}(x) + N_{\mathrm{IHD}}(x)) /
(N_D(x) + N_{\mathrm{IHD}}(x))$ incorporating in-hospital deaths $N_{\mathrm{IHD}}(x)$ with last
observed health state $x$ (Section 4.2). -/
noncomputable def empiricalUDProb (readm outDeath inDeath totalDisch : ℝ) : ℝ :=
  (readm + outDeath + inDeath) / (totalDisch + inDeath)

/-- Definitional formula for `empiricalUDProb`. -/
lemma empiricalUDProb_def (readm outDeath inDeath totalDisch : ℝ) :
    empiricalUDProb readm outDeath inDeath totalDisch =
      (readm + outDeath + inDeath) / (totalDisch + inDeath) := rfl

/-- Empirical successful-discharge probability estimator $\hat{P}(SD \mid x, D) =
1 - \hat{P}(UD \mid x, D)$ (Section 4.2). -/
noncomputable def empiricalSDProb (readm outDeath inDeath totalDisch : ℝ) : ℝ :=
  1 - empiricalUDProb readm outDeath inDeath totalDisch

/-- Definitional formula for `empiricalSDProb`. -/
lemma empiricalSDProb_def (readm outDeath inDeath totalDisch : ℝ) :
    empiricalSDProb readm outDeath inDeath totalDisch =
      1 - empiricalUDProb readm outDeath inDeath totalDisch := rfl

/-- When $N_{\mathrm{IHD}}(x) = 0$, `empiricalUDProb` reduces to `unhedgedUDProb`. -/
@[simp, grind =]
lemma empiricalUDProb_zero_inDeath (readm outDeath totalDisch : ℝ) :
    empiricalUDProb readm outDeath 0 totalDisch = unhedgedUDProb readm outDeath totalDisch := by
  simp [empiricalUDProb_def, unhedgedUDProb_def]

/-- Nonnegativity $\hat{P}(UD \mid x, D) \ge 0$ for nonnegative event counts. -/
theorem empiricalUDProb_nonneg {readm outDeath inDeath totalDisch : ℝ}
    (hreadm : 0 ≤ readm) (hout : 0 ≤ outDeath) (hin : 0 ≤ inDeath) (htot : 0 ≤ totalDisch) :
    0 ≤ empiricalUDProb readm outDeath inDeath totalDisch := by
  rw [empiricalUDProb_def]
  positivity

/-- Upper bound $\hat{P}(UD \mid x, D) \le 1$ when $N_{\mathrm{RA}} + N_{\mathrm{OHD}} \le N_D$ and
$N_D + N_{\mathrm{IHD}} > 0$. -/
theorem empiricalUDProb_le_one {readm outDeath inDeath totalDisch : ℝ}
    (hle : readm + outDeath ≤ totalDisch) (hpos : 0 < totalDisch + inDeath) :
    empiricalUDProb readm outDeath inDeath totalDisch ≤ 1 := by
  rw [empiricalUDProb_def, div_le_one hpos]
  linarith

/-- Nonnegativity $\hat{P}(SD \mid x, D) \ge 0$ when $N_{\mathrm{RA}} + N_{\mathrm{OHD}} \le N_D$
and $N_D + N_{\mathrm{IHD}} > 0$. -/
theorem empiricalSDProb_nonneg {readm outDeath inDeath totalDisch : ℝ}
    (hle : readm + outDeath ≤ totalDisch) (hpos : 0 < totalDisch + inDeath) :
    0 ≤ empiricalSDProb readm outDeath inDeath totalDisch :=
  sub_nonneg.mpr (empiricalUDProb_le_one hle hpos)

/-- Complementary empirical outcome probabilities sum to $1$:
$\hat{P}(SD \mid x, D) + \hat{P}(UD \mid x, D) = 1$. -/
@[simp, grind =]
lemma empiricalSDProb_add_empiricalUDProb (readm outDeath inDeath totalDisch : ℝ) :
    empiricalSDProb readm outDeath inDeath totalDisch +
      empiricalUDProb readm outDeath inDeath totalDisch = 1 :=
  sub_add_cancel 1 _

/-- **In-hospital mortality hedging inequality** (Section 4.2): adding in-hospital deaths
$N_{\mathrm{IHD}}(x) \ge 0$ to both the numerator and denominator of the unsuccessful discharge rate
weakly increases $\hat{P}(UD \mid x, D)$ relative to the unhedged estimator, guarding against
prematurely discharging patients from clusters with low observed readmission counts but high
in-hospital mortality. -/
theorem unhedgedUDProb_le_empiricalUDProb {readm outDeath inDeath totalDisch : ℝ}
    (hle : readm + outDeath ≤ totalDisch) (htot : 0 < totalDisch) (hin : 0 ≤ inDeath) :
    unhedgedUDProb readm outDeath totalDisch ≤
      empiricalUDProb readm outDeath inDeath totalDisch := by
  have hdenom : 0 < totalDisch + inDeath := by linarith
  rw [unhedgedUDProb_def, empiricalUDProb_def, div_le_div_iff₀ htot hdenom]
  nlinarith

/-- **Strict mortality hedging inequality** (Section 4.2): whenever a cluster has at least one
successful discharge ($N_{\mathrm{RA}} + N_{\mathrm{OHD}} < N_D$) and at least one in-hospital death
($N_{\mathrm{IHD}} > 0$), the hedged estimator is strictly larger than the unhedged estimator. -/
theorem unhedgedUDProb_lt_empiricalUDProb {readm outDeath inDeath totalDisch : ℝ}
    (hlt : readm + outDeath < totalDisch) (htot : 0 < totalDisch) (hin : 0 < inDeath) :
    unhedgedUDProb readm outDeath totalDisch <
      empiricalUDProb readm outDeath inDeath totalDisch := by
  have hdenom : 0 < totalDisch + inDeath := by linarith
  rw [unhedgedUDProb_def, empiricalUDProb_def, div_lt_div_iff₀ htot hdenom]
  nlinarith

/-- Construction of a complete `DischargeMDPModel H` from empirical transition count matrices and
outcome counts (Section 4.2). -/
noncomputable def DischargeMDPModel.ofEmpiricalCounts {H : ℕ}
    (keepCounts : Fin H → Fin H → ℝ)
    (hkeep_nonneg : ∀ i j : Fin H, 0 ≤ keepCounts i j)
    (hkeep_pos : ∀ i : Fin H, 0 < ∑ k : Fin H, keepCounts i k)
    (readm outDeath inDeath totalDisch : Fin H → ℝ)
    (hreadm : ∀ i : Fin H, 0 ≤ readm i)
    (hout : ∀ i : Fin H, 0 ≤ outDeath i)
    (hin : ∀ i : Fin H, 0 ≤ inDeath i)
    (htot : ∀ i : Fin H, 0 ≤ totalDisch i)
    (hle : ∀ i : Fin H, readm i + outDeath i ≤ totalDisch i)
    (hpos : ∀ i : Fin H, 0 < totalDisch i + inDeath i)
    (keepCost dischargeCost : Fin H → ℝ) (sdCost udCost discount : ℝ)
    (hdisc_pos : 0 < discount) (hdisc_lt : discount < 1) :
    DischargeMDPModel H where
  keepProb := empiricalKeepProb keepCounts
  keepProb_nonneg := empiricalKeepProb_nonneg hkeep_nonneg
  keepProb_sum_one i := sum_empiricalKeepProb_eq_one (hkeep_pos i)
  udProb i := empiricalUDProb (readm i) (outDeath i) (inDeath i) (totalDisch i)
  udProb_nonneg i := empiricalUDProb_nonneg (hreadm i) (hout i) (hin i) (htot i)
  udProb_le_one i := empiricalUDProb_le_one (hle i) (hpos i)
  keepCost := keepCost
  dischargeCost := dischargeCost
  sdCost := sdCost
  udCost := udCost
  discount := discount
  discount_pos := hdisc_pos
  discount_lt_one := hdisc_lt

/-- First-exit residence-time probability $(1 - P(i \mid i, K))\,P(i \mid i, K)^t$ of remaining in
ICU health state $i$ for $t \in \mathbb{N}$ consecutive 12-hour steps before transitioning to a
different health state $\tilde{x} \ne i$ under action $K$ (Section 4.2, Figure S3). -/
def DischargeMDPModel.firstExitProb {H : ℕ} (M : DischargeMDPModel H) (i : Fin H) (t : ℕ) : ℝ :=
  (1 - M.keepProb i i) * (M.keepProb i i) ^ t

/-- Definitional formula for `DischargeMDPModel.firstExitProb`. -/
lemma DischargeMDPModel.firstExitProb_def {H : ℕ} (M : DischargeMDPModel H) (i : Fin H) (t : ℕ) :
    M.firstExitProb i t = (1 - M.keepProb i i) * (M.keepProb i i) ^ t := rfl

/-- Every transition probability satisfies $P(j \mid i, K) \le 1$. -/
lemma DischargeMDPModel.keepProb_le_one {H : ℕ} (M : DischargeMDPModel H) (i j : Fin H) :
    M.keepProb i j ≤ 1 := by
  rw [← M.keepProb_sum_one i]
  exact Finset.single_le_sum (fun k _ ↦ M.keepProb_nonneg i k) (Finset.mem_univ j)

/-- Nonnegativity of `firstExitProb`. -/
theorem DischargeMDPModel.firstExitProb_nonneg {H : ℕ} (M : DischargeMDPModel H) (i : Fin H)
    (t : ℕ) :
    0 ≤ M.firstExitProb i t :=
  mul_nonneg (sub_nonneg.mpr (M.keepProb_le_one i i)) (pow_nonneg (M.keepProb_nonneg i i) t)

/-- Whenever $P(i \mid i, K) < 1$, the first-exit residence-time probabilities sum to $1$ over
$t \in \mathbb{N}$: $\sum_{t=0}^\infty (1 - P(i \mid i, K))\,P(i \mid i, K)^t = 1$. -/
theorem DischargeMDPModel.hasSum_firstExitProb {H : ℕ} (M : DischargeMDPModel H) (i : Fin H)
    (hlt : M.keepProb i i < 1) :
    HasSum (M.firstExitProb i) 1 := by
  have hgeom := hasSum_geometric_of_lt_one (M.keepProb_nonneg i i) hlt
  have hmul := hgeom.mul_left (1 - M.keepProb i i)
  have hne : 1 - M.keepProb i i ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [mul_inv_cancel₀ hne] at hmul
  exact hmul

/-- Exponential-decay representation $\mathrm{firstExitProb}(M, i, t) =
(1 - p)\,\exp(-\lambda t)$ with decay rate $\lambda = -\log P(i \mid i, K) > 0$ when
$0 < P(i \mid i, K) < 1$ (Section 4.2 and Figure S3 caption $f(x) = \gamma e^{-\lambda x}$). -/
theorem DischargeMDPModel.firstExitProb_eq_mul_exp {H : ℕ} (M : DischargeMDPModel H) (i : Fin H)
    (hpos : 0 < M.keepProb i i) (t : ℕ) :
    M.firstExitProb i t =
      (1 - M.keepProb i i) * Real.exp (-((-Real.log (M.keepProb i i)) * (t : ℝ))) := by
  rw [firstExitProb_def, neg_mul, neg_neg, ← Real.rpow_def_of_pos hpos, Real.rpow_natCast]

end EmpiricalTransitions

end Papers.arxiv_2112_09315
