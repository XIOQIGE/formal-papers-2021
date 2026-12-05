module

public import PaperLib.Topology.FixedPoint.InwardSet
public import PaperLib.Topology.FixedPoint.Nadler

/-!
# Contractions and Multivalued Fixed-Point Theorems

This module formalizes the contraction theory of single-valued and multivalued mappings from the
introduction and Section 1 ("Contractions") of Lech Pasicki's preprint *Contractions, inwardness,
tool theorems* (`arXiv:2104.12393v1`).

Specifically, we develop (inside `namespace Papers.arxiv_2104_12393`):
- Hausdorff-Lipschitz (`IsHausdorffLipschitzMap`), $\alpha$-contractive
  (`IsAlphaContractionMap`), and Hausdorff-nonexpansive (`IsHausdorffNonexpansiveMap`)
  correspondences with finite extended Hausdorff distance, continuity, and point-to-set distance
  estimates;
- the introductory Banach and Nadler fixed-point theorems (`exists_fixedPt_banach`,
  `exists_fixedPt_nadler`) for unrestricted $\alpha < 1$;
- Pasicki's generalized contractive step conditions (`IsAlphaEpsStep`,
  `IsAlphaStepMap`, `IsNearestAlphaStep`, `IsZeroSeqClosedDist`,
  `IsDistShrinkStep`) together with all motivating bridges from Hausdorff-Lipschitz,
  $\alpha$-step, lower semicontinuous distance, and closed-graph correspondences;
- the orbit Cauchy-sequence lemmas, lower semicontinuity of point-to-set distances under upper
  semicontinuity or Hausdorff continuity, and the generalized Nadler-type fixed-point theorems;
- an explicit counterexample showing the necessity of $\alpha \neq 0$ or closed values for
  `IsAlphaEpsStep` Cauchy-orbit existence, and a non-degenerate witness on $[0, 1]$
  satisfying the Section 1 hypotheses while failing Hausdorff continuity and Nadler's contraction
  condition for every constant.

## Main declarations

- `IsHausdorffLipschitzMap`, `IsAlphaContractionMap`,
  `IsHausdorffNonexpansiveMap`: multivalued Hausdorff-Lipschitz, contraction, and
  nonexpansive predicates and their continuity and point-to-set distance estimates.
- `exists_fixedPt_banach`, `exists_fixedPt_nadler`: Banach and Nadler fixed-point
  theorems for arbitrary $\alpha < 1$.
- `IsAlphaEpsStep`, `IsAlphaStepMap`, `IsNearestAlphaStep`,
  `IsZeroSeqClosedDist`, `IsDistShrinkStep`, `IsAlphaStepMap.isAlphaEpsStep_zero`: generalized
  multivalued step and closed-distance conditions and their bridges.
- `exists_cauchySeq_orbit_of_isAlphaEpsStep`,
  `exists_cauchySeq_orbit_of_isAlphaEpsStep_of_isClosed`,
  `lemma11CounterexampleMap`, `lemma11_literal_counterexample`,
  `exists_cauchySeq_orbit_of_isNearestAlphaStep`,
  `lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous`: Cauchy-orbit and
  lower-semicontinuity lemmas.
- `exists_fixedPt_of_isAlphaEpsStep`, `exists_fixedPt_of_isNearestAlphaStep`,
  `exists_tendsto_infDist_zero_of_isDistShrinkStep`,
  `exists_approx_seq_of_tendsto_infDist_zero`,
  `exists_fixedPt_of_isDistShrinkStep_of_isCompact_closure`: Section 1 fixed-point theorems.
- `jumpShrinkMap`, `isAlphaStepMap_jumpShrinkMap`: non-degenerate witness on $[0, 1]$ separating
  the Section 1 theorems from Nadler's theorem.

## Source correspondence

- Source: `main.tex` (`arXiv:2104.12393v1`, CC0 1.0).
- ``: `exists_fixedPt_banach`.
- ``: `exists_fixedPt_nadler`, `IsHausdorffLipschitzMap`,
  `IsAlphaContractionMap`, `IsHausdorffNonexpansiveMap`.
- `\eqref{co3}`: `IsAlphaEpsStep`, `IsHausdorffLipschitzMap.isAlphaEpsStep`,
  `IsAlphaStepMap.isAlphaEpsStep`, `IsAlphaStepMap.isAlphaEpsStep_zero`,
  `IsNearestAlphaStep.isAlphaEpsStep_zero`.
- `\eqref{co4}`: `IsAlphaStepMap`, `isAlphaStepMap_jumpShrinkMap`.
- `\eqref{co5}`: `IsNearestAlphaStep`, `IsNearestAlphaStep.isDistShrinkStep`.
- `\eqref{co6}`: `IsZeroSeqClosedDist`, `isZeroSeqClosedDist_of_lowerSemicontinuous`,
  `isClosed_values_and_isZeroSeqClosedDist_of_isClosed_graph`.
- `\eqref{co7}`: `IsDistShrinkStep`.
- ``: `exists_cauchySeq_orbit_and_tendsto_infDist_zero_of_isAlphaEpsStep`,
  `exists_cauchySeq_orbit_of_isAlphaEpsStep`,
  `exists_cauchySeq_orbit_of_isAlphaEpsStep_of_isClosed`,
  `lemma11CounterexampleMap`, `lemma11CounterexampleMap_nonempty`,
  `isBounded_lemma11CounterexampleMap`, `isAlphaEpsStep_lemma11CounterexampleMap`,
  `not_exists_cauchySeq_orbit_lemma11CounterexampleMap`, `lemma11_literal_counterexample`.
- ``: `exists_cauchySeq_orbit_of_isNearestAlphaStep`.
- ``: `lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous`.
- ``: `exists_fixedPt_of_isAlphaEpsStep`.
- ``: `exists_fixedPt_of_isNearestAlphaStep`.
- ``: `exists_tendsto_infDist_zero_of_isDistShrinkStep`,
  `exists_approx_seq_of_tendsto_infDist_zero`.
- ``: `exists_fixedPt_of_isDistShrinkStep_of_isCompact_closure` (omits `CompleteSpace X`
  from `main.tex:291` as a genuine generalization, since compactness of `closure (⋃ x, F x)`
  already suffices).

## Formalization Notes

- Lemma 1.1 (``, `arXiv:2104.12393v1`) states that if $(X, d)$ is a metric space and
  $F : X \to 2^X$ satisfies `\eqref{co3}` with $\alpha + \varepsilon < 1$, then there exists a
  Cauchy sequence $(x_n)_{n \in \mathbb{N}}$ with $x_{n+1} \in F(x_n)$, while its proof opens with
  "It is sufficient to consider $\alpha > 0$". At $\alpha = 0$ without closed values, the statement
  does not hold: `lemma11CounterexampleMap` on $\mathbb{R}$ has nonempty bounded values and
  satisfies `IsAlphaEpsStep 0 (1 / 2)` ($\alpha + \varepsilon = 1/2 < 1$), yet admits no
  Cauchy orbit (`not_exists_cauchySeq_orbit_lemma11CounterexampleMap`). The sharp repaired
  statements are `exists_cauchySeq_orbit_of_isAlphaEpsStep` (assuming $\alpha \neq 0$) and
  `exists_cauchySeq_orbit_of_isAlphaEpsStep_of_isClosed` (assuming closed nonempty values).
  Theorem 1.4 (``) assumes closed values and therefore holds for all
  $\alpha, \varepsilon$ with $\alpha + \varepsilon < 1$, including $\alpha \le 0$.
-/

@[expose] public section

namespace Papers.arxiv_2104_12393

open Filter Metric PaperLib.Metric PaperLib.Topology Set Topology
open scoped NNReal Topology

/-! ### Hausdorff-Lipschitz, Contraction, and Nonexpansive Correspondences -/

section HausdorffLipschitz

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A multivalued mapping $F : X \to \mathcal{P}(Y)$ between pseudometric spaces is
*Hausdorff-Lipschitz* with constant $\alpha$ (`IsHausdorffLipschitzMap`) if every value
$F(x)$ is nonempty, every pair of values has finite extended Hausdorff distance, and
$d_H(F(y), F(x)) \le \alpha \, d(y, x)$ for all $x, y \in X$. -/
def IsHausdorffLipschitzMap (α : ℝ) (F : X → Set Y) : Prop :=
  (∀ x, (F x).Nonempty) ∧
    ∀ x y : X, hausdorffEDist (F y) (F x) ≠ ⊤ ∧ hausdorffDist (F y) (F x) ≤ α * dist y x

/-- Definitional unfolding of `IsHausdorffLipschitzMap`. -/
lemma isHausdorffLipschitzMap_def (α : ℝ) (F : X → Set Y) :
    IsHausdorffLipschitzMap α F =
      ((∀ x, (F x).Nonempty) ∧
        ∀ x y : X, hausdorffEDist (F y) (F x) ≠ ⊤ ∧ hausdorffDist (F y) (F x) ≤ α * dist y x) :=
  rfl

/-- Unfolding characterization of `IsHausdorffLipschitzMap`. -/
@[grind =]
lemma isHausdorffLipschitzMap_iff {α : ℝ} {F : X → Set Y} :
    IsHausdorffLipschitzMap α F ↔
      (∀ x, (F x).Nonempty) ∧
        ∀ x y : X, hausdorffEDist (F y) (F x) ≠ ⊤ ∧ hausdorffDist (F y) (F x) ≤ α * dist y x :=
  Iff.rfl

/-- Every value of a Hausdorff-Lipschitz mapping is nonempty. -/
lemma IsHausdorffLipschitzMap.nonempty {α : ℝ} {F : X → Set Y} (hF : IsHausdorffLipschitzMap α F)
    (x : X) : (F x).Nonempty :=
  hF.1 x

/-- Any two values of a Hausdorff-Lipschitz mapping have finite extended Hausdorff distance. -/
lemma IsHausdorffLipschitzMap.hausdorffEDist_ne_top {α : ℝ} {F : X → Set Y}
    (hF : IsHausdorffLipschitzMap α F) (y x : X) : hausdorffEDist (F y) (F x) ≠ ⊤ :=
  (hF.2 x y).1

/-- Hausdorff Lipschitz bound $d_H(F(y), F(x)) \le \alpha \, d(y, x)$ for a Hausdorff-Lipschitz
mapping. -/
lemma IsHausdorffLipschitzMap.hausdorffDist_le {α : ℝ} {F : X → Set Y}
    (hF : IsHausdorffLipschitzMap α F) (y x : X) : hausdorffDist (F y) (F x) ≤ α * dist y x :=
  (hF.2 x y).2

/-- Every Hausdorff-Lipschitz mapping is Hausdorff-continuous. -/
theorem IsHausdorffLipschitzMap.isHausdorffContinuous {α : ℝ} {F : X → Set Y}
    (hF : IsHausdorffLipschitzMap α F) : IsHausdorffContinuous F :=
  isHausdorffContinuous_of_hausdorffDist_le_mul fun x z ↦ hF.2 z x

/-- Point-to-set Lipschitz bound for a Hausdorff-Lipschitz mapping, requiring neither closedness
nor boundedness of the values $F(x)$ and $F(y)$. -/
theorem IsHausdorffLipschitzMap.infDist_le_infDist_add_mul {α : ℝ} {F : X → Set Y}
    (hF : IsHausdorffLipschitzMap α F) (z : Y) (x y : X) :
    infDist z (F y) ≤ infDist z (F x) + α * dist y x := by
  have hfin : hausdorffEDist (F x) (F y) ≠ ⊤ := by
    rw [hausdorffEDist_comm]
    exact hF.hausdorffEDist_ne_top y x
  calc
    infDist z (F y) ≤ infDist z (F x) + hausdorffDist (F x) (F y) :=
      Metric.infDist_le_infDist_add_hausdorffDist hfin
    _ = infDist z (F x) + hausdorffDist (F y) (F x) := by rw [hausdorffDist_comm]
    _ ≤ infDist z (F x) + α * dist y x := add_le_add le_rfl (hF.hausdorffDist_le y x)

/-- Every single-valued Lipschitz map $f : X \to Y$ with constant $\alpha$ induces a
Hausdorff-Lipschitz singleton correspondence $x \mapsto \{f(x)\}$. -/
theorem isHausdorffLipschitzMap_singleton {α : ℝ} {f : X → Y}
    (hf : ∀ x y : X, dist (f y) (f x) ≤ α * dist y x) :
    IsHausdorffLipschitzMap α (fun x ↦ ({f x} : Set Y)) := by
  refine ⟨fun x ↦ singleton_nonempty (f x), fun x y ↦ ?_⟩
  refine ⟨by simp, ?_⟩
  simpa [hausdorffDist_singleton] using hf x y

/-- A multivalued mapping $F : X \to \mathcal{P}(Y)$ is an *$\alpha$-contraction*
(`IsAlphaContractionMap`) if $\alpha < 1$ and $F$ is Hausdorff-Lipschitz with constant
$\alpha$. -/
def IsAlphaContractionMap (α : ℝ) (F : X → Set Y) : Prop :=
  α < 1 ∧ IsHausdorffLipschitzMap α F

/-- Definitional unfolding of `IsAlphaContractionMap`. -/
lemma isAlphaContractionMap_def (α : ℝ) (F : X → Set Y) :
    IsAlphaContractionMap α F = (α < 1 ∧ IsHausdorffLipschitzMap α F) :=
  rfl

/-- Unfolding characterization of `IsAlphaContractionMap`. -/
@[grind =]
lemma isAlphaContractionMap_iff {α : ℝ} {F : X → Set Y} :
    IsAlphaContractionMap α F ↔ α < 1 ∧ IsHausdorffLipschitzMap α F :=
  Iff.rfl

/-- The contraction constant of an $\alpha$-contraction satisfies $\alpha < 1$. -/
lemma IsAlphaContractionMap.lt_one {α : ℝ} {F : X → Set Y} (hF : IsAlphaContractionMap α F) :
    α < 1 :=
  hF.1

/-- Every $\alpha$-contraction is Hausdorff-Lipschitz with constant $\alpha$. -/
lemma IsAlphaContractionMap.isHausdorffLipschitzMap {α : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) : IsHausdorffLipschitzMap α F :=
  hF.2

/-- Every value of an $\alpha$-contraction is nonempty. -/
lemma IsAlphaContractionMap.nonempty {α : ℝ} {F : X → Set Y} (hF : IsAlphaContractionMap α F)
    (x : X) : (F x).Nonempty :=
  hF.isHausdorffLipschitzMap.nonempty x

/-- Any two values of an $\alpha$-contraction have finite extended Hausdorff distance. -/
lemma IsAlphaContractionMap.hausdorffEDist_ne_top {α : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) (y x : X) : hausdorffEDist (F y) (F x) ≠ ⊤ :=
  hF.isHausdorffLipschitzMap.hausdorffEDist_ne_top y x

/-- Hausdorff contraction bound for an $\alpha$-contraction. -/
lemma IsAlphaContractionMap.hausdorffDist_le {α : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) (y x : X) : hausdorffDist (F y) (F x) ≤ α * dist y x :=
  hF.isHausdorffLipschitzMap.hausdorffDist_le y x

/-- Every $\alpha$-contraction is Hausdorff-continuous. -/
theorem IsAlphaContractionMap.isHausdorffContinuous {α : ℝ} {F : X → Set Y}
    (hF : IsAlphaContractionMap α F) : IsHausdorffContinuous F :=
  hF.isHausdorffLipschitzMap.isHausdorffContinuous

/-- A multivalued mapping $F : X \to \mathcal{P}(Y)$ is *Hausdorff-nonexpansive*
(`IsHausdorffNonexpansiveMap`) if it is Hausdorff-Lipschitz with constant $1$. -/
def IsHausdorffNonexpansiveMap (F : X → Set Y) : Prop :=
  IsHausdorffLipschitzMap 1 F

/-- Definitional unfolding of `IsHausdorffNonexpansiveMap`. -/
lemma isHausdorffNonexpansiveMap_def (F : X → Set Y) :
    IsHausdorffNonexpansiveMap F = IsHausdorffLipschitzMap 1 F :=
  rfl

/-- Unfolding characterization of `IsHausdorffNonexpansiveMap`. -/
@[grind =]
lemma isHausdorffNonexpansiveMap_iff {F : X → Set Y} :
    IsHausdorffNonexpansiveMap F ↔ IsHausdorffLipschitzMap 1 F :=
  Iff.rfl

/-- Every Hausdorff-nonexpansive mapping is Hausdorff-Lipschitz with constant $1$. -/
lemma IsHausdorffNonexpansiveMap.isHausdorffLipschitzMap {F : X → Set Y}
    (hF : IsHausdorffNonexpansiveMap F) : IsHausdorffLipschitzMap 1 F :=
  hF

/-- Every value of a Hausdorff-nonexpansive mapping is nonempty. -/
lemma IsHausdorffNonexpansiveMap.nonempty {F : X → Set Y} (hF : IsHausdorffNonexpansiveMap F)
    (x : X) : (F x).Nonempty :=
  hF.isHausdorffLipschitzMap.nonempty x

/-- Any two values of a Hausdorff-nonexpansive mapping have finite extended Hausdorff distance. -/
lemma IsHausdorffNonexpansiveMap.hausdorffEDist_ne_top {F : X → Set Y}
    (hF : IsHausdorffNonexpansiveMap F) (y x : X) : hausdorffEDist (F y) (F x) ≠ ⊤ :=
  hF.isHausdorffLipschitzMap.hausdorffEDist_ne_top y x

/-- Nonexpansive Hausdorff bound $d_H(F(y), F(x)) \le d(y, x)$. -/
lemma IsHausdorffNonexpansiveMap.hausdorffDist_le {F : X → Set Y}
    (hF : IsHausdorffNonexpansiveMap F) (y x : X) : hausdorffDist (F y) (F x) ≤ dist y x := by
  simpa using hF.isHausdorffLipschitzMap.hausdorffDist_le y x

/-- Every Hausdorff-nonexpansive mapping is Hausdorff-continuous. -/
theorem IsHausdorffNonexpansiveMap.isHausdorffContinuous {F : X → Set Y}
    (hF : IsHausdorffNonexpansiveMap F) : IsHausdorffContinuous F :=
  hF.isHausdorffLipschitzMap.isHausdorffContinuous

end HausdorffLipschitz

/-- Every `Metric.IsMultivaluedContractionWith L F` is an `L`-contraction in the sense of
`IsAlphaContractionMap`. -/
theorem IsMultivaluedContractionWith.isAlphaContractionMap {X : Type*} [PseudoMetricSpace X]
    {L : ℝ} {F : X → Set X} (hF : IsMultivaluedContractionWith L F) :
    IsAlphaContractionMap L F := by
  refine ⟨hF.lt_one, hF.isClosedBoundedValued.nonempty, fun x y ↦ ?_⟩
  refine ⟨hF.isClosedBoundedValued.hausdorffEDist_ne_top y x, hF.hausdorffDist_le_mul y x⟩

/-! ### Introductory Banach and Nadler Fixed-Point Theorems -/

section IntroductoryTheorems

/-- **Banach Fixed-Point Theorem**: every self-map $f : X \to X$ on a nonempty complete metric space
satisfying $d(f(y), f(x)) \le \alpha \, d(y, x)$ for some $\alpha < 1$ (including $\alpha \le 0$)
admits a fixed point. -/
theorem exists_fixedPt_banach {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {α : ℝ} (hα : α < 1) {f : X → X} (hf : ∀ x y : X, dist (f y) (f x) ≤ α * dist y x) :
    ∃ x : X, Function.IsFixedPt f x := by
  let k : ℝ≥0 := ⟨max α 0, le_max_right α 0⟩
  have hk_lt : k < 1 := by
    change (k : ℝ) < 1
    exact max_lt hα zero_lt_one
  have hLip : LipschitzWith k f := LipschitzWith.of_dist_le_mul fun x y ↦ by
    calc
      dist (f x) (f y) ≤ α * dist x y := hf y x
      _ ≤ (k : ℝ) * dist x y := mul_le_mul_of_nonneg_right (le_max_left α 0) dist_nonneg
  have hcontr : ContractingWith k f := ⟨hk_lt, hLip⟩
  exact ⟨hcontr.fixedPoint f, hcontr.fixedPoint_isFixedPt⟩

/-- **Nadler's Fixed-Point Theorem**: every closed-bounded-valued correspondence $F : X \to 2^X$ on
a nonempty complete metric space satisfying $d_H(F(y), F(x)) \le \alpha \, d(y, x)$ for some
$\alpha < 1$ (including $\alpha \le 0$) admits a multivalued fixed point $x \in F(x)$. -/
theorem exists_fixedPt_nadler {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {α : ℝ} (hα : α < 1) {F : X → Set X} (hF : IsClosedBoundedValued F)
    (hcontr : ∀ x y : X, hausdorffDist (F y) (F x) ≤ α * dist y x) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  have hmc : IsMultivaluedContractionWith (max α 0) F := by
    refine ⟨hF, le_max_right α 0, max_lt hα zero_lt_one, fun x y ↦ ?_⟩
    calc
      hausdorffDist (F x) (F y) ≤ α * dist x y := hcontr y x
      _ ≤ max α 0 * dist x y := mul_le_mul_of_nonneg_right (le_max_left α 0) dist_nonneg
  exact hmc.exists_fixedPt

end IntroductoryTheorems

/-! ### Generalized Contractive Step Conditions and Bridges -/

section StepConditions

variable {X : Type*} [PseudoMetricSpace X]

/-- Pasicki's $(\alpha, \varepsilon)$-step condition: for every $x \in X$, there exists $y \in F(x)$
such that $d(y, F(y)) \le \alpha \, d(y, x) \le (\alpha + \varepsilon) \, d(x, F(x))$. -/
def IsAlphaEpsStep (α ε : ℝ) (F : X → Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F x, infDist y (F y) ≤ α * dist y x ∧ α * dist y x ≤ (α + ε) * infDist x (F x)

/-- Definitional unfolding of `IsAlphaEpsStep`. -/
lemma isAlphaEpsStep_def (α ε : ℝ) (F : X → Set X) :
    IsAlphaEpsStep α ε F =
      (∀ x : X, ∃ y ∈ F x,
        infDist y (F y) ≤ α * dist y x ∧ α * dist y x ≤ (α + ε) * infDist x (F x)) :=
  rfl

/-- Unfolding characterization of `IsAlphaEpsStep`. -/
@[grind =]
lemma isAlphaEpsStep_iff {α ε : ℝ} {F : X → Set X} :
    IsAlphaEpsStep α ε F ↔
      ∀ x : X, ∃ y ∈ F x,
        infDist y (F y) ≤ α * dist y x ∧ α * dist y x ≤ (α + ε) * infDist x (F x) :=
  Iff.rfl

/-- The $\alpha$-step condition: for every $x \in X$ and $y \in F(x)$, there exists $z \in F(y)$
such that $d(z, y) \le \alpha \, d(y, x)$. -/
def IsAlphaStepMap (α : ℝ) (F : X → Set X) : Prop :=
  ∀ x : X, ∀ y ∈ F x, ∃ z ∈ F y, dist z y ≤ α * dist y x

/-- Definitional unfolding of `IsAlphaStepMap`. -/
lemma isAlphaStepMap_def (α : ℝ) (F : X → Set X) :
    IsAlphaStepMap α F = (∀ x : X, ∀ y ∈ F x, ∃ z ∈ F y, dist z y ≤ α * dist y x) :=
  rfl

/-- Unfolding characterization of `IsAlphaStepMap`. -/
@[grind =]
lemma isAlphaStepMap_iff {α : ℝ} {F : X → Set X} :
    IsAlphaStepMap α F ↔ ∀ x : X, ∀ y ∈ F x, ∃ z ∈ F y, dist z y ≤ α * dist y x :=
  Iff.rfl

/-- The nearest-point $\alpha$-step condition: for every $x \in X$, there exists $y \in F(x)$
realizing $d(y, x) = d(x, F(x))$ and satisfying $d(y, F(y)) \le \alpha \, d(x, F(x))$. -/
def IsNearestAlphaStep (α : ℝ) (F : X → Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F x, dist y x = infDist x (F x) ∧ infDist y (F y) ≤ α * infDist x (F x)

/-- Definitional unfolding of `IsNearestAlphaStep`. -/
lemma isNearestAlphaStep_def (α : ℝ) (F : X → Set X) :
    IsNearestAlphaStep α F =
      (∀ x : X, ∃ y ∈ F x, dist y x = infDist x (F x) ∧ infDist y (F y) ≤ α * infDist x (F x)) :=
  rfl

/-- Unfolding characterization of `IsNearestAlphaStep`. -/
@[grind =]
lemma isNearestAlphaStep_iff {α : ℝ} {F : X → Set X} :
    IsNearestAlphaStep α F ↔
      ∀ x : X, ∃ y ∈ F x, dist y x = infDist x (F x) ∧ infDist y (F y) ≤ α * infDist x (F x) :=
  Iff.rfl

/-- Zero-sequence closedness of the point-to-set distance $x \mapsto d(x, F(x))$: whenever
$u_n \to x$ and $d(u_n, F(u_n)) \to 0$, one has $d(x, F(x)) = 0$. -/
def IsZeroSeqClosedDist (F : X → Set X) : Prop :=
  ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) →
    Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) → infDist x (F x) = 0

/-- Definitional unfolding of `IsZeroSeqClosedDist`. -/
lemma isZeroSeqClosedDist_def (F : X → Set X) :
    IsZeroSeqClosedDist F =
      (∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) → infDist x (F x) = 0) :=
  rfl

/-- Unfolding characterization of `IsZeroSeqClosedDist`. -/
@[grind =]
lemma isZeroSeqClosedDist_iff {F : X → Set X} :
    IsZeroSeqClosedDist F ↔
      ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) → infDist x (F x) = 0 :=
  Iff.rfl

/-- Distance-shrinking step condition: for every $x \in X$, there exists $y \in F(x)$ with
$d(y, F(y)) \le \alpha \, d(x, F(x))$. -/
def IsDistShrinkStep (α : ℝ) (F : X → Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F x, infDist y (F y) ≤ α * infDist x (F x)

/-- Definitional unfolding of `IsDistShrinkStep`. -/
lemma isDistShrinkStep_def (α : ℝ) (F : X → Set X) :
    IsDistShrinkStep α F = (∀ x : X, ∃ y ∈ F x, infDist y (F y) ≤ α * infDist x (F x)) :=
  rfl

/-- Unfolding characterization of `IsDistShrinkStep`. -/
@[grind =]
lemma isDistShrinkStep_iff {α : ℝ} {F : X → Set X} :
    IsDistShrinkStep α F ↔ ∀ x : X, ∃ y ∈ F x, infDist y (F y) ≤ α * infDist x (F x) :=
  Iff.rfl

/-- Every nearest-point $\alpha$-step mapping satisfies `IsAlphaEpsStep α 0`. -/
theorem IsNearestAlphaStep.isAlphaEpsStep_zero {α : ℝ} {F : X → Set X}
    (hstep : IsNearestAlphaStep α F) : IsAlphaEpsStep α 0 F := by
  intro x
  obtain ⟨y, hyF, hdist, hinf⟩ := hstep x
  refine ⟨y, hyF, ?_, ?_⟩
  · simpa [hdist] using hinf
  · simp [hdist]

/-- Every nearest-point $\alpha$-step mapping satisfies `IsDistShrinkStep α`. -/
theorem IsNearestAlphaStep.isDistShrinkStep {α : ℝ} {F : X → Set X}
    (hstep : IsNearestAlphaStep α F) : IsDistShrinkStep α F :=
  fun x ↦ let ⟨y, hyF, _, hinf⟩ := hstep x; ⟨y, hyF, hinf⟩

/-- Every nonempty-valued $0$-step mapping satisfies `IsAlphaEpsStep 0 ε` for every
$\varepsilon \ge 0$, without requiring closed values. -/
theorem IsAlphaStepMap.isAlphaEpsStep_zero {ε : ℝ} (hε : 0 ≤ ε) {F : X → Set X}
    (hne : ∀ x, (F x).Nonempty) (hstep : IsAlphaStepMap 0 F) : IsAlphaEpsStep 0 ε F := by
  intro x
  obtain ⟨y, hyF⟩ := hne x
  obtain ⟨z, hzFy, hzy⟩ := hstep x y hyF
  refine ⟨y, hyF, ?_, ?_⟩
  · calc
      infDist y (F y) ≤ dist y z := infDist_le_dist_of_mem hzFy
      _ = dist z y := dist_comm y z
      _ ≤ 0 * dist y x := hzy
  · simpa using mul_nonneg hε infDist_nonneg

/-- Any correspondence with a closed graph in $X \times X$ and nonempty values has closed values and
satisfies `IsZeroSeqClosedDist`. -/
theorem isClosed_values_and_isZeroSeqClosedDist_of_isClosed_graph {F : X → Set X}
    (hcl : IsClosed {p : X × X | p.2 ∈ F p.1}) (hne : ∀ x, (F x).Nonempty) :
    (∀ x, IsClosed (F x)) ∧ IsZeroSeqClosedDist F := by
  refine ⟨fun x ↦ hcl.preimage (continuous_const.prodMk continuous_id), ?_⟩
  intro u x hu hdist
  have happrox : ∀ n : ℕ, ∃ y ∈ F (u n),
      dist (u n) y < infDist (u n) (F (u n)) + 1 / ((n : ℝ) + 1) := by
    intro n
    refine (infDist_lt_iff (hne (u n))).mp ?_
    exact lt_add_of_pos_right _ (by positivity)
  choose v hvF hvdist using happrox
  have hv_dist_zero : Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ infDist (u n) (F (u n)) + 1 / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa using hdist.add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    rw [dist_comm]
    exact (hvdist n).le
  have hv_tend : Tendsto v atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hu_dist : Tendsto (fun n ↦ dist (u n) x) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv_dist_zero.add hu_dist) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    exact dist_triangle (v n) (u n) x
  have hpair : Tendsto (fun n ↦ (u n, v n)) atTop (𝓝 (x, x)) := hu.prodMk_nhds hv_tend
  have hxFx : x ∈ F x := hcl.mem_of_tendsto hpair (Eventually.of_forall hvF)
  exact infDist_zero_of_mem hxFx

end StepConditions

section StepBridgesMetric

/-- Every closed-valued Hausdorff-Lipschitz mapping with constant $\alpha \ge 0$ satisfies
`IsAlphaEpsStep α ε` for every $\varepsilon > 0$ (including $\alpha = 0$). -/
theorem IsHausdorffLipschitzMap.isAlphaEpsStep {X : Type*} [MetricSpace X] {α ε : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε) {F : X → Set X} (hcl : ∀ x, IsClosed (F x))
    (hF : IsHausdorffLipschitzMap α F) : IsAlphaEpsStep α ε F := by
  intro x
  rcases hα.eq_or_lt with rfl | hα_pos
  · obtain ⟨y, hyF⟩ := hF.nonempty x
    have hfin : hausdorffEDist (F x) (F y) ≠ ⊤ := by
      rw [hausdorffEDist_comm]
      exact hF.hausdorffEDist_ne_top y x
    have hinf : infDist y (F y) ≤ 0 := by
      calc
        infDist y (F y) ≤ hausdorffDist (F x) (F y) := infDist_le_hausdorffDist_of_mem hyF hfin
        _ = hausdorffDist (F y) (F x) := hausdorffDist_comm
        _ ≤ 0 * dist y x := hF.hausdorffDist_le y x
        _ = 0 := zero_mul _
    refine ⟨y, hyF, by simpa using hinf, ?_⟩
    simpa using mul_nonneg hε.le infDist_nonneg
  · by_cases hxF : x ∈ F x
    · refine ⟨x, hxF, ?_, ?_⟩
      · simp [infDist_zero_of_mem hxF]
      · simp [infDist_zero_of_mem hxF]
    · have hpos : 0 < infDist x (F x) :=
        ((hcl x).notMem_iff_infDist_pos (hF.nonempty x)).mp hxF
      have hlt : infDist x (F x) < (1 + ε / α) * infDist x (F x) := by
        have hratio : 0 < ε / α := div_pos hε hα_pos
        nlinarith
      obtain ⟨y, hyF, hydist⟩ := (infDist_lt_iff (hF.nonempty x)).mp hlt
      have hfin : hausdorffEDist (F x) (F y) ≠ ⊤ := by
        rw [hausdorffEDist_comm]
        exact hF.hausdorffEDist_ne_top y x
      refine ⟨y, hyF, ?_, ?_⟩
      · calc
          infDist y (F y) ≤ hausdorffDist (F x) (F y) := infDist_le_hausdorffDist_of_mem hyF hfin
          _ = hausdorffDist (F y) (F x) := hausdorffDist_comm
          _ ≤ α * dist y x := hF.hausdorffDist_le y x
      · calc
          α * dist y x = α * dist x y := by rw [dist_comm]
          _ ≤ α * ((1 + ε / α) * infDist x (F x)) :=
            mul_le_mul_of_nonneg_left hydist.le hα_pos.le
          _ = (α + ε) * infDist x (F x) := by
            field_simp [hα_pos.ne']

/-- Every closed-valued nonempty $\alpha$-step mapping with $\alpha > 0$ satisfies
`IsAlphaEpsStep α ε` for every $\varepsilon > 0$. -/
theorem IsAlphaStepMap.isAlphaEpsStep {X : Type*} [MetricSpace X] {α ε : ℝ} (hα : 0 < α)
    (hε : 0 < ε) {F : X → Set X} (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x))
    (hstep : IsAlphaStepMap α F) : IsAlphaEpsStep α ε F := by
  intro x
  by_cases hxF : x ∈ F x
  · refine ⟨x, hxF, ?_, ?_⟩
    · simp [infDist_zero_of_mem hxF]
    · simp [infDist_zero_of_mem hxF]
  · have hpos : 0 < infDist x (F x) := ((hcl x).notMem_iff_infDist_pos (hne x)).mp hxF
    have hlt : infDist x (F x) < (1 + ε / α) * infDist x (F x) := by
      have hratio : 0 < ε / α := div_pos hε hα
      nlinarith
    obtain ⟨y, hyF, hydist⟩ := (infDist_lt_iff (hne x)).mp hlt
    obtain ⟨z, hzFy, hzy⟩ := hstep x y hyF
    refine ⟨y, hyF, ?_, ?_⟩
    · calc
        infDist y (F y) ≤ dist y z := infDist_le_dist_of_mem hzFy
        _ = dist z y := dist_comm y z
        _ ≤ α * dist y x := hzy
    · calc
        α * dist y x = α * dist x y := by rw [dist_comm]
        _ ≤ α * ((1 + ε / α) * infDist x (F x)) := mul_le_mul_of_nonneg_left hydist.le hα.le
        _ = (α + ε) * infDist x (F x) := by
          field_simp [hα.ne']

end StepBridgesMetric

/-- Lower semicontinuity of $x \mapsto d(x, F(x))$ implies `IsZeroSeqClosedDist F`. -/
theorem isZeroSeqClosedDist_of_lowerSemicontinuous {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hlsc : LowerSemicontinuous (fun x ↦ infDist x (F x))) :
    IsZeroSeqClosedDist F := by
  intro u x hu hdist
  refine le_antisymm ?_ infDist_nonneg
  by_contra hnot
  push Not at hnot
  have hr : infDist x (F x) / 2 < infDist x (F x) := by linarith
  have hev : ∀ᶠ n in atTop, infDist x (F x) / 2 < infDist (u n) (F (u n)) :=
    hu (hlsc x _ hr)
  have hle : infDist x (F x) / 2 ≤ 0 :=
    ge_of_tendsto hdist (hev.mono fun _ h ↦ h.le)
  linarith

/-! ### Section 1 Cauchy-Orbit Lemmas, Lower Semicontinuity, and Fixed-Point Theorems -/

section SectionOneOrbits

private lemma isAlphaEpsStep_neg_fixed {X : Type*} [MetricSpace X] {α ε : ℝ} (hα : α < 0)
    {F : X → Set X} (hstep : IsAlphaEpsStep α ε F) (x : X) : x ∈ F x := by
  obtain ⟨y, hyF, hinf, _⟩ := hstep x
  have hmul : 0 ≤ α * dist y x := infDist_nonneg.trans hinf
  have hnonpos : α * dist y x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα.le dist_nonneg
  have hzero : α * dist y x = 0 := le_antisymm hnonpos hmul
  rcases mul_eq_zero.mp hzero with hα0 | hd0
  · exact absurd hα0 hα.ne
  · rw [dist_eq_zero] at hd0
    exact hd0 ▸ hyF

/-- Repaired orbit lemma for `IsAlphaEpsStep` with $\alpha \neq 0$ and
$\alpha + \varepsilon < 1$: there exists a Cauchy sequence $(u_n)$ with $u_{n+1} \in F(u_n)$ and
$d(u_n, F(u_n)) \to 0$. -/
theorem exists_cauchySeq_orbit_and_tendsto_infDist_zero_of_isAlphaEpsStep {X : Type*}
    [MetricSpace X] [Nonempty X] {α ε : ℝ} (hα : α ≠ 0) (hαε : α + ε < 1) {F : X → Set X}
    (hstep : IsAlphaEpsStep α ε F) :
    ∃ u : ℕ → X, CauchySeq u ∧ (∀ n, u (n + 1) ∈ F (u n)) ∧
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
  classical
  rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
  · let x₀ : X := Classical.arbitrary X
    have hx₀ : x₀ ∈ F x₀ := isAlphaEpsStep_neg_fixed hα_neg hstep x₀
    refine ⟨fun _ ↦ x₀, cauchySeq_const x₀, fun _ ↦ hx₀, ?_⟩
    simp [infDist_zero_of_mem hx₀]
  · let q : ℝ := max (α + ε) 0
    have hq₀ : 0 ≤ q := le_max_right (α + ε) 0
    have hq₁ : q < 1 := max_lt hαε zero_lt_one
    have hαε_le : α + ε ≤ q := le_max_left (α + ε) 0
    let x₀ : X := Classical.arbitrary X
    let step : X → X := fun x ↦ (hstep x).choose
    have hstep_mem : ∀ x, step x ∈ F x := fun x ↦ (hstep x).choose_spec.1
    have hstep_inf : ∀ x, infDist (step x) (F (step x)) ≤ α * dist (step x) x :=
      fun x ↦ (hstep x).choose_spec.2.1
    have hstep_dist : ∀ x, α * dist (step x) x ≤ (α + ε) * infDist x (F x) :=
      fun x ↦ (hstep x).choose_spec.2.2
    let u : ℕ → X := Nat.rec x₀ fun _ x ↦ step x
    have hu_succ : ∀ n, u (n + 1) = step (u n) := fun _ ↦ rfl
    have hu_mem : ∀ n, u (n + 1) ∈ F (u n) := fun n ↦ hu_succ n ▸ hstep_mem (u n)
    have hinf_step : ∀ n, infDist (u (n + 1)) (F (u (n + 1))) ≤ q * infDist (u n) (F (u n)) := by
      intro n
      calc
        infDist (u (n + 1)) (F (u (n + 1))) ≤ α * dist (u (n + 1)) (u n) :=
          hu_succ n ▸ hstep_inf (u n)
        _ ≤ (α + ε) * infDist (u n) (F (u n)) := hu_succ n ▸ hstep_dist (u n)
        _ ≤ q * infDist (u n) (F (u n)) := mul_le_mul_of_nonneg_right hαε_le infDist_nonneg
    have hinf_pow : ∀ n, infDist (u n) (F (u n)) ≤ q ^ n * infDist (u 0) (F (u 0)) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        calc
          infDist (u (k + 1)) (F (u (k + 1))) ≤ q * infDist (u k) (F (u k)) := hinf_step k
          _ ≤ q * (q ^ k * infDist (u 0) (F (u 0))) := mul_le_mul_of_nonneg_left ih hq₀
          _ = q ^ (k + 1) * infDist (u 0) (F (u 0)) := by rw [pow_succ']; ring
    let C : ℝ := q * infDist (u 0) (F (u 0)) / α
    have hdist_bound : ∀ n, dist (u n) (u (n + 1)) ≤ C * q ^ n := by
      intro n
      have hmul_le : α * dist (u (n + 1)) (u n) ≤ q ^ (n + 1) * infDist (u 0) (F (u 0)) := by
        calc
          α * dist (u (n + 1)) (u n) ≤ (α + ε) * infDist (u n) (F (u n)) :=
            hu_succ n ▸ hstep_dist (u n)
          _ ≤ q * infDist (u n) (F (u n)) := mul_le_mul_of_nonneg_right hαε_le infDist_nonneg
          _ ≤ q * (q ^ n * infDist (u 0) (F (u 0))) := mul_le_mul_of_nonneg_left (hinf_pow n) hq₀
          _ = q ^ (n + 1) * infDist (u 0) (F (u 0)) := by rw [pow_succ']; ring
      rw [dist_comm]
      have hle_div : dist (u (n + 1)) (u n) ≤ (q ^ (n + 1) * infDist (u 0) (F (u 0))) / α :=
        (le_div_iff₀' hα_pos).mpr hmul_le
      calc
        dist (u (n + 1)) (u n) ≤ (q ^ (n + 1) * infDist (u 0) (F (u 0))) / α := hle_div
        _ = C * q ^ n := by
          dsimp [C]
          rw [pow_succ']
          ring
    have hsum : Summable (fun n ↦ dist (u n) (u (n + 1))) :=
      Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg) hdist_bound
        ((summable_geometric_of_lt_one hq₀ hq₁).mul_left C)
    have hq_tend : Tendsto (fun n ↦ q ^ n * infDist (u 0) (F (u 0))) atTop (𝓝 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (infDist (u 0) (F (u 0)))
    have hinf_tend : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tend
        (fun _ ↦ infDist_nonneg) hinf_pow
    exact ⟨u, cauchySeq_of_summable_dist hsum, hu_mem, hinf_tend⟩

/-- Repaired orbit lemma for `IsAlphaEpsStep` with $\alpha \neq 0$ and
$\alpha + \varepsilon < 1$: there exists a Cauchy sequence $(u_n)$ with $u_{n+1} \in F(u_n)$. -/
theorem exists_cauchySeq_orbit_of_isAlphaEpsStep {X : Type*} [MetricSpace X] [Nonempty X]
    {α ε : ℝ} (hα : α ≠ 0) (hαε : α + ε < 1) {F : X → Set X} (hstep : IsAlphaEpsStep α ε F) :
    ∃ u : ℕ → X, CauchySeq u ∧ ∀ n, u (n + 1) ∈ F (u n) :=
  let ⟨u, hc, hm, _⟩ :=
    exists_cauchySeq_orbit_and_tendsto_infDist_zero_of_isAlphaEpsStep hα hαε hstep
  ⟨u, hc, hm⟩

private lemma exists_cauchySeq_orbit_and_tendsto_of_isAlphaEpsStep_of_isClosed {X : Type*}
    [MetricSpace X] [Nonempty X] {α ε : ℝ} (hαε : α + ε < 1) {F : X → Set X}
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x)) (hstep : IsAlphaEpsStep α ε F) :
    ∃ u : ℕ → X, CauchySeq u ∧ (∀ n, u (n + 1) ∈ F (u n)) ∧
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
  by_cases hα : α = 0
  · subst hα
    let x₀ : X := Classical.arbitrary X
    obtain ⟨y, hyFx₀, hy_inf, _⟩ := hstep x₀
    have hy0 : infDist y (F y) = 0 :=
      le_antisymm (by simpa using hy_inf) infDist_nonneg
    have hyFy : y ∈ F y := ((hcl y).mem_iff_infDist_zero (hne y)).mpr hy0
    let u : ℕ → X := fun n ↦ if n = 0 then x₀ else y
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      refine ⟨1, fun m hm n hn ↦ ?_⟩
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      simp [u, hm0, hn0, hδ]
    have hu_mem : ∀ n, u (n + 1) ∈ F (u n) := by
      intro n
      cases n with
      | zero => simpa [u] using hyFx₀
      | succ k => simpa [u] using hyFy
    have hu_tend : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by omega
      simp [u, hn0, infDist_zero_of_mem hyFy]
    exact ⟨u, hu_cauchy, hu_mem, hu_tend⟩
  · exact exists_cauchySeq_orbit_and_tendsto_infDist_zero_of_isAlphaEpsStep hα hαε hstep

/-- Closed-valued orbit theorem for `IsAlphaEpsStep`: for all $\alpha, \varepsilon \in
\mathbb{R}$ with $\alpha + \varepsilon < 1$ (including $\alpha = 0$), if $F$ has closed nonempty
values and satisfies `IsAlphaEpsStep α ε F`, then there exists a Cauchy sequence $(u_n)$
with $u_{n+1} \in F(u_n)$. -/
theorem exists_cauchySeq_orbit_of_isAlphaEpsStep_of_isClosed {X : Type*} [MetricSpace X]
    [Nonempty X] {α ε : ℝ} (hαε : α + ε < 1) {F : X → Set X} (hne : ∀ x, (F x).Nonempty)
    (hcl : ∀ x, IsClosed (F x)) (hstep : IsAlphaEpsStep α ε F) :
    ∃ u : ℕ → X, CauchySeq u ∧ ∀ n, u (n + 1) ∈ F (u n) :=
  let ⟨u, hc, hm, _⟩ :=
    exists_cauchySeq_orbit_and_tendsto_of_isAlphaEpsStep_of_isClosed hαε hne hcl hstep
  ⟨u, hc, hm⟩

/-- Counterexample map on $\mathbb{R}$ showing that `IsAlphaEpsStep` with $\alpha = 0$ and
$\alpha + \varepsilon = 1/2 < 1$ need not admit any Cauchy orbit when values fail to be closed. -/
noncomputable def lemma11CounterexampleMap (x : ℝ) : Set ℝ := by
  classical
  exact if ∃ k : ℤ, (k : ℝ) = x then Set.Ioo x (x + 1 / 2) ∪ {x + 2}
    else {((⌈x⌉ : ℤ) : ℝ) + 2}

/-- Evaluation of `lemma11CounterexampleMap` at an integer point. -/
lemma lemma11CounterexampleMap_of_int (k : ℤ) :
    lemma11CounterexampleMap (k : ℝ) = Set.Ioo (k : ℝ) ((k : ℝ) + 1 / 2) ∪ {(k : ℝ) + 2} := by
  classical
  change (if ∃ m : ℤ, (m : ℝ) = (k : ℝ) then _ else _) = _
  split_ifs with h
  · rfl
  · exact absurd ⟨k, rfl⟩ h

/-- Evaluation of `lemma11CounterexampleMap` at a non-integer point. -/
lemma lemma11CounterexampleMap_of_not_int {x : ℝ} (hx : ¬ ∃ k : ℤ, (k : ℝ) = x) :
    lemma11CounterexampleMap x = {((⌈x⌉ : ℤ) : ℝ) + 2} := by
  classical
  change (if ∃ m : ℤ, (m : ℝ) = x then _ else _) = _
  split_ifs
  · rfl

/-- Every value of `lemma11CounterexampleMap` is nonempty. -/
theorem lemma11CounterexampleMap_nonempty (x : ℝ) : (lemma11CounterexampleMap x).Nonempty := by
  by_cases hx : ∃ k : ℤ, (k : ℝ) = x
  · rcases hx with ⟨k, rfl⟩
    rw [lemma11CounterexampleMap_of_int]
    exact ⟨(k : ℝ) + 2, Or.inr rfl⟩
  · rw [lemma11CounterexampleMap_of_not_int hx]
    exact singleton_nonempty _

/-- Every value of `lemma11CounterexampleMap` is bounded. -/
theorem isBounded_lemma11CounterexampleMap (x : ℝ) :
    Bornology.IsBounded (lemma11CounterexampleMap x) := by
  by_cases hx : ∃ k : ℤ, (k : ℝ) = x
  · rcases hx with ⟨k, rfl⟩
    rw [lemma11CounterexampleMap_of_int]
    exact (isBounded_Ioo _ _).union Bornology.isBounded_singleton
  · rw [lemma11CounterexampleMap_of_not_int hx]
    exact Bornology.isBounded_singleton

/-- `lemma11CounterexampleMap` satisfies `IsAlphaEpsStep 0 (1 / 2)` (with
$\alpha + \varepsilon = 1/2 < 1$). -/
theorem isAlphaEpsStep_lemma11CounterexampleMap :
    IsAlphaEpsStep 0 (1 / 2) lemma11CounterexampleMap := by
  intro x
  have hmem_int : ∀ m : ℤ,
      ((m : ℝ)) ∈ closure (lemma11CounterexampleMap (m : ℝ)) := by
    intro m
    rw [lemma11CounterexampleMap_of_int]
    refine closure_mono subset_union_left ?_
    rw [closure_Ioo (by linarith)]
    exact left_mem_Icc.mpr (by linarith)
  by_cases hx : ∃ k : ℤ, (k : ℝ) = x
  · rcases hx with ⟨k, rfl⟩
    let y : ℝ := ((k + 2 : ℤ) : ℝ)
    have hy_eq : y = (k : ℝ) + 2 := by
      dsimp [y]
      push_cast
      ring
    have hyF : y ∈ lemma11CounterexampleMap (k : ℝ) := by
      rw [lemma11CounterexampleMap_of_int]
      exact Or.inr hy_eq
    have hy0 : infDist y (lemma11CounterexampleMap y) = 0 :=
      infDist_zero_of_mem_closure (hmem_int (k + 2))
    refine ⟨y, hyF, ?_, ?_⟩
    · simp [hy0]
    · simp only [zero_mul, zero_add]
      exact mul_nonneg (by norm_num) infDist_nonneg
  · let m : ℤ := ⌈x⌉ + 2
    let y : ℝ := (m : ℝ)
    have hy_eq : y = ((⌈x⌉ : ℤ) : ℝ) + 2 := by
      dsimp [y, m]
      push_cast
      ring
    have hyF : y ∈ lemma11CounterexampleMap x := by
      rw [lemma11CounterexampleMap_of_not_int hx, mem_singleton_iff]
      exact hy_eq
    have hy0 : infDist y (lemma11CounterexampleMap y) = 0 :=
      infDist_zero_of_mem_closure (hmem_int m)
    refine ⟨y, hyF, ?_, ?_⟩
    · simp [hy0]
    · simp only [zero_mul, zero_add]
      exact mul_nonneg (by norm_num) infDist_nonneg

private lemma not_int_of_mem_Ioo_int {k : ℤ} {y : ℝ} (hy : y ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1 / 2)) :
    ¬ ∃ m : ℤ, (m : ℝ) = y := by
  rintro ⟨m, rfl⟩
  have hlt1 : k < m := by exact_mod_cast hy.1
  have hlt2 : (m : ℝ) < (k : ℝ) + 1 := by linarith [hy.2]
  have hlt2' : m < k + 1 := by exact_mod_cast hlt2
  omega

private lemma lemma11CounterexampleMap_two_step_ge {u : ℕ → ℝ}
    (hu : ∀ n, u (n + 1) ∈ lemma11CounterexampleMap (u n)) (n : ℕ) :
    u n + 2 ≤ u (n + 2) := by
  have hstep_gt : ∀ z w : ℝ, w ∈ lemma11CounterexampleMap z → z < w := by
    intro z w hw
    by_cases hz : ∃ k : ℤ, (k : ℝ) = z
    · rcases hz with ⟨k, rfl⟩
      rw [lemma11CounterexampleMap_of_int] at hw
      rcases hw with hw | hw
      · exact hw.1
      · rw [mem_singleton_iff] at hw
        linarith
    · rw [lemma11CounterexampleMap_of_not_int hz, mem_singleton_iff] at hw
      have hceil : z ≤ ((⌈z⌉ : ℤ) : ℝ) := Int.le_ceil z
      linarith
  by_cases h0 : ∃ k : ℤ, (k : ℝ) = u n
  · rcases h0 with ⟨k, hk⟩
    have h1 := hu n
    rw [← hk, lemma11CounterexampleMap_of_int] at h1
    rcases h1 with h1 | h1
    · have hnot : ¬ ∃ m : ℤ, (m : ℝ) = u (n + 1) := not_int_of_mem_Ioo_int h1
      have h2 := hu (n + 1)
      rw [lemma11CounterexampleMap_of_not_int hnot, mem_singleton_iff] at h2
      have hle : u n < ((⌈u (n + 1)⌉ : ℤ) : ℝ) := lt_of_lt_of_le (hk ▸ h1.1) (Int.le_ceil _)
      linarith
    · rw [mem_singleton_iff] at h1
      have h2 : u (n + 1) < u (n + 2) := hstep_gt _ _ (hu (n + 1))
      linarith
  · have h1 := hu n
    rw [lemma11CounterexampleMap_of_not_int h0, mem_singleton_iff] at h1
    have hle : u n ≤ ((⌈u n⌉ : ℤ) : ℝ) := Int.le_ceil (u n)
    have h2 : u (n + 1) < u (n + 2) := hstep_gt _ _ (hu (n + 1))
    linarith

/-- `lemma11CounterexampleMap` admits no Cauchy orbit $(u_n)$ with $u_{n+1} \in F(u_n)$. -/
theorem not_exists_cauchySeq_orbit_lemma11CounterexampleMap :
    ¬ ∃ u : ℕ → ℝ, CauchySeq u ∧ ∀ n, u (n + 1) ∈ lemma11CounterexampleMap (u n) := by
  rintro ⟨u, hc, hm⟩
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  have hlt := hN (N + 2) (by omega) N le_rfl
  have hge : u N + 2 ≤ u (N + 2) := lemma11CounterexampleMap_two_step_ge hm N
  rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hlt
  linarith

/-- Combined counterexample showing that the literal $(\alpha, \varepsilon)$-step orbit claim
fails at $\alpha = 0$ without closed values: `lemma11CounterexampleMap` on $\mathbb{R}$ has
nonempty bounded values and satisfies `IsAlphaEpsStep 0 (1 / 2)` ($\alpha + \varepsilon < 1$),
yet admits no Cauchy orbit. -/
theorem lemma11_literal_counterexample :
    (∀ x : ℝ, (lemma11CounterexampleMap x).Nonempty) ∧
    (∀ x : ℝ, Bornology.IsBounded (lemma11CounterexampleMap x)) ∧
    IsAlphaEpsStep 0 (1 / 2) lemma11CounterexampleMap ∧
    ¬ ∃ u : ℕ → ℝ, CauchySeq u ∧ ∀ n, u (n + 1) ∈ lemma11CounterexampleMap (u n) :=
  ⟨lemma11CounterexampleMap_nonempty, isBounded_lemma11CounterexampleMap,
    isAlphaEpsStep_lemma11CounterexampleMap, not_exists_cauchySeq_orbit_lemma11CounterexampleMap⟩

private lemma exists_cauchySeq_orbit_and_tendsto_of_isNearestAlphaStep {X : Type*}
    [MetricSpace X] [Nonempty X] {α : ℝ} (hα : α < 1) {F : X → Set X}
    (hstep : IsNearestAlphaStep α F) :
    ∃ u : ℕ → X, CauchySeq u ∧ (∀ n, u (n + 1) ∈ F (u n)) ∧
      Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
  by_cases hα0 : α = 0
  · subst hα0
    let x₀ : X := Classical.arbitrary X
    obtain ⟨y, hyFx₀, _, hy_inf⟩ := hstep x₀
    have hy0 : infDist y (F y) = 0 :=
      le_antisymm (by simpa using hy_inf) infDist_nonneg
    obtain ⟨z, hzFy, hzy, _⟩ := hstep y
    rw [hy0, dist_eq_zero] at hzy
    have hyFy : y ∈ F y := hzy ▸ hzFy
    let u : ℕ → X := fun n ↦ if n = 0 then x₀ else y
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      refine ⟨1, fun m hm n hn ↦ ?_⟩
      have hm0 : m ≠ 0 := by omega
      have hn0 : n ≠ 0 := by omega
      simp [u, hm0, hn0, hδ]
    have hu_mem : ∀ n, u (n + 1) ∈ F (u n) := by
      intro n
      cases n with
      | zero => simpa [u] using hyFx₀
      | succ k => simpa [u] using hyFy
    have hu_tend : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by omega
      simp [u, hn0, infDist_zero_of_mem hyFy]
    exact ⟨u, hu_cauchy, hu_mem, hu_tend⟩
  · exact exists_cauchySeq_orbit_and_tendsto_infDist_zero_of_isAlphaEpsStep
      hα0 (by simpa using hα) hstep.isAlphaEpsStep_zero

/-- Every nearest-point $\alpha$-step mapping with $\alpha < 1$ on a nonempty metric space admits
a Cauchy orbit $(u_n)$ with $u_{n+1} \in F(u_n)$, without requiring closed values. -/
theorem exists_cauchySeq_orbit_of_isNearestAlphaStep {X : Type*} [MetricSpace X] [Nonempty X]
    {α : ℝ} (hα : α < 1) {F : X → Set X} (hstep : IsNearestAlphaStep α F) :
    ∃ u : ℕ → X, CauchySeq u ∧ ∀ n, u (n + 1) ∈ F (u n) :=
  let ⟨u, hc, hm, _⟩ := exists_cauchySeq_orbit_and_tendsto_of_isNearestAlphaStep hα hstep
  ⟨u, hc, hm⟩

/-- Compatibility alias for `UpperHemicontinuous`. -/
abbrev UpperSemicontinuousMultivalued {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : X → Set Y) : Prop :=
  UpperHemicontinuous F

/-- On a subset $X \subseteq Y$ of a metric space, if $F : X \to \mathcal{P}(Y)$ has nonempty
values and is either upper semicontinuous or Hausdorff-continuous, then $x \mapsto d(x, F(x))$ is
lower semicontinuous on $X$. -/
theorem lowerSemicontinuous_infDist_of_usc_or_hausdorffContinuous {Y : Type*} [MetricSpace Y]
    {X : Set Y} {F : X → Set Y} (hne : ∀ x : X, (F x).Nonempty)
    (hcont : UpperSemicontinuousMultivalued F ∨ IsHausdorffContinuous F) :
    LowerSemicontinuous (fun x : X ↦ infDist (x : Y) (F x)) := by
  rcases hcont with husc | hhaus
  · exact lowerSemicontinuous_infDist_of_upperHemicontinuous husc continuous_subtype_val hne
  · exact hhaus.lowerSemicontinuous_infDist continuous_subtype_val hne

/-- Generalized Nadler fixed-point theorem: every closed-valued nonempty correspondence
$F : X \to 2^X$ on a nonempty complete metric space satisfying `IsZeroSeqClosedDist F` and
`IsAlphaEpsStep α ε F` for some $\alpha + \varepsilon < 1$ admits a fixed point. -/
theorem exists_fixedPt_of_isAlphaEpsStep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {α ε : ℝ} (hαε : α + ε < 1) {F : X → Set X}
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x))
    (hzero : IsZeroSeqClosedDist F) (hstep : IsAlphaEpsStep α ε F) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨u, hcauchy, _, htend⟩ :=
    exists_cauchySeq_orbit_and_tendsto_of_isAlphaEpsStep_of_isClosed hαε hne hcl hstep
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hinf0 : infDist x (F x) = 0 := hzero u x hx htend
  exact ⟨x, ((hcl x).mem_iff_infDist_zero (hne x)).mpr hinf0⟩

/-- Nearest-point fixed-point theorem: every correspondence $F : X \to 2^X$ on a nonempty complete
metric space satisfying `IsZeroSeqClosedDist F` and `IsNearestAlphaStep α F` for
some $\alpha < 1$ admits a fixed point, without requiring closed values. -/
theorem exists_fixedPt_of_isNearestAlphaStep {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {α : ℝ} (hα : α < 1) {F : X → Set X}
    (hzero : IsZeroSeqClosedDist F) (hstep : IsNearestAlphaStep α F) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨u, hcauchy, _, htend⟩ :=
    exists_cauchySeq_orbit_and_tendsto_of_isNearestAlphaStep hα hstep
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hinf0 : infDist x (F x) = 0 := hzero u x hx htend
  obtain ⟨y, hyFx, hydist, _⟩ := hstep x
  rw [hinf0, dist_eq_zero] at hydist
  exact ⟨x, hydist ▸ hyFx⟩

/-- Every distance-shrinking mapping with $\alpha < 1$ on a nonempty metric space admits a sequence
$(u_n)$ with $d(u_n, F(u_n)) \to 0$. -/
theorem exists_tendsto_infDist_zero_of_isDistShrinkStep {X : Type*} [MetricSpace X] [Nonempty X]
    {α : ℝ} (hα : α < 1) {F : X → Set X} (hstep : IsDistShrinkStep α F) :
    ∃ u : ℕ → X, Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0) := by
  classical
  let q : ℝ := max α 0
  have hq₀ : 0 ≤ q := le_max_right α 0
  have hq₁ : q < 1 := max_lt hα zero_lt_one
  let x₀ : X := Classical.arbitrary X
  let step : X → X := fun x ↦ (hstep x).choose
  have hstep_inf : ∀ x, infDist (step x) (F (step x)) ≤ α * infDist x (F x) :=
    fun x ↦ (hstep x).choose_spec.2
  let u : ℕ → X := Nat.rec x₀ fun _ x ↦ step x
  have hinf_pow : ∀ n, infDist (u n) (F (u n)) ≤ q ^ n * infDist (u 0) (F (u 0)) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      calc
        infDist (u (k + 1)) (F (u (k + 1))) ≤ α * infDist (u k) (F (u k)) := hstep_inf (u k)
        _ ≤ q * infDist (u k) (F (u k)) :=
          mul_le_mul_of_nonneg_right (le_max_left α 0) infDist_nonneg
        _ ≤ q * (q ^ k * infDist (u 0) (F (u 0))) := mul_le_mul_of_nonneg_left ih hq₀
        _ = q ^ (k + 1) * infDist (u 0) (F (u 0)) := by rw [pow_succ']; ring
  have hq_tend : Tendsto (fun n ↦ q ^ n * infDist (u 0) (F (u 0))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).mul_const (infDist (u 0) (F (u 0)))
  exact ⟨u, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hq_tend
    (fun _ ↦ infDist_nonneg) hinf_pow⟩

/-- Given a nonempty-valued mapping $F$ and a sequence $(u_n)$ with $d(u_n, F(u_n)) \to 0$, there
exists a selection sequence $v_n \in F(u_n)$ with $d(v_n, u_n) \to 0$. -/
theorem exists_approx_seq_of_tendsto_infDist_zero {X : Type*} [PseudoMetricSpace X]
    {F : X → Set X} (hne : ∀ x, (F x).Nonempty) {u : ℕ → X}
    (hlim : Tendsto (fun n ↦ infDist (u n) (F (u n))) atTop (𝓝 0)) :
    ∃ v : ℕ → X, (∀ n, v n ∈ F (u n)) ∧ Tendsto (fun n ↦ dist (v n) (u n)) atTop (𝓝 0) := by
  have happrox : ∀ n : ℕ, ∃ y ∈ F (u n),
      dist (u n) y < infDist (u n) (F (u n)) + 1 / ((n : ℝ) + 1) := by
    intro n
    refine (infDist_lt_iff (hne (u n))).mp ?_
    exact lt_add_of_pos_right _ (by positivity)
  choose v hvF hvdist using happrox
  have hupper : Tendsto (fun n : ℕ ↦ infDist (u n) (F (u n)) + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hlim.add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨v, hvF, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun _ ↦ dist_nonneg) (fun n ↦ ?_)⟩
  rw [dist_comm]
  exact (hvdist n).le

/-- Compact-range fixed-point theorem: every closed-valued nonempty correspondence
$F : X \to 2^X$ on a nonempty metric space satisfying `IsZeroSeqClosedDist F`,
`IsDistShrinkStep α F` for some $\alpha < 1$, and compactness of $\overline{F(X)}$
admits a fixed point. This genuinely generalizes the completeness hypothesis (`CompleteSpace X`),
which is omitted because compactness of `closure (⋃ x, F x)` already suffices. -/
theorem exists_fixedPt_of_isDistShrinkStep_of_isCompact_closure {X : Type*} [MetricSpace X]
    [Nonempty X] {α : ℝ} (hα : α < 1) {F : X → Set X}
    (hne : ∀ x, (F x).Nonempty) (hcl : ∀ x, IsClosed (F x))
    (hzero : IsZeroSeqClosedDist F) (hstep : IsDistShrinkStep α F)
    (hcomp : IsCompact (closure (⋃ x : X, F x))) :
    ∃ x : X, Function.IsMultivaluedFixedPt F x := by
  obtain ⟨u, hu_tend⟩ := exists_tendsto_infDist_zero_of_isDistShrinkStep hα hstep
  obtain ⟨v, hv_mem, hv_dist⟩ := exists_approx_seq_of_tendsto_infDist_zero hne hu_tend
  have hv_cl : ∀ n, v n ∈ closure (⋃ x : X, F x) := fun n ↦
    subset_closure (mem_iUnion.mpr ⟨u n, hv_mem n⟩)
  obtain ⟨x, _, φ, hφ_mono, hv_sub⟩ := hcomp.tendsto_subseq hv_cl
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have hv_dist_sub : Tendsto (fun n ↦ dist (v (φ n)) (u (φ n))) atTop (𝓝 0) :=
    hv_dist.comp hφ_top
  have hu_tend_sub : Tendsto (fun n ↦ infDist (u (φ n)) (F (u (φ n)))) atTop (𝓝 0) :=
    hu_tend.comp hφ_top
  have hv_sub_dist : Tendsto (fun n ↦ dist (v (φ n)) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hv_sub
  have hu_sub : Tendsto (u ∘ φ) atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hv_dist_sub.add hv_sub_dist) (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    calc
      dist ((u ∘ φ) n) x ≤ dist (u (φ n)) (v (φ n)) + dist (v (φ n)) x :=
        dist_triangle _ _ _
      _ = dist (v (φ n)) (u (φ n)) + dist (v (φ n)) x := by rw [dist_comm (u (φ n))]
  have hinf0 : infDist x (F x) = 0 := hzero (u ∘ φ) x hu_sub hu_tend_sub
  exact ⟨x, ((hcl x).mem_iff_infDist_zero (hne x)).mpr hinf0⟩

end SectionOneOrbits

/-! ### Non-Degenerate Witness on $[0, 1]$ Separating Section 1 from Nadler -/

section SeparatingWitness

/-- A non-degenerate multivalued correspondence on $[0, 1]$ mapping $x < 1$ to $\{0, x/2\}$ and
$1$ to $[0, 1/2]$: it has a closed graph, satisfies `IsNearestAlphaStep (1 / 2)`, and has
compact range closure, yet fails `Metric.IsHausdorffContinuous` and is not a Nadler contraction for
any constant. -/
noncomputable def jumpShrinkMap (x : Set.Icc (0 : ℝ) 1) : Set (Set.Icc (0 : ℝ) 1) :=
  if (x : ℝ) < 1 then
    {⟨0, le_rfl, zero_le_one⟩, ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩}
  else
    Set.Icc ⟨0, le_rfl, zero_le_one⟩ ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩

/-- Definitional unfolding of `jumpShrinkMap`. -/
lemma jumpShrinkMap_def (x : Set.Icc (0 : ℝ) 1) :
    jumpShrinkMap x =
      if (x : ℝ) < 1 then
        {⟨0, le_rfl, zero_le_one⟩, ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩}
      else
        Set.Icc ⟨0, le_rfl, zero_le_one⟩ ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ :=
  rfl

/-- Evaluation of `jumpShrinkMap` for $(x : \mathbb{R}) < 1$. -/
lemma jumpShrinkMap_of_lt_one {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) < 1) :
    jumpShrinkMap x =
      {⟨0, le_rfl, zero_le_one⟩, ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩} := by
  rw [jumpShrinkMap_def]
  split_ifs
  · rfl

/-- Evaluation of `jumpShrinkMap` at $(x : \mathbb{R}) = 1$. -/
lemma jumpShrinkMap_one {x : Set.Icc (0 : ℝ) 1} (hx : (x : ℝ) = 1) :
    jumpShrinkMap x = Set.Icc ⟨0, le_rfl, zero_le_one⟩ ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ := by
  rw [jumpShrinkMap_def]
  split_ifs with h
  · exact absurd hx (ne_of_lt h)
  · rfl

/-- Every value of `jumpShrinkMap` is nonempty. -/
theorem jumpShrinkMap_nonempty (x : Set.Icc (0 : ℝ) 1) : (jumpShrinkMap x).Nonempty := by
  refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
  by_cases hx : (x : ℝ) < 1
  · rw [jumpShrinkMap_of_lt_one hx]
    exact Or.inl rfl
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    rw [jumpShrinkMap_one hx1]
    exact ⟨le_rfl, Subtype.coe_le_coe.mp (by norm_num)⟩

/-- The graph of `jumpShrinkMap` is closed in $[0, 1] \times [0, 1]$. -/
theorem isClosed_graph_jumpShrinkMap :
    IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.2 ∈ jumpShrinkMap p.1} := by
  have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p.2 ∈ jumpShrinkMap p.1} =
      ({p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = 0} ∪
        {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = (p.1 : ℝ) / 2}) ∪
        {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) = 1 ∧ (p.2 : ℝ) ≤ 1 / 2} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hy
      by_cases hx : (x : ℝ) < 1
      · rw [jumpShrinkMap_of_lt_one hx] at hy
        rcases hy with hy | hy
        · left; left; exact congrArg Subtype.val hy
        · left; right; exact congrArg Subtype.val hy
      · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
        rw [jumpShrinkMap_one hx1] at hy
        right
        exact ⟨hx1, hy.2⟩
    · rintro ((hy0 | hyhalf) | ⟨hx1, hyhalf⟩)
      · by_cases hx : (x : ℝ) < 1
        · rw [jumpShrinkMap_of_lt_one hx]
          exact Or.inl (Subtype.ext hy0)
        · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
          rw [jumpShrinkMap_one hx1]
          exact ⟨Subtype.coe_le_coe.mp (by linarith [y.2.1]),
            Subtype.coe_le_coe.mp (by linarith)⟩
      · by_cases hx : (x : ℝ) < 1
        · rw [jumpShrinkMap_of_lt_one hx]
          exact Or.inr (Subtype.ext hyhalf)
        · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
          rw [jumpShrinkMap_one hx1]
          exact ⟨y.2.1, Subtype.coe_le_coe.mp (by linarith)⟩
      · rw [jumpShrinkMap_one hx1]
        exact ⟨y.2.1, hyhalf⟩
  rw [heq]
  have h1 : IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = 0} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  have h2 : IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.2 : ℝ) = (p.1 : ℝ) / 2} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_fst).div_const 2)
  have h3 :
      IsClosed {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) = 1 ∧ (p.2 : ℝ) ≤ 1 / 2} :=
    (isClosed_eq (continuous_subtype_val.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  exact (h1.union h2).union h3

/-- Every value of `jumpShrinkMap` is closed. -/
theorem isClosed_jumpShrinkMap (x : Set.Icc (0 : ℝ) 1) : IsClosed (jumpShrinkMap x) :=
  (isClosed_values_and_isZeroSeqClosedDist_of_isClosed_graph isClosed_graph_jumpShrinkMap
    jumpShrinkMap_nonempty).1 x

/-- `jumpShrinkMap` satisfies `IsZeroSeqClosedDist`. -/
theorem isZeroSeqClosedDist_jumpShrinkMap : IsZeroSeqClosedDist jumpShrinkMap :=
  (isClosed_values_and_isZeroSeqClosedDist_of_isClosed_graph isClosed_graph_jumpShrinkMap
    jumpShrinkMap_nonempty).2

/-- `jumpShrinkMap` satisfies `IsNearestAlphaStep (1 / 2)`. -/
theorem isNearestAlphaStep_jumpShrinkMap : IsNearestAlphaStep (1 / 2) jumpShrinkMap := by
  intro x
  let y : Set.Icc (0 : ℝ) 1 := ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
  have hy_lt : (y : ℝ) < 1 := by dsimp [y]; linarith [x.2.2]
  have hy_mem : y ∈ jumpShrinkMap x := by
    by_cases hx : (x : ℝ) < 1
    · rw [jumpShrinkMap_of_lt_one hx]
      exact Or.inr rfl
    · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
      rw [jumpShrinkMap_one hx1]
      exact ⟨Subtype.coe_le_coe.mp (by dsimp [y]; linarith [x.2.1]),
        Subtype.coe_le_coe.mp (by dsimp [y]; linarith)⟩
  have hdyx : dist y x = (x : ℝ) / 2 := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [y]
    rw [abs_of_nonpos (by linarith [x.2.1])]
    ring
  have hinf_x : infDist x (jumpShrinkMap x) = (x : ℝ) / 2 := by
    refine le_antisymm ?_ ((le_infDist (jumpShrinkMap_nonempty x)).mpr fun z hz ↦ ?_)
    · rw [← hdyx, dist_comm]
      exact infDist_le_dist_of_mem hy_mem
    · by_cases hx : (x : ℝ) < 1
      · rw [jumpShrinkMap_of_lt_one hx] at hz
        rcases hz with rfl | rfl
        · rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg x.2.1]
          linarith [x.2.1]
        · rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith [x.2.1])]
          ring_nf
          exact le_rfl
      · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
        rw [jumpShrinkMap_one hx1] at hz
        have hz2 : (z : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mpr hz.2
        rw [Subtype.dist_eq, Real.dist_eq, hx1, abs_of_nonneg (by linarith)]
        linarith
  let z : Set.Icc (0 : ℝ) 1 := ⟨(y : ℝ) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
  have hz_mem : z ∈ jumpShrinkMap y := by
    rw [jumpShrinkMap_of_lt_one hy_lt]
    exact Or.inr rfl
  have hinf_y : infDist y (jumpShrinkMap y) ≤ (1 / 2 : ℝ) * infDist x (jumpShrinkMap x) := by
    calc
      infDist y (jumpShrinkMap y) ≤ dist y z := infDist_le_dist_of_mem hz_mem
      _ = (1 / 2 : ℝ) * ((x : ℝ) / 2) := by
        rw [Subtype.dist_eq, Real.dist_eq]
        dsimp [z, y]
        rw [abs_of_nonneg (by linarith [x.2.1])]
        ring
      _ = (1 / 2 : ℝ) * infDist x (jumpShrinkMap x) := by rw [hinf_x]
  exact ⟨y, hy_mem, by rw [hdyx, hinf_x], hinf_y⟩

/-- `jumpShrinkMap` satisfies `IsAlphaEpsStep (1 / 2) 0`. -/
theorem isAlphaEpsStep_jumpShrinkMap : IsAlphaEpsStep (1 / 2) 0 jumpShrinkMap :=
  isNearestAlphaStep_jumpShrinkMap.isAlphaEpsStep_zero

/-- `jumpShrinkMap` satisfies `IsAlphaStepMap (1 / 2)`. -/
theorem isAlphaStepMap_jumpShrinkMap : IsAlphaStepMap (1 / 2) jumpShrinkMap := by
  intro x y hy
  by_cases hx : (x : ℝ) < 1
  · rw [jumpShrinkMap_of_lt_one hx] at hy
    rcases hy with rfl | rfl
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
      · rw [jumpShrinkMap_of_lt_one zero_lt_one]
        exact Or.inl rfl
      · simp
    · let y' : Set.Icc (0 : ℝ) 1 := ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩
      have hy'_lt : (y' : ℝ) < 1 := by dsimp [y']; linarith [x.2.2]
      let z : Set.Icc (0 : ℝ) 1 := ⟨(y' : ℝ) / 2, by linarith [y'.2.1], by linarith [y'.2.2]⟩
      refine ⟨z, ?_, ?_⟩
      · rw [jumpShrinkMap_of_lt_one hy'_lt]
        exact Or.inr rfl
      · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq]
        dsimp [z, y']
        rw [abs_of_nonpos (by linarith [x.2.1]), abs_of_nonpos (by linarith [x.2.1])]
        linarith
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (not_lt.mp hx)
    rw [jumpShrinkMap_one hx1] at hy
    have hy_le : (y : ℝ) ≤ 1 / 2 := Subtype.coe_le_coe.mpr hy.2
    have hy_lt : (y : ℝ) < 1 := by linarith
    let z : Set.Icc (0 : ℝ) 1 := ⟨(y : ℝ) / 2, by linarith [y.2.1], by linarith [y.2.2]⟩
    refine ⟨z, ?_, ?_⟩
    · rw [jumpShrinkMap_of_lt_one hy_lt]
      exact Or.inr rfl
    · rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hx1]
      dsimp [z]
      rw [abs_of_nonpos (by linarith [y.2.1]), abs_of_nonpos (by linarith)]
      linarith

/-- `jumpShrinkMap` satisfies `IsDistShrinkStep (1 / 2)`. -/
theorem isDistShrinkStep_jumpShrinkMap : IsDistShrinkStep (1 / 2) jumpShrinkMap :=
  isNearestAlphaStep_jumpShrinkMap.isDistShrinkStep

/-- The closure of the range of `jumpShrinkMap` is compact. -/
theorem isCompact_closure_iUnion_jumpShrinkMap :
    IsCompact (closure (⋃ x : Set.Icc (0 : ℝ) 1, jumpShrinkMap x)) :=
  isClosed_closure.isCompact

/-- `jumpShrinkMap` is not Hausdorff-continuous. -/
theorem not_isHausdorffContinuous_jumpShrinkMap : ¬ IsHausdorffContinuous jumpShrinkMap := by
  intro hcont
  let one : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hev := (isHausdorffContinuous_iff.mp hcont) one (1 / 8) (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
  let t : ℝ := 1 - min (δ / 2) (1 / 8)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    have : min (δ / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
    linarith
  have ht1 : t < 1 := by
    dsimp [t]
    have : 0 < min (δ / 2) (1 / 8) := lt_min (half_pos hδ) (by norm_num)
    linarith
  let z : Set.Icc (0 : ℝ) 1 := ⟨t, ht0, ht1.le⟩
  have hz_ball : z ∈ ball one δ := by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hmin_pos : 0 < min (δ / 2) (1 / 8) := lt_min (half_pos hδ) (by norm_num)
    have hmin_le : min (δ / 2) (1 / 8) ≤ δ / 2 := min_le_left _ _
    dsimp [z, one, t]
    rw [abs_of_neg (by linarith)]
    linarith
  have hlt : hausdorffEDist (jumpShrinkMap z) (jumpShrinkMap one) < ENNReal.ofReal (1 / 8) :=
    hball hz_ball
  let w : Set.Icc (0 : ℝ) 1 := ⟨1 / 4, by norm_num, by norm_num⟩
  have hw_mem : w ∈ jumpShrinkMap one := by
    rw [jumpShrinkMap_one (x := one) rfl]
    exact ⟨Subtype.coe_le_coe.mp (by norm_num), Subtype.coe_le_coe.mp (by norm_num)⟩
  have hlt' : hausdorffEDist (jumpShrinkMap one) (jumpShrinkMap z) < ENNReal.ofReal (1 / 8) := by
    simpa [hausdorffEDist_comm] using hlt
  obtain ⟨u, huFz, hwu⟩ := exists_edist_lt_of_hausdorffEDist_lt hw_mem hlt'
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hwu
  rw [jumpShrinkMap_of_lt_one ht1] at huFz
  rcases huFz with rfl | rfl
  · rw [Subtype.dist_eq, Real.dist_eq] at hwu
    norm_num [w] at hwu
  · rw [Subtype.dist_eq, Real.dist_eq] at hwu
    have ht_gt : (3 / 4 : ℝ) < t := by
      dsimp [t]
      have : min (δ / 2) (1 / 8) ≤ 1 / 8 := min_le_right _ _
      linarith
    dsimp [w, z] at hwu
    rw [abs_of_neg (by linarith)] at hwu
    linarith

/-- `jumpShrinkMap` is not Hausdorff-Lipschitz for any constant $\alpha \in \mathbb{R}$. -/
theorem not_isHausdorffLipschitzMap_jumpShrinkMap (α : ℝ) :
    ¬ IsHausdorffLipschitzMap α jumpShrinkMap :=
  fun h ↦ not_isHausdorffContinuous_jumpShrinkMap h.isHausdorffContinuous

/-- `jumpShrinkMap` is not a Nadler multivalued contraction with any constant $L$. -/
theorem not_isMultivaluedContractionWith_jumpShrinkMap (L : ℝ) :
    ¬ IsMultivaluedContractionWith L jumpShrinkMap :=
  fun hL ↦ not_isHausdorffLipschitzMap_jumpShrinkMap L
    (IsMultivaluedContractionWith.isAlphaContractionMap hL).isHausdorffLipschitzMap

/-- `jumpShrinkMap` is not a Nadler multivalued contraction for any constant. -/
theorem not_isMultivaluedContraction_jumpShrinkMap :
    ¬ IsMultivaluedContraction jumpShrinkMap :=
  fun ⟨L, hL⟩ ↦ not_isMultivaluedContractionWith_jumpShrinkMap L hL

end SeparatingWitness

end Papers.arxiv_2104_12393

end
