module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lech Pasicki, "Nonexpansive fixed point
   theorems for primitive uniform spaces", arXiv:2104.03687, https://arxiv.org/abs/2104.03687.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Topology.UniformSpace.QuasiUniformity

/-!
# Core Definitions for Primitive Uniform Spaces (`arXiv:2104.03687v1`)

Foundational definitions and `@[simp]` characterizations from Lech Pasicki, *Nonexpansive fixed
point theorems for primitive uniform spaces* (`arXiv:2104.03687v1`,
`main.tex`), strictly inside `namespace Papers.arxiv_2104_03687`.
-/

@[expose] public section

namespace Papers.arxiv_2104_03687

open UniformSpace
open scoped ENNReal

variable {X : Type*}

/-- A family $\mathcal{B}$ of subsets of $X \times X$ is a *primitive uniformity* on $X$ if it
contains the universal relation $X \times X$ (``). -/
def IsPrimitiveUniformity (ℬ : Set (Set (X × X))) : Prop :=
  Set.univ ∈ ℬ

@[simp, grind =]
lemma isPrimitiveUniformity_iff {ℬ : Set (Set (X × X))} :
    IsPrimitiveUniformity ℬ ↔ Set.univ ∈ ℬ := Iff.rfl

/-- Relations $B \in \mathcal{B}$ admitting $z \in X$ with $A \subseteq B(z)$. -/
def coveringEntourages (ℬ : Set (Set (X × X))) (A : Set X) : Set (Set (X × X)) :=
  {B ∈ ℬ | ∃ z : X, A ⊆ entouragePointBall B z}

@[simp, grind =]
lemma mem_coveringEntourages {ℬ : Set (Set (X × X))} {A : Set X} {B : Set (X × X)} :
    B ∈ coveringEntourages ℬ A ↔ B ∈ ℬ ∧ ∃ z : X, A ⊆ entouragePointBall B z := Iff.rfl

/-- Relations $B \in \mathcal{B}$ with $A \subseteq B(x)$ at $x \in X$. -/
def pointCoveringEntourages (ℬ : Set (Set (X × X))) (A : Set X) (x : X) : Set (Set (X × X)) :=
  {B ∈ ℬ | A ⊆ entouragePointBall B x}

@[simp, grind =]
lemma mem_pointCoveringEntourages {ℬ : Set (Set (X × X))} {A : Set X} {x : X}
    {B : Set (X × X)} :
    B ∈ pointCoveringEntourages ℬ A x ↔ B ∈ ℬ ∧ A ⊆ entouragePointBall B x := Iff.rfl

/-- A point $x \in X$ is a *central point* for $A \subseteq X$ with respect to $\mathcal{B}$
(``, `\eqref{co1}`). -/
def IsCentralPoint (ℬ : Set (Set (X × X))) (A : Set X) (x : X) : Prop :=
  ⋂₀ coveringEntourages ℬ A = ⋂₀ pointCoveringEntourages ℬ A x

@[grind =]
lemma isCentralPoint_iff {ℬ : Set (Set (X × X))} {A : Set X} {x : X} :
    IsCentralPoint ℬ A x ↔ ⋂₀ coveringEntourages ℬ A = ⋂₀ pointCoveringEntourages ℬ A x :=
  Iff.rfl

/-- The *center* $c_{\mathcal{B}}(A)$ of a subset $A \subseteq X$ with respect to $\mathcal{B}$
(``). -/
def setCenter (ℬ : Set (Set (X × X))) (A : Set X) : Set X :=
  {x : X | IsCentralPoint ℬ A x}

@[simp, grind =]
lemma mem_setCenter {ℬ : Set (Set (X × X))} {A : Set X} {x : X} :
    x ∈ setCenter ℬ A ↔ IsCentralPoint ℬ A x := Iff.rfl

/-- A correspondence $F : X \to \mathcal{P}(Y)$ is a *multivalued mapping* if $F(x) \neq \emptyset$
for all $x \in X$. -/
def IsMultivaluedMap {X Y : Type*} (F : X → Set Y) : Prop :=
  ∀ x : X, (F x).Nonempty

@[grind =]
lemma isMultivaluedMap_iff {X Y : Type*} {F : X → Set Y} :
    IsMultivaluedMap F ↔ ∀ x : X, (F x).Nonempty := Iff.rfl

/-- The multivalued image $F(S) = \bigcup_{x \in S} F(x)$ of $S \subseteq X$. -/
def multivaluedImage {X Y : Type*} (F : X → Set Y) (S : Set X) : Set Y :=
  ⋃ x ∈ S, F x

@[simp, grind =]
lemma mem_multivaluedImage {X Y : Type*} {F : X → Set Y} {S : Set X} {y : Y} :
    y ∈ multivaluedImage F S ↔ ∃ x ∈ S, y ∈ F x := by
  simp [multivaluedImage]

/-- Iterated subspace images $F^n(Y) \subseteq Y$ of $F : Y \to \mathcal{P}(Y)$. -/
def iterSubspaceImage {Y : Type*} (F : Y → Set Y) : ℕ → Set Y
  | 0 => Set.univ
  | n + 1 => multivaluedImage F (iterSubspaceImage F n)

@[simp, grind =]
lemma iterSubspaceImage_zero {Y : Type*} (F : Y → Set Y) :
    iterSubspaceImage F 0 = Set.univ := rfl

@[simp, grind =]
lemma iterSubspaceImage_succ {Y : Type*} (F : Y → Set Y) (n : ℕ) :
    iterSubspaceImage F (n + 1) = multivaluedImage F (iterSubspaceImage F n) := rfl

/-- Ambient subset $F^n(Y) \subseteq X$ obtained by embedding `iterSubspaceImage F n` into $X$. -/
def iterSubspaceSet {X : Type*} {Y : Set X} (F : Y → Set Y) (n : ℕ) : Set X :=
  Subtype.val '' iterSubspaceImage F n

lemma iterSubspaceSet_def {X : Type*} {Y : Set X} (F : Y → Set Y) (n : ℕ) :
    iterSubspaceSet F n = Subtype.val '' iterSubspaceImage F n := rfl

@[simp, grind =]
lemma iterSubspaceSet_zero {X : Type*} {Y : Set X} (F : Y → Set Y) :
    iterSubspaceSet F 0 = Y := by
  simp [iterSubspaceSet]

@[simp, grind =]
lemma iterSubspaceSet_succ {X : Type*} {Y : Set X} (F : Y → Set Y) (n : ℕ) :
    iterSubspaceSet F (n + 1) = Subtype.val '' multivaluedImage F (iterSubspaceImage F n) := rfl

/-- Restriction $f|_Y : Y \to \mathcal{P}(Y)$ of an invariant self-map $f : X \to X$ to
$Y \subseteq X$. -/
def restrictSingletonMap {X : Type*} {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y) :
    Y → Set Y :=
  fun y ↦ {⟨f y.1, hf y.2⟩}

lemma restrictSingletonMap_def {X : Type*} {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y) :
    restrictSingletonMap hf = fun y : Y ↦ ({⟨f y.1, hf y.2⟩} : Set Y) := rfl

@[simp, grind =]
lemma restrictSingletonMap_apply {X : Type*} {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y)
    (y : Y) : restrictSingletonMap hf y = {⟨f y.1, hf y.2⟩} := rfl

/-- Relations $B \in \mathcal{B}$ admitting $n \in \mathbb{N}$ and $z \in X$ with
$F^n(Y) \subseteq B(z)$. -/
def mapCoveringEntourages (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) :
    Set (Set (X × X)) :=
  {B ∈ ℬ | ∃ (n : ℕ) (z : X), iterSubspaceSet F n ⊆ entouragePointBall B z}

lemma mapCoveringEntourages_def (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) :
    mapCoveringEntourages ℬ F =
      {B ∈ ℬ | ∃ (n : ℕ) (z : X), iterSubspaceSet F n ⊆ entouragePointBall B z} := rfl

@[simp, grind =]
lemma mem_mapCoveringEntourages {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y}
    {B : Set (X × X)} :
    B ∈ mapCoveringEntourages ℬ F ↔
      B ∈ ℬ ∧ ∃ (n : ℕ) (z : X), iterSubspaceSet F n ⊆ entouragePointBall B z := Iff.rfl

/-- Relations $B \in \mathcal{B}$ admitting $n \in \mathbb{N}$ with $F^n(Y) \subseteq B(x)$ at
$x \in X$. -/
def pointMapCoveringEntourages (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) (x : X) :
    Set (Set (X × X)) :=
  {B ∈ ℬ | ∃ n : ℕ, iterSubspaceSet F n ⊆ entouragePointBall B x}

lemma pointMapCoveringEntourages_def (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y)
    (x : X) :
    pointMapCoveringEntourages ℬ F x =
      {B ∈ ℬ | ∃ n : ℕ, iterSubspaceSet F n ⊆ entouragePointBall B x} := rfl

@[simp, grind =]
lemma mem_pointMapCoveringEntourages {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y} {x : X}
    {B : Set (X × X)} :
    B ∈ pointMapCoveringEntourages ℬ F x ↔
      B ∈ ℬ ∧ ∃ n : ℕ, iterSubspaceSet F n ⊆ entouragePointBall B x := Iff.rfl

/-- A point $x \in X$ is a *central point* for $F : Y \to \mathcal{P}(Y)$ with respect to
$\mathcal{B}$ (``, `\eqref{co2}`). -/
def IsMapCentralPoint (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) (x : X) : Prop :=
  ⋂₀ mapCoveringEntourages ℬ F = ⋂₀ pointMapCoveringEntourages ℬ F x

lemma isMapCentralPoint_def (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) (x : X) :
    IsMapCentralPoint ℬ F x =
      (⋂₀ mapCoveringEntourages ℬ F = ⋂₀ pointMapCoveringEntourages ℬ F x) := rfl

@[grind =]
lemma isMapCentralPoint_iff {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y} {x : X} :
    IsMapCentralPoint ℬ F x ↔
      ⋂₀ mapCoveringEntourages ℬ F = ⋂₀ pointMapCoveringEntourages ℬ F x := Iff.rfl

/-- The *center* $c_{\mathcal{B}}(F)$ of a subspace mapping $F : Y \to \mathcal{P}(Y)$
(``). -/
def mapCenter (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) : Set X :=
  {x : X | IsMapCentralPoint ℬ F x}

lemma mapCenter_def (ℬ : Set (Set (X × X))) {Y : Set X} (F : Y → Set Y) :
    mapCenter ℬ F = {x : X | IsMapCentralPoint ℬ F x} := rfl

@[simp, grind =]
lemma mem_mapCenter {ℬ : Set (Set (X × X))} {Y : Set X} {F : Y → Set Y} {x : X} :
    x ∈ mapCenter ℬ F ↔ IsMapCentralPoint ℬ F x := Iff.rfl

/-- The center $c_{\mathcal{B}}(f|_Y)$ of the restriction of an invariant self-map $f : X \to X$
to $Y \subseteq X$. -/
def resCenter (ℬ : Set (Set (X × X))) {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y) : Set X :=
  mapCenter ℬ (restrictSingletonMap hf)

lemma resCenter_def (ℬ : Set (Set (X × X))) {Y : Set X} {f : X → X} (hf : Set.MapsTo f Y Y) :
    resCenter ℬ hf = mapCenter ℬ (restrictSingletonMap hf) := rfl

@[grind =]
lemma mem_resCenter_iff {ℬ : Set (Set (X × X))} {Y : Set X} {f : X → X}
    {hf : Set.MapsTo f Y Y} {x : X} :
    x ∈ resCenter ℬ hf ↔ x ∈ mapCenter ℬ (restrictSingletonMap hf) := Iff.rfl

/-- A correspondence $F : X \to \mathcal{P}(X)$ is *nonexpansive* with respect to $\mathcal{B}$ if
$F(B(x)) \subseteq B(F(x))$ for all $x \in X$ and $B \in \mathcal{B}$ (``,
`\eqref{co5}`). -/
def IsPrimitiveNonexpansive (ℬ : Set (Set (X × X))) (F : X → Set X) : Prop :=
  ∀ x : X, ∀ B ∈ ℬ, multivaluedImage F (entouragePointBall B x) ⊆ entourageSetBall B (F x)

lemma isPrimitiveNonexpansive_def (ℬ : Set (Set (X × X))) (F : X → Set X) :
    IsPrimitiveNonexpansive ℬ F =
      (∀ x : X, ∀ B ∈ ℬ, multivaluedImage F (entouragePointBall B x) ⊆ entourageSetBall B (F x)) :=
  rfl

@[grind =]
lemma isPrimitiveNonexpansive_iff {ℬ : Set (Set (X × X))} {F : X → Set X} :
    IsPrimitiveNonexpansive ℬ F ↔
      ∀ x : X, ∀ B ∈ ℬ, multivaluedImage F (entouragePointBall B x) ⊆ entourageSetBall B (F x) :=
  Iff.rfl

/-- A single-valued map $f : X \to X$ is *nonexpansive* with respect to $\mathcal{B}$ if
$f(B(x)) \subseteq B(f(x))$ for all $x \in X$ and $B \in \mathcal{B}$ (``). -/
def IsPrimitiveNonexpansiveMap (ℬ : Set (Set (X × X))) (f : X → X) : Prop :=
  ∀ x : X, ∀ B ∈ ℬ, f '' entouragePointBall B x ⊆ entouragePointBall B (f x)

lemma isPrimitiveNonexpansiveMap_def (ℬ : Set (Set (X × X))) (f : X → X) :
    IsPrimitiveNonexpansiveMap ℬ f =
      (∀ x : X, ∀ B ∈ ℬ, f '' entouragePointBall B x ⊆ entouragePointBall B (f x)) := rfl

@[grind =]
lemma isPrimitiveNonexpansiveMap_iff {ℬ : Set (Set (X × X))} {f : X → X} :
    IsPrimitiveNonexpansiveMap ℬ f ↔
      ∀ x : X, ∀ B ∈ ℬ, f '' entouragePointBall B x ⊆ entouragePointBall B (f x) := Iff.rfl

/-- The single-valued *center composition* $(c_{\mathcal{B}} \circ F)(x)$, returning the unique
central point $u$ when $c_{\mathcal{B}}(F(x)) = \{u\}$ and defaulting to $x$ otherwise. -/
noncomputable def centerComp (ℬ : Set (Set (X × X))) (F : X → Set X) (x : X) : X := by
  classical exact if h : ∃ u : X, setCenter ℬ (F x) = {u} then h.choose else x

lemma centerComp_def (ℬ : Set (Set (X × X))) (F : X → Set X) (x : X) :
    centerComp ℬ F x =
      by classical exact if h : ∃ u : X, setCenter ℬ (F x) = {u} then h.choose else x :=
  rfl

/-- The *natural primitive base* on a pseudometric space $X$, consisting of all open metric
relations $\{(x, y) \in X \times X \mid d(x, y) < r\}$ for $r > 0$ together with $X \times X$. -/
def naturalPrimitiveBase (X : Type*) [PseudoMetricSpace X] : Set (Set (X × X)) :=
  (⋃ r > (0 : ℝ), {{p : X × X | dist p.1 p.2 < r}}) ∪ {Set.univ}

lemma naturalPrimitiveBase_def (X : Type*) [PseudoMetricSpace X] :
    naturalPrimitiveBase X = (⋃ r > (0 : ℝ), {{p : X × X | dist p.1 p.2 < r}}) ∪ {Set.univ} :=
  rfl

@[simp, grind =]
lemma mem_naturalPrimitiveBase_iff {X : Type*} [PseudoMetricSpace X] {B : Set (X × X)} :
    B ∈ naturalPrimitiveBase X ↔
      (∃ r > (0 : ℝ), B = {p : X × X | dist p.1 p.2 < r}) ∨ B = Set.univ := by
  simp [naturalPrimitiveBase, or_comm]

/-- Pointwise asymptotic covering radius of $F : Y \to \mathcal{P}(Y)$ at $x \in X$
(`\eqref{co3}`). -/
noncomputable def iterRadiusAt {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y)
    (x : X) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0∞) (_ : 0 < t) (_ : ∃ n : ℕ, iterSubspaceSet F n ⊆ Metric.eball x t), t

lemma iterRadiusAt_def {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y) (x : X) :
    iterRadiusAt F x =
      ⨅ (t : ℝ≥0∞) (_ : 0 < t) (_ : ∃ n : ℕ, iterSubspaceSet F n ⊆ Metric.eball x t), t := rfl

/-- Global asymptotic Chebyshev radius $r(F) = \inf_{z \in X} \mathrm{iterRadiusAt}(F, z)$
(`\eqref{co3}`). -/
noncomputable def iterRadius {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y) :
    ℝ≥0∞ :=
  ⨅ z : X, iterRadiusAt F z

lemma iterRadius_def {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y) :
    iterRadius F = ⨅ z : X, iterRadiusAt F z := rfl

/-- Metric *mapping center* $c(F) = \{x \in X \mid \mathrm{iterRadiusAt}(F, x) = r(F)\}$
(``, `\eqref{co3}`). -/
def metricMapCenter {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y) : Set X :=
  {x : X | iterRadiusAt F x = iterRadius F}

lemma metricMapCenter_def {X : Type*} [PseudoMetricSpace X] {Y : Set X} (F : Y → Set Y) :
    metricMapCenter F = {x : X | iterRadiusAt F x = iterRadius F} := rfl

@[simp, grind =]
lemma mem_metricMapCenter {X : Type*} [PseudoMetricSpace X] {Y : Set X} {F : Y → Set Y} {x : X} :
    x ∈ metricMapCenter F ↔ iterRadiusAt F x = iterRadius F := Iff.rfl

end Papers.arxiv_2104_03687
