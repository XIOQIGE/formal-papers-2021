module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Jia, Michael Mislove, Vladimir
   Zamdzhiev, "The Central Valuations Monad", arXiv:2111.10873,
   https://arxiv.org/abs/2111.10873, DOI: https://doi.org/10.4230/LIPIcs.CALCO.2021.18. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10873.Kleisli

/-!
# Jones's Product-Topology Fubini Theorem for Topological Valuations

This module proves Claire Jones's product-topology Fubini theorem for subprobability valuations on
arbitrary topological spaces $X$ and $Y$ (Jones 1990, *Probabilistic Non-determinism*, Ph.D.
Thesis, University of Edinburgh, Lemma 2.37), cited and used in Section 1 (line 135) and Section 2,
Theorem 4 (line 220) of Xiaodong Jia, Michael Mislove, and Vladimir Zamdzhiev, *The Central
Valuations Monad* (`arXiv:2111.10873v1`):

- **Open cross-sections**: for any product-open set $W \in \mathcal{O}(X \times Y)$, the left
  cross-section $W_x = \{y \in Y \mid (x, y) \in W\} \in \mathcal{O}Y$ (`sectionLeft`) and the
  right cross-section $W^y = \{x \in X \mid (x, y) \in W\} \in \mathcal{O}X$ (`sectionRight`) are
  open sets, and the section evaluations $x \mapsto \mu(W_x)$ and $y \mapsto \nu(W^y)$ are lower
  semi-continuous (`lowerSemicontinuous_sectionLeft`, `lowerSemicontinuous_sectionRight`).
- **Finite unions of open rectangles**: for any finite list of open rectangles
  $L : \mathrm{List}(\mathcal{O}X \times \mathcal{O}Y)$, modularity and frame distributivity yield
  $$\int_{x \in X} \mu((\mathrm{rectListUnion}\, L)_x)\, d\nu =
    \int_{y \in Y} \nu((\mathrm{rectListUnion}\, L)^y)\, d\mu$$
  (`choquetIntegral_sectionLeft_rectListUnion_eq`).
- **Product-open Fubini identity**: expressing any product-open set $W \in \mathcal{O}(X \times Y)$
  as the directed supremum of finite unions of open rectangles contained in $W$ and applying
  Scott-continuity of the Choquet integral (`isLUB_choquetIntegral_of_directed`) gives
  $$\int_{x \in X} \mu(W_x)\, d\nu = \int_{y \in Y} \nu(W^y)\, d\mu$$
  (`choquetIntegral_sectionLeft_eq_sectionRight`).
- **Jones's Product-Topology Fubini Theorem** (`choquetIntegral_prod_swap`): for any topological
  spaces $X$ and $Y$, valuations $\nu \in \mathcal{V}X$ and $\mu \in \mathcal{V}Y$, and
  lower semi-continuous function $H : X \times Y \to [0, 1]$ with respect to the product topology on
  $X \times Y$,
  $$\int_{x \in X} \int_{y \in Y} H(x, y)\, d\mu\, d\nu =
    \int_{y \in Y} \int_{x \in X} H(x, y)\, d\nu\, d\mu.$$

## Main declarations

- `Papers.arxiv_2111_10873.sectionLeft`, `Papers.arxiv_2111_10873.sectionRight`: open left and
  right cross-sections of a product-open set $W \in \mathcal{O}(X \times Y)$.
- `Papers.arxiv_2111_10873.lowerSemicontinuous_sectionLeft`,
  `Papers.arxiv_2111_10873.lowerSemicontinuous_sectionRight`: lower semi-continuity of
  $x \mapsto \mu(W_x)$ and $y \mapsto \nu(W^y)$.
- `Papers.arxiv_2111_10873.choquetIntegral_sectionLeft_eq_sectionRight`: open-set Fubini identity
  $\int_{x \in X} \mu(W_x)\, d\nu = \int_{y \in Y} \nu(W^y)\, d\mu$ for product-open sets
  $W \in \mathcal{O}(X \times Y)$.
- `Papers.arxiv_2111_10873.lowerSemicontinuous_choquetIntegral_fst`,
  `Papers.arxiv_2111_10873.lowerSemicontinuous_choquetIntegral_snd`: lower semi-continuity of
  parametric Choquet integrals of product-topology lower semi-continuous functions.
- `Papers.arxiv_2111_10873.choquetIntegral_prod_swap`: Jones's product-topology Fubini theorem for
  valuations.

## Source correspondence

- `Cental-valuations.tex`:
  - Section 1, lines 134–135: discussion of product valuations and Jones 1990 Lemma 2.37.
  - Section 2, Theorem 4 (`mainth`), line 220: application of Jones 1990 Lemma 2.37 to swap
    Choquet integrals over $X \times Y$ when $H : X \times Y \to [0, 1]$ is lower semi-continuous in
    the product topology.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology unitInterval

namespace Papers.arxiv_2111_10873

section ProductTopologyFubini

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Open rectangle $U \times V \in \mathcal{O}(X \times Y)$ of $U \in \mathcal{O}X$ and
$V \in \mathcal{O}Y$. -/
def prodOpen (U : Opens X) (V : Opens Y) : Opens (X × Y) :=
  ⟨(U : Set X) ×ˢ (V : Set Y), U.isOpen.prod V.isOpen⟩

@[simp]
theorem coe_prodOpen (U : Opens X) (V : Opens Y) :
    ((prodOpen U V : Opens (X × Y)) : Set (X × Y)) = (U : Set X) ×ˢ (V : Set Y) :=
  rfl

@[simp]
theorem mem_prodOpen_iff (U : Opens X) (V : Opens Y) (p : X × Y) :
    p ∈ prodOpen U V ↔ p.1 ∈ U ∧ p.2 ∈ V :=
  Iff.rfl

/-- Intersection of two open rectangles is the rectangle of their intersections:
$(U_1 \times V_1) \sqcap (U_2 \times V_2) = (U_1 \sqcap U_2) \times (V_1 \sqcap V_2)$. -/
@[simp]
theorem prodOpen_inf_prodOpen (U₁ U₂ : Opens X) (V₁ V₂ : Opens Y) :
    prodOpen U₁ V₁ ⊓ prodOpen U₂ V₂ = prodOpen (U₁ ⊓ U₂) (V₁ ⊓ V₂) := by
  ext ⟨x, y⟩
  change (x ∈ U₁ ∧ y ∈ V₁) ∧ (x ∈ U₂ ∧ y ∈ V₂) ↔ (x ∈ U₁ ∧ x ∈ U₂) ∧ (y ∈ V₁ ∧ y ∈ V₂)
  tauto

/-- Coordinate-swapped open set $\mathrm{Prod.swap}^{-1}(W) \in \mathcal{O}(Y \times X)$ of
$W \in \mathcal{O}(X \times Y)$. -/
def swapOpen (W : Opens (X × Y)) : Opens (Y × X) :=
  ⟨Prod.swap ⁻¹' (W : Set (X × Y)), W.isOpen.preimage continuous_swap⟩

@[simp]
theorem mem_swapOpen_iff (W : Opens (X × Y)) (q : Y × X) :
    q ∈ swapOpen W ↔ (q.2, q.1) ∈ W :=
  Iff.rfl

@[simp]
theorem swapOpen_swapOpen (W : Opens (X × Y)) :
    swapOpen (swapOpen W) = W :=
  rfl

@[simp]
theorem swapOpen_prodOpen (U : Opens X) (V : Opens Y) :
    swapOpen (prodOpen U V) = prodOpen V U := by
  ext ⟨y, x⟩
  exact and_comm

@[simp]
theorem swapOpen_bot : swapOpen (⊥ : Opens (X × Y)) = ⊥ :=
  rfl

@[simp]
theorem swapOpen_sup (W₁ W₂ : Opens (X × Y)) :
    swapOpen (W₁ ⊔ W₂) = swapOpen W₁ ⊔ swapOpen W₂ :=
  rfl

/-- Left open cross-section $W_x = \{y \in Y \mid (x, y) \in W\} \in \mathcal{O}Y$ of a product-open
set $W \in \mathcal{O}(X \times Y)$ at $x \in X$. -/
def sectionLeft (W : Opens (X × Y)) (x : X) : Opens Y :=
  ⟨(fun y : Y ↦ (x, y)) ⁻¹' (W : Set (X × Y)),
    W.isOpen.preimage (continuous_const.prodMk continuous_id)⟩

/-- Right open cross-section $W^y = \{x \in X \mid (x, y) \in W\} \in \mathcal{O}X$ of a
product-open set $W \in \mathcal{O}(X \times Y)$ at $y \in Y$. -/
def sectionRight (W : Opens (X × Y)) (y : Y) : Opens X :=
  ⟨(fun x : X ↦ (x, y)) ⁻¹' (W : Set (X × Y)),
    W.isOpen.preimage (continuous_id.prodMk continuous_const)⟩

@[simp]
theorem mem_sectionLeft_iff (W : Opens (X × Y)) (x : X) (y : Y) :
    y ∈ sectionLeft W x ↔ (x, y) ∈ W :=
  Iff.rfl

@[simp]
theorem mem_sectionRight_iff (W : Opens (X × Y)) (y : Y) (x : X) :
    x ∈ sectionRight W y ↔ (x, y) ∈ W :=
  Iff.rfl

@[simp]
theorem sectionLeft_swapOpen (W : Opens (X × Y)) (y : Y) :
    sectionLeft (swapOpen W) y = sectionRight W y :=
  rfl

@[simp]
theorem sectionRight_swapOpen (W : Opens (X × Y)) (x : X) :
    sectionRight (swapOpen W) x = sectionLeft W x :=
  rfl

@[simp]
theorem sectionLeft_bot (x : X) :
    sectionLeft (⊥ : Opens (X × Y)) x = ⊥ :=
  rfl

@[simp]
theorem sectionRight_bot (y : Y) :
    sectionRight (⊥ : Opens (X × Y)) y = ⊥ :=
  rfl

@[simp]
theorem sectionLeft_sup (W₁ W₂ : Opens (X × Y)) (x : X) :
    sectionLeft (W₁ ⊔ W₂) x = sectionLeft W₁ x ⊔ sectionLeft W₂ x :=
  rfl

@[simp]
theorem sectionRight_sup (W₁ W₂ : Opens (X × Y)) (y : Y) :
    sectionRight (W₁ ⊔ W₂) y = sectionRight W₁ y ⊔ sectionRight W₂ y :=
  rfl

@[simp]
theorem sectionLeft_inf (W₁ W₂ : Opens (X × Y)) (x : X) :
    sectionLeft (W₁ ⊓ W₂) x = sectionLeft W₁ x ⊓ sectionLeft W₂ x :=
  rfl

@[simp]
theorem sectionRight_inf (W₁ W₂ : Opens (X × Y)) (y : Y) :
    sectionRight (W₁ ⊓ W₂) y = sectionRight W₁ y ⊓ sectionRight W₂ y :=
  rfl

theorem sectionLeft_mono {W₁ W₂ : Opens (X × Y)} (h : W₁ ≤ W₂) (x : X) :
    sectionLeft W₁ x ≤ sectionLeft W₂ x :=
  fun _ hy ↦ h hy

theorem sectionRight_mono {W₁ W₂ : Opens (X × Y)} (h : W₁ ≤ W₂) (y : Y) :
    sectionRight W₁ y ≤ sectionRight W₂ y :=
  fun _ hx ↦ h hx

/-- For an open rectangle `prodOpen U V` and any valuation `μ : Valuation Y`,
`μ (sectionLeft (prodOpen U V) x) = openIndicator (μ V) U x`. -/
theorem apply_sectionLeft_prodOpen (μ : Valuation Y) (U : Opens X) (V : Opens Y) (x : X) :
    μ (sectionLeft (prodOpen U V) x) = openIndicator (μ V) U x := by
  classical
  by_cases hx : x ∈ U
  · have hsec : sectionLeft (prodOpen U V) x = V := by
      ext y
      exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hx, hy⟩⟩
    rw [hsec, openIndicator_of_mem _ hx]
  · have hsec : sectionLeft (prodOpen U V) x = ⊥ := by
      ext y
      change (x ∈ U ∧ y ∈ V) ↔ False
      simp [hx]
    rw [hsec, μ.apply_bot, openIndicator_of_notMem _ hx]

/-- For an open rectangle `prodOpen U V` and any valuation `ν : Valuation X`,
`ν (sectionRight (prodOpen U V) y) = openIndicator (ν U) V y`. -/
theorem apply_sectionRight_prodOpen (ν : Valuation X) (U : Opens X) (V : Opens Y) (y : Y) :
    ν (sectionRight (prodOpen U V) y) = openIndicator (ν U) V y := by
  rw [← sectionLeft_swapOpen, swapOpen_prodOpen]
  exact apply_sectionLeft_prodOpen ν V U y

/-- Union of a finite list of open rectangles `L : List (Opens X × Opens Y)`. -/
def rectListUnion : List (Opens X × Opens Y) → Opens (X × Y)
  | [] => ⊥
  | p :: L => prodOpen p.1 p.2 ⊔ rectListUnion L

@[simp]
theorem rectListUnion_nil :
    rectListUnion ([] : List (Opens X × Opens Y)) = ⊥ :=
  rfl

@[simp]
theorem rectListUnion_cons (p : Opens X × Opens Y) (L : List (Opens X × Opens Y)) :
    rectListUnion (p :: L) = prodOpen p.1 p.2 ⊔ rectListUnion L :=
  rfl

@[simp]
theorem rectListUnion_append (L₁ L₂ : List (Opens X × Opens Y)) :
    rectListUnion (L₁ ++ L₂) = rectListUnion L₁ ⊔ rectListUnion L₂ := by
  induction L₁ with
  | nil =>
    simp
  | cons p L₁ ih =>
    simp [ih, sup_assoc]

@[simp]
theorem swapOpen_rectListUnion (L : List (Opens X × Opens Y)) :
    swapOpen (rectListUnion L) = rectListUnion (L.map Prod.swap) := by
  induction L with
  | nil =>
    rfl
  | cons p L ih =>
    simp [ih]

/-- Binary intersection of an open rectangle `prodOpen U V` with a finite union of open rectangles
`rectListUnion L` distributes across the list `L`. -/
theorem prodOpen_inf_rectListUnion (U : Opens X) (V : Opens Y)
    (L : List (Opens X × Opens Y)) :
    prodOpen U V ⊓ rectListUnion L =
      rectListUnion (L.map (fun q ↦ (U ⊓ q.1, V ⊓ q.2))) := by
  induction L with
  | nil =>
    simp
  | cons q L ih =>
    rw [rectListUnion_cons, inf_sup_left, prodOpen_inf_prodOpen, ih]
    rfl

/-- Intersection of all first projections in a list `L : List (Opens X × Opens Y)`. -/
def listInfFst : List (Opens X × Opens Y) → Opens X
  | [] => ⊤
  | p :: L => p.1 ⊓ listInfFst L

theorem mem_listInfFst_iff (L : List (Opens X × Opens Y)) (x : X) :
    x ∈ listInfFst L ↔ ∀ p ∈ L, x ∈ p.1 := by
  induction L with
  | nil =>
    simp [listInfFst]
  | cons p L ih =>
    change (x ∈ p.1 ∧ x ∈ listInfFst L) ↔ ∀ q ∈ p :: L, x ∈ q.1
    rw [ih, List.forall_mem_cons]

/-- Directed set of finite unions of open rectangles contained in `W : Opens (X × Y)`. -/
def rectApproxSet (W : Opens (X × Y)) : Set (Opens (X × Y)) :=
  {U : Opens (X × Y) | ∃ L : List (Opens X × Opens Y), U = rectListUnion L ∧ rectListUnion L ≤ W}

theorem rectApproxSet_nonempty (W : Opens (X × Y)) :
    (rectApproxSet W).Nonempty :=
  ⟨⊥, [], rfl, bot_le⟩

theorem directedOn_rectApproxSet (W : Opens (X × Y)) :
    DirectedOn (· ≤ ·) (rectApproxSet W) := by
  rintro U₁ ⟨L₁, rfl, hL₁⟩ U₂ ⟨L₂, rfl, hL₂⟩
  refine ⟨rectListUnion (L₁ ++ L₂), ⟨L₁ ++ L₂, rfl, ?_⟩, ?_, ?_⟩
  · rw [rectListUnion_append]
    exact sup_le hL₁ hL₂
  · rw [rectListUnion_append]
    exact le_sup_left
  · rw [rectListUnion_append]
    exact le_sup_right

/-- For every `W : Opens (X × Y)` and `x : X`, `sectionLeft W x` is the least upper bound of
`(fun U ↦ sectionLeft U x) '' rectApproxSet W`. -/
theorem isLUB_sectionLeft_rectApproxSet (W : Opens (X × Y)) (x : X) :
    IsLUB ((fun U : Opens (X × Y) ↦ sectionLeft U x) '' rectApproxSet W)
      (sectionLeft W x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨U, ⟨L, rfl, hL⟩, rfl⟩
    exact sectionLeft_mono hL x
  · intro B hB y hy
    have hxy : (x, y) ∈ (W : Set (X × Y)) := hy
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.mp W.isOpen x y hxy
    let U₀ : Opens X := ⟨u, hu⟩
    let V₀ : Opens Y := ⟨v, hv⟩
    have hUV : rectListUnion [(U₀, V₀)] ≤ W := by
      simp only [rectListUnion_cons, rectListUnion_nil, sup_bot_eq]
      exact huv
    have hmem : sectionLeft (rectListUnion [(U₀, V₀)]) x ∈
        (fun U : Opens (X × Y) ↦ sectionLeft U x) '' rectApproxSet W :=
      ⟨rectListUnion [(U₀, V₀)], ⟨[(U₀, V₀)], rfl, hUV⟩, rfl⟩
    have hle : sectionLeft (rectListUnion [(U₀, V₀)]) x ≤ B := hB hmem
    have hy0 : y ∈ sectionLeft (rectListUnion [(U₀, V₀)]) x := by
      simp only [rectListUnion_cons, rectListUnion_nil, sup_bot_eq, mem_sectionLeft_iff,
        mem_prodOpen_iff]
      exact ⟨hxu, hyv⟩
    exact hle hy0

/-- For any list `L : List (Opens X × Opens Y)` and point `x₀ : X`, there is an open neighborhood
`U₀ : Opens X` of `x₀` such that
`sectionLeft (rectListUnion L) x₀ ≤ sectionLeft (rectListUnion L) x` for every `x ∈ U₀`. -/
theorem exists_open_le_sectionLeft_rectListUnion (L : List (Opens X × Opens Y)) (x₀ : X) :
    ∃ U₀ : Opens X, x₀ ∈ U₀ ∧
      ∀ x ∈ U₀, sectionLeft (rectListUnion L) x₀ ≤ sectionLeft (rectListUnion L) x := by
  induction L with
  | nil =>
    exact ⟨⊤, trivial, fun _ _ ↦ le_rfl⟩
  | cons p L ih =>
    obtain ⟨U₁, hx₁, hU₁⟩ := ih
    classical
    by_cases hxp : x₀ ∈ p.1
    · refine ⟨p.1 ⊓ U₁, ⟨hxp, hx₁⟩, fun x hx y hy ↦ ?_⟩
      rcases hy with hyp | hyL
      · exact Or.inl ⟨hx.1, hyp.2⟩
      · exact Or.inr (hU₁ x hx.2 hyL)
    · refine ⟨U₁, hx₁, fun x hx y hy ↦ ?_⟩
      rcases hy with hyp | hyL
      · exact absurd hyp.1 hxp
      · exact Or.inr (hU₁ x hx hyL)

theorem directedOn_image_sectionLeft (W : Opens (X × Y)) (x : X) :
    DirectedOn (· ≤ ·)
      ((fun U : Opens (X × Y) ↦ sectionLeft U x) '' rectApproxSet W) := by
  rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩
  obtain ⟨U, hU, h₁, h₂⟩ := directedOn_rectApproxSet W U₁ hU₁ U₂ hU₂
  exact ⟨sectionLeft U x, ⟨U, hU, rfl⟩, sectionLeft_mono h₁ x, sectionLeft_mono h₂ x⟩

/-- For any product-open set `W : Opens (X × Y)` and any valuation `μ : Valuation Y`, the section
evaluation map `fun x : X ↦ μ (sectionLeft W x)` is lower semi-continuous on `X`. -/
theorem lowerSemicontinuous_sectionLeft (W : Opens (X × Y)) (μ : Valuation Y) :
    LowerSemicontinuous (fun x : X ↦ μ (sectionLeft W x)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  rw [isOpen_iff_forall_mem_open]
  intro x₀ hx₀
  simp only [mem_preimage, mem_Ioi] at hx₀
  have hS_ne :
      ((fun U : Opens (X × Y) ↦ sectionLeft U x₀) '' rectApproxSet W).Nonempty :=
    (rectApproxSet_nonempty W).image _
  have hS_dir :
      DirectedOn (· ≤ ·)
        ((fun U : Opens (X × Y) ↦ sectionLeft U x₀) '' rectApproxSet W) :=
    directedOn_image_sectionLeft W x₀
  have hlub :
      IsLUB (⇑μ '' ((fun U : Opens (X × Y) ↦ sectionLeft U x₀) '' rectApproxSet W))
        (μ (sectionLeft W x₀)) :=
    μ.scottContinuous hS_ne hS_dir (isLUB_sectionLeft_rectApproxSet W x₀)
  have hex :
      ∃ L : List (Opens X × Opens Y),
        rectListUnion L ≤ W ∧ t < μ (sectionLeft (rectListUnion L) x₀) := by
    by_contra! hle
    have hub :
        t ∈ upperBounds
          (⇑μ '' ((fun U : Opens (X × Y) ↦ sectionLeft U x₀) '' rectApproxSet W)) := by
      rintro _ ⟨_, ⟨U, ⟨L, rfl, hLW⟩, rfl⟩, rfl⟩
      exact hle L hLW
    exact not_le_of_gt hx₀ (hlub.2 hub)
  obtain ⟨L, hLW, hlt⟩ := hex
  obtain ⟨U₀, hxU₀, hU₀⟩ := exists_open_le_sectionLeft_rectListUnion L x₀
  refine ⟨(U₀ : Set X), ?_, U₀.isOpen, hxU₀⟩
  intro x hx
  simp only [mem_preimage, mem_Ioi]
  exact hlt.trans_le (μ.monotone ((hU₀ x hx).trans (sectionLeft_mono hLW x)))

/-- For any product-open set `W : Opens (X × Y)` and any valuation `ν : Valuation X`, the section
evaluation map `fun y : Y ↦ ν (sectionRight W y)` is lower semi-continuous on `Y`. -/
theorem lowerSemicontinuous_sectionRight (W : Opens (X × Y)) (ν : Valuation X) :
    LowerSemicontinuous (fun y : Y ↦ ν (sectionRight W y)) :=
  lowerSemicontinuous_sectionLeft (swapOpen W) ν

/-- Single-rectangle Fubini identity: for `U : Opens X` and `V : Opens Y`,
$$\int_{x \in X} \mu((U \times V)_x)\, d\nu = \nu(U) \cdot \mu(V) =
  \int_{y \in Y} \nu((U \times V)^y)\, d\mu.$$ -/
theorem choquetIntegral_sectionLeft_prodOpen_eq (ν : Valuation X) (μ : Valuation Y)
    (U : Opens X) (V : Opens Y) :
    choquetIntegral ν (fun x : X ↦ μ (sectionLeft (prodOpen U V) x)) =
      choquetIntegral μ (fun y : Y ↦ ν (sectionRight (prodOpen U V) y)) := by
  ext
  have h1 :
      (fun x : X ↦ μ (sectionLeft (prodOpen U V) x)) = openIndicator (μ V) U :=
    funext (apply_sectionLeft_prodOpen μ U V)
  have h2 :
      (fun y : Y ↦ ν (sectionRight (prodOpen U V) y)) = openIndicator (ν U) V :=
    funext (apply_sectionRight_prodOpen ν U V)
  rw [h1, h2, choquetIntegral_openIndicator, choquetIntegral_openIndicator, mul_comm]

/-- Modularity identity on `sectionLeft` of a list union `rectListUnion (p :: L)`: for any valuation
`μ : Valuation Y`, the Choquet integral of `x ↦ μ (sectionLeft (rectListUnion (p :: L)) x)` plus
that of `x ↦ μ (sectionLeft (rectListUnion (L.map (fun q ↦ (p.1 ⊓ q.1, p.2 ⊓ q.2)))) x)` equals the
Choquet integral of `x ↦ μ (sectionLeft (prodOpen p.1 p.2) x)` plus that of
`x ↦ μ (sectionLeft (rectListUnion L) x)`. -/
theorem choquetIntegral_sectionLeft_rectListUnion_cons (ν : Valuation X) (μ : Valuation Y)
    (p : Opens X × Opens Y) (L : List (Opens X × Opens Y)) :
    (choquetIntegral ν (fun x : X ↦ μ (sectionLeft (rectListUnion (p :: L)) x)) : ℝ) +
      (choquetIntegral ν
        (fun x : X ↦
          μ (sectionLeft (rectListUnion (L.map (fun q ↦ (p.1 ⊓ q.1, p.2 ⊓ q.2)))) x)) : ℝ) =
      (choquetIntegral ν (fun x : X ↦ μ (sectionLeft (prodOpen p.1 p.2) x)) : ℝ) +
        (choquetIntegral ν (fun x : X ↦ μ (sectionLeft (rectListUnion L) x)) : ℝ) := by
  let L' := L.map (fun q : Opens X × Opens Y ↦ (p.1 ⊓ q.1, p.2 ⊓ q.2))
  let f₁ : X → I := fun x ↦ μ (sectionLeft (rectListUnion (p :: L)) x)
  let f₂ : X → I := fun x ↦ μ (sectionLeft (rectListUnion L') x)
  let g₁ : X → I := fun x ↦ μ (sectionLeft (prodOpen p.1 p.2) x)
  let g₂ : X → I := fun x ↦ μ (sectionLeft (rectListUnion L) x)
  have hf₁ : LowerSemicontinuous f₁ := lowerSemicontinuous_sectionLeft _ μ
  have hf₂ : LowerSemicontinuous f₂ := lowerSemicontinuous_sectionLeft _ μ
  have hg₁ : LowerSemicontinuous g₁ := lowerSemicontinuous_sectionLeft _ μ
  have hg₂ : LowerSemicontinuous g₂ := lowerSemicontinuous_sectionLeft _ μ
  have hmid : midpointMap f₁ f₂ = midpointMap g₁ g₂ := by
    ext x
    simp only [coe_midpointMap, f₁, f₂, g₁, g₂, L']
    have hmod := μ.modular (sectionLeft (prodOpen p.1 p.2) x) (sectionLeft (rectListUnion L) x)
    rw [← sectionLeft_sup, ← rectListUnion_cons, ← sectionLeft_inf,
      prodOpen_inf_rectListUnion] at hmod
    linarith
  have hint :=
    (choquetIntegral_midpoint ν hf₁ hf₂).symm.trans
      ((congrArg (fun h : X → I ↦ (choquetIntegral ν h : ℝ)) hmid).trans
        (choquetIntegral_midpoint ν hg₁ hg₂))
  linarith

/-- Finite-rectangle-union Fubini identity: for any finite list of open rectangles
`L : List (Opens X × Opens Y)`,
$$\int_{x \in X} \mu((\mathrm{rectListUnion}\, L)_x)\, d\nu =
  \int_{y \in Y} \nu((\mathrm{rectListUnion}\, L)^y)\, d\mu.$$ -/
theorem choquetIntegral_sectionLeft_rectListUnion_eq (ν : Valuation X) (μ : Valuation Y)
    (L : List (Opens X × Opens Y)) :
    choquetIntegral ν (fun x : X ↦ μ (sectionLeft (rectListUnion L) x)) =
      choquetIntegral μ (fun y : Y ↦ ν (sectionRight (rectListUnion L) y)) := by
  suffices hlen :
      ∀ (n : ℕ) (M : List (Opens X × Opens Y)), M.length = n →
        (choquetIntegral ν (fun x : X ↦ μ (sectionLeft (rectListUnion M) x)) : ℝ) =
          (choquetIntegral μ (fun y : Y ↦ ν (sectionRight (rectListUnion M) y)) : ℝ) by
    ext
    exact hlen L.length L rfl
  intro n
  induction n with
  | zero =>
    intro M hM
    cases M with
    | nil =>
      have h0x :
          (fun x : X ↦ μ (sectionLeft (rectListUnion []) x)) = fun _ ↦ 0 := by
        ext x
        simp
      have h0y :
          (fun y : Y ↦ ν (sectionRight (rectListUnion []) y)) = fun _ ↦ 0 := by
        ext y
        simp
      rw [h0x, h0y, choquetIntegral_zero, choquetIntegral_zero]
    | cons p M =>
      simp at hM
  | succ n ih =>
    intro M hM
    cases M with
    | nil =>
      simp at hM
    | cons p L =>
      have hL : L.length = n := Nat.succ.inj hM
      let L' := L.map (fun q : Opens X × Opens Y ↦ (p.1 ⊓ q.1, p.2 ⊓ q.2))
      have hL' : L'.length = n := by
        simp [L', hL]
      have hleft := choquetIntegral_sectionLeft_rectListUnion_cons ν μ p L
      have hright_raw :=
        choquetIntegral_sectionLeft_rectListUnion_cons μ ν p.swap (L.map Prod.swap)
      have hmap_swap :
          (L.map Prod.swap).map (fun q : Opens Y × Opens X ↦ (p.swap.1 ⊓ q.1, p.swap.2 ⊓ q.2)) =
            L'.map Prod.swap := by
        simp [L', List.map_map, Function.comp_def]
      have hright :
          (choquetIntegral μ (fun y : Y ↦ ν (sectionRight (rectListUnion (p :: L)) y)) : ℝ) +
            (choquetIntegral μ
              (fun y : Y ↦ ν (sectionRight (rectListUnion L') y)) : ℝ) =
            (choquetIntegral μ (fun y : Y ↦ ν (sectionRight (prodOpen p.1 p.2) y)) : ℝ) +
              (choquetIntegral μ (fun y : Y ↦ ν (sectionRight (rectListUnion L) y)) : ℝ) := by
        rw [hmap_swap] at hright_raw
        have h1 :
            (fun y : Y ↦ ν (sectionRight (rectListUnion (p :: L)) y)) =
              fun y : Y ↦ ν (sectionLeft (rectListUnion (p.swap :: L.map Prod.swap)) y) := by
          ext y
          rw [← sectionLeft_swapOpen, swapOpen_rectListUnion, List.map_cons]
        have h2 :
            (fun y : Y ↦ ν (sectionRight (rectListUnion L') y)) =
              fun y : Y ↦ ν (sectionLeft (rectListUnion (L'.map Prod.swap)) y) := by
          ext y
          rw [← sectionLeft_swapOpen, swapOpen_rectListUnion]
        have h3 :
            (fun y : Y ↦ ν (sectionRight (prodOpen p.1 p.2) y)) =
              fun y : Y ↦ ν (sectionLeft (prodOpen p.swap.1 p.swap.2) y) := by
          ext y
          rw [← sectionLeft_swapOpen, swapOpen_prodOpen]
          rfl
        have h4 :
            (fun y : Y ↦ ν (sectionRight (rectListUnion L) y)) =
              fun y : Y ↦ ν (sectionLeft (rectListUnion (L.map Prod.swap)) y) := by
          ext y
          rw [← sectionLeft_swapOpen, swapOpen_rectListUnion]
        rw [h1, h2, h3, h4]
        exact hright_raw
      have ihL := ih L hL
      have ihL' := ih L' hL'
      have hp :=
        congrArg (fun z : I ↦ (z : ℝ)) (choquetIntegral_sectionLeft_prodOpen_eq ν μ p.1 p.2)
      linarith

/-- **Open-Set Product Fubini Theorem**: for any product-open set $W \in \mathcal{O}(X \times Y)$
and valuations $\nu \in \mathcal{V}X$ and $\mu \in \mathcal{V}Y$,
$$\int_{x \in X} \mu(W_x)\, d\nu = \int_{y \in Y} \nu(W^y)\, d\mu.$$ -/
theorem choquetIntegral_sectionLeft_eq_sectionRight (ν : Valuation X) (μ : Valuation Y)
    (W : Opens (X × Y)) :
    choquetIntegral ν (fun x : X ↦ μ (sectionLeft W x)) =
      choquetIntegral μ (fun y : Y ↦ ν (sectionRight W y)) := by
  have hSx_lub :
      ∀ x : X,
        IsLUB ((fun U : Opens (X × Y) ↦ μ (sectionLeft U x)) '' rectApproxSet W)
          (μ (sectionLeft W x)) := by
    intro x
    have h1 :
        IsLUB (⇑μ '' ((fun U : Opens (X × Y) ↦ sectionLeft U x) '' rectApproxSet W))
          (μ (sectionLeft W x)) :=
      μ.scottContinuous ((rectApproxSet_nonempty W).image _)
        (directedOn_image_sectionLeft W x)
        (isLUB_sectionLeft_rectApproxSet W x)
    simpa [Set.image_image] using h1
  have hSy_lub :
      ∀ y : Y,
        IsLUB ((fun U : Opens (X × Y) ↦ ν (sectionRight U y)) '' rectApproxSet W)
          (ν (sectionRight W y)) := by
    intro y
    have hswap :
        ((fun U : Opens (X × Y) ↦ sectionRight U y) '' rectApproxSet W) =
          ((fun U' : Opens (Y × X) ↦ sectionLeft U' y) '' rectApproxSet (swapOpen W)) := by
      ext V
      constructor
      · rintro ⟨U, ⟨L, rfl, hLW⟩, rfl⟩
        refine ⟨rectListUnion (L.map Prod.swap),
          ⟨L.map Prod.swap, rfl, ?_⟩, ?_⟩
        · rw [← swapOpen_rectListUnion]
          exact fun _ hq ↦ hLW hq
        · rw [← swapOpen_rectListUnion]
          rfl
      · rintro ⟨U', ⟨L', rfl, hL'W⟩, rfl⟩
        refine ⟨rectListUnion (L'.map Prod.swap),
          ⟨L'.map Prod.swap, rfl, ?_⟩, ?_⟩
        · rw [← swapOpen_rectListUnion]
          exact fun _ hp ↦ hL'W hp
        · rw [← swapOpen_rectListUnion]
          rfl
    have h1 :
        IsLUB (⇑ν '' ((fun U : Opens (X × Y) ↦ sectionRight U y) '' rectApproxSet W))
          (ν (sectionRight W y)) := by
      rw [hswap]
      exact ν.scottContinuous ((rectApproxSet_nonempty (swapOpen W)).image _)
        (directedOn_image_sectionLeft (swapOpen W) y)
        (isLUB_sectionLeft_rectApproxSet (swapOpen W) y)
    simpa [Set.image_image] using h1
  have hlub_left :
      IsLUB
        ((fun U : Opens (X × Y) ↦ choquetIntegral ν (fun x : X ↦ μ (sectionLeft U x))) ''
          rectApproxSet W)
        (choquetIntegral ν (fun x : X ↦ μ (sectionLeft W x))) :=
    (isLUB_choquetIntegral_of_directed (α := Opens (X × Y)) (S := rectApproxSet W) (· ≤ ·)
      (rectApproxSet_nonempty W) (directedOn_rectApproxSet W)
      (fun U x ↦ μ (sectionLeft U x))
      (fun _ _ _ _ h x ↦ μ.monotone (sectionLeft_mono h x))
      (fun U _ ↦ lowerSemicontinuous_sectionLeft U μ)
      hSx_lub ν).2
  have hlub_right :
      IsLUB
        ((fun U : Opens (X × Y) ↦ choquetIntegral μ (fun y : Y ↦ ν (sectionRight U y))) ''
          rectApproxSet W)
        (choquetIntegral μ (fun y : Y ↦ ν (sectionRight W y))) :=
    (isLUB_choquetIntegral_of_directed (α := Opens (X × Y)) (S := rectApproxSet W) (· ≤ ·)
      (rectApproxSet_nonempty W) (directedOn_rectApproxSet W)
      (fun U y ↦ ν (sectionRight U y))
      (fun _ _ _ _ h y ↦ ν.monotone (sectionRight_mono h y))
      (fun U _ ↦ lowerSemicontinuous_sectionRight U ν)
      hSy_lub μ).2
  have himage_eq :
      ((fun U : Opens (X × Y) ↦ choquetIntegral ν (fun x : X ↦ μ (sectionLeft U x))) ''
        rectApproxSet W) =
      ((fun U : Opens (X × Y) ↦ choquetIntegral μ (fun y : Y ↦ ν (sectionRight U y))) ''
        rectApproxSet W) := by
    ext z
    simp only [mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨U, ⟨L, rfl, hLW⟩, rfl⟩
      exact ⟨rectListUnion L, ⟨L, rfl, hLW⟩,
        (choquetIntegral_sectionLeft_rectListUnion_eq ν μ L).symm⟩
    · rintro ⟨U, ⟨L, rfl, hLW⟩, rfl⟩
      exact ⟨rectListUnion L, ⟨L, rfl, hLW⟩,
        choquetIntegral_sectionLeft_rectListUnion_eq ν μ L⟩
  rw [himage_eq] at hlub_left
  exact hlub_left.unique hlub_right

/-- For a product-topology lower semi-continuous function `H : X × Y → unitInterval`, the upper
level set of `y ↦ H (x, y)` at `t : ℝ` is the left cross-section of `upperLevelOpen H t` at `x`. -/
theorem upperLevelOpen_curry_left {H : X × Y → I} (hH : LowerSemicontinuous H) (x : X) (t : ℝ) :
    upperLevelOpen (fun y : Y ↦ H (x, y)) t = sectionLeft (upperLevelOpen H t) x := by
  have hx : LowerSemicontinuous (fun y : Y ↦ H (x, y)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  ext y
  change y ∈ upperLevelOpen (fun y : Y ↦ H (x, y)) t ↔ (x, y) ∈ upperLevelOpen H t
  rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hx,
    mem_upperLevelOpen_iff_of_lowerSemicontinuous hH]

/-- For a product-topology lower semi-continuous function `H : X × Y → unitInterval`, the upper
level set of `x ↦ H (x, y)` at `t : ℝ` is the right cross-section of `upperLevelOpen H t` at `y`. -/
theorem upperLevelOpen_curry_right {H : X × Y → I} (hH : LowerSemicontinuous H) (y : Y) (t : ℝ) :
    upperLevelOpen (fun x : X ↦ H (x, y)) t = sectionRight (upperLevelOpen H t) y := by
  have hy : LowerSemicontinuous (fun x : X ↦ H (x, y)) :=
    hH.comp (continuous_id.prodMk continuous_const)
  ext x
  change x ∈ upperLevelOpen (fun x : X ↦ H (x, y)) t ↔ (x, y) ∈ upperLevelOpen H t
  rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hy,
    mem_upperLevelOpen_iff_of_lowerSemicontinuous hH]

/-- Auxiliary lemma: for a product-topology lower semi-continuous function
`H : X × Y → unitInterval`, valuation `μ : Valuation Y`, and `N > 0`, the lower Riemann sum map
`x ↦ choquetLowerSum μ (fun y ↦ H (x, y)) N` is a lower semi-continuous function `X → unitInterval`
whose Choquet integral against `ν : Valuation X` is
$\frac{1}{N} \sum_{k=0}^{N-1} \int_{x \in X}
\mu((\mathrm{upperLevelOpen}\, H\, \frac{k+1}{N})_x)\, d\nu$. -/
private theorem exists_lsc_choquetLowerSum_fst (ν : Valuation X) (μ : Valuation Y)
    {H : X × Y → I} (hH : LowerSemicontinuous H) {N : ℕ} (hN : 0 < N) :
    ∃ sN : X → I,
      LowerSemicontinuous sN ∧
      (∀ x : X, (sN x : ℝ) = choquetLowerSum μ (fun y : Y ↦ H (x, y)) N) ∧
      (choquetIntegral ν sN : ℝ) =
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N,
            (choquetIntegral ν
              (fun x : X ↦
                μ (sectionLeft (upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))) x)) : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let cN : I := ⟨1 / (N : ℝ), by positivity, by
    rw [div_le_one hNpos]
    exact_mod_cast hN⟩
  let W : ℕ → Opens (X × Y) := fun k ↦ upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))
  let term : ℕ → X → I := fun k x ↦ cN * μ (sectionLeft (W k) x)
  have hterm_lsc : ∀ k : ℕ, LowerSemicontinuous (term k) := by
    intro k
    have hk : LowerSemicontinuous (fun x : X ↦ μ (sectionLeft (W k) x)) :=
      lowerSemicontinuous_sectionLeft (W k) μ
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have heq :
        term k ⁻¹' Set.Ioi r =
          {x : X | (r : ℝ) / (cN : ℝ) < (μ (sectionLeft (W k) x) : ℝ)} := by
      ext x
      simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, term, Set.Icc.coe_mul,
        mem_ofPred_eq]
      exact (div_lt_iff₀' (by positivity : (0 : ℝ) < (cN : ℝ))).symm
    rw [heq]
    exact isOpen_gt_real_of_lowerSemicontinuous hk ((r : ℝ) / (cN : ℝ))
  have hsN_bounds :
      ∀ x : X,
        0 ≤ choquetLowerSum μ (fun y : Y ↦ H (x, y)) N ∧
          choquetLowerSum μ (fun y : Y ↦ H (x, y)) N ≤ 1 := by
    intro x
    refine ⟨choquetLowerSum_nonneg μ (fun y : Y ↦ H (x, y)) N, ?_⟩
    exact (choquetLowerSum_le_choquetIntegralReal μ (fun y : Y ↦ H (x, y)) hN).trans
      (choquetIntegralReal_le_one μ (fun y : Y ↦ H (x, y)))
  let sN : X → I := fun x ↦
    ⟨choquetLowerSum μ (fun y : Y ↦ H (x, y)) N, (hsN_bounds x).1, (hsN_bounds x).2⟩
  have hsN_eq : ∀ x : X, (sN x : ℝ) = ∑ k ∈ Finset.range N, (term k x : ℝ) := by
    intro x
    dsimp [sN, term, cN, W]
    rw [choquetLowerSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [upperLevelOpen_curry_left hH x (((k : ℝ) + 1) / (N : ℝ))]
  have hsN_lsc : LowerSemicontinuous sN := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro r
    have hreal : LowerSemicontinuous (fun x : X ↦ ∑ k ∈ Finset.range N, (term k x : ℝ)) := by
      have hP :
          ∀ F : Finset ℕ,
            LowerSemicontinuous (fun x : X ↦ ∑ k ∈ F, (term k x : ℝ)) := by
        intro F
        classical
        induction F using Finset.induction with
        | empty =>
          simpa using lowerSemicontinuous_const
        | insert a F ha ih =>
          have ha_lsc : LowerSemicontinuous (fun x : X ↦ (term a x : ℝ)) :=
            lowerSemicontinuous_iff_isOpen_preimage.mpr fun u ↦
              isOpen_gt_real_of_lowerSemicontinuous (hterm_lsc a) u
          simpa [Finset.sum_insert ha] using ha_lsc.add ih
      exact hP (Finset.range N)
    have heq :
        sN ⁻¹' Set.Ioi r =
          (fun x : X ↦ ∑ k ∈ Finset.range N, (term k x : ℝ)) ⁻¹' Set.Ioi (r : ℝ) := by
      ext x
      simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, hsN_eq]
    rw [heq]
    exact lowerSemicontinuous_iff_isOpen_preimage.mp hreal (r : ℝ)
  have hint_sN :
      (choquetIntegral ν sN : ℝ) =
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N,
            (choquetIntegral ν (fun x : X ↦ μ (sectionLeft (W k) x)) : ℝ) := by
    rw [choquetIntegral_finset_sum ν (Finset.range N) term (fun k _ ↦ hterm_lsc k) hsN_eq,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact choquetIntegral_smul ν cN (lowerSemicontinuous_sectionLeft (W k) μ)
  exact ⟨sN, hsN_lsc, fun _ ↦ rfl, hint_sN⟩

/-- If `H : X × Y → unitInterval` is lower semi-continuous with respect to the product topology on
`X × Y` and `μ : Valuation Y`, then `fun x : X ↦ choquetIntegral μ (fun y ↦ H (x, y))` is lower
semi-continuous on `X`. -/
theorem lowerSemicontinuous_choquetIntegral_fst (μ : Valuation Y) {H : X × Y → I}
    (hH : LowerSemicontinuous H) :
    LowerSemicontinuous (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro t
  have heq :
      (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) ⁻¹' Set.Ioi t =
        ⋃ (N : ℕ) (hN : 0 < N),
          {x : X | (t : ℝ) < choquetLowerSum μ (fun y : Y ↦ H (x, y)) N} := by
    ext x
    simp only [mem_preimage, mem_Ioi, ← Subtype.coe_lt_coe, coe_choquetIntegral, mem_iUnion,
      mem_ofPred_eq, exists_prop]
    constructor
    · intro hlt
      let ε : ℝ := choquetIntegralReal μ (fun y : Y ↦ H (x, y)) - (t : ℝ)
      have hε : 0 < ε := sub_pos.mpr hlt
      obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / ε)
      have hNpos_real : (0 : ℝ) < (N : ℝ) :=
        lt_trans (div_pos zero_lt_one hε) hN_gt
      have hN : 0 < N := Nat.cast_pos.mp hNpos_real
      have hinv : 1 / (N : ℝ) < ε := (one_div_lt hNpos_real hε).mpr hN_gt
      have hupper := choquetIntegralReal_le_choquetLowerSum_add μ (fun y : Y ↦ H (x, y)) hN
      refine ⟨N, hN, ?_⟩
      dsimp [ε] at hinv
      linarith
    · rintro ⟨N, hN, hlt⟩
      exact hlt.trans_le (choquetLowerSum_le_choquetIntegralReal μ (fun y : Y ↦ H (x, y)) hN)
  rw [heq]
  refine isOpen_iUnion fun N ↦ isOpen_iUnion fun hN ↦ ?_
  obtain ⟨sN, hsN_lsc, hsN_val, _⟩ :=
    exists_lsc_choquetLowerSum_fst (⊥ : Valuation X) μ hH hN
  have hset :
      {x : X | (t : ℝ) < choquetLowerSum μ (fun y : Y ↦ H (x, y)) N} =
        {x : X | (t : ℝ) < (sN x : ℝ)} := by
    ext x
    simp [hsN_val]
  rw [hset]
  exact isOpen_gt_real_of_lowerSemicontinuous hsN_lsc (t : ℝ)

/-- If `H : X × Y → unitInterval` is lower semi-continuous with respect to the product topology on
`X × Y` and `ν : Valuation X`, then `fun y : Y ↦ choquetIntegral ν (fun x ↦ H (x, y))` is lower
semi-continuous on `Y`. -/
theorem lowerSemicontinuous_choquetIntegral_snd (ν : Valuation X) {H : X × Y → I}
    (hH : LowerSemicontinuous H) :
    LowerSemicontinuous (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) :=
  lowerSemicontinuous_choquetIntegral_fst ν (hH.comp continuous_swap)

/-- **Jones's Product-Topology Fubini Theorem for Valuations** (Jones 1990, Lemma 2.37; cited in
Section 1, line 135 and Section 2, Theorem 4, line 220): for any topological spaces $X$ and $Y$,
subprobability valuations $\nu \in \mathcal{V}X$ and $\mu \in \mathcal{V}Y$, and lower
semi-continuous function $H : X \times Y \to [0, 1]$ with respect to the product topology on
$X \times Y$,
$$\int_{x \in X} \int_{y \in Y} H(x, y)\, d\mu\, d\nu =
  \int_{y \in Y} \int_{x \in X} H(x, y)\, d\nu\, d\mu.$$ -/
theorem choquetIntegral_prod_swap (ν : Valuation X) (μ : Valuation Y) {H : X × Y → I}
    (hH : LowerSemicontinuous H) :
    choquetIntegral ν (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) =
      choquetIntegral μ (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) := by
  ext
  have hF_lsc : LowerSemicontinuous (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) :=
    lowerSemicontinuous_choquetIntegral_fst μ hH
  have hG_lsc : LowerSemicontinuous (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) :=
    lowerSemicontinuous_choquetIntegral_snd ν hH
  have hH_swap : LowerSemicontinuous (H ∘ Prod.swap) := hH.comp continuous_swap
  have hlow_eq :
      ∀ {N : ℕ} (hN : 0 < N),
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N,
            (choquetIntegral ν
              (fun x : X ↦
                μ (sectionLeft (upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))) x)) : ℝ) =
        (1 / (N : ℝ)) *
          ∑ k ∈ Finset.range N,
            (choquetIntegral μ
              (fun y : Y ↦
                ν (sectionLeft
                  (upperLevelOpen (H ∘ Prod.swap) (((k : ℝ) + 1) / (N : ℝ))) y)) : ℝ) := by
    intro N _
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlevel_swap :
        upperLevelOpen (H ∘ Prod.swap) (((k : ℝ) + 1) / (N : ℝ)) =
          swapOpen (upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))) := by
      ext ⟨y, x⟩
      change (y, x) ∈ upperLevelOpen (H ∘ Prod.swap) (((k : ℝ) + 1) / (N : ℝ)) ↔
        (x, y) ∈ upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))
      rw [mem_upperLevelOpen_iff_of_lowerSemicontinuous hH_swap,
        mem_upperLevelOpen_iff_of_lowerSemicontinuous hH]
      rfl
    rw [hlevel_swap]
    exact congrArg (fun z : I ↦ (z : ℝ))
      (choquetIntegral_sectionLeft_eq_sectionRight ν μ
        (upperLevelOpen H (((k : ℝ) + 1) / (N : ℝ))))
  apply le_antisymm
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    obtain ⟨sN, hsN_lsc, hsN_val, hint_sN⟩ := exists_lsc_choquetLowerSum_fst ν μ hH hN
    obtain ⟨tN, _, htN_val, hint_tN⟩ := exists_lsc_choquetLowerSum_fst μ ν hH_swap hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hF_le :
        ∀ x : X,
          (choquetIntegral μ (fun y : Y ↦ H (x, y)) : ℝ) ≤ (sN x : ℝ) + 1 / (N : ℝ) := by
      intro x
      rw [hsN_val x]
      exact choquetIntegralReal_le_choquetLowerSum_add μ (fun y : Y ↦ H (x, y)) hN
    have hint_F_le :
        (choquetIntegral ν (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) : ℝ) ≤
          (choquetIntegral ν sN : ℝ) + 1 / (N : ℝ) :=
      choquetIntegral_le_add_of_le_add ν hF_lsc hsN_lsc hN0 hF_le
    have htN_le : tN ≤ fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y)) := by
      intro y
      rw [← Subtype.coe_le_coe, htN_val y]
      exact choquetLowerSum_le_choquetIntegralReal ν (fun x : X ↦ H (x, y)) hN
    have hint_tN_le :
        (choquetIntegral μ tN : ℝ) ≤
          (choquetIntegral μ (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) : ℝ) :=
      Subtype.coe_le_coe.mpr (choquetIntegral_mono le_rfl htN_le)
    have hst_eq : (choquetIntegral ν sN : ℝ) = (choquetIntegral μ tN : ℝ) := by
      rw [hint_sN, hint_tN, hlow_eq hN]
    change (choquetIntegral ν (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) : ℝ) ≤
      (choquetIntegral μ (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) : ℝ) +
        1 / (N : ℝ)
    linarith
  · refine le_of_forall_nat_le_add_inv fun N hN ↦ ?_
    obtain ⟨sN, _, hsN_val, hint_sN⟩ := exists_lsc_choquetLowerSum_fst ν μ hH hN
    obtain ⟨tN, htN_lsc, htN_val, hint_tN⟩ := exists_lsc_choquetLowerSum_fst μ ν hH_swap hN
    have hN0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    have hG_le :
        ∀ y : Y,
          (choquetIntegral ν (fun x : X ↦ H (x, y)) : ℝ) ≤ (tN y : ℝ) + 1 / (N : ℝ) := by
      intro y
      rw [htN_val y]
      exact choquetIntegralReal_le_choquetLowerSum_add ν (fun x : X ↦ H (x, y)) hN
    have hint_G_le :
        (choquetIntegral μ (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) : ℝ) ≤
          (choquetIntegral μ tN : ℝ) + 1 / (N : ℝ) :=
      choquetIntegral_le_add_of_le_add μ hG_lsc htN_lsc hN0 hG_le
    have hsN_le : sN ≤ fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y)) := by
      intro x
      rw [← Subtype.coe_le_coe, hsN_val x]
      exact choquetLowerSum_le_choquetIntegralReal μ (fun y : Y ↦ H (x, y)) hN
    have hint_sN_le :
        (choquetIntegral ν sN : ℝ) ≤
          (choquetIntegral ν (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) : ℝ) :=
      Subtype.coe_le_coe.mpr (choquetIntegral_mono le_rfl hsN_le)
    have hst_eq : (choquetIntegral ν sN : ℝ) = (choquetIntegral μ tN : ℝ) := by
      rw [hint_sN, hint_tN, hlow_eq hN]
    change (choquetIntegral μ (fun y : Y ↦ choquetIntegral ν (fun x : X ↦ H (x, y))) : ℝ) ≤
      (choquetIntegral ν (fun x : X ↦ choquetIntegral μ (fun y : Y ↦ H (x, y))) : ℝ) +
        1 / (N : ℝ)
    linarith

end ProductTopologyFubini

end Papers.arxiv_2111_10873
