module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Pogorzelski, Christoph Richard,
   Nicolae Strungaru, "Leptin densities in amenable groups", arXiv:2107.04760,
   https://arxiv.org/abs/2107.04760, DOI: https://doi.org/10.1007/s00041-022-09978-8. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04760.LeptinDensity
public import Papers.arxiv_2107_04760.UniformLattices

import PaperLib.GroupTheory.ArithmeticLattice.Lattice
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Cut-and-Project Schemes, Uniform Model Sets, and the Window Density Formula

This module formalizes Section 7.1 and Section 7.2 (up to and including Theorem 7.2) of *Leptin
densities in amenable groups* by Felix Pogorzelski, Christoph Richard, and Nicolae Strungaru
(`arXiv:2107.04760`), proved under standard Lean axioms.

Given locally compact Hausdorff Borel groups $G$ and $H$ and a subgroup
$\mathcal{L} \le G \times H$ equipped with the product $\sigma$-algebra, we formalize:
1. **Cut-and-project schemes and ambient unimodularity/regularity**: `IsCutAndProjectScheme`,
   together with automatic unimodularity (`IsCutAndProjectScheme.isMulRightInvariant_left`,
   `IsCutAndProjectScheme.isMulRightInvariant_right`) and Radon regularity of Haar measures on $G$
   and $H$.
2. **Cut-and-project point sets, windows, and Delone geometry**:
   $\Lambda_W = \pi^G(\mathcal{L} \cap (G \times W))$ (`cutAndProjectSet`), shift/Boolean
   identities, weak model sets (`IsWeakModelSet`), model sets (`IsModelSet`), Riemann-measurable
   windows (`IsRiemannMeasurableWindow`), and regular model sets (`IsRegularModelSet`), proving
   left/right uniform discreteness of weak model sets and left/right relative denseness of model
   sets.
3. **Aligned product fundamental domains**: existence of open relatively compact $V \subseteq G$
   with $\mathcal{L}(V \times U) = G \times H$ and a strict left fundamental domain
   $\mathcal{F}_U \subseteq V \times U$ for every nonempty open relatively compact $U \subseteq H$.
4. **Uniform window-shift counting estimates and Leptin density bounds**: reusable uniform upper
   and lower counting inequalities over all compact $A \subseteq G$ and window translates $W h$,
   the lower and upper Leptin density bounds for any relatively compact window $W \subseteq H$ when
   $G$ is amenable, and the exact density formula
   $L_{\Lambda_W} = m_H(W) / \mathrm{covol}(\mathcal{L})$ for Riemann-measurable windows.

## Main declarations

- **Cut-and-project schemes & ambient Haar properties**: `IsCutAndProjectScheme`,
  `IsCutAndProjectScheme.isMulRightInvariant_left`,
  `IsCutAndProjectScheme.isMulRightInvariant_right`,
  `IsCutAndProjectScheme.regular_left`, `IsCutAndProjectScheme.regular_right`.
- **Cut-and-project sets, windows, and model-set hierarchy**: `cutAndProjectSet`,
  `cutAndProjectSet_mul_singleton`, `singleton_mul_cutAndProjectSet`, `cutAndProjectSet_inv`,
  `IsCutAndProjectScheme.cutAndProjectSet_inter`, `IsCutAndProjectScheme.cutAndProjectSet_diff`,
  `IsCutAndProjectScheme.cutAndProjectSet_symmDiff`, `IsWeakModelSet`, `IsModelSet`,
  `IsRiemannMeasurableWindow`, `IsRegularModelSet`,
  `measure_interior_eq_of_measure_frontier_eq_zero`,
  `measure_closure_eq_of_measure_frontier_eq_zero`.
- **Aligned fundamental domains & Delone properties**:
  `IsCutAndProjectScheme.exists_open_relCompact_mul_prod_eq_univ`,
  `IsCutAndProjectScheme.exists_isLeftFundamentalDomain_subset_prod_open`,
  `IsCutAndProjectScheme.isRightUniformlyDiscrete_cutAndProjectSet`,
  `IsCutAndProjectScheme.isLeftUniformlyDiscrete_cutAndProjectSet`,
  `IsCutAndProjectScheme.isLocallyFiniteSet_cutAndProjectSet`,
  `IsCutAndProjectScheme.isRightRelativelyDense_cutAndProjectSet`,
  `IsCutAndProjectScheme.isLeftRelativelyDense_cutAndProjectSet`,
  `IsCutAndProjectScheme.isDeloneMeasure_pointMeasure_cutAndProjectSet`.
- **Counting estimates & Leptin density theorem**:
  `IsCutAndProjectScheme.encard_inter_prod_eq_encard_cutAndProjectSet`,
  `IsCutAndProjectScheme.pointMeasure_cutAndProjectSet_eq_encard_inter_prod`,
  `IsCutAndProjectScheme.exists_symmUnitCompactSets_covolume_mul_pointMeasure_le`,
  `IsCutAndProjectScheme.exists_symmUnitCompactSets_le_covolume_mul_pointMeasure`,
  `IsCutAndProjectScheme.lowerLeptinDensity_cutAndProjectSet_interior_ge`,
  `IsCutAndProjectScheme.upperLeptinDensity_cutAndProjectSet_closure_le`,
  `IsCutAndProjectScheme.leptinDensity_cutAndProjectSet_bounds`,
  `IsCutAndProjectScheme.hasLeptinDensity_cutAndProjectSet`.

## Source correspondence

- `main.tex`, Section 7.1 (lines 1094–1113):
  - Cut-and-project schemes, weak/regular model sets, uniform discreteness, and relative denseness
    (lines 1096–1098): `IsCutAndProjectScheme`, `cutAndProjectSet`, `IsWeakModelSet`, `IsModelSet`,
    `IsRiemannMeasurableWindow`, `IsRegularModelSet`,
    `IsCutAndProjectScheme.isRightUniformlyDiscrete_cutAndProjectSet`,
    `IsCutAndProjectScheme.isLeftUniformlyDiscrete_cutAndProjectSet`,
    `IsCutAndProjectScheme.isRightRelativelyDense_cutAndProjectSet`,
    `IsCutAndProjectScheme.isLeftRelativelyDense_cutAndProjectSet`.
  - `\label{lem:smallfd}` (Lemma 7.1, lines 1104–1112):
    `IsCutAndProjectScheme.exists_open_relCompact_mul_prod_eq_univ`,
    `IsCutAndProjectScheme.exists_isLeftFundamentalDomain_subset_prod_open`.
- `main.tex`, Section 7.2 (lines 1114–1222):
  - `\label{eq:rhs}` (lines 1174–1179) & `\label{eqn:rhs2}` (lines 1209–1213):
    `IsCutAndProjectScheme.exists_symmUnitCompactSets_covolume_mul_pointMeasure_le`,
    `IsCutAndProjectScheme.exists_symmUnitCompactSets_le_covolume_mul_pointMeasure`.
  - `\label{prop:df1}` (Theorem 7.2, lines 1118–1221):
    `IsCutAndProjectScheme.leptinDensity_cutAndProjectSet_bounds`,
    `IsCutAndProjectScheme.hasLeptinDensity_cutAndProjectSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Pointwise symmDiff Topology

/-! ### 1. Section 7.1: Cut-and-project schemes, windows, and model-set predicates -/

section CutAndProjectDefs

section GroupOnly

variable {G H : Type*} [Group G] [Group H]

/-- The **cut-and-project point set** $\Lambda_W = \pi^G(\mathcal{L} \cap (G \times W))$ associated
to a subgroup $\mathcal{L} \le G \times H$ and a window $W \subseteq H$. -/
def cutAndProjectSet (L : Subgroup (G × H)) (W : Set H) : Set G :=
  Prod.fst '' ((L : Set (G × H)) ∩ (univ ×ˢ W))

/-- Definitional equation for `cutAndProjectSet`. -/
theorem cutAndProjectSet_def (L : Subgroup (G × H)) (W : Set H) :
    cutAndProjectSet L W = Prod.fst '' ((L : Set (G × H)) ∩ (univ ×ˢ W)) := by rfl

@[simp, grind =]
theorem mem_cutAndProjectSet_iff {L : Subgroup (G × H)} {W : Set H} {x : G} :
    x ∈ cutAndProjectSet L W ↔ ∃ h ∈ W, (x, h) ∈ L := by
  simp only [cutAndProjectSet_def, mem_image, mem_inter_iff, mem_prod, mem_univ, true_and,
    Prod.exists]
  exact ⟨fun ⟨a, b, ⟨habL, hbW⟩, hax⟩ ↦ ⟨b, hbW, hax ▸ habL⟩,
    fun ⟨b, hbW, hxbL⟩ ↦ ⟨x, b, ⟨hxbL, hbW⟩, rfl⟩⟩

@[simp]
theorem cutAndProjectSet_empty (L : Subgroup (G × H)) :
    cutAndProjectSet L (∅ : Set H) = ∅ := by ext x; simp

@[simp]
theorem cutAndProjectSet_univ (L : Subgroup (G × H)) :
    cutAndProjectSet L (univ : Set H) = Prod.fst '' (L : Set (G × H)) := by
  ext x; simp [Prod.exists]

/-- Monotonicity of `cutAndProjectSet L W` in the window $W \subseteq H$. -/
theorem cutAndProjectSet_mono (L : Subgroup (G × H)) {W₁ W₂ : Set H} (h : W₁ ⊆ W₂) :
    cutAndProjectSet L W₁ ⊆ cutAndProjectSet L W₂ := fun _ hx ↦ by
  obtain ⟨y, hy, hxL⟩ := mem_cutAndProjectSet_iff.mp hx
  exact mem_cutAndProjectSet_iff.mpr ⟨y, h hy, hxL⟩

/-- `cutAndProjectSet L` distributes over binary unions of windows. -/
theorem cutAndProjectSet_union (L : Subgroup (G × H)) (W₁ W₂ : Set H) :
    cutAndProjectSet L (W₁ ∪ W₂) = cutAndProjectSet L W₁ ∪ cutAndProjectSet L W₂ := by
  ext x
  simp only [mem_cutAndProjectSet_iff, mem_union]
  exact ⟨fun ⟨h, hh, hxL⟩ ↦ hh.elim (fun h1 ↦ Or.inl ⟨h, h1, hxL⟩) (fun h2 ↦ Or.inr ⟨h, h2, hxL⟩),
    fun hx ↦ hx.elim (fun ⟨h, h1, hxL⟩ ↦ ⟨h, Or.inl h1, hxL⟩)
      (fun ⟨h, h2, hxL⟩ ↦ ⟨h, Or.inr h2, hxL⟩)⟩

/-- Right-shifting $\Lambda_W$ by $t$ for $(t, u) \in \mathcal{L}$ shifts the window to $W u$:
$\Lambda_W t = \Lambda_{W u}$. -/
theorem cutAndProjectSet_mul_singleton {L : Subgroup (G × H)} (W : Set H) {t : G} {u : H}
    (htu : (t, u) ∈ L) :
    cutAndProjectSet L W * {t} = cutAndProjectSet L (W * {u}) := by
  ext y
  simp only [mul_singleton, mem_image, mem_cutAndProjectSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h, hhW, hxL⟩, rfl⟩
    exact ⟨h * u, ⟨h, hhW, rfl⟩, L.mul_mem hxL htu⟩
  · rintro ⟨_, ⟨h, hhW, rfl⟩, hyL⟩
    refine ⟨y * t⁻¹, ⟨h, hhW, ?_⟩, inv_mul_cancel_right y t⟩
    simpa [mul_assoc] using L.mul_mem hyL (L.inv_mem htu)

/-- Left-shifting $\Lambda_W$ by $t$ for $(t, u) \in \mathcal{L}$ shifts the window to $u W$:
$t \Lambda_W = \Lambda_{u W}$. -/
theorem singleton_mul_cutAndProjectSet {L : Subgroup (G × H)} (W : Set H) {t : G} {u : H}
    (htu : (t, u) ∈ L) :
    {t} * cutAndProjectSet L W = cutAndProjectSet L ({u} * W) := by
  ext y
  simp only [singleton_mul, mem_image, mem_cutAndProjectSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨h, hhW, hxL⟩, rfl⟩
    exact ⟨u * h, ⟨h, hhW, rfl⟩, L.mul_mem htu hxL⟩
  · rintro ⟨_, ⟨h, hhW, rfl⟩, hyL⟩
    refine ⟨t⁻¹ * y, ⟨h, hhW, ?_⟩, mul_inv_cancel_left t y⟩
    simpa [← mul_assoc] using L.mul_mem (L.inv_mem htu) hyL

/-- Pointwise inversion commutes with `cutAndProjectSet`: $(\Lambda_W)^{-1} = \Lambda_{W^{-1}}$. -/
@[simp]
theorem cutAndProjectSet_inv (L : Subgroup (G × H)) (W : Set H) :
    (cutAndProjectSet L W)⁻¹ = cutAndProjectSet L W⁻¹ := by
  ext x
  simp only [Set.mem_inv, mem_cutAndProjectSet_iff]
  exact ⟨fun ⟨h, hhW, hxL⟩ ↦ ⟨h⁻¹, Set.inv_mem_inv.mpr hhW, by simpa using L.inv_mem hxL⟩,
    fun ⟨h, hhW, hxL⟩ ↦ ⟨h⁻¹, Set.mem_inv.mp hhW, by simpa using L.inv_mem hxL⟩⟩

end GroupOnly

section TopologicalScheme

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- A subgroup $\mathcal{L} \le G \times H$ forms a **cut-and-project scheme** $(G, H, \mathcal{L})$
if $\mathcal{L}$ is a countable uniform lattice in $G \times H$ whose first projection
$\pi^G|_{\mathcal{L}} : \mathcal{L} \to G$ is injective and whose second projection
$\pi^H|_{\mathcal{L}} : \mathcal{L} \to H$ has dense image in $H$. -/
def IsCutAndProjectScheme (L : Subgroup (G × H)) : Prop :=
  Countable L ∧ L.IsUniformLattice ∧
    Function.Injective (fun x : L ↦ x.1.1) ∧ DenseRange (fun x : L ↦ x.1.2)

/-- Definitional characterization of `IsCutAndProjectScheme`. -/
theorem isCutAndProjectScheme_def (L : Subgroup (G × H)) :
    IsCutAndProjectScheme L ↔
      Countable L ∧ L.IsUniformLattice ∧
        Function.Injective (fun x : L ↦ x.1.1) ∧ DenseRange (fun x : L ↦ x.1.2) := by rfl

@[simp, grind =]
theorem isCutAndProjectScheme_iff {L : Subgroup (G × H)} :
    IsCutAndProjectScheme L ↔
      Countable L ∧ L.IsUniformLattice ∧
        Function.Injective (fun x : L ↦ x.1.1) ∧ DenseRange (fun x : L ↦ x.1.2) := Iff.rfl

namespace IsCutAndProjectScheme

variable {L : Subgroup (G × H)}

/-- A cut-and-project lattice $\mathcal{L}$ is countable. -/
theorem countable (hL : IsCutAndProjectScheme L) : Countable L := hL.1

/-- A cut-and-project lattice $\mathcal{L}$ is a uniform lattice in $G \times H$. -/
theorem isUniformLattice (hL : IsCutAndProjectScheme L) : L.IsUniformLattice := hL.2.1

/-- The first coordinate projection $\pi^G$ restricted to $\mathcal{L}$ is injective. -/
theorem injective_fst (hL : IsCutAndProjectScheme L) :
    Function.Injective (fun x : L ↦ x.1.1) := hL.2.2.1

/-- The second coordinate projection $\pi^H$ restricted to $\mathcal{L}$ has dense range in $H$. -/
theorem denseRange_snd (hL : IsCutAndProjectScheme L) :
    DenseRange (fun x : L ↦ x.1.2) := hL.2.2.2

/-- A cut-and-project lattice $\mathcal{L}$ carries the discrete subspace topology. -/
theorem discreteTopology (hL : IsCutAndProjectScheme L) : DiscreteTopology L := by
  have := hL.isUniformLattice; infer_instance

/-- A cut-and-project lattice $\mathcal{L}$ is cocompact in $G \times H$. -/
theorem isCocompact (hL : IsCutAndProjectScheme L) : L.IsCocompact := by
  have := hL.isUniformLattice; infer_instance

/-- `Prod.fst` is injective on $(\mathcal{L} : \mathrm{Set}(G \times H))$. -/
theorem injOn_fst (hL : IsCutAndProjectScheme L) :
    (L : Set (G × H)).InjOn Prod.fst :=
  fun p hp q hq h ↦ congrArg Subtype.val (hL.injective_fst (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) h)

/-- Two elements $(g, h_1), (g, h_2) \in \mathcal{L}$ share the same $H$-coordinate. -/
theorem snd_eq_of_mem (hL : IsCutAndProjectScheme L) {g : G} {h₁ h₂ : H}
    (h₁L : (g, h₁) ∈ L) (h₂L : (g, h₂) ∈ L) : h₁ = h₂ :=
  congrArg Prod.snd (hL.injOn_fst h₁L h₂L rfl)

/-- If $(1, h) \in \mathcal{L}$ in a cut-and-project scheme, then $h = 1$. -/
theorem eq_one_of_one_mk_mem (hL : IsCutAndProjectScheme L) {h : H}
    (hmem : ((1 : G), h) ∈ L) : h = 1 :=
  hL.snd_eq_of_mem hmem L.one_mem

/-- The image $\pi^H(\mathcal{L})$ is dense in $H$. -/
theorem dense_image_snd (hL : IsCutAndProjectScheme L) :
    Dense (Prod.snd '' (L : Set (G × H))) := by
  have heq : Prod.snd '' (L : Set (G × H)) = range (fun x : L ↦ x.1.2) :=
    Set.ext fun _ ↦ ⟨fun ⟨p, hp, hpy⟩ ↦ ⟨⟨p, hp⟩, hpy⟩, fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩⟩
  exact heq ▸ hL.denseRange_snd

/-- In a cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact groups, $G$ is
$\sigma$-compact. -/
theorem sigmaCompactSpace_left [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] (hL : IsCutAndProjectScheme L) :
    SigmaCompactSpace G := by
  have := hL.countable; have := hL.isCocompact
  exact sigmaCompactSpace_left_of_countable_isCocompact_prod L

/-- In a cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact groups, $H$ is
$\sigma$-compact. -/
theorem sigmaCompactSpace_right [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] (hL : IsCutAndProjectScheme L) :
    SigmaCompactSpace H := by
  have := hL.countable; have := hL.isCocompact
  exact sigmaCompactSpace_right_of_countable_isCocompact_prod L

/-- When $\pi^G|_{\mathcal{L}}$ is injective, `cutAndProjectSet L` preserves intersections. -/
theorem cutAndProjectSet_inter (hL : IsCutAndProjectScheme L) (W₁ W₂ : Set H) :
    cutAndProjectSet L (W₁ ∩ W₂) = cutAndProjectSet L W₁ ∩ cutAndProjectSet L W₂ := by
  refine Subset.antisymm
    (subset_inter (cutAndProjectSet_mono L inter_subset_left)
      (cutAndProjectSet_mono L inter_subset_right)) fun x ⟨hx₁, hx₂⟩ ↦ ?_
  obtain ⟨h₁, hh₁, hx₁L⟩ := mem_cutAndProjectSet_iff.mp hx₁
  obtain ⟨h₂, hh₂, hx₂L⟩ := mem_cutAndProjectSet_iff.mp hx₂
  exact mem_cutAndProjectSet_iff.mpr ⟨h₁, ⟨hh₁, hL.snd_eq_of_mem hx₁L hx₂L ▸ hh₂⟩, hx₁L⟩

/-- When $\pi^G|_{\mathcal{L}}$ is injective, `cutAndProjectSet L` preserves set differences. -/
theorem cutAndProjectSet_diff (hL : IsCutAndProjectScheme L) (W₁ W₂ : Set H) :
    cutAndProjectSet L (W₁ \ W₂) = cutAndProjectSet L W₁ \ cutAndProjectSet L W₂ := by
  ext x
  simp only [mem_cutAndProjectSet_iff, Set.mem_sdiff]
  exact ⟨fun ⟨h, ⟨hh₁, hh₂⟩, hxL⟩ ↦
      ⟨⟨h, hh₁, hxL⟩, fun ⟨h', hh'₂, hx'L⟩ ↦ hh₂ (hL.snd_eq_of_mem hxL hx'L ▸ hh'₂)⟩,
    fun ⟨⟨h, hh₁, hxL⟩, hnot⟩ ↦ ⟨h, ⟨hh₁, fun hh₂ ↦ hnot ⟨h, hh₂, hxL⟩⟩, hxL⟩⟩

/-- When $\pi^G|_{\mathcal{L}}$ is injective, `cutAndProjectSet L` commutes with symmetric
differences: $\Lambda_{W_1 \triangle W_2} = \Lambda_{W_1} \triangle \Lambda_{W_2}$. -/
theorem cutAndProjectSet_symmDiff (hL : IsCutAndProjectScheme L) (W₁ W₂ : Set H) :
    cutAndProjectSet L (W₁ ∆ W₂) = cutAndProjectSet L W₁ ∆ cutAndProjectSet L W₂ := by
  rw [symmDiff_def, symmDiff_def, cutAndProjectSet_union, hL.cutAndProjectSet_diff,
    hL.cutAndProjectSet_diff]

end IsCutAndProjectScheme

/-- A subset $\Lambda \subseteq G$ is a **weak model set** associated to $(G, H, \mathcal{L})$ if
$(G, H, \mathcal{L})$ is a cut-and-project scheme and $\Lambda = \Lambda_W$ for some relatively
compact window $W \subseteq H$. -/
def IsWeakModelSet (L : Subgroup (G × H)) (Λ : Set G) : Prop :=
  IsCutAndProjectScheme L ∧ ∃ W : Set H, IsCompact (closure W) ∧ Λ = cutAndProjectSet L W

/-- Definitional characterization of `IsWeakModelSet`. -/
theorem isWeakModelSet_def (L : Subgroup (G × H)) (Λ : Set G) :
    IsWeakModelSet L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ Λ = cutAndProjectSet L W := by rfl

@[simp, grind =]
theorem isWeakModelSet_iff {L : Subgroup (G × H)} {Λ : Set G} :
    IsWeakModelSet L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ Λ = cutAndProjectSet L W := Iff.rfl

/-- A subset $\Lambda \subseteq G$ is a **model set** associated to $(G, H, \mathcal{L})$ if
$(G, H, \mathcal{L})$ is a cut-and-project scheme and $\Lambda = \Lambda_W$ for some relatively
compact window $W \subseteq H$ with nonempty interior $\mathring{W} \ne \varnothing$. -/
def IsModelSet (L : Subgroup (G × H)) (Λ : Set G) : Prop :=
  IsCutAndProjectScheme L ∧
    ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧ Λ = cutAndProjectSet L W

/-- Definitional characterization of `IsModelSet`. -/
theorem isModelSet_def (L : Subgroup (G × H)) (Λ : Set G) :
    IsModelSet L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧
          Λ = cutAndProjectSet L W := by rfl

@[simp, grind =]
theorem isModelSet_iff {L : Subgroup (G × H)} {Λ : Set G} :
    IsModelSet L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧
          Λ = cutAndProjectSet L W := Iff.rfl

/-- Every model set is a weak model set. -/
theorem IsModelSet.isWeakModelSet {L : Subgroup (G × H)} {Λ : Set G}
    (h : IsModelSet L Λ) : IsWeakModelSet L Λ := by
  obtain ⟨hL, W, hW, -, rfl⟩ := h; exact ⟨hL, W, hW, rfl⟩

end TopologicalScheme

section WindowPredicates

/-- A subset $W \subseteq H$ is a **Riemann-measurable window** with respect to a measure $m_H$ if
$W$ is relatively compact and $m_H(\partial W) = 0$. -/
def IsRiemannMeasurableWindow {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    (mH : Measure H) (W : Set H) : Prop :=
  IsCompact (closure W) ∧ mH (frontier W) = 0

/-- Definitional characterization of `IsRiemannMeasurableWindow`. -/
theorem isRiemannMeasurableWindow_def {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    (mH : Measure H) (W : Set H) :
    IsRiemannMeasurableWindow mH W ↔ IsCompact (closure W) ∧ mH (frontier W) = 0 := by rfl

@[simp, grind =]
theorem isRiemannMeasurableWindow_iff {H : Type*} [TopologicalSpace H] [MeasurableSpace H]
    {mH : Measure H} {W : Set H} :
    IsRiemannMeasurableWindow mH W ↔ IsCompact (closure W) ∧ mH (frontier W) = 0 := Iff.rfl

/-- If $m_H(\partial W) = 0$, then $m_H(\overline{W}) = m_H(W)$ without assuming measurability of
$W$. -/
theorem measure_closure_eq_of_measure_frontier_eq_zero {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] (mH : Measure H) {W : Set H} (hfront : mH (frontier W) = 0) :
    mH (closure W) = mH W := by
  refine le_antisymm ?_ (measure_mono subset_closure)
  calc mH (closure W) = mH (interior W ∪ frontier W) := by rw [closure_eq_interior_union_frontier]
    _ ≤ mH (interior W) + mH (frontier W) := measure_union_le _ _
    _ = mH (interior W) := by rw [hfront, add_zero]
    _ ≤ mH W := measure_mono interior_subset

/-- If $m_H(\partial W) = 0$, then $m_H(\mathring{W}) = m_H(W)$ without assuming measurability of
$W$. -/
theorem measure_interior_eq_of_measure_frontier_eq_zero {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] (mH : Measure H) {W : Set H} (hfront : mH (frontier W) = 0) :
    mH (interior W) = mH W := by
  refine le_antisymm (measure_mono interior_subset) ?_
  calc mH W ≤ mH (closure W) := measure_mono subset_closure
    _ = mH W := measure_closure_eq_of_measure_frontier_eq_zero mH hfront
    _ ≤ mH (interior W) := by
      rw [← measure_closure_eq_of_measure_frontier_eq_zero mH hfront,
        closure_eq_interior_union_frontier]
      exact (measure_union_le _ _).trans_eq (by rw [hfront, add_zero])

/-- For a Riemann-measurable window $W$, $m_H(\mathring{W}) = m_H(W)$. -/
theorem IsRiemannMeasurableWindow.measure_interior_eq {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] {mH : Measure H} {W : Set H} (hW : IsRiemannMeasurableWindow mH W) :
    mH (interior W) = mH W :=
  measure_interior_eq_of_measure_frontier_eq_zero mH hW.2

/-- For a Riemann-measurable window $W$, $m_H(\overline{W}) = m_H(W)$. -/
theorem IsRiemannMeasurableWindow.measure_closure_eq {H : Type*} [TopologicalSpace H]
    [MeasurableSpace H] {mH : Measure H} {W : Set H} (hW : IsRiemannMeasurableWindow mH W) :
    mH (closure W) = mH W :=
  measure_closure_eq_of_measure_frontier_eq_zero mH hW.2

/-- A subset $\Lambda \subseteq G$ is a **regular model set** associated to $(G, H, \mathcal{L})$
and $m_H$ if $(G, H, \mathcal{L})$ is a cut-and-project scheme and $\Lambda = \Lambda_W$ for some
relatively compact window $W \subseteq H$ with $\mathring{W} \ne \varnothing$ and
$m_H(\partial W) = 0$. -/
def IsRegularModelSet {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (mH : Measure H) (L : Subgroup (G × H)) (Λ : Set G) : Prop :=
  IsCutAndProjectScheme L ∧
    ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧
      mH (frontier W) = 0 ∧ Λ = cutAndProjectSet L W

/-- Definitional characterization of `IsRegularModelSet`. -/
theorem isRegularModelSet_def {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (mH : Measure H) (L : Subgroup (G × H)) (Λ : Set G) :
    IsRegularModelSet mH L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧
          mH (frontier W) = 0 ∧ Λ = cutAndProjectSet L W := by rfl

@[simp, grind =]
theorem isRegularModelSet_iff {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {mH : Measure H} {L : Subgroup (G × H)} {Λ : Set G} :
    IsRegularModelSet mH L Λ ↔
      IsCutAndProjectScheme L ∧
        ∃ W : Set H, IsCompact (closure W) ∧ (interior W).Nonempty ∧
          mH (frontier W) = 0 ∧ Λ = cutAndProjectSet L W := Iff.rfl

/-- Every regular model set is a model set. -/
theorem IsRegularModelSet.isModelSet {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {mH : Measure H} {L : Subgroup (G × H)} {Λ : Set G}
    (h : IsRegularModelSet mH L Λ) : IsModelSet L Λ := by
  obtain ⟨hL, W, hW, hint, -, rfl⟩ := h; exact ⟨hL, W, hW, hint, rfl⟩

/-- Every regular model set is a weak model set. -/
theorem IsRegularModelSet.isWeakModelSet {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [MeasurableSpace H]
    {mH : Measure H} {L : Subgroup (G × H)} {Λ : Set G}
    (h : IsRegularModelSet mH L Λ) : IsWeakModelSet L Λ :=
  h.isModelSet.isWeakModelSet

end WindowPredicates

end CutAndProjectDefs

/-! ### 2. Ambient unimodularity and Radon regularity of cut-and-project factor groups -/

section AmbientUnimodularityAndRegularity

private lemma isLeftFundamentalDomain_mul_singleton {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [MeasurableSpace P] [MeasurableMul P]
    {Γ : Subgroup P} {F : Set P} (hF : IsLeftFundamentalDomain Γ F) (p : P) :
    IsLeftFundamentalDomain Γ (F * {p}) := by
  rw [isLeftFundamentalDomain_iff]
  refine ⟨?_, (hF.isCompact_closure.mul isCompact_singleton).closure_of_subset
    (mul_subset_mul_right subset_closure), ?_, fun γ₁ γ₂ hne ↦ ?_⟩
  · have hpre : F * {p} = (· * p⁻¹) ⁻¹' F :=
      Set.ext fun x ↦ ⟨fun ⟨a, ha, b, hb, h⟩ ↦ by subst hb h; simpa [mul_assoc] using ha,
        fun hx ↦ ⟨x * p⁻¹, hx, p, rfl, inv_mul_cancel_right x p⟩⟩
    exact hpre ▸ measurable_mul_const p⁻¹ hF.measurableSet
  · rw [← mul_assoc, hF.coe_mul_eq_univ]
    exact eq_univ_iff_forall.mpr fun x ↦ ⟨x * p⁻¹, mem_univ _, p, rfl, inv_mul_cancel_right x p⟩
  · rcases hne with ⟨x, ⟨a₁, ha₁, c₁, hc₁, rfl⟩, ⟨a₂, ha₂, c₂, hc₂, hxeq⟩⟩
    rw [mem_singleton_iff] at hc₁ hc₂; subst hc₁ hc₂
    change a₂ * (γ₂ : P) = a₁ * (γ₁ : P) at hxeq
    obtain ⟨f₁, hf₁, b₁, hb₁, hf₁eq⟩ := Set.mem_inv.mp ha₁
    obtain ⟨f₂, hf₂, b₂, hb₂, hf₂eq⟩ := Set.mem_inv.mp ha₂
    rw [mem_singleton_iff] at hb₁ hb₂
    rw [hb₁] at hf₁eq
    rw [hb₂] at hf₂eq
    change f₁ * p = a₁⁻¹ at hf₁eq
    change f₂ * p = a₂⁻¹ at hf₂eq
    refine hF.eq_of_inv_mul_inter_nonempty ⟨p * (a₁ * (γ₁ : P)), ?_, ?_⟩
    · refine ⟨f₁⁻¹, Set.inv_mem_inv.mpr hf₁, (γ₁ : P), rfl, ?_⟩
      calc f₁⁻¹ * (γ₁ : P) = p * ((f₁ * p)⁻¹ * (γ₁ : P)) := by group
        _ = p * (a₁ * (γ₁ : P)) := by rw [hf₁eq, inv_inv]
    · rw [← hxeq]
      refine ⟨f₂⁻¹, Set.inv_mem_inv.mpr hf₂, (γ₂ : P), rfl, ?_⟩
      calc f₂⁻¹ * (γ₂ : P) = p * ((f₂ * p)⁻¹ * (γ₂ : P)) := by group
        _ = p * (a₂ * (γ₂ : P)) := by rw [hf₂eq, inv_inv]

private lemma eq_haarScalarFactor_smul_of_sigmaCompactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] :
    μ' = haarScalarFactor μ' μ • μ := by
  let C : ℕ → Set G := fun n ↦ closure (compactCovering G n)
  have hC_cov : (⋃ n : ℕ, C n) = univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.mp (iUnion_compactCovering G ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨n, subset_closure hn⟩
  ext s hs
  let D : ℕ → Set G := disjointed (fun n ↦ s ∩ C n)
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦
    MeasurableSet.disjointed (fun k ↦ hs.inter isClosed_closure.measurableSet) n
  have hD_union : (⋃ n : ℕ, D n) = s := by
    rw [iUnion_disjointed, ← inter_iUnion, hC_cov, inter_univ]
  rw [← hD_union, measure_iUnion (disjoint_disjointed _) hD_meas,
    smul_apply, measure_iUnion (disjoint_disjointed _) hD_meas, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← smul_eq_mul, ← ENNReal.smul_def]
  exact measure_isMulInvariant_eq_smul_of_isCompact_closure μ' μ <|
    (isCompact_compactCovering G n).closure.closure_of_subset
      ((disjointed_subset _ n).trans inter_subset_right)

private lemma measure_fd_prod_pos_and_lt_top {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H]
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} [Countable L] [L.IsCocompact]
    {F : Set (G × H)} (hF : IsLeftFundamentalDomain L F) :
    0 < (mG.prod mH) F ∧ (mG.prod mH) F < ⊤ := by
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  let μ : Measure (G × H) := mG.prod mH
  have hμ_ne : μ ≠ 0 := by
    obtain ⟨KG, _, hKG1⟩ := exists_compact_mem_nhds (1 : G)
    obtain ⟨KH, _, hKH1⟩ := exists_compact_mem_nhds (1 : H)
    intro h0
    have hpos : 0 < μ (KG ×ˢ KH) := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (mG.measure_pos_of_mem_nhds hKG1).ne'
        (mH.measure_pos_of_mem_nhds hKH1).ne'
    simp [h0] at hpos
  refine ⟨pos_iff_ne_zero.mpr ((hF.isFundamentalDomain μ).measure_ne_zero hμ_ne), ?_⟩
  have hsub : F ⊆ (Prod.fst '' closure F) ×ˢ (Prod.snd '' closure F) :=
    fun p hp ↦ ⟨⟨p, subset_closure hp, rfl⟩, ⟨p, subset_closure hp, rfl⟩⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top (hF.isCompact_closure.image continuous_fst).measure_lt_top
    (hF.isCompact_closure.image continuous_snd).measure_lt_top

private lemma isMulRightInvariant_left_of_isUniformLattice_prod {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (L : Subgroup (G × H)) [Countable L] [L.IsUniformLattice]
    (mG : Measure G) [mG.IsHaarMeasure] : mG.IsMulRightInvariant := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let mH : Measure H := Measure.haar
  have : SigmaCompactSpace G := sigmaCompactSpace_left_of_countable_isCocompact_prod L
  have : SigmaFinite mG := sigmaFinite_left_of_countable_isCocompact_prod L mG
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain_prod L
  obtain ⟨hF_pos, hF_lt_top⟩ := measure_fd_prod_pos_and_lt_top mG mH hF
  let μ : Measure (G × H) := mG.prod mH
  refine ⟨fun g ↦ ?_⟩
  let mG' : Measure G := Measure.map (· * g) mG
  have : IsFiniteMeasureOnCompacts mG' := ⟨fun K hK ↦ by
    change Measure.map (Homeomorph.mulRight g).toMeasurableEquiv mG K < ⊤
    rw [MeasurableEquiv.map_apply]
    have hpre : (Homeomorph.mulRight g).toMeasurableEquiv ⁻¹' K = K * {g⁻¹} :=
      Set.ext fun x ↦ ⟨fun hx ↦ ⟨x * g, hx, g⁻¹, rfl, by group⟩,
        fun ⟨a, ha, b, hb, h⟩ ↦ by subst hb h; simpa [mul_assoc] using ha⟩
    exact hpre ▸ (hK.mul isCompact_singleton).measure_lt_top⟩
  have : mG'.IsMulLeftInvariant := ⟨fun x ↦ by
    rw [Measure.map_map (measurable_const_mul x) (measurable_mul_const g)]
    have hcomp : ((x * ·) ∘ (· * g)) = ((· * g) ∘ (x * ·)) := funext fun y ↦ (mul_assoc x y g).symm
    rw [hcomp, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul x),
      map_mul_left_eq_self mG x]⟩
  have hsmul : mG' = haarScalarFactor mG' mG • mG :=
    eq_haarScalarFactor_smul_of_sigmaCompactSpace mG' mG
  let c : ℝ≥0 := haarScalarFactor mG' mG
  have hprod_smul : (c • mG).prod mH = (c : ℝ≥0∞) • μ := by
    change (c • mG).prod mH = (c : ℝ≥0∞) • (mG.prod mH)
    refine Measure.prod_eq fun A B _ _ ↦ ?_
    simp only [Measure.prod_prod, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_assoc]
  have hmap_F : (mG'.prod mH) F = μ F := by
    have hmap_prod : mG'.prod mH = Measure.map (Prod.map (· * g) id) μ := by
      simpa [mG', μ] using Measure.map_prod_map mG mH (measurable_mul_const g) measurable_id
    have hFp := isLeftFundamentalDomain_mul_singleton hF (g⁻¹, (1 : H))
    have hpre : Prod.map (· * g) id ⁻¹' F = F * {(g⁻¹, (1 : H))} := by
      ext ⟨x, y⟩
      simp only [mem_preimage, Prod.map_apply, id_eq, mul_singleton, mem_image, Prod.ext_iff,
        Prod.fst_mul, Prod.snd_mul, mul_one]
      exact ⟨fun h ↦ ⟨(x * g, y), h, by group, rfl⟩,
        fun ⟨⟨a, b⟩, hab, hax, hby⟩ ↦ by subst hby; rw [← hax]; simpa [mul_assoc] using hab⟩
    rw [hmap_prod,
      Measure.map_apply ((measurable_mul_const g).prodMap measurable_id) hF.measurableSet,
      hpre, hFp.measure_eq_covolume μ, ← hF.measure_eq_covolume μ]
  have hc_eq : (c : ℝ≥0∞) * μ F = 1 * μ F := by
    rw [one_mul, ← smul_eq_mul, ← smul_apply, ← hprod_smul, ← hsmul, hmap_F]
  have hc1' : c = 1 := by
    exact_mod_cast (ENNReal.mul_left_inj hF_pos.ne' hF_lt_top.ne).mp hc_eq
  change mG' = mG
  rw [hsmul, show haarScalarFactor mG' mG = c from rfl, hc1', one_smul]

private lemma regular_of_sigmaCompactSpace_of_isHaarMeasure {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsHaarMeasure] : m.Regular := by
  let μ₀ : Measure G := Measure.haar
  have hsmul : m = haarScalarFactor m μ₀ • μ₀ :=
    eq_haarScalarFactor_smul_of_sigmaCompactSpace m μ₀
  let c : ℝ≥0 := haarScalarFactor m μ₀
  have hc_ne : (c : ℝ≥0∞) ≠ 0 := by
    obtain ⟨K, _, hK1⟩ := exists_compact_mem_nhds (1 : G)
    have hmK : 0 < m K := m.measure_pos_of_mem_nhds hK1
    intro hc0
    rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul,
      show (haarScalarFactor m μ₀ : ℝ≥0∞) = c from rfl, hc0, zero_mul] at hmK
    exact lt_irrefl 0 hmK
  have hc_top : (c : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have houter : m.OuterRegular := ⟨fun A _ r hr ↦ by
    rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul] at hr
    have hr' : μ₀ A < r / (c : ℝ≥0∞) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hc_ne) (Or.inl hc_top)).mpr (by simpa [mul_comm] using hr)
    obtain ⟨U, hAU, hUo, hU_lt⟩ := Set.exists_isOpen_lt_of_lt A (r / (c : ℝ≥0∞)) hr'
    refine ⟨U, hAU, hUo, ?_⟩
    rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm]
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hc_ne) (Or.inl hc_top)).mp hU_lt⟩
  refine { toIsFiniteMeasureOnCompacts := inferInstance, toOuterRegular := houter,
           innerRegular := fun U hUo r hr ↦ ?_ }
  rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul] at hr
  have hr' : r / (c : ℝ≥0∞) < μ₀ U :=
    (ENNReal.div_lt_iff (Or.inl hc_ne) (Or.inl hc_top)).mpr (by simpa [mul_comm] using hr)
  obtain ⟨K, hKU, hKc, hK_gt⟩ := hUo.exists_lt_isCompact hr'
  refine ⟨K, hKU, hKc, ?_⟩
  rw [hsmul, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_comm]
  exact (ENNReal.div_lt_iff (Or.inl hc_ne) (Or.inl hc_top)).mp hK_gt

namespace IsCutAndProjectScheme

section FactorHaar

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  {L : Subgroup (G × H)}

/-- In any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact groups, every left
Haar measure $m_G$ on $G$ is right-invariant (so $G$ is unimodular). -/
theorem isMulRightInvariant_left [MeasurableSpace G] [BorelSpace G]
    (hL : IsCutAndProjectScheme L) (mG : Measure G) [mG.IsHaarMeasure] :
    mG.IsMulRightInvariant := by
  have := hL.countable; have := hL.isUniformLattice
  exact isMulRightInvariant_left_of_isUniformLattice_prod L mG

/-- In any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact groups, every left
Haar measure $m_H$ on $H$ is right-invariant (so $H$ is unimodular). -/
theorem isMulRightInvariant_right [MeasurableSpace H] [BorelSpace H]
    (hL : IsCutAndProjectScheme L) (mH : Measure H) [mH.IsHaarMeasure] :
    mH.IsMulRightInvariant := by
  let e : G × H ≃ₜ* H × G :=
    { toEquiv := Equiv.prodComm G H
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap
      map_mul' := fun _ _ ↦ rfl }
  let L' : Subgroup (H × G) := L.map e.toMonoidHom
  have : Countable L := hL.countable
  have : Countable L' := by
    change Countable (e '' (L : Set (G × H)))
    exact ((Set.to_countable (L : Set (G × H))).image e).to_subtype
  have : L.IsUniformLattice := hL.isUniformLattice
  have : L'.IsUniformLattice := Subgroup.instIsUniformLatticeMapContinuousMulEquiv e L
  exact isMulRightInvariant_left_of_isUniformLattice_prod L' mH

/-- In any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact Borel groups, every
left Haar measure $m_G$ on $G$ is Radon regular. -/
theorem regular_left [MeasurableSpace G] [BorelSpace G]
    (hL : IsCutAndProjectScheme L) (mG : Measure G) [mG.IsHaarMeasure] : mG.Regular := by
  have := hL.sigmaCompactSpace_left
  exact regular_of_sigmaCompactSpace_of_isHaarMeasure mG

/-- In any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact Borel groups, every
left Haar measure $m_H$ on $H$ is Radon regular. -/
theorem regular_right [MeasurableSpace H] [BorelSpace H]
    (hL : IsCutAndProjectScheme L) (mH : Measure H) [mH.IsHaarMeasure] : mH.Regular := by
  have := hL.sigmaCompactSpace_right
  exact regular_of_sigmaCompactSpace_of_isHaarMeasure mH

/-- In any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact Borel groups, the
covolume $\mathrm{covol}(\mathcal{L})$ with respect to $m_G \otimes m_H$ is strictly positive and
finite. -/
theorem covolume_prod_pos_and_lt_top [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace H] [BorelSpace H]
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    (hL : IsCutAndProjectScheme L) :
    0 < covolume L (G × H) (mG.prod mH) ∧ covolume L (G × H) (mG.prod mH) < ⊤ := by
  have := hL.countable; have := hL.isUniformLattice; have := hL.isCocompact
  have : SigmaFinite mG := sigmaFinite_left_of_countable_isCocompact_prod L mG
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain_prod L
  rw [← hF.measure_eq_covolume (mG.prod mH)]
  exact measure_fd_prod_pos_and_lt_top mG mH hF

end FactorHaar

end IsCutAndProjectScheme

end AmbientUnimodularityAndRegularity

/-! ### 3. Section 7.1: Aligned fundamental domains and Delone properties of model sets -/

section AlignedFundamentalDomainsAndDelone

namespace IsCutAndProjectScheme

section TopologicalDelone

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  {L : Subgroup (G × H)}

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact groups and any
nonempty open subset $U \subseteq H$, there exists a nonempty open relatively compact subset
$V \subseteq G$ such that $\mathcal{L}(V \times U) = G \times H$. -/
theorem exists_open_relCompact_mul_prod_eq_univ (hL : IsCutAndProjectScheme L)
    {U : Set H} (hU_ne : U.Nonempty) (hU_open : IsOpen U) :
    ∃ V : Set G, V.Nonempty ∧ IsOpen V ∧ IsCompact (closure V) ∧
      (L : Set (G × H)) * (V ×ˢ U) = univ := by
  have := hL.isCocompact
  obtain ⟨K₀, hK₀, hK₀_cov⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ L
  let KG : Set G := Prod.fst '' K₀ ∪ {1}
  let KH : Set H := Prod.snd '' K₀ ∪ {1}
  have hKG_comp : IsCompact KG := (hK₀.image continuous_fst).union isCompact_singleton
  have hKH_comp : IsCompact KH := (hK₀.image continuous_snd).union isCompact_singleton
  have hopen_shift : ∀ ℓ : L, IsOpen ({ℓ.1.2} * U) := fun ℓ ↦ by
    have himg : (Homeomorph.mulLeft ℓ.1.2) '' U = {ℓ.1.2} * U :=
      Set.ext fun y ↦ ⟨fun ⟨u, hu, huy⟩ ↦ ⟨ℓ.1.2, rfl, u, hu, huy⟩,
        fun ⟨_, ha, u, hu, huy⟩ ↦ by subst ha; exact ⟨u, hu, huy⟩⟩
    exact himg ▸ (Homeomorph.mulLeft ℓ.1.2).isOpenMap U hU_open
  have hKH_cov : KH ⊆ ⋃ ℓ : L, {ℓ.1.2} * U := fun y _ ↦ by
    have hUo : IsOpen ({y} * U⁻¹) := by
      have himg : (Homeomorph.mulLeft y) '' U⁻¹ = {y} * U⁻¹ :=
        Set.ext fun z ↦ ⟨fun ⟨u, hu, huz⟩ ↦ ⟨y, rfl, u, hu, huz⟩,
          fun ⟨_, ha, u, hu, huz⟩ ↦ by subst ha; exact ⟨u, hu, huz⟩⟩
      exact himg ▸ (Homeomorph.mulLeft y).isOpenMap U⁻¹ hU_open.inv
    obtain ⟨ℓ, a, ha, u, hu, huy⟩ :=
      hL.denseRange_snd.exists_mem_open hUo ((singleton_nonempty y).mul hU_ne.inv)
    rw [mem_singleton_iff] at ha
    rw [ha] at huy
    change y * u = ℓ.1.2 at huy
    refine mem_iUnion.mpr ⟨ℓ, ℓ.1.2, rfl, u⁻¹, Set.mem_inv.mp hu, ?_⟩
    change ℓ.1.2 * u⁻¹ = y; rw [← huy, mul_inv_cancel_right]
  obtain ⟨s, hs⟩ := hKH_comp.elim_finite_subcover (fun ℓ : L ↦ {ℓ.1.2} * U) hopen_shift hKH_cov
  obtain ⟨ℓ₀, hℓ₀, -⟩ := mem_iUnion₂.mp (hs (Or.inr (mem_singleton 1)))
  let CG : Set G := ⋃ ℓ ∈ s, {(ℓ.1.1)⁻¹} * KG
  have hCG_comp : IsCompact CG :=
    s.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_singleton.mul hKG_comp
  have hCG_ne : CG.Nonempty := ⟨(ℓ₀.1.1)⁻¹ * 1, mem_biUnion hℓ₀ ⟨_, rfl, 1, Or.inr rfl, rfl⟩⟩
  choose M hMc hMx using fun x : G ↦ exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hCG_comp.elim_finite_subcover (fun x : G ↦ interior (M x))
    (fun _ ↦ isOpen_interior) fun x _ ↦ mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hMx x)⟩
  let V : Set G := ⋃ x ∈ t, interior (M x)
  have hV_comp : IsCompact (closure V) :=
    (t.finite_toSet.isCompact_biUnion fun x _ ↦ hMc x).closure_of_subset
      (iUnion₂_mono fun _ _ ↦ interior_subset)
  refine ⟨V, hCG_ne.mono ht, isOpen_biUnion fun _ _ ↦ isOpen_interior, hV_comp,
    eq_univ_iff_forall.mpr fun ⟨g, h⟩ ↦ ?_⟩
  obtain ⟨p, hpL, ⟨kG, kH⟩, hk₀, hprod⟩ := mem_mul.mp (hK₀_cov ▸ mem_univ (g, h))
  obtain ⟨ℓ₁, hℓ₁s, a₁, hℓ₁eq, u, huU, hkHeq⟩ :=
    mem_iUnion₂.mp (hs (Or.inl ⟨(kG, kH), hk₀, rfl⟩))
  rw [mem_singleton_iff] at hℓ₁eq
  rw [hℓ₁eq] at hkHeq
  change ℓ₁.1.2 * u = kH at hkHeq
  have hvV : (ℓ₁.1.1)⁻¹ * kG ∈ V := ht <|
    mem_biUnion hℓ₁s ⟨(ℓ₁.1.1)⁻¹, rfl, kG, Or.inl ⟨(kG, kH), hk₀, rfl⟩, rfl⟩
  refine ⟨(⟨p, hpL⟩ * ℓ₁ : L).1, (⟨p, hpL⟩ * ℓ₁).2, ((ℓ₁.1.1)⁻¹ * kG, u), ⟨hvV, huU⟩, ?_⟩
  rw [Subgroup.coe_mul, ← hprod]
  ext <;> simp [mul_assoc, hkHeq]

/-- For any cut-and-project scheme $(G, H, \mathcal{L})$ over locally compact Hausdorff Borel
groups and any nonempty open relatively compact subset $U \subseteq H$, there exists an open
relatively compact subset $V \subseteq G$ such that $\mathcal{L}(V \times U) = G \times H$ and
$V \times U$ contains a strict left fundamental domain $\mathcal{F}_U$ for $\mathcal{L}$ in the
product $\sigma$-algebra. -/
theorem exists_isLeftFundamentalDomain_subset_prod_open [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (hL : IsCutAndProjectScheme L) {U : Set H} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_comp : IsCompact (closure U)) :
    ∃ V : Set G, V.Nonempty ∧ IsOpen V ∧ IsCompact (closure V) ∧
      (L : Set (G × H)) * (V ×ˢ U) = univ ∧
      ∃ F ⊆ V ×ˢ U, IsLeftFundamentalDomain L F := by
  have := hL.countable; have := hL.isUniformLattice
  obtain ⟨V, hV_ne, hV_open, hV_comp, hcov⟩ :=
    hL.exists_open_relCompact_mul_prod_eq_univ hU_ne hU_open
  have hVU_meas : MeasurableSet (V ×ˢ U) := hV_open.measurableSet.prod hU_open.measurableSet
  have hVU_comp : IsCompact (closure (V ×ˢ U)) := by
    rw [closure_prod_eq]
    exact hV_comp.prod hU_comp
  exact ⟨V, hV_ne, hV_open, hV_comp, hcov,
    exists_isLeftFundamentalDomain_subset_prod L hVU_meas hVU_comp hcov⟩

omit [LocallyCompactSpace H] in
private lemma exists_nhds_one_inter_prod_subset_one [T1Space G] [T1Space H]
    (hL : IsCutAndProjectScheme L) {K : Set H} (hK : IsCompact K) :
    ∃ U₀ ∈ 𝓝 (1 : G), ((L : Set (G × H)) ∩ (U₀ ×ˢ K)) ⊆ {(1, 1)} := by
  have := hL.discreteTopology
  obtain ⟨KG, hKGc, hKG1⟩ := exists_compact_mem_nhds (1 : G)
  have hS_fin : ((L : Set (G × H)) ∩ (KG ×ˢ K)).Finite := by
    simpa using L.finite_coe_inter_mul_inv (K := {(1 : G × H)}) (L := KG ×ˢ K)
      isCompact_singleton (hKGc.prod hK)
  let Fbad : Set G := Prod.fst '' (((L : Set (G × H)) ∩ (KG ×ˢ K)) \ {(1, 1)})
  have hFbad_closed : IsClosed Fbad := (hS_fin.sdiff.image Prod.fst).isClosed
  have h1_not : (1 : G) ∉ Fbad := by
    rintro ⟨⟨g, h⟩, ⟨⟨hghL, -⟩, hne⟩, rfl⟩
    exact hne (mem_singleton_iff.mpr (Prod.ext rfl (hL.eq_one_of_one_mk_mem hghL)))
  refine ⟨KG ∩ Fbadᶜ, inter_mem hKG1 (hFbad_closed.isOpen_compl.mem_nhds h1_not), ?_⟩
  rintro ⟨g, h⟩ ⟨hghL, ⟨hgKG, hgNot⟩, hhK⟩
  by_contra hne
  exact hgNot ⟨(g, h), ⟨⟨hghL, hgKG, hhK⟩, hne⟩, rfl⟩

omit [LocallyCompactSpace H] in
/-- Every weak model set $\Lambda_W$ ($W \subseteq H$ relatively compact) is right uniformly
discrete in $G$. -/
theorem isRightUniformlyDiscrete_cutAndProjectSet [T1Space G] [T1Space H]
    (hL : IsCutAndProjectScheme L) {W : Set H} (hW : IsCompact (closure W)) :
    IsRightUniformlyDiscrete (cutAndProjectSet L W) := by
  obtain ⟨U₀, hU₀, hU₀_sub⟩ := exists_nhds_one_inter_prod_subset_one hL (hW.mul hW.inv)
  obtain ⟨V, hV1, hVV⟩ := exists_nhds_one_split hU₀
  rw [isRightUniformlyDiscrete_iff]
  refine ⟨V ∩ V⁻¹, inter_mem hV1 (inv_mem_nhds_one G hV1), fun x x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  obtain ⟨h₁, hh₁W, hx₁L⟩ := mem_cutAndProjectSet_iff.mp hx₁.1
  obtain ⟨h₂, hh₂W, hx₂L⟩ := mem_cutAndProjectSet_iff.mp hx₂.1
  rcases hx₁.2 with ⟨u₁, hu₁, b₁, hb₁, rfl⟩
  rcases hx₂.2 with ⟨u₂, hu₂, b₂, hb₂, rfl⟩
  rw [mem_singleton_iff] at hb₁ hb₂
  rw [hb₁] at hx₁L ⊢
  rw [hb₂] at hx₂L ⊢
  have hu_diff : (u₁ * x) * (u₂ * x)⁻¹ ∈ U₀ := by
    have heq : (u₁ * x) * (u₂ * x)⁻¹ = u₁ * u₂⁻¹ := by group
    exact heq ▸ hVV u₁ hu₁.1 u₂⁻¹ (Set.mem_inv.mp hu₂.2)
  have hh_diff : h₁ * h₂⁻¹ ∈ closure W * (closure W)⁻¹ :=
    mul_mem_mul (subset_closure hh₁W) (Set.inv_mem_inv.mpr (subset_closure hh₂W))
  have h1 : ((u₁ * x) * (u₂ * x)⁻¹, h₁ * h₂⁻¹) ∈ {((1 : G), (1 : H))} :=
    hU₀_sub ⟨L.mul_mem hx₁L (L.inv_mem hx₂L), hu_diff, hh_diff⟩
  exact mul_inv_eq_one.mp (congrArg Prod.fst (mem_singleton_iff.mp h1))

omit [LocallyCompactSpace H] in
/-- Every weak model set $\Lambda_W$ ($W \subseteq H$ relatively compact) is left uniformly
discrete in $G$. -/
theorem isLeftUniformlyDiscrete_cutAndProjectSet [T1Space G] [T1Space H]
    (hL : IsCutAndProjectScheme L) {W : Set H} (hW : IsCompact (closure W)) :
    IsLeftUniformlyDiscrete (cutAndProjectSet L W) := by
  rw [isLeftUniformlyDiscrete_iff_inv, cutAndProjectSet_inv]
  have hcl : (closure W)⁻¹ = closure W⁻¹ := by
    simpa [Homeomorph.coe_inv, image_inv_eq_inv] using (Homeomorph.inv H).image_closure W
  exact hL.isRightUniformlyDiscrete_cutAndProjectSet (hcl ▸ hW.inv)

omit [LocallyCompactSpace H] in
/-- Every weak model set $\Lambda_W$ ($W \subseteq H$ relatively compact) is right weakly uniformly
discrete in $G$. -/
theorem isRightWeaklyUniformlyDiscrete_cutAndProjectSet [T1Space G] [T1Space H]
    (hL : IsCutAndProjectScheme L) {W : Set H} (hW : IsCompact (closure W)) :
    IsRightWeaklyUniformlyDiscrete (cutAndProjectSet L W) :=
  (hL.isRightUniformlyDiscrete_cutAndProjectSet hW).isRightWeaklyUniformlyDiscrete

omit [LocallyCompactSpace H] in
/-- Every weak model set $\Lambda_W$ ($W \subseteq H$ relatively compact) is locally finite in
$G$. -/
theorem isLocallyFiniteSet_cutAndProjectSet [T1Space G] [T1Space H]
    (hL : IsCutAndProjectScheme L) {W : Set H} (hW : IsCompact (closure W)) :
    IsLocallyFiniteSet (cutAndProjectSet L W) :=
  (hL.isRightWeaklyUniformlyDiscrete_cutAndProjectSet hW).isLocallyFiniteSet

omit [LocallyCompactSpace H] in
/-- For any relatively compact window $W \subseteq H$, `pointMeasure (cutAndProjectSet L W)` is
upper translation bounded on $G$. -/
theorem isUpperTranslationBounded_pointMeasure_cutAndProjectSet [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [T1Space H] (hL : IsCutAndProjectScheme L) {W : Set H}
    (hW : IsCompact (closure W)) :
    IsUpperTranslationBounded (pointMeasure (cutAndProjectSet L W)) :=
  isUpperTranslationBounded_pointMeasure_iff.mpr
    (hL.isRightWeaklyUniformlyDiscrete_cutAndProjectSet hW)

/-- Every model set $\Lambda_W$ ($\mathring{W} \ne \varnothing$) is right relatively dense in
$G$. -/
theorem isRightRelativelyDense_cutAndProjectSet (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : (interior W).Nonempty) :
    IsRightRelativelyDense (cutAndProjectSet L W) := by
  obtain ⟨V, _, _, hV_comp, hcov⟩ := hL.exists_open_relCompact_mul_prod_eq_univ hW isOpen_interior
  rw [isRightRelativelyDense_iff]
  refine ⟨closure V, hV_comp, fun x ↦ ?_⟩
  obtain ⟨⟨γG, γH⟩, hγL, ⟨v, u⟩, ⟨hvV, huW⟩, hprod⟩ :=
    mem_mul.mp (hcov ▸ mem_univ (x⁻¹, (1 : H)))
  have hfst : γG * v = x⁻¹ := congrArg Prod.fst hprod
  have hsnd : γH * u = 1 := congrArg Prod.snd hprod
  have hγH_inv : γH⁻¹ = u := by
    calc γH⁻¹ = γH⁻¹ * (γH * u) := by rw [hsnd, mul_one]
      _ = u := inv_mul_cancel_left γH u
  have hγG_inv : γG⁻¹ = v * x := by
    calc γG⁻¹ = γG⁻¹ * x⁻¹ * x := by group
      _ = γG⁻¹ * (γG * v) * x := by rw [hfst]
      _ = v * x := by group
  exact ⟨γG⁻¹, mem_cutAndProjectSet_iff.mpr ⟨γH⁻¹, hγH_inv ▸ interior_subset huW, L.inv_mem hγL⟩,
    v, subset_closure hvV, x, rfl, hγG_inv.symm⟩

/-- Every model set $\Lambda_W$ ($\mathring{W} \ne \varnothing$) is left relatively dense in $G$. -/
theorem isLeftRelativelyDense_cutAndProjectSet (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : (interior W).Nonempty) :
    IsLeftRelativelyDense (cutAndProjectSet L W) := by
  rw [isLeftRelativelyDense_iff_inv, cutAndProjectSet_inv]
  obtain ⟨w₀, hw₀⟩ := hW
  have hint : (interior W)⁻¹ = interior W⁻¹ := by
    simpa [Homeomorph.coe_inv, image_inv_eq_inv] using (Homeomorph.inv H).image_interior W
  exact hL.isRightRelativelyDense_cutAndProjectSet (hint ▸ ⟨w₀⁻¹, Set.inv_mem_inv.mpr hw₀⟩)

/-- For any model set $\Lambda_W$ ($W \subseteq H$ relatively compact and
$\mathring{W} \ne \varnothing$), `pointMeasure (cutAndProjectSet L W)` is a Delone measure on
$G$. -/
theorem isDeloneMeasure_pointMeasure_cutAndProjectSet [T2Space G] [MeasurableSpace G]
    [BorelSpace G] [T1Space H] (hL : IsCutAndProjectScheme L) {W : Set H}
    (hW : IsCompact (closure W)) (hint : (interior W).Nonempty) :
    IsDeloneMeasure (pointMeasure (cutAndProjectSet L W)) :=
  isDeloneMeasure_pointMeasure_iff.mpr
    ⟨hL.isRightWeaklyUniformlyDiscrete_cutAndProjectSet hW,
      hL.isRightRelativelyDense_cutAndProjectSet hint⟩

end TopologicalDelone

end IsCutAndProjectScheme

end AlignedFundamentalDomainsAndDelone

/-! ### 4. Section 7.2: Uniform counting estimates and Leptin density of weak model sets -/

section LeptinDensityOfWeakModelSets

private lemma exists_open_relCompact_nhds_one_inv_mul_mul_subset {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    {C O : Set H} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ U : Set H, U.Nonempty ∧ IsOpen U ∧ IsCompact (closure U) ∧ (U⁻¹ * U) * C ⊆ O := by
  have hpt : ∀ c ∈ C, ∃ N : Set H, ∃ M : Set H,
      IsOpen N ∧ IsOpen M ∧ (1 : H) ∈ N ∧ c ∈ M ∧ N * M ⊆ O := fun c hc ↦ by
    obtain ⟨N, M, hNo, hMo, h1N, hcM, hprod⟩ :=
      isOpen_prod_iff.mp (hO.preimage continuous_mul) 1 c (by simpa using hCO hc)
    exact ⟨N, M, hNo, hMo, h1N, hcM, fun _ ⟨n, hn, m, hm, hnm⟩ ↦ hnm ▸ hprod (mk_mem_prod hn hm)⟩
  choose N M hNo hMo h1N hcM hNM using hpt
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun c : C ↦ M c.1 c.2) (fun c ↦ hMo c.1 c.2)
    fun c hc ↦ mem_iUnion.mpr ⟨⟨c, hc⟩, hcM c hc⟩
  let N₀ : Set H := ⋂ c ∈ s, N c.1 c.2
  have hN₀_nhds : N₀ ∈ 𝓝 (1 : H) :=
    (biInter_finset_mem s).mpr fun c _ ↦ (hNo c.1 c.2).mem_nhds (h1N c.1 c.2)
  have hN₀C : N₀ * C ⊆ O := by
    rintro _ ⟨n, hn, y, hyC, rfl⟩
    obtain ⟨c, hcs, hyM⟩ := mem_iUnion₂.mp (hs hyC)
    exact hNM c.1 c.2 ⟨n, mem_iInter₂.mp hn c hcs, y, hyM, rfl⟩
  obtain ⟨B, hB, hBB⟩ := exists_isCompactSymmNhdsOne_sq_subset hN₀_nhds
  let U : Set H := interior B
  have hUU_N₀ : U⁻¹ * U ⊆ N₀ :=
    (mul_subset_mul (Set.inv_subset_inv.mpr interior_subset) interior_subset).trans
      (hB.2.1.symm ▸ hBB)
  exact ⟨U, ⟨1, mem_interior_iff_mem_nhds.mpr hB.2.2⟩, isOpen_interior,
    hB.1.closure_of_subset interior_subset, (mul_subset_mul_right hUU_N₀).trans hN₀C⟩

section TilingAndEstimates

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H]
  [MeasurableSpace H] [BorelSpace H]

private lemma tiling_measure_and_count_bounds_prod
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {F : Set (G × H)} (hF : IsLeftFundamentalDomain L F)
    {𝓐 : Set (G × H)} (h𝓐 : IsCompact 𝓐) :
    covolume L (G × H) (mG.prod mH) * (((L : Set (G × H)) ∩ 𝓐).encard : ℝ≥0∞) ≤
      (mG.prod mH) ((F⁻¹ * F) * 𝓐) ∧
    (mG.prod mH) 𝓐 ≤
      covolume L (G × H) (mG.prod mH) *
        (((L : Set (G × H)) ∩ ((F⁻¹ * F) * 𝓐)).encard : ℝ≥0∞) := by
  have := hL.countable; have := hL.discreteTopology; have := hL.isCocompact
  have := hL.isMulRightInvariant_left mG; have := hL.isMulRightInvariant_right mH
  have : SigmaFinite mG := sigmaFinite_left_of_countable_isCocompact_prod L mG
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  have hfin := hF.finite_inter_inv_mul h𝓐
  classical
  let s : Finset L := hfin.toFinset
  let 𝓐F : Set (G × H) := ⋃ ℓ ∈ s, F⁻¹ * {(ℓ : G × H)}
  have h𝓐_sub : 𝓐 ⊆ 𝓐F := fun x hx𝓐 ↦ by
    obtain ⟨ℓ, hℓ, -⟩ := hF.existsUnique_mem_inv_mul x
    exact mem_biUnion (hfin.mem_toFinset.mpr ⟨x, hx𝓐, hℓ⟩) hℓ
  have h𝓐F_sub : 𝓐F ⊆ (F⁻¹ * F) * 𝓐 := by
    rintro x hx
    obtain ⟨ℓ, hℓs, hxF⟩ := mem_iUnion₂.mp hx
    obtain ⟨a, ha𝓐, haF⟩ := hfin.mem_toFinset.mp hℓs
    rcases hxF with ⟨f₁, hf₁, _, rfl, rfl⟩
    rcases haF with ⟨f₂, hf₂, _, rfl, rfl⟩
    exact ⟨f₁ * f₂⁻¹, ⟨f₁, hf₁, f₂⁻¹, Set.mem_inv.mp hf₂, rfl⟩, f₂ * (ℓ : G × H), ha𝓐, by group⟩
  have htile_meas : ∀ ℓ ∈ s, MeasurableSet (F⁻¹ * {(ℓ : G × H)}) := fun ℓ _ ↦ by
    have hpre : F⁻¹ * {(ℓ : G × H)} = (· * (ℓ : G × H)⁻¹) ⁻¹' F⁻¹ :=
      Set.ext fun x ↦ ⟨fun ⟨a, ha, b, hb, h⟩ ↦ by subst hb h; simpa [mul_assoc] using ha,
        fun hx ↦ ⟨x * (ℓ : G × H)⁻¹, hx, (ℓ : G × H), rfl, inv_mul_cancel_right x _⟩⟩
    exact hpre ▸ measurable_mul_const (ℓ : G × H)⁻¹ hF.measurableSet.inv
  have hdisj : (s : Set L).PairwiseDisjoint (fun ℓ : L ↦ F⁻¹ * {(ℓ : G × H)}) :=
    fun _ _ _ _ hne ↦ hF.pairwise_disjoint_inv_mul hne
  have hm_𝓐F : (mG.prod mH) 𝓐F = covolume L (G × H) (mG.prod mH) * (s.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hdisj htile_meas]
    simp_rw [hF.measure_prod_inv_mul_eq_covolume mG mH]
    simp [mul_comm]
  have hcard_𝓐F : (((L : Set (G × H)) ∩ 𝓐F).encard : ℝ≥0∞) = (s.card : ℝ≥0∞) := by
    rw [hF.encard_inter_biUnion_inv_mul s, ENat.toENNReal_coe]
  refine ⟨?_, ?_⟩
  · calc covolume L (G × H) (mG.prod mH) * (((L : Set (G × H)) ∩ 𝓐).encard : ℝ≥0∞)
        ≤ covolume L (G × H) (mG.prod mH) * (((L : Set (G × H)) ∩ 𝓐F).encard : ℝ≥0∞) :=
          mul_le_mul_right (ENat.toENNReal_mono (encard_le_encard
            (inter_subset_inter_right _ h𝓐_sub))) _
      _ = (mG.prod mH) 𝓐F := by rw [hcard_𝓐F, hm_𝓐F]
      _ ≤ (mG.prod mH) ((F⁻¹ * F) * 𝓐) := measure_mono h𝓐F_sub
  · calc (mG.prod mH) 𝓐 ≤ (mG.prod mH) 𝓐F := measure_mono h𝓐_sub
      _ = covolume L (G × H) (mG.prod mH) * (((L : Set (G × H)) ∩ 𝓐F).encard : ℝ≥0∞) := by
          rw [hm_𝓐F, hcard_𝓐F]
      _ ≤ covolume L (G × H) (mG.prod mH) *
            (((L : Set (G × H)) ∩ ((F⁻¹ * F) * 𝓐)).encard : ℝ≥0∞) :=
          mul_le_mul_right (ENat.toENNReal_mono (encard_le_encard
            (inter_subset_inter_right _ h𝓐F_sub))) _

namespace IsCutAndProjectScheme

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H] in
/-- Because $\pi^G|_{\mathcal{L}}$ is injective, $\mathcal{L} \cap (A \times S)$ maps bijectively
onto $\Lambda_S \cap A$ under $\pi^G$, giving equal extended cardinalities for all $A \subseteq G$
and $S \subseteq H$. -/
theorem encard_inter_prod_eq_encard_cutAndProjectSet {L : Subgroup (G × H)}
    (hL : IsCutAndProjectScheme L) (A : Set G) (S : Set H) :
    ((L : Set (G × H)) ∩ (A ×ˢ S)).encard = (cutAndProjectSet L S ∩ A).encard := by
  have himg : Prod.fst '' ((L : Set (G × H)) ∩ (A ×ˢ S)) = cutAndProjectSet L S ∩ A := by
    ext x
    simp only [mem_image, mem_inter_iff, mem_prod, mem_cutAndProjectSet_iff, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨habL, haA, hbS⟩, hax⟩ ↦ ⟨⟨b, hbS, hax ▸ habL⟩, hax ▸ haA⟩,
      fun ⟨⟨b, hbS, hxbL⟩, hxA⟩ ↦ ⟨x, b, ⟨hxbL, hxA, hbS⟩, rfl⟩⟩
  rw [← himg, (hL.injOn_fst.mono inter_subset_left).encard_image]

omit [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H] in
/-- For any relatively compact subset $S \subseteq H$ and any subset $A \subseteq G$,
`pointMeasure (cutAndProjectSet L S) A` equals the extended cardinality of
$\mathcal{L} \cap (A \times S)$. -/
theorem pointMeasure_cutAndProjectSet_eq_encard_inter_prod {L : Subgroup (G × H)}
    (hL : IsCutAndProjectScheme L) {S : Set H} (hS : IsCompact (closure S)) (A : Set G) :
    pointMeasure (cutAndProjectSet L S) A =
      (((L : Set (G × H)) ∩ (A ×ˢ S)).encard : ℝ≥0∞) := by
  rw [(hL.isLocallyFiniteSet_cutAndProjectSet hS).pointMeasure_apply_eq_encard A,
    hL.encard_inter_prod_eq_encard_cutAndProjectSet A S]

private lemma exists_symmUnitCompactSets_fd_of_open_relCompact {L : Subgroup (G × H)}
    (hL : IsCutAndProjectScheme L) {U : Set H} (hU_ne : U.Nonempty) (hU_open : IsOpen U)
    (hU_comp : IsCompact (closure U)) :
    ∃ K ∈ symmUnitCompactSets G, ∃ F : Set (G × H), IsLeftFundamentalDomain L F ∧
      ∀ (A : Set G) (T : Set H) (h : H),
        (F⁻¹ * F) * (A ×ˢ (T * {h})) ⊆ (K * A) ×ˢ (((U⁻¹ * U) * T) * {h}) := by
  obtain ⟨VG, ⟨v₀, hv₀⟩, _, hVG_comp, -, F, hF_sub, hF⟩ :=
    hL.exists_isLeftFundamentalDomain_subset_prod_open hU_ne hU_open hU_comp
  let K : Set G := (closure VG)⁻¹ * closure VG
  have hK_symm : K ∈ symmUnitCompactSets G :=
    ⟨hVG_comp.inv.mul hVG_comp, by simp [K, mul_inv_rev],
      ⟨v₀⁻¹, Set.inv_mem_inv.mpr (subset_closure hv₀), v₀, subset_closure hv₀, inv_mul_cancel v₀⟩⟩
  refine ⟨K, hK_symm, F, hF, fun A T h ↦ ?_⟩
  rintro _ ⟨_, ⟨⟨g₁, u₁⟩, h₁, ⟨g₂, u₂⟩, h₂, rfl⟩, ⟨a, w⟩, ⟨haA, hwT⟩, rfl⟩
  have h₁' := hF_sub (Set.mem_inv.mp h₁); have h₂' := hF_sub h₂
  rcases hwT with ⟨t, ht, bh, hbh, rfl⟩
  rw [mem_singleton_iff] at hbh; rw [hbh]
  exact ⟨⟨g₁ * g₂, ⟨g₁, Set.mem_inv.mpr (subset_closure h₁'.1), g₂, subset_closure h₂'.1, rfl⟩,
      a, haA, rfl⟩,
    ⟨(u₁ * u₂) * t, ⟨u₁ * u₂, ⟨u₁, Set.mem_inv.mpr h₁'.2, u₂, h₂'.2, rfl⟩, t, ht, rfl⟩,
      h, rfl, mul_assoc (u₁ * u₂) t h⟩⟩

/-- **Uniform upper window-counting estimate:** for any relatively compact window $W \subseteq H$
and any $\eta > 0$ in $[0, \infty]$, there exists $K \in \mathcal{K}_{s0}(G)$ such that for every
compact $A \subseteq G$ and every shift $h \in H$,
$\mathrm{covol}(\mathcal{L}) \cdot \delta_{\Lambda_{W h}}(A) \le
\mathrm{covol}(\mathcal{L}) \cdot \delta_{\Lambda_{\overline{W} h}}(A) \le
(m_H(\overline{W}) + \eta) \cdot m_G(K A)$. -/
theorem exists_symmUnitCompactSets_covolume_mul_pointMeasure_le
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W)) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ K ∈ symmUnitCompactSets G, ∀ ⦃A : Set G⦄, IsCompact A → ∀ h : H,
      covolume L (G × H) (mG.prod mH) * pointMeasure (cutAndProjectSet L (W * {h})) A ≤
        covolume L (G × H) (mG.prod mH) *
          pointMeasure (cutAndProjectSet L (closure W * {h})) A ∧
      covolume L (G × H) (mG.prod mH) *
          pointMeasure (cutAndProjectSet L (closure W * {h})) A ≤
        (mH (closure W) + η) * mG (K * A) := by
  have : mH.Regular := hL.regular_right mH
  have := hL.isMulRightInvariant_right mH
  have := hL.countable; have := hL.isCocompact
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  obtain ⟨O, hWO, hOo, hO_lt⟩ := Set.exists_isOpen_lt_of_lt (closure W) (mH (closure W) + η)
    (ENNReal.lt_add_right hW.measure_lt_top.ne hη.ne')
  obtain ⟨U, hU_ne, hU_open, hU_comp, hUWO⟩ :=
    exists_open_relCompact_nhds_one_inv_mul_mul_subset hW hOo hWO
  obtain ⟨K, hK_symm, F, hF, hF_sub_prod⟩ :=
    exists_symmUnitCompactSets_fd_of_open_relCompact hL hU_ne hU_open hU_comp
  refine ⟨K, hK_symm, fun A hA h ↦ ⟨mul_le_mul_right
    (pointMeasure_mono (cutAndProjectSet_mono L (mul_subset_mul_right subset_closure)) A) _, ?_⟩⟩
  have hWh_comp : IsCompact (closure W * {h}) := hW.mul isCompact_singleton
  let 𝓐 : Set (G × H) := A ×ˢ (closure W * {h})
  have htile := (tiling_measure_and_count_bounds_prod mG mH hL hF (hA.prod hWh_comp)).1
  rw [hL.pointMeasure_cutAndProjectSet_eq_encard_inter_prod hWh_comp.closure A]
  calc covolume L (G × H) (mG.prod mH) * (((L : Set (G × H)) ∩ 𝓐).encard : ℝ≥0∞)
      ≤ (mG.prod mH) ((F⁻¹ * F) * 𝓐) := htile
    _ ≤ (mG.prod mH) ((K * A) ×ˢ (((U⁻¹ * U) * closure W) * {h})) :=
        measure_mono (hF_sub_prod A (closure W) h)
    _ = mG (K * A) * mH ((U⁻¹ * U) * closure W) := by
        rw [Measure.prod_prod, measure_mul_singleton]
    _ ≤ mG (K * A) * (mH (closure W) + η) :=
        mul_le_mul_right ((measure_mono hUWO).trans hO_lt.le) _
    _ = (mH (closure W) + η) * mG (K * A) := mul_comm _ _

/-- **Uniform lower window-counting estimate:** for any relatively compact window $W \subseteq H$
and any $c < m_H(\mathring{W})$, there exists $K \in \mathcal{K}_{s0}(G)$ such that for every
compact $A \subseteq G$ and every shift $h \in H$,
$c \cdot m_G(A) \le \mathrm{covol}(\mathcal{L}) \cdot \delta_{\Lambda_{\mathring{W} h}}(K A) \le
\mathrm{covol}(\mathcal{L}) \cdot \delta_{\Lambda_{W h}}(K A)$. -/
theorem exists_symmUnitCompactSets_le_covolume_mul_pointMeasure
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W)) {c : ℝ≥0∞} (hc : c < mH (interior W)) :
    ∃ K ∈ symmUnitCompactSets G, ∀ ⦃A : Set G⦄, IsCompact A → ∀ h : H,
      c * mG A ≤
        covolume L (G × H) (mG.prod mH) *
          pointMeasure (cutAndProjectSet L (interior W * {h})) (K * A) ∧
      covolume L (G × H) (mG.prod mH) *
          pointMeasure (cutAndProjectSet L (interior W * {h})) (K * A) ≤
        covolume L (G × H) (mG.prod mH) *
          pointMeasure (cutAndProjectSet L (W * {h})) (K * A) := by
  have : mH.Regular := hL.regular_right mH
  have := hL.isMulRightInvariant_right mH
  have := hL.countable; have := hL.isCocompact
  have : SigmaFinite mH := sigmaFinite_right_of_countable_isCocompact_prod L mH
  obtain ⟨V₀, hV₀_sub, hV₀_comp, hV₀_gt⟩ := isOpen_interior.exists_lt_isCompact hc
  obtain ⟨U, hU_ne, hU_open, hU_comp, hUV₀⟩ :=
    exists_open_relCompact_nhds_one_inv_mul_mul_subset hV₀_comp isOpen_interior hV₀_sub
  obtain ⟨K, hK_symm, F, hF, hF_sub_prod⟩ :=
    exists_symmUnitCompactSets_fd_of_open_relCompact hL hU_ne hU_open hU_comp
  refine ⟨K, hK_symm, fun A hA h ↦ ⟨?_, mul_le_mul_right
    (pointMeasure_mono (cutAndProjectSet_mono L (mul_subset_mul_right interior_subset)) (K * A))
    _⟩⟩
  have hIntWh_comp : IsCompact (closure (interior W * {h})) :=
    (hW.mul isCompact_singleton).closure_of_subset
      (mul_subset_mul_right (interior_subset.trans subset_closure))
  let 𝓐 : Set (G × H) := A ×ˢ (V₀ * {h})
  have h𝓐_comp : IsCompact 𝓐 := hA.prod (hV₀_comp.mul isCompact_singleton)
  have htile := (tiling_measure_and_count_bounds_prod mG mH hL hF h𝓐_comp).2
  have hsub_prod : (F⁻¹ * F) * 𝓐 ⊆ (K * A) ×ˢ (interior W * {h}) :=
    (hF_sub_prod A V₀ h).trans (prod_mono_right (mul_subset_mul_right hUV₀))
  rw [hL.pointMeasure_cutAndProjectSet_eq_encard_inter_prod hIntWh_comp (K * A)]
  calc c * mG A ≤ mH V₀ * mG A := mul_le_mul_left hV₀_gt.le _
    _ = (mG.prod mH) 𝓐 := by rw [Measure.prod_prod, measure_mul_singleton, mul_comm]
    _ ≤ covolume L (G × H) (mG.prod mH) *
          (((L : Set (G × H)) ∩ ((F⁻¹ * F) * 𝓐)).encard : ℝ≥0∞) := htile
    _ ≤ covolume L (G × H) (mG.prod mH) *
          (((L : Set (G × H)) ∩ ((K * A) ×ˢ (interior W * {h}))).encard : ℝ≥0∞) :=
        mul_le_mul_right (ENat.toENNReal_mono (encard_le_encard
          (inter_subset_inter_right _ hsub_prod))) _

/-- Lower Leptin density bound $\frac{m_H(\mathring{W})}{\mathrm{covol}(\mathcal{L})} \le
L^-_{\Lambda_{\mathring{W}}}$ for any relatively compact window $W \subseteq H$ in a
cut-and-project scheme $(G, H, \mathcal{L})$ (without requiring amenability of $G$). -/
theorem lowerLeptinDensity_cutAndProjectSet_interior_ge
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W)) :
    mH (interior W) / covolume L (G × H) (mG.prod mH) ≤
      lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L (interior W))) := by
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  have hc : r * covolume L (G × H) (mG.prod mH) < mH (interior W) :=
    (ENNReal.lt_div_iff_mul_lt (Or.inl hcov_pos.ne') (Or.inl hcov_lt.ne)).mp hr_lt
  obtain ⟨K, hK_symm, hK_est⟩ :=
    hL.exists_symmUnitCompactSets_le_covolume_mul_pointMeasure mG mH hW hc
  have hK : K ∈ compactSets G := symmUnitCompactSets_subset_compactSets hK_symm
  have hr_le : r ≤ lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L (interior W))) := by
    rw [lowerLeptinDensity_def]
    refine le_trans (le_iInf₂ fun A hA ↦ ?_)
      (le_biSup (fun K' ↦ ⨅ A ∈ posCompactSets mG,
        pointMeasure (cutAndProjectSet L (interior W)) (K' * A) / mG A) hK)
    have h1 := (hK_est hA.1 1).1
    rw [Set.singleton_one, mul_one] at h1
    rw [ENNReal.le_div_iff_mul_le (Or.inl hA.2.ne') (Or.inl hA.1.measure_lt_top.ne),
      ← ENNReal.mul_div_cancel_right (a := pointMeasure (cutAndProjectSet L (interior W)) (K * A))
        hcov_pos.ne' hcov_lt.ne,
      ENNReal.le_div_iff_mul_le (Or.inl hcov_pos.ne') (Or.inl hcov_lt.ne)]
    simpa [mul_assoc, mul_comm, mul_left_comm] using h1
  exact hr_gt.not_ge hr_le

/-- Upper Leptin density bound
$L^+_{\Lambda_{\overline{W}}} \le \frac{m_H(\overline{W})}{\mathrm{covol}(\mathcal{L})}$ for any
relatively compact window $W \subseteq H$ in a cut-and-project scheme $(G, H, \mathcal{L})$
(without requiring amenability of $G$). -/
theorem upperLeptinDensity_cutAndProjectSet_closure_le
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W)) :
    upperLeptinDensity mG (pointMeasure (cutAndProjectSet L (closure W))) ≤
      mH (closure W) / covolume L (G × H) (mG.prod mH) := by
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let η : ℝ≥0∞ := min 1 ε * covolume L (G × H) (mG.prod mH)
  have hη_pos : 0 < η := ENNReal.mul_pos (lt_min zero_lt_one hε).ne' hcov_pos.ne'
  obtain ⟨K, hK_symm, hK_est⟩ :=
    hL.exists_symmUnitCompactSets_covolume_mul_pointMeasure_le mG mH hW hη_pos
  have hK : K ∈ compactSets G := symmUnitCompactSets_subset_compactSets hK_symm
  have hsup_le : (⨆ A ∈ posCompactSets mG,
      pointMeasure (cutAndProjectSet L (closure W)) A / mG (K * A)) ≤
      (mH (closure W) + η) / covolume L (G × H) (mG.prod mH) := by
    refine iSup₂_le fun A hA ↦ ?_
    have hKA : K * A ∈ posCompactSets mG := mul_left_mem_posCompactSets hK hA
    have h2 := (hK_est hA.1 1).2
    rw [Set.singleton_one, mul_one] at h2
    rw [ENNReal.div_le_iff_le_mul (Or.inl hKA.2.ne') (Or.inl hKA.1.measure_lt_top.ne),
      show (mH (closure W) + η) / covolume L (G × H) (mG.prod mH) * mG (K * A) =
        ((mH (closure W) + η) * mG (K * A)) / covolume L (G × H) (mG.prod mH) by
        simp only [div_eq_mul_inv, mul_assoc, mul_comm (covolume L (G × H) (mG.prod mH))⁻¹],
      ENNReal.le_div_iff_mul_le (Or.inl hcov_pos.ne') (Or.inl hcov_lt.ne)]
    simpa [mul_comm] using h2
  rw [upperLeptinDensity_def]
  refine (biInf_le (fun K' ↦ ⨆ A ∈ posCompactSets mG,
    pointMeasure (cutAndProjectSet L (closure W)) A / mG (K' * A)) hK).trans (hsup_le.trans ?_)
  rw [ENNReal.add_div, show η = min 1 ε * covolume L (G × H) (mG.prod mH) from rfl,
    ENNReal.mul_div_cancel_right hcov_pos.ne' hcov_lt.ne]
  exact add_le_add_right (min_le_right 1 ε) _

/-- **Leptin density estimates for weak model sets:** for any cut-and-project scheme
$(G, H, \mathcal{L})$ with amenable $G$ and any relatively compact window $W \subseteq H$,
$$\frac{m_H(\mathring{W})}{\mathrm{covol}(\mathcal{L})}
\le L^-_{\Lambda_{\mathring{W}}}
\le L^-_{\Lambda_W}
\le L^+_{\Lambda_W}
\le L^+_{\Lambda_{\overline{W}}}
\le \frac{m_H(\overline{W})}{\mathrm{covol}(\mathcal{L})}.$$ -/
theorem leptinDensity_cutAndProjectSet_bounds [Amenable G]
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsCompact (closure W)) :
    mH (interior W) / covolume L (G × H) (mG.prod mH) ≤
        lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L (interior W))) ∧
      lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L (interior W))) ≤
        lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L W)) ∧
      lowerLeptinDensity mG (pointMeasure (cutAndProjectSet L W)) ≤
        upperLeptinDensity mG (pointMeasure (cutAndProjectSet L W)) ∧
      upperLeptinDensity mG (pointMeasure (cutAndProjectSet L W)) ≤
        upperLeptinDensity mG (pointMeasure (cutAndProjectSet L (closure W))) ∧
      upperLeptinDensity mG (pointMeasure (cutAndProjectSet L (closure W))) ≤
        mH (closure W) / covolume L (G × H) (mG.prod mH) :=
  ⟨hL.lowerLeptinDensity_cutAndProjectSet_interior_ge mG mH hW,
    lowerLeptinDensity_mono mG (pointMeasure_mono (cutAndProjectSet_mono L interior_subset)),
    lowerLeptinDensity_le_upperLeptinDensity_of_amenable mG
      (pointMeasure (cutAndProjectSet L W)),
    upperLeptinDensity_mono mG (pointMeasure_mono (cutAndProjectSet_mono L subset_closure)),
    hL.upperLeptinDensity_cutAndProjectSet_closure_le mG mH hW⟩

/-- **Window density formula for Riemann-measurable weak model sets:** for any cut-and-project
scheme $(G, H, \mathcal{L})$ with amenable $G$ and any Riemann-measurable window $W \subseteq H$,
$\Lambda_W$ has Leptin density $L_{\Lambda_W} = \frac{m_H(W)}{\mathrm{covol}(\mathcal{L})}$. -/
theorem hasLeptinDensity_cutAndProjectSet [Amenable G]
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) :
    HasLeptinDensity mG (pointMeasure (cutAndProjectSet L W))
      (mH W / covolume L (G × H) (mG.prod mH)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL.leptinDensity_cutAndProjectSet_bounds mG mH hW.1
  rw [hW.measure_interior_eq] at h1
  rw [hW.measure_closure_eq] at h5
  rw [hasLeptinDensity_iff]
  exact ⟨le_antisymm (h3.trans (h4.trans h5)) (h1.trans h2),
    le_antisymm (h4.trans h5) ((h1.trans h2).trans h3)⟩

/-- For a regular model set window ($W \subseteq H$ Riemann-measurable with
$\mathring{W} \ne \varnothing$) in a cut-and-project scheme $(G, H, \mathcal{L})$ with amenable
$G$, $\Lambda_W$ has strictly positive finite Leptin density
$L_{\Lambda_W} = \frac{m_H(W)}{\mathrm{covol}(\mathcal{L})}$. -/
theorem hasLeptinDensity_cutAndProjectSet_pos_and_lt_top [Amenable G]
    (mG : Measure G) [mG.IsHaarMeasure] (mH : Measure H) [mH.IsHaarMeasure]
    {L : Subgroup (G × H)} (hL : IsCutAndProjectScheme L)
    {W : Set H} (hW : IsRiemannMeasurableWindow mH W) (hint : (interior W).Nonempty) :
    HasLeptinDensity mG (pointMeasure (cutAndProjectSet L W))
        (mH W / covolume L (G × H) (mG.prod mH)) ∧
      0 < mH W / covolume L (G × H) (mG.prod mH) ∧
      mH W / covolume L (G × H) (mG.prod mH) < ⊤ := by
  obtain ⟨hcov_pos, hcov_lt⟩ := hL.covolume_prod_pos_and_lt_top mG mH
  have hmW_pos : 0 < mH W := measure_pos_of_nonempty_interior mH hint
  have hmW_lt : mH W < ⊤ := (measure_mono subset_closure).trans_lt hW.1.measure_lt_top
  exact ⟨hL.hasLeptinDensity_cutAndProjectSet mG mH hW,
    ENNReal.div_pos hmW_pos.ne' hcov_lt.ne, ENNReal.div_lt_top hmW_lt.ne hcov_pos.ne'⟩

end IsCutAndProjectScheme

end TilingAndEstimates

end LeptinDensityOfWeakModelSets

end Papers.arxiv_2107_04760
