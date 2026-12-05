module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.Basic
public import PaperLib.Topology.Algebra.Group.BohrTopology

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bohr Neighborhoods, Trigonometric Polynomials, and Generalized Difference Sets

Foundational definitions, topological bridges, almost-periodicity criteria, finite-index scaling,
quantitative integer Bohr scaling, and generalized difference set identities for John T. Griesmer,
*Bohr neighborhoods in generalized difference sets*
(`BohrNhoodsGeneralDiffs.tex`, Section 1, lines 60–167).

## Main declarations

* **Continuous characters and Bohr neighborhoods**:
  `pointwiseCharacterMulEquiv`,
  `continuousAddCharEquivCircleChar`,
  `addCharEquivCircleCharOfDiscrete`,
  `bohrSet`, `bohrSet_def`, `mem_bohrSet_iff`,
  `bohrSet_eq_topologicalAddGroup_bohrSet`,
  `zero_mem_bohrSet`, `bohrSet_mono`, `isOpen_bohrSet`,
  `bohrSet_mem_nhds_zero`,
  `containsBohrSetOfRank_iff_exists_bohrSet`,
  `IsBohrNeighborhoodOfZero`, `isBohrNeighborhoodOfZero_def`,
  `isBohrNeighborhoodOfZero_iff`, `isBohrNeighborhoodOfZero_bohrSet`,
  `IsBohrNeighborhoodOfZero.mono`, `IsBohrNeighborhoodOfZero.zero_mem`,
  `IsBohrNeighborhoodOfZero.mem_nhds_zero`,
  `IsBohrNeighborhoodOfZero.inter`,
  `IsBohrNeighborhoodOfZero.image_toBohr_mem_nhds`,
  `isBohrNeighborhoodOfZero_iff_mem_nhds_bohr`,
  `isBohrNeighborhoodOfZero_singleton_zero_of_finite`.
* **Trigonometric polynomials, uniform almost periodicity, and Bohr supports**:
  `trigPolynomialSubalgebra`, `trigPolynomialSubalgebra_def`,
  `mem_trigPolynomialSubalgebra_iff`,
  `IsTrigPolynomial`, `isTrigPolynomial_def`,
  `isTrigPolynomial_iff`, `isTrigPolynomial_iff_exists_sum`,
  `isTrigPolynomial_character`, `IsTrigPolynomial.const`,
  `IsTrigPolynomial.zero`, `IsTrigPolynomial.one`,
  `IsTrigPolynomial.add`, `IsTrigPolynomial.sub`,
  `IsTrigPolynomial.neg`, `IsTrigPolynomial.mul`,
  `IsTrigPolynomial.smul`, `IsTrigPolynomial.sum`,
  `IsUniformlyAlmostPeriodic`, `isUniformlyAlmostPeriodic_def`,
  `isUniformlyAlmostPeriodic_iff`,
  `IsTrigPolynomial.isUniformlyAlmostPeriodic`,
  `IsUniformlyAlmostPeriodic.add`, `IsUniformlyAlmostPeriodic.smul`,
  `bohrSet_subset_support_of_approx_trigSum`,
  `IsUniformlyAlmostPeriodic.isBohrNeighborhoodOfZero_support`,
  `IsTrigPolynomial.isBohrNeighborhoodOfZero_support`,
  `isBohrNeighborhoodOfZero_support_of_isTrigPolynomial`,
  `isBohrNeighborhoodOfZero_support_of_isUniformlyAlmostPeriodic`.
* **Finite-index integer scaling and quantitative `ℤ` Bohr scaling**:
  `isBohrNeighborhoodOfZero_zsmul_of_finiteIndex`,
  `intBohrScaleRadius`, `intBohrScaleRadius_def`,
  `intBohrScaleRadius_pos`, `intBohrScaleRadius_le`,
  `exists_bohrSet_subset_zsmul_bohrSet_int`.
* **Generalized difference sets, permutation invariance, and odd-integer sharpness**:
  `strictGeneralizedDiffSet`, `strictGeneralizedDiffSet_def`,
  `mem_strictGeneralizedDiffSet_iff`, `strictGeneralizedDiffSet_mono`,
  `generalizedDiffSet`, `generalizedDiffSet_def`,
  `mem_generalizedDiffSet_iff`, `zero_mem_generalizedDiffSet`,
  `strictGeneralizedDiffSet_subset_generalizedDiffSet`,
  `generalizedDiffSet_mono`,
  `strictGeneralizedDiffSet_comp_equiv`,
  `generalizedDiffSet_comp_equiv`,
  `odd_threeFold_eq_odd`,
  `not_isBohrNeighborhoodOfZero_odd_threeFold`,
  `strictGeneralizedDiffSet_odd_threeFold_eq_odd`,
  `not_isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_odd`,
  `generalizedDiffSet_odd_threeFold_eq_insert_zero`,
  `not_isBohrNeighborhoodOfZero_generalizedDiffSet_odd`.

## Source correspondence

In `BohrNhoodsGeneralDiffs.tex` (`\label{sec:Intro}`, lines 60–167):

* Lines 62–71 (continuous characters, Bohr sets $\mathrm{Bohr}(\chi_1, \dots, \chi_d; \varepsilon)$,
  and Bohr neighborhoods of $0$): `pointwiseCharacterMulEquiv`,
  `continuousAddCharEquivCircleChar`,
  `addCharEquivCircleCharOfDiscrete`, `bohrSet`,
  `IsBohrNeighborhoodOfZero`,
  `isBohrNeighborhoodOfZero_iff_mem_nhds_bohr`,
  `isBohrNeighborhoodOfZero_singleton_zero_of_finite`.
* Lines 64–65 and `\label{rem:APtoBohr}` (lines 72–73, trigonometric polynomials, uniformly almost
  periodic functions, and Bohr neighborhoods inside their supports):
  `trigPolynomialSubalgebra`, `mem_trigPolynomialSubalgebra_iff`,
  `IsTrigPolynomial`, `IsUniformlyAlmostPeriodic`,
  `bohrSet_subset_support_of_approx_trigSum`,
  `IsTrigPolynomial.isBohrNeighborhoodOfZero_support`,
  `IsUniformlyAlmostPeriodic.isBohrNeighborhoodOfZero_support`,
  `isBohrNeighborhoodOfZero_support_of_isTrigPolynomial`,
  `isBohrNeighborhoodOfZero_support_of_isUniformlyAlmostPeriodic`.
* Lines 90–91 (generalized difference sets $\vec{c} \cdot A$ and strict mutually distinct sums):
  `strictGeneralizedDiffSet`, `generalizedDiffSet`.
* Line 114 (reordering invariance of $\vec{c} \cdot A$ under permutations of $\{1, \dots, d\}$):
  `strictGeneralizedDiffSet_comp_equiv`,
  `generalizedDiffSet_comp_equiv`.
* Line 125 (necessity of the coefficient-sum divisibility condition witnessed by the odd integers
  $A \subseteq \mathbb{Z}$ satisfying $A - A + A = A$):
  `odd_threeFold_eq_odd`,
  `not_isBohrNeighborhoodOfZero_odd_threeFold`,
  `strictGeneralizedDiffSet_odd_threeFold_eq_odd`,
  `not_isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_odd`,
  `generalizedDiffSet_odd_threeFold_eq_insert_zero`,
  `not_isBohrNeighborhoodOfZero_generalizedDiffSet_odd`.
* `\label{lem:IndexBohr}` (lines 134–139, preservation of Bohr neighborhoods of $0$ under scaling
  by $c \in \mathbb{Z}$ when $cG$ has finite index in $G$, together with quantitative scaling in
  $\mathbb{Z}$):
  `isBohrNeighborhoodOfZero_zsmul_of_finiteIndex`,
  `intBohrScaleRadius`,
  `exists_bohrSet_subset_zsmul_bohrSet_int`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology
open scoped BigOperators Real

namespace Papers.arxiv_2108_01302

open AddCommGroup

/-! ### Continuous Characters and Basic Bohr Neighborhoods -/

section CharactersAndBohrSets

/-- Canonical multiplicative group isomorphism identifying the pointwise character group of
`Multiplicative G` with bundled continuous circle-valued characters `Multiplicative G →ₜ* Circle`.
-/
def pointwiseCharacterMulEquiv (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    TopologicalGroup.PointwiseCharacterGroup (Multiplicative G) ≃*
      (Multiplicative G →ₜ* Circle) where
  toFun := TopologicalGroup.PointwiseCharacterGroup.toContinuousMonoidHom
  invFun := TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom
  left_inv :=
    TopologicalGroup.PointwiseCharacterGroup.ofContinuousMonoidHom_toContinuousMonoidHom
  right_inv :=
    TopologicalGroup.PointwiseCharacterGroup.toContinuousMonoidHom_ofContinuousMonoidHom
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ rfl

@[simp, grind =]
theorem pointwiseCharacterMulEquiv_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : TopologicalGroup.PointwiseCharacterGroup (Multiplicative G)) (x : Multiplicative G) :
    pointwiseCharacterMulEquiv G χ x = χ.1 x := rfl

@[simp, grind =]
theorem pointwiseCharacterMulEquiv_symm_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : Multiplicative G →ₜ* Circle) (x : Multiplicative G) :
    ((pointwiseCharacterMulEquiv G).symm χ).1 x = χ x := rfl

/-- Canonical additive group isomorphism between continuous `ℝ/ℤ`-valued characters
`G →ₜ+ UnitAddCircle` and `Additive (Multiplicative G →ₜ* Circle)` induced by
`x ↦ e^{2π i x}`. -/
def continuousAddCharEquivCircleChar (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    (G →ₜ+ UnitAddCircle) ≃+ Additive (Multiplicative G →ₜ* Circle) where
  toFun φ := Additive.ofMul
    { toFun := fun x ↦
        Additive.toMul
          (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle (φ (Multiplicative.toAdd x)))
      map_one' := by
        change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle (φ 0)) = 1
        rw [map_zero, TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply,
          AddCircle.toCircle_zero]
      map_mul' := fun x y ↦ by
        change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
            (φ (Multiplicative.toAdd x + Multiplicative.toAdd y))) = _
        rw [map_add, TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply,
          TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply,
          TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply, AddCircle.toCircle_add]
      continuous_toFun :=
        (AddCircle.homeomorphCircle one_ne_zero).continuous.comp
          (φ.continuous.comp continuous_toAdd) }
  invFun χ :=
    { toFun := fun g ↦
        TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul ((Additive.toMul χ) (Multiplicative.ofAdd g)))
      map_zero' := by
        change TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul ((Additive.toMul χ) 1)) = 0
        rw [map_one]
        exact map_zero TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
      map_add' := fun a b ↦ by
        change TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
          (Additive.ofMul ((Additive.toMul χ)
            (Multiplicative.ofAdd a * Multiplicative.ofAdd b))) = _
        rw [map_mul]
        exact map_add TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm _ _
      continuous_toFun :=
        TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm.continuous.comp
          (continuous_ofMul.comp ((map_continuous (Additive.toMul χ)).comp continuous_ofAdd)) }
  left_inv φ := ContinuousAddMonoidHom.ext fun g ↦
    TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm_apply_apply (φ g)
  right_inv χ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun x ↦ by
    change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
      (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
        (Additive.ofMul ((Additive.toMul χ) x)))) = _
    rw [TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.apply_symm_apply]
    rfl
  map_add' φ₁ φ₂ := Additive.toMul.injective <| ContinuousMonoidHom.ext fun x ↦ by
    change Additive.toMul (TopologicalAddGroup.unitAddCircleEquivAdditiveCircle
      (φ₁ (Multiplicative.toAdd x) + φ₂ (Multiplicative.toAdd x))) = _
    rw [map_add]
    rfl

@[simp, grind =]
theorem continuousAddCharEquivCircleChar_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (φ : G →ₜ+ UnitAddCircle) (x : Multiplicative G) :
    Additive.toMul (continuousAddCharEquivCircleChar G φ) x =
      AddCircle.toCircle (φ (Multiplicative.toAdd x)) :=
  TopologicalAddGroup.unitAddCircleEquivAdditiveCircle_apply (φ (Multiplicative.toAdd x))

@[simp, grind =]
theorem continuousAddCharEquivCircleChar_symm_apply {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] (χ : Additive (Multiplicative G →ₜ* Circle)) (g : G) :
    (continuousAddCharEquivCircleChar G).symm χ g =
      TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
        (Additive.ofMul ((Additive.toMul χ) (Multiplicative.ofAdd g))) := rfl

/-- For a discrete abelian group `G`, every algebraic homomorphism `G →+ UnitAddCircle` corresponds
canonically to a continuous circle-valued character `Multiplicative G →ₜ* Circle`. -/
def addCharEquivCircleCharOfDiscrete (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] :
    (G →+ UnitAddCircle) ≃+ Additive (Multiplicative G →ₜ* Circle) :=
  AddEquiv.trans
    { toFun := fun φ ↦ ⟨φ, continuous_of_discreteTopology⟩
      invFun := ContinuousAddMonoidHom.toAddMonoidHom
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ ContinuousAddMonoidHom.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
    (continuousAddCharEquivCircleChar G)

@[simp, grind =]
theorem addCharEquivCircleCharOfDiscrete_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] (φ : G →+ UnitAddCircle) (x : Multiplicative G) :
    Additive.toMul (addCharEquivCircleCharOfDiscrete G φ) x =
      AddCircle.toCircle (φ (Multiplicative.toAdd x)) :=
  continuousAddCharEquivCircleChar_apply ⟨φ, continuous_of_discreteTopology⟩ x

@[simp, grind =]
theorem addCharEquivCircleCharOfDiscrete_symm_apply {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G]
    (χ : Additive (Multiplicative G →ₜ* Circle)) (g : G) :
    (addCharEquivCircleCharOfDiscrete G).symm χ g =
      TopologicalAddGroup.unitAddCircleEquivAdditiveCircle.symm
        (Additive.ofMul ((Additive.toMul χ) (Multiplicative.ofAdd g))) := rfl

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- The Bohr neighborhood $\mathrm{Bohr}(\chi_1, \dots, \chi_d; \varepsilon)$ of $0$ in a
topological abelian group $G$ of rank $d$ and radius $\varepsilon$, consisting of all $g \in G$
with $\|\chi_i(g) - 1\| < \varepsilon$ for every $i \in \mathrm{Fin}\, d$. -/
def bohrSet {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) (ε : ℝ) : Set G :=
  {g : G | ∀ i, ‖(χ i (Multiplicative.ofAdd g) : ℂ) - 1‖ < ε}

theorem bohrSet_def {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) (ε : ℝ) :
    bohrSet χ ε = {g : G | ∀ i, ‖(χ i (Multiplicative.ofAdd g) : ℂ) - 1‖ < ε} := rfl

@[simp, grind =]
theorem mem_bohrSet_iff {d : ℕ} {χ : Fin d → (Multiplicative G →ₜ* Circle)} {ε : ℝ} {g : G} :
    g ∈ bohrSet χ ε ↔ ∀ i, ‖(χ i (Multiplicative.ofAdd g) : ℂ) - 1‖ < ε := Iff.rfl

/-- Bridge identifying `bohrSet χ ε` with `TopologicalAddGroup.bohrSet` on the image finset
`Finset.univ.image χ`. -/
theorem bohrSet_eq_topologicalAddGroup_bohrSet
    {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle))
    [DecidableEq (PontryaginDual (Multiplicative G))] (ε : ℝ) :
    bohrSet χ ε = TopologicalAddGroup.bohrSet (Finset.univ.image χ) ε := by
  ext g
  simp only [mem_bohrSet_iff, TopologicalAddGroup.mem_bohrSet]
  refine ⟨fun h γ hγ ↦ ?_, fun h i ↦ h (χ i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hγ
  exact h i

/-- Every Bohr set of positive radius contains `0`. -/
theorem zero_mem_bohrSet {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) {ε : ℝ}
    (hε : 0 < ε) : (0 : G) ∈ bohrSet χ ε := by
  intro i
  simpa only [ofAdd_zero, map_one, Circle.coe_one, sub_self, norm_zero] using hε

/-- Bohr sets with fixed characters are monotone in the radius `ε`. -/
theorem bohrSet_mono {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : bohrSet χ ε₁ ⊆ bohrSet χ ε₂ :=
  fun _ hg i ↦ (hg i).trans_le hε

/-- Every Bohr set in a topological abelian group `G` is open. -/
theorem isOpen_bohrSet {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) (ε : ℝ) :
    IsOpen (bohrSet χ ε) := by
  have hEq : bohrSet χ ε =
      ⋂ i : Fin d, (fun g : G ↦ (χ i (Multiplicative.ofAdd g) : ℂ)) ⁻¹' Metric.ball 1 ε := by
    ext g
    simp only [mem_bohrSet_iff, mem_iInter, mem_preimage, Metric.mem_ball, dist_eq_norm]
  rw [hEq]
  exact isOpen_iInter_of_finite fun i ↦
    Metric.isOpen_ball.preimage
      (continuous_subtype_val.comp ((map_continuous (χ i)).comp continuous_ofAdd))

/-- Every Bohr set of positive radius is a neighborhood of `0` in `G`. -/
theorem bohrSet_mem_nhds_zero {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle)) {ε : ℝ}
    (hε : 0 < ε) : bohrSet χ ε ∈ 𝓝 (0 : G) :=
  (isOpen_bohrSet χ ε).mem_nhds (zero_mem_bohrSet χ hε)

/-- Bridge characterizing `TopologicalAddGroup.ContainsBohrSetOfRank d ε B` in terms of a
`Fin d`-indexed tuple of continuous characters and `bohrSet χ ε`. -/
theorem containsBohrSetOfRank_iff_exists_bohrSet {d : ℕ} {ε : ℝ} {B : Set G} :
    TopologicalAddGroup.ContainsBohrSetOfRank d ε B ↔
      0 < ε ∧ ∃ χ : Fin d → (Multiplicative G →ₜ* Circle), bohrSet χ ε ⊆ B := by
  rw [TopologicalAddGroup.containsBohrSetOfRank_iff_exists_subset]
  constructor
  · rintro ⟨S, hS, hSB⟩
    obtain ⟨hε, χ, rfl⟩ := TopologicalAddGroup.isBohrSetOfRank_iff_exists_fin.mp hS
    exact ⟨hε, χ, hSB⟩
  · rintro ⟨hε, χ, hsub⟩
    exact ⟨bohrSet χ ε,
      TopologicalAddGroup.isBohrSetOfRank_iff_exists_fin.mpr ⟨hε, χ, rfl⟩, hsub⟩

/-- A subset `B` of a topological abelian group `G` is a **Bohr neighborhood of zero** if it
contains `bohrSet χ ε` for some rank `d : ℕ`, continuous characters
`χ : Fin d → (Multiplicative G →ₜ* Circle)`, and radius `ε > 0`; represented canonically via
`TopologicalAddGroup.ContainsBohrSet`. -/
abbrev IsBohrNeighborhoodOfZero (B : Set G) : Prop :=
  TopologicalAddGroup.ContainsBohrSet B

theorem isBohrNeighborhoodOfZero_def (B : Set G) :
    IsBohrNeighborhoodOfZero B ↔
      ∃ (d : ℕ) (χ : Fin d → (Multiplicative G →ₜ* Circle)) (ε : ℝ),
        0 < ε ∧ bohrSet χ ε ⊆ B := by
  dsimp only [IsBohrNeighborhoodOfZero]
  rw [TopologicalAddGroup.containsBohrSet_iff_exists_subset]
  constructor
  · rintro ⟨S, ⟨d, ε, hS⟩, hSB⟩
    obtain ⟨hε, χ, rfl⟩ := TopologicalAddGroup.isBohrSetOfRank_iff_exists_fin.mp hS
    exact ⟨d, χ, ε, hε, hSB⟩
  · rintro ⟨d, χ, ε, hε, hsub⟩
    exact ⟨bohrSet χ ε,
      ⟨d, ε, TopologicalAddGroup.isBohrSetOfRank_iff_exists_fin.mpr ⟨hε, χ, rfl⟩⟩, hsub⟩

@[simp, grind =]
theorem isBohrNeighborhoodOfZero_iff {B : Set G} :
    IsBohrNeighborhoodOfZero B ↔
      ∃ (d : ℕ) (χ : Fin d → (Multiplicative G →ₜ* Circle)) (ε : ℝ),
        0 < ε ∧ bohrSet χ ε ⊆ B :=
  isBohrNeighborhoodOfZero_def B

/-- Every Bohr set of positive radius is a Bohr neighborhood of zero. -/
theorem isBohrNeighborhoodOfZero_bohrSet {d : ℕ} (χ : Fin d → (Multiplicative G →ₜ* Circle))
    {ε : ℝ} (hε : 0 < ε) : IsBohrNeighborhoodOfZero (bohrSet χ ε) :=
  isBohrNeighborhoodOfZero_iff.mpr ⟨d, χ, ε, hε, Subset.rfl⟩

/-- Bohr neighborhoods of zero are closed upwards under set inclusion. -/
theorem IsBohrNeighborhoodOfZero.mono {B C : Set G} (hB : IsBohrNeighborhoodOfZero B)
    (hBC : B ⊆ C) : IsBohrNeighborhoodOfZero C := by
  rcases TopologicalAddGroup.containsBohrSet_iff_exists_subset.mp hB with ⟨S, hS, hSB⟩
  exact TopologicalAddGroup.containsBohrSet_iff_exists_subset.mpr ⟨S, hS, hSB.trans hBC⟩

/-- Every Bohr neighborhood of zero contains `0`. -/
theorem IsBohrNeighborhoodOfZero.zero_mem {B : Set G} (hB : IsBohrNeighborhoodOfZero B) :
    (0 : G) ∈ B :=
  TopologicalAddGroup.ContainsBohrSet.zero_mem hB

/-- Every Bohr neighborhood of zero is a neighborhood of `0` in `G`. -/
theorem IsBohrNeighborhoodOfZero.mem_nhds_zero {B : Set G} (hB : IsBohrNeighborhoodOfZero B) :
    B ∈ 𝓝 (0 : G) := by
  rcases TopologicalAddGroup.containsBohrSet_iff_exists_subset.mp hB with ⟨S, ⟨d, ε, hS⟩, hSB⟩
  exact mem_of_superset (hS.isOpen.mem_nhds hS.zero_mem) hSB

/-- The intersection of two Bohr neighborhoods of zero is a Bohr neighborhood of zero. -/
theorem IsBohrNeighborhoodOfZero.inter {B₁ B₂ : Set G}
    (hB₁ : IsBohrNeighborhoodOfZero B₁) (hB₂ : IsBohrNeighborhoodOfZero B₂) :
    IsBohrNeighborhoodOfZero (B₁ ∩ B₂) := by
  rcases isBohrNeighborhoodOfZero_iff.mp hB₁ with ⟨d₁, χ₁, ε₁, hε₁, hsub₁⟩
  rcases isBohrNeighborhoodOfZero_iff.mp hB₂ with ⟨d₂, χ₂, ε₂, hε₂, hsub₂⟩
  refine isBohrNeighborhoodOfZero_iff.mpr
    ⟨d₁ + d₂, Fin.addCases χ₁ χ₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun g hg ↦ ⟨hsub₁ ?_, hsub₂ ?_⟩⟩
  · intro i
    simpa only [Fin.addCases_left] using (hg (Fin.castAdd d₂ i)).trans_le (min_le_left _ _)
  · intro j
    simpa only [Fin.addCases_right] using (hg (Fin.natAdd d₁ j)).trans_le (min_le_right _ _)

/-- For any topological abelian group `G`, the image under `Bohr.toBohr` of a Bohr neighborhood of
zero in `G` is a neighborhood of `0` in `Bohr G`. -/
theorem IsBohrNeighborhoodOfZero.image_toBohr_mem_nhds {B : Set G}
    (hB : IsBohrNeighborhoodOfZero B) :
    Bohr.toBohr '' B ∈ 𝓝 (0 : Bohr G) := by
  rcases isBohrNeighborhoodOfZero_iff.mp hB with ⟨d, χ, ε, hε, hsub⟩
  let φ : Fin d → (G →+ UnitAddCircle) := fun i ↦
    ((continuousAddCharEquivCircleChar G).symm (Additive.ofMul (χ i))).toAddMonoidHom
  have htoCircle : ∀ (i : Fin d) (g : G),
      AddCircle.toCircle (φ i g) = χ i (Multiplicative.ofAdd g) := fun i g ↦ by
    have h1 := continuousAddCharEquivCircleChar_apply
      ((continuousAddCharEquivCircleChar G).symm (Additive.ofMul (χ i)))
      (Multiplicative.ofAdd g)
    rw [AddEquiv.apply_symm_apply] at h1
    exact h1.symm
  let F : Fin d → Bohr G → ℂ := fun i x ↦ (χ i (Multiplicative.ofAdd (Bohr.ofBohr x)) : ℂ)
  have hF_cont : ∀ i : Fin d, Continuous (F i) := fun i ↦ by
    have hEq : F i = fun x : Bohr G ↦ (AddCircle.toCircle (φ i (Bohr.ofBohr x)) : ℂ) := by
      funext x
      exact congrArg Subtype.val (htoCircle i (Bohr.ofBohr x)).symm
    rw [hEq]
    exact continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (Bohr.continuous_character (φ i)))
  have hopen : IsOpen (⋂ i : Fin d, F i ⁻¹' Metric.ball (1 : ℂ) ε) :=
    isOpen_iInter_of_finite fun i ↦ Metric.isOpen_ball.preimage (hF_cont i)
  have h0_mem : (0 : Bohr G) ∈ ⋂ i : Fin d, F i ⁻¹' Metric.ball (1 : ℂ) ε := by
    simp only [mem_iInter, mem_preimage, Metric.mem_ball, dist_eq_norm, F, map_zero, ofAdd_zero,
      map_one, Circle.coe_one, sub_self, norm_zero]
    exact fun _ ↦ hε
  refine mem_of_superset (hopen.mem_nhds h0_mem) fun x hx ↦ ?_
  refine ⟨Bohr.ofBohr x, hsub fun i ↦ ?_, Bohr.toBohr_ofBohr x⟩
  have hxi := mem_iInter.mp hx i
  simpa only [mem_preimage, Metric.mem_ball, dist_eq_norm, F] using hxi

/-- **Bohr neighborhood bridge for discrete abelian groups**: when `G` carries the discrete
topology, a subset `B ⊆ G` is a Bohr neighborhood of `0` if and only if `Bohr.toBohr '' B` is a
neighborhood of `0` in `Bohr G`. -/
theorem isBohrNeighborhoodOfZero_iff_mem_nhds_bohr [DiscreteTopology G] {B : Set G} :
    IsBohrNeighborhoodOfZero B ↔ Bohr.toBohr '' B ∈ 𝓝 (0 : Bohr G) := by
  refine ⟨IsBohrNeighborhoodOfZero.image_toBohr_mem_nhds, fun hnhds ↦ ?_⟩
  classical
  rw [Bohr.isInducing_evalChar.nhds_eq_comap, mem_comap] at hnhds
  rcases hnhds with ⟨U, hU, hpre⟩
  rw [map_zero, nhds_pi, mem_pi'] at hU
  rcases hU with ⟨I, t, ht, hpi⟩
  have hV : (⋂ φ ∈ I, t φ) ∈ 𝓝 (0 : UnitAddCircle) :=
    (biInter_finset_mem I).mpr fun φ _ ↦ ht φ
  let eC : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have heC1 : eC.symm 1 = 0 := by
    apply eC.injective
    rw [eC.apply_symm_apply]
    exact ((AddCircle.homeomorphCircle_apply one_ne_zero 0).trans AddCircle.toCircle_zero).symm
  have hV' : (⋂ φ ∈ I, t φ) ∈ 𝓝 (eC.symm 1) := heC1.symm ▸ hV
  have hW : eC.symm ⁻¹' (⋂ φ ∈ I, t φ) ∈ 𝓝 (1 : Circle) :=
    eC.symm.continuous.continuousAt.preimage_mem_nhds hV'
  have hInd : IsInducing (fun z : Circle ↦ (z : ℂ)) := IsInducing.subtypeVal
  have hnhds1 : 𝓝 (1 : Circle) = comap (fun z : Circle ↦ (z : ℂ)) (𝓝 (1 : ℂ)) :=
    hInd.nhds_eq_comap (1 : Circle)
  rw [hnhds1, mem_comap] at hW
  rcases hW with ⟨W', hW', hWsub⟩
  rcases Metric.mem_nhds_iff.mp hW' with ⟨ε, hε, hball⟩
  let d : ℕ := I.card
  let eFin : Fin d ≃ I := (Finset.equivFin I).symm
  let χ : Fin d → (Multiplicative G →ₜ* Circle) := fun i ↦
    Additive.toMul (addCharEquivCircleCharOfDiscrete G (eFin i).1)
  refine isBohrNeighborhoodOfZero_iff.mpr ⟨d, χ, ε, hε, fun g hg ↦ ?_⟩
  have hmem_toBohr : Bohr.toBohr g ∈ Bohr.toBohr '' B := by
    apply hpre
    apply hpi
    intro φ hφ
    let idx : Fin d := eFin.symm ⟨φ, hφ⟩
    have hidx : (eFin idx).1 = φ := congrArg Subtype.val (eFin.apply_symm_apply ⟨φ, hφ⟩)
    have hdist : dist (χ idx (Multiplicative.ofAdd g) : ℂ) (1 : ℂ) < ε := by
      rw [dist_eq_norm]
      exact hg idx
    have hz_mem : χ idx (Multiplicative.ofAdd g) ∈ eC.symm ⁻¹' (⋂ ψ ∈ I, t ψ) :=
      hWsub (hball (Metric.mem_ball.mpr hdist))
    have hχ_eq : χ idx (Multiplicative.ofAdd g) = eC (φ g) := by
      change Additive.toMul (addCharEquivCircleCharOfDiscrete G (eFin idx).1)
        (Multiplicative.ofAdd g) = AddCircle.homeomorphCircle one_ne_zero (φ g)
      rw [addCharEquivCircleCharOfDiscrete_apply, toAdd_ofAdd, hidx,
        AddCircle.homeomorphCircle_apply]
    rw [mem_preimage, hχ_eq, eC.symm_apply_apply] at hz_mem
    have hmemI := mem_iInter₂.mp hz_mem φ hφ
    simpa only [Bohr.evalChar_apply, Bohr.ofBohr_toBohr] using hmemI
  rcases hmem_toBohr with ⟨b, hb, hbg⟩
  exact Bohr.toBohr.injective hbg ▸ hb

/-- In any finite discrete abelian group `G`, `{0}` is a Bohr neighborhood of `0`. -/
theorem isBohrNeighborhoodOfZero_singleton_zero_of_finite [DiscreteTopology G] [Finite G] :
    IsBohrNeighborhoodOfZero ({0} : Set G) := by
  have _ : DiscreteTopology (Bohr G) := (Bohr.discreteTopology_iff_finite G).mpr inferInstance
  rw [isBohrNeighborhoodOfZero_iff_mem_nhds_bohr]
  have himg : Bohr.toBohr '' ({0} : Set G) = {(0 : Bohr G)} := by simp
  rw [himg]
  exact (isOpen_discrete _).mem_nhds rfl

end CharactersAndBohrSets

/-! ### Trigonometric Polynomials, Uniform Almost Periodicity, and Remark 1.1 -/

section TrigPolynomialsAndAlmostPeriodic

/-- The `ℂ`-subalgebra of `G → ℂ` generated by continuous circle-valued characters
`g ↦ (χ g : ℂ)`. -/
def trigPolynomialSubalgebra (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    Subalgebra ℂ (G → ℂ) :=
  Algebra.adjoin ℂ
    {ψ : G → ℂ | ∃ χ : Multiplicative G →ₜ* Circle,
      ψ = fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ)}

theorem trigPolynomialSubalgebra_def (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    trigPolynomialSubalgebra G =
      Algebra.adjoin ℂ
        {ψ : G → ℂ | ∃ χ : Multiplicative G →ₜ* Circle,
          ψ = fun g ↦ (χ (Multiplicative.ofAdd g) : ℂ)} := rfl

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Elements of `trigPolynomialSubalgebra G` are precisely finite `ℂ`-linear combinations of
continuous circle-valued characters on `G`. -/
theorem mem_trigPolynomialSubalgebra_iff {ψ : G → ℂ} :
    ψ ∈ trigPolynomialSubalgebra G ↔
      ∃ (d : ℕ) (c : Fin d → ℂ) (χ : Fin d → (Multiplicative G →ₜ* Circle)),
        ψ = fun g ↦ ∑ i, c i * (χ i (Multiplicative.ofAdd g) : ℂ) := by
  constructor
  · intro hψ
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hψ
    · rintro f ⟨χ, rfl⟩
      exact ⟨1, fun _ ↦ 1, fun _ ↦ χ, funext fun g ↦ by simp⟩
    · intro r
      refine ⟨1, fun _ ↦ r, fun _ ↦ 1, funext fun g ↦ ?_⟩
      simp
    · rintro f₁ f₂ - - ⟨d₁, c₁, χ₁, rfl⟩ ⟨d₂, c₂, χ₂, rfl⟩
      refine ⟨d₁ + d₂, Fin.addCases c₁ c₂, Fin.addCases χ₁ χ₂, funext fun g ↦ ?_⟩
      rw [Pi.add_apply, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
    · rintro f₁ f₂ - - ⟨d₁, c₁, χ₁, rfl⟩ ⟨d₂, c₂, χ₂, rfl⟩
      let e : Fin d₁ × Fin d₂ ≃ Fin (d₁ * d₂) := finProdFinEquiv
      refine ⟨d₁ * d₂, fun k ↦ c₁ (e.symm k).1 * c₂ (e.symm k).2,
        fun k ↦ χ₁ (e.symm k).1 * χ₂ (e.symm k).2, funext fun g ↦ ?_⟩
      rw [Pi.mul_apply, ← e.sum_comp]
      simp only [Equiv.symm_apply_apply, ContinuousMonoidHom.mul_apply, Circle.coe_mul]
      rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  · rintro ⟨d, c, χ, rfl⟩
    have hterm : ∀ i : Fin d,
        (fun g : G ↦ c i * (χ i (Multiplicative.ofAdd g) : ℂ)) ∈ trigPolynomialSubalgebra G :=
      fun i ↦ by
        have hχ : (fun g : G ↦ (χ i (Multiplicative.ofAdd g) : ℂ)) ∈ trigPolynomialSubalgebra G :=
          Algebra.subset_adjoin ⟨χ i, rfl⟩
        exact (trigPolynomialSubalgebra G).smul_mem hχ (c i)
    have hsum := (trigPolynomialSubalgebra G).sum_mem fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hEq : (fun g : G ↦ ∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ)) =
        ∑ i : Fin d, fun g : G ↦ c i * (χ i (Multiplicative.ofAdd g) : ℂ) := by
      funext g
      simp only [Finset.sum_apply]
    rwa [hEq]

/-- A function `ψ : G → ℂ` is a **trigonometric polynomial** if it belongs to
`trigPolynomialSubalgebra G`. -/
def IsTrigPolynomial (ψ : G → ℂ) : Prop :=
  ψ ∈ trigPolynomialSubalgebra G

theorem isTrigPolynomial_def (ψ : G → ℂ) :
    IsTrigPolynomial ψ ↔ ψ ∈ trigPolynomialSubalgebra G := Iff.rfl

@[simp, grind =]
theorem isTrigPolynomial_iff {ψ : G → ℂ} :
    IsTrigPolynomial ψ ↔ ψ ∈ trigPolynomialSubalgebra G := Iff.rfl

/-- Characterization of `IsTrigPolynomial` as a finite `ℂ`-linear combination of continuous
circle-valued characters. -/
theorem isTrigPolynomial_iff_exists_sum {ψ : G → ℂ} :
    IsTrigPolynomial ψ ↔
      ∃ (d : ℕ) (c : Fin d → ℂ) (χ : Fin d → (Multiplicative G →ₜ* Circle)),
        ψ = fun g ↦ ∑ i, c i * (χ i (Multiplicative.ofAdd g) : ℂ) :=
  isTrigPolynomial_iff.trans mem_trigPolynomialSubalgebra_iff

/-- Every continuous circle-valued character on `G` is a trigonometric polynomial. -/
theorem isTrigPolynomial_character (χ : Multiplicative G →ₜ* Circle) :
    IsTrigPolynomial (fun g : G ↦ (χ (Multiplicative.ofAdd g) : ℂ)) :=
  Algebra.subset_adjoin ⟨χ, rfl⟩

/-- Every constant function `G → ℂ` is a trigonometric polynomial. -/
theorem IsTrigPolynomial.const (z : ℂ) : IsTrigPolynomial (fun _ : G ↦ z) :=
  (trigPolynomialSubalgebra G).algebraMap_mem z

/-- The zero function on `G` is a trigonometric polynomial. -/
theorem IsTrigPolynomial.zero : IsTrigPolynomial (0 : G → ℂ) :=
  (trigPolynomialSubalgebra G).zero_mem

/-- The constant function `1` on `G` is a trigonometric polynomial. -/
theorem IsTrigPolynomial.one : IsTrigPolynomial (1 : G → ℂ) :=
  (trigPolynomialSubalgebra G).one_mem

/-- Trigonometric polynomials are closed under addition. -/
theorem IsTrigPolynomial.add {ψ₁ ψ₂ : G → ℂ}
    (h₁ : IsTrigPolynomial ψ₁) (h₂ : IsTrigPolynomial ψ₂) :
    IsTrigPolynomial (ψ₁ + ψ₂) :=
  (trigPolynomialSubalgebra G).add_mem h₁ h₂

/-- Trigonometric polynomials are closed under negation. -/
theorem IsTrigPolynomial.neg {ψ : G → ℂ} (h : IsTrigPolynomial ψ) :
    IsTrigPolynomial (-ψ) :=
  (trigPolynomialSubalgebra G).neg_mem h

/-- Trigonometric polynomials are closed under subtraction. -/
theorem IsTrigPolynomial.sub {ψ₁ ψ₂ : G → ℂ}
    (h₁ : IsTrigPolynomial ψ₁) (h₂ : IsTrigPolynomial ψ₂) :
    IsTrigPolynomial (ψ₁ - ψ₂) :=
  (trigPolynomialSubalgebra G).sub_mem h₁ h₂

/-- Trigonometric polynomials are closed under pointwise multiplication. -/
theorem IsTrigPolynomial.mul {ψ₁ ψ₂ : G → ℂ}
    (h₁ : IsTrigPolynomial ψ₁) (h₂ : IsTrigPolynomial ψ₂) :
    IsTrigPolynomial (ψ₁ * ψ₂) :=
  (trigPolynomialSubalgebra G).mul_mem h₁ h₂

/-- Trigonometric polynomials are closed under scalar multiplication by `ℂ`. -/
theorem IsTrigPolynomial.smul (c : ℂ) {ψ : G → ℂ} (h : IsTrigPolynomial ψ) :
    IsTrigPolynomial (c • ψ) :=
  (trigPolynomialSubalgebra G).smul_mem h c

/-- Trigonometric polynomials are closed under finite sums. -/
theorem IsTrigPolynomial.sum {ι : Type*} (s : Finset ι) {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, IsTrigPolynomial (f i)) :
    IsTrigPolynomial (∑ i ∈ s, f i) :=
  (trigPolynomialSubalgebra G).sum_mem hf

/-- A function `ψ : G → ℂ` is **uniformly almost periodic** if it can be uniformly approximated on
`G` to within every tolerance `ε > 0` by trigonometric polynomials. -/
def IsUniformlyAlmostPeriodic (ψ : G → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ p : G → ℂ, IsTrigPolynomial p ∧ ∀ g : G, ‖ψ g - p g‖ < ε

theorem isUniformlyAlmostPeriodic_def (ψ : G → ℂ) :
    IsUniformlyAlmostPeriodic ψ ↔
      ∀ ε : ℝ, 0 < ε → ∃ p : G → ℂ, IsTrigPolynomial p ∧ ∀ g : G, ‖ψ g - p g‖ < ε :=
  Iff.rfl

@[simp, grind =]
theorem isUniformlyAlmostPeriodic_iff {ψ : G → ℂ} :
    IsUniformlyAlmostPeriodic ψ ↔
      ∀ ε : ℝ, 0 < ε → ∃ p : G → ℂ, IsTrigPolynomial p ∧ ∀ g : G, ‖ψ g - p g‖ < ε :=
  Iff.rfl

/-- Every trigonometric polynomial is uniformly almost periodic. -/
theorem IsTrigPolynomial.isUniformlyAlmostPeriodic {ψ : G → ℂ} (hψ : IsTrigPolynomial ψ) :
    IsUniformlyAlmostPeriodic ψ :=
  fun ε hε ↦ ⟨ψ, hψ, fun g ↦ by simpa only [sub_self, norm_zero] using hε⟩

/-- Uniformly almost periodic functions are closed under addition. -/
theorem IsUniformlyAlmostPeriodic.add {ψ₁ ψ₂ : G → ℂ}
    (h₁ : IsUniformlyAlmostPeriodic ψ₁) (h₂ : IsUniformlyAlmostPeriodic ψ₂) :
    IsUniformlyAlmostPeriodic (ψ₁ + ψ₂) := by
  intro ε hε
  obtain ⟨p₁, hp₁, hb₁⟩ := h₁ (ε / 2) (half_pos hε)
  obtain ⟨p₂, hp₂, hb₂⟩ := h₂ (ε / 2) (half_pos hε)
  refine ⟨p₁ + p₂, hp₁.add hp₂, fun g ↦ ?_⟩
  have hEq : (ψ₁ + ψ₂) g - (p₁ + p₂) g = (ψ₁ g - p₁ g) + (ψ₂ g - p₂ g) := by
    simp only [Pi.add_apply]
    ring
  rw [hEq]
  exact (norm_add_le _ _).trans_lt (by linarith [hb₁ g, hb₂ g])

/-- Uniformly almost periodic functions are closed under scalar multiplication by `ℂ`. -/
theorem IsUniformlyAlmostPeriodic.smul (c : ℂ) {ψ : G → ℂ}
    (hψ : IsUniformlyAlmostPeriodic ψ) :
    IsUniformlyAlmostPeriodic (c • ψ) := by
  intro ε hε
  by_cases hc : c = 0
  · subst hc
    exact ⟨0, IsTrigPolynomial.zero, fun g ↦ by simpa using hε⟩
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    obtain ⟨p, hp, hb⟩ := hψ (ε / ‖c‖) (div_pos hε hc_pos)
    refine ⟨c • p, hp.smul c, fun g ↦ ?_⟩
    have hEq : (c • ψ) g - (c • p) g = c * (ψ g - p g) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
    rw [hEq, norm_mul]
    exact (mul_lt_mul_of_pos_left (hb g) hc_pos).trans_eq (mul_div_cancel₀ ε hc_pos.ne')

/-- **Quantitative Bohr-support bound**: if `ψ : G → ℝ` satisfies `0 < δ ≤ ψ 0` and is uniformly
within `δ / 3` of a trigonometric sum `∑ i, c i * χ i` with `∑ i, ‖c i‖ ≤ M` (`0 < M`), then
`bohrSet χ (δ / (3 * M))` is contained in `Function.support ψ`. -/
theorem bohrSet_subset_support_of_approx_trigSum {d : ℕ} {c : Fin d → ℂ}
    {χ : Fin d → (Multiplicative G →ₜ* Circle)} {ψ : G → ℝ} {δ M : ℝ}
    (hδ : 0 < δ) (hψ0 : δ ≤ ψ 0)
    (happrox : ∀ g : G,
      ‖(ψ g : ℂ) - ∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ)‖ ≤ δ / 3)
    (hM : 0 < M) (hc : ∑ i : Fin d, ‖c i‖ ≤ M) :
    bohrSet χ (δ / (3 * M)) ⊆ Function.support ψ := by
  let p : G → ℂ := fun g ↦ ∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ)
  have hp0 : p 0 = ∑ i : Fin d, c i := by
    simp only [p, ofAdd_zero, map_one, Circle.coe_one, mul_one]
  have hsum_pos : 0 < ∑ i : Fin d, ‖c i‖ := by
    have h1 : δ ≤ ‖(ψ 0 : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hψ0.trans (le_abs_self _)
    have h2 := norm_le_insert' (ψ 0 : ℂ) (p 0)
    have h3 : ‖p 0‖ ≤ ∑ i : Fin d, ‖c i‖ := by
      rw [hp0]
      exact norm_sum_le Finset.univ c
    linarith [happrox 0]
  have hex_pos : ∃ i₀ : Fin d, 0 < ‖c i₀‖ := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin d, ‖c i‖ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ le_antisymm (hall i) (norm_nonneg _)
    linarith
  rcases hex_pos with ⟨i₀, hi₀⟩
  intro g hg
  rw [Function.mem_support]
  have hp_diff : ‖p 0 - p g‖ < δ / 3 := by
    have hEq : p 0 - p g =
        ∑ i : Fin d, c i * (1 - (χ i (Multiplicative.ofAdd g) : ℂ)) := by
      simp only [p, hp0, ← Finset.sum_sub_distrib, mul_sub, mul_one]
    rw [hEq]
    have hlt_sum : ∑ i : Fin d, ‖c i * (1 - (χ i (Multiplicative.ofAdd g) : ℂ))‖ <
        ∑ i : Fin d, ‖c i‖ * (δ / (3 * M)) := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · rw [norm_mul, norm_sub_rev]
        exact mul_le_mul_of_nonneg_left (hg i).le (norm_nonneg _)
      · rw [norm_mul, norm_sub_rev]
        exact mul_lt_mul_of_pos_left (hg i₀) hi₀
    have hsum_le : ∑ i : Fin d, ‖c i‖ * (δ / (3 * M)) ≤ δ / 3 := by
      rw [← Finset.sum_mul]
      calc (∑ i : Fin d, ‖c i‖) * (δ / (3 * M))
          ≤ M * (δ / (3 * M)) :=
            mul_le_mul_of_nonneg_right hc (div_nonneg hδ.le (by positivity))
        _ = δ / 3 := by field_simp [hM.ne']
    exact (norm_sum_le _ _).trans_lt (hlt_sum.trans_le hsum_le)
  intro hψg
  have hnorm0 : ‖(ψ 0 : ℂ)‖ < δ := by
    have hsplit : (ψ 0 : ℂ) = ((ψ 0 : ℂ) - p 0) + (p 0 - p g) + (p g - (ψ g : ℂ)) := by
      rw [hψg, Complex.ofReal_zero]
      ring
    have hpg : ‖p g - (ψ g : ℂ)‖ ≤ δ / 3 := by
      rw [norm_sub_rev]
      exact happrox g
    calc ‖(ψ 0 : ℂ)‖
        = ‖((ψ 0 : ℂ) - p 0) + (p 0 - p g) + (p g - (ψ g : ℂ))‖ := congrArg norm hsplit
      _ ≤ ‖((ψ 0 : ℂ) - p 0) + (p 0 - p g)‖ + ‖p g - (ψ g : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖(ψ 0 : ℂ) - p 0‖ + ‖p 0 - p g‖ + ‖p g - (ψ g : ℂ)‖ := by
          linarith [norm_add_le ((ψ 0 : ℂ) - p 0) (p 0 - p g)]
      _ < δ / 3 + δ / 3 + δ / 3 := by linarith [happrox 0, hp_diff, hpg]
      _ = δ := by ring
  have hge : δ ≤ ‖(ψ 0 : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hψ0.trans (le_abs_self _)
  linarith

/-- If a uniformly almost periodic function `ψ : G → ℂ` satisfies `ψ 0 ≠ 0`, then
`Function.support ψ` is a Bohr neighborhood of `0` in `G`. -/
theorem IsUniformlyAlmostPeriodic.isBohrNeighborhoodOfZero_support {ψ : G → ℂ}
    (hψ : IsUniformlyAlmostPeriodic ψ) (h0 : ψ 0 ≠ 0) :
    IsBohrNeighborhoodOfZero (Function.support ψ) := by
  set δ : ℝ := ‖ψ 0‖
  have hδ : 0 < δ := norm_pos_iff.mpr h0
  obtain ⟨p, hp, happrox⟩ := hψ (δ / 3) (by positivity)
  obtain ⟨d, c, χ, rfl⟩ := isTrigPolynomial_iff_exists_sum.mp hp
  let M : ℝ := (∑ i : Fin d, ‖c i‖) + 1
  have hM : 0 < M := by
    have hnn : 0 ≤ ∑ i : Fin d, ‖c i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  have hr : 0 < δ / (3 * M) := div_pos hδ (by positivity)
  refine isBohrNeighborhoodOfZero_iff.mpr ⟨d, χ, δ / (3 * M), hr, fun g hg ↦ ?_⟩
  rw [Function.mem_support]
  have hp_diff :
      ‖(∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd 0) : ℂ)) -
        (∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ))‖ < δ / 3 := by
    have hEq :
        (∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd 0) : ℂ)) -
          (∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ)) =
        ∑ i : Fin d, c i * (1 - (χ i (Multiplicative.ofAdd g) : ℂ)) := by
      simp only [ofAdd_zero, map_one, Circle.coe_one, ← Finset.sum_sub_distrib, mul_sub]
    rw [hEq]
    calc ‖∑ i : Fin d, c i * (1 - (χ i (Multiplicative.ofAdd g) : ℂ))‖
        ≤ ∑ i : Fin d, ‖c i * (1 - (χ i (Multiplicative.ofAdd g) : ℂ))‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, ‖c i‖ * (δ / (3 * M)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_mul, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hg i).le (norm_nonneg _)
      _ = (∑ i : Fin d, ‖c i‖) * (δ / (3 * M)) := (Finset.sum_mul _ _ _).symm
      _ < M * (δ / (3 * M)) :=
          mul_lt_mul_of_pos_right (by linarith : ∑ i : Fin d, ‖c i‖ < M) hr
      _ = δ / 3 := by field_simp [hM.ne']
  intro hψg
  let p0 : ℂ := ∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd 0) : ℂ)
  let pg : ℂ := ∑ i : Fin d, c i * (χ i (Multiplicative.ofAdd g) : ℂ)
  have hsplit : ψ 0 = (ψ 0 - p0) + (p0 - pg) + (pg - ψ g) := by
    rw [hψg]
    ring
  have hpg : ‖pg - ψ g‖ < δ / 3 := by
    rw [norm_sub_rev]
    exact happrox g
  have hlt : δ < δ :=
    calc δ = ‖ψ 0‖ := rfl
      _ = ‖(ψ 0 - p0) + (p0 - pg) + (pg - ψ g)‖ := congrArg norm hsplit
      _ ≤ ‖(ψ 0 - p0) + (p0 - pg)‖ + ‖pg - ψ g‖ := norm_add_le _ _
      _ ≤ ‖ψ 0 - p0‖ + ‖p0 - pg‖ + ‖pg - ψ g‖ := by
          linarith [norm_add_le (ψ 0 - p0) (p0 - pg)]
      _ < δ / 3 + δ / 3 + δ / 3 := by linarith [happrox 0, hp_diff, hpg]
      _ = δ := by ring
  exact hlt.false

/-- If a trigonometric polynomial `ψ : G → ℂ` satisfies `ψ 0 ≠ 0`, then `Function.support ψ` is a
Bohr neighborhood of `0` in `G`. -/
theorem IsTrigPolynomial.isBohrNeighborhoodOfZero_support {ψ : G → ℂ}
    (hψ : IsTrigPolynomial ψ) (h0 : ψ 0 ≠ 0) :
    IsBohrNeighborhoodOfZero (Function.support ψ) :=
  hψ.isUniformlyAlmostPeriodic.isBohrNeighborhoodOfZero_support h0

/-- If a real-valued function `ψ : G → ℝ` is a trigonometric polynomial when viewed as `G → ℂ` and
satisfies `0 < ψ 0`, then `Function.support ψ` is a Bohr neighborhood of `0` in `G`. -/
theorem isBohrNeighborhoodOfZero_support_of_isTrigPolynomial {ψ : G → ℝ}
    (hψ : IsTrigPolynomial (fun g ↦ (ψ g : ℂ))) (h0 : 0 < ψ 0) :
    IsBohrNeighborhoodOfZero (Function.support ψ) := by
  have hsupp : Function.support (fun g : G ↦ (ψ g : ℂ)) = Function.support ψ := by
    ext g
    simp only [Function.mem_support, Complex.ofReal_ne_zero]
  rw [← hsupp]
  exact hψ.isBohrNeighborhoodOfZero_support (Complex.ofReal_ne_zero.mpr h0.ne')

/-- If a real-valued function `ψ : G → ℝ` is uniformly almost periodic when viewed as `G → ℂ` and
satisfies `0 < ψ 0`, then `Function.support ψ` is a Bohr neighborhood of `0` in `G`. -/
theorem isBohrNeighborhoodOfZero_support_of_isUniformlyAlmostPeriodic {ψ : G → ℝ}
    (hψ : IsUniformlyAlmostPeriodic (fun g ↦ (ψ g : ℂ))) (h0 : 0 < ψ 0) :
    IsBohrNeighborhoodOfZero (Function.support ψ) := by
  have hsupp : Function.support (fun g : G ↦ (ψ g : ℂ)) = Function.support ψ := by
    ext g
    simp only [Function.mem_support, Complex.ofReal_ne_zero]
  rw [← hsupp]
  exact hψ.isBohrNeighborhoodOfZero_support (Complex.ofReal_ne_zero.mpr h0.ne')

end TrigPolynomialsAndAlmostPeriodic

/-! ### Finite-Index Integer Scaling and Quantitative `ℤ` Bohr Scaling -/

section Scaling

/-- **Finite-index integer scaling of Bohr neighborhoods**: if `B` is a Bohr neighborhood of `0` in
a discrete abelian group `G` and `c • G` has finite index in `G`, then `c • B` is also a Bohr
neighborhood of `0` in `G`. -/
theorem isBohrNeighborhoodOfZero_zsmul_of_finiteIndex {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [DiscreteTopology G] {B : Set G} {c : ℤ}
    (hB : IsBohrNeighborhoodOfZero B)
    (hc : (zsmulAddGroupHom c : G →+ G).range.FiniteIndex) :
    IsBohrNeighborhoodOfZero ((c • ·) '' B) := by
  rw [isBohrNeighborhoodOfZero_iff_mem_nhds_bohr] at hB ⊢
  let R : AddSubgroup G := (zsmulAddGroupHom c : G →+ G).range
  have _ : R.FiniteIndex := hc
  have _ : Finite (G ⧸ R) := AddSubgroup.finite_quotient_of_finiteIndex
  have _ : DiscreteTopology (Bohr (G ⧸ R)) :=
    (Bohr.discreteTopology_iff_finite (G ⧸ R)).mpr inferInstance
  let f : G →+ R := (zsmulAddGroupHom c : G →+ G).rangeRestrict
  have hf_surj : Surjective f := (zsmulAddGroupHom c : G →+ G).rangeRestrict_surjective
  have hf_open : IsOpenMap (Bohr.map f) := Bohr.isOpenMap_map_of_surjective hf_surj
  have hmap_nhds : (Bohr.map f) '' (Bohr.toBohr '' B) ∈ 𝓝 (0 : Bohr R) := by
    simpa only [map_zero] using hf_open.image_mem_nhds hB
  let R' : AddSubgroup (Bohr G) := R.map (Bohr.toBohr (G := G) : G →+ Bohr G)
  let eSub : Bohr R ≃ₜ+ R' := Bohr.addSubgroupContinuousAddEquiv R
  have heSub_nhds : eSub '' ((Bohr.map f) '' (Bohr.toBohr '' B)) ∈ 𝓝 (0 : R') := by
    have h := eSub.toHomeomorph.isOpenMap.image_mem_nhds hmap_nhds
    have h0 : eSub.toHomeomorph 0 = (0 : R') := map_zero eSub
    have hcoe : (eSub.toHomeomorph : Bohr R → R') = eSub := rfl
    rwa [h0, hcoe] at h
  have hR'_open : IsOpen (R' : Set (Bohr G)) := by
    have hker : R' = (Bohr.map (QuotientAddGroup.mk' R) : Bohr G →+ Bohr (G ⧸ R)).ker := by
      have h1 := Bohr.map_ker_eq_map_toBohr (QuotientAddGroup.mk' R)
      rwa [QuotientAddGroup.ker_mk'] at h1
    have hpre : (R' : Set (Bohr G)) =
        (Bohr.map (QuotientAddGroup.mk' R)) ⁻¹' {(0 : Bohr (G ⧸ R))} := by
      ext x
      rw [SetLike.mem_coe, hker, AddMonoidHom.mem_ker]
      rfl
    rw [hpre]
    exact (isOpen_discrete _).preimage (Bohr.map (QuotientAddGroup.mk' R)).continuous
  have hval_nhds :
      (Subtype.val : R' → Bohr G) '' (eSub '' ((Bohr.map f) '' (Bohr.toBohr '' B))) ∈
        𝓝 (0 : Bohr G) :=
    hR'_open.isOpenMap_subtype_val.image_mem_nhds heSub_nhds
  refine mem_of_superset hval_nhds ?_
  rintro _ ⟨_, ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  refine ⟨c • b, ⟨b, hb, rfl⟩, ?_⟩
  rw [Bohr.map_toBohr, Bohr.addSubgroupContinuousAddEquiv_apply, Bohr.ofBohr_toBohr]
  rfl

/-- Explicit scaled Bohr radius `min ε (4 / |t|)` on `ℤ` depending only on `t` and `ε`. -/
def intBohrScaleRadius (t : ℤ) (ε : ℝ) : ℝ :=
  min ε (4 / (t.natAbs : ℝ))

theorem intBohrScaleRadius_def (t : ℤ) (ε : ℝ) :
    intBohrScaleRadius t ε = min ε (4 / (t.natAbs : ℝ)) := rfl

/-- When `t ≠ 0` and `0 < ε`, the scaled integer Bohr radius `intBohrScaleRadius t ε` is strictly
positive. -/
theorem intBohrScaleRadius_pos {t : ℤ} {ε : ℝ} (ht : t ≠ 0) (hε : 0 < ε) :
    0 < intBohrScaleRadius t ε := by
  have hk : (0 : ℝ) < (t.natAbs : ℝ) := Nat.cast_pos.mpr (Int.natAbs_pos.mpr ht)
  exact lt_min hε (div_pos (by norm_num) hk)

/-- The scaled integer Bohr radius `intBohrScaleRadius t ε` never exceeds `ε`. -/
theorem intBohrScaleRadius_le (t : ℤ) (ε : ℝ) :
    intBohrScaleRadius t ε ≤ ε :=
  min_le_left _ _

private lemma norm_circleExp_two_pi_div_ge_four_div {k : ℕ} {m : ℤ}
    (hk : 2 ≤ k) (hndvd : ¬ ((k : ℤ) ∣ m)) :
    4 / (k : ℝ) ≤ ‖(Circle.exp (2 * Real.pi * (m : ℝ) / (k : ℝ)) : ℂ) - 1‖ := by
  have hk_pos_int : (0 : ℤ) < (k : ℤ) := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let r : ℤ := m % (k : ℤ)
  let q : ℤ := m / (k : ℤ)
  have hm_eq : m = (k : ℤ) * q + r := (Int.mul_ediv_add_emod m (k : ℤ)).symm
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg m hk_pos_int.ne'
  have hr_lt : r < (k : ℤ) := Int.emod_lt_of_pos m hk_pos_int
  have hr_ne : r ≠ 0 := fun hr0 ↦ hndvd (Int.dvd_of_emod_eq_zero hr0)
  have hr_ge_one : 1 ≤ r := by omega
  let θ : ℝ := 2 * Real.pi * (r : ℝ) / (k : ℝ)
  have hexp_eq :
      Circle.exp (2 * Real.pi * (m : ℝ) / (k : ℝ)) = Circle.exp θ := by
    have hsplit :
        2 * Real.pi * (m : ℝ) / (k : ℝ) = (q : ℝ) * (2 * Real.pi) + θ := by
      have hm_cast : (m : ℝ) = (k : ℝ) * (q : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
      dsimp only [θ]
      rw [hm_cast]
      field_simp [hk_pos.ne']
    rw [hsplit, Circle.exp_add, Circle.exp_intCast_mul, Circle.exp_two_pi, one_zpow, one_mul]
  rw [hexp_eq, Circle.coe_exp, mul_comm (θ : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have hhalf : θ / 2 = Real.pi * (r : ℝ) / (k : ℝ) := by dsimp only [θ]; ring
  rw [hhalf]
  let s : ℤ := min r ((k : ℤ) - r)
  have hs_ge_one : 1 ≤ s := by
    simp only [s, le_min_iff]
    omega
  have hs_le_half : 2 * s ≤ (k : ℤ) := by
    by_cases h : r ≤ (k : ℤ) - r
    · have hs_eq : s = r := min_eq_left h
      omega
    · have hs_eq : s = (k : ℤ) - r := min_eq_right (le_of_not_ge h)
      omega
  have hs_sin_eq :
      Real.sin (Real.pi * (r : ℝ) / (k : ℝ)) = Real.sin (Real.pi * (s : ℝ) / (k : ℝ)) := by
    rcases min_cases r ((k : ℤ) - r) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [show s = r from hmin]
    · have hsub : Real.pi * (r : ℝ) / (k : ℝ) = Real.pi - Real.pi * (s : ℝ) / (k : ℝ) := by
        have hsr : (r : ℝ) = (k : ℝ) - (s : ℝ) := by
          have hi : r = (k : ℤ) - s := by omega
          exact_mod_cast hi
        rw [hsr]
        field_simp [hk_pos.ne']
      rw [hsub, Real.sin_pi_sub]
  have hθ_nonneg : 0 ≤ Real.pi * (s : ℝ) / (k : ℝ) := by
    have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ s)
    positivity
  have hθ_le : Real.pi * (s : ℝ) / (k : ℝ) ≤ Real.pi / 2 := by
    have h2s : 2 * (s : ℝ) ≤ (k : ℝ) := by exact_mod_cast hs_le_half
    rw [div_le_div_iff₀ hk_pos two_pos]
    nlinarith [Real.pi_pos]
  have hjordan := Real.mul_le_sin hθ_nonneg hθ_le
  have hlin : 2 / (k : ℝ) ≤ 2 / Real.pi * (Real.pi * (s : ℝ) / (k : ℝ)) := by
    have hsimp : 2 / Real.pi * (Real.pi * (s : ℝ) / (k : ℝ)) = 2 * (s : ℝ) / (k : ℝ) := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp]
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge_one
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  have hsin_ge : 2 / (k : ℝ) ≤ |Real.sin (Real.pi * (r : ℝ) / (k : ℝ))| := by
    rw [hs_sin_eq]
    exact (hlin.trans hjordan).trans (le_abs_self _)
  calc 4 / (k : ℝ) = 2 * (2 / (k : ℝ)) := by ring
    _ ≤ 2 * |Real.sin (Real.pi * (r : ℝ) / (k : ℝ))| :=
      mul_le_mul_of_nonneg_left hsin_ge zero_le_two

/-- **Quantitative Bohr scaling in `ℤ`**: for every nonzero `t : ℤ`, rank `d : ℕ`, characters
`χ : Fin d → (Multiplicative ℤ →ₜ* Circle)`, and radius `ε : ℝ`, there exist `d + 1` characters
`ψ : Fin (d + 1) → (Multiplicative ℤ →ₜ* Circle)` such that
`bohrSet ψ (intBohrScaleRadius t ε) ⊆ (t • ·) '' bohrSet χ ε`. -/
theorem exists_bohrSet_subset_zsmul_bohrSet_int
    {t : ℤ} (ht : t ≠ 0) {d : ℕ} (χ : Fin d → (Multiplicative ℤ →ₜ* Circle)) (ε : ℝ) :
    ∃ ψ : Fin (d + 1) → (Multiplicative ℤ →ₜ* Circle),
      bohrSet ψ (intBohrScaleRadius t ε) ⊆ (t • ·) '' bohrSet χ ε := by
  have ht_real : (t : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ht
  let mkIntChar : ℝ → (Multiplicative ℤ →ₜ* Circle) := fun α ↦
    { toFun := fun x ↦ Circle.exp (α * ((Multiplicative.toAdd x : ℤ) : ℝ))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change Circle.exp (α * ((Multiplicative.toAdd x + Multiplicative.toAdd y : ℤ) : ℝ)) = _
        rw [Int.cast_add, mul_add, Circle.exp_add]
      continuous_toFun :=
        (continuous_of_discreteTopology (f := fun n : ℤ ↦ Circle.exp (α * (n : ℝ)))).comp
          continuous_toAdd }
  have hmk : ∀ (α : ℝ) (n : ℤ),
      mkIntChar α (Multiplicative.ofAdd n) = Circle.exp (α * (n : ℝ)) := fun _ _ ↦ rfl
  let θ : Fin d → ℝ := fun i ↦ Complex.arg (χ i (Multiplicative.ofAdd 1) : ℂ)
  let ψ : Fin (d + 1) → (Multiplicative ℤ →ₜ* Circle) :=
    Fin.snoc (fun i ↦ mkIntChar (θ i / (t : ℝ)))
      (mkIntChar (2 * Real.pi / (t.natAbs : ℝ)))
  refine ⟨ψ, fun m hm ↦ ?_⟩
  have hdvd : t ∣ m := by
    by_cases hk1 : t.natAbs ≤ 1
    · have hk_pos : 0 < t.natAbs := Int.natAbs_pos.mpr ht
      have hk_eq : t.natAbs = 1 := by omega
      rcases Int.natAbs_eq_iff.mp hk_eq with rfl | rfl
      · exact one_dvd m
      · exact ⟨-m, by ring⟩
    · have hk2 : 2 ≤ t.natAbs := by omega
      by_contra hndvd
      have hndvd_abs : ¬ ((t.natAbs : ℤ) ∣ m) :=
        fun h ↦ hndvd (Int.natAbs_dvd.mp h)
      have hlast : ‖(ψ (Fin.last d) (Multiplicative.ofAdd m) : ℂ) - 1‖ <
          4 / (t.natAbs : ℝ) :=
        (hm (Fin.last d)).trans_le (min_le_right _ _)
      have hlast_eq : ψ (Fin.last d) (Multiplicative.ofAdd m) =
          Circle.exp (2 * Real.pi * (m : ℝ) / (t.natAbs : ℝ)) := by
        dsimp only [ψ]
        rw [Fin.snoc_last, hmk]
        congr 1
        ring
      rw [hlast_eq] at hlast
      linarith [norm_circleExp_two_pi_div_ge_four_div hk2 hndvd_abs]
  rcases hdvd with ⟨u, rfl⟩
  refine ⟨u, fun i ↦ ?_, by simp⟩
  have hcast : ψ i.castSucc (Multiplicative.ofAdd (t * u)) = χ i (Multiplicative.ofAdd u) := by
    have h1 : ψ i.castSucc (Multiplicative.ofAdd (t * u)) = Circle.exp ((u : ℝ) * θ i) := by
      dsimp only [ψ]
      rw [Fin.snoc_castSucc, hmk, Int.cast_mul]
      congr 1
      field_simp [ht_real]
    have h2 : χ i (Multiplicative.ofAdd u) = Circle.exp ((u : ℝ) * θ i) := by
      have hu1 : u • (1 : ℤ) = u := by simp
      have hu : Multiplicative.ofAdd u = Multiplicative.ofAdd (1 : ℤ) ^ u :=
        (congrArg Multiplicative.ofAdd hu1.symm).trans (ofAdd_zsmul u (1 : ℤ))
      rw [hu, map_zpow, ← Circle.exp_arg (χ i (Multiplicative.ofAdd 1)), ← Circle.exp_intCast_mul]
    exact h1.trans h2.symm
  rw [← hcast]
  exact (hm i.castSucc).trans_le (intBohrScaleRadius_le t ε)

end Scaling

/-! ### Generalized Difference Sets, Reordering Invariance, and Odd-Integer Sharpness -/

section GeneralizedDiffSets

variable {G : Type*} [AddCommGroup G]

/-- The strict generalized difference set
$\{\sum_{i=1}^d c_i a_i : a_1, \dots, a_d \in A \text{ mutually distinct}\}$ associated to
coefficients `c : Fin d → ℤ` and a subset `A : Set G`. -/
def strictGeneralizedDiffSet {d : ℕ} (c : Fin d → ℤ) (A : Set G) : Set G :=
  {x : G | ∃ a : Fin d → G, (∀ i, a i ∈ A) ∧ Injective a ∧ x = ∑ i, c i • a i}

theorem strictGeneralizedDiffSet_def {d : ℕ} (c : Fin d → ℤ) (A : Set G) :
    strictGeneralizedDiffSet c A =
      {x : G | ∃ a : Fin d → G, (∀ i, a i ∈ A) ∧ Injective a ∧ x = ∑ i, c i • a i} := rfl

@[simp, grind =]
theorem mem_strictGeneralizedDiffSet_iff {d : ℕ} {c : Fin d → ℤ} {A : Set G} {x : G} :
    x ∈ strictGeneralizedDiffSet c A ↔
      ∃ a : Fin d → G, (∀ i, a i ∈ A) ∧ Injective a ∧ x = ∑ i, c i • a i := Iff.rfl

/-- `strictGeneralizedDiffSet c` is monotone with respect to set inclusion. -/
theorem strictGeneralizedDiffSet_mono {d : ℕ} (c : Fin d → ℤ) {A B : Set G} (hAB : A ⊆ B) :
    strictGeneralizedDiffSet c A ⊆ strictGeneralizedDiffSet c B :=
  fun _ ⟨a, haA, hinj, hx⟩ ↦ ⟨a, fun i ↦ hAB (haA i), hinj, hx⟩

/-- The generalized difference set
$\vec{c} \cdot A = \{\sum_{i=1}^d c_i a_i : a_1, \dots, a_d \in A \text{ mutually distinct}\}
\cup \{0\}$. -/
def generalizedDiffSet {d : ℕ} (c : Fin d → ℤ) (A : Set G) : Set G :=
  strictGeneralizedDiffSet c A ∪ {0}

theorem generalizedDiffSet_def {d : ℕ} (c : Fin d → ℤ) (A : Set G) :
    generalizedDiffSet c A = strictGeneralizedDiffSet c A ∪ {0} := rfl

@[simp, grind =]
theorem mem_generalizedDiffSet_iff {d : ℕ} {c : Fin d → ℤ} {A : Set G} {x : G} :
    x ∈ generalizedDiffSet c A ↔ x ∈ strictGeneralizedDiffSet c A ∨ x = 0 := by
  simp only [generalizedDiffSet_def, mem_union, mem_singleton_iff]

/-- Every generalized difference set `generalizedDiffSet c A` contains `0`. -/
theorem zero_mem_generalizedDiffSet {d : ℕ} (c : Fin d → ℤ) (A : Set G) :
    (0 : G) ∈ generalizedDiffSet c A :=
  mem_generalizedDiffSet_iff.mpr (Or.inr rfl)

/-- Every strict generalized difference set is contained in `generalizedDiffSet c A`. -/
theorem strictGeneralizedDiffSet_subset_generalizedDiffSet {d : ℕ} (c : Fin d → ℤ) (A : Set G) :
    strictGeneralizedDiffSet c A ⊆ generalizedDiffSet c A :=
  subset_union_left

/-- `generalizedDiffSet c` is monotone with respect to set inclusion. -/
theorem generalizedDiffSet_mono {d : ℕ} (c : Fin d → ℤ) {A B : Set G} (hAB : A ⊆ B) :
    generalizedDiffSet c A ⊆ generalizedDiffSet c B :=
  union_subset_union_left {0} (strictGeneralizedDiffSet_mono c hAB)

/-- **Permutation invariance of `strictGeneralizedDiffSet`**: reordering the coefficient tuple `c`
by any permutation `σ : Equiv.Perm (Fin d)` leaves `strictGeneralizedDiffSet c A` unchanged. -/
theorem strictGeneralizedDiffSet_comp_equiv {d : ℕ} (c : Fin d → ℤ) (A : Set G)
    (σ : Equiv.Perm (Fin d)) :
    strictGeneralizedDiffSet (c ∘ σ) A = strictGeneralizedDiffSet c A := by
  have hsub : ∀ (c' : Fin d → ℤ) (τ : Equiv.Perm (Fin d)),
      strictGeneralizedDiffSet (c' ∘ τ) A ⊆ strictGeneralizedDiffSet c' A := by
    rintro c' τ x ⟨a, ha, hinj, rfl⟩
    refine ⟨a ∘ τ.symm, fun i ↦ ha (τ.symm i), hinj.comp τ.symm.injective, ?_⟩
    dsimp only [comp_apply]
    rw [← Equiv.sum_comp τ (fun j ↦ c' j • a (τ.symm j))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Equiv.symm_apply_apply]
  refine Subset.antisymm (hsub c σ) ?_
  have hc : (c ∘ σ) ∘ σ.symm = c := by
    funext i
    simp
  simpa only [hc] using hsub (c ∘ σ) σ.symm

/-- **Permutation invariance of `generalizedDiffSet`**: reordering the coefficient tuple `c` by any
permutation `σ : Equiv.Perm (Fin d)` leaves `generalizedDiffSet c A` unchanged. -/
theorem generalizedDiffSet_comp_equiv {d : ℕ} (c : Fin d → ℤ) (A : Set G)
    (σ : Equiv.Perm (Fin d)) :
    generalizedDiffSet (c ∘ σ) A = generalizedDiffSet c A := by
  rw [generalizedDiffSet_def, generalizedDiffSet_def, strictGeneralizedDiffSet_comp_equiv]

/-- For the set $A = \{n \in \mathbb{Z} : \mathrm{Odd}\, n\}$ of odd integers, the three-fold
alternating sumset $\{a_1 - a_2 + a_3 : a_1, a_2, a_3 \in A\}$ equals $A$. -/
theorem odd_threeFold_eq_odd :
    {a₁ - a₂ + a₃ | (a₁ ∈ ({n : ℤ | Odd n} : Set ℤ))
      (a₂ ∈ ({n : ℤ | Odd n} : Set ℤ)) (a₃ ∈ ({n : ℤ | Odd n} : Set ℤ))} =
      {n : ℤ | Odd n} := by
  ext x
  constructor
  · rintro ⟨a₁, ⟨k₁, rfl⟩, a₂, ⟨k₂, rfl⟩, a₃, ⟨k₃, rfl⟩, rfl⟩
    exact ⟨k₁ - k₂ + k₃, by ring⟩
  · intro hx
    exact ⟨x, hx, 1, odd_one, 1, odd_one, by ring⟩

/-- For the set $A = \{n \in \mathbb{Z} : \mathrm{Odd}\, n\}$ of odd integers, the three-fold
alternating sumset $\{a_1 - a_2 + a_3 : a_1, a_2, a_3 \in A\}$ does not contain a Bohr neighborhood
of `0` in `ℤ`. -/
theorem not_isBohrNeighborhoodOfZero_odd_threeFold :
    ¬ IsBohrNeighborhoodOfZero
      {a₁ - a₂ + a₃ | (a₁ ∈ ({n : ℤ | Odd n} : Set ℤ))
        (a₂ ∈ ({n : ℤ | Odd n} : Set ℤ)) (a₃ ∈ ({n : ℤ | Odd n} : Set ℤ))} := by
  rw [odd_threeFold_eq_odd]
  intro hB
  exact Int.not_odd_zero hB.zero_mem

private def finThreeTuple (x₀ x₁ x₂ : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂

private lemma finThreeTuple_forall_odd {x₀ x₁ x₂ : ℤ}
    (h₀ : Odd x₀) (h₁ : Odd x₁) (h₂ : Odd x₂) :
    ∀ i : Fin 3, Odd (finThreeTuple x₀ x₁ x₂ i)
  | ⟨0, _⟩ => h₀
  | ⟨1, _⟩ => h₁
  | ⟨2, _⟩ => h₂

private lemma finThreeTuple_injective {x₀ x₁ x₂ : ℤ}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Injective (finThreeTuple x₀ x₁ x₂)
  | ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | ⟨1, _⟩, ⟨1, _⟩, _ => rfl
  | ⟨2, _⟩, ⟨2, _⟩, _ => rfl
  | ⟨0, _⟩, ⟨1, _⟩, h => absurd h h01
  | ⟨0, _⟩, ⟨2, _⟩, h => absurd h h02
  | ⟨1, _⟩, ⟨0, _⟩, h => absurd h.symm h01
  | ⟨1, _⟩, ⟨2, _⟩, h => absurd h h12
  | ⟨2, _⟩, ⟨0, _⟩, h => absurd h.symm h02
  | ⟨2, _⟩, ⟨1, _⟩, h => absurd h.symm h12

/-- Even with mutually distinct summands, the strict three-fold alternating sumset of the odd
integers equals the set of odd integers. -/
theorem strictGeneralizedDiffSet_odd_threeFold_eq_odd :
    strictGeneralizedDiffSet ![1, -1, 1] ({n : ℤ | Odd n} : Set ℤ) = {n : ℤ | Odd n} := by
  have hc0 : (![1, -1, 1] : Fin 3 → ℤ) 0 = 1 := rfl
  have hc1 : (![1, -1, 1] : Fin 3 → ℤ) 1 = -1 := rfl
  have hc2 : (![1, -1, 1] : Fin 3 → ℤ) 2 = 1 := rfl
  ext x
  constructor
  · rintro ⟨a, ha, -, rfl⟩
    rcases ha 0 with ⟨k₀, hk₀⟩
    rcases ha 1 with ⟨k₁, hk₁⟩
    rcases ha 2 with ⟨k₂, hk₂⟩
    rw [Fin.sum_univ_three, hc0, hc1, hc2, one_zsmul, neg_one_zsmul, one_zsmul, hk₀, hk₁, hk₂]
    exact ⟨k₀ - k₁ + k₂, by ring⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : 0 ≤ k
    · refine ⟨finThreeTuple (2 * k + 3) (-1) (-3),
        finThreeTuple_forall_odd ⟨k + 1, by ring⟩ ⟨-1, by ring⟩ ⟨-2, by ring⟩,
        finThreeTuple_injective (by omega) (by omega) (by omega), ?_⟩
      rw [Fin.sum_univ_three, hc0, hc1, hc2]
      change 2 * k + 1 = (1 : ℤ) • (2 * k + 3) + (-1 : ℤ) • (-1 : ℤ) + (1 : ℤ) • (-3 : ℤ)
      rw [one_zsmul, neg_one_zsmul, one_zsmul]
      ring
    · refine ⟨finThreeTuple (2 * k - 1) 1 3,
        finThreeTuple_forall_odd ⟨k - 1, by ring⟩ odd_one ⟨1, by ring⟩,
        finThreeTuple_injective (by omega) (by omega) (by omega), ?_⟩
      rw [Fin.sum_univ_three, hc0, hc1, hc2]
      change 2 * k + 1 = (1 : ℤ) • (2 * k - 1) + (-1 : ℤ) • (1 : ℤ) + (1 : ℤ) • (3 : ℤ)
      rw [one_zsmul, neg_one_zsmul, one_zsmul]
      ring

/-- The strict three-fold alternating sumset of the odd integers is not a Bohr neighborhood of `0`
in `ℤ`. -/
theorem not_isBohrNeighborhoodOfZero_strictGeneralizedDiffSet_odd :
    ¬ IsBohrNeighborhoodOfZero
      (strictGeneralizedDiffSet ![1, -1, 1] ({n : ℤ | Odd n} : Set ℤ)) := by
  rw [strictGeneralizedDiffSet_odd_threeFold_eq_odd]
  intro hB
  exact Int.not_odd_zero hB.zero_mem

/-- Even with `0` adjoined, the three-fold alternating generalized difference set of the odd
integers equals `insert 0 {n : ℤ | Odd n}`. -/
theorem generalizedDiffSet_odd_threeFold_eq_insert_zero :
    generalizedDiffSet ![1, -1, 1] ({n : ℤ | Odd n} : Set ℤ) =
      insert 0 {n : ℤ | Odd n} := by
  rw [generalizedDiffSet_def, strictGeneralizedDiffSet_odd_threeFold_eq_odd, Set.union_singleton]

/-- The full three-fold alternating generalized difference set of the odd integers is not a Bohr
neighborhood of `0` in `ℤ`. -/
theorem not_isBohrNeighborhoodOfZero_generalizedDiffSet_odd :
    ¬ IsBohrNeighborhoodOfZero
      (generalizedDiffSet ![1, -1, 1] ({n : ℤ | Odd n} : Set ℤ)) := by
  rw [generalizedDiffSet_odd_threeFold_eq_insert_zero]
  intro hbohr
  rcases isBohrNeighborhoodOfZero_iff.mp hbohr with ⟨d, χ, ε, hε, hsub⟩
  have hB_eq : bohrSet χ (ε / 2) = ({0} : Set ℤ) := by
    ext n
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hn
      by_contra hn0
      have h2n_mem : 2 * n ∈ bohrSet χ ε := by
        intro i
        set z : ℂ := (χ i (Multiplicative.ofAdd n) : ℂ)
        have hmul : (χ i (Multiplicative.ofAdd (2 * n)) : ℂ) = z ^ 2 := by
          dsimp only [z]
          rw [two_mul, ofAdd_add, map_mul, Circle.coe_mul, sq]
        have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
        have hzp1 : ‖z + 1‖ ≤ 2 := by
          calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le z 1
            _ = 2 := by rw [hz_norm, norm_one]; norm_num
        have hzm1 : ‖z - 1‖ < ε / 2 := hn i
        calc ‖(χ i (Multiplicative.ofAdd (2 * n)) : ℂ) - 1‖
            = ‖z ^ 2 - 1‖ := by rw [hmul]
          _ = ‖(z + 1) * (z - 1)‖ := by congr 1; ring
          _ = ‖z + 1‖ * ‖z - 1‖ := norm_mul _ _
          _ ≤ 2 * ‖z - 1‖ := mul_le_mul_of_nonneg_right hzp1 (norm_nonneg _)
          _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hzm1 two_pos
          _ = ε := by ring
      have h2n_ins : 2 * n ∈ insert 0 {k : ℤ | Odd k} := hsub h2n_mem
      have h2n_ne : 2 * n ≠ 0 := mul_ne_zero (by norm_num) hn0
      have h2n_odd : Odd (2 * n) := by
        rcases h2n_ins with h0 | hodd
        · exact absurd h0 h2n_ne
        · exact hodd
      exact (Int.not_odd_iff_even.mpr ⟨n, by ring⟩) h2n_odd
    · rintro rfl
      exact zero_mem_bohrSet χ (half_pos hε)
  have h0_bohr : IsBohrNeighborhoodOfZero ({0} : Set ℤ) :=
    isBohrNeighborhoodOfZero_iff.mpr ⟨d, χ, ε / 2, half_pos hε, hB_eq.subset⟩
  have hnhds0 : ({(0 : Bohr ℤ)} : Set (Bohr ℤ)) ∈ 𝓝 (0 : Bohr ℤ) := by
    have h := isBohrNeighborhoodOfZero_iff_mem_nhds_bohr.mp h0_bohr
    rw [Set.image_singleton, map_zero] at h
    exact h
  have hopen : ∀ x : Bohr ℤ, IsOpen ({x} : Set (Bohr ℤ)) := by
    intro x
    refine isOpen_iff_mem_nhds.mpr fun y hy ↦ ?_
    rw [Set.mem_singleton_iff.mp hy]
    have hpre : (fun z : Bohr ℤ ↦ z - x) ⁻¹' {(0 : Bohr ℤ)} = {x} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, sub_eq_zero]
    have hnhds_x : {(0 : Bohr ℤ)} ∈ 𝓝 ((fun z : Bohr ℤ ↦ z - x) x) := by
      dsimp only
      rw [sub_self]
      exact hnhds0
    rw [← hpre]
    exact (continuous_sub_right x).continuousAt.preimage_mem_nhds hnhds_x
  have hdisc : DiscreteTopology (Bohr ℤ) := discreteTopology_iff_isOpen_singleton.mpr hopen
  exact Bohr.not_discreteTopology_bohr_int hdisc

end GeneralizedDiffSets

end Papers.arxiv_2108_01302

end
