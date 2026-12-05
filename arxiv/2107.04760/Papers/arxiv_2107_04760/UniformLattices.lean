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

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.ModularCharacter

import PaperLib.GroupTheory.ArithmeticLattice.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Card

/-!
# Uniform Lattices, Strict Fundamental Domains, and Siegel's Subset Lemma

Let $G$ be a locally compact group and $\Gamma \le G$ a countable uniform lattice (that is, a
countable discrete cocompact subgroup). Proved under standard Lean axioms, this module develops
the strict Borel fundamental domain and covolume infrastructure for uniform lattices in $G$ and in
direct products $G \times H$ equipped with the product $\sigma$-algebra:

1. **Strict left and right fundamental domains**: predicates `IsLeftFundamentalDomain` and
   `IsRightFundamentalDomain` requiring measurability, compact closure, global coset covering, and
   strict pairwise disjointness of right/left translates of $F^{-1}$, together with inversion
   duality (`isRightFundamentalDomain_inv_iff`, `isLeftFundamentalDomain_inv_iff`) and
   unique-decomposition characterizations.
2. **Lattice-point counting in fundamental-domain tiles**: for any strict left fundamental domain
   $F$ of $\Gamma$ and any $\gamma \in \Gamma$, each of $\Gamma \cap F^{-1}\gamma$,
   $\Gamma \gamma^{-1} \cap F^{-1}$, and $\Gamma \cap F$ has cardinality $1$
   (`IsLeftFundamentalDomain.card_inter_inv_mul_eq_one`), and finite unions over
   $s \subseteq \Gamma$ contain $|s|$ lattice points
   (`IsLeftFundamentalDomain.ncard_inter_biUnion_inv_mul`).
3. **Covolume and Haar measure bridges**: every strict left fundamental domain is a
   measure-theoretic fundamental domain (`IsLeftFundamentalDomain.isFundamentalDomain`) of positive
   finite Haar measure equal to $\mathrm{covol}(\Gamma)$, and on unimodular groups every strict
   right fundamental domain likewise has Haar measure equal to $\mathrm{covol}(\Gamma)$
   (`IsRightFundamentalDomain.measure_eq_covolume`).
4. **Feldman–Greenleaf Borel transversals and ambient unimodularity**: existence of strict left and
   right Borel fundamental domains without second-countability (`exists_isLeftFundamentalDomain`,
   `exists_isRightFundamentalDomain`), ambient unimodularity of groups admitting a countable uniform
   lattice (`modularCharacter_eq_one_of_isUniformLattice`,
   `isMulRightInvariant_of_isUniformLattice`, `isInvInvariant_of_isUniformLattice`), and product
   $\sigma$-algebra counterparts (`exists_isLeftFundamentalDomain_prod`,
   `exists_isRightFundamentalDomain_prod`).
5. **Siegel's subset fundamental domain lemma**: every measurable relatively compact subset
   $U \subseteq G$ (or $U \subseteq G \times H$ in the product $\sigma$-algebra) satisfying
   $\Gamma U = G$ contains a strict left fundamental domain
   (`exists_isLeftFundamentalDomain_subset`, `exists_isLeftFundamentalDomain_subset_prod`).

## Main declarations

* `IsLeftFundamentalDomain`, `IsRightFundamentalDomain`, `isLeftFundamentalDomain_def`,
  `isLeftFundamentalDomain_iff`, `isRightFundamentalDomain_def`, `isRightFundamentalDomain_iff`,
  `isRightFundamentalDomain_inv_iff`, `isLeftFundamentalDomain_inv_iff`.
* `IsLeftFundamentalDomain.pairwise_disjoint_inv_mul`,
  `IsLeftFundamentalDomain.pairwise_disjoint_smul`,
  `IsLeftFundamentalDomain.existsUnique_mem_smul`,
  `IsLeftFundamentalDomain.existsUnique_smul_mem`,
  `IsLeftFundamentalDomain.existsUnique_mem_inv_mul`.
* `IsLeftFundamentalDomain.ncard_inter_eq_one`, `IsLeftFundamentalDomain.encard_inter_eq_one`,
  `IsLeftFundamentalDomain.ncard_mul_inv_inter_inv_eq_one`,
  `IsLeftFundamentalDomain.encard_mul_inv_inter_inv_eq_one`,
  `IsLeftFundamentalDomain.ncard_inter_inv_mul_eq_one`,
  `IsLeftFundamentalDomain.encard_inter_inv_mul_eq_one`,
  `IsLeftFundamentalDomain.card_inter_inv_mul_eq_one`,
  `IsLeftFundamentalDomain.ncard_inter_biUnion_inv_mul`,
  `IsLeftFundamentalDomain.finite_inter_inv_mul`.
* `IsLeftFundamentalDomain.isFundamentalDomain`, `IsLeftFundamentalDomain.measure_eq_covolume`,
  `IsLeftFundamentalDomain.measure_pos`, `IsLeftFundamentalDomain.measure_lt_top`,
  `IsLeftFundamentalDomain.covolume_pos`, `IsLeftFundamentalDomain.covolume_lt_top`,
  `sigmaCompactSpace_of_countable_isCocompact`, `measure_mul_singleton`,
  `measure_inv_eq_self_of_isCompact_closure`, `IsLeftFundamentalDomain.measure_inv_mul_singleton`,
  `IsRightFundamentalDomain.measure_eq_covolume`.
* `exists_isLeftFundamentalDomain`, `exists_isRightFundamentalDomain`,
  `modularCharacter_eq_one_of_isUniformLattice`, `isMulRightInvariant_of_isUniformLattice`,
  `isInvInvariant_of_isUniformLattice`.
* `instMeasurableMulProd`, `instMeasurableInvProd`, `instIsInvInvariantMeasureProd`,
  `measurableConstSMul_prod`, `smulInvariantMeasure_prod`,
  `sigmaCompactSpace_left_of_countable_isCocompact_prod`,
  `sigmaCompactSpace_right_of_countable_isCocompact_prod`,
  `sigmaFinite_left_of_countable_isCocompact_prod`,
  `sigmaFinite_right_of_countable_isCocompact_prod`,
  `isInvInvariant_of_isMulRightInvariant_of_sigmaFinite`,
  `measure_prod_mul_singleton`, `measure_prod_inv`, `measure_prod_inv_mul_singleton`,
  `IsLeftFundamentalDomain.measure_prod_inv_mul_eq_covolume`,
  `IsRightFundamentalDomain.measure_prod_eq_covolume`,
  `exists_isLeftFundamentalDomain_prod`, `exists_isRightFundamentalDomain_prod`.
* `IsLeftFundamentalDomain.exists_subset`, `exists_isLeftFundamentalDomain_subset`,
  `exists_isLeftFundamentalDomain_subset_prod`.

## Source correspondence

* `main.tex` (Section 6, lines 1010–1028 and
  1075–1089):
  - Lines 1013–1016 (uniform lattices, unimodularity `[DE, Thm. 9.1.6]`, and Feldman–Greenleaf
    existence `[fg68, Thm. 1 & Rem. 6]`): `IsLeftFundamentalDomain`, `IsRightFundamentalDomain`,
    `exists_isLeftFundamentalDomain`, `exists_isRightFundamentalDomain`,
    `exists_isLeftFundamentalDomain_prod`, `modularCharacter_eq_one_of_isUniformLattice`,
    `isMulRightInvariant_of_isUniformLattice`.
  - `\label{eqn:FD}` (lines 1018–1020): `IsLeftFundamentalDomain.ncard_inter_inv_mul_eq_one`,
    `IsLeftFundamentalDomain.ncard_mul_inv_inter_inv_eq_one`,
    `IsLeftFundamentalDomain.ncard_inter_eq_one`,
    `IsLeftFundamentalDomain.card_inter_inv_mul_eq_one`.
  - Lines 1026–1028 (covolume via left and right fundamental domains):
    `IsLeftFundamentalDomain.measure_eq_covolume`, `IsRightFundamentalDomain.measure_eq_covolume`.
  - `\label{prop:exfd}` (lines 1077–1088, Siegel's subset fundamental domain lemma):
    `IsLeftFundamentalDomain.exists_subset`, `exists_isLeftFundamentalDomain_subset`,
    `exists_isLeftFundamentalDomain_subset_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_04760

open Filter MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal NNReal Pointwise Topology

/-! ### Componentwise measurable group operations on binary products -/

section ProdMeasurable

/-- Componentwise left and right multiplication on `G × H` are measurable in the product
$\sigma$-algebra whenever left and right multiplication are measurable on `G` and on `H`. -/
scoped instance instMeasurableMulProd {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    [Mul G] [Mul H] [MeasurableMul G] [MeasurableMul H] : MeasurableMul (G × H) where
  measurable_const_mul p := (measurable_fst.const_mul p.1).prodMk (measurable_snd.const_mul p.2)
  measurable_mul_const p := (measurable_fst.mul_const p.1).prodMk (measurable_snd.mul_const p.2)

/-- Componentwise inversion on `G × H` is measurable in the product $\sigma$-algebra whenever
inversion is measurable on `G` and on `H`. -/
scoped instance instMeasurableInvProd {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    [Inv G] [Inv H] [MeasurableInv G] [MeasurableInv H] : MeasurableInv (G × H) where
  measurable_inv := measurable_fst.inv.prodMk measurable_snd.inv

end ProdMeasurable

/-! ### Strict left and right fundamental domains -/

section Defs

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- A subset `F ⊆ G` is a strict *left fundamental domain* for a subgroup `Γ ≤ G` if `F` is
measurable, `closure F` is compact, `(Γ : Set G) * F = Set.univ`, and distinct right `Γ`-translates
of `F⁻¹` are disjoint. -/
def IsLeftFundamentalDomain (Γ : Subgroup G) (F : Set G) : Prop :=
  MeasurableSet F ∧ IsCompact (closure F) ∧ (Γ : Set G) * F = Set.univ ∧
    ∀ ⦃γ₁ γ₂ : Γ⦄, ((F⁻¹ * {(γ₁ : G)}) ∩ (F⁻¹ * {(γ₂ : G)})).Nonempty → γ₁ = γ₂

/-- A subset `F ⊆ G` is a strict *right fundamental domain* for a subgroup `Γ ≤ G` if `F` is
measurable, `closure F` is compact, `F * (Γ : Set G) = Set.univ`, and distinct left `Γ`-translates
of `F⁻¹` are disjoint. -/
def IsRightFundamentalDomain (Γ : Subgroup G) (F : Set G) : Prop :=
  MeasurableSet F ∧ IsCompact (closure F) ∧ F * (Γ : Set G) = Set.univ ∧
    ∀ ⦃γ₁ γ₂ : Γ⦄, (({(γ₁ : G)} * F⁻¹) ∩ ({(γ₂ : G)} * F⁻¹)).Nonempty → γ₁ = γ₂

/-- Propositional unfolding of `IsLeftFundamentalDomain`. -/
theorem isLeftFundamentalDomain_def (Γ : Subgroup G) (F : Set G) :
    IsLeftFundamentalDomain Γ F =
      (MeasurableSet F ∧ IsCompact (closure F) ∧ (Γ : Set G) * F = Set.univ ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄, ((F⁻¹ * {(γ₁ : G)}) ∩ (F⁻¹ * {(γ₂ : G)})).Nonempty → γ₁ = γ₂) :=
  propext Iff.rfl

@[simp, grind =]
theorem isLeftFundamentalDomain_iff (Γ : Subgroup G) (F : Set G) :
    IsLeftFundamentalDomain Γ F ↔
      MeasurableSet F ∧ IsCompact (closure F) ∧ (Γ : Set G) * F = Set.univ ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄, ((F⁻¹ * {(γ₁ : G)}) ∩ (F⁻¹ * {(γ₂ : G)})).Nonempty → γ₁ = γ₂ :=
  Iff.rfl

/-- Propositional unfolding of `IsRightFundamentalDomain`. -/
theorem isRightFundamentalDomain_def (Γ : Subgroup G) (F : Set G) :
    IsRightFundamentalDomain Γ F =
      (MeasurableSet F ∧ IsCompact (closure F) ∧ F * (Γ : Set G) = Set.univ ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄, (({(γ₁ : G)} * F⁻¹) ∩ ({(γ₂ : G)} * F⁻¹)).Nonempty → γ₁ = γ₂) :=
  propext Iff.rfl

@[simp, grind =]
theorem isRightFundamentalDomain_iff (Γ : Subgroup G) (F : Set G) :
    IsRightFundamentalDomain Γ F ↔
      MeasurableSet F ∧ IsCompact (closure F) ∧ F * (Γ : Set G) = Set.univ ∧
        ∀ ⦃γ₁ γ₂ : Γ⦄, (({(γ₁ : G)} * F⁻¹) ∩ ({(γ₂ : G)} * F⁻¹)).Nonempty → γ₁ = γ₂ :=
  Iff.rfl

namespace IsLeftFundamentalDomain

variable {Γ : Subgroup G} {F : Set G}

/-- A strict left fundamental domain is measurable. -/
theorem measurableSet (hF : IsLeftFundamentalDomain Γ F) : MeasurableSet F := hF.1

/-- A strict left fundamental domain is relatively compact (`IsCompact (closure F)`). -/
theorem isCompact_closure (hF : IsLeftFundamentalDomain Γ F) : IsCompact (closure F) := hF.2.1

/-- Left translates of a strict left fundamental domain by `Γ` cover `G`. -/
theorem coe_mul_eq_univ (hF : IsLeftFundamentalDomain Γ F) : (Γ : Set G) * F = Set.univ :=
  hF.2.2.1

/-- Overlapping right `Γ`-translates of `F⁻¹` have equal subgroup elements. -/
theorem eq_of_inv_mul_inter_nonempty (hF : IsLeftFundamentalDomain Γ F) {γ₁ γ₂ : Γ}
    (h : ((F⁻¹ * {(γ₁ : G)}) ∩ (F⁻¹ * {(γ₂ : G)})).Nonempty) : γ₁ = γ₂ :=
  hF.2.2.2 h

/-- Right `Γ`-translates `F⁻¹ * {γ}` of the inverse of a strict left fundamental domain are
pairwise disjoint. -/
theorem pairwise_disjoint_inv_mul (hF : IsLeftFundamentalDomain Γ F) :
    Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint (F⁻¹ * {(γ₁ : G)}) (F⁻¹ * {(γ₂ : G)}) :=
  fun _ _ hne ↦ Set.disjoint_iff_inter_eq_empty.mpr <|
    Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (hF.eq_of_inv_mul_inter_nonempty h)

/-- Left `Γ`-translates `(γ : G) • F` of a strict left fundamental domain are pairwise disjoint. -/
theorem pairwise_disjoint_smul (hF : IsLeftFundamentalDomain Γ F) :
    Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint ((γ₁ : G) • F) ((γ₂ : G) • F) := by
  intro γ₁ γ₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rcases hx₁ with ⟨f₁, hf₁, rfl⟩
  rcases hx₂ with ⟨f₂, hf₂, hxeq⟩
  change (γ₂ : G) * f₂ = (γ₁ : G) * f₁ at hxeq
  have hmem : ((γ₁ : G) * f₁)⁻¹ ∈
      (F⁻¹ * {((γ₁⁻¹ : Γ) : G)}) ∩ (F⁻¹ * {((γ₂⁻¹ : Γ) : G)}) := by
    refine ⟨⟨f₁⁻¹, Set.inv_mem_inv.mpr hf₁, (γ₁⁻¹ : G), rfl, by group⟩, ?_⟩
    rw [← hxeq]
    exact ⟨f₂⁻¹, Set.inv_mem_inv.mpr hf₂, (γ₂⁻¹ : G), rfl, by group⟩
  exact inv_injective (hF.eq_of_inv_mul_inter_nonempty ⟨_, hmem⟩)

/-- Every element `x : G` belongs to `(γ : G) • F` for a unique `γ : Γ`. -/
theorem existsUnique_mem_smul (hF : IsLeftFundamentalDomain Γ F) (x : G) :
    ∃! γ : Γ, x ∈ (γ : G) • F := by
  obtain ⟨g, hg, f, hf, rfl⟩ := Set.mem_mul.mp (hF.coe_mul_eq_univ ▸ Set.mem_univ x)
  refine ⟨⟨g, hg⟩, ⟨f, hf, rfl⟩, fun γ hγ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hF.pairwise_disjoint_smul hne) hγ ⟨f, hf, rfl⟩

/-- Every element `x : G` translates into `F` under `γ • x` for a unique `γ : Γ`. -/
theorem existsUnique_mul_mem_right (hF : IsLeftFundamentalDomain Γ F) (x : G) :
    ∃! γ : Γ, γ • x ∈ F := by
  obtain ⟨γ₀, hγ₀, huniq⟩ := hF.existsUnique_mem_smul x
  refine ⟨γ₀⁻¹, ?_, fun γ hγ ↦ ?_⟩
  · change (γ₀⁻¹ : G) • x ∈ F
    rwa [← Set.mem_smul_set_iff_inv_smul_mem]
  · have hmem : x ∈ ((γ⁻¹ : Γ) : G) • F := by
      rw [Set.mem_smul_set_iff_inv_smul_mem, Subgroup.coe_inv, inv_inv]
      exact hγ
    exact inv_injective (by simpa using huniq γ⁻¹ hmem)

/-- Every element `x : G` belongs to `F⁻¹ * {(γ : G)}` for a unique `γ : Γ`. -/
theorem existsUnique_mem_inv_mul (hF : IsLeftFundamentalDomain Γ F) (x : G) :
    ∃! γ : Γ, x ∈ F⁻¹ * {(γ : G)} := by
  obtain ⟨γ₀, ⟨f, hf, hfeq⟩, -⟩ := hF.existsUnique_mem_smul x⁻¹
  change (γ₀ : G) * f = x⁻¹ at hfeq
  have hxmem : x ∈ F⁻¹ * {((γ₀⁻¹ : Γ) : G)} :=
    ⟨f⁻¹, Set.inv_mem_inv.mpr hf, (γ₀⁻¹ : G), rfl, by
      calc f⁻¹ * (γ₀⁻¹ : G) = ((γ₀ : G) * f)⁻¹ := by group
        _ = x := by rw [hfeq, inv_inv]⟩
  exact ⟨γ₀⁻¹, hxmem, fun γ hγ ↦ hF.eq_of_inv_mul_inter_nonempty ⟨x, hγ, hxmem⟩⟩

end IsLeftFundamentalDomain

namespace IsRightFundamentalDomain

variable {Γ : Subgroup G} {F : Set G}

/-- A strict right fundamental domain is measurable. -/
theorem measurableSet (hF : IsRightFundamentalDomain Γ F) : MeasurableSet F := hF.1

/-- A strict right fundamental domain is relatively compact (`IsCompact (closure F)`). -/
theorem isCompact_closure (hF : IsRightFundamentalDomain Γ F) : IsCompact (closure F) := hF.2.1

/-- Right translates of a strict right fundamental domain by `Γ` cover `G`. -/
theorem mul_coe_eq_univ (hF : IsRightFundamentalDomain Γ F) : F * (Γ : Set G) = Set.univ :=
  hF.2.2.1

/-- Overlapping left `Γ`-translates of `F⁻¹` have equal subgroup elements. -/
theorem eq_of_mul_inv_inter_nonempty (hF : IsRightFundamentalDomain Γ F) {γ₁ γ₂ : Γ}
    (h : (({(γ₁ : G)} * F⁻¹) ∩ ({(γ₂ : G)} * F⁻¹)).Nonempty) : γ₁ = γ₂ :=
  hF.2.2.2 h

/-- Left `Γ`-translates `{γ} * F⁻¹` of the inverse of a strict right fundamental domain are
pairwise disjoint. -/
theorem pairwise_disjoint_mul_inv (hF : IsRightFundamentalDomain Γ F) :
    Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint ({(γ₁ : G)} * F⁻¹) ({(γ₂ : G)} * F⁻¹) :=
  fun _ _ hne ↦ Set.disjoint_iff_inter_eq_empty.mpr <|
    Set.not_nonempty_iff_eq_empty.mp fun h ↦ hne (hF.eq_of_mul_inv_inter_nonempty h)

/-- Right `Γ`-translates `F * {γ}` of a strict right fundamental domain are pairwise disjoint. -/
theorem pairwise_disjoint_mul (hF : IsRightFundamentalDomain Γ F) :
    Pairwise fun γ₁ γ₂ : Γ ↦ Disjoint (F * {(γ₁ : G)}) (F * {(γ₂ : G)}) := by
  intro γ₁ γ₂ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rcases hx₁ with ⟨f₁, hf₁, b₁, rfl, rfl⟩
  rcases hx₂ with ⟨f₂, hf₂, b₂, rfl, hxeq⟩
  change f₂ * (γ₂ : G) = f₁ * (γ₁ : G) at hxeq
  have hmem : (f₁ * (γ₁ : G))⁻¹ ∈
      ({((γ₁⁻¹ : Γ) : G)} * F⁻¹) ∩ ({((γ₂⁻¹ : Γ) : G)} * F⁻¹) := by
    refine ⟨⟨(γ₁⁻¹ : G), rfl, f₁⁻¹, Set.inv_mem_inv.mpr hf₁, by group⟩, ?_⟩
    rw [← hxeq]
    exact ⟨(γ₂⁻¹ : G), rfl, f₂⁻¹, Set.inv_mem_inv.mpr hf₂, by group⟩
  exact inv_injective (hF.eq_of_mul_inv_inter_nonempty ⟨_, hmem⟩)

/-- Every element `x : G` belongs to `F * {(γ : G)}` for a unique `γ : Γ`. -/
theorem existsUnique_mem_mul (hF : IsRightFundamentalDomain Γ F) (x : G) :
    ∃! γ : Γ, x ∈ F * {(γ : G)} := by
  obtain ⟨f, hf, g, hg, rfl⟩ := Set.mem_mul.mp (hF.mul_coe_eq_univ ▸ Set.mem_univ x)
  refine ⟨⟨g, hg⟩, ⟨f, hf, g, rfl, rfl⟩, fun γ hγ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hF.pairwise_disjoint_mul hne) hγ ⟨f, hf, g, rfl, rfl⟩

/-- Every element `x : G` belongs to `{(γ : G)} * F⁻¹` for a unique `γ : Γ`. -/
theorem existsUnique_mem_mul_inv (hF : IsRightFundamentalDomain Γ F) (x : G) :
    ∃! γ : Γ, x ∈ {(γ : G)} * F⁻¹ := by
  obtain ⟨γ₀, ⟨f, hf, b, rfl, hfeq⟩, -⟩ := hF.existsUnique_mem_mul x⁻¹
  change f * (γ₀ : G) = x⁻¹ at hfeq
  have hxmem : x ∈ {((γ₀⁻¹ : Γ) : G)} * F⁻¹ :=
    ⟨(γ₀⁻¹ : G), rfl, f⁻¹, Set.inv_mem_inv.mpr hf, by
      calc (γ₀⁻¹ : G) * f⁻¹ = (f * (γ₀ : G))⁻¹ := by group
        _ = x := by rw [hfeq, inv_inv]⟩
  exact ⟨γ₀⁻¹, hxmem, fun γ hγ ↦ hF.eq_of_mul_inv_inter_nonempty ⟨x, hγ, hxmem⟩⟩

end IsRightFundamentalDomain

/-- Pointwise inversion exchanges strict right and left fundamental domains. -/
theorem isRightFundamentalDomain_inv_iff [ContinuousInv G] [MeasurableInv G]
    (Γ : Subgroup G) (F : Set G) :
    IsRightFundamentalDomain Γ F⁻¹ ↔ IsLeftFundamentalDomain Γ F := by
  rw [isRightFundamentalDomain_iff, isLeftFundamentalDomain_iff, inv_inv]
  refine ⟨fun ⟨hm, hc, hcov, hdisj⟩ ↦ ?_, fun ⟨hm, hc, hcov, hdisj⟩ ↦ ?_⟩
  · refine ⟨by simpa using hm.inv, ?_,
      (Γ.coe_mul_eq_univ_iff_inv_mul_eq_univ F).mpr hcov, fun γ₁ γ₂ hne ↦ ?_⟩
    · have hcl : (closure F⁻¹)⁻¹ = closure F := by
        simpa [Homeomorph.coe_inv, Set.image_inv_eq_inv] using (Homeomorph.inv G).image_closure F⁻¹
      exact hcl ▸ hc.inv
    · rcases hne with ⟨x, ⟨a₁, ha₁, b₁, rfl, rfl⟩, ⟨a₂, ha₂, b₂, rfl, hxeq⟩⟩
      change a₂ * (γ₂ : G) = a₁ * (γ₁ : G) at hxeq
      have hmem : (a₁ * (γ₁ : G))⁻¹ ∈
          ({((γ₁⁻¹ : Γ) : G)} * F) ∩ ({((γ₂⁻¹ : Γ) : G)} * F) := by
        refine ⟨⟨(γ₁⁻¹ : G), rfl, a₁⁻¹, Set.mem_inv.mp ha₁, by group⟩, ?_⟩
        rw [← hxeq]
        exact ⟨(γ₂⁻¹ : G), rfl, a₂⁻¹, Set.mem_inv.mp ha₂, by group⟩
      exact inv_injective (hdisj ⟨_, hmem⟩)
  · refine ⟨hm.inv, ?_, (Γ.coe_mul_eq_univ_iff_inv_mul_eq_univ F).mp hcov, fun γ₁ γ₂ hne ↦ ?_⟩
    · have hcl : (closure F)⁻¹ = closure F⁻¹ := by
        simpa [Homeomorph.coe_inv, Set.image_inv_eq_inv] using (Homeomorph.inv G).image_closure F
      exact hcl ▸ hc.inv
    · rcases hne with ⟨x, ⟨b₁, rfl, f₁, hf₁, rfl⟩, ⟨b₂, rfl, f₂, hf₂, hxeq⟩⟩
      change (γ₂ : G) * f₂ = (γ₁ : G) * f₁ at hxeq
      have hmem : ((γ₁ : G) * f₁)⁻¹ ∈
          (F⁻¹ * {((γ₁⁻¹ : Γ) : G)}) ∩ (F⁻¹ * {((γ₂⁻¹ : Γ) : G)}) := by
        refine ⟨⟨f₁⁻¹, Set.inv_mem_inv.mpr hf₁, (γ₁⁻¹ : G), rfl, by group⟩, ?_⟩
        rw [← hxeq]
        exact ⟨f₂⁻¹, Set.inv_mem_inv.mpr hf₂, (γ₂⁻¹ : G), rfl, by group⟩
      exact inv_injective (hdisj ⟨_, hmem⟩)

/-- Pointwise inversion exchanges strict left and right fundamental domains. -/
theorem isLeftFundamentalDomain_inv_iff [ContinuousInv G] [MeasurableInv G]
    (Γ : Subgroup G) (F : Set G) :
    IsLeftFundamentalDomain Γ F⁻¹ ↔ IsRightFundamentalDomain Γ F := by
  rw [← isRightFundamentalDomain_inv_iff, inv_inv]

end Defs

/-! ### Lattice-point counting in strict fundamental-domain tiles -/

section PointCounting

namespace IsLeftFundamentalDomain

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} {F : Set G}

/-- A strict left fundamental domain `F` intersects `Γ` in a single subgroup element. -/
theorem exists_inter_eq_singleton (hF : IsLeftFundamentalDomain Γ F) :
    ∃ δ : Γ, (Γ : Set G) ∩ F = {(δ : G)} := by
  obtain ⟨δ, hδ, huniq⟩ := hF.existsUnique_mul_mem_right (1 : G)
  have hδF : (δ : G) ∈ F := by
    change (δ : G) * 1 ∈ F at hδ
    rwa [mul_one] at hδ
  refine ⟨δ, Set.ext fun x ↦ ⟨fun ⟨hxΓ, hxF⟩ ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hx1 : (⟨x, hxΓ⟩ : Γ) • (1 : G) ∈ F := by change x * 1 ∈ F; rwa [mul_one]
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (huniq ⟨x, hxΓ⟩ hx1))
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ ⟨δ.2, hδF⟩

/-- The extended cardinality of `(Γ : Set G) ∩ F` is `1`. -/
theorem encard_inter_eq_one (hF : IsLeftFundamentalDomain Γ F) :
    ((Γ : Set G) ∩ F).encard = 1 := by
  obtain ⟨δ, hδ⟩ := hF.exists_inter_eq_singleton
  rw [hδ, Set.encard_singleton]

/-- The natural cardinality of `(Γ : Set G) ∩ F` is `1`. -/
theorem ncard_inter_eq_one (hF : IsLeftFundamentalDomain Γ F) :
    ((Γ : Set G) ∩ F).ncard = 1 := by
  obtain ⟨δ, hδ⟩ := hF.exists_inter_eq_singleton
  rw [hδ, Set.ncard_singleton]

private theorem mul_inv_inter_inv_eq_singleton (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    ∃ α : Γ, ((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹ = {(α : G)} := by
  obtain ⟨δ, hδ⟩ := hF.exists_inter_eq_singleton
  refine ⟨δ⁻¹, Set.ext fun x ↦ ⟨fun ⟨hxΓ, hxF⟩ ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases hxΓ with ⟨g, hg, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst b
    have hxg : g * γ⁻¹ ∈ Γ := Γ.mul_mem hg (Γ.inv_mem hγ)
    have hinv : (g * γ⁻¹)⁻¹ ∈ (Γ : Set G) ∩ F := ⟨Γ.inv_mem hxg, Set.mem_inv.mp hxF⟩
    rw [hδ, Set.mem_singleton_iff] at hinv
    rw [Set.mem_singleton_iff, Subgroup.coe_inv, ← hinv, inv_inv]
  · rw [Set.mem_singleton_iff] at hx
    subst x
    have hδF : (δ : G) ∈ (Γ : Set G) ∩ F := hδ ▸ Set.mem_singleton (δ : G)
    refine ⟨⟨(δ : G)⁻¹ * γ, Γ.mul_mem (Γ.inv_mem δ.2) hγ, γ⁻¹, rfl, ?_⟩, ?_⟩
    · change ((δ : G)⁻¹ * γ) * γ⁻¹ = (δ : G)⁻¹
      group
    · rw [Subgroup.coe_inv, Set.mem_inv, inv_inv]
      exact hδF.2

private theorem inter_inv_mul_eq_singleton (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    ∃ β : Γ, (Γ : Set G) ∩ (F⁻¹ * {γ}) = {(β : G)} := by
  obtain ⟨δ, hδ⟩ := hF.exists_inter_eq_singleton
  refine ⟨⟨(δ⁻¹ : G) * γ, Γ.mul_mem (Γ.inv_mem δ.2) hγ⟩,
    Set.ext fun x ↦ ⟨fun ⟨hxΓ, hxF⟩ ↦ ?_, fun hx ↦ ?_⟩⟩
  · rcases hxF with ⟨a, ha, b, hb, rfl⟩
    rw [Set.mem_singleton_iff] at hb
    subst b
    have haΓ : a ∈ Γ := by
      have : (a * γ) * γ⁻¹ ∈ Γ := Γ.mul_mem hxΓ (Γ.inv_mem hγ)
      simpa [mul_assoc] using this
    have hainv : a⁻¹ ∈ (Γ : Set G) ∩ F := ⟨Γ.inv_mem haΓ, Set.mem_inv.mp ha⟩
    rw [hδ, Set.mem_singleton_iff] at hainv
    rw [Set.mem_singleton_iff]
    change a * γ = (δ : G)⁻¹ * γ
    rw [← hainv, inv_inv]
  · rw [Set.mem_singleton_iff] at hx
    subst x
    have hδF : (δ : G) ∈ (Γ : Set G) ∩ F := hδ ▸ Set.mem_singleton (δ : G)
    refine ⟨Γ.mul_mem (Γ.inv_mem δ.2) hγ, (δ : G)⁻¹, ?_, γ, rfl, rfl⟩
    rw [Set.mem_inv, inv_inv]
    exact hδF.2

/-- For any `γ ∈ Γ`, the extended cardinality of `((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹` is `1`. -/
theorem encard_mul_inv_inter_inv_eq_one (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    (((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹).encard = 1 := by
  obtain ⟨α, hα⟩ := hF.mul_inv_inter_inv_eq_singleton hγ
  rw [hα, Set.encard_singleton]

/-- For any `γ ∈ Γ`, the natural cardinality of `((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹` is `1`. -/
theorem ncard_mul_inv_inter_inv_eq_one (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    (((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹).ncard = 1 := by
  obtain ⟨α, hα⟩ := hF.mul_inv_inter_inv_eq_singleton hγ
  rw [hα, Set.ncard_singleton]

/-- For any `γ ∈ Γ`, the extended cardinality of `(Γ : Set G) ∩ (F⁻¹ * {γ})` is `1`. -/
theorem encard_inter_inv_mul_eq_one (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    ((Γ : Set G) ∩ (F⁻¹ * {γ})).encard = 1 := by
  obtain ⟨β, hβ⟩ := hF.inter_inv_mul_eq_singleton hγ
  rw [hβ, Set.encard_singleton]

/-- For any `γ ∈ Γ`, the natural cardinality of `(Γ : Set G) ∩ (F⁻¹ * {γ})` is `1`. -/
theorem ncard_inter_inv_mul_eq_one (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    ((Γ : Set G) ∩ (F⁻¹ * {γ})).ncard = 1 := by
  obtain ⟨β, hβ⟩ := hF.inter_inv_mul_eq_singleton hγ
  rw [hβ, Set.ncard_singleton]

/-- For any strict left fundamental domain `F` of `Γ` and any `γ ∈ Γ`, each of
`Γ ∩ F⁻¹γ`, `Γγ⁻¹ ∩ F⁻¹`, and `Γ ∩ F` has natural cardinality `1`. -/
theorem card_inter_inv_mul_eq_one (hF : IsLeftFundamentalDomain Γ F)
    {γ : G} (hγ : γ ∈ Γ) :
    ((Γ : Set G) ∩ (F⁻¹ * {γ})).ncard = (((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹).ncard ∧
      (((Γ : Set G) * {γ⁻¹}) ∩ F⁻¹).ncard = ((Γ : Set G) ∩ F).ncard ∧
      ((Γ : Set G) ∩ F).ncard = 1 := by
  rw [hF.ncard_inter_inv_mul_eq_one hγ, hF.ncard_mul_inv_inter_inv_eq_one hγ,
    hF.ncard_inter_eq_one]
  exact ⟨rfl, rfl, rfl⟩

/-- For any finite subset `s : Finset Γ`, the union `⋃ γ ∈ s, F⁻¹ * {γ}` contains `s.card`
elements of `Γ` (in `ℕ∞`). -/
theorem encard_inter_biUnion_inv_mul (hF : IsLeftFundamentalDomain Γ F) (s : Finset Γ) :
    ((Γ : Set G) ∩ ⋃ γ ∈ s, F⁻¹ * {(γ : G)}).encard = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (Γ : Set G) ∩ (⋃ γ ∈ insert a s, F⁻¹ * {(γ : G)}) =
        ((Γ : Set G) ∩ (F⁻¹ * {(a : G)})) ∪
          ((Γ : Set G) ∩ ⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := by
      simp [Set.inter_union_distrib_left]
    have hdisj : Disjoint ((Γ : Set G) ∩ (F⁻¹ * {(a : G)}))
        ((Γ : Set G) ∩ ⋃ γ ∈ s, F⁻¹ * {(γ : G)}) := by
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨b, hbs, hxb⟩ := Set.mem_iUnion₂.mp hx₂.2
      exact Set.disjoint_left.mp
        (hF.pairwise_disjoint_inv_mul fun (h : a = b) ↦ ha (h ▸ hbs)) hx₁.2 hxb
    rw [hsplit, Set.encard_union_eq hdisj, hF.encard_inter_inv_mul_eq_one a.2, ih,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- For any finite subset `s : Finset Γ`, the union `⋃ γ ∈ s, F⁻¹ * {γ}` contains `s.card`
elements of `Γ`. -/
theorem ncard_inter_biUnion_inv_mul (hF : IsLeftFundamentalDomain Γ F) (s : Finset Γ) :
    ((Γ : Set G) ∩ ⋃ γ ∈ s, F⁻¹ * {(γ : G)}).ncard = s.card := by
  have henc := hF.encard_inter_biUnion_inv_mul s
  have hfin : ((Γ : Set G) ∩ ⋃ γ ∈ s, F⁻¹ * {(γ : G)}).Finite :=
    Set.encard_lt_top_iff.mp (henc ▸ ENat.natCast_lt_top s.card)
  exact ENat.natCast_inj.mp (hfin.cast_ncard_eq.trans henc)

/-- For a discrete subgroup `Γ` in a `T₁` topological group `G`, any compact set `A ⊆ G` meets
only finitely many tiles `F⁻¹ * {γ}` of a strict left fundamental domain `F`. -/
theorem finite_inter_inv_mul [IsTopologicalGroup G] [T1Space G] [DiscreteTopology Γ]
    (hF : IsLeftFundamentalDomain Γ F) {A : Set G} (hA : IsCompact A) :
    {γ : Γ | (A ∩ (F⁻¹ * {(γ : G)})).Nonempty}.Finite := by
  refine (Γ.finite_transporter hA.inv hF.isCompact_closure).subset fun γ ⟨x, hxA, hxF⟩ ↦ ?_
  rcases hxF with ⟨a, ha, b, rfl, rfl⟩
  refine ⟨(γ : G) * (a * (γ : G))⁻¹, ⟨(a * (γ : G))⁻¹, Set.inv_mem_inv.mpr hxA, rfl⟩, ?_⟩
  have heq : (γ : G) * (a * (γ : G))⁻¹ = a⁻¹ := by group
  exact heq ▸ subset_closure (Set.mem_inv.mp ha)

end IsLeftFundamentalDomain

end PointCounting

/-! ### Covolume, $\sigma$-compactness, and unimodular right-fundamental-domain bridges -/

section CovolumeAndUnimodular

namespace IsLeftFundamentalDomain

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} {F : Set G}

/-- Every strict left fundamental domain `F` is a `MeasureTheory.IsFundamentalDomain` for every
measure `μ` on `G`. -/
theorem isFundamentalDomain (hF : IsLeftFundamentalDomain Γ F) (μ : Measure G) :
    IsFundamentalDomain Γ F μ :=
  IsFundamentalDomain.mk' hF.measurableSet.nullMeasurableSet hF.existsUnique_mul_mem_right

/-- Every strict left fundamental domain witnesses `HasFundamentalDomain Γ G μ`. -/
theorem hasFundamentalDomain (hF : IsLeftFundamentalDomain Γ F) (μ : Measure G) :
    HasFundamentalDomain Γ G μ :=
  ⟨F, hF.isFundamentalDomain μ⟩

/-- For countable `Γ` acting measurably and `μ`-invariantly on `G`, the measure of any strict left
fundamental domain `F` equals `covolume Γ G μ`. -/
theorem measure_eq_covolume [Countable Γ] (hF : IsLeftFundamentalDomain Γ F) (μ : Measure G)
    [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G μ] :
    μ F = covolume Γ G μ :=
  ((hF.isFundamentalDomain μ).covolume_eq_volume μ).symm

/-- Every strict left fundamental domain has finite measure under any locally finite measure `m`. -/
theorem measure_lt_top (hF : IsLeftFundamentalDomain Γ F) (m : Measure G)
    [IsFiniteMeasureOnCompacts m] : m F < ⊤ :=
  (measure_mono subset_closure).trans_lt hF.isCompact_closure.measure_lt_top

/-- Under a Haar measure `m`, every strict left fundamental domain for a countable subgroup `Γ`
has strictly positive measure. -/
theorem measure_pos [Countable Γ] (hF : IsLeftFundamentalDomain Γ F) (m : Measure G)
    [SMulInvariantMeasure Γ G m] [m.IsHaarMeasure] : 0 < m F :=
  pos_iff_ne_zero.mpr ((hF.isFundamentalDomain m).measure_ne_zero (NeZero.ne m))

/-- Under a locally finite `Γ`-invariant measure `m`, the covolume of a countable subgroup `Γ`
admitting a strict left fundamental domain is finite. -/
theorem covolume_lt_top [Countable Γ] (hF : IsLeftFundamentalDomain Γ F) (m : Measure G)
    [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G m] [IsFiniteMeasureOnCompacts m] :
    covolume Γ G m < ⊤ :=
  hF.measure_eq_covolume m ▸ hF.measure_lt_top m

/-- Under a Haar measure `m`, the covolume of a countable subgroup `Γ` admitting a strict left
fundamental domain is strictly positive. -/
theorem covolume_pos [Countable Γ] (hF : IsLeftFundamentalDomain Γ F) (m : Measure G)
    [MeasurableConstSMul Γ G] [SMulInvariantMeasure Γ G m] [m.IsHaarMeasure] :
    0 < covolume Γ G m :=
  hF.measure_eq_covolume m ▸ hF.measure_pos m

end IsLeftFundamentalDomain

/-- Any locally compact group with separately continuous multiplication admitting a countable
cocompact subgroup `Γ` is $\sigma$-compact. -/
theorem sigmaCompactSpace_of_countable_isCocompact {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [LocallyCompactSpace G] (Γ : Subgroup G) [Countable Γ]
    [Γ.IsCocompact] : SigmaCompactSpace G := by
  obtain ⟨K, hK, hK_univ⟩ := Subgroup.IsCocompact.exists_isCompact_mul_eq_univ Γ
  refine SigmaCompactSpace.of_countable (Set.range fun γ : Γ ↦ (· * (γ : G)) '' K)
    (Set.countable_range _) ?_ ?_
  · rintro _ ⟨γ, rfl⟩
    exact hK.image (continuous_mul_const (γ : G))
  · rw [Set.sUnion_range]
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨k, hk, g, hg, rfl⟩ := Set.mem_mul.mp (hK_univ ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, k, hk, rfl⟩

/-- Right-multiplying any subset `E ⊆ G` by a singleton `{g}` preserves any right-invariant measure
`μ` when multiplication on `G` is separately measurable. -/
theorem measure_mul_singleton {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] (E : Set G) (g : G) :
    μ (E * {g}) = μ E := by
  have hpre : (· * g⁻¹) ⁻¹' E = E * {g} :=
    Set.ext fun x ↦ ⟨fun hx ↦ ⟨x * g⁻¹, hx, g, rfl, inv_mul_cancel_right x g⟩,
      fun ⟨a, ha, b, hb, hab⟩ ↦ by subst hb hab; simpa [mul_assoc] using ha⟩
  rw [← hpre, measure_preimage_mul_right]

section UnimodularHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- For a left and right invariant Haar measure `m` on a locally compact Borel group `G`, any set
`F` with compact closure satisfies `m F⁻¹ = m F`. -/
theorem measure_inv_eq_self_of_isCompact_closure (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] {F : Set G} (hF : IsCompact (closure F)) :
    m F⁻¹ = m F := by
  have : IsFiniteMeasureOnCompacts m.inv :=
    ⟨fun K hK ↦ by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  have hscale : ∀ {s : Set G}, IsCompact (closure s) →
      m s⁻¹ = haarScalarFactor m.inv m • m s := fun hs ↦ by
    rw [← Measure.inv_apply]
    exact measure_isMulInvariant_eq_smul_of_isCompact_closure m.inv m hs
  let K₀ : PositiveCompacts G := Classical.arbitrary _
  let S : Set G := (K₀ : Set G) ∪ (K₀ : Set G)⁻¹
  have hS_comp : IsCompact S := K₀.isCompact.union K₀.isCompact.inv
  have hS_inv : S⁻¹ = S := by rw [Set.union_inv, inv_inv, Set.union_comm]
  have hS_pos : 0 < m S := measure_pos_of_nonempty_interior m
    (K₀.interior_nonempty.mono (interior_mono Set.subset_union_left))
  have hc : (haarScalarFactor m.inv m : ℝ≥0∞) = 1 := by
    have h1 := hscale hS_comp.closure
    rw [hS_inv, ENNReal.smul_def, smul_eq_mul] at h1
    exact (ENNReal.mul_left_inj hS_pos.ne' hS_comp.measure_lt_top.ne).mp
      (by rw [one_mul]; exact h1.symm)
  rw [hscale hF, ENNReal.smul_def, hc, one_smul]

/-- Under a unimodular Haar measure `m`, every right translate `F⁻¹ * {g}` of the inverse of a
strict left fundamental domain `F` has measure `m F`. -/
theorem IsLeftFundamentalDomain.measure_inv_mul_singleton {Γ : Subgroup G} {F : Set G}
    (hF : IsLeftFundamentalDomain Γ F) (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant]
    (g : G) : m (F⁻¹ * {g}) = m F := by
  rw [measure_mul_singleton, measure_inv_eq_self_of_isCompact_closure m hF.isCompact_closure]

end UnimodularHaar

namespace IsRightFundamentalDomain

section LocallyFinite

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {Γ : Subgroup G} {F : Set G}

/-- Every strict right fundamental domain has finite measure under any locally finite measure
`m`. -/
theorem measure_lt_top (hF : IsRightFundamentalDomain Γ F) (m : Measure G)
    [IsFiniteMeasureOnCompacts m] : m F < ⊤ :=
  (measure_mono subset_closure).trans_lt hF.isCompact_closure.measure_lt_top

end LocallyFinite

section Unimodular

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [Countable Γ] {F : Set G}

/-- Under a unimodular Haar measure `m` on a locally compact Borel group `G`, the measure of any
strict right fundamental domain `F` for a countable subgroup `Γ` equals `covolume Γ G m`. -/
theorem measure_eq_covolume (hF : IsRightFundamentalDomain Γ F)
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    m F = covolume Γ G m := by
  have hF_left : IsLeftFundamentalDomain Γ F⁻¹ := (isLeftFundamentalDomain_inv_iff Γ F).mpr hF
  rw [← measure_inv_eq_self_of_isCompact_closure m hF.isCompact_closure]
  exact hF_left.measure_eq_covolume m

/-- Under a unimodular Haar measure `m` on a locally compact Borel group `G`, every strict right
fundamental domain `F` for a countable subgroup `Γ` has strictly positive measure. -/
theorem measure_pos (hF : IsRightFundamentalDomain Γ F)
    (m : Measure G) [m.IsHaarMeasure] [m.IsMulRightInvariant] : 0 < m F := by
  have hF_left : IsLeftFundamentalDomain Γ F⁻¹ := (isLeftFundamentalDomain_inv_iff Γ F).mpr hF
  rw [hF.measure_eq_covolume m]
  exact hF_left.covolume_pos m

end Unimodular

end IsRightFundamentalDomain

end CovolumeAndUnimodular

/-! ### Feldman–Greenleaf Borel transversals and Deitmar–Echterhoff ambient unimodularity -/

section FeldmanGreenleaf

private theorem measurableSet_disjointed_fin {α : Type*} [MeasurableSpace α] {n : ℕ}
    {S : Fin n → Set α} (hS : ∀ k : Fin n, MeasurableSet (S k)) (k : Fin n) :
    MeasurableSet (disjointed S k) := by
  rw [disjointed_eq_inter_compl]
  exact (hS k).inter (MeasurableSet.biInter (Set.to_countable _) fun j _ ↦ (hS j).compl)

private theorem exists_isLeftFundamentalDomain_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] (Γ : Subgroup G) [Countable Γ]
    {K₀ U : Set G} (hK₀ : IsCompact K₀) (hK₀_cov : (Γ : Set G) * K₀ = Set.univ)
    (hU_open : IsOpen U) (h1U : (1 : G) ∈ U) (hU_comp : IsCompact (closure U))
    (hUU : (U * U⁻¹) ∩ (Γ : Set G) ⊆ {(1 : G)})
    (hmeas : ∀ (γ : Γ) (z : G), MeasurableSet ((γ : G) • (U * {z}))) :
    ∃ F : Set G, IsLeftFundamentalDomain Γ F := by
  have hopen_mul : ∀ z : G, IsOpen (U * {z}) := fun z ↦ by
    have himg : (Homeomorph.mulRight z) '' U = U * {z} :=
      Set.ext fun x ↦ ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, z, rfl, hux⟩,
        fun ⟨u, hu, b, hb, hux⟩ ↦ by subst hb; exact ⟨u, hu, hux⟩⟩
    exact himg ▸ (Homeomorph.mulRight z).isOpenMap U hU_open
  have hcov_K₀ : K₀ ⊆ ⋃ z : G, U * {z} := fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, 1, h1U, z, rfl, one_mul z⟩
  obtain ⟨s, hs⟩ := hK₀.elim_finite_subcover (fun z ↦ U * {z}) hopen_mul hcov_K₀
  classical
  let n : ℕ := s.card
  let z : Fin n → G := fun k ↦ (s.equivFin.symm k : G)
  let W : Fin n → Set G := fun k ↦ U * {z k}
  let S : Fin n → Set G := fun k ↦ ⋃ γ : Γ, (γ : G) • W k
  have hW_meas : ∀ k : Fin n, MeasurableSet (W k) := fun k ↦ by simpa [W] using hmeas 1 (z k)
  have hS_meas : ∀ k : Fin n, MeasurableSet (S k) := fun k ↦
    MeasurableSet.iUnion fun γ ↦ hmeas γ (z k)
  have hS_inv : ∀ (k : Fin n) (γ : Γ) (x : G), (γ : G) • x ∈ S k ↔ x ∈ S k := fun k γ x ↦ by
    simp only [S, Set.mem_iUnion]
    refine ⟨fun ⟨α, w, hw, hwx⟩ ↦ ⟨γ⁻¹ * α, w, hw, ?_⟩,
      fun ⟨α, w, hw, hwx⟩ ↦ ⟨γ * α, w, hw, ?_⟩⟩
    · change (γ : G)⁻¹ * (α : G) * w = x
      change (α : G) * w = (γ : G) * x at hwx
      rw [mul_assoc, hwx, inv_mul_cancel_left]
    · change (γ : G) * (α : G) * w = (γ : G) * x
      change (α : G) * w = x at hwx
      rw [mul_assoc, hwx]
  have hD_inv : ∀ (k : Fin n) (γ : Γ) (x : G),
      (γ : G) • x ∈ disjointed S k ↔ x ∈ disjointed S k := fun k γ x ↦ by
    simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      hS_inv]
  let F : Set G := ⋃ k : Fin n, W k ∩ disjointed S k
  have hF_meas : MeasurableSet F := MeasurableSet.iUnion fun k ↦
    (hW_meas k).inter (measurableSet_disjointed_fin hS_meas k)
  have hF_comp : IsCompact (closure F) := by
    have hC : IsCompact (⋃ k : Fin n, closure U * {z k}) :=
      isCompact_iUnion fun k ↦ hU_comp.mul isCompact_singleton
    refine hC.closure_of_subset (Set.iUnion_mono fun k ↦ Set.inter_subset_left.trans <|
      Set.mul_subset_mul_right subset_closure)
  have hF_cov : (Γ : Set G) * F = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨g₀, hg₀, k₀, hk₀, rfl⟩ := Set.mem_mul.mp (hK₀_cov ▸ Set.mem_univ x)
    obtain ⟨z₀, hz₀s, hkz₀⟩ := Set.mem_iUnion₂.mp (hs hk₀)
    let k_idx : Fin n := s.equivFin ⟨z₀, hz₀s⟩
    have hzk : z k_idx = z₀ := by simp [z, k_idx]
    have hxS : g₀ * k₀ ∈ ⋃ k : Fin n, S k :=
      Set.mem_iUnion.mpr ⟨k_idx, Set.mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, k₀, by simpa [W, hzk] using hkz₀,
        rfl⟩⟩
    rw [← iUnion_disjointed] at hxS
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxS
    obtain ⟨γ, hγW⟩ := Set.mem_iUnion.mp (disjointed_subset S k hxk)
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hγW
    have hγD : (γ : G)⁻¹ • (g₀ * k₀) ∈ disjointed S k := by
      simpa using (hD_inv k γ⁻¹ (g₀ * k₀)).mpr hxk
    exact ⟨(γ : G), γ.2, (γ : G)⁻¹ * (g₀ * k₀),
      Set.mem_iUnion.mpr ⟨k, hγW, hγD⟩, mul_inv_cancel_left (γ : G) (g₀ * k₀)⟩
  refine ⟨F, hF_meas, hF_comp, hF_cov, fun γ₁ γ₂ hne ↦ ?_⟩
  rcases hne with ⟨x, ⟨a₁, ha₁, b₁, rfl, rfl⟩, ⟨a₂, ha₂, b₂, rfl, hxeq⟩⟩
  change a₂ * (γ₂ : G) = a₁ * (γ₁ : G) at hxeq
  obtain ⟨k₁, hk₁W, hk₁D⟩ := Set.mem_iUnion.mp (Set.mem_inv.mp ha₁)
  obtain ⟨k₂, hk₂W, hk₂D⟩ := Set.mem_iUnion.mp (Set.mem_inv.mp ha₂)
  have hy_eq : ((γ₂⁻¹ : Γ) : G) • a₂⁻¹ = ((γ₁⁻¹ : Γ) : G) • a₁⁻¹ := by
    change (γ₂ : G)⁻¹ * a₂⁻¹ = (γ₁ : G)⁻¹ * a₁⁻¹
    calc
      (γ₂ : G)⁻¹ * a₂⁻¹ = (a₂ * (γ₂ : G))⁻¹ := by group
      _ = (a₁ * (γ₁ : G))⁻¹ := by rw [hxeq]
      _ = (γ₁ : G)⁻¹ * a₁⁻¹ := by group
  have hk_eq : k₁ = k₂ := (disjoint_disjointed S).eq <| Set.not_disjoint_iff.mpr
    ⟨((γ₁⁻¹ : Γ) : G) • a₁⁻¹, (hD_inv k₁ γ₁⁻¹ a₁⁻¹).mpr hk₁D,
      hy_eq ▸ (hD_inv k₂ γ₂⁻¹ a₂⁻¹).mpr hk₂D⟩
  subst hk_eq
  rcases hk₁W with ⟨u₁, hu₁, c₁, hc₁, hu₁eq⟩
  rcases hk₂W with ⟨u₂, hu₂, c₂, hc₂, hu₂eq⟩
  rw [Set.mem_singleton_iff] at hc₁ hc₂
  subst c₁ c₂
  have hmul : (γ₂ : G)⁻¹ * u₂ = (γ₁ : G)⁻¹ * u₁ := by
    apply mul_right_cancel (b := z k₁)
    rw [mul_assoc, mul_assoc, show u₂ * z k₁ = a₂⁻¹ from hu₂eq, show u₁ * z k₁ = a₁⁻¹ from hu₁eq]
    exact hy_eq
  have hprod : ((γ₂ * γ₁⁻¹ : Γ) : G) = u₂ * u₁⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    calc
      (γ₂ : G) * (γ₁ : G)⁻¹ = (γ₂ : G) * ((γ₁ : G)⁻¹ * u₁) * u₁⁻¹ := by group
      _ = (γ₂ : G) * ((γ₂ : G)⁻¹ * u₂) * u₁⁻¹ := by rw [hmul]
      _ = u₂ * u₁⁻¹ := by group
  have hmem1 : ((γ₂ * γ₁⁻¹ : Γ) : G) ∈ {(1 : G)} :=
    hUU ⟨hprod ▸ Set.mul_mem_mul hu₂ (Set.inv_mem_inv.mpr hu₁), (γ₂ * γ₁⁻¹).2⟩
  exact (mul_inv_eq_one.mp (Subtype.ext (Set.mem_singleton_iff.mp hmem1))).symm

section SingleGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]

section Borel

variable [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice]

/-- **Feldman–Greenleaf Borel transversal theorem (left form).** Every countable uniform lattice `Γ`
in a locally compact Borel topological group `G` admits a strict left fundamental domain. -/
theorem exists_isLeftFundamentalDomain : ∃ F : Set G, IsLeftFundamentalDomain Γ F := by
  obtain ⟨K₀, hK₀, hK₀_cov⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ Γ
  obtain ⟨O, hO_open, hO_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : Γ)} : Set Γ))
  have h1O : (1 : G) ∈ O := show (1 : Γ) ∈ Subtype.val ⁻¹' O from hO_pre ▸ Set.mem_singleton 1
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hVV⟩ :=
    isOpen_prod_iff.mp (hO_open.preimage (continuous_fst.mul continuous_snd.inv)) 1 1
      (by simpa using h1O)
  obtain ⟨C, hC_comp, hC_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let U : Set G := (V₁ ∩ V₂) ∩ interior C
  have hU_open : IsOpen U := (hV₁.inter hV₂).inter isOpen_interior
  refine exists_isLeftFundamentalDomain_aux Γ hK₀ hK₀_cov hU_open
    ⟨⟨h1V₁, h1V₂⟩, mem_interior_iff_mem_nhds.mpr hC_nhds⟩
    (hC_comp.closure_of_subset (Set.inter_subset_right.trans interior_subset)) ?_ fun γ z ↦ ?_
  · rintro g ⟨⟨u₁, hu₁, u₂, hu₂, hmul_eq⟩, hgΓ⟩
    change u₁ * u₂ = g at hmul_eq
    subst g
    have hu₂U : u₂⁻¹ ∈ U := Set.mem_inv.mp hu₂
    have huO : (u₁, u₂⁻¹) ∈ (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' O := hVV ⟨hu₁.1.1, hu₂U.1.2⟩
    change u₁ * (u₂⁻¹)⁻¹ ∈ O at huO
    rw [inv_inv] at huO
    have hg1 : (⟨u₁ * u₂, hgΓ⟩ : Γ) ∈ ({(1 : Γ)} : Set Γ) := hO_pre ▸ huO
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hg1))
  · have himg : (Homeomorph.mulRight z) '' U = U * {z} :=
      Set.ext fun x ↦ ⟨fun ⟨u, hu, hux⟩ ↦ ⟨u, hu, z, rfl, hux⟩,
        fun ⟨u, hu, b, hb, hux⟩ ↦ by subst b; exact ⟨u, hu, hux⟩⟩
    exact ((Homeomorph.smul (γ : G)).isOpenMap _
      (himg ▸ (Homeomorph.mulRight z).isOpenMap U hU_open)).measurableSet

/-- **Feldman–Greenleaf Borel transversal theorem (right form).** Every countable uniform lattice
`Γ` in a locally compact Borel topological group `G` admits a strict right fundamental domain. -/
theorem exists_isRightFundamentalDomain : ∃ F : Set G, IsRightFundamentalDomain Γ F := by
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  exact ⟨F⁻¹, (isRightFundamentalDomain_inv_iff Γ F).mpr hF⟩

end Borel

/-- **Ambient unimodularity of groups admitting a countable uniform lattice.** Any locally compact
topological group `G` admitting a countable uniform lattice `Γ` has `modularCharacter = 1`. -/
theorem modularCharacter_eq_one_of_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] : Measure.modularCharacter (G := G) = 1 := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  let μ : Measure G := Measure.haar
  have : HasFundamentalDomain Γ G μ := hF.hasFundamentalDomain μ
  exact Subgroup.modularCharacter_eq_one_of_covolume_lt_top_of_regular Γ μ (hF.covolume_lt_top μ)

end SingleGroup

private theorem isMulLeftInvariant_eq_smul_of_sigmaCompactSpace {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] :
    μ' = haarScalarFactor μ' μ • μ := by
  let C : ℕ → Set G := fun n ↦ closure (compactCovering G n)
  have hC_cov : (⋃ n : ℕ, C n) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_compactCovering G ▸ Set.mem_univ x)
    exact Set.mem_iUnion.mpr ⟨n, subset_closure hn⟩
  ext s hs
  let D : ℕ → Set G := disjointed (fun n ↦ s ∩ C n)
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦
    MeasurableSet.disjointed (fun k ↦ hs.inter isClosed_closure.measurableSet) n
  have hD_union : (⋃ n : ℕ, D n) = s := by
    rw [iUnion_disjointed, ← Set.inter_iUnion, hC_cov, Set.inter_univ]
  rw [← hD_union, measure_iUnion (disjoint_disjointed _) hD_meas,
    smul_apply, measure_iUnion (disjoint_disjointed _) hD_meas, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← smul_eq_mul, ← ENNReal.smul_def]
  exact measure_isMulInvariant_eq_smul_of_isCompact_closure μ' μ <|
    (isCompact_compactCovering G n).closure.closure_of_subset
      ((disjointed_subset _ n).trans Set.inter_subset_right)

private theorem sigmaCompactSpace_of_isHaarMeasure_of_sigmaFinite {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure] [SigmaFinite m] :
    SigmaCompactSpace G := by
  obtain ⟨k₀, hk₀_comp, hk₀_mem⟩ := exists_compact_mem_nhds (1 : G)
  let k : Set G := closure k₀
  have hk_comp : IsCompact k := hk₀_comp.closure
  have hk_closed : IsClosed k := isClosed_closure
  have hk_mem : k ∈ 𝓝 (1 : G) := mem_of_superset hk₀_mem subset_closure
  have h1k : (1 : G) ∈ k := mem_of_mem_nhds hk_mem
  have hk_pos : 0 < m k := measure_pos_of_nonempty_interior m
    ⟨1, mem_interior_iff_mem_nhds.mpr hk_mem⟩
  let A : Set (Set G) := {t | PairwiseDisjoint t fun x ↦ x • k}
  obtain ⟨M, hM_max⟩ : ∃ M, Maximal (· ∈ A) M := by
    refine zorn_subset A fun c hcA hc_chain ↦
      ⟨⋃ a ∈ c, a, ?_, fun a ha ↦ subset_biUnion_of_mem (u := id) ha⟩
    rintro x hx y hy hxy
    obtain ⟨a, hac, hxa⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨b, hbc, hyb⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨t, htc, hat, hbt⟩ := hc_chain.directedOn a hac b hbc
    exact hcA htc (hat hxa) (hbt hyb) hxy
  have hdj : PairwiseDisjoint M (fun x ↦ x • k) := hM_max.prop
  have hcov : (Set.univ : Set G) ⊆ ⋃ x ∈ M, x • (k * k⁻¹) := by
    intro y _
    by_cases hy : insert y M ∈ A
    · have hym : y ∈ M := hM_max.mem_of_prop_insert hy
      have h1kk : (1 : G) ∈ k * k⁻¹ :=
        by simpa using Set.mul_mem_mul h1k (Set.inv_mem_inv.mpr h1k)
      exact Set.mem_biUnion hym ⟨1, h1kk, mul_one y⟩
    · have hnot : ¬ PairwiseDisjoint (insert y M) (fun x ↦ x • k) := hy
      rw [Set.pairwiseDisjoint_insert, not_and_or] at hnot
      rcases hnot with h1 | h2
      · exact (h1 hdj).elim
      · push Not at h2
        obtain ⟨x, hxM, -, hnd⟩ := h2
        obtain ⟨z, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, hzeq⟩⟩ := Set.not_disjoint_iff.mp hnd
        change x * k₂ = y * k₁ at hzeq
        refine Set.mem_biUnion hxM ⟨k₂ * k₁⁻¹, Set.mul_mem_mul hk₂ (Set.inv_mem_inv.mpr hk₁), ?_⟩
        calc
          x * (k₂ * k₁⁻¹) = (x * k₂) * k₁⁻¹ := by group
          _ = (y * k₁) * k₁⁻¹ := by rw [hzeq]
          _ = y := by group
  have hM_count : M.Countable := by
    let B : ℕ → Set G := spanningSets m
    have hfn_count : ∀ n : ℕ, Set.Countable (Function.support fun i : M ↦ m (B n ∩ (i : G) • k)) :=
      fun n ↦ by
        have hM_meas : ∀ i : M, MeasurableSet (B n ∩ (i : G) • k) := fun i ↦
          (measurableSet_spanningSets m n).inter (hk_closed.smul (i : G)).measurableSet
        have hdj_sub : Pairwise fun i j : M ↦ Disjoint (B n ∩ (i : G) • k) (B n ∩ (j : G) • k) :=
          fun i j hij ↦ (hdj i.2 j.2 (Subtype.val_injective.ne hij)).mono
            Set.inter_subset_right Set.inter_subset_right
        have hsum_lt : ∑' i : M, m (B n ∩ (i : G) • k) < ⊤ :=
          (MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint m hM_meas hdj_sub).trans_lt <|
            (measure_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_left)).trans_lt
              (measure_spanningSets_lt_top m n)
        exact Summable.countable_support_ennreal hsum_lt.ne
    have huniv : (Set.univ : Set M) ⊆
        ⋃ n : ℕ, Function.support fun i : M ↦ m (B n ∩ (i : G) • k) := by
      intro i _
      by_contra h0
      simp only [Set.mem_iUnion, Function.mem_support, not_exists, not_not] at h0
      have hk_zero : m ((i : G) • k) = 0 := by
        have hunion : (i : G) • k = ⋃ n : ℕ, B n ∩ (i : G) • k := by
          rw [← Set.iUnion_inter, iUnion_spanningSets, Set.univ_inter]
        rw [hunion]
        exact measure_iUnion_null h0
      rw [measure_smul] at hk_zero
      exact hk_pos.ne' hk_zero
    have : Countable M := Set.countable_univ_iff.mp ((Set.countable_iUnion hfn_count).mono huniv)
    exact Set.to_countable M
  refine SigmaCompactSpace.of_countable ((fun x ↦ x • (k * k⁻¹)) '' M) (hM_count.image _) ?_ ?_
  · rintro _ ⟨x, -, rfl⟩
    exact (hk_comp.mul hk_comp.inv).smul x
  · rw [Set.sUnion_image]
    exact Set.Subset.antisymm (Set.subset_univ _) hcov

/-- Every $\sigma$-finite unimodular Haar measure `m` on a locally compact Borel group `G` is
inversion-invariant (`m.inv = m`). -/
theorem isInvInvariant_of_isMulRightInvariant_of_sigmaFinite {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] [SigmaFinite m] :
    m.IsInvInvariant := by
  have : SigmaCompactSpace G := sigmaCompactSpace_of_isHaarMeasure_of_sigmaFinite m
  have : IsFiniteMeasureOnCompacts m.inv :=
    ⟨fun K hK ↦ by rw [Measure.inv_apply]; exact hK.inv.measure_lt_top⟩
  refine ⟨?_⟩
  let K₀ : PositiveCompacts G := Classical.arbitrary _
  have hK₀ : m.inv K₀ = m K₀ := by
    rw [Measure.inv_apply]
    exact measure_inv_eq_self_of_isCompact_closure m K₀.isCompact.closure
  have hscale := congrArg (fun ν : Measure G ↦ ν K₀)
    (isMulLeftInvariant_eq_smul_of_sigmaCompactSpace m.inv m)
  rw [hK₀, smul_apply, ENNReal.smul_def, smul_eq_mul] at hscale
  have hpos : 0 < m K₀ := measure_pos_of_nonempty_interior m K₀.interior_nonempty
  have hc : (haarScalarFactor m.inv m : ℝ≥0∞) = 1 :=
    (ENNReal.mul_left_inj hpos.ne' K₀.isCompact.measure_lt_top.ne).mp
      (by rw [one_mul]; exact hscale.symm)
  ext s _hs
  rw [isMulLeftInvariant_eq_smul_of_sigmaCompactSpace m.inv m, smul_apply, ENNReal.smul_def, hc,
    one_smul]

section UnimodularFromLattice

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every left Haar measure `m` on a locally compact Borel group `G` admitting a countable uniform
lattice `Γ` is also right-invariant. -/
theorem isMulRightInvariant_of_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] : m.IsMulRightInvariant := by
  have : SigmaCompactSpace G := sigmaCompactSpace_of_countable_isCocompact Γ
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain Γ
  let μ : Measure G := Measure.haar
  have : HasFundamentalDomain Γ G μ := hF.hasFundamentalDomain μ
  have : μ.IsMulRightInvariant :=
    Subgroup.isMulRightInvariant_of_covolume_lt_top_of_regular Γ μ (hF.covolume_lt_top μ)
  rw [isMulLeftInvariant_eq_smul_of_sigmaCompactSpace m μ]
  infer_instance

/-- Every left Haar measure `m` on a locally compact Borel group `G` admitting a countable uniform
lattice `Γ` is inversion-invariant (`m.inv = m`). -/
theorem isInvInvariant_of_isUniformLattice (Γ : Subgroup G) [Countable Γ]
    [Γ.IsUniformLattice] (m : Measure G) [m.IsHaarMeasure] : m.IsInvInvariant := by
  have : SigmaCompactSpace G := sigmaCompactSpace_of_countable_isCocompact Γ
  have : m.IsMulRightInvariant := isMulRightInvariant_of_isUniformLattice Γ m
  exact isInvInvariant_of_isMulRightInvariant_of_sigmaFinite m

end UnimodularFromLattice

end FeldmanGreenleaf

/-! ### Product-group measurability, unimodular product Haar measures, and Borel transversals -/

section ProdGroups

/-- Inversion invariance transfers to binary product measures `μ.prod ν` whenever `ν` is
`SFinite`. -/
scoped instance instIsInvInvariantMeasureProd {G H : Type*} [MeasurableSpace G] [MeasurableSpace H]
    [Inv G] [Inv H] [MeasurableInv G] [MeasurableInv H] {μ : Measure G} {ν : Measure H}
    [μ.IsInvInvariant] [ν.IsInvInvariant] [SFinite ν] : (μ.prod ν).IsInvInvariant where
  inv_eq_self := by
    change Measure.map (Prod.map Inv.inv Inv.inv) (μ.prod ν) = μ.prod ν
    rw [← Measure.map_prod_map μ ν measurable_inv measurable_inv,
      Measure.map_inv_eq_self μ, Measure.map_inv_eq_self ν]

section ProdAction

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [MeasurableMul G] [MeasurableMul H]

/-- Left multiplication by elements of `G × H` is measurable with respect to the product
$\sigma$-algebra whenever left and right multiplication on `G` and `H` are measurable. -/
theorem measurableConstSMul_prod : MeasurableConstSMul (G × H) (G × H) :=
  inferInstance

/-- Left multiplication by `G × H` preserves the product measure `mG.prod mH` whenever `mG` and `mH`
are left-invariant and `mH` is `SFinite`. -/
theorem smulInvariantMeasure_prod (mG : Measure G) (mH : Measure H) [mG.IsMulLeftInvariant]
    [mH.IsMulLeftInvariant] [SFinite mH] :
    SMulInvariantMeasure (G × H) (G × H) (mG.prod mH) :=
  inferInstance

/-- Right-multiplying any subset `E ⊆ G × H` by `{p}` preserves `mG.prod mH` when `mG` and `mH` are
right-invariant and `mH` is `SFinite`. -/
theorem measure_prod_mul_singleton (mG : Measure G) (mH : Measure H) [mG.IsMulRightInvariant]
    [mH.IsMulRightInvariant] [SFinite mH] (E : Set (G × H)) (p : G × H) :
    (mG.prod mH) (E * {p}) = (mG.prod mH) E :=
  measure_mul_singleton (mG.prod mH) E p

end ProdAction

section ProdSigmaCompact

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [SeparatelyContinuousMul G] [SeparatelyContinuousMul H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]

/-- If `G × H` admits a countable cocompact subgroup `ℒ`, then the first factor `G` is
$\sigma$-compact. -/
theorem sigmaCompactSpace_left_of_countable_isCocompact_prod (ℒ : Subgroup (G × H))
    [Countable ℒ] [ℒ.IsCocompact] : SigmaCompactSpace G := by
  have : SigmaCompactSpace (G × H) := sigmaCompactSpace_of_countable_isCocompact ℒ
  have hsurj : Function.Surjective (Prod.fst : G × H → G) := fun g ↦ ⟨(g, 1), rfl⟩
  exact isSigmaCompact_univ_iff.mp
    (hsurj.range_eq ▸ Set.image_univ.symm ▸ isSigmaCompact_univ.image continuous_fst)

/-- If `G × H` admits a countable cocompact subgroup `ℒ`, then the second factor `H` is
$\sigma$-compact. -/
theorem sigmaCompactSpace_right_of_countable_isCocompact_prod (ℒ : Subgroup (G × H))
    [Countable ℒ] [ℒ.IsCocompact] : SigmaCompactSpace H := by
  have : SigmaCompactSpace (G × H) := sigmaCompactSpace_of_countable_isCocompact ℒ
  have hsurj : Function.Surjective (Prod.snd : G × H → H) := fun h ↦ ⟨(1, h), rfl⟩
  exact isSigmaCompact_univ_iff.mp
    (hsurj.range_eq ▸ Set.image_univ.symm ▸ isSigmaCompact_univ.image continuous_snd)

/-- Any Haar measure `mG` on `G` is $\sigma$-finite whenever `G × H` admits a countable cocompact
subgroup `ℒ`. -/
theorem sigmaFinite_left_of_countable_isCocompact_prod [MeasurableSpace G]
    (ℒ : Subgroup (G × H)) [Countable ℒ] [ℒ.IsCocompact]
    (mG : Measure G) [mG.IsHaarMeasure] : SigmaFinite mG := by
  have : SigmaCompactSpace G := sigmaCompactSpace_left_of_countable_isCocompact_prod ℒ
  infer_instance

/-- Any Haar measure `mH` on `H` is $\sigma$-finite whenever `G × H` admits a countable cocompact
subgroup `ℒ`. -/
theorem sigmaFinite_right_of_countable_isCocompact_prod [MeasurableSpace H]
    (ℒ : Subgroup (G × H)) [Countable ℒ] [ℒ.IsCocompact]
    (mH : Measure H) [mH.IsHaarMeasure] : SigmaFinite mH := by
  have : SigmaCompactSpace H := sigmaCompactSpace_right_of_countable_isCocompact_prod ℒ
  infer_instance

end ProdSigmaCompact

section ProdBorel

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [LocallyCompactSpace G] [LocallyCompactSpace H]
  [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]

section ProdUnimodular

variable (mG : Measure G) (mH : Measure H)
  [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [SigmaFinite mG]
  [mH.IsHaarMeasure] [mH.IsMulRightInvariant] [SigmaFinite mH]

/-- Pointwise inversion of any subset `E ⊆ G × H` preserves `mG.prod mH` when `mG` and `mH` are
$\sigma$-finite unimodular Haar measures on locally compact Borel groups `G` and `H`. -/
theorem measure_prod_inv (E : Set (G × H)) :
    (mG.prod mH) E⁻¹ = (mG.prod mH) E := by
  have : mG.IsInvInvariant := isInvInvariant_of_isMulRightInvariant_of_sigmaFinite mG
  have : mH.IsInvInvariant := isInvInvariant_of_isMulRightInvariant_of_sigmaFinite mH
  exact Measure.measure_inv (mG.prod mH) E

/-- For any subset `E ⊆ G × H` and any `p : G × H`, `(mG.prod mH) (E⁻¹ * {p}) = (mG.prod mH) E`
under $\sigma$-finite unimodular Haar measures `mG` and `mH`. -/
theorem measure_prod_inv_mul_singleton (E : Set (G × H)) (p : G × H) :
    (mG.prod mH) (E⁻¹ * {p}) = (mG.prod mH) E := by
  rw [measure_prod_mul_singleton, measure_prod_inv]

end ProdUnimodular

/-- For any strict left fundamental domain `F` of a countable subgroup `ℒ ≤ G × H` in the product
$\sigma$-algebra and any `p : G × H`, `(mG.prod mH) (F⁻¹ * {p}) = covolume ℒ (G × H) (mG.prod mH)`
under $\sigma$-finite unimodular Haar measures `mG` and `mH`. -/
theorem IsLeftFundamentalDomain.measure_prod_inv_mul_eq_covolume {ℒ : Subgroup (G × H)}
    [Countable ℒ] {F : Set (G × H)} (hF : IsLeftFundamentalDomain ℒ F)
    (mG : Measure G) (mH : Measure H)
    [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [SigmaFinite mG]
    [mH.IsHaarMeasure] [mH.IsMulRightInvariant] [SigmaFinite mH] (p : G × H) :
    (mG.prod mH) (F⁻¹ * {p}) = covolume ℒ (G × H) (mG.prod mH) := by
  rw [measure_prod_inv_mul_singleton, hF.measure_eq_covolume (mG.prod mH)]

/-- Under $\sigma$-finite unimodular Haar measures `mG` and `mH`, every strict right fundamental
domain `F` for a countable subgroup `ℒ ≤ G × H` in the product $\sigma$-algebra has measure equal
to `covolume ℒ (G × H) (mG.prod mH)`. -/
theorem IsRightFundamentalDomain.measure_prod_eq_covolume {ℒ : Subgroup (G × H)}
    [Countable ℒ] {F : Set (G × H)} (hF : IsRightFundamentalDomain ℒ F)
    (mG : Measure G) (mH : Measure H)
    [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [SigmaFinite mG]
    [mH.IsHaarMeasure] [mH.IsMulRightInvariant] [SigmaFinite mH] :
    (mG.prod mH) F = covolume ℒ (G × H) (mG.prod mH) := by
  have hF_left : IsLeftFundamentalDomain ℒ F⁻¹ := (isLeftFundamentalDomain_inv_iff ℒ F).mpr hF
  rw [← measure_prod_inv mG mH F]
  exact hF_left.measure_eq_covolume (mG.prod mH)

/-- **Product-group Feldman–Greenleaf transversal theorem (left form).** Every countable uniform
lattice `ℒ ≤ G × H` in a product of locally compact Borel topological groups `G` and `H` admits a
strict left fundamental domain measurable with respect to `Prod.instMeasurableSpace`. -/
theorem exists_isLeftFundamentalDomain_prod (ℒ : Subgroup (G × H)) [Countable ℒ]
    [ℒ.IsUniformLattice] : ∃ F : Set (G × H), IsLeftFundamentalDomain ℒ F := by
  obtain ⟨K₀, hK₀, hK₀_cov⟩ := Subgroup.IsCocompact.exists_isCompact_coe_mul_eq_univ ℒ
  obtain ⟨O, hO_open, hO_pre⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : ℒ)} : Set ℒ))
  have h1O : (1 : G × H) ∈ O := show (1 : ℒ) ∈ Subtype.val ⁻¹' O from hO_pre ▸ Set.mem_singleton 1
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hVV⟩ :=
    isOpen_prod_iff.mp (hO_open.preimage (continuous_fst.mul continuous_snd.inv)) 1 1
      (by simpa using h1O)
  obtain ⟨VG, VH, hVG, hVH, h1VG, h1VH, hVGH⟩ :=
    isOpen_prod_iff.mp (hV₁.inter hV₂) 1 1 ⟨h1V₁, h1V₂⟩
  obtain ⟨CG, hCG_comp, hCG_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨CH, hCH_comp, hCH_nhds⟩ := exists_compact_mem_nhds (1 : H)
  let UG : Set G := VG ∩ interior CG
  let UH : Set H := VH ∩ interior CH
  let U : Set (G × H) := UG ×ˢ UH
  have hUG_open : IsOpen UG := hVG.inter isOpen_interior
  have hUH_open : IsOpen UH := hVH.inter isOpen_interior
  refine exists_isLeftFundamentalDomain_aux ℒ hK₀ hK₀_cov (hUG_open.prod hUH_open)
    ⟨⟨h1VG, mem_interior_iff_mem_nhds.mpr hCG_nhds⟩,
      ⟨h1VH, mem_interior_iff_mem_nhds.mpr hCH_nhds⟩⟩
    ((hCG_comp.prod hCH_comp).closure_of_subset
      (Set.prod_mono (Set.inter_subset_right.trans interior_subset)
        (Set.inter_subset_right.trans interior_subset))) ?_ fun ℓ z ↦ ?_
  · rintro p ⟨⟨u₁, hu₁, u₂, hu₂, hmul_eq⟩, hℓ⟩
    change u₁ * u₂ = p at hmul_eq
    subst p
    have hu₂U : u₂⁻¹ ∈ U := Set.mem_inv.mp hu₂
    have hu₁V : u₁ ∈ V₁ ∩ V₂ := hVGH ⟨hu₁.1.1, hu₁.2.1⟩
    have hu₂V : u₂⁻¹ ∈ V₁ ∩ V₂ := hVGH ⟨hu₂U.1.1, hu₂U.2.1⟩
    have huO : (u₁, u₂⁻¹) ∈ (fun q : (G × H) × (G × H) ↦ q.1 * q.2⁻¹) ⁻¹' O :=
      hVV ⟨hu₁V.1, hu₂V.2⟩
    change u₁ * (u₂⁻¹)⁻¹ ∈ O at huO
    rw [inv_inv] at huO
    have hℓ1 : (⟨u₁ * u₂, hℓ⟩ : ℒ) ∈ ({(1 : ℒ)} : Set ℒ) := hO_pre ▸ huO
    exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hℓ1))
  · have hrect : (ℓ : G × H) • (U * {z}) =
        ((Homeomorph.smul (ℓ : G × H).1) '' ((Homeomorph.mulRight z.1) '' UG)) ×ˢ
          ((Homeomorph.smul (ℓ : G × H).2) '' ((Homeomorph.mulRight z.2) '' UH)) := by
      ext ⟨x, y⟩
      simp only [U, Set.mem_smul_set, Set.mem_mul, Set.mem_prod, Set.mem_singleton_iff,
        Set.mem_image, Homeomorph.smul_apply, Homeomorph.coe_mulRight, smul_eq_mul, Prod.ext_iff,
        Prod.fst_mul, Prod.snd_mul]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨u₁, u₂⟩, ⟨hu₁, hu₂⟩, ⟨z₁, z₂⟩, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
        exact ⟨⟨u₁ * z.1, ⟨u₁, hu₁, rfl⟩, rfl⟩, ⟨u₂ * z.2, ⟨u₂, hu₂, rfl⟩, rfl⟩⟩
      · rintro ⟨⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, ⟨_, ⟨u₂, hu₂, rfl⟩, rfl⟩⟩
        exact ⟨(u₁ * z.1, u₂ * z.2), ⟨(u₁, u₂), ⟨hu₁, hu₂⟩, (z.1, z.2), ⟨rfl, rfl⟩, rfl, rfl⟩,
          rfl, rfl⟩
    rw [hrect]
    exact (((Homeomorph.smul (ℓ : G × H).1).isOpenMap _
      ((Homeomorph.mulRight z.1).isOpenMap UG hUG_open)).measurableSet).prod
      (((Homeomorph.smul (ℓ : G × H).2).isOpenMap _
        ((Homeomorph.mulRight z.2).isOpenMap UH hUH_open)).measurableSet)

/-- **Product-group Feldman–Greenleaf transversal theorem (right form).** Every countable uniform
lattice `ℒ ≤ G × H` in a product of locally compact Borel topological groups `G` and `H` admits a
strict right fundamental domain measurable with respect to `Prod.instMeasurableSpace`. -/
theorem exists_isRightFundamentalDomain_prod (ℒ : Subgroup (G × H)) [Countable ℒ]
    [ℒ.IsUniformLattice] : ∃ F : Set (G × H), IsRightFundamentalDomain ℒ F := by
  obtain ⟨F, hF⟩ := exists_isLeftFundamentalDomain_prod ℒ
  exact ⟨F⁻¹, (isRightFundamentalDomain_inv_iff ℒ F).mpr hF⟩

end ProdBorel

end ProdGroups

/-! ### Siegel's subset fundamental domain lemma -/

section SiegelSubset

/-- **Siegel's subset fundamental domain reduction.** Given any strict left fundamental domain `F₀`
for a countable discrete subgroup `Γ` of a `T₁` topological group `G` with measurable left
translations, every measurable relatively compact subset `U ⊆ G` satisfying `(Γ : Set G) * U = univ`
contains a strict left fundamental domain `F ⊆ U` for `Γ`. -/
theorem IsLeftFundamentalDomain.exists_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] [MeasurableSpace G] [MeasurableConstSMul G G]
    {Γ : Subgroup G} [Countable Γ] [DiscreteTopology Γ] {F₀ : Set G}
    (hF₀ : IsLeftFundamentalDomain Γ F₀) {U : Set G} (hU_meas : MeasurableSet U)
    (hU_comp : IsCompact (closure U)) (hU_cov : (Γ : Set G) * U = Set.univ) :
    ∃ F ⊆ U, IsLeftFundamentalDomain Γ F := by
  have hΓU_fin : {γ : Γ | (U ∩ (γ : G) • F₀).Nonempty}.Finite :=
    (Γ.finite_transporter hF₀.isCompact_closure hU_comp).subset fun _ ⟨x, hxU, hxF₀⟩ ↦
      ⟨x, Set.smul_set_mono subset_closure hxF₀, subset_closure hxU⟩
  classical
  let s : Finset Γ := hΓU_fin.toFinset
  let n : ℕ := s.card
  let γ : Fin n → Γ := fun k ↦ (s.equivFin.symm k : Γ)
  let Fsub : Fin n → Set G := fun k ↦ F₀ ∩ ((γ k : G)⁻¹ • U)
  have hFsub_meas : ∀ k : Fin n, MeasurableSet (Fsub k) := fun k ↦
    hF₀.measurableSet.inter (hU_meas.const_smul (γ k : G)⁻¹)
  have hF₀_cov : F₀ ⊆ ⋃ k : Fin n, Fsub k := fun x hxF₀ ↦ by
    obtain ⟨g, hg, u, hu, hgu⟩ := Set.mem_mul.mp (hU_cov ▸ Set.mem_univ x)
    let δ : Γ := ⟨g⁻¹, Γ.inv_mem hg⟩
    have hδs : δ ∈ s := hΓU_fin.mem_toFinset.mpr
      ⟨u, hu, x, hxF₀, show g⁻¹ * x = u by rw [← hgu]; group⟩
    let k : Fin n := s.equivFin ⟨δ, hδs⟩
    have hγk : γ k = δ := by simp [γ, k]
    refine Set.mem_iUnion.mpr ⟨k, hxF₀, u, hu, ?_⟩
    change (γ k : G)⁻¹ * u = x
    rw [hγk]
    simpa [δ] using hgu
  let T : Fin n → Set G := fun k ↦ ⋃ δ : Γ, (δ : G) • Fsub k
  have hT_meas : ∀ k : Fin n, MeasurableSet (T k) := fun k ↦
    MeasurableSet.iUnion fun δ ↦ (hFsub_meas k).const_smul (δ : G)
  have hT_inv : ∀ (k : Fin n) (δ : Γ) (z : G), (δ : G) • z ∈ T k ↔ z ∈ T k := fun k δ z ↦ by
    simp only [T, Set.mem_iUnion]
    refine ⟨fun ⟨α, w, hw, hwx⟩ ↦ ⟨δ⁻¹ * α, w, hw, ?_⟩,
      fun ⟨α, w, hw, hwx⟩ ↦ ⟨δ * α, w, hw, ?_⟩⟩
    · change (δ : G)⁻¹ * (α : G) * w = z
      change (α : G) * w = (δ : G) * z at hwx
      rw [mul_assoc, hwx, inv_mul_cancel_left]
    · change (δ : G) * (α : G) * w = (δ : G) * z
      change (α : G) * w = z at hwx
      rw [mul_assoc, hwx]
  have hDT_inv : ∀ (k : Fin n) (δ : Γ) (z : G),
      (δ : G) • z ∈ disjointed T k ↔ z ∈ disjointed T k := fun k δ z ↦ by
    simp only [disjointed_eq_inter_compl, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      hT_inv]
  let F : Set G := ⋃ k : Fin n, ((γ k : G) • Fsub k) ∩ disjointed T k
  have hFU_sub : F ⊆ U := Set.iUnion_subset fun k ↦
    Set.inter_subset_left.trans <| by
      rintro _ ⟨x, ⟨-, u, hu, hux⟩, rfl⟩
      change (γ k : G) * x ∈ U
      change (γ k : G)⁻¹ * u = x at hux
      rwa [← hux, mul_inv_cancel_left]
  have hF_meas : MeasurableSet F := MeasurableSet.iUnion fun k ↦
    ((hFsub_meas k).const_smul (γ k : G)).inter (measurableSet_disjointed_fin hT_meas k)
  have hF_comp : IsCompact (closure F) :=
    hU_comp.of_isClosed_subset isClosed_closure (closure_mono hFU_sub)
  have hF_cov : (Γ : Set G) * F = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
    obtain ⟨g₀, hg₀, x₀, hx₀, rfl⟩ := Set.mem_mul.mp (hF₀.coe_mul_eq_univ ▸ Set.mem_univ z)
    obtain ⟨k₀, hxk₀⟩ := Set.mem_iUnion.mp (hF₀_cov hx₀)
    have hzT : g₀ * x₀ ∈ ⋃ k : Fin n, T k :=
      Set.mem_iUnion.mpr ⟨k₀, Set.mem_iUnion.mpr ⟨⟨g₀, hg₀⟩, x₀, hxk₀, rfl⟩⟩
    rw [← iUnion_disjointed] at hzT
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzT
    obtain ⟨δ, hδF⟩ := Set.mem_iUnion.mp (disjointed_subset T k hzk)
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hδF
    let w : G := ((γ k * δ⁻¹ : Γ) : G) * (g₀ * x₀)
    have hw1 : w ∈ (γ k : G) • Fsub k :=
      ⟨(δ : G)⁻¹ • (g₀ * x₀), hδF, by simp [w, mul_assoc]⟩
    have hw2 : w ∈ disjointed T k := by
      change ((γ k * δ⁻¹ : Γ) : G) • (g₀ * x₀) ∈ disjointed T k
      exact (hDT_inv k (γ k * δ⁻¹) (g₀ * x₀)).mpr hzk
    refine ⟨((δ * (γ k)⁻¹ : Γ) : G), (δ * (γ k)⁻¹).2, w, Set.mem_iUnion.mpr ⟨k, hw1, hw2⟩, ?_⟩
    simp [w, mul_assoc]
  refine ⟨F, hFU_sub, hF_meas, hF_comp, hF_cov, fun δ₁ δ₂ hne ↦ ?_⟩
  rcases hne with ⟨x, ⟨a₁, ha₁, b₁, rfl, rfl⟩, ⟨a₂, ha₂, b₂, rfl, hxeq⟩⟩
  change a₂ * (δ₂ : G) = a₁ * (δ₁ : G) at hxeq
  obtain ⟨k₁, hk₁W, hk₁D⟩ := Set.mem_iUnion.mp (Set.mem_inv.mp ha₁)
  obtain ⟨k₂, hk₂W, hk₂D⟩ := Set.mem_iUnion.mp (Set.mem_inv.mp ha₂)
  have hy_eq : ((δ₂⁻¹ : Γ) : G) • a₂⁻¹ = ((δ₁⁻¹ : Γ) : G) • a₁⁻¹ := by
    change (δ₂ : G)⁻¹ * a₂⁻¹ = (δ₁ : G)⁻¹ * a₁⁻¹
    calc
      (δ₂ : G)⁻¹ * a₂⁻¹ = (a₂ * (δ₂ : G))⁻¹ := by group
      _ = (a₁ * (δ₁ : G))⁻¹ := by rw [hxeq]
      _ = (δ₁ : G)⁻¹ * a₁⁻¹ := by group
  have hk_eq : k₁ = k₂ := (disjoint_disjointed T).eq <| Set.not_disjoint_iff.mpr
    ⟨((δ₁⁻¹ : Γ) : G) • a₁⁻¹, (hDT_inv k₁ δ₁⁻¹ a₁⁻¹).mpr hk₁D,
      hy_eq ▸ (hDT_inv k₂ δ₂⁻¹ a₂⁻¹).mpr hk₂D⟩
  subst hk_eq
  rcases hk₁W with ⟨y₁, hy₁, hy₁eq⟩
  rcases hk₂W with ⟨y₂, hy₂, hy₂eq⟩
  change (γ k₁ : G) * y₁ = a₁⁻¹ at hy₁eq
  change (γ k₁ : G) * y₂ = a₂⁻¹ at hy₂eq
  have hmem₁ : ((δ₁⁻¹ : Γ) : G) • a₁⁻¹ ∈ ((δ₁⁻¹ * γ k₁ : Γ) : G) • F₀ :=
    ⟨y₁, hy₁.1, by
      change (δ₁ : G)⁻¹ * (γ k₁ : G) * y₁ = (δ₁ : G)⁻¹ * a₁⁻¹
      rw [mul_assoc, hy₁eq]⟩
  have hmem₂ : ((δ₁⁻¹ : Γ) : G) • a₁⁻¹ ∈ ((δ₂⁻¹ * γ k₁ : Γ) : G) • F₀ := by
    rw [← hy_eq]
    exact ⟨y₂, hy₂.1, by
      change (δ₂ : G)⁻¹ * (γ k₁ : G) * y₂ = (δ₂ : G)⁻¹ * a₂⁻¹
      rw [mul_assoc, hy₂eq]⟩
  have hprod_eq : δ₁⁻¹ * γ k₁ = δ₂⁻¹ * γ k₁ := by
    by_contra hne_prod
    exact Set.disjoint_left.mp (hF₀.pairwise_disjoint_smul hne_prod) hmem₁ hmem₂
  exact inv_injective (mul_right_cancel hprod_eq)

/-- **Siegel's subset fundamental domain lemma.** For any countable uniform lattice `Γ` in a
locally compact Hausdorff Borel group `G`, every measurable relatively compact set `U ⊆ G`
satisfying `(Γ : Set G) * U = Set.univ` contains a strict left fundamental domain `F ⊆ U` for
`Γ`. -/
theorem exists_isLeftFundamentalDomain_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] [Γ.IsUniformLattice] {U : Set G} (hU_meas : MeasurableSet U)
    (hU_comp : IsCompact (closure U)) (hU_cov : (Γ : Set G) * U = Set.univ) :
    ∃ F ⊆ U, IsLeftFundamentalDomain Γ F := by
  obtain ⟨F₀, hF₀⟩ := exists_isLeftFundamentalDomain Γ
  exact hF₀.exists_subset hU_meas hU_comp hU_cov

/-- **Product-group Siegel's subset fundamental domain lemma.** For any countable uniform lattice
`ℒ ≤ G × H` in a product of locally compact Hausdorff Borel groups `G` and `H` equipped with the
product $\sigma$-algebra, every measurable relatively compact set `U ⊆ G × H` satisfying
`(ℒ : Set (G × H)) * U = Set.univ` contains a strict left fundamental domain `F ⊆ U` for `ℒ`. -/
theorem exists_isLeftFundamentalDomain_subset_prod {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [LocallyCompactSpace G] [LocallyCompactSpace H] [T2Space G] [T2Space H]
    [MeasurableSpace G] [MeasurableSpace H] [BorelSpace G] [BorelSpace H]
    (ℒ : Subgroup (G × H)) [Countable ℒ] [ℒ.IsUniformLattice] {U : Set (G × H)}
    (hU_meas : MeasurableSet U) (hU_comp : IsCompact (closure U))
    (hU_cov : (ℒ : Set (G × H)) * U = Set.univ) :
    ∃ F ⊆ U, IsLeftFundamentalDomain ℒ F := by
  obtain ⟨F₀, hF₀⟩ := exists_isLeftFundamentalDomain_prod ℒ
  exact hF₀.exists_subset hU_meas hU_comp hU_cov

end SiegelSubset

end Papers.arxiv_2107_04760
