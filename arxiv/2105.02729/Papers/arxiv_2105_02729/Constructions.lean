module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najmeh Khajoei, "Unified dynamical systems
   on coarse spaces", arXiv:2105.02729v1, https://arxiv.org/abs/2105.02729. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02729.CoarseDynamicalSystem
public import PaperLib.Topology.Coarse.Coproduct
public import PaperLib.Topology.Coarse.PowerHyperspace
public import Mathlib.Data.ZMod.Basic

/-!
# Coproducts, Products, and Set-Valued Coarse Dynamical Systems

This module formalizes binary coproducts, binary products, and full-powerset set-valued
constructions of coarse dynamical systems, together with their preservation of coarse conjugacy
and concrete unified dynamical-system witnesses, from Najmeh Khajoei, *Unified dynamical systems
on coarse spaces* (`arXiv:2105.02729v1`, 2021), under standard Lean axioms.

## Main declarations

- **Disjoint-union coarse-group counterexample**: `isLeftGroupCoarse_zmod2_top_and_unit_bot`,
  `not_exists_isLeftGroupCoarse_sum_of_nontrivial_top_bot`,
  `not_exists_isLeftGroupCoarse_sum_zmod2_unit`,
  `not_exists_isLeftGroupCoarse_sum_mul_zmod2_unit`.
- **Coproduct of coarse dynamical systems**: `CoarseDynamicalSystem.coprod`,
  `CoarseDynamicalSystem.coprod_evol`, `CoarseDynamicalSystem.coprod_evol_inl`,
  `CoarseDynamicalSystem.coprod_evol_inr`, `CoarseDynamicalSystem.coprod_evol_comp`,
  `CoarseDynamicalSystem.coarseOrbit_coprod_inl`, `CoarseDynamicalSystem.coarseOrbit_coprod_inr`,
  `IsCoarseConjugate.coprod`, `CoarseConjugate.coprod`.
- **Product of coarse dynamical systems**: `CoarseDynamicalSystem.prod`,
  `CoarseDynamicalSystem.prod_evol`, `CoarseDynamicalSystem.prod_evol_apply`,
  `CoarseDynamicalSystem.coarseOrbit_prod`, `IsCoarseConjugate.prod`, `CoarseConjugate.prod`.
- **Set-valued coarse dynamical systems**: `CoarseDynamicalSystem.setValued`,
  `CoarseDynamicalSystem.setValued_evol`, `CoarseDynamicalSystem.setValued_evol_apply`,
  `CoarseDynamicalSystem.setValued_evol_singleton`, `CoarseDynamicalSystem.setValued_evol_comp`,
  `CoarseDynamicalSystem.setValued_evol_one`, `intertwining_powerset_iff`,
  `isCoarseConjugate_setValued_iff`, `IsCoarseConjugate.setValued`, `CoarseConjugate.setValued`.
- **Concrete unified dynamical-system witnesses**: `realStepTranslationSystem`, `mulTwoEquiv`,
  `isAsymorphism_mulTwoEquiv`, `isCoarseConjugate_realStepTranslation_one_two`,
  `isCoarseConjugate_intTranslation_neg`, `coprodIntRealSystem`, `prodIntRealSystem`,
  `setValuedRealSystem`, `isCoarseConjugate_coprod_int_real`, `isCoarseConjugate_prod_int_real`,
  `isCoarseConjugate_setValued_real`.

## Source correspondence

- Definition 3.7 (`main.tex:297-299`): disjoint-union map `Sum.map` and `Equiv.sumCongr`,
  `CoarseDynamicalSystem.coprod_evol_inl`, `CoarseDynamicalSystem.coprod_evol_inr`.
- Remark 3.8 (`main.tex:301-306`): componentwise product group multiplication `G₁ × G₂` with
  product coarse group structure `IsLeftGroupCoarse.prod`, contrasted with the literal disjoint
  union `CoarseSpace.sum` via `not_exists_isLeftGroupCoarse_sum_zmod2_unit`.
- Theorem 3.9 (`\label{n15}`, `main.tex:308-318`): repaired as `CoarseDynamicalSystem.coprod`
  (with state space `M₁ ⊕ M₂` carrying `CoarseSpace.sum` and time group `G₁ × G₂` carrying
  `Prod.instCoarseSpace` and `IsLeftGroupCoarse.prod`), `CoarseDynamicalSystem.coprod_evol_comp`.
- Theorem 3.10 (`\label{n16}`, `main.tex:320-336`): repaired as `IsCoarseConjugate.coprod` and
  `CoarseConjugate.coprod`.
- Remark 3.11 (`main.tex:337-340`): `CoarseDynamicalSystem.prod`, `IsCoarseConjugate.prod`,
  `CoarseConjugate.prod`.
- Definition 3.16 (`main.tex:362-368`): `CoarseDynamicalSystem.setValued`,
  `CoarseDynamicalSystem.setValued_evol`, `CoarseDynamicalSystem.setValued_evol_apply`,
  `CoarseDynamicalSystem.setValued_evol_comp`, `CoarseDynamicalSystem.setValued_evol_one`.
- Theorem 3.17 (`main.tex:371-378`): `intertwining_powerset_iff`,
  `isCoarseConjugate_setValued_iff`, `IsCoarseConjugate.setValued`, `CoarseConjugate.setValued`.

## Formalization Notes

- In Remark 3.8 and Theorems 3.9–3.10 (`main.tex:300-336`), the paper denotes pairs
  `((1, g₁), (2, g̃₁))` with componentwise multiplication as a disjoint union `G ⊔ G̃` and invokes
  Definition 2.3 (`\label{n14}`, coproduct coarse structure) on `G ⊔ G̃`. However, the literal
  coproduct coarse structure `CoarseSpace.sum` on `G₁ ⊕ G₂` does not admit any compatible left
  coarse group structure in general, even for two genuine left coarse groups `(ZMod 2, ⊤)` and
  `(Unit, ⊥)` (`isLeftGroupCoarse_zmod2_top_and_unit_bot`,
  `not_exists_isLeftGroupCoarse_sum_zmod2_unit`). Using the direct product left coarse group
  `(G₁ × G₂, Prod.instCoarseSpace, IsLeftGroupCoarse.prod)`—which matches the componentwise
  multiplication written in Remark 3.8—repairs Theorems 3.9 and 3.10 sharply while keeping the
  coproduct coarse space `(M₁ ⊕ M₂, CoarseSpace.sum)` on states (`CoarseDynamicalSystem.coprod`,
  `IsCoarseConjugate.coprod`).
-/

public section

namespace Papers.arxiv_2105_02729

open CoarseSpace Set

universe u v u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

/-! ### 1. Disjoint-Union Coarse-Group Counterexample -/

section DisjointUnionCounterexample

/-- Standing-hypothesis non-vacuity for the disjoint-union coarse-group counterexample:
`(Multiplicative (ZMod 2), ⊤)` and `(Unit, ⊥)` are genuine left coarse groups, and `(ZMod 2, ⊤)`
is a genuine left additive coarse group. -/
theorem isLeftGroupCoarse_zmod2_top_and_unit_bot :
    @IsLeftGroupCoarse (Multiplicative (ZMod 2)) _ ⊤ ∧
      @IsLeftAddGroupCoarse (ZMod 2) _ ⊤ ∧
      @IsLeftGroupCoarse Unit _ ⊥ :=
  ⟨isLeftGroupCoarse_top (Multiplicative (ZMod 2)),
    isLeftAddGroupCoarse_top (ZMod 2),
    isLeftGroupCoarse_bot Unit⟩

/-- General obstruction to equipping a coproduct coarse space with a compatible left coarse group
structure: if `X` is nontrivial with the indiscrete coarse structure `⊤` and `Y` is nonempty with
the discrete coarse structure `⊥`, then no `Group (X ⊕ Y)` makes `CoarseSpace.sum ⊤ ⊥` a left
coarse group. -/
theorem not_exists_isLeftGroupCoarse_sum_of_nontrivial_top_bot
    (X : Type u) (Y : Type v) [Nontrivial X] [Nonempty Y] :
    ¬ ∃ (_ : Group (X ⊕ Y)),
      @IsLeftGroupCoarse (X ⊕ Y) _ (CoarseSpace.sum (⊤ : CoarseSpace X) (⊥ : CoarseSpace Y)) := by
  rintro ⟨hGrp, hLGC⟩
  let _ : CoarseSpace X := ⊤
  let _ : CoarseSpace Y := ⊥
  let _ : CoarseSpace (X ⊕ Y) := CoarseSpace.sum (⊤ : CoarseSpace X) (⊥ : CoarseSpace Y)
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let E : SetRel (X ⊕ Y) (X ⊕ Y) := sumEntourage (Set.univ : SetRel X X) (SetRel.id : SetRel Y Y)
  have hE : IsControlled E :=
    isControlled_sumEntourage (isControlled_top Set.univ) isControlled_id
  have hL : IsControlled (leftTranslateRel E) := hLGC.left_mul_controlled hE
  obtain ⟨E₁, E₂, _, hE₂, hEq⟩ := isControlled_sum_iff.mp hL
  have hE₂sub : E₂ ⊆ SetRel.id := isControlled_bot_iff.mp hE₂
  let g : X ⊕ Y := Sum.inr y₀ * (Sum.inl x₀)⁻¹
  have hpair : (Sum.inl x₀, Sum.inl x₁) ∈ E := mem_sumEntourage_inl_inl.mpr (Set.mem_univ _)
  have hmem : (g * Sum.inl x₀, g * Sum.inl x₁) ∈ sumEntourage E₁ E₂ := by
    rw [← hEq, mem_leftTranslateRel_iff]
    exact ⟨g, (Sum.inl x₀, Sum.inl x₁), hpair, rfl⟩
  have hmul₀ : g * Sum.inl x₀ = Sum.inr y₀ := by
    simp [g]
  rw [hmul₀] at hmem
  rcases mem_sumEntourage_iff.mp hmem with ⟨a₁, a₂, _, hcontra⟩ | ⟨b₁, b₂, hb, hpairEq⟩
  · exact Sum.inr_ne_inl (Prod.mk.inj hcontra).1
  · obtain ⟨hb₁, hb₂⟩ := Prod.mk.inj hpairEq
    have hby : b₁ = y₀ := Sum.inr.inj hb₁.symm
    have heq_b : b₁ = b₂ := hE₂sub hb
    have hmul₁ : g * Sum.inl x₁ = Sum.inr y₀ := by
      rw [hb₂, ← heq_b, hby]
    have hcancel : Sum.inl x₁ = (Sum.inl x₀ : X ⊕ Y) :=
      mul_left_cancel (hmul₁.trans hmul₀.symm)
    exact hne (Sum.inl.inj hcancel).symm

/-- Concrete counterexample on `ZMod 2 ⊕ Unit`: there is no `Group (ZMod 2 ⊕ Unit)` instance for
which `CoarseSpace.sum (⊤ : CoarseSpace (ZMod 2)) (⊥ : CoarseSpace Unit)` satisfies
`IsLeftGroupCoarse (ZMod 2 ⊕ Unit)`. -/
theorem not_exists_isLeftGroupCoarse_sum_zmod2_unit :
    ¬ ∃ (_ : Group (ZMod 2 ⊕ Unit)),
      @IsLeftGroupCoarse (ZMod 2 ⊕ Unit) _
        (CoarseSpace.sum (⊤ : CoarseSpace (ZMod 2)) (⊥ : CoarseSpace Unit)) :=
  not_exists_isLeftGroupCoarse_sum_of_nontrivial_top_bot (ZMod 2) Unit

/-- Multiplicative variant of the counterexample on `Multiplicative (ZMod 2) ⊕ Unit`, where both
summands carry genuine multiplicative `IsLeftGroupCoarse` structures. -/
theorem not_exists_isLeftGroupCoarse_sum_mul_zmod2_unit :
    ¬ ∃ (_ : Group (Multiplicative (ZMod 2) ⊕ Unit)),
      @IsLeftGroupCoarse (Multiplicative (ZMod 2) ⊕ Unit) _
        (CoarseSpace.sum (⊤ : CoarseSpace (Multiplicative (ZMod 2))) (⊥ : CoarseSpace Unit)) :=
  not_exists_isLeftGroupCoarse_sum_of_nontrivial_top_bot (Multiplicative (ZMod 2)) Unit

end DisjointUnionCounterexample

/-! ### 2. Coproduct of Coarse Dynamical Systems and Conjugacy Preservation -/

section CoproductSystems

variable {M₁ : Type u₁} {G₁ : Type v₁} {M₂ : Type u₂} {G₂ : Type v₂}
variable {M₃ : Type u₃} {G₃ : Type v₃} {M₄ : Type u₄} {G₄ : Type v₄}
variable [CoarseSpace M₁] [Group G₁] [CoarseSpace G₁] [IsLeftGroupCoarse G₁]
variable [CoarseSpace M₂] [Group G₂] [CoarseSpace G₂] [IsLeftGroupCoarse G₂]
variable [CoarseSpace M₃] [Group G₃] [CoarseSpace G₃] [IsLeftGroupCoarse G₃]
variable [CoarseSpace M₄] [Group G₄] [CoarseSpace G₄] [IsLeftGroupCoarse G₄]

/-- The **coproduct coarse dynamical system** of `S₁` and `S₂`: the state space is the disjoint
union `M₁ ⊕ M₂` with the coproduct coarse structure `CoarseSpace.sum`, the coarse time group is
the direct product `G₁ × G₂` with `Prod.instCoarseSpace` and `IsLeftGroupCoarse.prod`, and
`(g₁, g₂)` acts by `Equiv.sumCongr (S₁.evol g₁) (S₂.evol g₂)`. -/
def CoarseDynamicalSystem.coprod (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) :
    CoarseDynamicalSystem (M₁ ⊕ M₂) (G₁ × G₂) where
  nonempty := let ⟨m₁⟩ := S₁.nonempty; ⟨Sum.inl m₁⟩
  evol g := Equiv.sumCongr (S₁.evol g.1) (S₂.evol g.2)
  isAsymorphism_evol g := (S₁.isAsymorphism_evol g.1).sumCongr (S₂.isAsymorphism_evol g.2)
  evol_mul g₁ g₂ m := by
    cases m with
    | inl m₁ => exact congrArg Sum.inl (S₁.evol_mul g₁.1 g₂.1 m₁)
    | inr m₂ => exact congrArg Sum.inr (S₂.evol_mul g₁.2 g₂.2 m₂)
  evol_one := by
    ext m
    cases m with
    | inl m₁ => exact congrArg Sum.inl (S₁.evol_one_apply m₁)
    | inr m₂ => exact congrArg Sum.inr (S₂.evol_one_apply m₂)

/-- Evolution equivalence of `CoarseDynamicalSystem.coprod`. -/
@[simp]
theorem CoarseDynamicalSystem.coprod_evol (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g : G₁ × G₂) :
    (S₁.coprod S₂).evol g = Equiv.sumCongr (S₁.evol g.1) (S₂.evol g.2) := by
  rfl

/-- Evaluation of `CoarseDynamicalSystem.coprod` on the left summand. -/
theorem CoarseDynamicalSystem.coprod_evol_inl (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g : G₁ × G₂) (m₁ : M₁) :
    (S₁.coprod S₂).evol g (Sum.inl m₁) = Sum.inl (S₁.evol g.1 m₁) := by
  rfl

/-- Evaluation of `CoarseDynamicalSystem.coprod` on the right summand. -/
theorem CoarseDynamicalSystem.coprod_evol_inr (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g : G₁ × G₂) (m₂ : M₂) :
    (S₁.coprod S₂).evol g (Sum.inr m₂) = Sum.inr (S₂.evol g.2 m₂) := by
  rfl

/-- Composition of coproduct evolution operators acts componentwise via `Sum.map`. -/
theorem CoarseDynamicalSystem.coprod_evol_comp (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g₁ g₂ : G₁ × G₂) :
    ((S₁.coprod S₂).evol g₁ : M₁ ⊕ M₂ → M₁ ⊕ M₂) ∘
        ((S₁.coprod S₂).evol g₂ : M₁ ⊕ M₂ → M₁ ⊕ M₂) =
      Sum.map (S₁.evol (g₁.1 * g₂.1)) (S₂.evol (g₁.2 * g₂.2)) := by
  funext m
  cases m with
  | inl m₁ => exact congrArg Sum.inl (S₁.evol_mul g₁.1 g₂.1 m₁)
  | inr m₂ => exact congrArg Sum.inr (S₂.evol_mul g₁.2 g₂.2 m₂)

/-- The coarse orbit of `Sum.inl m₁` in `S₁.coprod S₂` is the left image of `S₁.coarseOrbit m₁`. -/
theorem CoarseDynamicalSystem.coarseOrbit_coprod_inl (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (m₁ : M₁) :
    (S₁.coprod S₂).coarseOrbit (Sum.inl m₁) = Sum.inl '' S₁.coarseOrbit m₁ := by
  ext x
  simp only [mem_coarseOrbit_iff, mem_image]
  constructor
  · rintro ⟨⟨g₁, _⟩, rfl⟩
    exact ⟨S₁.evol g₁ m₁, ⟨g₁, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g₁, rfl⟩, rfl⟩
    exact ⟨(g₁, 1), rfl⟩

/-- The coarse orbit of `Sum.inr m₂` in `S₁.coprod S₂` is the right image of `S₂.coarseOrbit m₂`. -/
theorem CoarseDynamicalSystem.coarseOrbit_coprod_inr (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (m₂ : M₂) :
    (S₁.coprod S₂).coarseOrbit (Sum.inr m₂) = Sum.inr '' S₂.coarseOrbit m₂ := by
  ext x
  simp only [mem_coarseOrbit_iff, mem_image]
  constructor
  · rintro ⟨⟨_, g₂⟩, rfl⟩
    exact ⟨S₂.evol g₂ m₂, ⟨g₂, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨g₂, rfl⟩, rfl⟩
    exact ⟨(1, g₂), rfl⟩

/-- Coproducts preserve `(f, h)`-coarse conjugacy: if `(f, h)` conjugates `S₁` to `S₂` and
`(k, l)` conjugates `S₃` to `S₄`, then `(Equiv.sumCongr f k, MulEquiv.prodCongr h l)` conjugates
`S₁.coprod S₃` to `S₂.coprod S₄`. -/
theorem IsCoarseConjugate.coprod {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    {S₄ : CoarseDynamicalSystem M₄ G₄} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} {k : M₃ ≃ M₄} {l : G₃ ≃* G₄}
    (hc₁ : IsCoarseConjugate S₁ S₂ f h) (hc₂ : IsCoarseConjugate S₃ S₄ k l) :
    IsCoarseConjugate (S₁.coprod S₃) (S₂.coprod S₄)
      (Equiv.sumCongr f k) (MulEquiv.prodCongr h l) := by
  rw [isCoarseConjugate_iff]
  refine ⟨hc₁.isAsymorphism_space.sumCongr hc₂.isAsymorphism_space, ?_, fun g m ↦ ?_⟩
  · have hEq : (MulEquiv.prodCongr h l).toEquiv = Equiv.prodCongr h.toEquiv l.toEquiv := rfl
    rw [hEq]
    exact hc₁.isAsymorphism_group.prodCongr hc₂.isAsymorphism_group
  · cases m with
    | inl m₁ => exact congrArg Sum.inl (hc₁.equivariant g.1 m₁)
    | inr m₃ => exact congrArg Sum.inr (hc₂.equivariant g.2 m₃)

/-- Coproducts preserve the coarse conjugacy relation. -/
theorem CoarseConjugate.coprod {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    {S₄ : CoarseDynamicalSystem M₄ G₄}
    (hc₁ : CoarseConjugate S₁ S₂) (hc₂ : CoarseConjugate S₃ S₄) :
    CoarseConjugate (S₁.coprod S₃) (S₂.coprod S₄) := by
  obtain ⟨f, h, hfh⟩ := coarseConjugate_def S₁ S₂ |>.mp hc₁
  obtain ⟨k, l, hkl⟩ := coarseConjugate_def S₃ S₄ |>.mp hc₂
  exact (coarseConjugate_def _ _).mpr ⟨Equiv.sumCongr f k, MulEquiv.prodCongr h l, hfh.coprod hkl⟩

end CoproductSystems

/-! ### 3. Product of Coarse Dynamical Systems and Conjugacy Preservation -/

section ProductSystems

variable {M₁ : Type u₁} {G₁ : Type v₁} {M₂ : Type u₂} {G₂ : Type v₂}
variable {M₃ : Type u₃} {G₃ : Type v₃} {M₄ : Type u₄} {G₄ : Type v₄}
variable [CoarseSpace M₁] [Group G₁] [CoarseSpace G₁] [IsLeftGroupCoarse G₁]
variable [CoarseSpace M₂] [Group G₂] [CoarseSpace G₂] [IsLeftGroupCoarse G₂]
variable [CoarseSpace M₃] [Group G₃] [CoarseSpace G₃] [IsLeftGroupCoarse G₃]
variable [CoarseSpace M₄] [Group G₄] [CoarseSpace G₄] [IsLeftGroupCoarse G₄]

/-- The **product coarse dynamical system** of `S₁` and `S₂`: the state space is `M₁ × M₂` with
`Prod.instCoarseSpace`, the coarse time group is `G₁ × G₂` with `Prod.instCoarseSpace` and
`IsLeftGroupCoarse.prod`, and `(g₁, g₂)` acts by `Equiv.prodCongr (S₁.evol g₁) (S₂.evol g₂)`. -/
def CoarseDynamicalSystem.prod (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) :
    CoarseDynamicalSystem (M₁ × M₂) (G₁ × G₂) where
  nonempty := let ⟨m₁⟩ := S₁.nonempty; let ⟨m₂⟩ := S₂.nonempty; ⟨(m₁, m₂)⟩
  evol g := Equiv.prodCongr (S₁.evol g.1) (S₂.evol g.2)
  isAsymorphism_evol g := (S₁.isAsymorphism_evol g.1).prodCongr (S₂.isAsymorphism_evol g.2)
  evol_mul g₁ g₂ m := Prod.ext (S₁.evol_mul g₁.1 g₂.1 m.1) (S₂.evol_mul g₁.2 g₂.2 m.2)
  evol_one := by
    ext ⟨m₁, m₂⟩
    · exact S₁.evol_one_apply m₁
    · exact S₂.evol_one_apply m₂

/-- Evolution equivalence of `CoarseDynamicalSystem.prod`. -/
@[simp]
theorem CoarseDynamicalSystem.prod_evol (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g : G₁ × G₂) :
    (S₁.prod S₂).evol g = Equiv.prodCongr (S₁.evol g.1) (S₂.evol g.2) := by
  rfl

/-- Evaluation of `CoarseDynamicalSystem.prod` on a pair of states. -/
theorem CoarseDynamicalSystem.prod_evol_apply (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (g : G₁ × G₂) (m : M₁ × M₂) :
    (S₁.prod S₂).evol g m = (S₁.evol g.1 m.1, S₂.evol g.2 m.2) := by
  rfl

/-- The coarse orbit of `(m₁, m₂)` in `S₁.prod S₂` is the Cartesian product of the component
coarse orbits. -/
theorem CoarseDynamicalSystem.coarseOrbit_prod (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (m : M₁ × M₂) :
    (S₁.prod S₂).coarseOrbit m = S₁.coarseOrbit m.1 ×ˢ S₂.coarseOrbit m.2 := by
  ext ⟨x₁, x₂⟩
  simp only [mem_coarseOrbit_iff, mem_prod]
  constructor
  · rintro ⟨⟨g₁, g₂⟩, hEq⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hEq
    exact ⟨⟨g₁, h₁⟩, ⟨g₂, h₂⟩⟩
  · rintro ⟨⟨g₁, rfl⟩, ⟨g₂, rfl⟩⟩
    exact ⟨(g₁, g₂), rfl⟩

/-- Products preserve `(f, h)`-coarse conjugacy: if `(f, h)` conjugates `S₁` to `S₂` and
`(k, l)` conjugates `S₃` to `S₄`, then `(Equiv.prodCongr f k, MulEquiv.prodCongr h l)` conjugates
`S₁.prod S₃` to `S₂.prod S₄`. -/
theorem IsCoarseConjugate.prod {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    {S₄ : CoarseDynamicalSystem M₄ G₄} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} {k : M₃ ≃ M₄} {l : G₃ ≃* G₄}
    (hc₁ : IsCoarseConjugate S₁ S₂ f h) (hc₂ : IsCoarseConjugate S₃ S₄ k l) :
    IsCoarseConjugate (S₁.prod S₃) (S₂.prod S₄)
      (Equiv.prodCongr f k) (MulEquiv.prodCongr h l) := by
  rw [isCoarseConjugate_iff]
  refine ⟨hc₁.isAsymorphism_space.prodCongr hc₂.isAsymorphism_space, ?_, fun g m ↦ ?_⟩
  · have hEq : (MulEquiv.prodCongr h l).toEquiv = Equiv.prodCongr h.toEquiv l.toEquiv := rfl
    rw [hEq]
    exact hc₁.isAsymorphism_group.prodCongr hc₂.isAsymorphism_group
  · exact Prod.ext (hc₁.equivariant g.1 m.1) (hc₂.equivariant g.2 m.2)

/-- Products preserve the coarse conjugacy relation. -/
theorem CoarseConjugate.prod {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {S₃ : CoarseDynamicalSystem M₃ G₃}
    {S₄ : CoarseDynamicalSystem M₄ G₄}
    (hc₁ : CoarseConjugate S₁ S₂) (hc₂ : CoarseConjugate S₃ S₄) :
    CoarseConjugate (S₁.prod S₃) (S₂.prod S₄) := by
  obtain ⟨f, h, hfh⟩ := coarseConjugate_def S₁ S₂ |>.mp hc₁
  obtain ⟨k, l, hkl⟩ := coarseConjugate_def S₃ S₄ |>.mp hc₂
  exact (coarseConjugate_def _ _).mpr ⟨Equiv.prodCongr f k, MulEquiv.prodCongr h l, hfh.prod hkl⟩

end ProductSystems

/-! ### 4. Set-Valued Coarse Dynamical Systems and Conjugacy Preservation -/

section SetValuedSystems

variable {M : Type u} {G : Type v}
variable {M₁ : Type u₁} {G₁ : Type v₁} {M₂ : Type u₂} {G₂ : Type v₂}
variable [CoarseSpace M] [Group G] [CoarseSpace G] [IsLeftGroupCoarse G]
variable [CoarseSpace M₁] [Group G₁] [CoarseSpace G₁] [IsLeftGroupCoarse G₁]
variable [CoarseSpace M₂] [Group G₂] [CoarseSpace G₂] [IsLeftGroupCoarse G₂]

/-- The **set-valued coarse dynamical system** induced by `S` on the full powerset coarse
hyperspace `(Set M, CoarseSpace.powerset M)`, with evolution operators
`g ↦ powersetEquiv (S.evol g)`. -/
def CoarseDynamicalSystem.setValued (S : CoarseDynamicalSystem M G) :
    @CoarseDynamicalSystem (Set M) G (CoarseSpace.powerset M) _ _ _ :=
  @CoarseDynamicalSystem.mk (Set M) G (CoarseSpace.powerset M) _ _ _
    ⟨∅⟩
    (fun g ↦ powersetEquiv (S.evol g))
    (fun g ↦ isAsymorphism_powersetEquiv_iff.mp (S.isAsymorphism_evol g))
    (fun g₁ g₂ A ↦ by
      simp only [powersetEquiv_apply, Set.image_image]
      congr 1
      funext m
      exact S.evol_mul g₁ g₂ m)
    (by
      ext A m
      simp [powersetEquiv_apply])

/-- Evolution equivalence of `CoarseDynamicalSystem.setValued`. -/
@[simp]
theorem CoarseDynamicalSystem.setValued_evol (S : CoarseDynamicalSystem M G) (g : G) :
    @CoarseDynamicalSystem.evol (Set M) G (CoarseSpace.powerset M) _ _ _ S.setValued g =
      powersetEquiv (S.evol g) := by
  rfl

/-- Evaluation of `CoarseDynamicalSystem.setValued` on a subset `A : Set M`. -/
theorem CoarseDynamicalSystem.setValued_evol_apply (S : CoarseDynamicalSystem M G)
    (g : G) (A : Set M) :
    @CoarseDynamicalSystem.evol (Set M) G (CoarseSpace.powerset M) _ _ _ S.setValued g A =
      S.evol g '' A :=
  powersetEquiv_apply (S.evol g) A

/-- Evaluation of `CoarseDynamicalSystem.setValued` on a singleton `{m}`. -/
theorem CoarseDynamicalSystem.setValued_evol_singleton (S : CoarseDynamicalSystem M G)
    (g : G) (m : M) :
    @CoarseDynamicalSystem.evol (Set M) G (CoarseSpace.powerset M) _ _ _ S.setValued g {m} =
      {S.evol g m} := by
  simp [Set.image_singleton]

/-- Composition law for set-valued evolution operators:
`Set.image (φ^{g₁}) ∘ Set.image (φ^{g₂}) = Set.image (φ^{g₁ * g₂})`. -/
theorem CoarseDynamicalSystem.setValued_evol_comp (S : CoarseDynamicalSystem M G)
    (g₁ g₂ : G) :
    Set.image (S.evol g₁ : M → M) ∘ Set.image (S.evol g₂ : M → M) =
      Set.image (S.evol (g₁ * g₂) : M → M) := by
  funext A
  simp only [Function.comp_apply, Set.image_image]
  congr 1
  funext m
  exact S.evol_mul g₁ g₂ m

/-- Identity law for set-valued evolution operators: `Set.image (φ^1) = id`. -/
theorem CoarseDynamicalSystem.setValued_evol_one (S : CoarseDynamicalSystem M G) :
    Set.image (S.evol 1 : M → M) = id := by
  funext A
  simp

/-- Equivalence between spatial intertwining `f ∘ φ^g = φ̃^{h g} ∘ f` and set-valued intertwining
`Set.image f ∘ Set.image (φ^g) = Set.image (φ̃^{h g}) ∘ Set.image f`. -/
theorem intertwining_powerset_iff (S₁ : CoarseDynamicalSystem M₁ G₁)
    (S₂ : CoarseDynamicalSystem M₂ G₂) (f : M₁ ≃ M₂) (h : G₁ ≃* G₂) (g : G₁) :
    (f : M₁ → M₂) ∘ (S₁.evol g : M₁ → M₁) = (S₂.evol (h g) : M₂ → M₂) ∘ (f : M₁ → M₂) ↔
      Set.image (f : M₁ → M₂) ∘ Set.image (S₁.evol g : M₁ → M₁) =
        Set.image (S₂.evol (h g) : M₂ → M₂) ∘ Set.image (f : M₁ → M₂) := by
  constructor
  · intro hcomp
    funext A
    simp only [Function.comp_apply, Set.image_image]
    congr 1
  · intro hcomp
    funext m
    have hsing := congrFun hcomp {m}
    simp only [Function.comp_apply, Set.image_singleton] at hsing
    exact Set.singleton_injective hsing

/-- Biconditional transfer of `(f, h)`-coarse conjugacy to the induced set-valued coarse dynamical
systems on full powerset coarse hyperspaces. -/
theorem isCoarseConjugate_setValued_iff {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂} :
    IsCoarseConjugate S₁ S₂ f h ↔
      @IsCoarseConjugate (Set M₁) G₁ (Set M₂) G₂
        (CoarseSpace.powerset M₁) _ _ _ (CoarseSpace.powerset M₂) _ _ _
        S₁.setValued S₂.setValued (powersetEquiv f) h := by
  let _ : CoarseSpace (Set M₁) := CoarseSpace.powerset M₁
  let _ : CoarseSpace (Set M₂) := CoarseSpace.powerset M₂
  rw [isCoarseConjugate_iff_comp, isCoarseConjugate_iff_comp, isAsymorphism_powersetEquiv_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine forall_congr' fun g ↦ ?_
  simpa only [CoarseDynamicalSystem.setValued_evol, coe_powersetEquiv] using
    intertwining_powerset_iff S₁ S₂ f h g

/-- Passing to set-valued coarse dynamical systems preserves `(f, h)`-coarse conjugacy via
`(powersetEquiv f, h)`. -/
theorem IsCoarseConjugate.setValued {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} {f : M₁ ≃ M₂} {h : G₁ ≃* G₂}
    (hc : IsCoarseConjugate S₁ S₂ f h) :
    @IsCoarseConjugate (Set M₁) G₁ (Set M₂) G₂
      (CoarseSpace.powerset M₁) _ _ _ (CoarseSpace.powerset M₂) _ _ _
      S₁.setValued S₂.setValued (powersetEquiv f) h :=
  isCoarseConjugate_setValued_iff.mp hc

/-- Passing to set-valued coarse dynamical systems preserves the coarse conjugacy relation. -/
theorem CoarseConjugate.setValued {S₁ : CoarseDynamicalSystem M₁ G₁}
    {S₂ : CoarseDynamicalSystem M₂ G₂} (hc : CoarseConjugate S₁ S₂) :
    @CoarseConjugate (Set M₁) G₁ (Set M₂) G₂
      (CoarseSpace.powerset M₁) _ _ _ (CoarseSpace.powerset M₂) _ _ _
      S₁.setValued S₂.setValued := by
  let _ : CoarseSpace (Set M₁) := CoarseSpace.powerset M₁
  let _ : CoarseSpace (Set M₂) := CoarseSpace.powerset M₂
  obtain ⟨f, h, hfh⟩ := coarseConjugate_def S₁ S₂ |>.mp hc
  exact (coarseConjugate_def _ _).mpr ⟨powersetEquiv f, h, hfh.setValued⟩

end SetValuedSystems

/-! ### 5. Non-Vacuity Concrete Witnesses -/

section ConcreteWitnesses

private theorem isBornologous_addLeft_real (a : ℝ) :
    @IsBornologous ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) (a + ·) := by
  rw [isBornologous_ofPseudoMetricSpace_iff]
  intro R hR
  exact ⟨R, hR, fun x y hxy ↦ by rwa [dist_add_left]⟩

/-- Step-`c` integer translation action of `Multiplicative ℤ` on `(ℝ, ofPseudoMetricSpace ℝ)` as a
concrete non-trivial `UnifiedDynamicalSystemInt`. -/
def realStepTranslationSystem (c : ℝ) :
    @UnifiedDynamicalSystemInt ℝ (ofPseudoMetricSpace ℝ) :=
  @CoarseDynamicalSystem.mk ℝ (Multiplicative ℤ) (ofPseudoMetricSpace ℝ) _ metricCoarseInt
    isLeftGroupCoarse_metricCoarseInt
    ⟨0⟩
    (fun g ↦ Equiv.addLeft (c * ((Multiplicative.toAdd g : ℤ) : ℝ)))
    (fun g ↦ by
      let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
      rw [isAsymorphism_iff]
      refine ⟨isBornologous_addLeft_real _, ?_⟩
      simpa [Equiv.addLeft_symm] using
        isBornologous_addLeft_real (-(c * ((Multiplicative.toAdd g : ℤ) : ℝ))))
    (fun g₁ g₂ x ↦ by
      change c * ((Multiplicative.toAdd g₁ : ℤ) : ℝ) +
          (c * ((Multiplicative.toAdd g₂ : ℤ) : ℝ) + x) =
        c * ((Multiplicative.toAdd (g₁ * g₂) : ℤ) : ℝ) + x
      rw [toAdd_mul, Int.cast_add]
      ring)
    (by
      ext x
      change c * ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) : ℝ) + x = x
      simp)

/-- Evaluation of `realStepTranslationSystem`. -/
@[simp]
theorem realStepTranslationSystem_evol_apply (c : ℝ) (g : Multiplicative ℤ) (x : ℝ) :
    @CoarseDynamicalSystem.evol ℝ (Multiplicative ℤ) (ofPseudoMetricSpace ℝ) _
      metricCoarseInt isLeftGroupCoarse_metricCoarseInt (realStepTranslationSystem c) g x =
      c * ((Multiplicative.toAdd g : ℤ) : ℝ) + x := by
  rfl

/-- The doubling bijection `x ↦ 2 * x` on `ℝ`. -/
noncomputable def mulTwoEquiv : ℝ ≃ ℝ where
  toFun x := 2 * x
  invFun x := x / 2
  left_inv x := by ring
  right_inv x := by ring

/-- Evaluation of `mulTwoEquiv`. -/
@[simp]
theorem mulTwoEquiv_apply (x : ℝ) : mulTwoEquiv x = 2 * x := by
  rfl

/-- Evaluation of `mulTwoEquiv.symm`. -/
@[simp]
theorem mulTwoEquiv_symm_apply (x : ℝ) : mulTwoEquiv.symm x = x / 2 := by
  rfl

/-- The doubling bijection `x ↦ 2 * x` is an asymorphism of `(ℝ, ofPseudoMetricSpace ℝ)`. -/
theorem isAsymorphism_mulTwoEquiv :
    @IsAsymorphism ℝ ℝ (ofPseudoMetricSpace ℝ) (ofPseudoMetricSpace ℝ) mulTwoEquiv := by
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  rw [isAsymorphism_iff]
  constructor
  · rw [isBornologous_ofPseudoMetricSpace_iff]
    intro R hR
    refine ⟨2 * R, by linarith, fun x y hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy
    rw [mulTwoEquiv_apply, mulTwoEquiv_apply, Real.dist_eq]
    have hEq : 2 * x - 2 * y = 2 * (x - y) := by ring
    rw [hEq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [isBornologous_ofPseudoMetricSpace_iff]
    intro R hR
    refine ⟨R / 2, by linarith, fun x y hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy
    rw [mulTwoEquiv_symm_apply, mulTwoEquiv_symm_apply, Real.dist_eq]
    have hEq : x / 2 - y / 2 = (x - y) / 2 := by ring
    rw [hEq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Non-trivial coarse conjugacy on `ℝ`: the doubling map `x ↦ 2 * x` with the identity on
`Multiplicative ℤ` conjugates unit-step translation to step-`2` translation. -/
theorem isCoarseConjugate_realStepTranslation_one_two :
    @IsCoarseConjugate ℝ (Multiplicative ℤ) ℝ (Multiplicative ℤ)
      (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      (realStepTranslationSystem 1) (realStepTranslationSystem 2)
      mulTwoEquiv (MulEquiv.refl (Multiplicative ℤ)) := by
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  rw [isCoarseConjugate_iff]
  refine ⟨isAsymorphism_mulTwoEquiv, IsAsymorphism.refl (Multiplicative ℤ), fun g x ↦ ?_⟩
  simp only [realStepTranslationSystem_evol_apply, mulTwoEquiv_apply, MulEquiv.refl_apply]
  ring

private theorem isBornologous_neg_int :
    @IsBornologous ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) Neg.neg := by
  rw [isBornologous_ofPseudoMetricSpace_iff]
  intro R hR
  exact ⟨R, hR, fun x y hxy ↦ by simpa [dist_neg_neg] using hxy⟩

/-- Sign reversal `Equiv.neg ℤ` is an asymorphism of `(ℤ, ofPseudoMetricSpace ℤ)`. -/
theorem isAsymorphism_intNegEquiv :
    @IsAsymorphism ℤ ℤ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℤ) (Equiv.neg ℤ) :=
  ⟨isBornologous_neg_int, isBornologous_neg_int⟩

/-- Inversion `g ↦ g⁻¹` as a group automorphism of the abelian group `Multiplicative ℤ`. -/
def mulInvIntEquiv : Multiplicative ℤ ≃* Multiplicative ℤ :=
  MulEquiv.inv (Multiplicative ℤ)

/-- Evaluation of `mulInvIntEquiv`. -/
@[simp]
theorem mulInvIntEquiv_apply (g : Multiplicative ℤ) : mulInvIntEquiv g = g⁻¹ := by
  rfl

private theorem isAsymorphism_inv_of_commGroup (G : Type*) [CommGroup G] [CoarseSpace G]
    [IsLeftGroupCoarse G] : IsAsymorphism (Equiv.inv G) := by
  let I : GroupIdeal G := groupIdealOfCoarse G
  have hL : ‹CoarseSpace G› = ofGroupIdealLeft I := eq_ofGroupIdealLeft_groupIdealOfCoarse
  have hLR : ofGroupIdealLeft I = ofGroupIdealRight I := by
    apply CoarseSpace.ext
    intro E
    rw [isControlled_ofGroupIdealLeft_iff, isControlled_ofGroupIdealRight_iff]
    refine exists_congr fun H ↦ and_congr Iff.rfl ?_
    have hEq : leftGroupEntourage H = rightGroupEntourage H := by
      ext p
      rw [mem_leftGroupEntourage_iff, mem_rightGroupEntourage_iff]
      exact exists_congr fun h ↦ and_congr Iff.rfl (by rw [mul_comm])
    rw [hEq]
  have hinv := isAsymorphism_inv_ofGroupIdealLeft_right I
  rw [← hLR, ← hL] at hinv
  exact hinv

/-- Inversion `mulInvIntEquiv` is an asymorphism of `(Multiplicative ℤ, metricCoarseInt)`. -/
theorem isAsymorphism_mulInvIntEquiv :
    @IsAsymorphism (Multiplicative ℤ) (Multiplicative ℤ) metricCoarseInt metricCoarseInt
      mulInvIntEquiv.toEquiv := by
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  exact isAsymorphism_inv_of_commGroup (Multiplicative ℤ)

/-- Non-trivial self-conjugacy of `intTranslationSystem` via sign reversal on `ℤ` and group
inversion on `Multiplicative ℤ`. -/
theorem isCoarseConjugate_intTranslation_neg :
    @IsCoarseConjugate ℤ (Multiplicative ℤ) ℤ (Multiplicative ℤ)
      (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      intTranslationSystem intTranslationSystem (Equiv.neg ℤ) mulInvIntEquiv := by
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  rw [isCoarseConjugate_iff]
  refine ⟨isAsymorphism_intNegEquiv, isAsymorphism_mulInvIntEquiv, fun g m ↦ ?_⟩
  simp only [intTranslationSystem_evol_apply, Equiv.neg_apply, mulInvIntEquiv_apply, toAdd_inv]
  omega

/-- Concrete coproduct of `intTranslationSystem` and `realStepTranslationSystem 1` on `ℤ ⊕ ℝ`
with time group `Multiplicative ℤ × Multiplicative ℤ`. -/
def coprodIntRealSystem :
    @CoarseDynamicalSystem (ℤ ⊕ ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt) :=
  @CoarseDynamicalSystem.coprod ℤ (Multiplicative ℤ) ℝ (Multiplicative ℤ)
    (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
    (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
    intTranslationSystem (realStepTranslationSystem 1)

/-- Concrete product of `intTranslationSystem` and `realStepTranslationSystem 1` on `ℤ × ℝ`
with time group `Multiplicative ℤ × Multiplicative ℤ`. -/
def prodIntRealSystem :
    @CoarseDynamicalSystem (ℤ × ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (@Prod.instCoarseSpace ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt) :=
  @CoarseDynamicalSystem.prod ℤ (Multiplicative ℤ) ℝ (Multiplicative ℤ)
    (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
    (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
    intTranslationSystem (realStepTranslationSystem 1)

/-- Concrete set-valued coarse dynamical system induced by `realStepTranslationSystem 1` on
`(Set ℝ, CoarseSpace.powerset ℝ)`. -/
def setValuedRealSystem :
    @CoarseDynamicalSystem (Set ℝ) (Multiplicative ℤ)
      (@CoarseSpace.powerset ℝ (ofPseudoMetricSpace ℝ))
      _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt :=
  @CoarseDynamicalSystem.setValued ℝ (Multiplicative ℤ)
    (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
    (realStepTranslationSystem 1)

/-- Non-trivial coproduct coarse conjugacy witness on `ℤ ⊕ ℝ`, combining sign reversal on `ℤ`
with doubling on `ℝ`. -/
theorem isCoarseConjugate_coprod_int_real :
    @IsCoarseConjugate (ℤ ⊕ ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (ℤ ⊕ ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt)
      (CoarseSpace.sum (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt)
      coprodIntRealSystem
      (@CoarseDynamicalSystem.coprod ℤ (Multiplicative ℤ) ℝ (Multiplicative ℤ)
        (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
        (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
        intTranslationSystem (realStepTranslationSystem 2))
      (Equiv.sumCongr (Equiv.neg ℤ) mulTwoEquiv)
      (MulEquiv.prodCongr mulInvIntEquiv (MulEquiv.refl (Multiplicative ℤ))) := by
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  exact isCoarseConjugate_intTranslation_neg.coprod isCoarseConjugate_realStepTranslation_one_two

/-- Non-trivial product coarse conjugacy witness on `ℤ × ℝ`, combining sign reversal on `ℤ`
with doubling on `ℝ`. -/
theorem isCoarseConjugate_prod_int_real :
    @IsCoarseConjugate (ℤ × ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (ℤ × ℝ) (Multiplicative ℤ × Multiplicative ℤ)
      (@Prod.instCoarseSpace ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt)
      (@Prod.instCoarseSpace ℤ ℝ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℝ))
      _ (@Prod.instCoarseSpace _ _ metricCoarseInt metricCoarseInt)
      (@IsLeftGroupCoarse.prod _ _ _ _ metricCoarseInt metricCoarseInt
        isLeftGroupCoarse_metricCoarseInt isLeftGroupCoarse_metricCoarseInt)
      prodIntRealSystem
      (@CoarseDynamicalSystem.prod ℤ (Multiplicative ℤ) ℝ (Multiplicative ℤ)
        (ofPseudoMetricSpace ℤ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
        (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
        intTranslationSystem (realStepTranslationSystem 2))
      (Equiv.prodCongr (Equiv.neg ℤ) mulTwoEquiv)
      (MulEquiv.prodCongr mulInvIntEquiv (MulEquiv.refl (Multiplicative ℤ))) := by
  let _ : CoarseSpace ℤ := ofPseudoMetricSpace ℤ
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  exact isCoarseConjugate_intTranslation_neg.prod isCoarseConjugate_realStepTranslation_one_two

/-- Non-trivial set-valued coarse conjugacy witness on `(Set ℝ, CoarseSpace.powerset ℝ)` induced
by doubling `x ↦ 2 * x`. -/
theorem isCoarseConjugate_setValued_real :
    @IsCoarseConjugate (Set ℝ) (Multiplicative ℤ) (Set ℝ) (Multiplicative ℤ)
      (@CoarseSpace.powerset ℝ (ofPseudoMetricSpace ℝ))
      _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      (@CoarseSpace.powerset ℝ (ofPseudoMetricSpace ℝ))
      _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
      setValuedRealSystem
      (@CoarseDynamicalSystem.setValued ℝ (Multiplicative ℤ)
        (ofPseudoMetricSpace ℝ) _ metricCoarseInt isLeftGroupCoarse_metricCoarseInt
        (realStepTranslationSystem 2))
      (powersetEquiv mulTwoEquiv) (MulEquiv.refl (Multiplicative ℤ)) := by
  let _ : CoarseSpace ℝ := ofPseudoMetricSpace ℝ
  let _ : CoarseSpace (Multiplicative ℤ) := metricCoarseInt
  have _ : IsLeftGroupCoarse (Multiplicative ℤ) := isLeftGroupCoarse_metricCoarseInt
  exact isCoarseConjugate_realStepTranslation_one_two.setValued

end ConcreteWitnesses

end Papers.arxiv_2105_02729
