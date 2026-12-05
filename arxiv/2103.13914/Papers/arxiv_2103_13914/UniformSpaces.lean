module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Babenko, Vira Babenko, Oleg
   Kovalenko, "Fixed Point Theorems in M-distance Spaces", arXiv:2103.13914,
   https://arxiv.org/abs/2103.13914. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.BundledFun
public import Mathlib.Topology.UniformSpace.DiscreteUniformity
public import Mathlib.Topology.UniformSpace.Separation
public import Papers.arxiv_2103_13914.Examples

import Mathlib.Topology.Metrizable.Uniformity

/-!
# Uniform Spaces as M-Distance Spaces and M-Metric Spaces

This module formalizes the uniform-space construction of Vladyslav Babenko, Vira Babenko, and
Oleg Kovalenko, *Fixed Point Theorems in M-distance Spaces*, `arXiv:2103.13914v1` (Introduction
and Section 4.1), together with counterexamples documenting errata in Section 4.1 and repaired
`FM`-space, `MMetric`, and universal `M`-metrization theorems.

## Main declarations

- `Papers.arxiv_2103_13914.RelContainsId`: reflexive binary relations ordered by inclusion under
  relational composition (`○`), forming a non-commutative partially ordered additive monoid with
  `posCone = Set.univ` when `Nontrivial X`.
- `Papers.arxiv_2103_13914.IsSymmetricEntourageBase`,
  `Papers.arxiv_2103_13914.liftEntourageBase`,
  `Papers.arxiv_2103_13914.uniformEntourageMDistance`,
  `Papers.arxiv_2103_13914.validEpsilonSet_liftEntourageBase`: symmetric entourage bases and the
  entourage-intersection `MDistance` on any separating (`T0Space`) uniform space.
- `Papers.arxiv_2103_13914.fullSymmetricEntourage_real_counterexample`,
  `Papers.arxiv_2103_13914.perturbedBall_counterexample`,
  `Papers.arxiv_2103_13914.discreteFinTwo_not_validEpsilonSet`: counterexamples showing that
  `uniformEntourageMDistance` need not satisfy the triangle inequality (even for monotone
  one-parameter bases) and `liftEntourageBase` fails `ValidEpsilonSet` on discrete spaces.
- `Papers.arxiv_2103_13914.uniformEntourageMDistance_isFMSpace`,
  `Papers.arxiv_2103_13914.uniformEntourageMDistance_convergesTo_iff`,
  `Papers.arxiv_2103_13914.uniformEntourageMDistance_isCauchySeq_iff`,
  `Papers.arxiv_2103_13914.uniformEntourageMDistance_isComplete`: unconditional `FM`-space,
  convergence, Cauchy, and completeness agreement for non-discrete separating uniform spaces.
- `Papers.arxiv_2103_13914.uniformEntourageMMetric`,
  `Papers.arxiv_2103_13914.metricBallEntourageMMetric_of_midpoint`,
  `Papers.arxiv_2103_13914.normedBallEntourageMMetric`,
  `Papers.arxiv_2103_13914.not_metricBallEntourage_triangle_puncturedReal`: genuine `MMetric`
  upgrades for composition-compatible bases and real normed spaces, plus failure on `{x // x ≠ 11}`.
- `Papers.arxiv_2103_13914.UniformPseudoMetric`,
  `Papers.arxiv_2103_13914.gaugeNullSeqFamily`,
  `Papers.arxiv_2103_13914.gaugeMMetric`,
  `Papers.arxiv_2103_13914.gaugeMMetric_convergesTo_iff`,
  `Papers.arxiv_2103_13914.gaugeMMetric_isCauchySeq_iff`: universal `M`-metrization of every
  separating uniform space.

## Source correspondence

- Section 4.1 (`arXiv:2103.13914v1`, pp. 13–14): `RelContainsId`, `IsSymmetricEntourageBase`,
  `liftEntourageBase`, `uniformEntourageMDistance`.
- Introduction (`arXiv:2103.13914v1`, p. 2) & repaired Section 4.1:
  `uniformEntourageMDistance_isFMSpace`, `uniformEntourageMMetric`, `normedBallEntourageMMetric`,
  `gaugeMMetric`.

## Formalization Notes

Section 4.1 of `arXiv:2103.13914v1` claims that for an arbitrary symmetric entourage base `E` of a
separating uniform space, `uniformEntourageMDistance` satisfies the triangle inequality (forming an
`M`-metric) and `liftEntourageBase E` satisfies `ValidEpsilonSet`. Both claims fail in general: see
`fullSymmetricEntourage_real_counterexample`, `perturbedBall_counterexample`, and
`discreteFinTwo_not_validEpsilonSet`.
-/

public section

open Filter Set
open scoped SetRel Topology Uniformity Papers.arxiv_2103_13914

namespace Papers.arxiv_2103_13914

/-! ### Reflexive relations as a partially ordered non-commutative monoid -/

/-- The monoid of reflexive binary relations on `X`, i.e., subsets of `X × X` containing the
diagonal `SetRel.id`. Addition is relational composition `○`, zero is `SetRel.id`, and the partial
order is set inclusion. -/
@[ext]
structure RelContainsId (X : Type*) where
  /-- The underlying subset of `X × X`. -/
  carrier : Set (X × X)
  /-- Every relation in `RelContainsId X` contains the diagonal `SetRel.id`. -/
  idRel_subset : SetRel.id ⊆ carrier

namespace RelContainsId

section Basic

variable {X : Type*}

instance instSetLike : SetLike (RelContainsId X) (X × X) where
  coe := RelContainsId.carrier
  coe_injective p q h := by cases p; cases q; congr!

instance instPartialOrder : PartialOrder (RelContainsId X) :=
  .ofSetLike (RelContainsId X)

@[simp]
theorem mem_carrier {A : RelContainsId X} {p : X × X} : p ∈ A.carrier ↔ p ∈ A :=
  Iff.rfl

/-- Unfolding of the inclusion partial order on `RelContainsId X`. -/
theorem le_def {A B : RelContainsId X} : A ≤ B ↔ A.carrier ⊆ B.carrier :=
  Iff.rfl

instance instZero : Zero (RelContainsId X) where
  zero := ⟨SetRel.id, Subset.rfl⟩

@[simp]
theorem coe_zero : ((0 : RelContainsId X) : Set (X × X)) = SetRel.id :=
  rfl

/-- Characterization of membership in `0 : RelContainsId X`. -/
theorem mem_zero_iff {p : X × X} : p ∈ (0 : RelContainsId X) ↔ p.1 = p.2 :=
  Iff.rfl

instance instAdd : Add (RelContainsId X) where
  add A B :=
    ⟨A.carrier ○ B.carrier, fun ⟨x, y⟩ hxy ↦ by
      rcases hxy with rfl
      exact ⟨x, A.idRel_subset rfl, B.idRel_subset rfl⟩⟩

@[simp]
theorem coe_add (A B : RelContainsId X) :
    ((A + B : RelContainsId X) : Set (X × X)) = A.carrier ○ B.carrier :=
  rfl

/-- Membership in `A + B` is relational composition: `(x, y) ∈ A + B ↔ ∃ z, (x, z) ∈ A ∧
(z, y) ∈ B`. -/
theorem mem_add_iff {A B : RelContainsId X} {x y : X} :
    (x, y) ∈ A + B ↔ ∃ z : X, (x, z) ∈ A ∧ (z, y) ∈ B :=
  Iff.rfl

instance instAddMonoid : AddMonoid (RelContainsId X) where
  add_assoc A B C := SetLike.coe_injective (SetRel.comp_assoc A.carrier B.carrier C.carrier)
  zero_add A := SetLike.coe_injective (SetRel.id_comp A.carrier)
  add_zero A := SetLike.coe_injective (SetRel.comp_id A.carrier)
  nsmul := nsmulRec

/-- Every element of `RelContainsId X` contains `0 = SetRel.id`, so `0 ≤ A` for all `A`. -/
@[simp]
theorem zero_le (A : RelContainsId X) : (0 : RelContainsId X) ≤ A :=
  A.idRel_subset

/-- The positive cone of `RelContainsId X` is the whole type `Set.univ`. -/
@[simp]
theorem posCone_eq_univ : posCone (RelContainsId X) = Set.univ := by
  ext A
  simp only [mem_posCone_iff, Set.mem_univ, iff_true]
  exact zero_le A

/-- Under inclusion and relational composition, `RelContainsId X` satisfies left-monotonicity of
addition. -/
instance instAddLeftMono : AddLeftMono (RelContainsId X) where
  elim _ _ _ hab := SetRel.comp_subset_comp_right hab

/-- Under inclusion and relational composition, `RelContainsId X` satisfies right-monotonicity of
addition. -/
instance instAddRightMono : AddRightMono (RelContainsId X) where
  elim _ _ _ hab := SetRel.comp_subset_comp_left hab

/-- When `X` has at least two distinct points, `RelContainsId X` is a partially ordered additive
monoid (`M_+ ≠ {0}`). -/
instance instIsPartiallyOrderedMonoid [Nontrivial X] :
    IsPartiallyOrderedMonoid (RelContainsId X) where
  addLeftMono := instAddLeftMono
  addRightMono := instAddRightMono
  exists_pos := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    let topRel : RelContainsId X := ⟨Set.univ, Set.subset_univ _⟩
    refine ⟨topRel, lt_of_le_of_ne (zero_le topRel) fun h ↦ ?_⟩
    have hmem : (x, y) ∈ (0 : RelContainsId X) := h ▸ Set.mem_univ (x, y)
    exact hxy (mem_zero_iff.mp hmem)

/-- An explicit chain of `(c k, c (k + 1)) ∈ u k` implies `(c a, c (b + 1)) ∈ orderedSum u a b`
whenever `a ≤ b + 1`. -/
theorem mem_orderedSum_of_chain {u : ℕ → RelContainsId X} {c : ℕ → X} {a b : ℕ}
    (hab : a ≤ b + 1) (hc : ∀ k, a ≤ k → k ≤ b → (c k, c (k + 1)) ∈ u k) :
    (c a, c (b + 1)) ∈ orderedSum u a b := by
  by_cases hlt : b < a
  · have hEq : b + 1 = a := by omega
    rw [orderedSum_of_lt u hlt, hEq]
    exact mem_zero_iff.mpr rfl
  · have hle : a ≤ b := Nat.le_of_not_lt hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hab hlt hle
    induction d with
    | zero =>
      rw [Nat.add_zero, orderedSum_self]
      exact hc a le_rfl le_rfl
    | succ d ih =>
      rw [Nat.add_succ, orderedSum_succ_right u (by omega)]
      refine ⟨c (a + d + 1), ih fun k hk1 hk2 ↦ hc k hk1 (by omega), ?_⟩
      exact hc (a + d + 1) (by omega) (by omega)

end Basic

/-- Relational composition in `RelContainsId (Fin 3)` is non-commutative. -/
theorem noncomm : ∃ A B : RelContainsId (Fin 3), A + B ≠ B + A := by
  let A : RelContainsId (Fin 3) :=
    ⟨SetRel.id ∪ {(0, 1)}, Set.subset_union_left⟩
  let B : RelContainsId (Fin 3) :=
    ⟨SetRel.id ∪ {(1, 2)}, Set.subset_union_left⟩
  refine ⟨A, B, fun h ↦ ?_⟩
  have hAB : ((0 : Fin 3), (2 : Fin 3)) ∈ A + B := by
    refine ⟨(1 : Fin 3), Or.inr rfl, Or.inr rfl⟩
  have hBA : ((0 : Fin 3), (2 : Fin 3)) ∈ B + A := h ▸ hAB
  obtain ⟨z, hzB, hzA⟩ := hBA
  rcases hzB with hz_id | hz_pair
  · have hz0 : z = 0 := hz_id.symm
    subst hz0
    rcases hzA with h02 | h01
    · exact absurd (SetRel.mem_id.mp h02) (by decide)
    · exact absurd (Set.mem_singleton_iff.mp h01) (by decide)
  · rw [Set.mem_singleton_iff, Prod.mk.injEq] at hz_pair
    exact absurd hz_pair.1 (by decide)

end RelContainsId

/-! ### Symmetric entourage bases and the uniform-space M-distance -/

/-- A family `E` of subsets of `X × X` is a *symmetric entourage base* of a uniform space `X` if
every `U ∈ E` belongs to `𝓤 X`, every `U ∈ E` is symmetric (`SetRel.IsSymm U`), and every entourage
`V ∈ 𝓤 X` contains some `U ∈ E`. -/
structure IsSymmetricEntourageBase (X : Type*) [UniformSpace X]
    (E : Set (Set (X × X))) : Prop where
  /-- Every set in `E` is an entourage in `𝓤 X`. -/
  subset_uniformity : E ⊆ (𝓤 X).sets
  /-- Every set in `E` is a symmetric relation. -/
  symm : ∀ U ∈ E, SetRel.IsSymm U
  /-- Every entourage `V ∈ 𝓤 X` contains a member of `E`. -/
  isBasis : ∀ V ∈ 𝓤 X, ∃ U ∈ E, U ⊆ V

namespace IsSymmetricEntourageBase

/-- Every member of a symmetric entourage base satisfies `Prod.swap ⁻¹' U = U`. -/
theorem swap_preimage_eq {X : Type*} [UniformSpace X] {E : Set (Set (X × X))}
    (hE : IsSymmetricEntourageBase X E) {U : Set (X × X)} (hU : U ∈ E) :
    Prod.swap ⁻¹' U = U := by
  have := hE.symm U hU
  exact SetRel.inv_eq_self U

/-- A symmetric entourage base `E` forms a filter basis for `𝓤 X`. -/
theorem hasBasis {X : Type*} [UniformSpace X] {E : Set (Set (X × X))}
    (hE : IsSymmetricEntourageBase X E) :
    (𝓤 X).HasBasis (· ∈ E) id :=
  ⟨fun V ↦ ⟨fun hV ↦ hE.isBasis V hV,
    fun ⟨_, hU, hUV⟩ ↦ Filter.mem_of_superset (hE.subset_uniformity hU) hUV⟩⟩

/-- Every symmetric entourage base is nonempty (since `Set.univ ∈ 𝓤 X`). -/
theorem nonempty {X : Type*} [UniformSpace X] {E : Set (Set (X × X))}
    (hE : IsSymmetricEntourageBase X E) : E.Nonempty := by
  obtain ⟨U, hU, _⟩ := hE.isBasis Set.univ Filter.univ_mem
  exact ⟨U, hU⟩

end IsSymmetricEntourageBase

/-- Lift a family `E` of binary relations on `X` into `RelContainsId X` as those reflexive
relations whose carrier lies in `E`. -/
def liftEntourageBase {X : Type*} (E : Set (Set (X × X))) : Set (RelContainsId X) :=
  {A : RelContainsId X | A.carrier ∈ E}

/-- Membership in `liftEntourageBase E` holds iff the underlying carrier lies in `E`. -/
@[simp]
theorem mem_liftEntourageBase_iff {X : Type*} {E : Set (Set (X × X))} {A : RelContainsId X} :
    A ∈ liftEntourageBase E ↔ A.carrier ∈ E :=
  Iff.rfl

/-- The `RelContainsId X`-valued distance induced by a symmetric entourage base `E` of a separating
(`T0Space`) uniform space `X`: `dist x y = ⋂ {U ∈ E | (x, y) ∈ U}`. -/
def uniformEntourageMDistance {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    MDistance X (RelContainsId X) where
  dist x y :=
    ⟨⋂ U ∈ {U ∈ E | (x, y) ∈ U}, U,
      Set.subset_iInter₂ fun _ hU ↦ refl_le_uniformity (hE.subset_uniformity hU.1)⟩
  dist_nonneg _ _ := RelContainsId.zero_le _
  dist_comm x y := by
    ext p
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
    constructor
    · intro h U hUE hyx
      have := hE.symm U hUE
      exact h U hUE (SetRel.symm U hyx)
    · intro h U hUE hxy
      have := hE.symm U hUE
      exact h U hUE (SetRel.symm U hxy)
  dist_eq_zero_iff {x y} := by
    constructor
    · intro h0
      have hxy : (x, y) ∈ (⋂ U ∈ {U ∈ E | (x, y) ∈ U}, U) :=
        Set.mem_iInter₂.mpr fun _ hU ↦ hU.2
      have hmem : (x, y) ∈ (0 : RelContainsId X) := h0 ▸ hxy
      exact RelContainsId.mem_zero_iff.mp hmem
    · rintro rfl
      ext ⟨a, b⟩
      simp only [RelContainsId.mem_carrier, Set.mem_iInter, Set.mem_ofPred_eq, and_imp]
      constructor
      · intro h
        apply eq_of_uniformity
        intro V hV
        obtain ⟨U, hUE, hUV⟩ := hE.isBasis V hV
        exact hUV (h U hUE (refl_mem_uniformity (hE.subset_uniformity hUE)))
      · intro hab U hUE _
        have heq : a = b := hab
        subst heq
        exact refl_mem_uniformity (hE.subset_uniformity hUE)

/-- Unfolding of the carrier of `(uniformEntourageMDistance hE).dist x y`. -/
theorem uniformEntourageMDistance_dist_eq {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) (x y : X) :
    ((uniformEntourageMDistance hE).dist x y).carrier = ⋂ U ∈ {U ∈ E | (x, y) ∈ U}, U := by
  rfl

/-- Membership characterization for `(uniformEntourageMDistance hE).dist x y`. -/
theorem mem_uniformEntourageMDistance_dist_iff {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) {x y : X} {p : X × X} :
    p ∈ (uniformEntourageMDistance hE).dist x y ↔ ∀ U ∈ E, (x, y) ∈ U → p ∈ U := by
  simp only [← RelContainsId.mem_carrier, uniformEntourageMDistance_dist_eq, Set.mem_iInter,
    Set.mem_ofPred_eq, and_imp]

/-- Every point pair `(x, y)` lies in `(uniformEntourageMDistance hE).dist x y`. -/
theorem mem_uniformEntourageMDistance_dist {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) (x y : X) :
    (x, y) ∈ (uniformEntourageMDistance hE).dist x y :=
  Set.mem_iInter₂.mpr fun _ hU ↦ hU.2

/-- If `U ∈ E` contains `(x, y)`, then `(uniformEntourageMDistance hE).dist x y ≤ ⟨U, ...⟩`. -/
theorem uniformEntourageMDistance_dist_le_of_mem {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) {x y : X}
    {U : Set (X × X)} (hUE : U ∈ E) (hxy : (x, y) ∈ U) :
    (uniformEntourageMDistance hE).dist x y ≤
      ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩ :=
  Set.iInter₂_subset U ⟨hUE, hxy⟩

/-- For any `x y z : X`, the pair `(x, z)` always lies in `dist x y + dist y z`. -/
theorem mem_uniformEntourageMDistance_comp {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) (x y z : X) :
    (x, z) ∈ (uniformEntourageMDistance hE).dist x y + (uniformEntourageMDistance hE).dist y z :=
  ⟨y, mem_uniformEntourageMDistance_dist hE x y, mem_uniformEntourageMDistance_dist hE y z⟩

/-- Whenever `SetRel.id ∉ 𝓤 X` and `X` is a separating uniform space, `liftEntourageBase E`
satisfies `ValidEpsilonSet (RelContainsId X)` for every symmetric entourage base `E`. -/
theorem validEpsilonSet_liftEntourageBase {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    ValidEpsilonSet (RelContainsId X) (liftEntourageBase E) where
  nonempty := by
    obtain ⟨U, hU⟩ := hE.nonempty
    exact ⟨⟨U, refl_le_uniformity (hE.subset_uniformity hU)⟩, hU⟩
  subset_pos e he := by
    refine lt_of_le_of_ne (RelContainsId.zero_le e) fun h0 ↦ ?_
    have hcarrier : e.carrier = SetRel.id := congrArg RelContainsId.carrier h0.symm
    exact hd (hcarrier ▸ hE.subset_uniformity he)
  eq_zero_of_forall_le A _ hall := by
    apply RelContainsId.ext
    ext ⟨a, b⟩
    constructor
    · intro hab
      change a = b
      apply eq_of_uniformity
      intro V hV
      obtain ⟨U, hUE, hUV⟩ := hE.isBasis V hV
      let e : RelContainsId X := ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩
      exact hUV (hall e hUE hab)
    · intro hab
      have heq : a = b := hab
      subst heq
      exact A.idRel_subset rfl
  exists_double_le e he := by
    obtain ⟨V, hV, hVV⟩ := comp_mem_uniformity_sets (hE.subset_uniformity he)
    obtain ⟨U, hUE, hUV⟩ := hE.isBasis V hV
    let δ : RelContainsId X := ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩
    refine ⟨δ, hUE, ?_⟩
    exact (SetRel.comp_subset_comp hUV hUV).trans hVV

/-! ### Counterexamples to entourage-intersection M-metric and threshold claims -/

section Counterexamples

/-- The full family of all symmetric entourages of a uniform space `X`. -/
def fullSymmetricEntourageBase (X : Type*) [UniformSpace X] : Set (Set (X × X)) :=
  {U : Set (X × X) | U ∈ 𝓤 X ∧ SetRel.IsSymm U}

/-- `fullSymmetricEntourageBase X` is a symmetric entourage base for any uniform space `X`. -/
theorem fullSymmetricEntourageBase_isSymmetricEntourageBase (X : Type*) [UniformSpace X] :
    IsSymmetricEntourageBase X (fullSymmetricEntourageBase X) where
  subset_uniformity _ hU := hU.1
  symm _ hU := hU.2
  isBasis V hV := ⟨SetRel.symmetrize V,
    ⟨symmetrize_mem_uniformity hV, inferInstance⟩, SetRel.symmetrize_subset_self⟩

/-- In any separating (`T0Space`) uniform space, the entourage-intersection distance for
`fullSymmetricEntourageBase X` equals `SetRel.id ∪ {(x, y), (y, x)}`. -/
theorem fullSymmetricEntourage_dist_eq {X : Type*} [UniformSpace X] [T0Space X] (x y : X) :
    ((uniformEntourageMDistance
      (fullSymmetricEntourageBase_isSymmetricEntourageBase X)).dist x y).carrier =
        SetRel.id ∪ {(x, y), (y, x)} := by
  ext ⟨a, b⟩
  simp only [uniformEntourageMDistance_dist_eq, fullSymmetricEntourageBase, Set.mem_iInter,
    Set.mem_ofPred_eq, and_imp, Set.mem_union, SetRel.mem_id, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hab, hne1, hne2⟩
    have hV : ∃ V : SetRel X X, V ∈ 𝓤 X ∧ V.IsSymm ∧ (a, b) ∉ V := by
      by_contra! hall
      exact hab (eq_of_forall_symmetric fun {V} hVu hVs ↦ hall V hVu hVs)
    obtain ⟨V, hVu, _, habV⟩ := hV
    let U : Set (X × X) := ({(a, b), (b, a)} : Set (X × X))ᶜ
    have hVU : V ⊆ U := by
      rintro ⟨u, v⟩ huv (h1 | h2)
      · rw [h1] at huv; exact habV huv
      · rw [h2] at huv; exact habV (SetRel.symm V huv)
    have hUu : U ∈ 𝓤 X := Filter.mem_of_superset hVu hVU
    have hUs : SetRel.IsSymm U := by
      refine ⟨fun u v huv hmem ↦ huv ?_⟩
      rcases hmem with h1 | h2
      · rw [Prod.mk.injEq] at h1
        right; rw [Set.mem_singleton_iff, Prod.mk.injEq]; exact ⟨h1.2, h1.1⟩
      · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        left; rw [Prod.mk.injEq]; exact ⟨h2.2, h2.1⟩
    have hxyU : (x, y) ∈ U := by
      rintro (h1 | h2)
      · rw [Prod.mk.injEq] at h1
        exact hne1 h1.1.symm h1.2.symm
      · rw [Set.mem_singleton_iff, Prod.mk.injEq] at h2
        exact hne2 h2.2.symm h2.1.symm
    exact h U hUu hUs hxyU (Or.inl rfl)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) U hUu hUs hxy
    · exact refl_mem_uniformity hUu
    · exact hxy
    · exact SetRel.symm U hxy

/-- The standard uniformity on `ℝ` is non-discrete: `SetRel.id ∉ 𝓤 ℝ`. -/
theorem setRel_id_notMem_uniformity_real : SetRel.id ∉ 𝓤 ℝ := by
  intro hid
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hid
  have hmem : ((0 : ℝ), ε / 2) ∈ {p : ℝ × ℝ | dist p.1 p.2 < ε} := by
    simp only [Set.mem_ofPred_eq, dist_zero_left, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  have heq : (0 : ℝ) = ε / 2 := hsub hmem
  linarith

/-- For `fullSymmetricEntourageBase ℝ`, `liftEntourageBase` satisfies `ValidEpsilonSet`. -/
theorem fullSymmetricEntourageBase_validEpsilonSet_real :
    ValidEpsilonSet (RelContainsId ℝ) (liftEntourageBase (fullSymmetricEntourageBase ℝ)) :=
  validEpsilonSet_liftEntourageBase setRel_id_notMem_uniformity_real
    (fullSymmetricEntourageBase_isSymmetricEntourageBase ℝ)

/-- On `ℝ` with `fullSymmetricEntourageBase ℝ`, the entourage-intersection distance violates the
triangle inequality at `(0, 1, 2)` because `(2, 0) ∈ dist 0 2` while
`(2, 0) ∉ dist 0 1 + dist 1 2`, so it does not define an `MMetric`. -/
theorem fullSymmetricEntourage_real_counterexample :
    let d := uniformEntourageMDistance (fullSymmetricEntourageBase_isSymmetricEntourageBase ℝ)
    ((2 : ℝ), (0 : ℝ)) ∈ d.dist 0 2 ∧
      ((2 : ℝ), (0 : ℝ)) ∉ d.dist 0 1 + d.dist 1 2 ∧
      ¬ d.dist 0 2 ≤ d.dist 0 1 + d.dist 1 2 ∧
      ¬ ∃ m : MMetric ℝ (RelContainsId ℝ), m.toMDistance = d := by
  dsimp only
  set d := uniformEntourageMDistance (fullSymmetricEntourageBase_isSymmetricEntourageBase ℝ)
  have h20 : ((2 : ℝ), (0 : ℝ)) ∈ d.dist 0 2 := by
    change ((2 : ℝ), (0 : ℝ)) ∈ (d.dist 0 2).carrier
    rw [fullSymmetricEntourage_dist_eq]
    right; right; rfl
  have hnot : ((2 : ℝ), (0 : ℝ)) ∉ d.dist 0 1 + d.dist 1 2 := by
    rintro ⟨w, hw1, hw2⟩
    change (2, w) ∈ (d.dist 0 1).carrier at hw1
    change (w, 0) ∈ (d.dist 1 2).carrier at hw2
    rw [fullSymmetricEntourage_dist_eq] at hw1 hw2
    rcases hw1 with hw_id | h01 | h10
    · have hw2_eq : w = 2 := hw_id.symm
      subst hw2_eq
      rcases hw2 with h20' | h12 | h21
      · norm_num at h20'
      · simp at h12
      · simp at h21
    · simp at h01
    · simp at h10
  have hntri : ¬ d.dist 0 2 ≤ d.dist 0 1 + d.dist 1 2 := fun hle ↦ hnot (hle h20)
  refine ⟨h20, hnot, hntri, ?_⟩
  rintro ⟨m, hm⟩
  have htri := m.dist_triangle 0 1 2
  change m.toMDistance.dist 0 2 ≤ m.toMDistance.dist 0 1 + m.toMDistance.dist 1 2 at htri
  rw [hm] at htri
  exact hntri htri

/-- The perturbed ball relation `W r` on `ℝ`: `{p | |p.1 - p.2| < r}` when `r ≤ 1 / 2`, and
`{p | |p.1 - p.2| < r} ∪ {(0, 1), (1, 0), (1, 2), (2, 1)}` when `r > 1 / 2`. -/
noncomputable def perturbedBall (r : ℝ) : Set (ℝ × ℝ) :=
  if r ≤ 1 / 2 then {p : ℝ × ℝ | |p.1 - p.2| < r}
  else {p : ℝ × ℝ | |p.1 - p.2| < r} ∪ {(0, 1), (1, 0), (1, 2), (2, 1)}

/-- The one-parameter family `{perturbedBall r | 0 < r}` of symmetric entourages on `ℝ`. -/
def perturbedBallBase : Set (Set (ℝ × ℝ)) :=
  {U : Set (ℝ × ℝ) | ∃ r : ℝ, 0 < r ∧ U = perturbedBall r}

/-- The family `perturbedBall` is monotone in the radius parameter `r`. -/
theorem perturbedBall_mono {r s : ℝ} (hrs : r ≤ s) : perturbedBall r ⊆ perturbedBall s := by
  intro p hp
  dsimp [perturbedBall] at hp ⊢
  by_cases hr : r ≤ 1 / 2 <;> by_cases hs : s ≤ 1 / 2
  · rw [ite_eq_left hr] at hp; rw [ite_eq_left hs]
    exact lt_of_lt_of_le (Set.mem_ofPred_eq.mp hp) hrs
  · rw [ite_eq_left hr] at hp; rw [ite_eq_right hs]
    exact Or.inl (lt_of_lt_of_le (Set.mem_ofPred_eq.mp hp) hrs)
  · exact absurd (hrs.trans hs) hr
  · rw [ite_eq_right hr] at hp; rw [ite_eq_right hs]
    rcases hp with hp | hp
    · exact Or.inl (lt_of_lt_of_le (Set.mem_ofPred_eq.mp hp) hrs)
    · exact Or.inr hp

/-- `perturbedBallBase` is a symmetric entourage base on `ℝ`. -/
theorem perturbedBallBase_isSymmetricEntourageBase :
    IsSymmetricEntourageBase ℝ perturbedBallBase where
  subset_uniformity U hU := by
    obtain ⟨r, hr, rfl⟩ := hU
    refine Filter.mem_of_superset (Metric.uniformity_basis_dist.mem_of_mem hr) ?_
    intro p hp
    rw [Set.mem_ofPred_eq, Real.dist_eq] at hp
    dsimp [perturbedBall]
    split_ifs
    · exact hp
    · exact Or.inl hp
  symm U hU := by
    obtain ⟨r, _, rfl⟩ := hU
    refine ⟨fun a b hab ↦ ?_⟩
    dsimp [perturbedBall] at hab ⊢
    split_ifs at hab ⊢
    · exact lt_of_eq_of_lt (abs_sub_comm b a) (Set.mem_ofPred_eq.mp hab)
    · rcases hab with hab | hpair
      · exact Or.inl (lt_of_eq_of_lt (abs_sub_comm b a) (Set.mem_ofPred_eq.mp hab))
      · right
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hpair ⊢
        rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · right; left; exact ⟨hb, ha⟩
        · left; exact ⟨hb, ha⟩
        · right; right; right; exact ⟨hb, ha⟩
        · right; right; left; exact ⟨hb, ha⟩
  isBasis V hV := by
    obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
    let r : ℝ := min ε (1 / 2)
    have hr_pos : 0 < r := lt_min hε (by norm_num)
    refine ⟨perturbedBall r, ⟨r, hr_pos, rfl⟩, ?_⟩
    intro p hp
    dsimp [perturbedBall] at hp
    rw [ite_eq_left (min_le_right ε (1 / 2))] at hp
    exact hsub (by simpa [Real.dist_eq] using
      lt_of_lt_of_le (Set.mem_ofPred_eq.mp hp) (min_le_left ε (1 / 2)))

/-- `liftEntourageBase perturbedBallBase` satisfies `ValidEpsilonSet` on `ℝ`. -/
theorem perturbedBallBase_validEpsilonSet :
    ValidEpsilonSet (RelContainsId ℝ) (liftEntourageBase perturbedBallBase) :=
  validEpsilonSet_liftEntourageBase setRel_id_notMem_uniformity_real
    perturbedBallBase_isSymmetricEntourageBase

/-- Even for the monotone one-parameter symmetric entourage base `perturbedBallBase` on `ℝ`,
`(10, 12) ∈ dist 0 2` while `(10, 12) ∉ dist 0 1 + dist 1 2`, so the triangle inequality fails and
`uniformEntourageMDistance` is not an `MMetric`. -/
theorem perturbedBall_counterexample :
    let d := uniformEntourageMDistance perturbedBallBase_isSymmetricEntourageBase
    ((10 : ℝ), (12 : ℝ)) ∈ d.dist 0 2 ∧
      ((10 : ℝ), (12 : ℝ)) ∉ d.dist 0 1 + d.dist 1 2 ∧
      ¬ d.dist 0 2 ≤ d.dist 0 1 + d.dist 1 2 ∧
      ¬ ∃ m : MMetric ℝ (RelContainsId ℝ), m.toMDistance = d := by
  dsimp only
  set d := uniformEntourageMDistance perturbedBallBase_isSymmetricEntourageBase
  have h1012 : ((10 : ℝ), (12 : ℝ)) ∈ d.dist 0 2 := by
    refine Set.mem_iInter₂.mpr fun U ⟨hUE, h02⟩ ↦ ?_
    obtain ⟨r, _, rfl⟩ := hUE
    have hr2 : (2 : ℝ) < r := by
      dsimp [perturbedBall] at h02
      split_ifs at h02
      · rw [Set.mem_ofPred_eq] at h02; norm_num at h02; exact h02
      · rcases h02 with h02 | hpair
        · rw [Set.mem_ofPred_eq] at h02; norm_num at h02; exact h02
        · norm_num at hpair
    dsimp [perturbedBall]
    split_ifs
    · rw [Set.mem_ofPred_eq, show |(10 : ℝ) - 12| = 2 by norm_num]; exact hr2
    · left; rw [Set.mem_ofPred_eq, show |(10 : ℝ) - 12| = 2 by norm_num]; exact hr2
  have hW_mem : perturbedBall (3 / 5) ∈ perturbedBallBase := ⟨3 / 5, by norm_num, rfl⟩
  have h01_W : ((0 : ℝ), (1 : ℝ)) ∈ perturbedBall (3 / 5) := by
    dsimp [perturbedBall]
    split_ifs with hle
    · norm_num at hle
    · right; left; rfl
  have h12_W : ((1 : ℝ), (2 : ℝ)) ∈ perturbedBall (3 / 5) := by
    dsimp [perturbedBall]
    split_ifs with hle
    · norm_num at hle
    · right; right; right; left; rfl
  have hle01 : (d.dist 0 1).carrier ⊆ perturbedBall (3 / 5) :=
    uniformEntourageMDistance_dist_le_of_mem
      perturbedBallBase_isSymmetricEntourageBase hW_mem h01_W
  have hle12 : (d.dist 1 2).carrier ⊆ perturbedBall (3 / 5) :=
    uniformEntourageMDistance_dist_le_of_mem
      perturbedBallBase_isSymmetricEntourageBase hW_mem h12_W
  have hnot : ((10 : ℝ), (12 : ℝ)) ∉ d.dist 0 1 + d.dist 1 2 := by
    rintro ⟨z, hz1, hz2⟩
    have hz1' := hle01 hz1
    have hz2' := hle12 hz2
    dsimp [perturbedBall] at hz1' hz2'
    rw [ite_eq_right (by norm_num)] at hz1' hz2'
    have hdz1 : |(10 : ℝ) - z| < 3 / 5 := by
      rcases hz1' with h | h
      · exact h
      · norm_num at h
    have hdz2 : |z - (12 : ℝ)| < 3 / 5 := by
      rcases hz2' with h | h
      · exact h
      · norm_num at h
    have htri : |(10 : ℝ) - 12| ≤ |10 - z| + |z - 12| := by
      simpa [sub_add_sub_cancel] using abs_add_le (10 - z) (z - 12)
    norm_num at htri
    linarith
  have hntri : ¬ d.dist 0 2 ≤ d.dist 0 1 + d.dist 1 2 := fun hle ↦ hnot (hle h1012)
  refine ⟨h1012, hnot, hntri, ?_⟩
  rintro ⟨m, hm⟩
  have htri := m.dist_triangle 0 1 2
  change m.toMDistance.dist 0 2 ≤ m.toMDistance.dist 0 1 + m.toMDistance.dist 1 2 at htri
  rw [hm] at htri
  exact hntri htri

/-- On any discrete uniform space, every symmetric entourage base contains the diagonal
`SetRel.id`. -/
theorem setRel_id_mem_of_discreteUniformity {X : Type*} [UniformSpace X] [DiscreteUniformity X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) : SetRel.id ∈ E := by
  obtain ⟨U, hUE, hU_sub⟩ := hE.isBasis SetRel.id (DiscreteUniformity.relId_mem_uniformity X)
  have hsub_id : SetRel.id ⊆ U := refl_le_uniformity (hE.subset_uniformity hUE)
  rwa [Set.Subset.antisymm hU_sub hsub_id] at hUE

/-- On any discrete uniform space, `0 = SetRel.id` belongs to `liftEntourageBase E` for every
symmetric entourage base `E`. -/
theorem zero_mem_liftEntourageBase_of_discreteUniformity {X : Type*} [UniformSpace X]
    [DiscreteUniformity X] {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    (0 : RelContainsId X) ∈ liftEntourageBase E :=
  setRel_id_mem_of_discreteUniformity hE

/-- On any discrete uniform space, `liftEntourageBase E` never satisfies `ValidEpsilonSet`. -/
theorem not_validEpsilonSet_of_discreteUniformity {X : Type*} [UniformSpace X]
    [DiscreteUniformity X] {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    ¬ ValidEpsilonSet (RelContainsId X) (liftEntourageBase E) := fun hVE ↦
  lt_irrefl (0 : RelContainsId X)
    (hVE.subset_pos (zero_mem_liftEntourageBase_of_discreteUniformity hE))

/-- The discrete uniformity on `Fin 2`, agreeing definitionally with the discrete topology on
`Fin 2`. -/
@[instance_reducible]
def discreteUniformSpaceFinTwo : UniformSpace (Fin 2) :=
  UniformSpace.replaceTopology ⊥ UniformSpace.toTopologicalSpace_bot.symm

/-- `discreteUniformSpaceFinTwo` equals the bottom uniformity `⊥`. -/
theorem discreteUniformSpaceFinTwo_eq_bot : discreteUniformSpaceFinTwo = ⊥ :=
  UniformSpace.replaceTopology_eq ⊥ UniformSpace.toTopologicalSpace_bot.symm

/-- `discreteUniformSpaceFinTwo` satisfies `DiscreteUniformity`. -/
theorem discreteUniformSpaceFinTwo_discrete :
    @DiscreteUniformity (Fin 2) discreteUniformSpaceFinTwo :=
  @DiscreteUniformity.mk (Fin 2) discreteUniformSpaceFinTwo discreteUniformSpaceFinTwo_eq_bot

/-- `discreteUniformSpaceFinTwo` induces the separating (`T0Space`) discrete topology on `Fin 2`. -/
theorem discreteUniformSpaceFinTwo_t0Space :
    @T0Space (Fin 2) discreteUniformSpaceFinTwo.toTopologicalSpace :=
  inferInstance

/-- Equipping `Fin 2` with the discrete separating uniformity `⊥` (with `[Nontrivial (Fin 2)]` and
`IsPartiallyOrderedMonoid (RelContainsId (Fin 2))`), for every symmetric entourage base `E` we have
`0 ∈ liftEntourageBase E` and therefore
`¬ ValidEpsilonSet (RelContainsId (Fin 2)) (liftEntourageBase E)`. -/
theorem discreteFinTwo_not_validEpsilonSet (E : Set (Set (Fin 2 × Fin 2)))
    (hE : @IsSymmetricEntourageBase (Fin 2) discreteUniformSpaceFinTwo E) :
    (0 : RelContainsId (Fin 2)) ∈ liftEntourageBase E ∧
      ¬ ValidEpsilonSet (RelContainsId (Fin 2)) (liftEntourageBase E) :=
  ⟨@zero_mem_liftEntourageBase_of_discreteUniformity (Fin 2) discreteUniformSpaceFinTwo
      discreteUniformSpaceFinTwo_discrete E hE,
    @not_validEpsilonSet_of_discreteUniformity (Fin 2) discreteUniformSpaceFinTwo
      discreteUniformSpaceFinTwo_discrete E hE⟩

end Counterexamples

/-! ### FM-space and topological agreement for non-discrete uniform spaces -/

section RepairedFM

/-- Any uniform space whose uniformity does not contain the diagonal `SetRel.id` is nontrivial. -/
theorem nontrivial_of_setRel_id_notMem_uniformity {X : Type*} [UniformSpace X]
    (hd : SetRel.id ∉ 𝓤 X) : Nontrivial X := by
  refine not_subsingleton_iff_nontrivial.mp fun hsub ↦ hd ?_
  have heq : (SetRel.id : SetRel X X) = Set.univ := by
    ext ⟨x, y⟩
    simp only [SetRel.mem_id, Set.mem_univ, iff_true]
    exact Subsingleton.elim x y
  rw [heq]
  exact Filter.univ_mem

private theorem uniformEntourage_dist_lt_of_mem {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E)
    {e : RelContainsId X} (he : e ∈ liftEntourageBase E) :
    ∃ U ∈ E, ∀ {x y : X}, (x, y) ∈ U → (uniformEntourageMDistance hE).dist x y < e := by
  have hVE := validEpsilonSet_liftEntourageBase hd hE
  have he_pos : 0 < e := hVE.subset_pos he
  have hex : ∃ η ∈ liftEntourageBase E, ¬ e ≤ η := by
    by_contra! hall
    exact ne_of_gt he_pos (hVE.eq_zero_of_forall_le (RelContainsId.zero_le e) hall)
  obtain ⟨η, hηE, hne_le⟩ := hex
  obtain ⟨U, hUE, hU_sub⟩ := hE.isBasis (e.carrier ∩ η.carrier)
    (Filter.inter_mem (hE.subset_uniformity he) (hE.subset_uniformity hηE))
  refine ⟨U, hUE, fun {x y} hxy ↦ ?_⟩
  have hle_U := uniformEntourageMDistance_dist_le_of_mem hE hUE hxy
  refine lt_of_le_of_ne (fun _ hp ↦ (hU_sub (hle_U hp)).1) fun hEq ↦ hne_le ?_
  intro p hp
  rw [← hEq] at hp
  exact (hU_sub (hle_U hp)).2

/-- For every non-discrete separating uniform space `(X, 𝓤 X)` (`SetRel.id ∉ 𝓤 X`) and every
symmetric entourage base `E`, `uniformEntourageMDistance hE` is an `FM`-distance space with respect
to `epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)`, even when the triangle
inequality fails. -/
theorem uniformEntourageMDistance_isFMSpace {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    (uniformEntourageMDistance hE).IsFMSpace
      (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)) := by
  have hVE := validEpsilonSet_liftEntourageBase hd hE
  refine (uniformEntourageMDistance hE).isFMSpace_of_epsilon_chain hVE fun e he ↦ ?_
  obtain ⟨U, hUE, hU_lt⟩ := uniformEntourage_dist_lt_of_mem hd hE he
  let δ : RelContainsId X := ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩
  refine ⟨δ, hUE, fun m c hm hsum ↦ ?_⟩
  have hchain : (c 0, c m) ∈ orderedSum
      (fun k ↦ (uniformEntourageMDistance hE).dist (c k) (c (k + 1))) 0 (m - 1) := by
    have hres := RelContainsId.mem_orderedSum_of_chain
      (u := fun k ↦ (uniformEntourageMDistance hE).dist (c k) (c (k + 1)))
      (c := c) (a := 0) (b := m - 1) (by omega)
      (fun k _ _ ↦ mem_uniformEntourageMDistance_dist hE (c k) (c (k + 1)))
    rwa [Nat.sub_add_cancel hm] at hres
  exact hU_lt ((le_of_lt hsum) hchain)

/-- Every non-discrete separating uniform space satisfies the Fréchet-Wilson property with respect
to `epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)`. -/
theorem uniformEntourageMDistance_hasFrechetWilson {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E) :
    (uniformEntourageMDistance hE).HasFrechetWilson
      (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)) :=
  (uniformEntourageMDistance_isFMSpace hd hE).hasFrechetWilson

/-- In any non-discrete separating uniform space, sequence convergence in
`uniformEntourageMDistance hE` coincides unconditionally with convergence in the uniform topology
`Tendsto u atTop (𝓝 x)`. -/
theorem uniformEntourageMDistance_convergesTo_iff {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E)
    {u : ℕ → X} {x : X} :
    (uniformEntourageMDistance hE).ConvergesTo
        (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)) u x ↔
      Tendsto u atTop (𝓝 x) := by
  have hVE := validEpsilonSet_liftEntourageBase hd hE
  rw [MDistance.convergesTo_epsilonNullSeqFamily_iff]
  constructor
  · intro hconv s hs
    obtain ⟨V, hVu, hVs⟩ := UniformSpace.mem_nhds_iff.mp hs
    obtain ⟨U, hUE, hUV⟩ := hE.isBasis V hVu
    let e : RelContainsId X := ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩
    obtain ⟨K, hK⟩ := hconv e hUE
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨K, fun n hn ↦ hVs (hUV ?_)⟩
    exact (le_of_lt (hK n hn)) (mem_uniformEntourageMDistance_dist hE (u n) x)
  · intro htend e he
    obtain ⟨U, hUE, hU_lt⟩ := uniformEntourage_dist_lt_of_mem hd hE he
    have hball : SetRel.ball U x ∈ 𝓝 x := SetRel.ball_mem_nhds x (hE.subset_uniformity hUE)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend hball)
    exact ⟨K, fun n hn ↦ hU_lt (hK n hn)⟩

/-- In any non-discrete separating uniform space, Cauchy sequences in `uniformEntourageMDistance hE`
coincide unconditionally with uniform `CauchySeq u`. -/
theorem uniformEntourageMDistance_isCauchySeq_iff {X : Type*} [UniformSpace X] [T0Space X]
    (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E)
    {u : ℕ → X} :
    (uniformEntourageMDistance hE).IsCauchySeq
        (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)) u ↔
      CauchySeq u := by
  have hVE := validEpsilonSet_liftEntourageBase hd hE
  rw [MDistance.isCauchySeq_epsilonNullSeqFamily_iff, cauchySeq_iff]
  constructor
  · intro hc V hV
    obtain ⟨U, hUE, hUV⟩ := hE.isBasis V hV
    let e : RelContainsId X := ⟨U, refl_le_uniformity (hE.subset_uniformity hUE)⟩
    obtain ⟨K, hK⟩ := hc e hUE
    refine ⟨K, fun k hk l hl ↦ hUV ?_⟩
    rcases le_total k l with hkl | hlk
    · exact (le_of_lt (hK hk hkl)) (mem_uniformEntourageMDistance_dist hE (u k) (u l))
    · have := hE.symm U hUE
      exact SetRel.symm U
        ((le_of_lt (hK hl hlk)) (mem_uniformEntourageMDistance_dist hE (u l) (u k)))
  · intro hc e he
    obtain ⟨U, hUE, hU_lt⟩ := uniformEntourage_dist_lt_of_mem hd hE he
    obtain ⟨K, hK⟩ := hc U (hE.subset_uniformity hUE)
    exact ⟨K, fun n m hn hnm ↦ hU_lt (hK n hn m (hn.trans hnm))⟩

/-- Every complete non-discrete separating uniform space is complete for
`uniformEntourageMDistance hE`. -/
theorem uniformEntourageMDistance_isComplete {X : Type*} [UniformSpace X] [T0Space X]
    [CompleteSpace X] (hd : SetRel.id ∉ 𝓤 X) {E : Set (Set (X × X))}
    (hE : IsSymmetricEntourageBase X E) :
    (uniformEntourageMDistance hE).IsComplete
      (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase hd hE)) := by
  rw [MDistance.isComplete_def]
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    ((uniformEntourageMDistance_isCauchySeq_iff hd hE).mp hu)
  exact ⟨x, (uniformEntourageMDistance_convergesTo_iff hd hE).mpr hx⟩

end RepairedFM

/-! ### Composition-compatible bases and metric ball bases -/

section RepairedMetric

/-- Upgrade `uniformEntourageMDistance hE` to a genuine `MMetric X (RelContainsId X)` whenever the
triangle inequality holds for `hE`. -/
def uniformEntourageMMetric {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E)
    (htri : ∀ x y z : X,
      (uniformEntourageMDistance hE).dist x z ≤
        (uniformEntourageMDistance hE).dist x y + (uniformEntourageMDistance hE).dist y z) :
    MMetric X (RelContainsId X) where
  toMDistance := uniformEntourageMDistance hE
  dist_triangle := htri

@[simp]
theorem uniformEntourageMMetric_toMDistance {X : Type*} [UniformSpace X] [T0Space X]
    {E : Set (Set (X × X))} (hE : IsSymmetricEntourageBase X E)
    (htri : ∀ x y z : X,
      (uniformEntourageMDistance hE).dist x z ≤
        (uniformEntourageMDistance hE).dist x y + (uniformEntourageMDistance hE).dist y z) :
    (uniformEntourageMMetric hE htri).toMDistance = uniformEntourageMDistance hE := by
  rfl

/-- The canonical open-ball symmetric entourage base `{{p | dist p.1 p.2 < r} | 0 < r}` on a
metric space `X`. -/
def metricBallEntourageBase (X : Type*) [MetricSpace X] : Set (Set (X × X)) :=
  {U : Set (X × X) | ∃ r : ℝ, 0 < r ∧ U = {p : X × X | dist p.1 p.2 < r}}

/-- `metricBallEntourageBase X` is a symmetric entourage base on any metric space `X`. -/
theorem metricBallEntourageBase_isSymmetricEntourageBase (X : Type*) [MetricSpace X] :
    IsSymmetricEntourageBase X (metricBallEntourageBase X) where
  subset_uniformity U hU := by
    obtain ⟨r, hr, rfl⟩ := hU
    exact Metric.uniformity_basis_dist.mem_of_mem hr
  symm U hU := by
    obtain ⟨r, _, rfl⟩ := hU
    exact ⟨fun _ _ h ↦ by simpa only [Set.mem_ofPred_eq, dist_comm] using h⟩
  isBasis V hV := by
    obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hV
    exact ⟨{p : X × X | dist p.1 p.2 < ε}, ⟨ε, hε, rfl⟩, hsub⟩

/-- On any metric space `X`, the entourage-intersection distance for `metricBallEntourageBase X`
equals the closed-ball relation `{p : X × X | dist p.1 p.2 ≤ dist x y}`. -/
theorem metricBallEntourage_dist_eq (X : Type*) [MetricSpace X] (x y : X) :
    ((uniformEntourageMDistance
      (metricBallEntourageBase_isSymmetricEntourageBase X)).dist x y).carrier =
        {p : X × X | dist p.1 p.2 ≤ dist x y} := by
  ext ⟨a, b⟩
  simp only [uniformEntourageMDistance_dist_eq, Set.mem_iInter, Set.mem_ofPred_eq, and_imp,
    metricBallEntourageBase]
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact lt_irrefl (dist a b)
      (h {p : X × X | dist p.1 p.2 < dist a b} ⟨dist a b, dist_nonneg.trans_lt hlt, rfl⟩ hlt)
  · rintro hle U ⟨r, _, rfl⟩ hxy
    exact lt_of_le_of_lt hle hxy

/-- Under the metric midpoint-interpolation property, `metricBallEntourageBase X` satisfies the
monoid-valued triangle inequality and yields an `MMetric X (RelContainsId X)`. -/
theorem metricBallEntourage_triangle_of_midpoint {X : Type*} [MetricSpace X]
    (hmid : ∀ a c : X, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist a c ≤ r + s →
      ∃ b : X, dist a b ≤ r ∧ dist b c ≤ s)
    (x y z : X) :
    (uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)).dist x z ≤
      (uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)).dist x y +
        (uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)).dist
          y z := by
  intro ⟨a, c⟩ hac
  change (a, c) ∈ ((uniformEntourageMDistance _).dist x z).carrier at hac
  rw [metricBallEntourage_dist_eq] at hac
  obtain ⟨b, hab, hbc⟩ := hmid a c (dist x y) (dist y z) dist_nonneg dist_nonneg
    (hac.trans (dist_triangle x y z))
  refine ⟨b, ?_, ?_⟩
  · change (a, b) ∈ ((uniformEntourageMDistance _).dist x y).carrier
    rw [metricBallEntourage_dist_eq]; exact hab
  · change (b, c) ∈ ((uniformEntourageMDistance _).dist y z).carrier
    rw [metricBallEntourage_dist_eq]; exact hbc

/-- Construct `MMetric X (RelContainsId X)` from `metricBallEntourageBase X` under the metric
midpoint property. -/
def metricBallEntourageMMetric_of_midpoint {X : Type*} [MetricSpace X]
    (hmid : ∀ a c : X, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist a c ≤ r + s →
      ∃ b : X, dist a b ≤ r ∧ dist b c ≤ s) :
    MMetric X (RelContainsId X) :=
  uniformEntourageMMetric (metricBallEntourageBase_isSymmetricEntourageBase X)
    (metricBallEntourage_triangle_of_midpoint hmid)

/-- Every real normed space satisfies the metric midpoint property via convex combinations along
line segments, so `metricBallEntourageBase X` gives a genuine `MMetric X (RelContainsId X)`. -/
noncomputable def normedBallEntourageMMetric (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    MMetric X (RelContainsId X) :=
  metricBallEntourageMMetric_of_midpoint fun a c r s hr hs hle ↦ by
    by_cases hrs : r + s = 0
    · have hr0 : r = 0 := le_antisymm (by linarith) hr
      have hac0 : dist a c = 0 := le_antisymm (by linarith) dist_nonneg
      refine ⟨a, ?_, ?_⟩
      · simp [hr0]
      · rw [dist_eq_zero.mp hac0, dist_self]; exact hs
    · have hrs_pos : 0 < r + s := lt_of_le_of_ne (add_nonneg hr hs) (Ne.symm hrs)
      let t : ℝ := r / (r + s)
      have ht0 : 0 ≤ t := div_nonneg hr hrs_pos.le
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hrs_pos).mpr (by linarith))
      let b : X := a + t • (c - a)
      refine ⟨b, ?_, ?_⟩
      · rw [dist_eq_norm, show a - b = (-t) • (c - a) from by simp [b], norm_smul,
          Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0, ← dist_eq_norm']
        calc t * dist a c ≤ (r / (r + s)) * (r + s) :=
              mul_le_mul_of_nonneg_left hle ht0
          _ = r := div_mul_cancel₀ r hrs_pos.ne'
      · rw [dist_eq_norm, show b - c = (-(1 - t)) • (c - a) by
            simp only [b, sub_smul, one_smul, neg_sub]; abel,
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg h1t, ← dist_eq_norm',
          show 1 - t = s / (r + s) by dsimp [t]; field_simp [hrs_pos.ne']; ring]
        calc s / (r + s) * dist a c ≤ s / (r + s) * (r + s) :=
              mul_le_mul_of_nonneg_left hle (div_nonneg hs hrs_pos.le)
          _ = s := div_mul_cancel₀ s hrs_pos.ne'

/-- The underlying `MDistance` of `metricBallEntourageMMetric_of_midpoint hmid` is
`uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)`. -/
@[simp]
theorem metricBallEntourageMMetric_of_midpoint_toMDistance {X : Type*} [MetricSpace X]
    (hmid : ∀ a c : X, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → dist a c ≤ r + s →
      ∃ b : X, dist a b ≤ r ∧ dist b c ≤ s) :
    (metricBallEntourageMMetric_of_midpoint hmid).toMDistance =
      uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X) := by
  rfl

/-- The underlying `MDistance` of `normedBallEntourageMMetric X` is
`uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)`. -/
@[simp]
theorem normedBallEntourageMMetric_toMDistance (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] :
    (normedBallEntourageMMetric X).toMDistance =
      uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X) := by
  rfl

/-- Every nontrivial real normed space has a non-discrete uniformity (`SetRel.id ∉ 𝓤 X`). -/
theorem setRel_id_notMem_uniformity_of_normedSpace (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] : SetRel.id ∉ 𝓤 X := by
  intro hid
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hid
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let v : X := y - x
  have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (ε / 2) / ‖v‖
  have ht_pos : 0 < t := div_pos (half_pos hε) hnv
  let w : X := t • v
  have hw_ne : w ≠ 0 := smul_ne_zero ht_pos.ne' hv
  have hmem : ((0 : X), w) ∈ {p : X × X | dist p.1 p.2 < ε} := by
    rw [Set.mem_ofPred_eq, dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    calc t * ‖v‖ = ε / 2 := div_mul_cancel₀ (ε / 2) hnv.ne'
      _ < ε := half_lt_self hε
  exact hw_ne (hsub hmem).symm

/-- For any nontrivial real normed space `X`, sequence convergence in `normedBallEntourageMMetric X`
coincides with norm-topology convergence `Tendsto u atTop (𝓝 x)`. -/
theorem normedBallEntourageMMetric_convergesTo_iff (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {u : ℕ → X} {x : X} :
    (normedBallEntourageMMetric X).toMDistance.ConvergesTo
        (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase
          (setRel_id_notMem_uniformity_of_normedSpace X)
          (metricBallEntourageBase_isSymmetricEntourageBase X))) u x ↔
      Tendsto u atTop (𝓝 x) := by
  rw [normedBallEntourageMMetric_toMDistance]
  exact uniformEntourageMDistance_convergesTo_iff
    (setRel_id_notMem_uniformity_of_normedSpace X)
    (metricBallEntourageBase_isSymmetricEntourageBase X)

/-- For any nontrivial real normed space `X`, Cauchy sequences in `normedBallEntourageMMetric X`
coincide with uniform `CauchySeq u`. -/
theorem normedBallEntourageMMetric_isCauchySeq_iff (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Nontrivial X] {u : ℕ → X} :
    (normedBallEntourageMMetric X).toMDistance.IsCauchySeq
        (epsilonNullSeqFamily (validEpsilonSet_liftEntourageBase
          (setRel_id_notMem_uniformity_of_normedSpace X)
          (metricBallEntourageBase_isSymmetricEntourageBase X))) u ↔
      CauchySeq u := by
  rw [normedBallEntourageMMetric_toMDistance]
  exact uniformEntourageMDistance_isCauchySeq_iff
    (setRel_id_notMem_uniformity_of_normedSpace X)
    (metricBallEntourageBase_isSymmetricEntourageBase X)

/-- In particular, `(ℝ, norm)` carries a genuine `MMetric ℝ (RelContainsId ℝ)` from its open
ball base `metricBallEntourageBase ℝ`. -/
noncomputable def realBallEntourageMMetric : MMetric ℝ (RelContainsId ℝ) :=
  normedBallEntourageMMetric ℝ

/-- On `{x : ℝ // x ≠ 11}` (a non-discrete separating metric space), `metricBallEntourageBase`
still fails the triangle inequality at `0, 1, 2`, showing that metric midpoint convexity is
needed to upgrade the open-ball distance to an `MMetric`. -/
theorem not_metricBallEntourage_triangle_puncturedReal :
    let X := {x : ℝ // x ≠ 11}
    let d := uniformEntourageMDistance (metricBallEntourageBase_isSymmetricEntourageBase X)
    SetRel.id ∉ 𝓤 X ∧
      ¬ d.dist ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ ≤
        d.dist ⟨0, by norm_num⟩ ⟨1, by norm_num⟩ + d.dist ⟨1, by norm_num⟩ ⟨2, by norm_num⟩ := by
  intro X d
  refine ⟨fun hid ↦ ?_, fun htri ↦ ?_⟩
  · obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hid
    let x₀ : X := ⟨0, by norm_num⟩
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hne : δ ≠ 11 := by
      have : δ ≤ 1 := min_le_right _ _
      linarith
    have hmem : (x₀, (⟨δ, hne⟩ : X)) ∈ {p : X × X | dist p.1 p.2 < ε} := by
      change |0 - δ| < ε
      rw [zero_sub, abs_neg, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hEq : x₀ = ⟨δ, hne⟩ := hsub hmem
    have : (0 : ℝ) = δ := congrArg Subtype.val hEq
    linarith
  · have hmem : ((⟨10, by norm_num⟩ : X), (⟨12, by norm_num⟩ : X)) ∈
        d.dist ⟨0, by norm_num⟩ ⟨2, by norm_num⟩ := by
      change (⟨10, _⟩, ⟨12, _⟩) ∈ (d.dist _ _).carrier
      rw [metricBallEntourage_dist_eq]
      change |(10 : ℝ) - 12| ≤ |(0 : ℝ) - 2|
      norm_num
    obtain ⟨⟨b, hb_ne⟩, hb1, hb2⟩ := htri hmem
    change (⟨10, _⟩, ⟨b, hb_ne⟩) ∈ (d.dist _ _).carrier at hb1
    change (⟨b, hb_ne⟩, ⟨12, _⟩) ∈ (d.dist _ _).carrier at hb2
    rw [metricBallEntourage_dist_eq] at hb1 hb2
    change |(10 : ℝ) - b| ≤ |(0 : ℝ) - 1| at hb1
    change |b - (12 : ℝ)| ≤ |(1 : ℝ) - 2| at hb2
    norm_num at hb1 hb2
    have hb_eq : b = 11 := by
      rcases abs_le.mp hb1 with ⟨h1, h2⟩
      rcases abs_le.mp hb2 with ⟨h3, h4⟩
      linarith
    exact hb_ne hb_eq

end RepairedMetric

/-! ### Universal M-metrization of separating uniform spaces -/

section UniversalMMetrization

/-- Arbitrary-index coordinatewise null-sequence family `N(M^ι)` on `ι → M`, extending
`prodCoordNullSeqFamily` from `Fin m` to arbitrary index types `ι`. -/
def piNullSeqFamily (ι : Type*) {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) : NullSeqFamily (ι → M) where
  carrier := {u : ℕ → ι → M | ∀ i : ι, (fun n ↦ u n i) ∈ N}
  nonneg_of_mem' _ hu n i := N.nonneg (hu i) n
  zero_mem' _ := N.zero_fun_mem
  eq_zero_of_const_mem' _ hx hu := funext fun i ↦ N.eq_zero_of_const_mem' (hx i) (hu i)
  add_mem' _ _ hu hv i := N.add_mem (hu i) (hv i)
  mem_of_le' _ _ hu hv0 hvu i := N.mem_of_le (hu i) (fun n ↦ hv0 n i) (fun n ↦ hvu n i)
  mem_of_eventuallyEq' _ _ hu hv0 hev i :=
    N.mem_of_eventuallyEq (hu i) (fun n ↦ hv0 n i) (hev.mono fun _ hn ↦ congr_fun hn i)
  prepend_mem' u hu x hx i := by
    have heq : (fun n ↦ (if n = 0 then x else u (n - 1)) i) =
        fun n ↦ if n = 0 then x i else u (n - 1) i :=
      funext fun n ↦ apply_ite (fun f : ι → M ↦ f i) (n = 0) x (u (n - 1))
    rw [heq]
    exact N.prepend_one_mem (hu i) (hx i)
  subseq_mem' _ hu _ hφ i := N.subseq_mem (hu i) hφ

/-- Membership in `piNullSeqFamily ι N` holds iff every coordinate sequence belongs to `N`. -/
@[simp]
theorem mem_piNullSeqFamily_iff (ι : Type*) {M : Type*} [AddMonoid M] [PartialOrder M]
    (N : NullSeqFamily M) {u : ℕ → ι → M} :
    u ∈ piNullSeqFamily ι N ↔ ∀ i : ι, (fun n ↦ u n i) ∈ N :=
  Iff.rfl

/-- A uniformly continuous real-valued pseudometric gauge on a uniform space `X`: a `PseudoMetric`
whose sublevel sets `{p | p.1 ~[d] p.2 < r}` are entourages of `𝓤 X` for every `r > 0`. -/
@[ext]
structure UniformPseudoMetric (X : Type*) [UniformSpace X] where
  /-- The underlying bundled pseudometric `X → X → ℝ`. -/
  toPseudoMetric : PseudoMetric X ℝ
  /-- Every open gauge ball of positive radius `r > 0` belongs to `𝓤 X`. -/
  mem_uniformity : ∀ {r : ℝ}, 0 < r → {p : X × X | toPseudoMetric p.1 p.2 < r} ∈ 𝓤 X

namespace UniformPseudoMetric

section Basic

variable {X : Type*} [UniformSpace X]

instance instFunLike : FunLike (UniformPseudoMetric X) X (X → ℝ) where
  coe p := p.toPseudoMetric
  coe_injective p q h := by
    cases p; cases q; congr
    exact DFunLike.coe_injective h

@[simp]
theorem coe_toPseudoMetric (p : UniformPseudoMetric X) :
    (p.toPseudoMetric : X → X → ℝ) = p :=
  rfl

/-- Reflexivity `p x x = 0` for a uniform pseudometric gauge. -/
@[simp]
protected theorem refl (p : UniformPseudoMetric X) (x : X) : p x x = 0 :=
  p.toPseudoMetric.refl x

/-- Nonnegativity `0 ≤ p x y` for a uniform pseudometric gauge. -/
protected theorem nonneg (p : UniformPseudoMetric X) (x y : X) : 0 ≤ p x y :=
  p.toPseudoMetric.nonneg x y

/-- Symmetry `p x y = p y x` for a uniform pseudometric gauge. -/
protected theorem symm (p : UniformPseudoMetric X) (x y : X) : p x y = p y x :=
  p.toPseudoMetric.symm x y

/-- Triangle inequality `p x z ≤ p x y + p y z` for a uniform pseudometric gauge. -/
protected theorem triangle (p : UniformPseudoMetric X) (x y z : X) :
    p x z ≤ p x y + p y z :=
  p.toPseudoMetric.triangle x y z

/-- The zero gauge `⊥` shows `UniformPseudoMetric X` is inhabited for every uniform space `X`. -/
instance instInhabited : Inhabited (UniformPseudoMetric X) where
  default :=
    { toPseudoMetric := ⊥
      mem_uniformity := fun {r} hr ↦ by
        have huniv : {q : X × X | (⊥ : PseudoMetric X ℝ) q.1 q.2 < r} = Set.univ := by
          ext q; simp [hr]
        rw [huniv]
        exact Filter.univ_mem }

/-- Every `p : UniformPseudoMetric X` is uniformly continuous as a map `X × X → ℝ`. -/
theorem uniformContinuous (p : UniformPseudoMetric X) :
    UniformContinuous (fun q : X × X ↦ p q.1 q.2) := by
  rw [uniformContinuous_def]
  intro r hr
  obtain ⟨ε, hε, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hr
  let U : Set (X × X) := {q : X × X | p q.1 q.2 < ε / 2}
  have hU : U ∈ 𝓤 X := p.mem_uniformity (half_pos hε)
  rw [uniformity_prod_eq_comap_prod]
  refine Filter.mem_of_superset (Filter.preimage_mem_comap (Filter.prod_mem_prod hU hU)) ?_
  rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ⟨hx, hy⟩
  have hup : p x₁ y₁ - p x₂ y₂ ≤ p x₁ x₂ + p y₁ y₂ := by
    have h1' := p.triangle x₁ x₂ y₁
    have h2' := p.triangle x₂ y₂ y₁
    rw [p.symm y₂ y₁] at h2'
    linarith
  have hlo : p x₂ y₂ - p x₁ y₁ ≤ p x₁ x₂ + p y₁ y₂ := by
    have h1' := p.triangle x₂ x₁ y₂
    have h2' := p.triangle x₁ y₁ y₂
    rw [p.symm x₂ x₁] at h1'
    linarith
  apply hsub
  rw [Set.mem_ofPred_eq, Real.dist_eq, abs_lt]
  have hx' : p x₁ x₂ < ε / 2 := hx
  have hy' : p y₁ y₂ < ε / 2 := hy
  constructor <;> linarith

/-- Every `p : UniformPseudoMetric X` is continuous as a map `X × X → ℝ`. -/
theorem continuous (p : UniformPseudoMetric X) :
    Continuous (fun q : X × X ↦ p q.1 q.2) :=
  p.uniformContinuous.continuous

end Basic

end UniformPseudoMetric

private noncomputable def weilPreDist {X : Type*} (U : ℕ → SetRel X X) (x y : X) : NNReal :=
  @dite NNReal (∃ n, (x, y) ∉ U n) (Classical.propDecidable _)
    (fun h ↦ (1 / 2 : NNReal) ^ @Nat.find (fun n ↦ (x, y) ∉ U n) (Classical.decPred _) h)
    (fun _ ↦ 0)

private theorem weilPreDist_eq_pow {X : Type*} (U : ℕ → SetRel X X) {x y : X}
    (h : ∃ n, (x, y) ∉ U n) :
    ∃ m : ℕ, (x, y) ∉ U m ∧ (∀ k < m, (x, y) ∈ U k) ∧
      weilPreDist U x y = (1 / 2 : NNReal) ^ m := by
  let p : ℕ → Prop := fun n ↦ (x, y) ∉ U n
  let decP : DecidablePred p := Classical.decPred p
  refine ⟨@Nat.find p decP h, @Nat.find_spec p decP h, fun k hk ↦ ?_, ?_⟩
  · by_contra hnot
    exact @Nat.find_min p decP h k hk hnot
  · dsimp only [weilPreDist]
    exact dite_eq_left h

private theorem weilPreDist_eq_zero {X : Type*} (U : ℕ → SetRel X X) {x y : X}
    (h : ∀ n, (x, y) ∈ U n) : weilPreDist U x y = 0 := by
  dsimp only [weilPreDist]
  exact dite_eq_right fun ⟨n, hn⟩ ↦ hn (h n)

/-- Weil uniform gauge theorem: for any uniform space `X` and any entourage `V ∈ 𝓤 X`, there exists
a `UniformPseudoMetric X` whose `(1 / 2)`-ball `{q | p q.1 q.2 < 1 / 2}` is contained in `V`. -/
theorem exists_uniformPseudoMetric_ball_subset {X : Type*} [UniformSpace X]
    {V : Set (X × X)} (hV : V ∈ 𝓤 X) :
    ∃ p : UniformPseudoMetric X, {q : X × X | p q.1 q.2 < 1 / 2} ⊆ V := by
  classical
  let step : SetRel X X → SetRel X X := fun W ↦
    if hW : W ∈ 𝓤 X then Classical.choose (comp_comp_symm_mem_uniformity_sets hW) else Set.univ
  have hstep_mem : ∀ {W : SetRel X X}, W ∈ 𝓤 X →
      step W ∈ 𝓤 X ∧ (step W).IsSymm ∧ step W ○ step W ○ step W ⊆ W := fun {W} hW ↦ by
    dsimp [step]
    rw [dite_eq_left hW]
    exact Classical.choose_spec (comp_comp_symm_mem_uniformity_sets hW)
  let U : ℕ → SetRel X X := fun n ↦ Nat.rec (SetRel.symmetrize V) (fun _ W ↦ step W) n
  have hU_mem : ∀ n, U n ∈ 𝓤 X := fun n ↦ by
    induction n with
    | zero => exact symmetrize_mem_uniformity hV
    | succ n ih => exact (hstep_mem ih).1
  have hU_symm : ∀ n, (U n).IsSymm := fun n ↦ by
    cases n with
    | zero => exact inferInstance
    | succ n => exact (hstep_mem (hU_mem n)).2.1
  have hU_comp : ∀ n, U (n + 1) ○ U (n + 1) ○ U (n + 1) ⊆ U n := fun n ↦
    (hstep_mem (hU_mem n)).2.2
  have hU_antitone : Antitone U := antitone_nat_of_succ_le fun n ⟨a, b⟩ hab ↦ by
    have hr := refl_mem_uniformity (hU_mem (n + 1)) (x := b)
    exact hU_comp n ⟨b, ⟨b, hab, hr⟩, hr⟩
  let d : X → X → NNReal := weilPreDist U
  have hd_self : ∀ x : X, d x x = 0 := fun x ↦
    weilPreDist_eq_zero U fun n ↦ refl_mem_uniformity (hU_mem n)
  have hd_comm : ∀ x y : X, d x y = d y x := fun x y ↦ by
    rcases Classical.em (∃ n, (x, y) ∉ U n) with hxy | hxy
    · have hyx : ∃ n, (y, x) ∉ U n :=
        hxy.imp fun n hn hmem ↦ hn ((hU_symm n).symm _ _ hmem)
      obtain ⟨m₁, hm₁, hmin₁, hEq₁⟩ := weilPreDist_eq_pow U hxy
      obtain ⟨m₂, hm₂, hmin₂, hEq₂⟩ := weilPreDist_eq_pow U hyx
      have hm_eq : m₁ = m₂ := le_antisymm
        (not_lt.mp fun hlt ↦ hm₂ ((hU_symm m₂).symm _ _ (hmin₁ m₂ hlt)))
        (not_lt.mp fun hlt ↦ hm₁ ((hU_symm m₁).symm _ _ (hmin₂ m₁ hlt)))
      dsimp only [d]; rw [hEq₁, hEq₂, hm_eq]
    · push Not at hxy
      have hyx : ∀ n, (y, x) ∈ U n := fun n ↦ (hU_symm n).symm _ _ (hxy n)
      dsimp only [d]; rw [weilPreDist_eq_zero U hxy, weilPreDist_eq_zero U hyx]
  let I : PseudoMetricSpace X := PseudoMetricSpace.ofPreNNDist d hd_self hd_comm
  have hdist_le : ∀ x y : X, @dist X I.toDist x y ≤ (d x y : ℝ) :=
    PseudoMetricSpace.dist_ofPreNNDist_le d hd_self hd_comm
  have hle_d : ∀ {x y : X} {n : ℕ}, (1 / 2 : NNReal) ^ n ≤ d x y ↔ (x, y) ∉ U n := by
    intro x y n
    constructor
    · intro hle hmem
      rcases Classical.em (∃ k, (x, y) ∉ U k) with h | h
      · obtain ⟨m, hm, _, hEq⟩ := weilPreDist_eq_pow U h
        have hnm : n < m := by
          by_contra hle_mn
          exact hm (hU_antitone (le_of_not_gt hle_mn) hmem)
        have hlt : (1 / 2 : NNReal) ^ m < (1 / 2 : NNReal) ^ n :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hnm
        dsimp only [d] at hle; rw [hEq] at hle
        exact absurd (hle.trans_lt hlt) (lt_irrefl _)
      · push Not at h
        dsimp only [d] at hle
        rw [weilPreDist_eq_zero U h] at hle
        have hpos : (0 : NNReal) < (1 / 2 : NNReal) ^ n := by positivity
        exact absurd (hpos.trans_le hle) (lt_irrefl 0)
    · intro hnot
      obtain ⟨m, _, hmin, hEq⟩ := weilPreDist_eq_pow U ⟨n, hnot⟩
      have hmn : m ≤ n := not_lt.mp fun hlt ↦ hnot (hmin n hlt)
      dsimp only [d]; rw [hEq]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hd_le_two : ∀ x y : X, (d x y : ℝ) ≤ 2 * @dist X I.toDist x y := by
    refine PseudoMetricSpace.le_two_mul_dist_ofPreNNDist d hd_self hd_comm fun x₁ x₂ x₃ x₄ ↦ ?_
    rcases Classical.em (∃ n, (x₁, x₄) ∉ U n) with H | H
    · obtain ⟨m, hm, _, hEq⟩ := weilPreDist_eq_pow U H
      dsimp only [d]; rw [hEq]
      have hmax : (1 / 2 : NNReal) ^ (m + 1) ≤ max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) := by
        by_contra! hlt
        rw [max_lt_iff, max_lt_iff] at hlt
        have h₁₂ : (x₁, x₂) ∈ U (m + 1) := by
          by_contra hnot; exact (hle_d.mpr hnot).not_gt hlt.1
        have h₂₃ : (x₂, x₃) ∈ U (m + 1) := by
          by_contra hnot; exact (hle_d.mpr hnot).not_gt hlt.2.1
        have h₃₄ : (x₃, x₄) ∈ U (m + 1) := by
          by_contra hnot; exact (hle_d.mpr hnot).not_gt hlt.2.2
        exact hm (hU_comp m ⟨x₃, ⟨x₂, h₁₂, h₂₃⟩, h₃₄⟩)
      calc (1 / 2 : NNReal) ^ m = 2 * (1 / 2 : NNReal) ^ (m + 1) := by
            rw [pow_succ', ← mul_assoc]; norm_num
        _ ≤ 2 * max (d x₁ x₂) (max (d x₂ x₃) (d x₃ x₄)) :=
            mul_le_mul_of_nonneg_left hmax (by positivity)
    · push Not at H
      dsimp only [d]; rw [weilPreDist_eq_zero U H]
      positivity
  let p : UniformPseudoMetric X :=
    { toPseudoMetric :=
        { toFun := @dist X I.toDist
          refl' := @dist_self X I
          symm' := @dist_comm X I
          triangle' := @dist_triangle X I }
      mem_uniformity := fun {r} hr ↦ by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
        refine Filter.mem_of_superset (hU_mem n) fun ⟨x, y⟩ hxy ↦ ?_
        have hdpow : (d x y : ℝ) ≤ (1 / 2 : ℝ) ^ n := by
          rcases Classical.em (∃ k, (x, y) ∉ U k) with h | h
          · obtain ⟨m, hm, _, hEq⟩ := weilPreDist_eq_pow U h
            have hnm : n ≤ m := by
              by_contra hlt
              exact hm (hU_antitone (le_of_not_ge hlt) hxy)
            have hpow_le : (1 / 2 : NNReal) ^ m ≤ (1 / 2 : NNReal) ^ n :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hnm
            dsimp only [d]; rw [hEq]
            simpa using NNReal.coe_le_coe.mpr hpow_le
          · push Not at h
            dsimp only [d]; rw [weilPreDist_eq_zero U h]
            simp only [NNReal.coe_zero]
            positivity
        exact (hdist_le x y).trans_lt (hdpow.trans_lt hn) }
  refine ⟨p, fun ⟨x, y⟩ hlt ↦ SetRel.symmetrize_subset_self ?_⟩
  by_contra hnot
  have h1_le : (1 : ℝ) ≤ (d x y : ℝ) := by
    have hpow : (1 / 2 : NNReal) ^ 0 ≤ d x y := hle_d.mpr hnot
    simpa only [pow_zero, ← NNReal.coe_le_coe, NNReal.coe_one] using hpow
  have hp_lt : @dist X I.toDist x y < 1 / 2 := hlt
  have hd_lt : (d x y : ℝ) < 1 := (hd_le_two x y).trans_lt (by linarith)
  linarith

/-- The canonical null-sequence family on `UniformPseudoMetric X → ℝ`: coordinatewise convergence
to zero in `realNullSeqFamily` for every uniform pseudometric gauge. -/
def gaugeNullSeqFamily (X : Type*) [UniformSpace X] :
    NullSeqFamily (UniformPseudoMetric X → ℝ) :=
  piNullSeqFamily (UniformPseudoMetric X) realNullSeqFamily

/-- Membership in `gaugeNullSeqFamily X` is equivalent to nonnegativity and convergence to `0`
along every `p : UniformPseudoMetric X`. -/
theorem mem_gaugeNullSeqFamily_iff {X : Type*} [UniformSpace X]
    {u : ℕ → UniformPseudoMetric X → ℝ} :
    u ∈ gaugeNullSeqFamily X ↔
      ∀ p : UniformPseudoMetric X,
        (∀ n, 0 ≤ u n p) ∧ Tendsto (fun n ↦ u n p) atTop (𝓝 0) := by
  simp only [gaugeNullSeqFamily, mem_piNullSeqFamily_iff, mem_realNullSeqFamily_iff]

/-- Every separating uniform space `(X, 𝓤 X)` (discrete or non-discrete, countable or
uncountable basis) is metrized by the genuine `MMetric` taking values in the partially ordered
monoid `UniformPseudoMetric X → ℝ` via `(gaugeMMetric X).dist x y p = p x y`. -/
def gaugeMMetric (X : Type*) [UniformSpace X] [T0Space X] :
    MMetric X (UniformPseudoMetric X → ℝ) where
  dist x y p := p x y
  dist_nonneg x y p := p.nonneg x y
  dist_comm x y := funext fun p ↦ p.symm x y
  dist_eq_zero_iff {x y} := by
    constructor
    · intro h0
      apply eq_of_uniformity
      intro V hV
      obtain ⟨p, hp⟩ := exists_uniformPseudoMetric_ball_subset hV
      exact hp (by rw [Set.mem_ofPred_eq, congrFun h0 p]; norm_num)
    · rintro rfl
      ext p
      exact p.refl x
  dist_triangle x y z p := p.triangle x y z

/-- Distance evaluation for `gaugeMMetric X`. -/
@[simp]
theorem gaugeMMetric_dist_apply {X : Type*} [UniformSpace X] [T0Space X]
    (x y : X) (p : UniformPseudoMetric X) :
    (gaugeMMetric X).dist x y p = p x y := by
  rfl

/-- `gaugeMMetric X` is an `FM`-distance space with respect to `gaugeNullSeqFamily X`. -/
theorem gaugeMMetric_isFMSpace (X : Type*) [UniformSpace X] [T0Space X] :
    (gaugeMMetric X).toMDistance.IsFMSpace (gaugeNullSeqFamily X) :=
  (gaugeMMetric X).isFMSpace (gaugeNullSeqFamily X)

/-- Sequence convergence in `gaugeMMetric X` coincides unconditionally with convergence in the
uniform topology `Tendsto u atTop (𝓝 x)` for every separating uniform space `X`. -/
theorem gaugeMMetric_convergesTo_iff {X : Type*} [UniformSpace X] [T0Space X]
    {u : ℕ → X} {x : X} :
    (gaugeMMetric X).toMDistance.ConvergesTo (gaugeNullSeqFamily X) u x ↔
      Tendsto u atTop (𝓝 x) := by
  rw [MDistance.convergesTo_def, mem_gaugeNullSeqFamily_iff]
  simp only [gaugeMMetric_dist_apply]
  constructor
  · intro h s hs
    obtain ⟨V, hVu, hVs⟩ := UniformSpace.mem_nhds_iff.mp hs
    obtain ⟨p, hp⟩ := exists_uniformPseudoMetric_ball_subset hVu
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp (h p).2) (1 / 2) (by norm_num)
    rw [Filter.mem_map, Filter.mem_atTop_sets]
    refine ⟨K, fun n hn ↦ hVs (hp ?_)⟩
    have hlt := hK n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg (u n) x)] at hlt
    exact hlt
  · intro htend p
    refine ⟨fun n ↦ p.nonneg (u n) x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    have hball : SetRel.ball {q : X × X | p q.1 q.2 < ε} x ∈ 𝓝 x :=
      SetRel.ball_mem_nhds x (p.mem_uniformity hε)
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend hball)
    refine ⟨K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg (u n) x)]
    exact hK n hn

/-- Cauchy sequences in `gaugeMMetric X` coincide unconditionally with uniform `CauchySeq u` for
every separating uniform space `X`. -/
theorem gaugeMMetric_isCauchySeq_iff {X : Type*} [UniformSpace X] [T0Space X] {u : ℕ → X} :
    (gaugeMMetric X).toMDistance.IsCauchySeq (gaugeNullSeqFamily X) u ↔ CauchySeq u := by
  rw [MDistance.isCauchySeq_def, cauchySeq_iff]
  simp only [gaugeNullSeqFamily, mem_piNullSeqFamily_iff, mem_realNullSeqFamily_iff,
    gaugeMMetric_dist_apply]
  constructor
  · intro h V hV
    obtain ⟨p, hp⟩ := exists_uniformPseudoMetric_ball_subset hV
    by_contra! hnot
    let P : ℕ → ℕ → Prop := fun n m ↦ n < m ∧ (1 / 2 : ℝ) ≤ p (u n) (u m)
    have hP : ∀ K : ℕ, ∃ n m : ℕ, K ≤ n ∧ n ≤ m ∧ P n m := fun K ↦ by
      obtain ⟨k, hk, l, hl, hkl⟩ := hnot K
      have hge : (1 / 2 : ℝ) ≤ p (u k) (u l) := by
        by_contra hlt
        exact hkl (hp (not_le.mp hlt))
      rcases lt_trichotomy k l with hlt | rfl | hgt
      · exact ⟨k, l, hk, hlt.le, hlt, hge⟩
      · rw [p.refl] at hge; norm_num at hge
      · exact ⟨l, k, hl, hgt.le, hgt, by rwa [p.symm]⟩
    classical
    let pick : ℕ → ℕ × ℕ := fun K ↦
      (Classical.choose (hP K), Classical.choose (Classical.choose_spec (hP K)))
    have hpick : ∀ K, K ≤ (pick K).1 ∧ (pick K).1 ≤ (pick K).2 ∧ P (pick K).1 (pick K).2 :=
      fun K ↦ Classical.choose_spec (Classical.choose_spec (hP K))
    let pairSeq : ℕ → ℕ × ℕ := fun k ↦ Nat.rec (pick 0) (fun _ prev ↦ pick (prev.2 + 1)) k
    have hp_seq : ∀ k, (pairSeq k).1 ≤ (pairSeq k).2 ∧ P (pairSeq k).1 (pairSeq k).2 := by
      intro k
      cases k with
      | zero => exact (hpick 0).2
      | succ j => exact (hpick ((pairSeq j).2 + 1)).2
    have ha : StrictMono (fun k ↦ (pairSeq k).1) := strictMono_nat_of_lt_succ fun k ↦ by
      have hk := (hpick ((pairSeq k).2 + 1)).1
      have hle := (hp_seq k).1
      change (pairSeq k).1 < (pick ((pairSeq k).2 + 1)).1
      omega
    have hb : StrictMono (fun k ↦ (pairSeq k).2) := strictMono_nat_of_lt_succ fun k ↦ by
      have hk1 := (hpick ((pairSeq k).2 + 1)).1
      have hk2 := (hpick ((pairSeq k).2 + 1)).2.1
      change (pairSeq k).2 < (pick ((pairSeq k).2 + 1)).2
      omega
    have htend := ((h ha hb fun k ↦ (hp_seq k).2.1) p).2
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend) (1 / 2) (by norm_num)
    have hlt := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg _ _)] at hlt
    linarith [(hp_seq K).2.2]
  · intro hc a b ha _ hab p
    refine ⟨fun k ↦ p.nonneg (u (a k)) (u (b k)), Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := hc {q : X × X | p q.1 q.2 < ε} (p.mem_uniformity hε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (p.nonneg (u (a k)) (u (b k)))]
    exact hK (a k) (hk.trans (ha.id_le k)) (b k) (hk.trans ((ha.id_le k).trans (hab k).le))

/-- Every complete separating uniform space is complete for `gaugeMMetric X`. -/
theorem gaugeMMetric_isComplete (X : Type*) [UniformSpace X] [T0Space X] [CompleteSpace X] :
    (gaugeMMetric X).toMDistance.IsComplete (gaugeNullSeqFamily X) := by
  rw [MDistance.isComplete_def]
  intro u hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (gaugeMMetric_isCauchySeq_iff.mp hu)
  exact ⟨x, gaugeMMetric_convergesTo_iff.mpr hx⟩

end UniversalMMetrization

end Papers.arxiv_2103_13914
