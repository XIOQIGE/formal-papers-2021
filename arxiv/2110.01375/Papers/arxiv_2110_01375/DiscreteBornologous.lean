module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Protasov, "On asymorphisms of
   finitary coarse spaces", arXiv:2110.01375, https://arxiv.org/abs/2110.01375. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Coarse.Basic
public import PaperLib.Topology.Coarse.Maps

import Mathlib.Order.Zorn

/-!
# Discrete Coarse Spaces and Bornologous Self-Maps

This module formalizes Section 1 (discrete/thin coarse spaces, coarse balls, bornologous maps,
macro-uniform maps, and asymorphisms) and Theorem 1 of I. V. Protasov's *On asymorphisms of
finitary coarse spaces* (`arXiv:2110.01375`), together with positive and negative witnesses on `ℕ`.

## Main declarations

- `Papers.arxiv_2110_01375.ball`, `Papers.arxiv_2110_01375.mem_ball_iff`,
  `Papers.arxiv_2110_01375.setBall`, `Papers.arxiv_2110_01375.mem_setBall_iff`:
  entourage balls $E[x]$ and $E[A]$ around a point and around a subset.
- `Papers.arxiv_2110_01375.IsProtasovCoarseBounded`,
  `Papers.arxiv_2110_01375.isProtasovCoarseBounded_iff_isBounded`:
  Protasov's single-ball boundedness predicate and its equivalence with `CoarseSpace.IsBounded` in
  nonempty coarsely connected spaces.
- `Papers.arxiv_2110_01375.IsBornologousMap`, `Papers.arxiv_2110_01375.isBornologousMap_iff`,
  `Papers.arxiv_2110_01375.isBornologousMap_iff_locallyBoundedMap`,
  `Papers.arxiv_2110_01375.IsMacroUniform`, `Papers.arxiv_2110_01375.isMacroUniform_iff`,
  `Papers.arxiv_2110_01375.IsAsymorphism`, `Papers.arxiv_2110_01375.isAsymorphism_equiv_iff`,
  `Papers.arxiv_2110_01375.isAsymorphism_perm_iff`:
  bornologous (bounded-set-preserving), macro-uniform (`CoarseSpace.IsBornologous`), and
  asymorphism predicates.
- `Papers.arxiv_2110_01375.IsDiscreteCoarseSpace`,
  `Papers.arxiv_2110_01375.isDiscreteCoarseSpace_iff_eq_ofBornology`:
  discrete (thin) coarse spaces and their characterization as bornological coarse spaces
  $\mathcal{E}_{\mathcal{B}}$.
- `Papers.arxiv_2110_01375.theorem_one`:
  Protasov's Theorem 1: every bornologous self-map $f : X \to X$ of a coarsely connected coarse
  space is macro-uniform if and only if $X$ is discrete.
- `Papers.arxiv_2110_01375.isDiscreteCoarseSpace_minConnected_nat`,
  `Papers.arxiv_2110_01375.forall_isBornologousMap_isMacroUniform_minConnected_nat`,
  `Papers.arxiv_2110_01375.not_isDiscreteCoarseSpace_ofPseudoMetricSpace_nat`,
  `Papers.arxiv_2110_01375.oddCollapseNat`,
  `Papers.arxiv_2110_01375.isBornologousMap_oddCollapseNat`,
  `Papers.arxiv_2110_01375.not_isMacroUniform_oddCollapseNat`:
  positive and negative witnesses on `ℕ`.

## Source correspondence

- `main.tex`:
  - Section 1 (coarse balls, boundedness, bornologous, macro-uniform, asymorphism, discrete/thin
    coarse spaces): `ball`, `setBall`, `IsProtasovCoarseBounded`,
    `isProtasovCoarseBounded_iff_isBounded`, `IsBornologousMap`, `isBornologousMap_iff`,
    `isBornologousMap_iff_locallyBoundedMap`, `IsMacroUniform`, `isMacroUniform_iff`,
    `IsAsymorphism`, `isAsymorphism_equiv_iff`, `isAsymorphism_perm_iff`,
    `IsDiscreteCoarseSpace`, `isDiscreteCoarseSpace_iff_eq_ofBornology`.
  - Section 1 & Section 2 (`Theorem 1` and `Proof of Theorem 1`): `theorem_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_01375

open Filter Function Set
open scoped SetRel

section BallsAndBoundedness

/-- The entourage ball $E[x] = \{y \in X : (x, y) \in E\}$ of radius `E` around `x`. -/
@[expose] def ball {X : Type*} (E : SetRel X X) (x : X) : Set X := E.image {x}

/-- Unfolding equation for `ball`. -/
theorem ball_def {X : Type*} (E : SetRel X X) (x : X) : ball E x = E.image {x} := rfl

/-- Membership characterization for `ball E x`. -/
@[simp] theorem mem_ball_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ ball E x ↔ (x, y) ∈ E := by
  simp [ball]

/-- The entourage ball $E[A] = \bigcup_{a \in A} E[a]$ of radius `E` around `A`. -/
@[expose] def setBall {X : Type*} (E : SetRel X X) (A : Set X) : Set X := E.image A

/-- Unfolding equation for `setBall`. -/
theorem setBall_def {X : Type*} (E : SetRel X X) (A : Set X) : setBall E A = E.image A := rfl

/-- Membership characterization for `setBall E A`. -/
@[simp] theorem mem_setBall_iff {X : Type*} {E : SetRel X X} {A : Set X} {y : X} :
    y ∈ setBall E A ↔ ∃ x ∈ A, (x, y) ∈ E := Iff.rfl

/-- `setBall E A` is the indexed union of single-point balls `ball E a` over `a ∈ A`. -/
theorem setBall_eq_biUnion {X : Type*} (E : SetRel X X) (A : Set X) :
    setBall E A = ⋃ a ∈ A, ball E a := by
  ext y; simp

/-- `setBall E {x}` coincides with `ball E x`. -/
@[simp] theorem setBall_singleton {X : Type*} (E : SetRel X X) (x : X) :
    setBall E {x} = ball E x := by
  ext y; simp

/-- Protasov's single-ball boundedness predicate: $B \subseteq E[x]$ for some controlled relation
`E` and basepoint `x : X`. -/
def IsProtasovCoarseBounded {X : Type*} [CoarseSpace X] (B : Set X) : Prop :=
  ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∃ x : X, B ⊆ ball E x

/-- Unfolding characterization of `IsProtasovCoarseBounded`. -/
theorem isProtasovCoarseBounded_def {X : Type*} [CoarseSpace X] (B : Set X) :
    IsProtasovCoarseBounded B ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∃ x : X, B ⊆ ball E x := Iff.rfl

/-- Equivalence characterization of `IsProtasovCoarseBounded`. -/
theorem isProtasovCoarseBounded_iff {X : Type*} [CoarseSpace X] {B : Set X} :
    IsProtasovCoarseBounded B ↔
      ∃ E : SetRel X X, CoarseSpace.IsControlled E ∧ ∃ x : X, B ⊆ ball E x := Iff.rfl

/-- In any nonempty coarsely connected coarse space, Protasov's single-ball boundedness
`IsProtasovCoarseBounded B` coincides with `CoarseSpace.IsBounded B`. -/
theorem isProtasovCoarseBounded_iff_isBounded {X : Type*} [CoarseSpace X]
    [CoarseSpace.IsConnected X] [Nonempty X] {B : Set X} :
    IsProtasovCoarseBounded B ↔ CoarseSpace.IsBounded B := by
  refine ⟨fun ⟨E, hE, x, hsub⟩ ↦ ⟨{x}, finite_singleton x, E, hE, hsub⟩, ?_⟩
  rintro ⟨F, hF, E₀, hE₀, hsub⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hfin : (({x₀} : Set X) ×ˢ F).Finite := (finite_singleton x₀).prod hF
  refine ⟨({x₀} ×ˢ F) ○ E₀, hfin.isControlled.comp hE₀, x₀, fun b hb ↦ ?_⟩
  rcases hsub hb with ⟨u, huF, hub⟩
  exact mem_ball_iff.mpr ⟨u, ⟨mem_singleton x₀, huF⟩, hub⟩

end BallsAndBoundedness

section MapsAndAsymorphisms

/-- A map $f : X \to X'$ between coarse spaces is **bornologous** in Protasov's sense if it sends
bounded subsets of $X$ to bounded subsets of $X'$. -/
def IsBornologousMap {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') : Prop :=
  ∀ ⦃B : Set X⦄, CoarseSpace.IsBounded B → CoarseSpace.IsBounded (f '' B)

/-- Unfolding characterization of `IsBornologousMap`. -/
theorem isBornologousMap_def {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') :
    IsBornologousMap f ↔
      ∀ ⦃B : Set X⦄, CoarseSpace.IsBounded B → CoarseSpace.IsBounded (f '' B) := Iff.rfl

/-- Equivalence characterization of `IsBornologousMap`. -/
theorem isBornologousMap_iff {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] {f : X → X'} :
    IsBornologousMap f ↔
      ∀ ⦃B : Set X⦄, CoarseSpace.IsBounded B → CoarseSpace.IsBounded (f '' B) := Iff.rfl

/-- `IsBornologousMap f` holds iff `f` is the underlying function of a `LocallyBoundedMap` between
the induced covering bornologies `CoarseSpace.toBornology X` and `CoarseSpace.toBornology X'`. -/
theorem isBornologousMap_iff_locallyBoundedMap {X X' : Type*} [CoarseSpace X] [CoarseSpace X']
    {f : X → X'} :
    IsBornologousMap f ↔
      ∃ φ : @LocallyBoundedMap X X' (CoarseSpace.toBornology X) (CoarseSpace.toBornology X'),
        ⇑φ = f := by
  refine ⟨fun hf ↦ ⟨@LocallyBoundedMap.mk X X' (CoarseSpace.toBornology X)
    (CoarseSpace.toBornology X') f
    ((@Bornology.comap_cobounded_le_iff X X' (CoarseSpace.toBornology X)
      (CoarseSpace.toBornology X')).mpr fun B hB ↦
      CoarseSpace.isBounded_toBornology_iff.mpr
        (hf (CoarseSpace.isBounded_toBornology_iff.mp hB))), rfl⟩, ?_⟩
  rintro ⟨φ, rfl⟩ B hB
  exact CoarseSpace.isBounded_toBornology_iff.mp
    (@Bornology.IsBounded.image _ X X' _ (CoarseSpace.toBornology X)
      (CoarseSpace.toBornology X') _ φ B (CoarseSpace.isBounded_toBornology_iff.mpr hB))

/-- A map $f : X \to X'$ between coarse spaces is **macro-uniform** if $(f \times f)(E)$ is
controlled in $X'$ for every controlled relation $E$ on $X$ (`CoarseSpace.IsBornologous`). -/
def IsMacroUniform {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') : Prop :=
  CoarseSpace.IsBornologous f

/-- Unfolding characterization of `IsMacroUniform`. -/
theorem isMacroUniform_def {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') :
    IsMacroUniform f ↔ CoarseSpace.IsBornologous f := Iff.rfl

/-- Entourage characterization of `IsMacroUniform`. -/
theorem isMacroUniform_iff {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] {f : X → X'} :
    IsMacroUniform f ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
        CoarseSpace.IsControlled (Prod.map f f '' E) := Iff.rfl

/-- Pointwise-entourage characterization of `IsMacroUniform`, matching the wording in Protasov's
definition: for each controlled $E$ there exists controlled $E'$ with $(f(x), f(y)) \in E'$
whenever $(x, y) \in E$. -/
theorem isMacroUniform_iff_exists_isControlled {X X' : Type*} [CoarseSpace X] [CoarseSpace X']
    {f : X → X'} :
    IsMacroUniform f ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
        ∃ E' : SetRel X' X', CoarseSpace.IsControlled E' ∧
          ∀ ⦃x y : X⦄, (x, y) ∈ E → (f x, f y) ∈ E' := by
  refine ⟨fun hf E hE ↦ ⟨Prod.map f f '' E, hf hE, fun x y hxy ↦ ⟨(x, y), hxy, rfl⟩⟩, ?_⟩
  intro h E hE
  rcases h hE with ⟨E', hE', hsub⟩
  refine hE'.mono ?_
  rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
  exact hsub hxy

/-- Every macro-uniform map is bornologous in Protasov's sense. -/
theorem IsMacroUniform.isBornologousMap {X X' : Type*} [CoarseSpace X] [CoarseSpace X']
    {f : X → X'} (hf : IsMacroUniform f) : IsBornologousMap f :=
  fun _ hB ↦ CoarseSpace.IsBornologous.isBounded_image hf hB

/-- A map $f : X \to X'$ between coarse spaces is an **asymorphism** if $f$ is bijective and both
$f$ and $f^{-1}$ are macro-uniform. -/
def IsAsymorphism {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') : Prop :=
  Function.Bijective f ∧ IsMacroUniform f ∧
    ∃ g : X' → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧ IsMacroUniform g

/-- Unfolding characterization of `IsAsymorphism`. -/
theorem isAsymorphism_def {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (f : X → X') :
    IsAsymorphism f ↔
      Function.Bijective f ∧ IsMacroUniform f ∧
        ∃ g : X' → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          IsMacroUniform g := Iff.rfl

/-- Equivalence characterization of `IsAsymorphism`. -/
theorem isAsymorphism_iff {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] {f : X → X'} :
    IsAsymorphism f ↔
      Function.Bijective f ∧ IsMacroUniform f ∧
        ∃ g : X' → X, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          IsMacroUniform g := Iff.rfl

/-- An equivalence $e : X \simeq X'$ is an asymorphism if and only if both $e$ and $e^{-1}$ are
macro-uniform. -/
theorem isAsymorphism_equiv_iff {X X' : Type*} [CoarseSpace X] [CoarseSpace X'] (e : X ≃ X') :
    IsAsymorphism e ↔ IsMacroUniform e ∧ IsMacroUniform e.symm := by
  refine ⟨fun ⟨_, he, g, hgf, _, hg⟩ ↦ ⟨he, ?_⟩,
    fun ⟨he, hsymm⟩ ↦ ⟨e.bijective, he, e.symm, e.left_inv, e.right_inv, hsymm⟩⟩
  have hEq : g = e.symm := by
    funext y
    calc
      g y = g (e (e.symm y)) := by rw [e.apply_symm_apply]
      _ = e.symm y := hgf (e.symm y)
  rwa [← hEq]

/-- A permutation $h \in \mathrm{Perm}(X)$ is an asymorphism if and only if both $h$ and
$h^{-1}$ are macro-uniform. -/
theorem isAsymorphism_perm_iff {X : Type*} [CoarseSpace X] (h : Equiv.Perm X) :
    IsAsymorphism h ↔ IsMacroUniform h ∧ IsMacroUniform h.symm :=
  isAsymorphism_equiv_iff h

end MapsAndAsymorphisms

section DiscreteCoarseSpaces

/-- A coarse space $X$ is **discrete** (or **thin**) if for every controlled relation $E$ on $X$
there exists a bounded set $B \subseteq X$ such that $E[x] \subseteq \{x\}$ for all $x \notin B$. -/
def IsDiscreteCoarseSpace (X : Type*) [CoarseSpace X] : Prop :=
  ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
    ∃ B : Set X, CoarseSpace.IsBounded B ∧ ∀ x ∉ B, ball E x ⊆ {x}

/-- Unfolding characterization of `IsDiscreteCoarseSpace`. -/
theorem isDiscreteCoarseSpace_def (X : Type*) [CoarseSpace X] :
    IsDiscreteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
        ∃ B : Set X, CoarseSpace.IsBounded B ∧ ∀ x ∉ B, ball E x ⊆ {x} := Iff.rfl

/-- Equivalence characterization of `IsDiscreteCoarseSpace`. -/
theorem isDiscreteCoarseSpace_iff {X : Type*} [CoarseSpace X] :
    IsDiscreteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E →
        ∃ B : Set X, CoarseSpace.IsBounded B ∧ ∀ x ∉ B, ball E x ⊆ {x} := Iff.rfl

/-- For reflexive controlled entourages $E$, `IsDiscreteCoarseSpace X` is equivalent to the exact
equality $E[x] = \{x\}$ outside a bounded set $B$. -/
theorem isDiscreteCoarseSpace_iff_eq_singleton {X : Type*} [CoarseSpace X] :
    IsDiscreteCoarseSpace X ↔
      ∀ ⦃E : SetRel X X⦄, CoarseSpace.IsControlled E → SetRel.id ⊆ E →
        ∃ B : Set X, CoarseSpace.IsBounded B ∧ ∀ x ∉ B, ball E x = {x} := by
  refine ⟨fun hdisc E hE hid ↦ ?_, fun hrefl E hE ↦ ?_⟩
  · rcases hdisc hE with ⟨B, hB, hball⟩
    refine ⟨B, hB, fun x hxB ↦ Subset.antisymm (hball x hxB) ?_⟩
    exact singleton_subset_iff.mpr (mem_ball_iff.mpr (hid rfl))
  · rcases hrefl (CoarseSpace.isControlled_id.union hE) subset_union_left with ⟨B, hB, hball⟩
    refine ⟨B, hB, fun x hxB ↦ ?_⟩
    rw [← hball x hxB]
    exact fun y hy ↦ mem_ball_iff.mpr (Or.inr (mem_ball_iff.mp hy))

/-- A coarsely connected coarse space $X$ is discrete if and only if its coarse structure coincides
with the bornological coarse structure $\mathcal{E}_{\mathcal{B}}$ induced by its bornology
$\mathcal{B} = \mathcal{B}_{(X, \mathcal{E})}$. -/
theorem isDiscreteCoarseSpace_iff_eq_ofBornology (X : Type*) [CoarseSpace X]
    [CoarseSpace.IsConnected X] :
    IsDiscreteCoarseSpace X ↔
      ‹CoarseSpace X› = @CoarseSpace.ofBornology X (CoarseSpace.toBornology X) := by
  refine ⟨fun hdisc ↦ CoarseSpace.ext fun E ↦ ?_, fun hEq E hE ↦ ?_⟩
  · rw [@CoarseSpace.isControlled_ofBornology_iff X (CoarseSpace.toBornology X)]
    refine ⟨fun hE ↦ ?_, ?_⟩
    · rcases hdisc (hE.union hE.inv) with ⟨B, hB, hball⟩
      refine ⟨B, CoarseSpace.isBounded_toBornology_iff.mpr hB, fun ⟨x, y⟩ hxy ↦ ?_⟩
      classical
      by_cases hxy_eq : x = y
      · exact Or.inl hxy_eq
      · have hxB : x ∈ B := by
          by_contra hxB
          have hy_mem : y ∈ ball (E ∪ E.inv) x := mem_ball_iff.mpr (Or.inl hxy)
          exact hxy_eq (mem_singleton_iff.mp (hball x hxB hy_mem)).symm
        have hyB : y ∈ B := by
          by_contra hyB
          have hx_mem : x ∈ ball (E ∪ E.inv) y := mem_ball_iff.mpr (Or.inr hxy)
          exact hxy_eq (mem_singleton_iff.mp (hball y hyB hx_mem))
        exact Or.inr ⟨hxB, hyB⟩
    · rintro ⟨B, hB, hsub⟩
      have hB' : CoarseSpace.IsBounded B := CoarseSpace.isBounded_toBornology_iff.mp hB
      have hBB : CoarseSpace.IsControlled (B ×ˢ B) :=
        CoarseSpace.isBounded_iff_isSmall.mp hB'
      exact (CoarseSpace.isControlled_id.union hBB).mono hsub
  · have hctrl : @CoarseSpace.IsControlled X
        (@CoarseSpace.ofBornology X (CoarseSpace.toBornology X)) E := hEq ▸ hE
    rcases (@CoarseSpace.isControlled_ofBornology_iff X
      (CoarseSpace.toBornology X)).mp hctrl with ⟨B, hB, hsub⟩
    refine ⟨B, CoarseSpace.isBounded_toBornology_iff.mp hB, fun x hxB y hy ↦ ?_⟩
    rcases hsub (mem_ball_iff.mp hy) with hid | ⟨hx_in, _⟩
    · exact mem_singleton_iff.mpr (SetRel.mem_id.mp hid).symm
    · exact False.elim (hxB hx_in)

end DiscreteCoarseSpaces

section TheoremOne

private def IsPartialMatching {X : Type*} (E S : SetRel X X) : Prop :=
  S ⊆ E ∧
    (∀ ⦃x y₁ y₂ : X⦄, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ = y₂) ∧
    (∀ ⦃x₁ x₂ y : X⦄, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ = x₂) ∧
    Disjoint (Prod.fst '' S) (Prod.snd '' S)

private lemma exists_maximal_isPartialMatching {X : Type*} (E : SetRel X X) :
    ∃ S : SetRel X X, Maximal (IsPartialMatching E) S := by
  refine zorn_subset {S : SetRel X X | IsPartialMatching E S} fun 𝒞 h𝒞 hchain ↦ ?_
  refine ⟨⋃₀ 𝒞, ⟨?_, ?_, ?_, ?_⟩, fun _ hS ↦ subset_sUnion_of_mem hS⟩
  · rintro p ⟨S, hS, hpS⟩
    exact (h𝒞 hS).1 hpS
  · rintro x y₁ y₂ ⟨S₁, hS₁, hp₁⟩ ⟨S₂, hS₂, hp₂⟩
    by_cases h12 : S₁ = S₂
    · subst h12; exact (h𝒞 hS₁).2.1 hp₁ hp₂
    · rcases hchain hS₁ hS₂ h12 with hsub | hsub
      · exact (h𝒞 hS₂).2.1 (hsub hp₁) hp₂
      · exact (h𝒞 hS₁).2.1 hp₁ (hsub hp₂)
  · rintro x₁ x₂ y ⟨S₁, hS₁, hp₁⟩ ⟨S₂, hS₂, hp₂⟩
    by_cases h12 : S₁ = S₂
    · subst h12; exact (h𝒞 hS₁).2.2.1 hp₁ hp₂
    · rcases hchain hS₁ hS₂ h12 with hsub | hsub
      · exact (h𝒞 hS₂).2.2.1 (hsub hp₁) hp₂
      · exact (h𝒞 hS₁).2.2.1 hp₁ (hsub hp₂)
  · refine disjoint_left.mpr ?_
    rintro z ⟨p₁, ⟨S₁, hS₁, hp₁⟩, rfl⟩ ⟨p₂, ⟨S₂, hS₂, hp₂⟩, hp₂_eq⟩
    by_cases h12 : S₁ = S₂
    · subst h12
      exact disjoint_left.mp (h𝒞 hS₁).2.2.2 ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hp₂_eq⟩
    · rcases hchain hS₁ hS₂ h12 with hsub | hsub
      · exact disjoint_left.mp (h𝒞 hS₂).2.2.2 ⟨p₁, hsub hp₁, rfl⟩ ⟨p₂, hp₂, hp₂_eq⟩
      · exact disjoint_left.mp (h𝒞 hS₁).2.2.2 ⟨p₁, hp₁, rfl⟩ ⟨p₂, hsub hp₂, hp₂_eq⟩

private lemma insert_isPartialMatching {X : Type*} {E S : SetRel X X} (hS : IsPartialMatching E S)
    {x₀ y₀ : X} (hxy₀ : (x₀, y₀) ∈ E) (hy₀_ne : y₀ ≠ x₀)
    (hx₀A : x₀ ∉ Prod.fst '' S) (hx₀Y : x₀ ∉ Prod.snd '' S)
    (hy₀A : y₀ ∉ Prod.fst '' S) (hy₀Y : y₀ ∉ Prod.snd '' S) :
    IsPartialMatching E (insert (x₀, y₀) S) := by
  refine ⟨insert_subset hxy₀ hS.1, ?_, ?_, ?_⟩
  · intro x y₁ y₂ h₁ h₂
    rcases mem_insert_iff.mp h₁ with h₁' | h₁' <;>
      rcases mem_insert_iff.mp h₂ with h₂' | h₂'
    · exact (Prod.mk.inj h₁').2.trans (Prod.mk.inj h₂').2.symm
    · rcases Prod.mk.inj h₁' with ⟨rfl, rfl⟩
      exact False.elim (hx₀A ⟨(x, y₂), h₂', rfl⟩)
    · rcases Prod.mk.inj h₂' with ⟨rfl, rfl⟩
      exact False.elim (hx₀A ⟨(x, y₁), h₁', rfl⟩)
    · exact hS.2.1 h₁' h₂'
  · intro x₁ x₂ y h₁ h₂
    rcases mem_insert_iff.mp h₁ with h₁' | h₁' <;>
      rcases mem_insert_iff.mp h₂ with h₂' | h₂'
    · exact (Prod.mk.inj h₁').1.trans (Prod.mk.inj h₂').1.symm
    · rcases Prod.mk.inj h₁' with ⟨rfl, rfl⟩
      exact False.elim (hy₀Y ⟨(x₂, y), h₂', rfl⟩)
    · rcases Prod.mk.inj h₂' with ⟨rfl, rfl⟩
      exact False.elim (hy₀Y ⟨(x₁, y), h₁', rfl⟩)
    · exact hS.2.2.1 h₁' h₂'
  · rw [image_insert_eq, image_insert_eq, disjoint_insert_left, disjoint_insert_right]
    refine ⟨?_, ?_, ?_⟩
    · rintro (h | hx₀_in_Y)
      · exact hy₀_ne h.symm
      · exact hx₀Y hx₀_in_Y
    · exact hy₀A
    · exact hS.2.2.2

private lemma not_isBounded_fst_of_maximal_isPartialMatching {X : Type*} [CoarseSpace X]
    {E : SetRel X X} (hE : CoarseSpace.IsControlled E)
    (hunb : ∀ B : Set X, CoarseSpace.IsBounded B → ∃ x ∉ B, ∃ y, (x, y) ∈ E ∧ y ≠ x)
    {S : SetRel X X} (hmax : Maximal (IsPartialMatching E) S) :
    ¬ CoarseSpace.IsBounded (Prod.fst '' S) := by
  intro hA
  have hS : IsPartialMatching E S := hmax.prop
  have hY_sub : Prod.snd '' S ⊆ E.image (Prod.fst '' S) := by
    rintro y ⟨⟨x, y'⟩, hxyS, rfl⟩
    exact ⟨x, ⟨(x, y'), hxyS, rfl⟩, hS.1 hxyS⟩
  have hY : CoarseSpace.IsBounded (Prod.snd '' S) :=
    (hA.image_isControlled hE).mono hY_sub
  let K : Set X :=
    (Prod.fst '' S) ∪ (Prod.snd '' S) ∪ E.inv.image (Prod.fst '' S) ∪ E.inv.image (Prod.snd '' S)
  have hK : CoarseSpace.IsBounded K :=
    ((hA.union hY).union (hA.image_isControlled hE.inv)).union (hY.image_isControlled hE.inv)
  rcases hunb K hK with ⟨x₀, hx₀K, y₀, hxy₀, hy₀_ne⟩
  have hx₀A : x₀ ∉ Prod.fst '' S := fun h ↦ hx₀K (Or.inl (Or.inl (Or.inl h)))
  have hx₀Y : x₀ ∉ Prod.snd '' S := fun h ↦ hx₀K (Or.inl (Or.inl (Or.inr h)))
  have hy₀A : y₀ ∉ Prod.fst '' S := fun h ↦ hx₀K (Or.inl (Or.inr ⟨y₀, h, hxy₀⟩))
  have hy₀Y : y₀ ∉ Prod.snd '' S := fun h ↦ hx₀K (Or.inr ⟨y₀, h, hxy₀⟩)
  have hS' : IsPartialMatching E (insert (x₀, y₀) S) :=
    insert_isPartialMatching hS hxy₀ hy₀_ne hx₀A hx₀Y hy₀A hy₀Y
  have hmem : (x₀, y₀) ∈ S :=
    hmax.le_of_ge hS' (subset_insert (x₀, y₀) S) (mem_insert (x₀, y₀) S)
  exact hx₀A ⟨(x₀, y₀), hmem, rfl⟩

/-- **Protasov's Theorem 1**: Every bornologous self-map $f : X \to X$ of a coarsely connected
coarse space $(X, \mathcal{E})$ is macro-uniform if and only if $(X, \mathcal{E})$ is discrete. -/
theorem theorem_one (X : Type*) [CoarseSpace X] [CoarseSpace.IsConnected X] :
    (∀ f : X → X, IsBornologousMap f → IsMacroUniform f) ↔ IsDiscreteCoarseSpace X := by
  refine ⟨?_, fun hdisc f hf E hE ↦ ?_⟩
  · intro hfor
    by_contra hnot
    unfold IsDiscreteCoarseSpace at hnot
    push Not at hnot
    rcases hnot with ⟨E, hE, hunb_ball⟩
    have hunb : ∀ B : Set X, CoarseSpace.IsBounded B → ∃ x ∉ B, ∃ y, (x, y) ∈ E ∧ y ≠ x := by
      intro B hB
      rcases hunb_ball B hB with ⟨x, hxB, hball_not⟩
      rcases not_subset.mp hball_not with ⟨y, hy_ball, hy_ne⟩
      exact ⟨x, hxB, y, mem_ball_iff.mp hy_ball, mem_singleton_iff.not.mp hy_ne⟩
    rcases exists_maximal_isPartialMatching E with ⟨S, hmax⟩
    have hS : IsPartialMatching E S := hmax.prop
    have hA_unb : ¬ CoarseSpace.IsBounded (Prod.fst '' S) :=
      not_isBounded_fst_of_maximal_isPartialMatching hE hunb hmax
    have hA_ne : (Prod.fst '' S).Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro hemp
      exact hA_unb (hemp ▸ CoarseSpace.isBounded_empty)
    rcases hA_ne with ⟨a₀, ⟨p₀, hp₀S, rfl⟩⟩
    let y₀ : X := p₀.2
    classical
    let f : X → X := fun z ↦ if z ∈ Prod.snd '' S then y₀ else z
    have hf_born : IsBornologousMap f := by
      intro B hB
      refine (hB.union (CoarseSpace.isBounded_singleton y₀)).mono ?_
      rintro _ ⟨b, hbB, rfl⟩
      dsimp only [f]
      split_ifs
      · exact Or.inr (mem_singleton y₀)
      · exact Or.inl hbB
    have hf_mu : IsMacroUniform f := hfor f hf_born
    have hImg : CoarseSpace.IsControlled (Prod.map f f '' E) := hf_mu hE
    have hA_sub : Prod.fst '' S ⊆ (SetRel.inv (Prod.map f f '' E)).image {y₀} := by
      rintro a ⟨⟨a', y⟩, hayS, rfl⟩
      have ha_not_Y : a' ∉ Prod.snd '' S :=
        disjoint_left.mp hS.2.2.2 ⟨(a', y), hayS, rfl⟩
      have hy_in_Y : y ∈ Prod.snd '' S := ⟨(a', y), hayS, rfl⟩
      have hfa : f a' = a' := ite_eq_right_iff.mpr fun h ↦ False.elim (ha_not_Y h)
      have hfy : f y = y₀ := ite_eq_left_iff.mpr fun h ↦ False.elim (h hy_in_Y)
      refine ⟨y₀, mem_singleton y₀, ?_⟩
      rw [SetRel.mem_inv, ← hfa, ← hfy]
      exact ⟨(a', y), hS.1 hayS, rfl⟩
    exact hA_unb ⟨{y₀}, finite_singleton y₀, SetRel.inv (Prod.map f f '' E), hImg.inv, hA_sub⟩
  · rcases hdisc hE with ⟨B, hB, hball⟩
    let C : Set X := B ∪ setBall E B
    have hC : CoarseSpace.IsBounded C := hB.union (hB.image_isControlled hE)
    have hfC : CoarseSpace.IsBounded (f '' C) := hf hC
    have hsmall : CoarseSpace.IsControlled ((f '' C) ×ˢ (f '' C)) :=
      CoarseSpace.isBounded_iff_isSmall.mp hfC
    refine (CoarseSpace.isControlled_id.union hsmall).mono ?_
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    classical
    by_cases hxB : x ∈ B
    · have hxC : x ∈ C := Or.inl hxB
      have hyC : y ∈ C := Or.inr ⟨x, hxB, hxy⟩
      exact Or.inr ⟨mem_image_of_mem f hxC, mem_image_of_mem f hyC⟩
    · have hyx : y = x := mem_singleton_iff.mp (hball x hxB (mem_ball_iff.mpr hxy))
      exact Or.inl (congrArg f hyx).symm

end TheoremOne

section Witnesses

/-- Positive witness: `CoarseSpace.minConnected ℕ` is a discrete coarse space. -/
theorem isDiscreteCoarseSpace_minConnected_nat :
    @IsDiscreteCoarseSpace ℕ (CoarseSpace.minConnected ℕ) := by
  intro E hE
  have hfin : (E \ SetRel.id).Finite := CoarseSpace.isControlled_minConnected_iff.mp hE
  refine ⟨Prod.fst '' (E \ SetRel.id),
    @CoarseSpace.IsBounded.of_finite ℕ (CoarseSpace.minConnected ℕ) _ (hfin.image Prod.fst),
    fun x hxB y hy ↦ ?_⟩
  classical
  by_contra hy_ne
  have hxy : (x, y) ∈ E := mem_ball_iff.mp hy
  have hxy_ne : x ≠ y := fun h ↦ hy_ne (mem_singleton_iff.mpr h.symm)
  exact hxB ⟨(x, y), ⟨hxy, hxy_ne⟩, rfl⟩

/-- Positive witness: every bornologous self-map on `CoarseSpace.minConnected ℕ` is
macro-uniform. -/
theorem forall_isBornologousMap_isMacroUniform_minConnected_nat :
    ∀ f : ℕ → ℕ,
      @IsBornologousMap ℕ ℕ (CoarseSpace.minConnected ℕ) (CoarseSpace.minConnected ℕ) f →
        @IsMacroUniform ℕ ℕ (CoarseSpace.minConnected ℕ) (CoarseSpace.minConnected ℕ) f :=
  (@theorem_one ℕ (CoarseSpace.minConnected ℕ) (CoarseSpace.isConnected_minConnected ℕ)).mpr
    isDiscreteCoarseSpace_minConnected_nat

/-- Negative witness: the standard metric coarse structure `CoarseSpace.ofPseudoMetricSpace ℕ` is
not discrete. -/
theorem not_isDiscreteCoarseSpace_ofPseudoMetricSpace_nat :
    ¬ @IsDiscreteCoarseSpace ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) := by
  intro hdisc
  let E : SetRel ℕ ℕ := range fun n : ℕ ↦ (n, n + 1)
  have hE : @CoarseSpace.IsControlled ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) E := by
    refine CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [Nat.dist_eq]
  rcases hdisc hE with ⟨B, hB, hball⟩
  have hB_met : Bornology.IsBounded B := CoarseSpace.isBounded_ofPseudoMetricSpace_iff.mp hB
  rcases (Metric.isBounded_iff_exists_ge 0).mp hB_met with ⟨R, _, hR⟩
  obtain ⟨n, hnB⟩ : ∃ n : ℕ, n ∉ B := by
    by_cases hBe : B = ∅
    · subst hBe; exact ⟨0, notMem_empty 0⟩
    · rcases nonempty_iff_ne_empty.mpr hBe with ⟨b₀, hb₀⟩
      refine ⟨b₀ + ⌊R⌋₊ + 1, fun hnB ↦ ?_⟩
      have hdist : dist b₀ (b₀ + ⌊R⌋₊ + 1) ≤ R := hR hb₀ hnB
      have hcast : dist b₀ (b₀ + ⌊R⌋₊ + 1) = (⌊R⌋₊ : ℝ) + 1 := by
        rw [Nat.dist_eq]
        push_cast
        rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) ⌊R⌋₊])]
        ring
      rw [hcast] at hdist
      linarith [Nat.lt_floor_add_one R]
  have hsucc : n + 1 ∈ ball E n := mem_ball_iff.mpr ⟨n, rfl⟩
  exact Nat.succ_ne_self n (mem_singleton_iff.mp (hball n hnB hsucc))

/-- Explicit self-map on `ℕ` sending odd integers to `1` and fixing even integers. -/
@[expose] def oddCollapseNat (n : ℕ) : ℕ := if n % 2 = 1 then 1 else n

/-- Unfolding equation for `oddCollapseNat`. -/
theorem oddCollapseNat_def : oddCollapseNat = fun n ↦ if n % 2 = 1 then 1 else n := rfl

/-- Evaluation lemma for `oddCollapseNat`. -/
@[simp] theorem oddCollapseNat_apply (n : ℕ) :
    oddCollapseNat n = if n % 2 = 1 then 1 else n := rfl

/-- Negative witness: `oddCollapseNat` is bornologous on `CoarseSpace.ofPseudoMetricSpace ℕ`. -/
theorem isBornologousMap_oddCollapseNat :
    @IsBornologousMap ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
      (CoarseSpace.ofPseudoMetricSpace ℕ) oddCollapseNat := by
  intro B hB
  have hunion : @CoarseSpace.IsBounded ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) (B ∪ {1}) :=
    @CoarseSpace.IsBounded.union ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) B {1} hB
      (@CoarseSpace.isBounded_singleton ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) 1)
  refine @CoarseSpace.IsBounded.mono ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) _ _ hunion ?_
  rintro _ ⟨n, hnB, rfl⟩
  rw [oddCollapseNat_apply]
  split_ifs
  · exact Or.inr (mem_singleton 1)
  · exact Or.inl hnB

/-- Negative witness: `oddCollapseNat` is not macro-uniform on
`CoarseSpace.ofPseudoMetricSpace ℕ`. -/
theorem not_isMacroUniform_oddCollapseNat :
    ¬ @IsMacroUniform ℕ ℕ (CoarseSpace.ofPseudoMetricSpace ℕ)
      (CoarseSpace.ofPseudoMetricSpace ℕ) oddCollapseNat := by
  intro hmu
  let E : SetRel ℕ ℕ := range fun k : ℕ ↦ (2 * k, 2 * k + 1)
  have hE : @CoarseSpace.IsControlled ℕ (CoarseSpace.ofPseudoMetricSpace ℕ) E := by
    refine CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, ?_⟩
    rintro _ ⟨k, rfl⟩
    simp [Nat.dist_eq]
  rcases CoarseSpace.isControlled_ofPseudoMetricSpace_iff.mp (hmu hE) with ⟨R, _, hR⟩
  let k : ℕ := ⌊R⌋₊ + 2
  have hmem : (2 * k, 1) ∈ Prod.map oddCollapseNat oddCollapseNat '' E := by
    refine ⟨(2 * k, 2 * k + 1), ⟨k, rfl⟩, Prod.ext ?_ ?_⟩
    · simp only [Prod.map_fst, oddCollapseNat_apply, Nat.mul_mod_right, zero_ne_one, ↓reduceIte]
    · simp only [Prod.map_snd, oddCollapseNat_apply, Nat.add_mod, Nat.mul_mod_right, zero_add,
        ↓reduceIte]
  have hdist : dist (2 * k) 1 ≤ R := hR (2 * k, 1) hmem
  have hcast : dist (2 * k) 1 = 2 * (⌊R⌋₊ : ℝ) + 3 := by
    rw [Nat.dist_eq]
    dsimp only [k]
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) ⌊R⌋₊])]
    ring
  rw [hcast] at hdist
  linarith [Nat.cast_nonneg (α := ℝ) ⌊R⌋₊, Nat.lt_floor_add_one R]

end Witnesses

end Papers.arxiv_2110_01375
