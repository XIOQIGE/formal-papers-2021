module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Monotone and cone preserving mappings on posets",
arXiv:2102.13109 (staged LaTeX source dated 2021-02-25), https://arxiv.org/abs/2102.13109.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Hom.ConePreserving.Semilattice
public import Papers.arxiv_2102_13109.Defs

/-!
# Chains, Semilattices, Products, and Minimal Obstructions (`arXiv:2102.13109`, §4)

Formalization of Section 4 ("Chains") of Ivan Chajda and Helmut Länger,
*Monotone and cone preserving mappings on posets*
(`main.tex`, `arXiv:2102.13109`):

1. **Upper-cone-preserving maps on chains**: a strictly monotone self-map on a chain is upper cone
   preserving if and only if its range is an upper set
   (`strictMono_isUpperConePreserving_iff_range_isUpperSet`), and more generally a monotone
   self-map on a chain is upper cone preserving if and only if every principal upper cone
   `upperCone {f x}` is contained in `Set.range f`
   (`monotone_isUpperConePreserving_iff_upperCone_subset_range`).
2. **Semilattice and lattice characterizations of chains**: a join-semilattice, meet-semilattice,
   or lattice is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone endomap preserves the
   corresponding operations (`semilatticeSup_isChain_iff_forall_monotone_sup_eq`,
   `semilatticeSup_isChain_iff_forall_monotone_supHom`,
   `semilatticeInf_isChain_iff_forall_monotone_inf_eq`,
   `semilatticeInf_isChain_iff_forall_monotone_infHom`,
   `lattice_isChain_iff_forall_monotone_lattice_eq`,
   `lattice_isChain_iff_forall_monotone_latticeHom`).
3. **Direct products of chains and directly decomposable maps**: every monotone directly
   decomposable endomap on a product of two chains is a lattice homomorphism
   (`lattice_eq_of_monotone_directlyDecomposable_chains`,
   `exists_latticeHom_of_monotone_directlyDecomposable_chains`), and direct decomposability on
   products of nonempty sets is characterized by coordinatewise projection invariance
   (`isDirectlyDecomposable_iff_projections`).
4. **Minimal-upper-bound and Descending Chain Condition obstructions**: an incomparable pair whose
   binary upper cone admits a minimal element forces the existence of a monotone endomap failing
   strict upper cone preservation (`exists_monotone_image_upperCone_ne_of_minimal`), and hence
   every non-chain partial order satisfying the Descending Chain Condition (`WellFoundedLT`) admits
   a monotone endomap that is neither strictly upper cone preserving nor upper cone preserving
   (`exists_monotone_not_isStrictlyUpperConePreserving_of_dcc`).

## Main declarations

- **Chain cone-preservation criteria**:
  `Papers.arxiv_2102_13109.strictMono_isUpperConePreserving_iff_range_isUpperSet`,
  `Papers.arxiv_2102_13109.monotone_isUpperConePreserving_iff_upperCone_subset_range`.
- **Semilattice and lattice characterizations of chains**:
  `Papers.arxiv_2102_13109.semilatticeSup_isChain_iff_forall_monotone_sup_eq`,
  `Papers.arxiv_2102_13109.semilatticeSup_isChain_iff_forall_monotone_supHom`,
  `Papers.arxiv_2102_13109.semilatticeInf_isChain_iff_forall_monotone_inf_eq`,
  `Papers.arxiv_2102_13109.semilatticeInf_isChain_iff_forall_monotone_infHom`,
  `Papers.arxiv_2102_13109.lattice_isChain_iff_forall_monotone_lattice_eq`,
  `Papers.arxiv_2102_13109.lattice_isChain_iff_forall_monotone_latticeHom`.
- **Products of chains and directly decomposable maps**:
  `Papers.arxiv_2102_13109.lattice_eq_of_monotone_directlyDecomposable_chains`,
  `Papers.arxiv_2102_13109.exists_latticeHom_of_monotone_directlyDecomposable_chains`,
  `Papers.arxiv_2102_13109.isDirectlyDecomposable_iff_projections`.
- **Minimal-element and DCC obstructions**:
  `Papers.arxiv_2102_13109.exists_monotone_image_upperCone_ne_of_minimal`,
  `Papers.arxiv_2102_13109.exists_monotone_not_isStrictlyUpperConePreserving_of_dcc`.

## Source correspondence

- `main.tex`:
  - Section 4, Proposition 4.1 (lines 327–333):
    `strictMono_isUpperConePreserving_iff_range_isUpperSet`.
  - Section 4, Theorem 4.2 / `` (lines 337–365) and duality remark (line 367):
    `semilatticeSup_isChain_iff_forall_monotone_sup_eq`,
    `semilatticeSup_isChain_iff_forall_monotone_supHom`,
    `semilatticeInf_isChain_iff_forall_monotone_inf_eq`,
    `semilatticeInf_isChain_iff_forall_monotone_infHom`,
    `lattice_isChain_iff_forall_monotone_lattice_eq`,
    `lattice_isChain_iff_forall_monotone_latticeHom`.
  - Section 4, Corollary 4.3 (lines 377–383):
    `lattice_eq_of_monotone_directlyDecomposable_chains`,
    `exists_latticeHom_of_monotone_directlyDecomposable_chains`.
  - Section 4, Lemma 4.4 (lines 387–415): `isDirectlyDecomposable_iff_projections`.
  - Section 4, Theorem 4.5 (lines 419–434): `exists_monotone_image_upperCone_ne_of_minimal`.
  - Section 4, Corollary 4.6 (lines 436–438):
    `exists_monotone_not_isStrictlyUpperConePreserving_of_dcc`.
  - Section 4, Proposition 4.7 (lines 442–461):
    `monotone_isUpperConePreserving_iff_upperCone_subset_range`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_13109

open PaperLib.Order

/-! ### Strictly monotone mappings on chains -/

section StrictlyMonotoneChains

/-- On a linear order `P`, a strictly monotone self-map `f : P → P` is upper cone preserving if and
only if its range `Set.range f` is an upper set. -/
theorem strictMono_isUpperConePreserving_iff_range_isUpperSet {P : Type*} [LinearOrder P]
    {f : P → P} (hf : StrictMono f) :
    IsUpperConePreserving f ↔ IsUpperSet (Set.range f) :=
  StrictMono.isUpperConePreserving_iff_isUpperSet_range hf

end StrictlyMonotoneChains

/-! ### Semilattices, lattices, and chains -/

section SemilatticesAndChains

/-- A join-semilattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` preserves binary joins. -/
theorem semilatticeSup_isChain_iff_forall_monotone_sup_eq {P : Type*} [SemilatticeSup P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊔ b) = f a ⊔ f b :=
  stdTotal_iff_forall_monotone_sup_eq

/-- A join-semilattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` lifts to a bundled join-semilattice endomorphism `SupHom P P`. -/
theorem semilatticeSup_isChain_iff_forall_monotone_supHom {P : Type*} [SemilatticeSup P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : SupHom P P, (g : P → P) = f :=
  stdTotal_iff_forall_monotone_supHom

/-- A meet-semilattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` preserves binary meets. -/
theorem semilatticeInf_isChain_iff_forall_monotone_inf_eq {P : Type*} [SemilatticeInf P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊓ b) = f a ⊓ f b :=
  stdTotal_iff_forall_monotone_inf_eq

/-- A meet-semilattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` lifts to a bundled meet-semilattice endomorphism `InfHom P P`. -/
theorem semilatticeInf_isChain_iff_forall_monotone_infHom {P : Type*} [SemilatticeInf P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : InfHom P P, (g : P → P) = f :=
  stdTotal_iff_forall_monotone_infHom

/-- A lattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` preserves both binary joins and binary meets. -/
theorem lattice_isChain_iff_forall_monotone_lattice_eq {P : Type*} [Lattice P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∀ a b : P, f (a ⊔ b) = f a ⊔ f b ∧ f (a ⊓ b) = f a ⊓ f b :=
  stdTotal_iff_forall_monotone_lattice_eq

/-- A lattice `P` is a chain (`Std.Total (· ≤ ·)`) if and only if every monotone self-map
`f : P → P` lifts to a bundled lattice endomorphism `LatticeHom P P`. -/
theorem lattice_isChain_iff_forall_monotone_latticeHom {P : Type*} [Lattice P] :
    Std.Total (· ≤ · : P → P → Prop) ↔
      ∀ f : P → P, Monotone f → ∃ g : LatticeHom P P, (g : P → P) = f :=
  stdTotal_iff_forall_monotone_latticeHom

end SemilatticesAndChains

/-! ### Direct products of chains and directly decomposable mappings -/

section DirectlyDecomposableProducts

/-- Every monotone directly decomposable self-map `f : C₁ × C₂ → C₁ × C₂` on the product of two
linear orders preserves binary joins and binary meets. -/
theorem lattice_eq_of_monotone_directlyDecomposable_chains {C₁ C₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] {f : C₁ × C₂ → C₁ × C₂}
    (hf_mono : Monotone f) (hf_dec : IsDirectlyDecomposable f) (x y : C₁ × C₂) :
    f (x ⊔ y) = f x ⊔ f y ∧ f (x ⊓ y) = f x ⊓ f y :=
  hf_dec.lattice_eq_of_monotone hf_mono x y

/-- Every monotone directly decomposable self-map `f : C₁ × C₂ → C₁ × C₂` on the product of two
linear orders lifts to a bundled `LatticeHom (C₁ × C₂) (C₁ × C₂)`. -/
theorem exists_latticeHom_of_monotone_directlyDecomposable_chains {C₁ C₂ : Type*}
    [LinearOrder C₁] [LinearOrder C₂] {f : C₁ × C₂ → C₁ × C₂}
    (hf_mono : Monotone f) (hf_dec : IsDirectlyDecomposable f) :
    ∃ g : LatticeHom (C₁ × C₂) (C₁ × C₂), (g : C₁ × C₂ → C₁ × C₂) = f :=
  hf_dec.exists_latticeHom_of_monotone hf_mono

/-- For nonempty domain types `A₁, A₂` and arbitrary codomain types `B₁, B₂`, a map
`f : A₁ × A₂ → B₁ × B₂` is directly decomposable if and only if its first projection depends only
on the first coordinate and its second projection depends only on the second coordinate. -/
theorem isDirectlyDecomposable_iff_projections {A₁ A₂ B₁ B₂ : Type*}
    [Nonempty A₁] [Nonempty A₂] (f : A₁ × A₂ → B₁ × B₂) :
    IsDirectlyDecomposable f ↔
      ∀ x₁ y₁ : A₁, ∀ x₂ y₂ : A₂,
        (f (x₁, x₂)).1 = (f (x₁, y₂)).1 ∧ (f (x₁, x₂)).2 = (f (y₁, x₂)).2 :=
  isDirectlyDecomposable_iff_fst_snd_eq

end DirectlyDecomposableProducts

/-! ### Minimal elements in upper cones, the Descending Chain Condition, and chains -/

section MinimalObstructionsAndMonotoneChains

/-- If `a` and `b` are incomparable in a partial order `P` and `upperCone {a, b}` has a minimal
element, then there exists a monotone self-map `f : P → P` with
`f '' upperCone {a, b} ≠ upperCone {f a, f b}`, which is therefore not strictly upper cone
preserving. -/
theorem exists_monotone_image_upperCone_ne_of_minimal {P : Type*} [PartialOrder P] {a b : P}
    (hab : ¬ a ≤ b ∧ ¬ b ≤ a) (hmin : ∃ c : P, Minimal (· ∈ upperCone {a, b}) c) :
    ∃ f : P → P,
      Monotone f ∧
      f '' upperCone {a, b} ≠ upperCone {f a, f b} ∧
      ¬ IsStrictlyUpperConePreserving f := by
  obtain ⟨c, hc⟩ := hmin
  simp_rw [upperCone_def] at hc
  obtain ⟨f, hf_mono, hne, hnot_strict⟩ :=
    exists_monotone_image_upperBounds_ne_of_minimal ⟨hab.1, hab.2⟩ hc
  refine ⟨f, hf_mono, ?_, hnot_strict⟩
  rwa [upperCone_def, upperCone_def]

/-- If a partial order `P` is not a chain and satisfies the Descending Chain Condition
(`WellFoundedLT P`), then there exists a monotone self-map `f : P → P` that is neither strictly
upper cone preserving nor upper cone preserving. -/
theorem exists_monotone_not_isStrictlyUpperConePreserving_of_dcc {P : Type*} [PartialOrder P]
    (hnot : ¬ Std.Total (· ≤ · : P → P → Prop)) [WellFoundedLT P] :
    ∃ f : P → P, Monotone f ∧ ¬ IsStrictlyUpperConePreserving f ∧ ¬ IsUpperConePreserving f :=
  exists_monotone_not_isStrictlyUpperConePreserving_of_wellFoundedLT hnot

/-- On a linear order `C`, a monotone self-map `f : C → C` is upper cone preserving if and only if
`upperCone {f x} ⊆ Set.range f` for every `x : C`. -/
theorem monotone_isUpperConePreserving_iff_upperCone_subset_range {C : Type*} [LinearOrder C]
    {f : C → C} (hf : Monotone f) :
    IsUpperConePreserving f ↔ ∀ x : C, upperCone {f x} ⊆ Set.range f := by
  simp_rw [upperCone_singleton_eq_Ici]
  exact Monotone.isUpperConePreserving_iff_Ici_subset_range hf

end MinimalObstructionsAndMonotoneChains

end Papers.arxiv_2102_13109
