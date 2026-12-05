module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesús Efrén Pérez Terrazas, "A note on
   homological systems", arXiv:2105.02355, https://arxiv.org/abs/2105.02355. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2105_02355.HeightFiltration
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Module.Submodule.Quotient
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Well-Definedness, Additivity, and Direct-Summand Closure of $\Delta$-Filtrations

This module formalizes the three parts of Corollary `` in
`main.tex` (`arXiv:2105.02355v1`) for a finite homological system
$(\Delta; \Omega, \le)$ over an Artinian ring $\Lambda$ (and in particular over any Artin
$R$-algebra) under standard Lean axioms:

1. **Well-definedness of factor multiplicities and $\Delta$-length**: any two $\Delta$-filtrations
   $F$ and $F'$ of a module $M \in \mathfrak{F}(\Delta)$ have the same factor multiplicities
   $\ell_\omega(F) = \ell_\omega(F')$ for all $\omega \in \Omega$ and the same total length
   $\ell(F) = \ell(F')$, yielding well-defined invariants `deltaMultiplicity` ($\ell_\omega(M)$)
   and `deltaLength` ($\ell(M)$).
2. **Additivity on short exact sequences**: for any short exact sequence
   $0 \to L \to M \to N \to 0$ with $L, N \in \mathfrak{F}(\Delta)$, we have
   $\ell_\omega(M) = \ell_\omega(L) + \ell_\omega(N)$ for all $\omega \in \Omega$ and
   $\ell(M) = \ell(L) + \ell(N)$.
3. **Closure of $\mathfrak{F}(\Delta)$ under direct summands**: if $M \in \mathfrak{F}(\Delta)$
   and $M \cong M_1 \oplus M_2$, then $M_1, M_2 \in \mathfrak{F}(\Delta)$, and both
   $\ell_\omega$ and $\ell$ are additive on binary biproducts.

## Main declarations

* `Papers.arxiv_2105_02355.deltaFiltration_multiplicity_eq` and
  `Papers.arxiv_2105_02355.deltaFiltration_length_eq`: uniqueness of factor multiplicities and
  filtration length across arbitrary $\Delta$-filtrations of $M$.
* `Papers.arxiv_2105_02355.deltaMultiplicity` and `Papers.arxiv_2105_02355.deltaLength`:
  well-defined factor multiplicities $\ell_\omega(M)$ and $\Delta$-length $\ell(M)$ for
  $M \in \mathfrak{F}(\Delta)$, together with equivalence/isomorphism invariance and subsingleton
  vanishing.
* `Papers.arxiv_2105_02355.deltaMultiplicity_eq_add_of_exact`,
  `Papers.arxiv_2105_02355.deltaLength_eq_add_of_exact`,
  `Papers.arxiv_2105_02355.deltaMultiplicity_eq_add_of_shortExact`, and
  `Papers.arxiv_2105_02355.deltaLength_eq_add_of_shortExact`: additivity of $\ell_\omega$ and
  $\ell$ along exact sequences and `ShortComplex.ShortExact` sequences.
* `Papers.arxiv_2105_02355.isDeltaFiltered_of_linearEquiv_prod`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_iso_biprod`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_isCompl`,
  `Papers.arxiv_2105_02355.isDeltaFiltered_of_retract`,
  `Papers.arxiv_2105_02355.instIsClosedUnderExtensionsDeltaFilteredSubcategory`,
  `Papers.arxiv_2105_02355.instIsStableUnderRetractsDeltaFilteredSubcategory`,
  `Papers.arxiv_2105_02355.isStableUnderRetracts_deltaFilteredSubcategory_of_artinAlgebra`,
  `Papers.arxiv_2105_02355.deltaMultiplicity_eq_add_of_iso_biprod`, and
  `Papers.arxiv_2105_02355.deltaLength_eq_add_of_iso_biprod`: closure of $\mathfrak{F}(\Delta)$
  under extensions, direct summands, internal complements, and retracts, plus additivity on
  biproducts.

## Source correspondence

* `main.tex`:
  - Corollary `` Part (1) (lines 242–246, 258–264):
    `deltaFiltration_multiplicity_eq`, `deltaFiltration_length_eq`, `deltaMultiplicity`,
    `deltaLength`, `deltaMultiplicity_eq_of_iso`, `deltaLength_eq_of_iso`.
  - Corollary `` Part (2) (lines 247–250, 266):
    `deltaMultiplicity_eq_add_of_exact`, `deltaLength_eq_add_of_exact`,
    `deltaMultiplicity_eq_add_of_shortExact`, `deltaLength_eq_add_of_shortExact`.
  - Corollary `` Part (3) (lines 251–252, 268–285):
    `isDeltaFiltered_of_linearEquiv_prod`, `isDeltaFiltered_of_iso_biprod`,
    `isDeltaFiltered_of_isCompl`, `isDeltaFiltered_of_retract`,
    `deltaMultiplicity_eq_add_of_iso_biprod`, `deltaLength_eq_add_of_iso_biprod`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_02355

open CategoryTheory DirectSum

universe u v

attribute [local instance]
  CategoryTheory.Limits.HasBinaryBiproducts.of_hasBinaryCoproducts

/-! ### Part (1): Well-definedness of factor multiplicities and $\Delta$-length -/

/-- In a homological system over an Artinian ring, any two $\Delta$-filtrations `F` and `F'` of a
finitely generated module $M$ have the exact same factor multiplicities
`F.multiplicity ω = F'.multiplicity ω`. -/
theorem deltaFiltration_multiplicity_eq
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F F' : DeltaFiltration Δ M) (ω : Ω) :
    F.multiplicity ω = F'.multiplicity ω := by
  obtain ⟨W, hW⟩ := exists_heightFiltration_of_deltaFiltration F
  obtain ⟨W', hW'⟩ := exists_heightFiltration_of_deltaFiltration F'
  rw [← hW ω, ← hW' ω]
  exact heightFiltration_mult_eq W W' ω

/-- In a homological system over an Artinian ring, any two $\Delta$-filtrations `F` and `F'` of a
finitely generated module $M$ have the same length `F.length = F'.length`. -/
theorem deltaFiltration_length_eq
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F F' : DeltaFiltration Δ M) :
    F.length = F'.length := by
  rw [← F.sum_multiplicity_eq_length, ← F'.sum_multiplicity_eq_length]
  exact Finset.sum_congr rfl fun ω _ => deltaFiltration_multiplicity_eq F F' ω

/-- The well-defined multiplicity $\ell_\omega(M)$ of $\Delta_\omega$ as a factor in any
$\Delta$-filtration of a $\Delta$-filtered module $M$. -/
noncomputable def deltaMultiplicity {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) (hM : IsDeltaFiltered Δ M)
    (ω : Ω) : ℕ :=
  hM.some.multiplicity ω

/-- The well-defined $\Delta$-length $\ell(M)$ of any $\Delta$-filtration of a $\Delta$-filtered
module $M$. -/
noncomputable def deltaLength {Λ : Type u} [Ring Λ] {Ω : Type*}
    (Δ : Ω → FGModuleCat.{v} Λ) (M : FGModuleCat.{v} Λ) (hM : IsDeltaFiltered Δ M) : ℕ :=
  hM.some.length

/-- The factor multiplicity `F.multiplicity ω` of any $\Delta$-filtration `F` of $M$ equals
`deltaMultiplicity Δ M hM ω`. -/
theorem deltaFiltration_multiplicity_eq_deltaMultiplicity
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) (hM : IsDeltaFiltered Δ M) (ω : Ω) :
    F.multiplicity ω = deltaMultiplicity Δ M hM ω :=
  deltaFiltration_multiplicity_eq F hM.some ω

/-- The length `F.length` of any $\Delta$-filtration `F` of $M$ equals `deltaLength Δ M hM`. -/
theorem deltaFiltration_length_eq_deltaLength
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (F : DeltaFiltration Δ M) (hM : IsDeltaFiltered Δ M) :
    F.length = deltaLength Δ M hM :=
  deltaFiltration_length_eq F hM.some

/-- The sum of the factor multiplicities $\ell_\omega(M)$ over $\omega \in \Omega$ equals the
$\Delta$-length $\ell(M)$. -/
theorem sum_deltaMultiplicity_eq_deltaLength
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (hM : IsDeltaFiltered Δ M) :
    ∑ ω : Ω, deltaMultiplicity Δ M hM ω = deltaLength Δ M hM :=
  hM.some.sum_multiplicity_eq_length

/-- A $\Lambda$-linear equivalence $M \simeq_\Lambda M'$ preserves all $\Delta$-factor
multiplicities $\ell_\omega$. -/
theorem deltaMultiplicity_eq_of_linearEquiv
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M' : FGModuleCat.{v} Λ} (e : M ≃ₗ[Λ] M')
    (hM : IsDeltaFiltered Δ M) (hM' : IsDeltaFiltered Δ M') (ω : Ω) :
    deltaMultiplicity Δ M hM ω = deltaMultiplicity Δ M' hM' ω := by
  have ⟨F⟩ := hM
  rw [← deltaFiltration_multiplicity_eq_deltaMultiplicity F hM ω,
    ← deltaFiltration_multiplicity_eq_deltaMultiplicity (F.congr e) hM' ω,
    DeltaFiltration.multiplicity_congr]

/-- A $\Lambda$-linear equivalence $M \simeq_\Lambda M'$ preserves the $\Delta$-length $\ell$. -/
theorem deltaLength_eq_of_linearEquiv
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M' : FGModuleCat.{v} Λ} (e : M ≃ₗ[Λ] M')
    (hM : IsDeltaFiltered Δ M) (hM' : IsDeltaFiltered Δ M') :
    deltaLength Δ M hM = deltaLength Δ M' hM' := by
  have ⟨F⟩ := hM
  rw [← deltaFiltration_length_eq_deltaLength F hM,
    ← deltaFiltration_length_eq_deltaLength (F.congr e) hM']
  rfl

/-- An isomorphism $M \cong M'$ in `FGModuleCat.{v} Λ` preserves all $\Delta$-factor
multiplicities $\ell_\omega$. -/
theorem deltaMultiplicity_eq_of_iso
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M' : FGModuleCat.{v} Λ} (e : M ≅ M')
    (hM : IsDeltaFiltered Δ M) (hM' : IsDeltaFiltered Δ M') (ω : Ω) :
    deltaMultiplicity Δ M hM ω = deltaMultiplicity Δ M' hM' ω :=
  deltaMultiplicity_eq_of_linearEquiv (FGModuleCat.isoToLinearEquiv e) hM hM' ω

/-- An isomorphism $M \cong M'$ in `FGModuleCat.{v} Λ` preserves the $\Delta$-length $\ell$. -/
theorem deltaLength_eq_of_iso
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M' : FGModuleCat.{v} Λ} (e : M ≅ M')
    (hM : IsDeltaFiltered Δ M) (hM' : IsDeltaFiltered Δ M') :
    deltaLength Δ M hM = deltaLength Δ M' hM' :=
  deltaLength_eq_of_linearEquiv (FGModuleCat.isoToLinearEquiv e) hM hM'

/-- Every $\Delta$-factor multiplicity of a subsingleton module is zero. -/
@[simp]
theorem deltaMultiplicity_of_subsingleton
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} [Subsingleton M] (hM : IsDeltaFiltered Δ M) (ω : Ω) :
    deltaMultiplicity Δ M hM ω = 0 := by
  rw [← deltaFiltration_multiplicity_eq_deltaMultiplicity
    (DeltaFiltration.ofSubsingleton Δ M) hM ω,
    DeltaFiltration.multiplicity_ofSubsingleton]

/-- The $\Delta$-length of a subsingleton module is zero. -/
@[simp]
theorem deltaLength_of_subsingleton
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} [Subsingleton M] (hM : IsDeltaFiltered Δ M) :
    deltaLength Δ M hM = 0 := by
  rw [← deltaFiltration_length_eq_deltaLength (DeltaFiltration.ofSubsingleton Δ M) hM]
  rfl

/-! ### Part (2): Additivity on short exact sequences -/

/-- Factor multiplicities $\ell_\omega$ are additive on exact sequences
$0 \to L \xrightarrow{f} M \xrightarrow{g} N \to 0$ of $\Delta$-filtered modules. -/
theorem deltaMultiplicity_eq_add_of_exact
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {L M N : FGModuleCat.{v} Λ} {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hL : IsDeltaFiltered Δ L) (hN : IsDeltaFiltered Δ N)
    (hM : IsDeltaFiltered Δ M :=
      isDeltaFiltered_of_shortExact IsHomologicalSystem.indecomposable hf hg hex hL hN)
    (ω : Ω) :
    deltaMultiplicity Δ M hM ω = deltaMultiplicity Δ L hL ω + deltaMultiplicity Δ N hN ω := by
  have ⟨F_L⟩ := hL
  have ⟨F_N⟩ := hN
  let F_M := F_L.smash IsHomologicalSystem.indecomposable F_N hf hg hex
  rw [← deltaFiltration_multiplicity_eq_deltaMultiplicity F_M hM ω,
    ← deltaFiltration_multiplicity_eq_deltaMultiplicity F_L hL ω,
    ← deltaFiltration_multiplicity_eq_deltaMultiplicity F_N hN ω]
  exact F_L.multiplicity_smash IsHomologicalSystem.indecomposable F_N hf hg hex ω

/-- The $\Delta$-length $\ell$ is additive on exact sequences
$0 \to L \xrightarrow{f} M \xrightarrow{g} N \to 0$ of $\Delta$-filtered modules. -/
theorem deltaLength_eq_add_of_exact
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {L M N : FGModuleCat.{v} Λ} {f : L →ₗ[Λ] M} {g : M →ₗ[Λ] N}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hL : IsDeltaFiltered Δ L) (hN : IsDeltaFiltered Δ N)
    (hM : IsDeltaFiltered Δ M :=
      isDeltaFiltered_of_shortExact IsHomologicalSystem.indecomposable hf hg hex hL hN) :
    deltaLength Δ M hM = deltaLength Δ L hL + deltaLength Δ N hN := by
  have ⟨F_L⟩ := hL
  have ⟨F_N⟩ := hN
  let F_M := F_L.smash IsHomologicalSystem.indecomposable F_N hf hg hex
  rw [← deltaFiltration_length_eq_deltaLength F_M hM,
    ← deltaFiltration_length_eq_deltaLength F_L hL,
    ← deltaFiltration_length_eq_deltaLength F_N hN]
  exact F_L.smash_length IsHomologicalSystem.indecomposable F_N hf hg hex

private theorem shortExact_fgModuleCat_to_linear
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λ]
    (S : ShortComplex (FGModuleCat.{v} Λ)) (hS : S.ShortExact) :
    Function.Injective S.f.hom.hom ∧ Function.Surjective S.g.hom.hom ∧
      Function.Exact S.f.hom.hom S.g.hom.hom := by
  let F := forget₂ (FGModuleCat.{v} Λ) (ModuleCat.{v} Λ)
  have hSF : (S.map F).ShortExact := hS.map_of_exact F
  exact ⟨hSF.moduleCat_injective_f, hSF.moduleCat_surjective_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp hSF.exact⟩

/-- Closure of `IsDeltaFiltered` under short exact complexes in `FGModuleCat.{v} Λ`. -/
theorem isDeltaFiltered_of_shortComplex_shortExact
    {Λ : Type u} [Ring Λ] [IsNoetherianRing Λ] {Ω : Type*}
    {Δ : Ω → FGModuleCat.{v} Λ} (hInd : ∀ ω : Ω, Indecomposable (Δ ω))
    {S : ShortComplex (FGModuleCat.{v} Λ)} (hS : S.ShortExact)
    (h₁ : IsDeltaFiltered Δ S.X₁) (h₃ : IsDeltaFiltered Δ S.X₃) :
    IsDeltaFiltered Δ S.X₂ := by
  obtain ⟨hf, hg, hex⟩ := shortExact_fgModuleCat_to_linear S hS
  exact isDeltaFiltered_of_shortExact hInd hf hg hex h₁ h₃

/-- Over a left Noetherian ring (and in particular over any Artinian ring), the full subcategory
$\mathfrak{F}(\Delta)$ associated to a homological system is closed under extensions. -/
instance instIsClosedUnderExtensionsDeltaFilteredSubcategory
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsNoetherianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    (Δ : Ω → FGModuleCat.{v} Λ) [IsHomologicalSystem Ω Δ] :
    (deltaFilteredSubcategory Δ).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ :=
    isDeltaFiltered_of_shortComplex_shortExact IsHomologicalSystem.indecomposable hS h₁ h₃

/-- Factor multiplicities $\ell_\omega$ are additive on short exact complexes in
`FGModuleCat.{v} Λ`. -/
theorem deltaMultiplicity_eq_add_of_shortExact
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    (S : ShortComplex (FGModuleCat.{v} Λ)) (hS : S.ShortExact)
    (h₁ : IsDeltaFiltered Δ S.X₁) (h₃ : IsDeltaFiltered Δ S.X₃)
    (h₂ : IsDeltaFiltered Δ S.X₂ :=
      isDeltaFiltered_of_shortComplex_shortExact IsHomologicalSystem.indecomposable hS h₁ h₃)
    (ω : Ω) :
    deltaMultiplicity Δ S.X₂ h₂ ω =
      deltaMultiplicity Δ S.X₁ h₁ ω + deltaMultiplicity Δ S.X₃ h₃ ω := by
  obtain ⟨hf, hg, hex⟩ := shortExact_fgModuleCat_to_linear S hS
  exact deltaMultiplicity_eq_add_of_exact hf hg hex h₁ h₃ h₂ ω

/-- The $\Delta$-length $\ell$ is additive on short exact complexes in `FGModuleCat.{v} Λ`. -/
theorem deltaLength_eq_add_of_shortExact
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    (S : ShortComplex (FGModuleCat.{v} Λ)) (hS : S.ShortExact)
    (h₁ : IsDeltaFiltered Δ S.X₁) (h₃ : IsDeltaFiltered Δ S.X₃)
    (h₂ : IsDeltaFiltered Δ S.X₂ :=
      isDeltaFiltered_of_shortComplex_shortExact IsHomologicalSystem.indecomposable hS h₁ h₃) :
    deltaLength Δ S.X₂ h₂ = deltaLength Δ S.X₁ h₁ + deltaLength Δ S.X₃ h₃ := by
  obtain ⟨hf, hg, hex⟩ := shortExact_fgModuleCat_to_linear S hS
  exact deltaLength_eq_add_of_exact hf hg hex h₁ h₃ h₂

/-! ### Part (3): Closure of $\mathfrak{F}(\Delta)$ under direct summands -/

private theorem isIndecomposableModule_delta
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ] (ω : Ω) :
    TauCeti.IsIndecomposableModule Λ (Δ ω) := by
  let F := forget₂ (FGModuleCat.{v} Λ) (ModuleCat.{v} Λ)
  have hBij : Function.Bijective
      (F.map : (Δ ω ⟶ Δ ω) → (F.obj (Δ ω) ⟶ F.obj (Δ ω))) :=
    ⟨fun _ _ h => FGModuleCat.hom_ext (ModuleCat.hom_ext_iff.mp h),
     fun f => ⟨FGModuleCat.ofHom f.hom, rfl⟩⟩
  have hInd : Indecomposable (Δ ω).obj :=
    Functor.indecomposable_obj_of_map_bijective F (IsHomologicalSystem.indecomposable ω) hBij
  exact (TauCeti.indecomposable_iff_isIndecomposableModule (Δ ω).obj).mp hInd

private noncomputable def directSumFinSuccEquiv (Λ : Type u) [Ring Λ] {n : ℕ}
    (M : Fin (n + 1) → Type v) [∀ k, AddCommGroup (M k)] [∀ k, Module Λ (M k)] :
    ((⨁ k : Fin n, M k.castSucc) × M ⟨n, Nat.lt_succ_self n⟩) ≃ₗ[Λ]
      ⨁ k : Fin (n + 1), M k := by
  classical
  let optEquiv : Option (Fin n) ≃ Fin (n + 1) :=
    { toFun := fun x => match x with
        | none => ⟨n, Nat.lt_succ_self n⟩
        | some k => k.castSucc
      invFun := fun k => if h : k.1 < n then some ⟨k.1, h⟩ else none
      left_inv := by
        rintro (a | k)
        · simp
        · simp
      right_inv := by
        intro k
        by_cases h : k.1 < n
        · simp [h]
        · have hk : n = k.1 := by omega
          simp only [h, ↓reduceDIte]
          exact Fin.ext hk }
  exact (LinearEquiv.prodComm Λ _ _).trans
    ((DirectSum.lequivProdDirectSum (R := Λ) (α := fun x => M (optEquiv x))).symm.trans
      (DirectSum.lequivCongrLeft Λ optEquiv.symm).symm)

private abbrev sumFamily {ι κ : Type*} (M : ι → Type v) (N : κ → Type v) : ι ⊕ κ → Type v
  | Sum.inl i => M i
  | Sum.inr j => N j

private instance {ι κ : Type*} (M : ι → Type v) (N : κ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ j, AddCommGroup (N j)] (x : ι ⊕ κ) :
    AddCommGroup (sumFamily M N x) :=
  match x with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private instance (Λ : Type u) [Ring Λ] {ι κ : Type*} (M : ι → Type v) (N : κ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module Λ (N j)] (x : ι ⊕ κ) :
    Module Λ (sumFamily M N x) :=
  match x with
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

private noncomputable def directSumSumEquiv (Λ : Type u) [Ring Λ] {ι κ : Type*}
    (M : ι → Type v) (N : κ → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    [∀ j, AddCommGroup (N j)] [∀ j, Module Λ (N j)] :
    ((⨁ i : ι, M i) × (⨁ j : κ, N j)) ≃ₗ[Λ] ⨁ x : ι ⊕ κ, sumFamily M N x := by
  classical
  let f₁ : (⨁ i : ι, M i) →ₗ[Λ] ⨁ x : ι ⊕ κ, sumFamily M N x :=
    DirectSum.toModule Λ ι _ fun i => DirectSum.lof Λ (ι ⊕ κ) (sumFamily M N) (Sum.inl i)
  let f₂ : (⨁ j : κ, N j) →ₗ[Λ] ⨁ x : ι ⊕ κ, sumFamily M N x :=
    DirectSum.toModule Λ κ _ fun j => DirectSum.lof Λ (ι ⊕ κ) (sumFamily M N) (Sum.inr j)
  let fwd : ((⨁ i : ι, M i) × (⨁ j : κ, N j)) →ₗ[Λ] ⨁ x : ι ⊕ κ, sumFamily M N x :=
    LinearMap.coprod f₁ f₂
  let bwd : (⨁ x : ι ⊕ κ, sumFamily M N x) →ₗ[Λ] ((⨁ i : ι, M i) × (⨁ j : κ, N j)) :=
    DirectSum.toModule Λ (ι ⊕ κ) _ fun x => match x with
      | Sum.inl i => (LinearMap.inl Λ _ _).comp (DirectSum.lof Λ ι M i)
      | Sum.inr j => (LinearMap.inr Λ _ _).comp (DirectSum.lof Λ κ N j)
  refine LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun z => by
      induction z using DirectSum.induction_on with
      | zero => simp
      | of x v =>
        rw [← DirectSum.lof_eq_of Λ]
        rcases x with i | j <;> simp [fwd, f₁, f₂, bwd]
      | add z₁ z₂ ih₁ ih₂ => simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂])
    (LinearMap.ext fun ⟨x, y⟩ => by
      have h₁ : ∀ a : ⨁ i : ι, M i, bwd (f₁ a) = (a, 0) := by
        intro a
        induction a using DirectSum.induction_on with
        | zero => simp [Prod.zero_eq_mk]
        | of i m =>
          rw [← DirectSum.lof_eq_of Λ]
          simp [f₁, bwd]
        | add a₁ a₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, Prod.mk_add_mk, add_zero]
      have h₂ : ∀ b : ⨁ j : κ, N j, bwd (f₂ b) = (0, b) := by
        intro b
        induction b using DirectSum.induction_on with
        | zero => simp [Prod.zero_eq_mk]
        | of j n =>
          rw [← DirectSum.lof_eq_of Λ]
          simp [f₂, bwd]
        | add b₁ b₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, Prod.mk_add_mk, zero_add]
      simp [fwd, LinearMap.coprod_apply, h₁ x, h₂ y])

private theorem isDeltaFiltered_singleton
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ] (ω : Ω) :
    IsDeltaFiltered Δ (Δ ω) := by
  refine ⟨{
    length := 1
    step := fun i : Fin 2 => if i.1 = 0 then ⊥ else ⊤
    step_zero := rfl
    step_last := rfl
    strictMono := fun a b hab => by
      fin_cases a <;> fin_cases b
      · exact absurd hab (lt_irrefl _)
      · have := IsHomologicalSystem.nontrivial (Δ := Δ) ω
        exact bot_lt_top
      · exact absurd hab (by decide)
      · exact absurd hab (lt_irrefl _)
    quot_iso := fun i => by
      fin_cases i
      exact ⟨ω, ⟨(Submodule.quotEquivOfEqBot _ (by simp)).trans Submodule.topEquiv⟩⟩ }⟩

private theorem isDeltaFiltered_directSum_fin
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ] :
    ∀ {n : ℕ} (f : Fin n → Ω),
      IsDeltaFiltered Δ (FGModuleCat.of Λ (⨁ i : Fin n, Δ (f i)))
  | 0, f => by
    have : Subsingleton (FGModuleCat.of Λ (⨁ i : Fin 0, Δ (f i))) :=
      ⟨fun x y => by ext i; exact Fin.elim0 i⟩
    exact isDeltaFiltered_of_subsingleton Δ _
  | n + 1, f => by
    let M := FGModuleCat.of Λ (⨁ i : Fin (n + 1), Δ (f i))
    let L := FGModuleCat.of Λ (⨁ k : Fin n, Δ (f k.castSucc))
    let N := Δ (f ⟨n, Nat.lt_succ_self n⟩)
    have hL : IsDeltaFiltered Δ L := isDeltaFiltered_directSum_fin (fun k : Fin n => f k.castSucc)
    have hN : IsDeltaFiltered Δ N := isDeltaFiltered_singleton (f ⟨n, Nat.lt_succ_self n⟩)
    let e := directSumFinSuccEquiv Λ (fun k : Fin (n + 1) => (Δ (f k) : Type v))
    let φ : ↥L →ₗ[Λ] ↥M := (e : (↥L × ↥N) →ₗ[Λ] ↥M).comp (LinearMap.inl Λ ↥L ↥N)
    let ψ : ↥M →ₗ[Λ] ↥N := (LinearMap.snd Λ ↥L ↥N).comp (e.symm : ↥M →ₗ[Λ] (↥L × ↥N))
    have hφ : Function.Injective φ := e.injective.comp (LinearMap.inl_injective (R := Λ))
    have hψ : Function.Surjective ψ := (LinearMap.snd_surjective (R := Λ)).comp e.symm.surjective
    have hex : Function.Exact φ ψ := by
      intro x
      rw [Set.mem_range]
      refine ⟨fun hx => ⟨(e.symm x).1, ?_⟩, ?_⟩
      · have hpair : ((e.symm x).1, (0 : ↥N)) = e.symm x := Prod.ext rfl hx.symm
        change e ((e.symm x).1, (0 : ↥N)) = x
        rw [hpair, e.apply_symm_apply]
      · rintro ⟨y, rfl⟩
        change (e.symm (e (y, (0 : ↥N)))).2 = 0
        rw [e.symm_apply_apply]
    exact isDeltaFiltered_of_shortExact IsHomologicalSystem.indecomposable hφ hψ hex hL hN

private theorem isDeltaFiltered_of_linearEquiv_directSum
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {U : Type v} [AddCommGroup U] [Module Λ U] [Module.Finite Λ U]
    {ι : Type*} [Finite ι] (f : ι → Ω) (e : U ≃ₗ[Λ] ⨁ i : ι, Δ (f i)) :
    IsDeltaFiltered Δ (FGModuleCat.of Λ U) := by
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  let eFin : U ≃ₗ[Λ] ⨁ k : Fin n, Δ (f (σ.symm k)) :=
    e.trans (DirectSum.lequivCongrLeft Λ σ)
  let catIso : FGModuleCat.of Λ (⨁ k : Fin n, Δ (f (σ.symm k))) ≅ FGModuleCat.of Λ U :=
    { hom := FGModuleCat.ofHom eFin.symm.toLinearMap
      inv := FGModuleCat.ofHom eFin.toLinearMap
      hom_inv_id := FGModuleCat.hom_ext (LinearMap.ext fun x => eFin.apply_symm_apply x)
      inv_hom_id := FGModuleCat.hom_ext (LinearMap.ext fun y => eFin.symm_apply_apply y) }
  exact isDeltaFiltered_of_iso catIso (isDeltaFiltered_directSum_fin fun k => f (σ.symm k))

private theorem isDeltaFiltered_of_prod_equiv_directSum
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {U₁ U₂ : Type v} [AddCommGroup U₁] [Module Λ U₁] [Module.Finite Λ U₁]
    [AddCommGroup U₂] [Module Λ U₂] [Module.Finite Λ U₂]
    {ι : Type*} (f : ι → Ω)
    (eU : (U₁ × U₂) ≃ₗ[Λ] ⨁ i : ι, Δ (f i)) :
    IsDeltaFiltered Δ (FGModuleCat.of Λ U₁) ∧ IsDeltaFiltered Δ (FGModuleCat.of Λ U₂) := by
  have hNoeth₁ : IsNoetherian Λ U₁ := inferInstance
  have hArt₁ : IsArtinian Λ U₁ := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hNoeth₁
  have hNoeth₂ : IsNoetherian Λ U₂ := inferInstance
  have hArt₂ : IsArtinian Λ U₂ := IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hNoeth₂
  obtain ⟨s₁, hs₁, ⟨e₁⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := Λ) (M := U₁)
  obtain ⟨s₂, hs₂, ⟨e₂⟩⟩ :=
    TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := Λ) (M := U₂)
  let M₁fam : s₁ → Type v := fun N => (N : Submodule Λ U₁)
  let M₂fam : s₂ → Type v := fun N => (N : Submodule Λ U₂)
  let Q : s₁ ⊕ s₂ → Type v := sumFamily M₁fam M₂fam
  have hQ : ∀ x : s₁ ⊕ s₂, TauCeti.IsIndecomposableModule Λ (Q x) := by
    rintro (⟨N, hN⟩ | ⟨N, hN⟩)
    · exact hs₁ N hN
    · exact hs₂ N hN
  let eSum : (⨁ x : s₁ ⊕ s₂, Q x) ≃ₗ[Λ]
      ((⨁ N : s₁, M₁fam N) × (⨁ N : s₂, M₂fam N)) :=
    (directSumSumEquiv Λ M₁fam M₂fam).symm
  let eAmb : (⨁ x : s₁ ⊕ s₂, Q x) ≃ₗ[Λ] (U₁ × U₂) :=
    eSum.trans (e₁.symm.prodCongr e₂.symm)
  have hFinAmb : Module.Finite Λ (⨁ x : s₁ ⊕ s₂, Q x) :=
    Module.Finite.equiv eAmb.symm
  have hNoethAmb : IsNoetherian Λ (⨁ x : s₁ ⊕ s₂, Q x) := inferInstance
  have hArtAmb : IsArtinian Λ (⨁ x : s₁ ⊕ s₂, Q x) :=
    IsSemiprimaryRing.isNoetherian_iff_isArtinian.mp hNoethAmb
  let eProd : (⨁ x : s₁ ⊕ s₂, Q x) ≃ₗ[Λ] ⨁ i : ι, Δ (f i) :=
    eAmb.trans eU
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_linearEquiv_of_directSum
    (LinearEquiv.refl Λ _) eProd hQ fun i => isIndecomposableModule_delta (f i)
  refine ⟨?_, ?_⟩
  · let eU₁ : U₁ ≃ₗ[Λ] ⨁ N : s₁, Δ (f (σ (Sum.inl N))) :=
      e₁.trans (DirectSum.congrLinearEquiv fun N : s₁ => (hσ (Sum.inl N)).some)
    exact isDeltaFiltered_of_linearEquiv_directSum (fun N : s₁ => f (σ (Sum.inl N))) eU₁
  · let eU₂ : U₂ ≃ₗ[Λ] ⨁ N : s₂, Δ (f (σ (Sum.inr N))) :=
      e₂.trans (DirectSum.congrLinearEquiv fun N : s₂ => (hσ (Sum.inr N)).some)
    exact isDeltaFiltered_of_linearEquiv_directSum (fun N : s₂ => f (σ (Sum.inr N))) eU₂

private theorem subsingleton_linearMap_of_shortExact {Λ : Type u} [Ring Λ]
    {L A B C : Type v} [AddCommGroup L] [Module Λ L]
    [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
    {f : A →ₗ[Λ] B} {g : B →ₗ[Λ] C}
    (hf : Function.Injective f) (hex : Function.Exact f g)
    (hA : Subsingleton (L →ₗ[Λ] A)) (hC : Subsingleton (L →ₗ[Λ] C)) :
    Subsingleton (L →ₗ[Λ] B) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  have hgφ : g.comp φ = 0 := @Subsingleton.elim _ hC (g.comp φ) 0
  have hmem : ∀ x : L, φ x ∈ LinearMap.range f := fun x =>
    (hex (φ x)).mp (by rw [← LinearMap.comp_apply, hgφ, LinearMap.zero_apply])
  choose ψ hψ using hmem
  let ψLin : L →ₗ[Λ] A :=
    { toFun := ψ
      map_add' := fun x y => hf (by rw [map_add, hψ, hψ, hψ, map_add])
      map_smul' := fun r x => hf (by rw [map_smul, hψ, hψ, map_smul]; rfl) }
  have hψ0 : ψLin = 0 := @Subsingleton.elim _ hA ψLin 0
  ext x
  have hx0 : ψ x = 0 := LinearMap.congr_fun hψ0 x
  rw [← hψ x, hx0, map_zero, LinearMap.zero_apply]

private theorem subsingleton_linearMap_directSum {Λ : Type u} [Ring Λ]
    {L : Type v} [AddCommGroup L] [Module Λ L]
    {ι : Type*} (n : ι → ℕ) (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module Λ (M i)]
    (h : ∀ i : ι, Subsingleton (L →ₗ[Λ] M i)) :
    Subsingleton (L →ₗ[Λ] ⨁ i : ι, Fin (n i) → M i) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  ext x i k
  let proj : (⨁ j : ι, Fin (n j) → M j) →ₗ[Λ] M i :=
    (LinearMap.proj k).comp (DirectSum.component Λ ι (fun j => Fin (n j) → M j) i)
  have hcomp : proj.comp φ = 0 := @Subsingleton.elim _ (h i) (proj.comp φ) 0
  exact LinearMap.congr_fun hcomp x

private theorem subsingleton_linearMap_quot_step_of_lt
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} (W : HeightFiltration Δ M) (ω : Ω)
    (m : ℕ) (hm : m ≤ preorderMaxHeight Ω) (hlt : m < preorderHeight ω) :
    Subsingleton (Δ ω →ₗ[Λ] M ⧸ W.step ⟨m, by omega⟩) := by
  induction m with
  | zero =>
    have h0 : (⟨0, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) = 0 := Fin.ext rfl
    have hsub : Subsingleton (M ⧸ W.step ⟨0, by omega⟩) :=
      Submodule.Quotient.subsingleton_iff.mpr (by rw [h0, W.step_zero])
    exact subsingleton_of_forall_eq 0 fun φ =>
      LinearMap.ext fun x => Subsingleton.elim (φ x) 0
  | succ m ih =>
    let j : Fin (preorderMaxHeight Ω) := ⟨m, by omega⟩
    let P := W.step j.succ
    let R := W.step j.castSucc
    have hPR : P ≤ R := W.step_succ_le j
    let f : W.subquotient j →ₗ[Λ] (M ⧸ P) :=
      (P.comap R.subtype).mapQ P R.subtype (fun _ hx => hx)
    let g : (M ⧸ P) →ₗ[Λ] (M ⧸ R) := Submodule.factor hPR
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
      exact Submodule.mkQ_map_self _
    have hex : Function.Exact f g := by
      rw [LinearMap.exact_iff, Submodule.range_mapQ, Submodule.range_subtype,
        Submodule.ker_mapQ, Submodule.comap_id]
    obtain ⟨eQ⟩ := W.quot_iso j
    have hSubQ : Subsingleton (Δ ω →ₗ[Λ] W.subquotient j) := by
      have hDirect : Subsingleton (Δ ω →ₗ[Λ]
          ⨁ ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 }, Fin (W.mult ω') → Δ ω') :=
        subsingleton_linearMap_directSum
          (fun ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 } => W.mult ω'.1)
          (fun ω' : { ω' : Ω // preorderHeight ω' = j.1 + 1 } => Δ ω'.1)
          fun ω' => IsHomologicalSystem.subsingleton_linearMap_of_height_gt (by
            have hω' : preorderHeight ω'.1 = m + 1 := ω'.2
            omega)
      exact ⟨fun φ₁ φ₂ => by
        have h12 : eQ.toLinearMap.comp φ₁ = eQ.toLinearMap.comp φ₂ :=
          @Subsingleton.elim _ hDirect _ _
        ext x
        exact eQ.injective (LinearMap.congr_fun h12 x)⟩
    have hSubR : Subsingleton (Δ ω →ₗ[Λ] M ⧸ R) := ih (by omega) (by omega)
    exact subsingleton_linearMap_of_shortExact hf hex hSubQ hSubR

private noncomputable def subquotientMapQEquiv {Λ : Type u} [Ring Λ] {M : Type v}
    [AddCommGroup M] [Module Λ M] {U A B : Submodule Λ M} (hUA : U ≤ A) (hAB : A ≤ B) :
    (↥B ⧸ A.comap B.subtype) ≃ₗ[Λ]
      (↥(B.map U.mkQ) ⧸ (A.map U.mkQ).comap (B.map U.mkQ).subtype) :=
  let φ : ↥B →ₗ[Λ] (M ⧸ U) := U.mkQ.comp B.subtype
  have hker : LinearMap.ker φ ≤ A.comap B.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    exact Submodule.comap_mono hUA
  have hrange : LinearMap.range φ = B.map U.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  let e1 := φ.quotientEquivRangeQuotientMap (A.comap B.subtype) hker
  let e2 := Submodule.Quotient.equiv ((A.comap B.subtype).map φ.rangeRestrict)
    ((A.map U.mkQ).comap (B.map U.mkQ).subtype) (LinearEquiv.ofEq _ _ hrange) (by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨z, hz⟩, ⟨⟨x, hxB⟩, hxA, hxz⟩, hzy⟩
        have h1 : (z : M ⧸ U) = y := congrArg Subtype.val hzy
        have h2 : U.mkQ x = z := congrArg Subtype.val hxz
        exact ⟨x, hxA, h2.trans h1⟩
      · rintro ⟨x, hxA, rfl⟩
        exact ⟨⟨U.mkQ x, ⟨⟨x, hAB hxA⟩, rfl⟩⟩, ⟨⟨x, hAB hxA⟩, hxA, rfl⟩, rfl⟩)
  e1.trans e2

private theorem isDeltaFiltered_of_linearEquiv_prod_aux
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ] :
    ∀ (k : ℕ) (hk : k ≤ preorderMaxHeight Ω)
      {M M₁ M₂ : FGModuleCat.{v} Λ} (_ : M ≃ₗ[Λ] M₁ × M₂)
      (W : HeightFiltration Δ M), W.step ⟨k, by omega⟩ = ⊥ →
      IsDeltaFiltered Δ M₁ ∧ IsDeltaFiltered Δ M₂
  | 0, hk, M, M₁, M₂, e, W, hW => by
    have h0 : (⟨0, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) = 0 := Fin.ext rfl
    have htop_bot : (⊤ : Submodule Λ M) = ⊥ := by
      rw [← W.step_zero, ← h0, hW]
    have hSubM : Subsingleton M := subsingleton_of_forall_eq (0 : M) fun x => by
      have hx : x ∈ (⊥ : Submodule Λ M) := htop_bot ▸ Submodule.mem_top
      exact (Submodule.mem_bot Λ).mp hx
    have hSub₁ : Subsingleton M₁ := ⟨fun x y => by
      have hxy : e.symm (x, 0) = e.symm (y, 0) := Subsingleton.elim _ _
      exact congrArg Prod.fst (e.symm.injective hxy)⟩
    have hSub₂ : Subsingleton M₂ := ⟨fun x y => by
      have hxy : e.symm (0, x) = e.symm (0, y) := Subsingleton.elim _ _
      exact congrArg Prod.snd (e.symm.injective hxy)⟩
    exact ⟨isDeltaFiltered_of_subsingleton Δ M₁, isDeltaFiltered_of_subsingleton Δ M₂⟩
  | k + 1, hk, M, M₁, M₂, e, W, hW => by
    classical
    let i : Fin (preorderMaxHeight Ω) := ⟨k, by omega⟩
    let U : Submodule Λ M := W.step i.castSucc
    have hi_succ : i.succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
    have hW_succ : W.step i.succ = ⊥ := hi_succ ▸ hW
    let eU_subquot : ↥U ≃ₗ[Λ] W.subquotient i :=
      (Submodule.quotEquivOfEqBot _
        (by rw [hW_succ, Submodule.comap_bot, Submodule.ker_subtype])).symm
    obtain ⟨eW_i⟩ := W.quot_iso i
    let Ωk := { ω : Ω // preorderHeight ω = k + 1 }
    let Idx := Σ ω : Ωk, Fin (W.mult ω.1)
    let eUncurry :
        (⨁ ω : Ωk, Fin (W.mult ω.1) → Δ ω.1) ≃ₗ[Λ] ⨁ p : Idx, Δ p.1.1 :=
      (DirectSum.congrLinearEquiv fun ω : Ωk =>
        (DirectSum.linearEquivFunOnFintype Λ (Fin (W.mult ω.1))
          (fun _ => Δ ω.1)).symm).trans
        (DirectSum.sigmaLcurryEquiv Λ
          (δ := fun (ω : Ωk) (_ : Fin (W.mult ω.1)) => (Δ ω.1 : Type v))).symm
    let eU_sum : ↥U ≃ₗ[Λ] ⨁ p : Idx, Δ p.1.1 :=
      eU_subquot.trans (eW_i.trans eUncurry)
    have hSubSum : Subsingleton ((⨁ p : Idx, Δ p.1.1) →ₗ[Λ] M ⧸ U) := by
      refine subsingleton_of_forall_eq 0 fun φ => ?_
      apply DirectSum.linearMap_ext
      intro p
      have hSubP : Subsingleton (Δ p.1.1 →ₗ[Λ] M ⧸ U) :=
        subsingleton_linearMap_quot_step_of_lt W p.1.1 k (by omega)
          (by have hp : preorderHeight p.1.1 = k + 1 := p.1.2; omega)
      exact @Subsingleton.elim _ hSubP _ 0
    have hSubHom : Subsingleton (↥U →ₗ[Λ] M ⧸ U) :=
      ⟨fun φ₁ φ₂ => by
        have h12 : φ₁.comp eU_sum.symm.toLinearMap = φ₂.comp eU_sum.symm.toLinearMap :=
          @Subsingleton.elim _ hSubSum _ _
        ext x
        simpa using LinearMap.congr_fun h12 (eU_sum x)⟩
    have hTraceU : traceSubmodule (Λ := Λ) ↥U M = U :=
      traceSubmodule_eq_of_height_split (traceSubmodule_le_of_subsingleton_hom hSubHom)
    let U₁ : Submodule Λ M₁ := traceSubmodule (Λ := Λ) ↥U M₁
    let U₂ : Submodule Λ M₂ := traceSubmodule (Λ := Λ) ↥U M₂
    have hNoethM : IsNoetherian Λ M := inferInstance
    have hNoeth₁ : IsNoetherian Λ M₁ := inferInstance
    have hNoeth₂ : IsNoetherian Λ M₂ := inferInstance
    have hFinU : Module.Finite Λ U := inferInstance
    have hFinU₁ : Module.Finite Λ U₁ := inferInstance
    have hFinU₂ : Module.Finite Λ U₂ := inferInstance
    let eU_prod : (U₁ × U₂) ≃ₗ[Λ] ⨁ p : Idx, Δ p.1.1 :=
      ((LinearEquiv.ofEq _ _ hTraceU).symm.trans
        ((traceSubmoduleCongr ↥U e).trans (traceSubmoduleProdEquiv ↥U M₁ M₂))).symm.trans eU_sum
    obtain ⟨hU₁_filt, hU₂_filt⟩ :=
      isDeltaFiltered_of_prod_equiv_directSum (Δ := Δ) (fun p : Idx => p.1.1) eU_prod
    have hU_map : U.map (e : M →ₗ[Λ] M₁ × M₂) = U₁.prod U₂ := by
      rw [← hTraceU, ← traceSubmodule_prod_eq ↥U M₁ M₂]
      ext z
      rw [Submodule.mem_map]
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨x, hx, rfl⟩
        exact (traceSubmoduleCongr ↥U e ⟨x, hx⟩).2
      · refine ⟨((traceSubmoduleCongr ↥U e).symm ⟨z, hz⟩ : M),
          ((traceSubmoduleCongr ↥U e).symm ⟨z, hz⟩).2, ?_⟩
        rw [traceSubmoduleCongr_symm_apply]
        exact e.apply_symm_apply z
    let eQuot : FGModuleCat.of Λ (M ⧸ U) ≃ₗ[Λ]
        FGModuleCat.of Λ (M₁ ⧸ U₁) × FGModuleCat.of Λ (M₂ ⧸ U₂) :=
      (Submodule.Quotient.equiv U (U₁.prod U₂) e hU_map).trans (quotProdEquivProdQuot U₁ U₂)
    let W' : HeightFiltration Δ (FGModuleCat.of Λ (M ⧸ U)) :=
      { step := fun j => if h : j.1 ≤ k then (W.step ⟨j.1, by omega⟩).map U.mkQ else ⊥
        step_zero := by
          have h0 : (0 : Fin (preorderMaxHeight Ω + 1)).1 ≤ k := Nat.zero_le k
          rw [dite_eq_left h0]
          have hidx : (⟨(0 : Fin (preorderMaxHeight Ω + 1)).1, by omega⟩ :
              Fin (preorderMaxHeight Ω + 1)) = 0 := Fin.ext rfl
          rw [hidx, W.step_zero, Submodule.map_top, Submodule.range_mkQ]
        step_last := by
          have hnot : ¬ ((⟨preorderMaxHeight Ω, Nat.lt_succ_self _⟩ :
              Fin (preorderMaxHeight Ω + 1)).1 ≤ k) := by
            simp only
            omega
          exact dite_eq_right hnot
        antitone := by
          intro a b hab
          have hab' : a.1 ≤ b.1 := hab
          dsimp only
          by_cases hb : b.1 ≤ k
          · have ha : a.1 ≤ k := hab'.trans hb
            rw [dite_eq_left hb, dite_eq_left ha]
            exact Submodule.map_mono (W.antitone (Fin.mk_le_mk.mpr hab'))
          · rw [dite_eq_right hb]
            exact bot_le
        mult := fun ω => if preorderHeight ω ≤ k then W.mult ω else 0
        quot_iso := fun j => by
          by_cases hj : j.1 < k
          · have hjc : j.castSucc.1 ≤ k := by simp [hj.le]
            have hjs : j.succ.1 ≤ k := by simp; omega
            have hidx_c : (⟨j.castSucc.1, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) =
                j.castSucc := Fin.ext rfl
            have hidx_s : (⟨j.succ.1, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) =
                j.succ := Fin.ext rfl
            have hUA : U ≤ W.step j.succ := W.antitone (Fin.mk_le_mk.mpr (by simp; omega))
            have hAB : W.step j.succ ≤ W.step j.castSucc := W.step_succ_le j
            let eSub : (↥((W.step j.castSucc).map U.mkQ) ⧸
                ((W.step j.succ).map U.mkQ).comap ((W.step j.castSucc).map U.mkQ).subtype) ≃ₗ[Λ]
                W.subquotient j :=
              (subquotientMapQEquiv hUA hAB).symm
            obtain ⟨eWj⟩ := W.quot_iso j
            let eMult :
                (⨁ ω : { ω : Ω // preorderHeight ω = j.1 + 1 }, Fin (W.mult ω) → Δ ω) ≃ₗ[Λ]
                (⨁ ω : { ω : Ω // preorderHeight ω = j.1 + 1 },
                  Fin (if preorderHeight ω.1 ≤ k then W.mult ω.1 else 0) → Δ ω.1) :=
              DirectSum.congrLinearEquiv fun ω =>
                LinearEquiv.piCongrLeft Λ (fun _ => (Δ ω.1 : Type v))
                  (Fin.castOrderIso (ite_eq_left (by have hω := ω.2; omega)).symm).toEquiv
            refine ⟨(Submodule.subquotientEquivOfEq _ _ _ _ ?_ ?_).trans
              (eSub.trans (eWj.trans eMult))⟩
            · rw [dite_eq_left hjs, hidx_s]
            · rw [dite_eq_left hjc, hidx_c]
          · have hkj : k ≤ j.1 := le_of_not_gt hj
            have hstep_c : (if h : j.castSucc.1 ≤ k then
                (W.step ⟨j.castSucc.1, by omega⟩).map U.mkQ else ⊥) = ⊥ := by
              rcases eq_or_lt_of_le hkj with hjk | hlt
              · have hjc : j.castSucc.1 ≤ k := by simp [hjk]
                have hidx : (⟨j.castSucc.1, by omega⟩ : Fin (preorderMaxHeight Ω + 1)) =
                    i.castSucc := Fin.ext (by simp [i, hjk])
                rw [dite_eq_left hjc, hidx]
                exact Submodule.mkQ_map_self U
              · have hjc : ¬ (j.castSucc.1 ≤ k) := by simp; omega
                exact dite_eq_right hjc
            have hstep_s : (if h : j.succ.1 ≤ k then
                (W.step ⟨j.succ.1, by omega⟩).map U.mkQ else ⊥) = ⊥ := by
              have hjs : ¬ (j.succ.1 ≤ k) := by simp; omega
              exact dite_eq_right hjs
            have hSubBot : Subsingleton
                (↥(⊥ : Submodule Λ (M ⧸ U)) ⧸
                  (⊥ : Submodule Λ (M ⧸ U)).comap (⊥ : Submodule Λ (M ⧸ U)).subtype) :=
              Submodule.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
            have hSubR : Subsingleton
                (⨁ ω : { ω : Ω // preorderHeight ω = j.1 + 1 },
                  Fin (if preorderHeight ω.1 ≤ k then W.mult ω.1 else 0) → Δ ω.1) := by
              refine ⟨fun x y => ?_⟩
              ext ω m
              have hω : ¬ (preorderHeight ω.1 ≤ k) := by rw [ω.2]; omega
              rw [ite_eq_right hω] at m
              exact Fin.elim0 m
            let eZero :
                (↥(⊥ : Submodule Λ (M ⧸ U)) ⧸
                  (⊥ : Submodule Λ (M ⧸ U)).comap (⊥ : Submodule Λ (M ⧸ U)).subtype) ≃ₗ[Λ]
                (⨁ ω : { ω : Ω // preorderHeight ω = j.1 + 1 },
                  Fin (if preorderHeight ω.1 ≤ k then W.mult ω.1 else 0) → Δ ω.1) :=
              { toFun := fun _ => 0
                invFun := fun _ => 0
                left_inv := fun _ => Subsingleton.elim _ _
                right_inv := fun _ => Subsingleton.elim _ _
                map_add' := fun _ _ => Subsingleton.elim _ _
                map_smul' := fun _ _ => Subsingleton.elim _ _ }
            exact ⟨(Submodule.subquotientEquivOfEq _ _ ⊥ ⊥ hstep_s hstep_c).trans eZero⟩ }
    have hW'_step : W'.step ⟨k, by omega⟩ = ⊥ := by
      have hk_le : (⟨k, by omega⟩ : Fin (preorderMaxHeight Ω + 1)).1 ≤ k := le_rfl
      change (if h : (⟨k, by omega⟩ : Fin (preorderMaxHeight Ω + 1)).1 ≤ k then
        (W.step ⟨(⟨k, by omega⟩ : Fin (preorderMaxHeight Ω + 1)).1, by omega⟩).map U.mkQ
        else ⊥) = ⊥
      rw [dite_eq_left hk_le]
      exact Submodule.mkQ_map_self U
    obtain ⟨hQ₁_filt, hQ₂_filt⟩ :=
      isDeltaFiltered_of_linearEquiv_prod_aux k (by omega) eQuot W' hW'_step
    have hex₁ : Function.Exact U₁.subtype U₁.mkQ :=
      LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
    have hex₂ : Function.Exact U₂.subtype U₂.mkQ :=
      LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype, Submodule.ker_mkQ])
    exact ⟨isDeltaFiltered_of_shortExact IsHomologicalSystem.indecomposable
        (Submodule.subtype_injective U₁) (Submodule.mkQ_surjective U₁) hex₁ hU₁_filt hQ₁_filt,
      isDeltaFiltered_of_shortExact IsHomologicalSystem.indecomposable
        (Submodule.subtype_injective U₂) (Submodule.mkQ_surjective U₂) hex₂ hU₂_filt hQ₂_filt⟩

/-- If $M \in \mathfrak{F}(\Delta)$ is linearly equivalent to a product $M_1 \times M_2$, then
both $M_1$ and $M_2$ belong to $\mathfrak{F}(\Delta)$. -/
theorem isDeltaFiltered_of_linearEquiv_prod
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M₁ M₂ : FGModuleCat.{v} Λ} (e : M ≃ₗ[Λ] M₁ × M₂)
    (hM : IsDeltaFiltered Δ M) :
    IsDeltaFiltered Δ M₁ ∧ IsDeltaFiltered Δ M₂ := by
  obtain ⟨W⟩ := exists_heightFiltration hM
  exact isDeltaFiltered_of_linearEquiv_prod_aux (preorderMaxHeight Ω) le_rfl e W W.step_last

/-- If $M \in \mathfrak{F}(\Delta)$ is isomorphic to a binary biproduct $M_1 \boxplus M_2$, then
both $M_1$ and $M_2$ belong to $\mathfrak{F}(\Delta)$. -/
theorem isDeltaFiltered_of_iso_biprod
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M₁ M₂ : FGModuleCat.{v} Λ} (e : M ≅ M₁ ⊞ M₂)
    (hM : IsDeltaFiltered Δ M) :
    IsDeltaFiltered Δ M₁ ∧ IsDeltaFiltered Δ M₂ :=
  isDeltaFiltered_of_linearEquiv_prod
    (FGModuleCat.isoToLinearEquiv (e.trans (FGModuleCat.biprodIsoProd M₁ M₂))) hM

/-- If $M \in \mathfrak{F}(\Delta)$ decomposes as an internal direct sum of complementary
submodules $M_1$ and $M_2$, then both $M_1$ and $M_2$ belong to $\mathfrak{F}(\Delta)$. -/
theorem isDeltaFiltered_of_isCompl
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M : FGModuleCat.{v} Λ} {M₁ M₂ : Submodule Λ M} (h : IsCompl M₁ M₂)
    (hM : IsDeltaFiltered Δ M) :
    IsDeltaFiltered Δ (FGModuleCat.of Λ M₁) ∧ IsDeltaFiltered Δ (FGModuleCat.of Λ M₂) := by
  have hNoethM : IsNoetherian Λ M := inferInstance
  have hFin₁ : Module.Finite Λ M₁ := inferInstance
  have hFin₂ : Module.Finite Λ M₂ := inferInstance
  exact isDeltaFiltered_of_linearEquiv_prod (Submodule.prodEquivOfIsCompl M₁ M₂ h).symm hM

/-- The category $\mathfrak{F}(\Delta)$ is closed under retracts (direct summands). -/
theorem isDeltaFiltered_of_retract
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M₁ M : FGModuleCat.{v} Λ} (f : M₁ ⟶ M) (r : M ⟶ M₁) (hfr : f ≫ r = 𝟙 M₁)
    (hM : IsDeltaFiltered Δ M) :
    IsDeltaFiltered Δ M₁ := by
  let fLin : M₁ →ₗ[Λ] M := f.hom.hom
  let rLin : M →ₗ[Λ] M₁ := r.hom.hom
  have hrf : ∀ x : M₁, rLin (fLin x) = x := fun x =>
    congrArg (fun φ : M₁ ⟶ M₁ => φ.hom.hom x) hfr
  have hfInj : Function.Injective fLin := fun x y hxy => by
    rw [← hrf x, ← hrf y, hxy]
  have hcompl : IsCompl (LinearMap.range fLin) (LinearMap.ker rLin) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨?_, ?_⟩
    · rintro y ⟨⟨x, rfl⟩, hy⟩
      have hx : x = 0 := by simpa [rLin, hrf x] using hy
      simp [hx]
    · intro y _
      have hsub : y - fLin (rLin y) ∈ LinearMap.ker rLin := by
        simp [LinearMap.mem_ker, hrf]
      simpa using Submodule.add_mem_sup (LinearMap.mem_range_self fLin (rLin y)) hsub
  have hNoethM : IsNoetherian Λ M := inferInstance
  have hFinKer : Module.Finite Λ (LinearMap.ker rLin) := inferInstance
  let e : M ≃ₗ[Λ] M₁ × FGModuleCat.of Λ (LinearMap.ker rLin) :=
    (Submodule.prodEquivOfIsCompl (LinearMap.range fLin) (LinearMap.ker rLin) hcompl).symm.trans
      ((LinearEquiv.ofInjective fLin hfInj).symm.prodCongr (LinearEquiv.refl Λ _))
  exact (isDeltaFiltered_of_linearEquiv_prod e hM).1

/-- Over an Artinian ring $\Lambda$, the full subcategory $\mathfrak{F}(\Delta)$ of
$\Delta$-filtered modules associated to a homological system is closed under retracts (direct
summands). -/
instance instIsStableUnderRetractsDeltaFilteredSubcategory
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    (Δ : Ω → FGModuleCat.{v} Λ) [IsHomologicalSystem Ω Δ] :
    (deltaFilteredSubcategory Δ).IsStableUnderRetracts where
  of_retract r hY := isDeltaFiltered_of_retract r.i r.r r.retract hY

private theorem isArtinianRing_of_artinAlgebra (R : Type*) [CommRing R] [IsArtinianRing R]
    (Λ : Type u) [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] : IsArtinianRing Λ := by
  have : IsArtinian R Λ := isArtinian_of_fg_of_artinian'
  exact isArtinian_of_tower R inferInstance

/-- Over any Artin $R$-algebra $\Lambda$ ($R$ a commutative Artinian ring and $\Lambda$ a finitely
generated $R$-algebra), the full subcategory $\mathfrak{F}(\Delta)$ of $\Delta$-filtered modules
associated to a homological system $(\Delta; \Omega, \le)$ is closed under direct summands
(retracts). -/
theorem isStableUnderRetracts_deltaFilteredSubcategory_of_artinAlgebra
    (R : Type*) [CommRing R] [IsArtinianRing R]
    {Λ : Type u} [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] [Small.{v} Λ]
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    (Δ : Ω → FGModuleCat.{v} Λ) [IsHomologicalSystem Ω Δ] :
    (deltaFilteredSubcategory Δ).IsStableUnderRetracts := by
  have := isArtinianRing_of_artinAlgebra R Λ
  infer_instance

private theorem exists_exact_of_iso_biprod {Λ : Type u} [Ring Λ]
    {M M₁ M₂ : FGModuleCat.{v} Λ} (e : M ≅ M₁ ⊞ M₂) :
    ∃ (f : M₁ →ₗ[Λ] M) (g : M →ₗ[Λ] M₂),
      Function.Injective f ∧ Function.Surjective g ∧ Function.Exact f g := by
  let eProd : M ≃ₗ[Λ] M₁ × M₂ :=
    FGModuleCat.isoToLinearEquiv (e.trans (FGModuleCat.biprodIsoProd M₁ M₂))
  let f : ↥M₁ →ₗ[Λ] ↥M := (eProd.symm : (↥M₁ × ↥M₂) →ₗ[Λ] ↥M).comp (LinearMap.inl Λ ↥M₁ ↥M₂)
  let g : ↥M →ₗ[Λ] ↥M₂ := (LinearMap.snd Λ ↥M₁ ↥M₂).comp (eProd : ↥M →ₗ[Λ] (↥M₁ × ↥M₂))
  refine ⟨f, g, eProd.symm.injective.comp (LinearMap.inl_injective (R := Λ)),
    (LinearMap.snd_surjective (R := Λ)).comp eProd.surjective, fun x => ?_⟩
  rw [Set.mem_range]
  refine ⟨fun hx => ⟨(eProd x).1, ?_⟩, ?_⟩
  · have hpair : ((eProd x).1, (0 : ↥M₂)) = eProd x := Prod.ext rfl hx.symm
    change eProd.symm ((eProd x).1, (0 : ↥M₂)) = x
    rw [hpair, eProd.symm_apply_apply]
  · rintro ⟨y, rfl⟩
    change (eProd (eProd.symm (y, (0 : ↥M₂)))).2 = 0
    rw [eProd.apply_symm_apply]

/-- Factor multiplicities $\ell_\omega$ are additive on binary biproduct decompositions
$M \cong M_1 \boxplus M_2$. -/
theorem deltaMultiplicity_eq_add_of_iso_biprod
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M₁ M₂ : FGModuleCat.{v} Λ} (e : M ≅ M₁ ⊞ M₂) (hM : IsDeltaFiltered Δ M)
    (h₁ : IsDeltaFiltered Δ M₁ := (isDeltaFiltered_of_iso_biprod e hM).1)
    (h₂ : IsDeltaFiltered Δ M₂ := (isDeltaFiltered_of_iso_biprod e hM).2)
    (ω : Ω) :
    deltaMultiplicity Δ M hM ω = deltaMultiplicity Δ M₁ h₁ ω + deltaMultiplicity Δ M₂ h₂ ω := by
  obtain ⟨_, _, hf, hg, hex⟩ := exists_exact_of_iso_biprod e
  exact deltaMultiplicity_eq_add_of_exact hf hg hex h₁ h₂ hM ω

/-- The $\Delta$-length $\ell$ is additive on binary biproduct decompositions
$M \cong M_1 \boxplus M_2$. -/
theorem deltaLength_eq_add_of_iso_biprod
    {Λ : Type u} [Ring Λ] [Small.{v} Λ] [IsArtinianRing Λ] {Ω : Type*}
    [Fintype Ω] [Nonempty Ω] [Preorder Ω]
    {Δ : Ω → FGModuleCat.{v} Λ} [IsHomologicalSystem Ω Δ]
    {M M₁ M₂ : FGModuleCat.{v} Λ} (e : M ≅ M₁ ⊞ M₂) (hM : IsDeltaFiltered Δ M)
    (h₁ : IsDeltaFiltered Δ M₁ := (isDeltaFiltered_of_iso_biprod e hM).1)
    (h₂ : IsDeltaFiltered Δ M₂ := (isDeltaFiltered_of_iso_biprod e hM).2) :
    deltaLength Δ M hM = deltaLength Δ M₁ h₁ + deltaLength Δ M₂ h₂ := by
  obtain ⟨_, _, hf, hg, hex⟩ := exists_exact_of_iso_biprod e
  exact deltaLength_eq_add_of_exact hf hg hex h₁ h₂ hM

end Papers.arxiv_2105_02355
