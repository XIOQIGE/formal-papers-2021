module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Casas-de la Rosa,
   "Relationships between some selection principles and star selection principles",
   arXiv:2109.11588 (v1), https://arxiv.org/abs/2109.11588. Original paper copyright (c) 2021
   Javier Casas-de la Rosa, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Lattice.Image

import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Range

/-!
# Complement Families and CRT Star-Type Selection Principles

Elementwise complement operations $\mathcal{U}^c$ and $\mathscr{A}^c$ on families and collections
of subsets, auxiliary finite-intersection and finite-union families around sets and points, and the
eight Rothberger-type and Menger-type selection principles $\mathbf{DS}_1$, $\mathbf{CS}_1$,
$\mathbf{SDS}_1$, $\mathbf{SCS}_1$, $\mathbf{DS}_{\mathrm{fin}}$, $\mathbf{CS}_{\mathrm{fin}}$,
$\mathbf{SDS}_{\mathrm{fin}}$, and $\mathbf{SCS}_{\mathrm{fin}}$ introduced by Cruz-Castillo,
Ramírez-Páramo, and Tenorio and studied by Casas-de la Rosa (`arXiv:2109.11588v1`).

## Main declarations

- `Papers.arxiv_2109_11588.complFamily`, `Papers.arxiv_2109_11588.complCollection`:
  elementwise complement family $\mathcal{U}^c$ and complement collection $\mathscr{A}^c$,
  together with involution, injectivity, monotonicity, union/finiteness preservation, and De
  Morgan `⋃₀` / `⋂₀` identities.
- `Papers.arxiv_2109_11588.dsFinInterFamily`, `Papers.arxiv_2109_11588.csFinUnionFamily`,
  `Papers.arxiv_2109_11588.sdsFinInterFamily`,
  `Papers.arxiv_2109_11588.scsFinUnionFamily`: auxiliary finite-intersection and finite-union
  families together with membership characterizations, base members, union formulas, and exact De
  Morgan complement dualities (`complFamily_csFinUnionFamily`, `complFamily_dsFinInterFamily`,
  `complFamily_scsFinUnionFamily`, `complFamily_sdsFinInterFamily`).
- `Papers.arxiv_2109_11588.HasDS1Selection`, `Papers.arxiv_2109_11588.HasCS1Selection`,
  `Papers.arxiv_2109_11588.HasSDS1Selection`, `Papers.arxiv_2109_11588.HasSCS1Selection`:
  Rothberger-type CRT selection principles.
- `Papers.arxiv_2109_11588.HasDSFinSelection`, `Papers.arxiv_2109_11588.HasCSFinSelection`,
  `Papers.arxiv_2109_11588.HasSDSFinSelection`,
  `Papers.arxiv_2109_11588.HasSCSFinSelection`: Menger-type CRT selection principles,
  Rothberger-to-Menger implications, and `Fin (k n)`-indexed finite-enumeration characterizations.

## Source correspondence

- `main.tex` (``, Subsection 1.1): `complFamily`,
  `complCollection`, `compl_sUnion_eq_sInter_complFamily`, `compl_sInter_eq_sUnion_complFamily`.
- ``: `dsFinInterFamily`, `csFinUnionFamily`, `sdsFinInterFamily`,
  `scsFinUnionFamily`, `HasDS1Selection`, `HasCS1Selection`, `HasSDS1Selection`,
  `HasSCS1Selection`.
- ``: `HasDSFinSelection`, `HasCSFinSelection`, `HasSDSFinSelection`,
  `HasSCSFinSelection`, `hasDSFinSelection_iff_exists_fin`, `hasCSFinSelection_iff_exists_fin`,
  `hasSDSFinSelection_iff_exists_fin`, `hasSCSFinSelection_iff_exists_fin`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_11588

/-! ### Complement operations on families and collections -/

section Complements
variable {X : Type*}

/-- Elementwise complement family $\mathcal{U}^c = \{U^c : U \in \mathcal{U}\}$ of a family of
subsets of $X$. -/
def complFamily (𝒰 : Set (Set X)) : Set (Set X) := compl '' 𝒰
theorem complFamily_def (𝒰 : Set (Set X)) : complFamily 𝒰 = compl '' 𝒰 := by rfl

/-- Complement collection $\mathscr{A}^c = \{\mathcal{U}^c : \mathcal{U} \in \mathscr{A}\}$ of a
collection of families of subsets of $X$. -/
def complCollection (𝒜 : Set (Set (Set X))) : Set (Set (Set X)) := complFamily '' 𝒜
theorem complCollection_def (𝒜 : Set (Set (Set X))) :
    complCollection 𝒜 = complFamily '' 𝒜 := by rfl

@[simp, grind =] theorem mem_complFamily_iff {𝒰 : Set (Set X)} {A : Set X} :
    A ∈ complFamily 𝒰 ↔ Aᶜ ∈ 𝒰 := by
  rw [complFamily_def, Set.mem_image]
  constructor
  · rintro ⟨U, hU, rfl⟩
    rwa [compl_compl]
  · exact fun hAc ↦ ⟨Aᶜ, hAc, compl_compl A⟩

@[simp, grind =] theorem complFamily_complFamily (𝒰 : Set (Set X)) :
    complFamily (complFamily 𝒰) = 𝒰 := by
  ext A; simp only [mem_complFamily_iff, compl_compl]

@[simp, grind =] theorem mem_complCollection_iff {𝒜 : Set (Set (Set X))} {𝒰 : Set (Set X)} :
    𝒰 ∈ complCollection 𝒜 ↔ complFamily 𝒰 ∈ 𝒜 := by
  rw [complCollection_def, Set.mem_image]
  constructor
  · rintro ⟨𝒱, h𝒱, rfl⟩
    rwa [complFamily_complFamily]
  · exact fun h𝒰 ↦ ⟨complFamily 𝒰, h𝒰, complFamily_complFamily 𝒰⟩

@[simp, grind =] theorem complCollection_complCollection (𝒜 : Set (Set (Set X))) :
    complCollection (complCollection 𝒜) = 𝒜 := by
  ext 𝒰; simp only [mem_complCollection_iff, complFamily_complFamily]

@[simp, grind =] theorem complFamily_empty : complFamily (∅ : Set (Set X)) = ∅ := by
  simp only [complFamily_def, Set.image_empty]

@[simp, grind =] theorem complFamily_singleton (U : Set X) :
    complFamily ({U} : Set (Set X)) = {Uᶜ} := by
  simp only [complFamily_def, Set.image_singleton]

@[simp, grind =] theorem complCollection_empty :
    complCollection (∅ : Set (Set (Set X))) = ∅ := by
  simp only [complCollection_def, Set.image_empty]

@[simp, grind =] theorem complCollection_singleton (𝒰 : Set (Set X)) :
    complCollection ({𝒰} : Set (Set (Set X))) = {complFamily 𝒰} := by
  simp only [complCollection_def, Set.image_singleton]

/-- Taking elementwise complements on set families is an involution. -/
theorem complFamily_involutive : Function.Involutive (complFamily (X := X)) :=
  complFamily_complFamily

/-- Taking elementwise complements on set families is injective. -/
theorem complFamily_injective : Function.Injective (complFamily (X := X)) :=
  complFamily_involutive.injective

@[simp, grind =] theorem complFamily_inj {𝒰 𝒱 : Set (Set X)} :
    complFamily 𝒰 = complFamily 𝒱 ↔ 𝒰 = 𝒱 := complFamily_injective.eq_iff

/-- Taking familywise complements on collections of families is an involution. -/
theorem complCollection_involutive : Function.Involutive (complCollection (X := X)) :=
  complCollection_complCollection

/-- Taking familywise complements on collections of families is injective. -/
theorem complCollection_injective : Function.Injective (complCollection (X := X)) :=
  complCollection_involutive.injective

@[simp, grind =] theorem complCollection_inj {𝒜 ℬ : Set (Set (Set X))} :
    complCollection 𝒜 = complCollection ℬ ↔ 𝒜 = ℬ := complCollection_injective.eq_iff

/-- Monotonicity of `complFamily` with respect to inclusion of families. -/
theorem complFamily_mono {𝒰 𝒱 : Set (Set X)} (h : 𝒰 ⊆ 𝒱) : complFamily 𝒰 ⊆ complFamily 𝒱 :=
  Set.image_mono h

@[simp, grind =] theorem complFamily_subset_iff {𝒰 𝒱 : Set (Set X)} :
    complFamily 𝒰 ⊆ complFamily 𝒱 ↔ 𝒰 ⊆ 𝒱 :=
  ⟨fun h ↦ by simpa only [complFamily_complFamily] using complFamily_mono h, complFamily_mono⟩

/-- Monotonicity of `complCollection` with respect to inclusion of collections. -/
theorem complCollection_mono {𝒜 ℬ : Set (Set (Set X))} (h : 𝒜 ⊆ ℬ) :
    complCollection 𝒜 ⊆ complCollection ℬ := Set.image_mono h

@[simp, grind =] theorem complCollection_subset_iff {𝒜 ℬ : Set (Set (Set X))} :
    complCollection 𝒜 ⊆ complCollection ℬ ↔ 𝒜 ⊆ ℬ :=
  ⟨fun h ↦ by simpa only [complCollection_complCollection] using complCollection_mono h,
    complCollection_mono⟩

/-- `complFamily` distributes over binary unions of families. -/
theorem complFamily_union (𝒰 𝒱 : Set (Set X)) :
    complFamily (𝒰 ∪ 𝒱) = complFamily 𝒰 ∪ complFamily 𝒱 := Set.image_union compl 𝒰 𝒱

/-- `complFamily` distributes over indexed unions of families. -/
theorem complFamily_iUnion {ι : Sort*} (𝒰 : ι → Set (Set X)) :
    complFamily (⋃ i, 𝒰 i) = ⋃ i, complFamily (𝒰 i) := Set.image_iUnion

/-- `complFamily` distributes over bounded indexed unions of families. -/
theorem complFamily_biUnion {α : Type*} (s : Set α) (𝒰 : α → Set (Set X)) :
    complFamily (⋃ a ∈ s, 𝒰 a) = ⋃ a ∈ s, complFamily (𝒰 a) :=
  Set.image_iUnion₂ compl fun a (_ : a ∈ s) ↦ 𝒰 a

/-- Reindexing a bounded union over `complFamily 𝒰` as a bounded union over `𝒰`. -/
theorem biUnion_complFamily {β : Type*} (𝒰 : Set (Set X)) (f : Set X → Set β) :
    (⋃ D ∈ complFamily 𝒰, f D) = ⋃ U ∈ 𝒰, f Uᶜ := by
  rw [complFamily_def, Set.biUnion_image]

/-- `complFamily` commutes with taking the range of an indexed family of subsets. -/
theorem complFamily_range {ι : Sort*} (U : ι → Set X) :
    complFamily (Set.range U) = Set.range fun i ↦ (U i)ᶜ := by
  rw [complFamily_def, ← Set.range_comp]; rfl

@[simp, grind =] theorem finite_complFamily_iff {ℱ : Set (Set X)} :
    (complFamily ℱ).Finite ↔ ℱ.Finite := by
  refine ⟨fun h ↦ ?_, fun h ↦ complFamily_def ℱ ▸ h.image compl⟩
  have h' : (complFamily (complFamily ℱ)).Finite := complFamily_def _ ▸ h.image compl
  rwa [complFamily_complFamily] at h'

@[simp, grind =] theorem nonempty_complFamily_iff {ℱ : Set (Set X)} :
    (complFamily ℱ).Nonempty ↔ ℱ.Nonempty := Set.image_nonempty

/-- De Morgan law `(⋃₀ 𝒱)ᶜ = ⋂₀ (complFamily 𝒱)` for a family of subsets. -/
theorem compl_sUnion_eq_sInter_complFamily (𝒱 : Set (Set X)) :
    (⋃₀ 𝒱)ᶜ = ⋂₀ (complFamily 𝒱) := Set.compl_sUnion 𝒱

/-- De Morgan law `(⋂₀ ℱ)ᶜ = ⋃₀ (complFamily ℱ)` for a family of subsets. -/
theorem compl_sInter_eq_sUnion_complFamily (ℱ : Set (Set X)) :
    (⋂₀ ℱ)ᶜ = ⋃₀ (complFamily ℱ) := by
  rw [← compl_compl (⋃₀ (complFamily ℱ)), compl_sUnion_eq_sInter_complFamily,
    complFamily_complFamily]

end Complements

/-! ### Auxiliary finite-intersection and finite-union families -/

section AuxFamilies
variable {X : Type*}

/-- Auxiliary family
$\{\bigcap \mathcal{F} : \mathcal{F} \in [\mathcal{D}]^{<\omega},\;
\forall E \in \mathcal{F},\; D^c \cap E^c \neq \emptyset\}$
for the $\mathbf{DS}_1$ and $\mathbf{DS}_{\mathrm{fin}}$ selection principles. -/
def dsFinInterFamily (𝒟 : Set (Set X)) (D : Set X) : Set (Set X) :=
  {S | ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, (Dᶜ ∩ Eᶜ).Nonempty) ∧ ⋂₀ ℱ = S}
theorem dsFinInterFamily_def (𝒟 : Set (Set X)) (D : Set X) :
    dsFinInterFamily 𝒟 D =
      {S | ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, (Dᶜ ∩ Eᶜ).Nonempty) ∧ ⋂₀ ℱ = S} := by rfl
@[simp, grind =] theorem mem_dsFinInterFamily_iff {𝒟 : Set (Set X)} {D S : Set X} :
    S ∈ dsFinInterFamily 𝒟 D ↔
      ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, (Dᶜ ∩ Eᶜ).Nonempty) ∧ ⋂₀ ℱ = S := by rfl

/-- Auxiliary family
$\{\bigcup \mathcal{V} : \mathcal{V} \in [\mathcal{U}]^{<\omega},\;
\forall V \in \mathcal{V},\; U \cap V \neq \emptyset\}$
for the $\mathbf{CS}_1$ and $\mathbf{CS}_{\mathrm{fin}}$ selection principles. -/
def csFinUnionFamily (𝒰 : Set (Set X)) (U : Set X) : Set (Set X) :=
  {S | ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, (U ∩ V).Nonempty) ∧ ⋃₀ 𝒱 = S}
theorem csFinUnionFamily_def (𝒰 : Set (Set X)) (U : Set X) :
    csFinUnionFamily 𝒰 U =
      {S | ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, (U ∩ V).Nonempty) ∧ ⋃₀ 𝒱 = S} := by rfl
@[simp, grind =] theorem mem_csFinUnionFamily_iff {𝒰 : Set (Set X)} {U S : Set X} :
    S ∈ csFinUnionFamily 𝒰 U ↔
      ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, (U ∩ V).Nonempty) ∧ ⋃₀ 𝒱 = S := by rfl

/-- Auxiliary family
$\{\bigcap \mathcal{F} : \mathcal{F} \in [\mathcal{D}]^{<\omega},\;
\forall E \in \mathcal{F},\; x \in E^c\}$
for the $\mathbf{SDS}_1$ and $\mathbf{SDS}_{\mathrm{fin}}$ selection principles. -/
def sdsFinInterFamily (𝒟 : Set (Set X)) (x : X) : Set (Set X) :=
  {S | ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, x ∈ Eᶜ) ∧ ⋂₀ ℱ = S}
theorem sdsFinInterFamily_def (𝒟 : Set (Set X)) (x : X) :
    sdsFinInterFamily 𝒟 x =
      {S | ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, x ∈ Eᶜ) ∧ ⋂₀ ℱ = S} := by rfl
@[simp, grind =] theorem mem_sdsFinInterFamily_iff {𝒟 : Set (Set X)} {x : X} {S : Set X} :
    S ∈ sdsFinInterFamily 𝒟 x ↔
      ∃ ℱ, ℱ ⊆ 𝒟 ∧ ℱ.Finite ∧ (∀ E ∈ ℱ, x ∈ Eᶜ) ∧ ⋂₀ ℱ = S := by rfl

/-- Auxiliary family
$\{\bigcup \mathcal{V} : \mathcal{V} \in [\mathcal{U}]^{<\omega},\;
\forall V \in \mathcal{V},\; x \in V\}$
for the $\mathbf{SCS}_1$ and $\mathbf{SCS}_{\mathrm{fin}}$ selection principles. -/
def scsFinUnionFamily (𝒰 : Set (Set X)) (x : X) : Set (Set X) :=
  {S | ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, x ∈ V) ∧ ⋃₀ 𝒱 = S}
theorem scsFinUnionFamily_def (𝒰 : Set (Set X)) (x : X) :
    scsFinUnionFamily 𝒰 x =
      {S | ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, x ∈ V) ∧ ⋃₀ 𝒱 = S} := by rfl
@[simp, grind =] theorem mem_scsFinUnionFamily_iff {𝒰 : Set (Set X)} {x : X} {S : Set X} :
    S ∈ scsFinUnionFamily 𝒰 x ↔
      ∃ 𝒱, 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ (∀ V ∈ 𝒱, x ∈ V) ∧ ⋃₀ 𝒱 = S := by rfl

/-- The empty union belongs to `csFinUnionFamily 𝒰 U` (witnessed by $\mathcal{V} = \emptyset$). -/
theorem empty_mem_csFinUnionFamily (𝒰 : Set (Set X)) (U : Set X) :
    ∅ ∈ csFinUnionFamily 𝒰 U :=
  ⟨∅, Set.empty_subset 𝒰, Set.finite_empty, fun _ h ↦ False.elim h, Set.sUnion_empty⟩

/-- The ambient set `Set.univ` belongs to `dsFinInterFamily 𝒟 D`
(witnessed by $\mathcal{F} = \emptyset$). -/
theorem univ_mem_dsFinInterFamily (𝒟 : Set (Set X)) (D : Set X) :
    Set.univ ∈ dsFinInterFamily 𝒟 D :=
  ⟨∅, Set.empty_subset 𝒟, Set.finite_empty, fun _ h ↦ False.elim h, Set.sInter_empty⟩

/-- The empty union belongs to `scsFinUnionFamily 𝒰 x` (witnessed by $\mathcal{V} = \emptyset$). -/
theorem empty_mem_scsFinUnionFamily (𝒰 : Set (Set X)) (x : X) :
    ∅ ∈ scsFinUnionFamily 𝒰 x :=
  ⟨∅, Set.empty_subset 𝒰, Set.finite_empty, fun _ h ↦ False.elim h, Set.sUnion_empty⟩

/-- The ambient set `Set.univ` belongs to `sdsFinInterFamily 𝒟 x`
(witnessed by $\mathcal{F} = \emptyset$). -/
theorem univ_mem_sdsFinInterFamily (𝒟 : Set (Set X)) (x : X) :
    Set.univ ∈ sdsFinInterFamily 𝒟 x :=
  ⟨∅, Set.empty_subset 𝒟, Set.finite_empty, fun _ h ↦ False.elim h, Set.sInter_empty⟩

/-- Every $V \in \mathcal{U}$ meeting $U$ belongs to `csFinUnionFamily 𝒰 U` via $\{V\}$. -/
theorem singleton_mem_csFinUnionFamily {𝒰 : Set (Set X)} {U V : Set X}
    (hV : V ∈ 𝒰) (hUV : (U ∩ V).Nonempty) : V ∈ csFinUnionFamily 𝒰 U :=
  ⟨{V}, Set.singleton_subset_iff.mpr hV, Set.finite_singleton V,
    fun _ hW ↦ (Set.mem_singleton_iff.mp hW) ▸ hUV, Set.sUnion_singleton V⟩

/-- A nonempty member $U \in \mathcal{U}$ belongs to `csFinUnionFamily 𝒰 U`. -/
theorem self_mem_csFinUnionFamily {𝒰 : Set (Set X)} {U : Set X}
    (hU : U ∈ 𝒰) (hne : U.Nonempty) : U ∈ csFinUnionFamily 𝒰 U :=
  singleton_mem_csFinUnionFamily hU (by simpa only [Set.inter_self] using hne)

/-- Every $V \in \mathcal{U}$ containing $x$ belongs to `scsFinUnionFamily 𝒰 x` via $\{V\}$. -/
theorem singleton_mem_scsFinUnionFamily {𝒰 : Set (Set X)} {V : Set X} {x : X}
    (hV : V ∈ 𝒰) (hx : x ∈ V) : V ∈ scsFinUnionFamily 𝒰 x :=
  ⟨{V}, Set.singleton_subset_iff.mpr hV, Set.finite_singleton V,
    fun _ hW ↦ (Set.mem_singleton_iff.mp hW) ▸ hx, Set.sUnion_singleton V⟩

/-- Every $E \in \mathcal{D}$ with $D^c \cap E^c \neq \emptyset$ belongs to
`dsFinInterFamily 𝒟 D` via $\{E\}$. -/
theorem singleton_mem_dsFinInterFamily {𝒟 : Set (Set X)} {D E : Set X}
    (hE : E ∈ 𝒟) (hDE : (Dᶜ ∩ Eᶜ).Nonempty) : E ∈ dsFinInterFamily 𝒟 D :=
  ⟨{E}, Set.singleton_subset_iff.mpr hE, Set.finite_singleton E,
    fun _ hF ↦ (Set.mem_singleton_iff.mp hF) ▸ hDE, Set.sInter_singleton E⟩

/-- Every $E \in \mathcal{D}$ with $x \in E^c$ belongs to `sdsFinInterFamily 𝒟 x` via $\{E\}$. -/
theorem singleton_mem_sdsFinInterFamily {𝒟 : Set (Set X)} {E : Set X} {x : X}
    (hE : E ∈ 𝒟) (hx : x ∈ Eᶜ) : E ∈ sdsFinInterFamily 𝒟 x :=
  ⟨{E}, Set.singleton_subset_iff.mpr hE, Set.finite_singleton E,
    fun _ hF ↦ (Set.mem_singleton_iff.mp hF) ▸ hx, Set.sInter_singleton E⟩

/-- Monotonicity of `dsFinInterFamily` in the ambient family $\mathcal{D}$. -/
theorem dsFinInterFamily_mono {𝒟 𝒟' : Set (Set X)} (h : 𝒟 ⊆ 𝒟') (D : Set X) :
    dsFinInterFamily 𝒟 D ⊆ dsFinInterFamily 𝒟' D :=
  fun _ ⟨ℱ, hℱ, hfin, hne, hI⟩ ↦ ⟨ℱ, hℱ.trans h, hfin, hne, hI⟩

/-- Monotonicity of `csFinUnionFamily` in the ambient family $\mathcal{U}$. -/
theorem csFinUnionFamily_mono {𝒰 𝒰' : Set (Set X)} (h : 𝒰 ⊆ 𝒰') (U : Set X) :
    csFinUnionFamily 𝒰 U ⊆ csFinUnionFamily 𝒰' U :=
  fun _ ⟨𝒱, h𝒱, hfin, hne, hU⟩ ↦ ⟨𝒱, h𝒱.trans h, hfin, hne, hU⟩

/-- Monotonicity of `sdsFinInterFamily` in the ambient family $\mathcal{D}$. -/
theorem sdsFinInterFamily_mono {𝒟 𝒟' : Set (Set X)} (h : 𝒟 ⊆ 𝒟') (x : X) :
    sdsFinInterFamily 𝒟 x ⊆ sdsFinInterFamily 𝒟' x :=
  fun _ ⟨ℱ, hℱ, hfin, hx, hI⟩ ↦ ⟨ℱ, hℱ.trans h, hfin, hx, hI⟩

/-- Monotonicity of `scsFinUnionFamily` in the ambient family $\mathcal{U}$. -/
theorem scsFinUnionFamily_mono {𝒰 𝒰' : Set (Set X)} (h : 𝒰 ⊆ 𝒰') (x : X) :
    scsFinUnionFamily 𝒰 x ⊆ scsFinUnionFamily 𝒰' x :=
  fun _ ⟨𝒱, h𝒱, hfin, hx, hU⟩ ↦ ⟨𝒱, h𝒱.trans h, hfin, hx, hU⟩

/-- The union of `csFinUnionFamily 𝒰 U` equals $\bigcup \{V \in \mathcal{U} : U \cap V \neq
\emptyset\}$. -/
theorem sUnion_csFinUnionFamily (𝒰 : Set (Set X)) (U : Set X) :
    ⋃₀ (csFinUnionFamily 𝒰 U) = ⋃₀ {V ∈ 𝒰 | (U ∩ V).Nonempty} := by
  ext x
  simp only [Set.mem_sUnion, mem_csFinUnionFamily_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨𝒱, h𝒱, _, hne, rfl⟩, hx⟩
    obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hx
    exact ⟨V, ⟨h𝒱 hV, hne V hV⟩, hxV⟩
  · rintro ⟨V, ⟨hV, hUV⟩, hxV⟩
    exact ⟨V, singleton_mem_csFinUnionFamily hV hUV, hxV⟩

/-- Every member of `csFinUnionFamily 𝒰 U` is contained in
$\bigcup \{V \in \mathcal{U} : U \cap V \neq \emptyset\}$. -/
theorem subset_sUnion_of_mem_csFinUnionFamily {𝒰 : Set (Set X)} {U S : Set X}
    (hS : S ∈ csFinUnionFamily 𝒰 U) : S ⊆ ⋃₀ {V ∈ 𝒰 | (U ∩ V).Nonempty} :=
  sUnion_csFinUnionFamily 𝒰 U ▸ Set.subset_sUnion_of_mem hS

/-- The union of `scsFinUnionFamily 𝒰 x` equals $\bigcup \{V \in \mathcal{U} : x \in V\}$. -/
theorem sUnion_scsFinUnionFamily (𝒰 : Set (Set X)) (x : X) :
    ⋃₀ (scsFinUnionFamily 𝒰 x) = ⋃₀ {V ∈ 𝒰 | x ∈ V} := by
  ext y
  simp only [Set.mem_sUnion, mem_scsFinUnionFamily_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨𝒱, h𝒱, _, hx, rfl⟩, hy⟩
    obtain ⟨V, hV, hyV⟩ := Set.mem_sUnion.mp hy
    exact ⟨V, ⟨h𝒱 hV, hx V hV⟩, hyV⟩
  · rintro ⟨V, ⟨hV, hxV⟩, hyV⟩
    exact ⟨V, singleton_mem_scsFinUnionFamily hV hxV, hyV⟩

/-- Every member of `scsFinUnionFamily 𝒰 x` is contained in
$\bigcup \{V \in \mathcal{U} : x \in V\}$. -/
theorem subset_sUnion_of_mem_scsFinUnionFamily {𝒰 : Set (Set X)} {x : X} {S : Set X}
    (hS : S ∈ scsFinUnionFamily 𝒰 x) : S ⊆ ⋃₀ {V ∈ 𝒰 | x ∈ V} :=
  sUnion_scsFinUnionFamily 𝒰 x ▸ Set.subset_sUnion_of_mem hS

@[simp, grind =] theorem complFamily_csFinUnionFamily (𝒰 : Set (Set X)) (U : Set X) :
    complFamily (csFinUnionFamily 𝒰 U) = dsFinInterFamily (complFamily 𝒰) Uᶜ := by
  ext S
  simp only [mem_complFamily_iff, mem_csFinUnionFamily_iff, mem_dsFinInterFamily_iff, compl_compl]
  constructor
  · rintro ⟨𝒱, h𝒱, hfin, hne, hU₀⟩
    refine ⟨complFamily 𝒱, complFamily_mono h𝒱, finite_complFamily_iff.mpr hfin, ?_, ?_⟩
    · exact fun E hE ↦ hne Eᶜ (mem_complFamily_iff.mp hE)
    · rw [← compl_sUnion_eq_sInter_complFamily, hU₀, compl_compl]
  · rintro ⟨ℱ, hℱ, hfin, hne, hI₀⟩
    refine ⟨complFamily ℱ, ?_, finite_complFamily_iff.mpr hfin, ?_, ?_⟩
    · simpa only [complFamily_complFamily] using complFamily_mono hℱ
    · exact fun V hV ↦ by simpa only [compl_compl] using hne Vᶜ (mem_complFamily_iff.mp hV)
    · rw [← hI₀, compl_sInter_eq_sUnion_complFamily]

@[simp, grind =] theorem complFamily_dsFinInterFamily (𝒟 : Set (Set X)) (D : Set X) :
    complFamily (dsFinInterFamily 𝒟 D) = csFinUnionFamily (complFamily 𝒟) Dᶜ := by
  have h := complFamily_csFinUnionFamily (complFamily 𝒟) Dᶜ
  rw [complFamily_complFamily, compl_compl] at h
  rw [← h, complFamily_complFamily]

@[simp, grind =] theorem complFamily_scsFinUnionFamily (𝒰 : Set (Set X)) (x : X) :
    complFamily (scsFinUnionFamily 𝒰 x) = sdsFinInterFamily (complFamily 𝒰) x := by
  ext S
  simp only [mem_complFamily_iff, mem_scsFinUnionFamily_iff, mem_sdsFinInterFamily_iff]
  constructor
  · rintro ⟨𝒱, h𝒱, hfin, hx, hU₀⟩
    refine ⟨complFamily 𝒱, complFamily_mono h𝒱, finite_complFamily_iff.mpr hfin, ?_, ?_⟩
    · exact fun E hE ↦ hx Eᶜ (mem_complFamily_iff.mp hE)
    · rw [← compl_sUnion_eq_sInter_complFamily, hU₀, compl_compl]
  · rintro ⟨ℱ, hℱ, hfin, hx, hI₀⟩
    refine ⟨complFamily ℱ, ?_, finite_complFamily_iff.mpr hfin, ?_, ?_⟩
    · simpa only [complFamily_complFamily] using complFamily_mono hℱ
    · exact fun V hV ↦ by simpa only [compl_compl] using hx Vᶜ (mem_complFamily_iff.mp hV)
    · rw [← hI₀, compl_sInter_eq_sUnion_complFamily]

@[simp, grind =] theorem complFamily_sdsFinInterFamily (𝒟 : Set (Set X)) (x : X) :
    complFamily (sdsFinInterFamily 𝒟 x) = scsFinUnionFamily (complFamily 𝒟) x := by
  have h := complFamily_scsFinUnionFamily (complFamily 𝒟) x
  rw [complFamily_complFamily] at h
  rw [← h, complFamily_complFamily]

end AuxFamilies

/-! ### Rothberger-type and Menger-type CRT selection principles -/

section CRTSelectionPrinciples
variable {X : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set (Set X))}

/-- Rothberger-type selection principle $\mathbf{DS}_1(\mathscr{A}, \mathscr{B})$. -/
def HasDS1Selection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
    ∃ D : ℕ → Set X, (∀ n, D n ∈ 𝒟 n) ∧ (⋃ n, dsFinInterFamily (𝒟 n) (D n)) ∈ ℬ
theorem hasDS1Selection_def (𝒜 ℬ : Set (Set (Set X))) : HasDS1Selection 𝒜 ℬ =
    (∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ D : ℕ → Set X, (∀ n, D n ∈ 𝒟 n) ∧ (⋃ n, dsFinInterFamily (𝒟 n) (D n)) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasDS1Selection_iff : HasDS1Selection 𝒜 ℬ ↔
    ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ D : ℕ → Set X, (∀ n, D n ∈ 𝒟 n) ∧ (⋃ n, dsFinInterFamily (𝒟 n) (D n)) ∈ ℬ := by rfl
/-- `HasDS1Selection` is contravariant in the first collection and covariant in the second. -/
theorem HasDS1Selection.mono (h : HasDS1Selection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasDS1Selection 𝒜' ℬ' :=
  fun 𝒟 h𝒟 ↦ let ⟨D, hD, hun⟩ := h 𝒟 fun n ↦ h𝒜 (h𝒟 n); ⟨D, hD, hℬ hun⟩

/-- Rothberger-type selection principle $\mathbf{CS}_1(\mathscr{A}, \mathscr{B})$. -/
def HasCS1Selection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, csFinUnionFamily (𝒰 n) (U n)) ∈ ℬ
theorem hasCS1Selection_def (𝒜 ℬ : Set (Set (Set X))) : HasCS1Selection 𝒜 ℬ =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, csFinUnionFamily (𝒰 n) (U n)) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasCS1Selection_iff : HasCS1Selection 𝒜 ℬ ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ U : ℕ → Set X, (∀ n, U n ∈ 𝒰 n) ∧ (⋃ n, csFinUnionFamily (𝒰 n) (U n)) ∈ ℬ := by rfl
/-- `HasCS1Selection` is contravariant in the first collection and covariant in the second. -/
theorem HasCS1Selection.mono (h : HasCS1Selection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasCS1Selection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨U, hU, hun⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨U, hU, hℬ hun⟩

/-- Strong Rothberger-type selection principle $\mathbf{SDS}_1(\mathscr{A}, \mathscr{B})$. -/
def HasSDS1Selection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
    ∃ x : ℕ → X, (⋃ n, sdsFinInterFamily (𝒟 n) (x n)) ∈ ℬ
theorem hasSDS1Selection_def (𝒜 ℬ : Set (Set (Set X))) : HasSDS1Selection 𝒜 ℬ =
    (∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ x : ℕ → X, (⋃ n, sdsFinInterFamily (𝒟 n) (x n)) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasSDS1Selection_iff : HasSDS1Selection 𝒜 ℬ ↔
    ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ x : ℕ → X, (⋃ n, sdsFinInterFamily (𝒟 n) (x n)) ∈ ℬ := by rfl
/-- `HasSDS1Selection` is contravariant in the first collection and covariant in the second. -/
theorem HasSDS1Selection.mono (h : HasSDS1Selection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasSDS1Selection 𝒜' ℬ' :=
  fun 𝒟 h𝒟 ↦ let ⟨x, hun⟩ := h 𝒟 fun n ↦ h𝒜 (h𝒟 n); ⟨x, hℬ hun⟩

/-- Strong Rothberger-type selection principle $\mathbf{SCS}_1(\mathscr{A}, \mathscr{B})$. -/
def HasSCS1Selection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ x : ℕ → X, (⋃ n, scsFinUnionFamily (𝒰 n) (x n)) ∈ ℬ
theorem hasSCS1Selection_def (𝒜 ℬ : Set (Set (Set X))) : HasSCS1Selection 𝒜 ℬ =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ x : ℕ → X, (⋃ n, scsFinUnionFamily (𝒰 n) (x n)) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasSCS1Selection_iff : HasSCS1Selection 𝒜 ℬ ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ x : ℕ → X, (⋃ n, scsFinUnionFamily (𝒰 n) (x n)) ∈ ℬ := by rfl
/-- `HasSCS1Selection` is contravariant in the first collection and covariant in the second. -/
theorem HasSCS1Selection.mono (h : HasSCS1Selection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasSCS1Selection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨x, hun⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨x, hℬ hun⟩

/-- Menger-type selection principle $\mathbf{DS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
def HasDSFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
    ∃ 𝒟f : ℕ → Set (Set X), (∀ n, 𝒟f n ⊆ 𝒟 n ∧ (𝒟f n).Finite) ∧
      (⋃ n, ⋃ D ∈ 𝒟f n, dsFinInterFamily (𝒟 n) D) ∈ ℬ
theorem hasDSFinSelection_def (𝒜 ℬ : Set (Set (Set X))) : HasDSFinSelection 𝒜 ℬ =
    (∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ 𝒟f : ℕ → Set (Set X), (∀ n, 𝒟f n ⊆ 𝒟 n ∧ (𝒟f n).Finite) ∧
        (⋃ n, ⋃ D ∈ 𝒟f n, dsFinInterFamily (𝒟 n) D) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasDSFinSelection_iff : HasDSFinSelection 𝒜 ℬ ↔
    ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ 𝒟f : ℕ → Set (Set X), (∀ n, 𝒟f n ⊆ 𝒟 n ∧ (𝒟f n).Finite) ∧
        (⋃ n, ⋃ D ∈ 𝒟f n, dsFinInterFamily (𝒟 n) D) ∈ ℬ := by rfl
/-- `HasDSFinSelection` is contravariant in the first collection and covariant in the second. -/
theorem HasDSFinSelection.mono (h : HasDSFinSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasDSFinSelection 𝒜' ℬ' :=
  fun 𝒟 h𝒟 ↦ let ⟨𝒟f, h𝒟f, hun⟩ := h 𝒟 fun n ↦ h𝒜 (h𝒟 n); ⟨𝒟f, h𝒟f, hℬ hun⟩

/-- Menger-type selection principle $\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
def HasCSFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ 𝒰f : ℕ → Set (Set X), (∀ n, 𝒰f n ⊆ 𝒰 n ∧ (𝒰f n).Finite) ∧
      (⋃ n, ⋃ U ∈ 𝒰f n, csFinUnionFamily (𝒰 n) U) ∈ ℬ
theorem hasCSFinSelection_def (𝒜 ℬ : Set (Set (Set X))) : HasCSFinSelection 𝒜 ℬ =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ 𝒰f : ℕ → Set (Set X), (∀ n, 𝒰f n ⊆ 𝒰 n ∧ (𝒰f n).Finite) ∧
        (⋃ n, ⋃ U ∈ 𝒰f n, csFinUnionFamily (𝒰 n) U) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasCSFinSelection_iff : HasCSFinSelection 𝒜 ℬ ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ 𝒰f : ℕ → Set (Set X), (∀ n, 𝒰f n ⊆ 𝒰 n ∧ (𝒰f n).Finite) ∧
        (⋃ n, ⋃ U ∈ 𝒰f n, csFinUnionFamily (𝒰 n) U) ∈ ℬ := by rfl
/-- `HasCSFinSelection` is contravariant in the first collection and covariant in the second. -/
theorem HasCSFinSelection.mono (h : HasCSFinSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasCSFinSelection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨𝒰f, h𝒰f, hun⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨𝒰f, h𝒰f, hℬ hun⟩

/-- Strong Menger-type selection principle
$\mathbf{SDS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
def HasSDSFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
    ∃ Df : ℕ → Set X, (∀ n, (Df n).Finite) ∧
      (⋃ n, ⋃ x ∈ Df n, sdsFinInterFamily (𝒟 n) x) ∈ ℬ
theorem hasSDSFinSelection_def (𝒜 ℬ : Set (Set (Set X))) : HasSDSFinSelection 𝒜 ℬ =
    (∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ Df : ℕ → Set X, (∀ n, (Df n).Finite) ∧
        (⋃ n, ⋃ x ∈ Df n, sdsFinInterFamily (𝒟 n) x) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasSDSFinSelection_iff : HasSDSFinSelection 𝒜 ℬ ↔
    ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
      ∃ Df : ℕ → Set X, (∀ n, (Df n).Finite) ∧
        (⋃ n, ⋃ x ∈ Df n, sdsFinInterFamily (𝒟 n) x) ∈ ℬ := by rfl
/-- `HasSDSFinSelection` is contravariant in the first collection and covariant in the second. -/
theorem HasSDSFinSelection.mono (h : HasSDSFinSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasSDSFinSelection 𝒜' ℬ' :=
  fun 𝒟 h𝒟 ↦ let ⟨Df, hDf, hun⟩ := h 𝒟 fun n ↦ h𝒜 (h𝒟 n); ⟨Df, hDf, hℬ hun⟩

/-- Strong Menger-type selection principle
$\mathbf{SCS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
def HasSCSFinSelection (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
    ∃ Uf : ℕ → Set X, (∀ n, (Uf n).Finite) ∧
      (⋃ n, ⋃ x ∈ Uf n, scsFinUnionFamily (𝒰 n) x) ∈ ℬ
theorem hasSCSFinSelection_def (𝒜 ℬ : Set (Set (Set X))) : HasSCSFinSelection 𝒜 ℬ =
    (∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ Uf : ℕ → Set X, (∀ n, (Uf n).Finite) ∧
        (⋃ n, ⋃ x ∈ Uf n, scsFinUnionFamily (𝒰 n) x) ∈ ℬ) := by rfl
@[simp, grind =] theorem hasSCSFinSelection_iff : HasSCSFinSelection 𝒜 ℬ ↔
    ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
      ∃ Uf : ℕ → Set X, (∀ n, (Uf n).Finite) ∧
        (⋃ n, ⋃ x ∈ Uf n, scsFinUnionFamily (𝒰 n) x) ∈ ℬ := by rfl
/-- `HasSCSFinSelection` is contravariant in the first collection and covariant in the second. -/
theorem HasSCSFinSelection.mono (h : HasSCSFinSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasSCSFinSelection 𝒜' ℬ' :=
  fun 𝒰 h𝒰 ↦ let ⟨Uf, hUf, hun⟩ := h 𝒰 fun n ↦ h𝒜 (h𝒰 n); ⟨Uf, hUf, hℬ hun⟩

/-- $\mathbf{DS}_1(\mathscr{A}, \mathscr{B})$ implies
$\mathbf{DS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
theorem HasDS1Selection.hasDSFinSelection (h : HasDS1Selection 𝒜 ℬ) : HasDSFinSelection 𝒜 ℬ :=
  fun 𝒟 h𝒟 ↦ let ⟨D, hD, hun⟩ := h 𝒟 h𝒟
    ⟨fun n ↦ {D n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hD n), Set.finite_singleton _⟩,
      by simpa only [Set.biUnion_singleton] using hun⟩

/-- $\mathbf{CS}_1(\mathscr{A}, \mathscr{B})$ implies
$\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
theorem HasCS1Selection.hasCSFinSelection (h : HasCS1Selection 𝒜 ℬ) : HasCSFinSelection 𝒜 ℬ :=
  fun 𝒰 h𝒰 ↦ let ⟨U, hU, hun⟩ := h 𝒰 h𝒰
    ⟨fun n ↦ {U n}, fun n ↦ ⟨Set.singleton_subset_iff.mpr (hU n), Set.finite_singleton _⟩,
      by simpa only [Set.biUnion_singleton] using hun⟩

/-- $\mathbf{SDS}_1(\mathscr{A}, \mathscr{B})$ implies
$\mathbf{SDS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
theorem HasSDS1Selection.hasSDSFinSelection (h : HasSDS1Selection 𝒜 ℬ) : HasSDSFinSelection 𝒜 ℬ :=
  fun 𝒟 h𝒟 ↦ let ⟨x, hun⟩ := h 𝒟 h𝒟
    ⟨fun n ↦ {x n}, fun _ ↦ Set.finite_singleton _,
      by simpa only [Set.biUnion_singleton] using hun⟩

/-- $\mathbf{SCS}_1(\mathscr{A}, \mathscr{B})$ implies
$\mathbf{SCS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$. -/
theorem HasSCS1Selection.hasSCSFinSelection (h : HasSCS1Selection 𝒜 ℬ) : HasSCSFinSelection 𝒜 ℬ :=
  fun 𝒰 h𝒰 ↦ let ⟨x, hun⟩ := h 𝒰 h𝒰
    ⟨fun n ↦ {x n}, fun _ ↦ Set.finite_singleton _,
      by simpa only [Set.biUnion_singleton] using hun⟩

private lemma exists_subset_finite_biUnion_mem_iff_exists_fin {α β : Type*}
    (S : ℕ → Set α) (F : ℕ → α → Set β) (𝒞 : Set (Set β)) :
    (∃ Sf : ℕ → Set α, (∀ n, Sf n ⊆ S n ∧ (Sf n).Finite) ∧
        (⋃ n, ⋃ a ∈ Sf n, F n a) ∈ 𝒞) ↔
      ∃ (k : ℕ → ℕ) (a : ∀ n, Fin (k n) → α),
        (∀ n i, a n i ∈ S n) ∧ (⋃ (n : ℕ) (i : Fin (k n)), F n (a n i)) ∈ 𝒞 := by
  constructor
  · rintro ⟨Sf, hSf, hmem⟩
    have hparam : ∀ n, ∃ (k : ℕ) (f : Fin k → α), Set.range f = Sf n := fun n ↦
      let ⟨k, f, _, hf⟩ := (hSf n).2.fin_param; ⟨k, f, hf⟩
    choose k a ha using hparam
    refine ⟨k, a, fun n i ↦ (hSf n).1 (ha n ▸ Set.mem_range_self i), ?_⟩
    simpa only [← ha, Set.biUnion_range] using hmem
  · rintro ⟨k, a, ha, hmem⟩
    refine ⟨fun n ↦ Set.range (a n),
      fun n ↦ ⟨Set.range_subset_iff.mpr (ha n), Set.finite_range (a n)⟩, ?_⟩
    simpa only [Set.biUnion_range] using hmem

/-- Characterization of $\mathbf{DS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ by explicitly
indexed finite subfamilies $\{D_n^1, \dots, D_n^{k_n}\} \subseteq \mathcal{D}_n$. -/
theorem hasDSFinSelection_iff_exists_fin :
    HasDSFinSelection 𝒜 ℬ ↔
      ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
        ∃ (k : ℕ → ℕ) (D : ∀ n, Fin (k n) → Set X),
          (∀ n i, D n i ∈ 𝒟 n) ∧
            (⋃ (n : ℕ) (i : Fin (k n)), dsFinInterFamily (𝒟 n) (D n i)) ∈ ℬ :=
  forall₂_congr fun 𝒟 _ ↦
    exists_subset_finite_biUnion_mem_iff_exists_fin 𝒟 (fun n D ↦ dsFinInterFamily (𝒟 n) D) ℬ

/-- Characterization of $\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ by explicitly
indexed finite subfamilies $\{U_n^1, \dots, U_n^{k_n}\} \subseteq \mathcal{U}_n$. -/
theorem hasCSFinSelection_iff_exists_fin :
    HasCSFinSelection 𝒜 ℬ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
        ∃ (k : ℕ → ℕ) (U : ∀ n, Fin (k n) → Set X),
          (∀ n i, U n i ∈ 𝒰 n) ∧
            (⋃ (n : ℕ) (i : Fin (k n)), csFinUnionFamily (𝒰 n) (U n i)) ∈ ℬ :=
  forall₂_congr fun 𝒰 _ ↦
    exists_subset_finite_biUnion_mem_iff_exists_fin 𝒰 (fun n U ↦ csFinUnionFamily (𝒰 n) U) ℬ

/-- Characterization of $\mathbf{SDS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ by explicitly
indexed finite subsets $\{x_n^1, \dots, x_n^{k_n}\} \subseteq X$. -/
theorem hasSDSFinSelection_iff_exists_fin :
    HasSDSFinSelection 𝒜 ℬ ↔
      ∀ 𝒟 : ℕ → Set (Set X), (∀ n, 𝒟 n ∈ 𝒜) →
        ∃ (k : ℕ → ℕ) (x : ∀ n, Fin (k n) → X),
          (⋃ (n : ℕ) (i : Fin (k n)), sdsFinInterFamily (𝒟 n) (x n i)) ∈ ℬ := by
  refine forall₂_congr fun 𝒟 _ ↦ ?_
  simpa only [Set.subset_univ, true_and, Set.mem_univ, implies_true] using
    exists_subset_finite_biUnion_mem_iff_exists_fin (fun _ ↦ Set.univ)
      (fun n x ↦ sdsFinInterFamily (𝒟 n) x) ℬ

/-- Characterization of $\mathbf{SCS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ by explicitly
indexed finite subsets $\{x_n^1, \dots, x_n^{k_n}\} \subseteq X$. -/
theorem hasSCSFinSelection_iff_exists_fin :
    HasSCSFinSelection 𝒜 ℬ ↔
      ∀ 𝒰 : ℕ → Set (Set X), (∀ n, 𝒰 n ∈ 𝒜) →
        ∃ (k : ℕ → ℕ) (x : ∀ n, Fin (k n) → X),
          (⋃ (n : ℕ) (i : Fin (k n)), scsFinUnionFamily (𝒰 n) (x n i)) ∈ ℬ := by
  refine forall₂_congr fun 𝒰 _ ↦ ?_
  simpa only [Set.subset_univ, true_and, Set.mem_univ, implies_true] using
    exists_subset_finite_biUnion_mem_iff_exists_fin (fun _ ↦ Set.univ)
      (fun n x ↦ scsFinUnionFamily (𝒰 n) x) ℬ

end CRTSelectionPrinciples

end Papers.arxiv_2109_11588
