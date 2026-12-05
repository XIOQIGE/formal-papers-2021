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

public import PaperLib.Topology.SelectionPrinciples.BCKMPlank
public import PaperLib.Topology.SelectionPrinciples.StarSelection
public import Papers.arxiv_2109_11588.Defs

import Mathlib.Data.Set.Finite.Lattice

/-!
# Open-Cover Equivalences and General Non-Implications for CRT Selection Principles

Section 2 of Casas-de la Rosa (`arXiv:2109.11588v1`) resolves the open questions of Cruz-Castillo,
Ramírez-Páramo, and Tenorio comparing the selection principles $\mathbf{CS}_1$ and
$\mathbf{CS}_{\mathrm{fin}}$ with Kočinac's star and strongly star selection principles
$\mathbf{S}^*_1$, $\mathbf{SS}^*_1$, $\mathbf{S}^*_{\mathrm{fin}}$, and
$\mathbf{SS}^*_{\mathrm{fin}}$.

On the collection $\mathscr{O} = \mathcal{O}_{\mathrm{all}}(X)$ of open covers of any topological
space $X$, the union identity $\bigcup \mathcal{V}_n = \mathrm{St}(U_n, \mathcal{U}_n)$ yields the
exact equivalences $\mathbf{CS}_1(\mathscr{O}, \mathscr{O}) \leftrightarrow
\mathbf{S}^*_1(\mathscr{O}, \mathscr{O})$ (the star-Rothberger property) and
$\mathbf{CS}_{\mathrm{fin}}(\mathscr{O}, \mathscr{O}) \leftrightarrow
\mathbf{S}^*_{\mathrm{fin}}(\mathscr{O}, \mathscr{O})$ (the star-Menger property). Combined with
the Bonanzinga--Cammaroto--Kočinac--Matveev (BCKM) deleted Tychonoff plank, this refutes
$\mathbf{CS}_1(\mathscr{O}, \mathscr{O}) \Rightarrow \mathbf{SS}^*_1(\mathscr{O}, \mathscr{O})$ and
$\mathbf{CS}_{\mathrm{fin}}(\mathscr{O}, \mathscr{O}) \Rightarrow
\mathbf{SS}^*_{\mathrm{fin}}(\mathscr{O}, \mathscr{O})$.

For arbitrary set-family collections $(\mathscr{A}, \mathscr{B})$, even the implications to
$\mathbf{S}^*_1(\mathscr{A}, \mathscr{B})$ and $\mathbf{S}^*_{\mathrm{fin}}(\mathscr{A},
\mathscr{B})$ fail on $X = \mathbb{N}$, witnessed using the family of initial segments
$\{\{0, \dots, k\} : k \in \mathbb{N}\}$ inside
`Papers.arxiv_2109_11588.finWithNonemptyCollection`.

## Main declarations

- `Papers.arxiv_2109_11588.sUnion_csFinUnionFamily_eq_setStar`,
  `Papers.arxiv_2109_11588.sUnion_scsFinUnionFamily_eq_ptStar`,
  `Papers.arxiv_2109_11588.isOpen_of_mem_csFinUnionFamily`: star-union bridge identities and
  openness of `csFinUnionFamily` members.
- `Papers.arxiv_2109_11588.hasStarSingleSelection_openCovers_of_hasCS1Selection`,
  `Papers.arxiv_2109_11588.hasCS1Selection_openCovers_of_hasStarSingleSelection`,
  `Papers.arxiv_2109_11588.hasCS1Selection_openCovers_iff_hasStarSingleSelection`,
  `Papers.arxiv_2109_11588.isStarRothbergerSpace_iff_hasCS1Selection_openCovers`: equivalence of
  $\mathbf{CS}_1(\mathscr{O}, \mathscr{O})$ with $\mathbf{S}^*_1(\mathscr{O}, \mathscr{O})$ and
  the star-Rothberger property.
- `Papers.arxiv_2109_11588.hasCS1Selection_and_not_hasStronglyStarSingleSelection_bckmPlank`,
  `Papers.arxiv_2109_11588.exists_t35Space_hasCS1Selection_openCovers_not_hasStronglyStarSingle`:
  Tychonoff counterexample to $\mathbf{CS}_1(\mathscr{O}, \mathscr{O}) \Rightarrow
  \mathbf{SS}^*_1(\mathscr{O}, \mathscr{O})$.
- `Papers.arxiv_2109_11588.finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.natInitialSegments`,
  `Papers.arxiv_2109_11588.hasCS1Selection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.not_hasStarSingleSelection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.not_hasStronglyStarSingleSelection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.exists_hasCS1Selection_not_hasStronglyStarSingle_not_hasStarSingle`:
  general counterexample to $\mathbf{CS}_1(\mathscr{A}, \mathscr{B}) \Rightarrow
  \mathbf{SS}^*_1(\mathscr{A}, \mathscr{B}) \lor \mathbf{S}^*_1(\mathscr{A}, \mathscr{B})$.
- `Papers.arxiv_2109_11588.hasStarFinSelection_openCovers_of_hasCSFinSelection`,
  `Papers.arxiv_2109_11588.hasCSFinSelection_openCovers_of_hasStarFinSelection`,
  `Papers.arxiv_2109_11588.hasCSFinSelection_openCovers_iff_hasStarFinSelection`,
  `Papers.arxiv_2109_11588.isStarMengerSpace_iff_hasCSFinSelection_openCovers`: equivalence of
  $\mathbf{CS}_{\mathrm{fin}}(\mathscr{O}, \mathscr{O})$ with
  $\mathbf{S}^*_{\mathrm{fin}}(\mathscr{O}, \mathscr{O})$ and the star-Menger property.
- `Papers.arxiv_2109_11588.hasCSFinSelection_and_not_hasStronglyStarFinSelection_bckmPlank`,
  `Papers.arxiv_2109_11588.exists_t35Space_hasCSFinSelection_openCovers_not_hasStronglyStarFin`:
  Tychonoff counterexample to $\mathbf{CS}_{\mathrm{fin}}(\mathscr{O}, \mathscr{O}) \Rightarrow
  \mathbf{SS}^*_{\mathrm{fin}}(\mathscr{O}, \mathscr{O})$.
- `Papers.arxiv_2109_11588.hasCSFinSelection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.not_hasStarFinSelection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.not_hasStronglyStarFinSelection_finWithNonemptyCollection`,
  `Papers.arxiv_2109_11588.exists_hasCSFinSelection_not_hasStronglyStarFin_not_hasStarFin`:
  general counterexample to $\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B}) \Rightarrow
  \mathbf{SS}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{B}) \lor
  \mathbf{S}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$.
- `Papers.arxiv_2109_11588.nonemptyFinPowersetCollection`,
  `Papers.arxiv_2109_11588.not_hasCS1Selection_nonemptyFinPowersetCollection`,
  `Papers.arxiv_2109_11588.not_hasCS1Selection_nonempty_nonemptyFinPowersetCollection`,
  `Papers.arxiv_2109_11588.not_mem_nonemptyFinPowersetCollection_iUnion_csFinUnionFamily`,
  `Papers.arxiv_2109_11588.hasStarFinSelection_nonemptyFinPowersetCollection`: formal refutations
  of the literal collection $\mathcal{P}([\omega]^{<\omega} \setminus \{\emptyset\})$ in the
  proof steps of `` and ``.

## Source correspondence

- `main.tex` (Section 2):
  - ``: `hasStarSingleSelection_openCovers_of_hasCS1Selection`.
  - ``: `sUnion_csFinUnionFamily_eq_setStar`,
    `isOpen_of_mem_csFinUnionFamily`, `hasCS1Selection_openCovers_of_hasStarSingleSelection`.
  - ``, ``:
    `hasCS1Selection_openCovers_iff_hasStarSingleSelection`,
    `isStarRothbergerSpace_iff_hasCS1Selection_openCovers`.
  - ``, ``:
    `hasCS1Selection_and_not_hasStronglyStarSingleSelection_bckmPlank`,
    `exists_t35Space_hasCS1Selection_openCovers_not_hasStronglyStarSingle`.
  - ``, ``: `finWithNonemptyCollection`,
    `natInitialSegments`, `setStar_natInitialSegments_eq_univ`,
    `ptStar_natInitialSegments_eq_univ`, `hasCS1Selection_finWithNonemptyCollection`,
    `not_hasStarSingleSelection_finWithNonemptyCollection`,
    `not_hasStronglyStarSingleSelection_finWithNonemptyCollection`,
    `exists_hasCS1Selection_not_hasStronglyStarSingle_not_hasStarSingle`.
  - ``: `hasStarFinSelection_openCovers_of_hasCSFinSelection`.
  - ``: `hasCSFinSelection_openCovers_of_hasStarFinSelection`.
  - ``, ``:
    `hasCSFinSelection_openCovers_iff_hasStarFinSelection`,
    `isStarMengerSpace_iff_hasCSFinSelection_openCovers`.
  - ``:
    `hasCSFinSelection_and_not_hasStronglyStarFinSelection_bckmPlank`,
    `exists_t35Space_hasCSFinSelection_openCovers_not_hasStronglyStarFin`.
  - ``, ``:
    `hasCSFinSelection_finWithNonemptyCollection`,
    `not_hasStarFinSelection_finWithNonemptyCollection`,
    `not_hasStronglyStarFinSelection_finWithNonemptyCollection`,
    `exists_hasCSFinSelection_not_hasStronglyStarFin_not_hasStarFin`.

## Formalization Notes

In the proofs of `` (`main.tex` line 223) and
`` (`main.tex` lines 310–311), the literal witness collection
$\mathscr{A} = \mathscr{B} = \mathcal{P}([\omega]^{<\omega} \setminus \{\emptyset\})$
(`Papers.arxiv_2109_11588.nonemptyFinPowersetCollection`) overlooks both the empty family
$\emptyset \in \mathscr{A}$ and the empty finite subcollection $\mathcal{V} = \emptyset \in
[\mathcal{U}_n]^{<\omega}$:
1. $\mathbf{CS}_1(\mathscr{A}, \mathscr{A})$ fails on `nonemptyFinPowersetCollection`
   (`Papers.arxiv_2109_11588.not_hasCS1Selection_nonemptyFinPowersetCollection`), and still fails
   on $(\mathscr{A} \setminus \{\emptyset\}, \mathscr{A})$ because $\emptyset = \bigcup \emptyset
   \in \mathrm{csFinUnionFamily}(\mathcal{U}_0, U_0)$
   (`Papers.arxiv_2109_11588.not_hasCS1Selection_nonempty_nonemptyFinPowersetCollection`).
2. The universal membership assertion in `main.tex` line 311 fails whenever $\mathcal{U}^f_0 \neq
   \emptyset$
   (`Papers.arxiv_2109_11588.not_mem_nonemptyFinPowersetCollection_iUnion_csFinUnionFamily`),
   while $\mathbf{S}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{A})$ actually holds for
   `nonemptyFinPowersetCollection` via $\mathcal{V}_n = \emptyset$
   (`Papers.arxiv_2109_11588.hasStarFinSelection_nonemptyFinPowersetCollection`).
The existential statements of `` and `` hold
unchanged via `Papers.arxiv_2109_11588.finWithNonemptyCollection`; see
`README.md#formalization-notes`.
-/

public section

universe u

namespace Papers.arxiv_2109_11588

open Topology

/-! ### Star-union bridge lemmas -/

section StarUnionBridge

/-- The union of the auxiliary finite-union family `csFinUnionFamily 𝒰 U` equals the set star
`setStar U 𝒰`. -/
theorem sUnion_csFinUnionFamily_eq_setStar {X : Type*} (𝒰 : Set (Set X)) (U : Set X) :
    ⋃₀ (csFinUnionFamily 𝒰 U) = setStar U 𝒰 := by
  rw [sUnion_csFinUnionFamily, setStar_def]
  congr 1
  ext V
  simp only [Set.mem_ofPred_eq, Set.inter_comm]

/-- The union of the auxiliary point-centered finite-union family `scsFinUnionFamily 𝒰 x` equals
the point star `ptStar x 𝒰`. -/
theorem sUnion_scsFinUnionFamily_eq_ptStar {X : Type*} (𝒰 : Set (Set X)) (x : X) :
    ⋃₀ (scsFinUnionFamily 𝒰 x) = ptStar x 𝒰 := by
  ext y
  rw [sUnion_scsFinUnionFamily, Set.mem_sUnion, mem_ptStar_iff]
  simp only [Set.mem_ofPred_eq, and_assoc]

/-- Every member of `csFinUnionFamily 𝒰 U₀` formed from open sets in `𝒰` is open. -/
theorem isOpen_of_mem_csFinUnionFamily {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : ∀ U ∈ 𝒰, IsOpen U) {U₀ W : Set X} (hW : W ∈ csFinUnionFamily 𝒰 U₀) : IsOpen W := by
  obtain ⟨𝒱, h𝒱, _, _, rfl⟩ := mem_csFinUnionFamily_iff.mp hW
  exact isOpen_sUnion fun V hV ↦ h𝒰 V (h𝒱 hV)

private lemma sUnion_iUnion_csFinUnionFamily_eq_sUnion_range_setStar {X : Type*}
    (𝒰 : ℕ → Set (Set X)) (U : ℕ → Set X) :
    ⋃₀ (⋃ n, csFinUnionFamily (𝒰 n) (U n)) = ⋃₀ (Set.range fun n ↦ setStar (U n) (𝒰 n)) := by
  rw [Set.sUnion_iUnion, Set.sUnion_range]
  exact Set.iUnion_congr fun n ↦ sUnion_csFinUnionFamily_eq_setStar (𝒰 n) (U n)

private lemma sUnion_biUnion_csFinUnionFamily_eq_sUnion_image_setStar {X : Type*}
    (𝒰 𝒱 : ℕ → Set (Set X)) :
    ⋃₀ (⋃ n, ⋃ U ∈ 𝒱 n, csFinUnionFamily (𝒰 n) U) =
      ⋃₀ (⋃ n, (fun V ↦ setStar V (𝒰 n)) '' 𝒱 n) := by
  simp only [Set.sUnion_iUnion, Set.sUnion_image, sUnion_csFinUnionFamily_eq_setStar]

end StarUnionBridge

/-! ### Rothberger-type open-cover equivalence and general non-implications -/

section RothbergerCase

/-- If a topological space $X$ satisfies $\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$, then it satisfies $\mathrm{S}^*_1(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasStarSingleSelection_openCovers_of_hasCS1Selection {X : Type*} [TopologicalSpace X]
    (h : HasCS1Selection (openCovers X) (openCovers X)) :
    HasStarSingleSelection (openCovers X) (openCovers X) := by
  rw [hasCS1Selection_iff] at h
  rw [hasStarSingleSelection_iff]
  intro 𝒰 h𝒰
  obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰
  refine ⟨U, hU, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · rw [← sUnion_iUnion_csFinUnionFamily_eq_sUnion_range_setStar]
    exact (mem_openCovers_iff.mp hcov).2

/-- If a topological space $X$ satisfies $\mathrm{S}^*_1(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$, then it satisfies $\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasCS1Selection_openCovers_of_hasStarSingleSelection {X : Type*} [TopologicalSpace X]
    (h : HasStarSingleSelection (openCovers X) (openCovers X)) :
    HasCS1Selection (openCovers X) (openCovers X) := by
  rw [hasStarSingleSelection_iff] at h
  rw [hasCS1Selection_iff]
  intro 𝒰 h𝒰
  obtain ⟨U, hU, hcov⟩ := h 𝒰 h𝒰
  refine ⟨U, hU, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · intro W hW
    obtain ⟨n, hWn⟩ := Set.mem_iUnion.mp hW
    exact isOpen_of_mem_csFinUnionFamily (mem_openCovers_iff.mp (h𝒰 n)).1 hWn
  · rw [sUnion_iUnion_csFinUnionFamily_eq_sUnion_range_setStar]
    exact (mem_openCovers_iff.mp hcov).2

/-- On the collection of open covers of a topological space $X$, the selection principles
$\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ and
$\mathrm{S}^*_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ are equivalent. -/
theorem hasCS1Selection_openCovers_iff_hasStarSingleSelection {X : Type*} [TopologicalSpace X] :
    HasCS1Selection (openCovers X) (openCovers X) ↔
      HasStarSingleSelection (openCovers X) (openCovers X) :=
  ⟨hasStarSingleSelection_openCovers_of_hasCS1Selection,
    hasCS1Selection_openCovers_of_hasStarSingleSelection⟩

/-- A topological space $X$ is star-Rothberger if and only if it satisfies
$\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem isStarRothbergerSpace_iff_hasCS1Selection_openCovers {X : Type*} [TopologicalSpace X] :
    IsStarRothbergerSpace X ↔ HasCS1Selection (openCovers X) (openCovers X) :=
  isStarRothbergerSpace_iff.trans hasCS1Selection_openCovers_iff_hasStarSingleSelection.symm

/-- Over any uncountable discrete space $D$, the Bonanzinga--Cammaroto--Kočinac--Matveev plank
`BCKMPlank D` satisfies $\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}, \mathcal{O}_{\mathrm{all}})$
but fails $\mathrm{SS}^*_1(\mathcal{O}_{\mathrm{all}}, \mathcal{O}_{\mathrm{all}})$. -/
theorem hasCS1Selection_and_not_hasStronglyStarSingleSelection_bckmPlank {D : Type u}
    [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    HasCS1Selection (openCovers (BCKMPlank D)) (openCovers (BCKMPlank D)) ∧
      ¬ HasStronglyStarSingleSelection (openCovers (BCKMPlank D)) (openCovers (BCKMPlank D)) :=
  ⟨isStarRothbergerSpace_iff_hasCS1Selection_openCovers.mp isStarRothbergerSpace_bckmPlank,
    fun h ↦ not_isStronglyStarRothbergerSpace_bckmPlank (isStronglyStarRothbergerSpace_iff.mpr h)⟩

/-- In every universe $u$, there exists a Tychonoff ($T_{3.5}$) space $X : \mathrm{Type}\ u$
satisfying $\mathbf{CS}_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ that does
not satisfy $\mathrm{SS}^*_1(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem exists_t35Space_hasCS1Selection_openCovers_not_hasStronglyStarSingle :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      T35Space X ∧ HasCS1Selection (openCovers X) (openCovers X) ∧
        ¬ HasStronglyStarSingleSelection (openCovers X) (openCovers X) := by
  obtain ⟨X, topX, hT35, hSR, _, _, hnSSR⟩ :=
    exists_t35Space_isStarRothbergerSpace_not_isStronglyStarMengerSpace.{u}
  let _ : TopologicalSpace X := topX
  exact ⟨X, topX, hT35, isStarRothbergerSpace_iff_hasCS1Selection_openCovers.mp hSR,
    fun h ↦ hnSSR (isStronglyStarRothbergerSpace_iff.mpr h)⟩

/-- Collection of families of finite subsets of $\mathbb{N}$ containing at least one nonempty set:
$\{\mathcal{W} \subseteq [\mathbb{N}]^{<\omega} : \exists S \in \mathcal{W},\; S \neq \emptyset\}$.
-/
def finWithNonemptyCollection : Set (Set (Set ℕ)) :=
  {𝒲 | (∀ S ∈ 𝒲, S.Finite) ∧ ∃ S ∈ 𝒲, S.Nonempty}

theorem finWithNonemptyCollection_def :
    finWithNonemptyCollection = {𝒲 | (∀ S ∈ 𝒲, S.Finite) ∧ ∃ S ∈ 𝒲, S.Nonempty} := by rfl

@[simp, grind =] theorem mem_finWithNonemptyCollection_iff {𝒲 : Set (Set ℕ)} :
    𝒲 ∈ finWithNonemptyCollection ↔ (∀ S ∈ 𝒲, S.Finite) ∧ ∃ S ∈ 𝒲, S.Nonempty := by rfl

/-- The family $\{\{0, \dots, k\} : k \in \mathbb{N}\}$ of initial segments of $\mathbb{N}$. -/
def natInitialSegments : Set (Set ℕ) := Set.range (fun k : ℕ ↦ {m : ℕ | m ≤ k})

theorem natInitialSegments_def :
    natInitialSegments = Set.range (fun k : ℕ ↦ {m : ℕ | m ≤ k}) := by rfl

@[simp, grind =] theorem mem_natInitialSegments_iff {U : Set ℕ} :
    U ∈ natInitialSegments ↔ ∃ k : ℕ, {m : ℕ | m ≤ k} = U := by
  rw [natInitialSegments_def, Set.mem_range]

/-- Every initial segment in `natInitialSegments` is nonempty (containing $0$). -/
theorem nonempty_of_mem_natInitialSegments {U : Set ℕ} (hU : U ∈ natInitialSegments) :
    U.Nonempty := by
  obtain ⟨k, rfl⟩ := mem_natInitialSegments_iff.mp hU
  exact ⟨0, Nat.zero_le k⟩

/-- The family `natInitialSegments` of initial segments of $\mathbb{N}$ belongs to
`finWithNonemptyCollection`. -/
theorem natInitialSegments_mem_finWithNonemptyCollection :
    natInitialSegments ∈ finWithNonemptyCollection := by
  rw [mem_finWithNonemptyCollection_iff]
  have h0_mem : {m : ℕ | m ≤ 0} ∈ natInitialSegments := mem_natInitialSegments_iff.mpr ⟨0, rfl⟩
  refine ⟨?_, ⟨{m : ℕ | m ≤ 0}, h0_mem, nonempty_of_mem_natInitialSegments h0_mem⟩⟩
  intro S hS
  obtain ⟨k, rfl⟩ := mem_natInitialSegments_iff.mp hS
  exact Set.finite_le_nat k

/-- The star of any nonempty subset $A \subseteq \mathbb{N}$ with respect to `natInitialSegments`
equals $\mathbb{N}$. -/
theorem setStar_natInitialSegments_eq_univ {A : Set ℕ} (hA : A.Nonempty) :
    setStar A natInitialSegments = Set.univ := by
  obtain ⟨a, ha⟩ := hA
  refine Set.eq_univ_iff_forall.mpr fun y ↦ mem_setStar_iff.mpr ?_
  exact ⟨{m : ℕ | m ≤ max a y}, mem_natInitialSegments_iff.mpr ⟨max a y, rfl⟩,
    ⟨a, le_max_left a y, ha⟩, le_max_right a y⟩

/-- The point star of every $x \in \mathbb{N}$ with respect to `natInitialSegments` equals
$\mathbb{N}$. -/
theorem ptStar_natInitialSegments_eq_univ (x : ℕ) :
    ptStar x natInitialSegments = Set.univ := by
  rw [ptStar_def]
  exact setStar_natInitialSegments_eq_univ (Set.singleton_nonempty x)

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ satisfies
$\mathbf{CS}_1(\mathscr{A}, \mathscr{A})$. -/
theorem hasCS1Selection_finWithNonemptyCollection :
    HasCS1Selection finWithNonemptyCollection finWithNonemptyCollection := by
  rw [hasCS1Selection_iff]
  intro 𝒰 h𝒰
  choose U hU_mem hU_ne using fun n ↦ (mem_finWithNonemptyCollection_iff.mp (h𝒰 n)).2
  refine ⟨U, hU_mem, mem_finWithNonemptyCollection_iff.mpr ⟨?_, ?_⟩⟩
  · intro S hS
    obtain ⟨n, hSn⟩ := Set.mem_iUnion.mp hS
    obtain ⟨𝒱, h𝒱, hfin, _, rfl⟩ := mem_csFinUnionFamily_iff.mp hSn
    exact hfin.sUnion fun V hV ↦ (mem_finWithNonemptyCollection_iff.mp (h𝒰 n)).1 V (h𝒱 hV)
  · exact ⟨U 0, Set.mem_iUnion.mpr ⟨0, self_mem_csFinUnionFamily (hU_mem 0) (hU_ne 0)⟩, hU_ne 0⟩

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ fails
$\mathrm{S}^*_1(\mathscr{A}, \mathscr{A})$. -/
theorem not_hasStarSingleSelection_finWithNonemptyCollection :
    ¬ HasStarSingleSelection finWithNonemptyCollection finWithNonemptyCollection := by
  intro h
  obtain ⟨U, hU, hr⟩ :=
    hasStarSingleSelection_iff.mp h (fun _ ↦ natInitialSegments)
      (fun _ ↦ natInitialSegments_mem_finWithNonemptyCollection)
  have hstar : setStar (U 0) natInitialSegments = Set.univ :=
    setStar_natInitialSegments_eq_univ (nonempty_of_mem_natInitialSegments (hU 0))
  have hfin : (Set.univ : Set ℕ).Finite :=
    (mem_finWithNonemptyCollection_iff.mp hr).1 Set.univ ⟨0, hstar⟩
  exact Set.infinite_univ hfin

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ fails
$\mathrm{SS}^*_1(\mathscr{A}, \mathscr{A})$. -/
theorem not_hasStronglyStarSingleSelection_finWithNonemptyCollection :
    ¬ HasStronglyStarSingleSelection finWithNonemptyCollection finWithNonemptyCollection := by
  intro h
  obtain ⟨x, hr⟩ :=
    hasStronglyStarSingleSelection_iff_exists_seq.mp h (fun _ ↦ natInitialSegments)
      (fun _ ↦ natInitialSegments_mem_finWithNonemptyCollection)
  have hfin : (Set.univ : Set ℕ).Finite :=
    (mem_finWithNonemptyCollection_iff.mp hr).1 Set.univ
      ⟨0, ptStar_natInitialSegments_eq_univ (x 0)⟩
  exact Set.infinite_univ hfin

/-- There exist a set $X$ and collections $\mathscr{A}, \mathscr{B}$ of families of subsets of $X$
such that $\mathbf{CS}_1(\mathscr{A}, \mathscr{B})$ holds while neither
$\mathrm{SS}^*_1(\mathscr{A}, \mathscr{B})$ nor $\mathrm{S}^*_1(\mathscr{A}, \mathscr{B})$
holds. -/
theorem exists_hasCS1Selection_not_hasStronglyStarSingle_not_hasStarSingle :
    ∃ (X : Type) (𝒜 ℬ : Set (Set (Set X))),
      HasCS1Selection 𝒜 ℬ ∧ ¬ HasStronglyStarSingleSelection 𝒜 ℬ ∧ ¬ HasStarSingleSelection 𝒜 ℬ :=
  ⟨ℕ, finWithNonemptyCollection, finWithNonemptyCollection,
    hasCS1Selection_finWithNonemptyCollection,
    not_hasStronglyStarSingleSelection_finWithNonemptyCollection,
    not_hasStarSingleSelection_finWithNonemptyCollection⟩

end RothbergerCase

/-! ### Menger-type open-cover equivalence and general non-implications -/

section MengerCase

/-- If a topological space $X$ satisfies $\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$, then it satisfies
$\mathrm{S}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasStarFinSelection_openCovers_of_hasCSFinSelection {X : Type*} [TopologicalSpace X]
    (h : HasCSFinSelection (openCovers X) (openCovers X)) :
    HasStarFinSelection (openCovers X) (openCovers X) := by
  rw [hasCSFinSelection_iff] at h
  rw [hasStarFinSelection_iff]
  intro 𝒰 h𝒰
  obtain ⟨𝒰f, h𝒰f, hcov⟩ := h 𝒰 h𝒰
  refine ⟨𝒰f, h𝒰f, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · intro W hW
    obtain ⟨n, V, _, rfl⟩ := Set.mem_iUnion.mp hW
    exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · rw [← sUnion_biUnion_csFinUnionFamily_eq_sUnion_image_setStar]
    exact (mem_openCovers_iff.mp hcov).2

/-- If a topological space $X$ satisfies
$\mathrm{S}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$, then
it satisfies $\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasCSFinSelection_openCovers_of_hasStarFinSelection {X : Type*} [TopologicalSpace X]
    (h : HasStarFinSelection (openCovers X) (openCovers X)) :
    HasCSFinSelection (openCovers X) (openCovers X) := by
  rw [hasStarFinSelection_iff] at h
  rw [hasCSFinSelection_iff]
  intro 𝒰 h𝒰
  obtain ⟨𝒱, h𝒱, hcov⟩ := h 𝒰 h𝒰
  refine ⟨𝒱, h𝒱, mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · intro W hW
    obtain ⟨n, hWn⟩ := Set.mem_iUnion.mp hW
    obtain ⟨U, _, hWU⟩ := Set.mem_iUnion₂.mp hWn
    exact isOpen_of_mem_csFinUnionFamily (mem_openCovers_iff.mp (h𝒰 n)).1 hWU
  · rw [sUnion_biUnion_csFinUnionFamily_eq_sUnion_image_setStar]
    exact (mem_openCovers_iff.mp hcov).2

/-- On the collection of open covers of a topological space $X$, the selection principles
$\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ and
$\mathrm{S}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$ are
equivalent. -/
theorem hasCSFinSelection_openCovers_iff_hasStarFinSelection {X : Type*} [TopologicalSpace X] :
    HasCSFinSelection (openCovers X) (openCovers X) ↔
      HasStarFinSelection (openCovers X) (openCovers X) :=
  ⟨hasStarFinSelection_openCovers_of_hasCSFinSelection,
    hasCSFinSelection_openCovers_of_hasStarFinSelection⟩

/-- A topological space $X$ is star-Menger if and only if it satisfies
$\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem isStarMengerSpace_iff_hasCSFinSelection_openCovers {X : Type*} [TopologicalSpace X] :
    IsStarMengerSpace X ↔ HasCSFinSelection (openCovers X) (openCovers X) :=
  isStarMengerSpace_iff.trans hasCSFinSelection_openCovers_iff_hasStarFinSelection.symm

/-- Over any uncountable discrete space $D$, the Bonanzinga--Cammaroto--Kočinac--Matveev plank
`BCKMPlank D` satisfies
$\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}, \mathcal{O}_{\mathrm{all}})$ but fails
$\mathrm{SS}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}, \mathcal{O}_{\mathrm{all}})$. -/
theorem hasCSFinSelection_and_not_hasStronglyStarFinSelection_bckmPlank {D : Type u}
    [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    HasCSFinSelection (openCovers (BCKMPlank D)) (openCovers (BCKMPlank D)) ∧
      ¬ HasStronglyStarFinSelection (openCovers (BCKMPlank D)) (openCovers (BCKMPlank D)) :=
  ⟨isStarMengerSpace_iff_hasCSFinSelection_openCovers.mp isStarMengerSpace_bckmPlank,
    fun h ↦ not_isStronglyStarMengerSpace_bckmPlank (isStronglyStarMengerSpace_iff.mpr h)⟩

/-- In every universe $u$, there exists a Tychonoff ($T_{3.5}$) space $X : \mathrm{Type}\ u$
satisfying $\mathbf{CS}_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X),
\mathcal{O}_{\mathrm{all}}(X))$ that does not satisfy
$\mathrm{SS}^*_{\mathrm{fin}}(\mathcal{O}_{\mathrm{all}}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem exists_t35Space_hasCSFinSelection_openCovers_not_hasStronglyStarFin :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      T35Space X ∧ HasCSFinSelection (openCovers X) (openCovers X) ∧
        ¬ HasStronglyStarFinSelection (openCovers X) (openCovers X) := by
  obtain ⟨X, topX, hT35, _, hSM, hnSSM, _⟩ :=
    exists_t35Space_isStarRothbergerSpace_not_isStronglyStarMengerSpace.{u}
  let _ : TopologicalSpace X := topX
  exact ⟨X, topX, hT35, isStarMengerSpace_iff_hasCSFinSelection_openCovers.mp hSM,
    fun h ↦ hnSSM (isStronglyStarMengerSpace_iff.mpr h)⟩

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ satisfies
$\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{A})$. -/
theorem hasCSFinSelection_finWithNonemptyCollection :
    HasCSFinSelection finWithNonemptyCollection finWithNonemptyCollection :=
  hasCS1Selection_finWithNonemptyCollection.hasCSFinSelection

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ fails
$\mathrm{S}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{A})$. -/
theorem not_hasStarFinSelection_finWithNonemptyCollection :
    ¬ HasStarFinSelection finWithNonemptyCollection finWithNonemptyCollection := by
  intro h
  obtain ⟨𝒱, h𝒱, hun⟩ :=
    hasStarFinSelection_iff.mp h (fun _ ↦ natInitialSegments)
      (fun _ ↦ natInitialSegments_mem_finWithNonemptyCollection)
  obtain ⟨hfin_all, S, hS_mem, _⟩ := mem_finWithNonemptyCollection_iff.mp hun
  obtain ⟨n, V, hV_mem, rfl⟩ := Set.mem_iUnion.mp hS_mem
  have hstar : setStar V natInitialSegments = Set.univ :=
    setStar_natInitialSegments_eq_univ (nonempty_of_mem_natInitialSegments ((h𝒱 n).1 hV_mem))
  exact Set.infinite_univ (hstar ▸ hfin_all (setStar V natInitialSegments) hS_mem)

/-- The collection `finWithNonemptyCollection` on $\mathbb{N}$ fails
$\mathrm{SS}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{A})$. -/
theorem not_hasStronglyStarFinSelection_finWithNonemptyCollection :
    ¬ HasStronglyStarFinSelection finWithNonemptyCollection finWithNonemptyCollection := by
  intro h
  rw [hasStronglyStarFinSelection_iff, hasStronglyStarSelection_iff] at h
  obtain ⟨F, _, hr⟩ :=
    h (fun _ ↦ natInitialSegments) (fun _ ↦ natInitialSegments_mem_finWithNonemptyCollection)
  obtain ⟨hfin_all, S, hS_mem, hS_ne⟩ := mem_finWithNonemptyCollection_iff.mp hr
  obtain ⟨n, hn⟩ := hS_mem
  dsimp only at hn
  rw [← hn] at hS_ne
  have hFn_ne : (F n).Nonempty := by
    by_contra hFn_empty
    rw [Set.not_nonempty_iff_eq_empty.mp hFn_empty, setStar_empty] at hS_ne
    exact Set.not_nonempty_empty hS_ne
  have hstar : setStar (F n) natInitialSegments = Set.univ :=
    setStar_natInitialSegments_eq_univ hFn_ne
  exact Set.infinite_univ (hstar ▸ hfin_all (setStar (F n) natInitialSegments) ⟨n, rfl⟩)

/-- There exist a set $X$ and collections $\mathscr{A}, \mathscr{B}$ of families of subsets of $X$
such that $\mathbf{CS}_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ holds while neither
$\mathrm{SS}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ nor
$\mathrm{S}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{B})$ holds. -/
theorem exists_hasCSFinSelection_not_hasStronglyStarFin_not_hasStarFin :
    ∃ (X : Type) (𝒜 ℬ : Set (Set (Set X))),
      HasCSFinSelection 𝒜 ℬ ∧ ¬ HasStronglyStarFinSelection 𝒜 ℬ ∧ ¬ HasStarFinSelection 𝒜 ℬ :=
  ⟨ℕ, finWithNonemptyCollection, finWithNonemptyCollection,
    hasCSFinSelection_finWithNonemptyCollection,
    not_hasStronglyStarFinSelection_finWithNonemptyCollection,
    not_hasStarFinSelection_finWithNonemptyCollection⟩

end MengerCase

/-! ### Empty-family and empty-union counterexamples on $\mathcal{P}([\mathbb{N}]^{<\omega}
\setminus \{\emptyset\})$ -/

section NonemptyFinPowersetCounterexamples

/-- The literal power-set collection $\mathcal{P}([\mathbb{N}]^{<\omega} \setminus \{\emptyset\})$
of all families of nonempty finite subsets of $\mathbb{N}$. -/
def nonemptyFinPowersetCollection : Set (Set (Set ℕ)) :=
  {𝒲 | 𝒲 ⊆ {S : Set ℕ | S.Finite ∧ S.Nonempty}}

theorem nonemptyFinPowersetCollection_def :
    nonemptyFinPowersetCollection = {𝒲 | 𝒲 ⊆ {S : Set ℕ | S.Finite ∧ S.Nonempty}} := by rfl

@[simp, grind =] theorem mem_nonemptyFinPowersetCollection_iff {𝒲 : Set (Set ℕ)} :
    𝒲 ∈ nonemptyFinPowersetCollection ↔ ∀ S ∈ 𝒲, S.Finite ∧ S.Nonempty := by
  rw [nonemptyFinPowersetCollection_def]
  rfl

/-- The literal collection $\mathcal{P}([\mathbb{N}]^{<\omega} \setminus \{\emptyset\})$ fails
$\mathbf{CS}_1(\mathscr{A}, \mathscr{A})$, witnessed by the constant empty-family sequence
$\mathcal{U}_n = \emptyset$. -/
theorem not_hasCS1Selection_nonemptyFinPowersetCollection :
    ¬ HasCS1Selection nonemptyFinPowersetCollection nonemptyFinPowersetCollection := by
  intro h
  obtain ⟨U, hU, _⟩ :=
    hasCS1Selection_iff.mp h (fun _ ↦ ∅)
      (fun _ ↦ mem_nonemptyFinPowersetCollection_iff.mpr fun _ hS ↦ False.elim hS)
  exact hU 0

/-- Even on nonempty families in $\mathcal{P}([\mathbb{N}]^{<\omega} \setminus \{\emptyset\})$,
$\mathbf{CS}_1(\mathscr{A} \setminus \{\emptyset\}, \mathscr{A})$ fails because the empty union
$\emptyset = \bigcup \emptyset$ always belongs to `csFinUnionFamily`. -/
theorem not_hasCS1Selection_nonempty_nonemptyFinPowersetCollection :
    ¬ HasCS1Selection
        (nonemptyFinPowersetCollection \ {∅}) nonemptyFinPowersetCollection := by
  intro h
  have hmem : ({{0}} : Set (Set ℕ)) ∈ nonemptyFinPowersetCollection \ {∅} := by
    refine ⟨mem_nonemptyFinPowersetCollection_iff.mpr ?_, ?_⟩
    · intro S hS
      rw [Set.mem_singleton_iff.mp hS]
      exact ⟨Set.finite_singleton 0, Set.singleton_nonempty 0⟩
    · intro hempty
      have h0 : ({0} : Set ℕ) ∈ (∅ : Set (Set ℕ)) :=
        Set.mem_singleton_iff.mp hempty ▸ Set.mem_singleton {0}
      exact h0
  obtain ⟨U, _, hun⟩ := hasCS1Selection_iff.mp h (fun _ ↦ {{0}}) (fun _ ↦ hmem)
  have hempty_in : (∅ : Set ℕ) ∈ ⋃ n, csFinUnionFamily {{0}} (U n) :=
    Set.mem_iUnion.mpr ⟨0, empty_mem_csFinUnionFamily {{0}} (U 0)⟩
  exact Set.not_nonempty_empty ((mem_nonemptyFinPowersetCollection_iff.mp hun ∅ hempty_in).2)

/-- Whenever $\mathcal{U}^f_0$ is nonempty, the indexed union
$\bigcup_n \bigcup_{U \in \mathcal{U}^f_n} \mathrm{csFinUnionFamily}(\mathcal{U}_n, U)$ contains
$\emptyset = \bigcup \emptyset$ and hence does not belong to
`nonemptyFinPowersetCollection`. -/
theorem not_mem_nonemptyFinPowersetCollection_iUnion_csFinUnionFamily
    {𝒰 𝒰f : ℕ → Set (Set ℕ)} (hne : (𝒰f 0).Nonempty) :
    (⋃ n, ⋃ U ∈ 𝒰f n, csFinUnionFamily (𝒰 n) U) ∉ nonemptyFinPowersetCollection := by
  intro hmem
  obtain ⟨U₀, hU₀⟩ := hne
  have hempty_in : (∅ : Set ℕ) ∈ ⋃ n, ⋃ U ∈ 𝒰f n, csFinUnionFamily (𝒰 n) U :=
    Set.mem_iUnion.mpr ⟨0, Set.mem_biUnion hU₀ (empty_mem_csFinUnionFamily (𝒰 0) U₀)⟩
  exact Set.not_nonempty_empty ((mem_nonemptyFinPowersetCollection_iff.mp hmem ∅ hempty_in).2)

/-- Because $\emptyset \in \mathcal{P}([\mathbb{N}]^{<\omega} \setminus \{\emptyset\})$, the
collection `nonemptyFinPowersetCollection` actually satisfies
$\mathrm{S}^*_{\mathrm{fin}}(\mathscr{A}, \mathscr{A})$ (by choosing $\mathcal{V}_n = \emptyset$
at every stage). -/
theorem hasStarFinSelection_nonemptyFinPowersetCollection :
    HasStarFinSelection nonemptyFinPowersetCollection nonemptyFinPowersetCollection := by
  rw [hasStarFinSelection_iff]
  refine fun _ _ ↦ ⟨fun _ ↦ ∅, fun _ ↦ ⟨Set.empty_subset _, Set.finite_empty⟩, ?_⟩
  rw [Set.iUnion_congr fun _ ↦ Set.image_empty _, Set.iUnion_empty]
  exact mem_nonemptyFinPowersetCollection_iff.mpr fun _ hS ↦ False.elim hS

end NonemptyFinPowersetCounterexamples

end Papers.arxiv_2109_11588
