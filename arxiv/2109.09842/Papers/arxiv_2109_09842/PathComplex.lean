module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Muranov, Anna Szczepkowska, Vladimir
   Vershinin, "Path homology of directed hypergraphs", arXiv:2109.09842,
   https://arxiv.org/abs/2109.09842. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Papers.arxiv_2109_09842.DirectedHypergraph

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# GLMY Path Complexes, Cylinder Construction, and Regular Path Homology

This module formalizes the foundational GLMY path-complex and regular path-homology theory
underlying `arXiv:2109.09842v1` under standard Lean axioms:

1. Elementary `n`-paths, regularity, simplicial face maps `facePath` / `dropFirst` / `dropLast`,
   and the simplicial face identities;
2. Path complexes `PathComplex V`, the category $\mathcal{P}$ (`PathComplexCat`), the cylinder
   path complex `PathComplex.cylinder` ($\Pi^{\uparrow}$), and path-complex homotopy;
3. The regular boundary operator on `RegChain R V n`, the $\Omega_*(\Pi; R)$ chain complex,
   regular path homology `pathHomology R Π n`, functoriality, and finite-dimensional rank-nullity
   and degree-0 connectedness helpers.

## Main declarations

- `Papers.arxiv_2109_09842.ElemPath`, `Papers.arxiv_2109_09842.IsRegularPath`,
  `Papers.arxiv_2109_09842.facePath`, `Papers.arxiv_2109_09842.dropFirst`,
  `Papers.arxiv_2109_09842.dropLast`, `Papers.arxiv_2109_09842.facePath_facePath`
- `Papers.arxiv_2109_09842.PathComplex`, `Papers.arxiv_2109_09842.fullPathComplex`,
  `Papers.arxiv_2109_09842.pathsInSet`, `Papers.arxiv_2109_09842.PathComplex.Hom`,
  `Papers.arxiv_2109_09842.PathComplex.Iso`, `Papers.arxiv_2109_09842.PathComplexCat`,
  `Papers.arxiv_2109_09842.prismPath`, `Papers.arxiv_2109_09842.PathComplex.cylinder`,
  `Papers.arxiv_2109_09842.PathComplex.CylinderHomotopic`,
  `Papers.arxiv_2109_09842.PathComplex.Homotopic`,
  `Papers.arxiv_2109_09842.PathComplex.HomotopyEquiv`
- `Papers.arxiv_2109_09842.AllChain`, `Papers.arxiv_2109_09842.allBoundary`,
  `Papers.arxiv_2109_09842.RegPath`, `Papers.arxiv_2109_09842.RegChain`,
  `Papers.arxiv_2109_09842.regBoundary`, `Papers.arxiv_2109_09842.allowedRegSubmodule`,
  `Papers.arxiv_2109_09842.omegaSubmodule`, `Papers.arxiv_2109_09842.omegaBoundary`,
  `Papers.arxiv_2109_09842.pathHomology`, `Papers.arxiv_2109_09842.pathHomologyMap`,
  `Papers.arxiv_2109_09842.pathHomologyFunctor`,
  `Papers.arxiv_2109_09842.finrank_pathHomology_zero`,
  `Papers.arxiv_2109_09842.finrank_pathHomology_succ`,
  `Papers.arxiv_2109_09842.finrank_pathHomology_zero_eq_one_of_connected`

## Source correspondence

- `arXiv:2109.09842v1` (`main.tex`, Sections 2–3):
  - Cylinder path complex `` (``): `PathComplex`, `PathComplexCat`,
    `prismPath`, `PathComplex.cylinder`, `PathComplex.inlCylinder`, `PathComplex.inrCylinder`,
    `PathComplex.CylinderHomotopic`, `PathComplex.Homotopic`, `PathComplex.HomotopyEquiv`.
  - Regular path chain complex $\Omega_*(\Pi; R)$ and regular path homology $H_*(\Pi; R)$
    (``–``): `RegChain`, `regBoundary`, `allowedRegSubmodule`,
    `omegaSubmodule`, `omegaBoundary`, `pathHomology`, `pathHomologyMap`, `pathHomologyFunctor`.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory Set

namespace Papers.arxiv_2109_09842

universe u v

/-! ## 1. Elementary Paths, Regularity, and Simplicial Face Maps -/

section ElementaryPaths

/-- An elementary `n`-path on a vertex type `V` is a sequence of `n + 1` vertices. -/
abbrev ElemPath (V : Type*) (n : ℕ) : Type _ := Fin (n + 1) → V

/-- An elementary `n`-path `p` is regular if no two consecutive vertices are equal. -/
def IsRegularPath {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) : Prop :=
  ∀ k : Fin n, p k.castSucc ≠ p k.succ

/-- Unfolding lemma for `IsRegularPath`. -/
lemma isRegularPath_def {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    IsRegularPath p = ∀ k : Fin n, p k.castSucc ≠ p k.succ := rfl

@[simp, grind =] theorem isRegularPath_iff {V : Type*} {n : ℕ} {p : Fin (n + 1) → V} :
    IsRegularPath p ↔ ∀ k : Fin n, p k.castSucc ≠ p k.succ := .rfl

/-- Every elementary `0`-path is regular. -/
theorem isRegularPath_zero {V : Type*} (p : Fin 1 → V) : IsRegularPath p :=
  fun k ↦ Fin.elim0 k

/-- On a subsingleton vertex type, no `(n + 1)`-path is regular. -/
theorem not_isRegularPath_succ_of_subsingleton {V : Type*} [Subsingleton V] {n : ℕ}
    (p : Fin (n + 2) → V) : ¬ IsRegularPath p :=
  fun h ↦ h 0 (Subsingleton.elim _ _)

instance instDecidableIsRegularPath {V : Type*} [DecidableEq V] {n : ℕ}
    (p : Fin (n + 1) → V) : Decidable (IsRegularPath p) :=
  Fintype.decidableForallFintype

/-- The `q`-th simplicial face map deleting vertex `q` from an `(n + 1)`-path. -/
def facePath {V : Type*} {n : ℕ} (q : Fin (n + 2)) (p : Fin (n + 2) → V) : Fin (n + 1) → V :=
  p ∘ q.succAbove

/-- Unfolding lemma for `facePath`. -/
lemma facePath_def {V : Type*} {n : ℕ} (q : Fin (n + 2)) (p : Fin (n + 2) → V) :
    facePath q p = p ∘ q.succAbove := rfl

@[simp, grind =] theorem facePath_apply {V : Type*} {n : ℕ} (q : Fin (n + 2))
    (p : Fin (n + 2) → V) (i : Fin (n + 1)) : facePath q p i = p (q.succAbove i) := rfl

/-- The front face $d_0$ dropping the initial vertex of an `(n + 1)`-path. -/
def dropFirst {V : Type*} {n : ℕ} (p : Fin (n + 2) → V) : Fin (n + 1) → V :=
  facePath 0 p

/-- Unfolding lemma for `dropFirst`. -/
lemma dropFirst_def {V : Type*} {n : ℕ} (p : Fin (n + 2) → V) :
    dropFirst p = facePath 0 p := rfl

@[simp, grind =] theorem dropFirst_apply {V : Type*} {n : ℕ} (p : Fin (n + 2) → V)
    (i : Fin (n + 1)) : dropFirst p i = p i.succ := rfl

/-- The back face $d_{n + 1}$ dropping the terminal vertex of an `(n + 1)`-path. -/
def dropLast {V : Type*} {n : ℕ} (p : Fin (n + 2) → V) : Fin (n + 1) → V :=
  facePath (Fin.last (n + 1)) p

/-- Unfolding lemma for `dropLast`. -/
lemma dropLast_def {V : Type*} {n : ℕ} (p : Fin (n + 2) → V) :
    dropLast p = facePath (Fin.last (n + 1)) p := rfl

@[simp, grind =] theorem dropLast_apply {V : Type*} {n : ℕ} (p : Fin (n + 2) → V)
    (i : Fin (n + 1)) : dropLast p i = p i.castSucc := by
  simp [dropLast, Fin.succAbove_last]

/-- Face maps commute strictly with postcomposition on vertices. -/
@[simp] theorem comp_facePath {V W : Type*} {n : ℕ} (f : V → W) (q : Fin (n + 2))
    (p : Fin (n + 2) → V) : f ∘ facePath q p = facePath q (f ∘ p) := rfl

/-- `dropFirst` commutes with postcomposition on vertices. -/
@[simp] theorem comp_dropFirst {V W : Type*} {n : ℕ} (f : V → W) (p : Fin (n + 2) → V) :
    f ∘ dropFirst p = dropFirst (f ∘ p) := rfl

/-- `dropLast` commutes with postcomposition on vertices. -/
@[simp] theorem comp_dropLast {V W : Type*} {n : ℕ} (f : V → W) (p : Fin (n + 2) → V) :
    f ∘ dropLast p = dropLast (f ∘ p) := rfl

/-- Simplicial face identity $d_i d_j = d_j d_{i + 1}$ for `j ≤ i` in `Fin (n + 2)`. -/
theorem facePath_facePath {V : Type*} {n : ℕ} (i j : Fin (n + 2))
    (h : j ≤ i) (p : Fin (n + 3) → V) :
    facePath i (facePath j.castSucc p) = facePath j (facePath i.succ p) := by
  ext k
  simp only [facePath_apply]
  congr 1
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, apply_ite Fin.val]
  split_ifs <;> omega

end ElementaryPaths

/-! ## 2. Path Complexes, Category $\mathcal{P}$, Cylinder $\Pi^{\uparrow}$, and Homotopy -/

section PathComplexes

/-- A GLMY path complex on vertex set `V`: a family of allowed elementary `n`-paths closed under
dropping the first or last vertex. -/
@[ext]
structure PathComplex (V : Type*) where
  /-- Allowed elementary `n`-paths for each length `n : ℕ`. -/
  paths : (n : ℕ) → Set (Fin (n + 1) → V)
  /-- Closure under dropping the initial vertex. -/
  dropFirst_mem : ∀ {n : ℕ} {p : Fin (n + 2) → V}, p ∈ paths (n + 1) → dropFirst p ∈ paths n
  /-- Closure under dropping the terminal vertex. -/
  dropLast_mem : ∀ {n : ℕ} {p : Fin (n + 2) → V}, p ∈ paths (n + 1) → dropLast p ∈ paths n

/-- Partial order on `PathComplex V` given by degreewise inclusion of allowed path sets. -/
instance instPartialOrderPathComplex {V : Type*} : PartialOrder (PathComplex V) where
  le P₁ P₂ := ∀ n p, p ∈ P₁.paths n → p ∈ P₂.paths n
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ n p hp := h₂₃ n p (h₁₂ n p hp)
  le_antisymm _ _ h₁₂ h₂₁ := PathComplex.ext (funext fun n ↦
    Set.ext fun p ↦ ⟨fun hp ↦ h₁₂ n p hp, fun hp ↦ h₂₁ n p hp⟩)

/-- Characterization of `P₁ ≤ P₂` as degreewise inclusion of allowed paths. -/
lemma PathComplex.le_def {V : Type*} (P₁ P₂ : PathComplex V) :
    (P₁ ≤ P₂) = ∀ n p, p ∈ P₁.paths n → p ∈ P₂.paths n := rfl

/-- Membership transport along `P₁ ≤ P₂`. -/
theorem PathComplex.mem_paths_of_le {V : Type*} {P₁ P₂ : PathComplex V} (hle : P₁ ≤ P₂)
    {n : ℕ} {p : Fin (n + 1) → V} (hp : p ∈ P₁.paths n) : p ∈ P₂.paths n :=
  hle n p hp

/-- The complete path complex $\Pi_V$ containing all elementary paths on `V`. -/
def fullPathComplex (V : Type*) : PathComplex V where
  paths _ := Set.univ
  dropFirst_mem _ := Set.mem_univ _
  dropLast_mem _ := Set.mem_univ _

@[simp] theorem mem_fullPathComplex {V : Type*} (n : ℕ) (p : Fin (n + 1) → V) :
    p ∈ (fullPathComplex V).paths n ↔ True := .rfl

/-- Elementary `n`-paths whose vertices all lie in `S : Set V`. -/
def pathsInSet {V : Type*} (S : Set V) (n : ℕ) : Set (Fin (n + 1) → V) :=
  { p | ∀ i, p i ∈ S }

@[simp, grind =] theorem mem_pathsInSet_iff {V : Type*} {S : Set V} {n : ℕ}
    {p : Fin (n + 1) → V} : p ∈ pathsInSet S n ↔ ∀ i, p i ∈ S := .rfl

theorem dropFirst_mem_pathsInSet {V : Type*} {S : Set V} {n : ℕ} {p : Fin (n + 2) → V}
    (hp : p ∈ pathsInSet S (n + 1)) : dropFirst p ∈ pathsInSet S n :=
  fun i ↦ hp i.succ

theorem dropLast_mem_pathsInSet {V : Type*} {S : Set V} {n : ℕ} {p : Fin (n + 2) → V}
    (hp : p ∈ pathsInSet S (n + 1)) : dropLast p ∈ pathsInSet S n :=
  fun i ↦ by rw [dropLast_apply]; exact hp i.castSucc

/-- The path complex of all elementary paths taking values inside `S : Set V`. -/
def subsetPathComplex {V : Type*} (S : Set V) : PathComplex V where
  paths := pathsInSet S
  dropFirst_mem := dropFirst_mem_pathsInSet
  dropLast_mem := dropLast_mem_pathsInSet

/-- A morphism `P₁ → P₂` of path complexes, consisting of a vertex map sending allowed paths of
`P₁` to allowed paths of `P₂`. -/
@[ext]
structure PathComplex.Hom {V W : Type*} (P₁ : PathComplex V) (P₂ : PathComplex W) where
  /-- The underlying map on vertex sets. -/
  mapVerts : V → W
  /-- Pushforward preserves allowed paths. -/
  map_paths : ∀ {n : ℕ} {p : Fin (n + 1) → V}, p ∈ P₁.paths n → (mapVerts ∘ p) ∈ P₂.paths n

/-- Identity morphism on a path complex. -/
def PathComplex.Hom.id {V : Type*} (P : PathComplex V) : P.Hom P where
  mapVerts := _root_.id
  map_paths hp := hp

@[simp] theorem PathComplex.Hom.id_mapVerts {V : Type*} (P : PathComplex V) :
    (PathComplex.Hom.id P).mapVerts = _root_.id := rfl

/-- Composition of morphisms of path complexes. -/
def PathComplex.Hom.comp {U V W : Type*}
    {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (g : P₂.Hom P₃) (f : P₁.Hom P₂) : P₁.Hom P₃ where
  mapVerts := g.mapVerts ∘ f.mapVerts
  map_paths hp := g.map_paths (f.map_paths hp)

@[simp] theorem PathComplex.Hom.comp_mapVerts {U V W : Type*}
    {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (g : P₂.Hom P₃) (f : P₁.Hom P₂) : (g.comp f).mapVerts = g.mapVerts ∘ f.mapVerts := rfl

@[simp] theorem PathComplex.Hom.id_comp {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f : P₁.Hom P₂) : (PathComplex.Hom.id P₂).comp f = f :=
  PathComplex.Hom.ext rfl

@[simp] theorem PathComplex.Hom.comp_id {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f : P₁.Hom P₂) : f.comp (PathComplex.Hom.id P₁) = f :=
  PathComplex.Hom.ext rfl

theorem PathComplex.Hom.comp_assoc {T U V W : Type*}
    {P₀ : PathComplex T} {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (h : P₂.Hom P₃) (g : P₁.Hom P₂) (f : P₀.Hom P₁) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  PathComplex.Hom.ext rfl

/-- Inclusion morphism induced by `P₁ ≤ P₂`. -/
def PathComplex.Hom.ofLe {V : Type*} {P₁ P₂ : PathComplex V} (hle : P₁ ≤ P₂) : P₁.Hom P₂ where
  mapVerts := _root_.id
  map_paths hp := hle _ _ hp

@[simp] theorem PathComplex.Hom.ofLe_mapVerts {V : Type*} {P₁ P₂ : PathComplex V}
    (hle : P₁ ≤ P₂) : (PathComplex.Hom.ofLe hle).mapVerts = _root_.id := rfl

/-- Isomorphism between two path complexes. -/
@[ext]
structure PathComplex.Iso {V W : Type*} (P₁ : PathComplex V) (P₂ : PathComplex W) where
  /-- Forward morphism `P₁ → P₂`. -/
  hom : P₁.Hom P₂
  /-- Inverse morphism `P₂ → P₁`. -/
  inv : P₂.Hom P₁
  /-- Left inverse law. -/
  inv_comp_hom : inv.comp hom = PathComplex.Hom.id P₁
  /-- Right inverse law. -/
  hom_comp_inv : hom.comp inv = PathComplex.Hom.id P₂

/-- Identity isomorphism of a path complex. -/
def PathComplex.Iso.refl {V : Type*} (P : PathComplex V) : P.Iso P where
  hom := PathComplex.Hom.id P
  inv := PathComplex.Hom.id P
  inv_comp_hom := PathComplex.Hom.id_comp _
  hom_comp_inv := PathComplex.Hom.id_comp _

/-- Symmetry of path-complex isomorphism. -/
def PathComplex.Iso.symm {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (e : P₁.Iso P₂) : P₂.Iso P₁ where
  hom := e.inv
  inv := e.hom
  inv_comp_hom := e.hom_comp_inv
  hom_comp_inv := e.inv_comp_hom

/-- Transitivity of path-complex isomorphism. -/
def PathComplex.Iso.trans {U V W : Type*}
    {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (e₁ : P₁.Iso P₂) (e₂ : P₂.Iso P₃) : P₁.Iso P₃ where
  hom := e₂.hom.comp e₁.hom
  inv := e₁.inv.comp e₂.inv
  inv_comp_hom := by
    rw [PathComplex.Hom.comp_assoc, ← PathComplex.Hom.comp_assoc e₂.inv,
      e₂.inv_comp_hom, PathComplex.Hom.id_comp, e₁.inv_comp_hom]
  hom_comp_inv := by
    rw [PathComplex.Hom.comp_assoc, ← PathComplex.Hom.comp_assoc e₁.hom,
      e₁.hom_comp_inv, PathComplex.Hom.id_comp, e₂.hom_comp_inv]

/-- Bundled object of the category $\mathcal{P}$ of path complexes. -/
structure PathComplexCat where
  /-- The underlying vertex type. -/
  V : Type u
  /-- The path-complex structure on `V`. -/
  complex : PathComplex V

/-- Category instance on `PathComplexCat` ($\mathcal{P}$). -/
instance instCategoryPathComplexCat : Category PathComplexCat.{u} where
  Hom X Y := X.complex.Hom Y.complex
  id X := PathComplex.Hom.id X.complex
  comp f g := PathComplex.Hom.comp g f
  id_comp _ := PathComplex.Hom.ext rfl
  comp_id _ := PathComplex.Hom.ext rfl
  assoc _ _ _ := PathComplex.Hom.ext rfl

@[simp] theorem PathComplexCat.id_mapVerts (X : PathComplexCat.{u}) :
    PathComplex.Hom.mapVerts (𝟙 X) = _root_.id := rfl

@[simp] theorem PathComplexCat.comp_mapVerts {X Y Z : PathComplexCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    PathComplex.Hom.mapVerts (f ≫ g) =
      PathComplex.Hom.mapVerts g ∘ PathComplex.Hom.mapVerts f := rfl

/-- The cylinder prism path $q_k^{\#} = (i_0, \dots, i_k, i_k', i_{k+1}', \dots, i_n')$ in
`V × Fin 2` associated to `k : Fin (n + 1)` and `p : Fin (n + 1) → V`. -/
def prismPath {V : Type*} {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → V) :
    Fin (n + 2) → V × Fin 2 :=
  fun j ↦
    if hj : j.1 ≤ k.1 then (p ⟨j.1, Nat.lt_of_le_of_lt hj k.isLt⟩, 0)
    else (p ⟨j.1 - 1, by omega⟩, 1)

@[simp] theorem prismPath_apply_le {V : Type*} {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → V)
    {j : Fin (n + 2)} (hj : j.1 ≤ k.1) :
    prismPath k p j = (p ⟨j.1, Nat.lt_of_le_of_lt hj k.isLt⟩, 0) :=
  dite_eq_left hj

@[simp] theorem prismPath_apply_gt {V : Type*} {n : ℕ} (k : Fin (n + 1)) (p : Fin (n + 1) → V)
    {j : Fin (n + 2)} (hj : k.1 < j.1) :
    prismPath k p j = (p ⟨j.1 - 1, by omega⟩, 1) :=
  dite_eq_right (Nat.not_le_of_lt hj)

private lemma dropFirst_prismPath_zero {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    dropFirst (prismPath 0 p) = fun i ↦ (p i, 1) := by
  ext i <;> simp [dropFirst_apply, prismPath, Fin.val_succ]

private lemma dropFirst_prismPath_succ {V : Type*} {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 2) → V) :
    dropFirst (prismPath k.succ p) = prismPath k (dropFirst p) := by
  ext i
  · simp only [dropFirst_apply, prismPath, Fin.val_succ]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · omega
    · refine congrArg p (Fin.ext ?_)
      have hpos : 0 < i.1 := by omega
      simp [Nat.sub_add_cancel hpos]
  · simp only [dropFirst_apply, prismPath, Fin.val_succ]
    split_ifs <;> first | rfl | omega

private lemma dropLast_prismPath_last {V : Type*} {n : ℕ} (p : Fin (n + 1) → V) :
    dropLast (prismPath (Fin.last n) p) = fun i ↦ (p i, 0) := by
  ext i
  · simp only [dropLast_apply, prismPath, Fin.val_castSucc, Fin.val_last]
    rw [dite_eq_left (Nat.le_of_lt_succ i.isLt)]
  · simp only [dropLast_apply, prismPath, Fin.val_castSucc, Fin.val_last]
    rw [dite_eq_left (Nat.le_of_lt_succ i.isLt)]

private lemma dropLast_prismPath_castSucc {V : Type*} {n : ℕ} (k : Fin (n + 1))
    (p : Fin (n + 2) → V) :
    dropLast (prismPath k.castSucc p) = prismPath k (dropLast p) := by
  ext i
  · simp only [dropLast_apply, prismPath, Fin.val_castSucc]
    split_ifs <;> rfl
  · simp only [dropLast_apply, prismPath, Fin.val_castSucc]
    split_ifs <;> rfl

/-- Auxiliary degreewise path sets for `PathComplex.cylinder`. -/
def cylinderPaths {V : Type*} (P : PathComplex V) :
    (n : ℕ) → Set (Fin (n + 1) → V × Fin 2)
  | 0 => { q | (∃ p ∈ P.paths 0, q = fun i ↦ (p i, 0)) ∨
      (∃ p ∈ P.paths 0, q = fun i ↦ (p i, 1)) }
  | m + 1 => { q | (∃ p ∈ P.paths (m + 1), q = fun i ↦ (p i, 0)) ∨
      (∃ p ∈ P.paths (m + 1), q = fun i ↦ (p i, 1)) ∨
      (∃ (k : Fin (m + 1)) (p : Fin (m + 1) → V), p ∈ P.paths m ∧ q = prismPath k p) }

/-- The cylinder path complex $\Pi^{\uparrow}$ on `V × Fin 2`. -/
def PathComplex.cylinder {V : Type*} (P : PathComplex V) : PathComplex (V × Fin 2) where
  paths := cylinderPaths P
  dropFirst_mem := by
    intro n q hq
    cases n with
    | zero =>
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact Or.inl ⟨dropFirst p, P.dropFirst_mem hp, rfl⟩
      · exact Or.inr ⟨dropFirst p, P.dropFirst_mem hp, rfl⟩
      · fin_cases k
        exact Or.inr ⟨p, hp, dropFirst_prismPath_zero p⟩
    | succ m =>
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact Or.inl ⟨dropFirst p, P.dropFirst_mem hp, rfl⟩
      · exact Or.inr (Or.inl ⟨dropFirst p, P.dropFirst_mem hp, rfl⟩)
      · refine Fin.cases ?_ (fun k' ↦ ?_) k
        · exact Or.inr (Or.inl ⟨p, hp, dropFirst_prismPath_zero p⟩)
        · exact Or.inr (Or.inr ⟨k', dropFirst p, P.dropFirst_mem hp,
            dropFirst_prismPath_succ k' p⟩)
  dropLast_mem := by
    intro n q hq
    cases n with
    | zero =>
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact Or.inl ⟨dropLast p, P.dropLast_mem hp, rfl⟩
      · exact Or.inr ⟨dropLast p, P.dropLast_mem hp, rfl⟩
      · fin_cases k
        exact Or.inl ⟨p, hp, dropLast_prismPath_last p⟩
    | succ m =>
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact Or.inl ⟨dropLast p, P.dropLast_mem hp, rfl⟩
      · exact Or.inr (Or.inl ⟨dropLast p, P.dropLast_mem hp, rfl⟩)
      · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
        · exact Or.inl ⟨p, hp, dropLast_prismPath_last p⟩
        · exact Or.inr (Or.inr ⟨k', dropLast p, P.dropLast_mem hp,
            dropLast_prismPath_castSucc k' p⟩)

@[simp] theorem PathComplex.mem_cylinder_paths_zero {V : Type*} {P : PathComplex V}
    {q : Fin 1 → V × Fin 2} :
    q ∈ P.cylinder.paths 0 ↔
      (∃ p ∈ P.paths 0, q = fun i ↦ (p i, 0)) ∨
      (∃ p ∈ P.paths 0, q = fun i ↦ (p i, 1)) := .rfl

@[simp] theorem PathComplex.mem_cylinder_paths_succ {V : Type*} {P : PathComplex V} {m : ℕ}
    {q : Fin (m + 2) → V × Fin 2} :
    q ∈ P.cylinder.paths (m + 1) ↔
      (∃ p ∈ P.paths (m + 1), q = fun i ↦ (p i, 0)) ∨
      (∃ p ∈ P.paths (m + 1), q = fun i ↦ (p i, 1)) ∨
      (∃ (k : Fin (m + 1)) (p : Fin (m + 1) → V), p ∈ P.paths m ∧ q = prismPath k p) := .rfl

theorem PathComplex.prismPath_mem_cylinder {V : Type*} (P : PathComplex V) {n : ℕ}
    (k : Fin (n + 1)) {p : Fin (n + 1) → V} (hp : p ∈ P.paths n) :
    prismPath k p ∈ P.cylinder.paths (n + 1) :=
  Or.inr (Or.inr ⟨k, p, hp, rfl⟩)

/-- Bottom inclusion $i_{\bullet} : \Pi \to \Pi^{\uparrow}$ sending `v ↦ (v, 0)`. -/
def PathComplex.inlCylinder {V : Type*} (P : PathComplex V) : P.Hom P.cylinder where
  mapVerts v := (v, 0)
  map_paths {n} {p} hp := by
    cases n with
    | zero => exact Or.inl ⟨p, hp, rfl⟩
    | succ m => exact Or.inl ⟨p, hp, rfl⟩

@[simp] theorem PathComplex.inlCylinder_mapVerts {V : Type*} (P : PathComplex V) (v : V) :
    P.inlCylinder.mapVerts v = (v, 0) := rfl

/-- Top inclusion $j_{\bullet} : \Pi \to \Pi^{\uparrow}$ sending `v ↦ (v, 1)`. -/
def PathComplex.inrCylinder {V : Type*} (P : PathComplex V) : P.Hom P.cylinder where
  mapVerts v := (v, 1)
  map_paths {n} {p} hp := by
    cases n with
    | zero => exact Or.inr ⟨p, hp, rfl⟩
    | succ m => exact Or.inr (Or.inl ⟨p, hp, rfl⟩)

@[simp] theorem PathComplex.inrCylinder_mapVerts {V : Type*} (P : PathComplex V) (v : V) :
    P.inrCylinder.mapVerts v = (v, 1) := rfl

/-- Functoriality of `PathComplex.cylinder` on morphisms. -/
def PathComplex.Hom.cylinderMap {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f : P₁.Hom P₂) : P₁.cylinder.Hom P₂.cylinder where
  mapVerts p := (f.mapVerts p.1, p.2)
  map_paths {n} {q} hq := by
    cases n with
    | zero =>
      rw [PathComplex.mem_cylinder_paths_zero] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inl ⟨f.mapVerts ∘ p, f.map_paths hp, rfl⟩
      · exact Or.inr ⟨f.mapVerts ∘ p, f.map_paths hp, rfl⟩
    | succ m =>
      rw [PathComplex.mem_cylinder_paths_succ] at hq
      rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨k, p, hp, rfl⟩
      · exact Or.inl ⟨f.mapVerts ∘ p, f.map_paths hp, rfl⟩
      · exact Or.inr (Or.inl ⟨f.mapVerts ∘ p, f.map_paths hp, rfl⟩)
      · refine Or.inr (Or.inr ⟨k, f.mapVerts ∘ p, f.map_paths hp, ?_⟩)
        ext j <;> simp only [Function.comp_apply, prismPath] <;> split_ifs <;> rfl

/-- One-step cylinder homotopy between two path-complex morphisms `f₀, f₁ : P₁ → P₂`. -/
def PathComplex.CylinderHomotopic {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f₀ f₁ : P₁.Hom P₂) : Prop :=
  ∃ F : P₁.cylinder.Hom P₂, F.comp P₁.inlCylinder = f₀ ∧ F.comp P₁.inrCylinder = f₁

/-- Two path-complex morphisms `f, g : P₁ → P₂` are homotopic if they are related by the
equivalence closure of `PathComplex.CylinderHomotopic`. -/
def PathComplex.Homotopic {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f g : P₁.Hom P₂) : Prop :=
  Relation.EqvGen PathComplex.CylinderHomotopic f g

theorem PathComplex.CylinderHomotopic.homotopic {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} {f₀ f₁ : P₁.Hom P₂}
    (h : PathComplex.CylinderHomotopic f₀ f₁) : PathComplex.Homotopic f₀ f₁ :=
  Relation.EqvGen.rel _ _ h

theorem PathComplex.Homotopic.refl {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    (f : P₁.Hom P₂) : PathComplex.Homotopic f f :=
  Relation.EqvGen.refl f

theorem PathComplex.Homotopic.symm {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    {f g : P₁.Hom P₂} (h : PathComplex.Homotopic f g) : PathComplex.Homotopic g f :=
  Relation.EqvGen.symm _ _ h

theorem PathComplex.Homotopic.trans {V W : Type*} {P₁ : PathComplex V} {P₂ : PathComplex W}
    {f g h : P₁.Hom P₂} (hfg : PathComplex.Homotopic f g) (hgh : PathComplex.Homotopic g h) :
    PathComplex.Homotopic f h :=
  Relation.EqvGen.trans _ _ _ hfg hgh

/-- Two path complexes `P₁` and `P₂` are homotopy equivalent if there exist mutually homotopy
inverse morphisms `f : P₁ → P₂` and `g : P₂ → P₁`. -/
def PathComplex.HomotopyEquiv {V W : Type*} (P₁ : PathComplex V) (P₂ : PathComplex W) : Prop :=
  ∃ (f : P₁.Hom P₂) (g : P₂.Hom P₁),
    PathComplex.Homotopic (f.comp g) (PathComplex.Hom.id P₂) ∧
    PathComplex.Homotopic (g.comp f) (PathComplex.Hom.id P₁)

end PathComplexes

/-! ## 3. Regular Path Chain Complex $\Omega_*(\Pi; R)$, Path Homology $H_*(\Pi; R)$ -/

section RegularPathHomology

/-- Module of all formal `R`-linear combinations of elementary `n`-paths on `V`. -/
abbrev AllChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) : Type _ :=
  (Fin (n + 1) → V) →₀ R

/-- Pushforward of `AllChain` along a vertex map `f : V → W`. -/
noncomputable def allChainMap (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ) :
    AllChain R V n →ₗ[R] AllChain R W n :=
  Finsupp.lmapDomain R R (fun p ↦ f ∘ p)

@[simp] theorem allChainMap_single (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ)
    (p : Fin (n + 1) → V) (r : R) :
    allChainMap R f n (Finsupp.single p r) = Finsupp.single (f ∘ p) r := by
  simp [allChainMap]

@[simp] theorem allChainMap_id (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    allChainMap R (_root_.id : V → V) n = LinearMap.id :=
  Finsupp.lmapDomain_id R R

theorem allChainMap_comp (R : Type*) [CommRing R] {U V W : Type*} (g : V → W) (f : U → V)
    (n : ℕ) :
    allChainMap R (g ∘ f) n = (allChainMap R g n).comp (allChainMap R f n) := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, allChainMap_single]
  rfl

/-- The standard simplicial boundary operator $\partial_n : \Lambda_{n + 1} \to \Lambda_n$. -/
noncomputable def allBoundary (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    AllChain R V (n + 1) →ₗ[R] AllChain R V n :=
  Finsupp.lsum R fun p ↦
    { toFun := fun r ↦
        ∑ q : Fin (n + 2), ((-1 : R) ^ (q : ℕ) * r) • Finsupp.single (facePath q p) 1
      map_add' := fun a b ↦ by simp only [mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c r ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.smul_sum, smul_smul, mul_left_comm] }

@[simp] theorem allBoundary_single (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : Fin (n + 2) → V) (r : R) :
    allBoundary R V n (Finsupp.single p r) =
      ∑ q : Fin (n + 2), ((-1 : R) ^ (q : ℕ) * r) • Finsupp.single (facePath q p) 1 := by
  simp [allBoundary]

theorem allBoundary_single_one (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : Fin (n + 2) → V) :
    allBoundary R V n (Finsupp.single p 1) =
      ∑ q : Fin (n + 2), (-1 : R) ^ (q : ℕ) • Finsupp.single (facePath q p) 1 := by
  simp

theorem allBoundary_comp_allChainMap (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ) :
    (allBoundary R W n).comp (allChainMap R f (n + 1)) =
      (allChainMap R f n).comp (allBoundary R V n) := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, allChainMap_single,
    allBoundary_single_one, map_sum, map_smul, comp_facePath]

private lemma sum_fin_succ_diag_cancel {M : Type*} [AddCommGroup M] (n : ℕ)
    (f : Fin (n + 2) → Fin (n + 3) → M)
    (hanti : ∀ (i j : Fin (n + 2)), j ≤ i → f i j.castSucc = -f j i.succ) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), f i j = 0 := by
  let S : Finset (Fin (n + 2) × Fin (n + 3)) := Finset.univ
  have hS : ∑ x ∈ S, f x.1 x.2 = ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), f i j :=
    Fintype.sum_prod_type _
  rw [← hS]
  let A : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.2 ≤ x.1.castSucc
  let B : Finset (Fin (n + 2) × Fin (n + 3)) := S.filter fun x ↦ x.1.castSucc < x.2
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]; intro _ _ h1 h2; exact not_lt_of_ge h1 h2
  have hunion : A ∪ B = S := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun hx ↦ hx.elim And.left And.left, fun hx ↦ (le_or_gt x.2 x.1.castSucc).imp
      (And.intro hx) (And.intro hx)⟩
  have hAB : ∑ x ∈ A, f x.1 x.2 = - ∑ y ∈ B, f y.1 y.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun x hx ↦
        (⟨x.2.1, by
          have hle : x.2.1 ≤ x.1.1 := Fin.le_def.mp (Finset.mem_filter.mp hx).2
          omega⟩, x.1.succ))
      (fun x hx ↦ by
        simp only [B, S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          Fin.val_castSucc, Fin.val_succ]
        have hle : x.2.1 ≤ x.1.1 := Fin.le_def.mp (Finset.mem_filter.mp hx).2
        omega)
      (fun x₁ _ x₂ _ heq ↦ by
        have h1 : x₁.1 = x₂.1 := Fin.succ_injective _ (congrArg Prod.snd heq)
        have h2 : x₁.2.1 = x₂.2.1 := congrArg (fun p ↦ p.1.1) heq
        exact Prod.ext h1 (Fin.ext h2))
      (fun y hy ↦ by
        have hlt : y.1.1 < y.2.1 := Fin.lt_def.mp (Finset.mem_filter.mp hy).2
        have hy_pos : 0 < y.2.1 := by omega
        let x : Fin (n + 2) × Fin (n + 3) := (⟨y.2.1 - 1, by omega⟩, y.1.castSucc)
        refine ⟨x, ?_, ?_⟩
        · simp only [A, S, Finset.mem_filter, Finset.mem_univ, true_and, x, Fin.le_def,
            Fin.val_castSucc]
          omega
        · ext <;> simp [x, Nat.sub_add_cancel hy_pos])
      (fun x hx ↦ by
        let j : Fin (n + 2) := ⟨x.2.1, by
          have hle : x.2.1 ≤ x.1.1 := Fin.le_def.mp (Finset.mem_filter.mp hx).2
          omega⟩
        have hle : j ≤ x.1 := Fin.le_def.mpr (Fin.le_def.mp (Finset.mem_filter.mp hx).2)
        have hxeq : x.2 = j.castSucc := Fin.ext rfl
        have hanti' := hanti x.1 j hle
        rwa [← hxeq] at hanti')
  rw [← hunion, Finset.sum_union hdisj, hAB, neg_add_cancel]

/-- The simplicial boundary squared vanishes: $\partial_n \circ \partial_{n + 1} = 0$. -/
theorem allBoundary_comp_allBoundary (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    (allBoundary R V n).comp (allBoundary R V (n + 1)) = 0 := by
  ext p a
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, allBoundary_single_one,
    map_sum, map_smul, LinearMap.zero_apply, Finsupp.zero_apply]
  have hsum : (∑ x : Fin (n + 3), (-1 : R) ^ (x : ℕ) •
      ∑ q : Fin (n + 2), (-1 : R) ^ (q : ℕ) •
        Finsupp.single (facePath q (facePath x p)) (1 : R)) = 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine sum_fin_succ_diag_cancel n (fun q x ↦
      (-1 : R) ^ (x : ℕ) • ((-1 : R) ^ (q : ℕ) •
        Finsupp.single (facePath q (facePath x p)) (1 : R))) fun i j h ↦ ?_
    rw [smul_smul, smul_smul, facePath_facePath i j h p]
    have hsign : (-1 : R) ^ (j.castSucc : ℕ) * (-1 : R) ^ (i : ℕ) =
        -((-1 : R) ^ (i.succ : ℕ) * (-1 : R) ^ (j : ℕ)) := by
      rw [Fin.val_castSucc, Fin.val_succ, pow_succ]
      ring
    rw [hsign, neg_smul]
  rw [hsum, Finsupp.zero_apply]

/-- Subtype of regular elementary `n`-paths on `V`. -/
abbrev RegPath (V : Type*) (n : ℕ) : Type _ := { p : Fin (n + 1) → V // IsRegularPath p }

/-- Module of regular `n`-chains $\mathcal{R}_n(V; R)$ on `V`. -/
abbrev RegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) : Type _ :=
  RegPath V n →₀ R

/-- Projection $\Lambda_n(V; R) \to \mathcal{R}_n(V; R)$ annihilating irregular elementary paths. -/
noncomputable def toRegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    AllChain R V n →ₗ[R] RegChain R V n :=
  Finsupp.lsubtypeDomain { p : Fin (n + 1) → V | IsRegularPath p }

/-- Inclusion $\mathcal{R}_n(V; R) \to \Lambda_n(V; R)$ extending regular paths by zero. -/
noncomputable def ofRegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    RegChain R V n →ₗ[R] AllChain R V n :=
  Finsupp.lsum R fun p ↦ Finsupp.lsingle p.1

@[simp] theorem toRegChain_single (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : Fin (n + 1) → V) (r : R) [Decidable (IsRegularPath p)] :
    toRegChain R V n (Finsupp.single p r) =
      if hp : IsRegularPath p then Finsupp.single ⟨p, hp⟩ r else 0 := by
  classical
  ext q
  change (Finsupp.single p r) q.1 =
    (if hp : IsRegularPath p then Finsupp.single ⟨p, hp⟩ r else 0) q
  split_ifs with hp
  · simp [Finsupp.single_apply, Subtype.ext_iff]
  · rw [Finsupp.zero_apply, Finsupp.single_apply, ite_eq_right_iff]
    intro h
    exact absurd (h ▸ q.2) hp

@[simp] theorem toRegChain_single_of_regular (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : RegPath V n) (r : R) :
    toRegChain R V n (Finsupp.single p.1 r) = Finsupp.single p r := by
  classical
  rw [toRegChain_single, dite_eq_left p.2]

@[simp] theorem ofRegChain_single (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : RegPath V n) (r : R) :
    ofRegChain R V n (Finsupp.single p r) = Finsupp.single p.1 r := by
  simp [ofRegChain]

@[simp] theorem toRegChain_comp_ofRegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    (toRegChain R V n).comp (ofRegChain R V n) = LinearMap.id := by
  ext p
  simp

private lemma not_isRegularPath_facePath_of_eq {V : Type*} {n : ℕ} {p : Fin (n + 2) → V}
    {k : Fin (n + 1)} (hk : p k.castSucc = p k.succ) {q : Fin (n + 2)}
    (hq1 : q ≠ k.castSucc) (hq2 : q ≠ k.succ) :
    ¬ IsRegularPath (facePath q p) := by
  intro hreg
  have hne1 : q.1 ≠ k.1 := fun h ↦ hq1 (Fin.ext h)
  have hne2 : q.1 ≠ k.1 + 1 := fun h ↦ hq2 (Fin.ext h)
  by_cases hlt : q.1 < k.1
  · have hpos : 0 < k.1 := by omega
    let r : Fin n := ⟨k.1 - 1, by omega⟩
    have hq_le1 : q ≤ r.castSucc.castSucc := Fin.le_def.mpr (by simp [r]; omega)
    have hq_le2 : q ≤ r.succ.castSucc := Fin.le_def.mpr (by simp [r]; omega)
    have h1 : q.succAbove r.castSucc = k.castSucc := by
      rw [Fin.succAbove_of_le_castSucc _ _ hq_le1]
      ext; simp [r]; omega
    have h2 : q.succAbove r.succ = k.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ hq_le2]
      ext; simp [r]; omega
    exact hreg r (by simp [facePath_apply, h1, h2, hk])
  · have hq_gt : k.1 + 1 < q.1 := by omega
    have hk_lt : k.1 < n := by have := q.isLt; omega
    let r : Fin n := ⟨k.1, hk_lt⟩
    have hq_gt1 : r.castSucc.castSucc < q := Fin.lt_def.mpr (by simp [r]; omega)
    have hq_gt2 : r.succ.castSucc < q := Fin.lt_def.mpr (by simp [r]; omega)
    have h1 : q.succAbove r.castSucc = k.castSucc := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hq_gt1]; rfl
    have h2 : q.succAbove r.succ = k.succ := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hq_gt2]; rfl
    exact hreg r (by simp [facePath_apply, h1, h2, hk])

/-- The regular projection annihilates the boundary of any irregular elementary path. -/
theorem toRegChain_allBoundary_of_not_isRegularPath (R : Type*) [CommRing R] {V : Type*}
    {n : ℕ} {p : Fin (n + 2) → V} (h : ¬ IsRegularPath p) :
    toRegChain R V n (allBoundary R V n (Finsupp.single p 1)) = 0 := by
  classical
  simp only [isRegularPath_iff, not_forall, not_ne_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [allBoundary_single_one, map_sum]
  have hzero : ∀ q ∈ (Finset.univ : Finset (Fin (n + 2))),
      q ∉ ({k.castSucc, k.succ} : Finset (Fin (n + 2))) →
      toRegChain R V n ((-1 : R) ^ (q : ℕ) • Finsupp.single (facePath q p) 1) = 0 := by
    intro q _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [map_smul, toRegChain_single,
      dite_eq_right (not_isRegularPath_facePath_of_eq hk hq.1 hq.2), smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset (Fin (n + 2)))) hzero]
  have hne : k.castSucc ≠ k.succ := by
    intro heq
    have := congrArg Fin.val heq
    simp at this
  rw [Finset.sum_pair hne]
  have hface_eq : facePath k.castSucc p = facePath k.succ p := by
    ext i
    simp only [facePath_apply]
    rcases lt_trichotomy i k with hik | rfl | hik
    · rw [Fin.succAbove_castSucc_of_lt _ _ hik, Fin.succAbove_succ_of_le _ _ hik.le]
    · rw [Fin.succAbove_castSucc_self, Fin.succAbove_succ_self, hk]
    · rw [Fin.succAbove_castSucc_of_le _ _ hik.le, Fin.succAbove_succ_of_lt _ _ hik]
  rw [map_smul, map_smul, toRegChain_single, toRegChain_single, hface_eq,
    Fin.val_castSucc, Fin.val_succ, pow_succ]
  split_ifs with hreg
  · rw [mul_neg_one, neg_smul, add_neg_cancel]
  · simp

/-- The regular boundary operator
$\partial_n^{\mathrm{reg}} : \mathcal{R}_{n + 1} \to \mathcal{R}_n$. -/
noncomputable def regBoundary (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    RegChain R V (n + 1) →ₗ[R] RegChain R V n :=
  (toRegChain R V n).comp ((allBoundary R V n).comp (ofRegChain R V (n + 1)))

/-- Unfolding lemma for `regBoundary`. -/
lemma regBoundary_def (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    regBoundary R V n =
      (toRegChain R V n).comp ((allBoundary R V n).comp (ofRegChain R V (n + 1))) := rfl

@[simp] theorem regBoundary_single (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (p : RegPath V (n + 1)) (r : R) :
    regBoundary R V n (Finsupp.single p r) =
      toRegChain R V n (allBoundary R V n (Finsupp.single p.1 r)) := by
  simp [regBoundary]

/-- `toRegChain` is a chain map from `(AllChain, allBoundary)` to `(RegChain, regBoundary)`. -/
theorem regBoundary_toRegChain (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (x : AllChain R V (n + 1)) :
    regBoundary R V n (toRegChain R V (n + 1) x) = toRegChain R V n (allBoundary R V n x) := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add p r l _ _ ih =>
    simp only [map_add, ih, add_left_inj]
    by_cases hp : IsRegularPath p
    · rw [toRegChain_single, dite_eq_left hp, regBoundary_single]
    · rw [toRegChain_single, dite_eq_right hp, map_zero, ← mul_one r, ← smul_eq_mul,
        ← Finsupp.smul_single, map_smul, map_smul,
        toRegChain_allBoundary_of_not_isRegularPath R hp, smul_zero]

/-- Regular boundary squared vanishes:
$\partial_n^{\mathrm{reg}} \circ \partial_{n + 1}^{\mathrm{reg}} = 0$. -/
theorem regBoundary_comp_regBoundary (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    (regBoundary R V n).comp (regBoundary R V (n + 1)) = 0 := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, regBoundary_single,
    regBoundary_toRegChain, LinearMap.zero_apply]
  have h := LinearMap.congr_fun (allBoundary_comp_allBoundary R V n) (Finsupp.single p.1 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h
  rw [h, map_zero]

/-- Pushforward of regular chains along a vertex map `f : V → W`. -/
noncomputable def regChainMap (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ) :
    RegChain R V n →ₗ[R] RegChain R W n :=
  (toRegChain R W n).comp ((allChainMap R f n).comp (ofRegChain R V n))

@[simp] theorem regChainMap_single (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ)
    (p : RegPath V n) (r : R) [Decidable (IsRegularPath (f ∘ p.1))] :
    regChainMap R f n (Finsupp.single p r) =
      if hp : IsRegularPath (f ∘ p.1) then Finsupp.single ⟨f ∘ p.1, hp⟩ r else 0 := by
  simp [regChainMap]

theorem regChainMap_toRegChain (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ)
    (x : AllChain R V n) :
    regChainMap R f n (toRegChain R V n x) = toRegChain R W n (allChainMap R f n x) := by
  classical
  induction x using Finsupp.induction with
  | zero => simp
  | single_add p r l _ _ ih =>
    simp only [map_add, ih, add_left_inj]
    by_cases hp : IsRegularPath p
    · rw [toRegChain_single, dite_eq_left hp, regChainMap_single,
        allChainMap_single, toRegChain_single]
    · rw [toRegChain_single, dite_eq_right hp, map_zero, allChainMap_single, toRegChain_single,
        dite_eq_right]
      intro hreg
      simp only [isRegularPath_iff, not_forall, not_ne_iff] at hp
      obtain ⟨r₀, hr₀⟩ := hp
      exact hreg r₀ (congrArg f hr₀)

@[simp] theorem regChainMap_id (R : Type*) [CommRing R] (V : Type*) (n : ℕ) :
    regChainMap R (_root_.id : V → V) n = LinearMap.id := by
  classical
  ext p
  simp [regChainMap]

theorem regChainMap_comp (R : Type*) [CommRing R] {U V W : Type*} (g : V → W) (f : U → V)
    (n : ℕ) :
    regChainMap R (g ∘ f) n = (regChainMap R g n).comp (regChainMap R f n) := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have h1 : Finsupp.single p (1 : R) = toRegChain R U n (Finsupp.single p.1 1) :=
    (toRegChain_single_of_regular R U n p 1).symm
  rw [h1, regChainMap_toRegChain, regChainMap_toRegChain, regChainMap_toRegChain,
    allChainMap_comp, LinearMap.comp_apply]

theorem regBoundary_comp_regChainMap (R : Type*) [CommRing R] {V W : Type*} (f : V → W) (n : ℕ) :
    (regBoundary R W n).comp (regChainMap R f (n + 1)) =
      (regChainMap R f n).comp (regBoundary R V n) := by
  ext p
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have h1 : Finsupp.single p (1 : R) = toRegChain R V (n + 1) (Finsupp.single p.1 1) :=
    (toRegChain_single_of_regular R V (n + 1) p 1).symm
  rw [h1, regChainMap_toRegChain, regBoundary_toRegChain, regBoundary_toRegChain,
    regChainMap_toRegChain]
  have hcomm := LinearMap.congr_fun (allBoundary_comp_allChainMap R f n) (Finsupp.single p.1 1)
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm]

/-- Allowed regular `n`-chains $\mathcal{R}_n^{\mathrm{reg}}(\Pi; R)$ supported on `P.paths n`. -/
def allowedRegSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    Submodule R (RegChain R V n) :=
  Finsupp.supported R R { p : RegPath V n | p.1 ∈ P.paths n }

/-- Unfolding lemma for `allowedRegSubmodule`. -/
lemma allowedRegSubmodule_def (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    allowedRegSubmodule R P n = Finsupp.supported R R { p : RegPath V n | p.1 ∈ P.paths n } :=
  rfl

@[simp, grind =] theorem mem_allowedRegSubmodule_iff (R : Type*) [CommRing R] {V : Type*}
    (P : PathComplex V) (n : ℕ) (x : RegChain R V n) :
    x ∈ allowedRegSubmodule R P n ↔ ∀ p ∈ x.support, p.1 ∈ P.paths n := by
  simp [allowedRegSubmodule, Finsupp.mem_supported, Set.subset_def]

theorem single_mem_allowedRegSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    {n : ℕ} {p : RegPath V n} (hp : p.1 ∈ P.paths n) (r : R) :
    Finsupp.single p r ∈ allowedRegSubmodule R P n :=
  Finsupp.single_mem_supported R r hp

theorem regChainMap_mem_allowedRegSubmodule (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ)
    {x : RegChain R V n} (hx : x ∈ allowedRegSubmodule R P₁ n) :
    regChainMap R f.mapVerts n x ∈ allowedRegSubmodule R P₂ n := by
  classical
  rw [mem_allowedRegSubmodule_iff] at hx ⊢
  intro q hq
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum] at hq
  obtain ⟨p, hp, hqp⟩ := Finsupp.mem_support_finsetSum q hq
  simp only [regChainMap_single] at hqp
  split_ifs at hqp with hreg
  · have hsub := Finsupp.support_single_subset hqp
    rw [Finset.mem_singleton] at hsub
    subst hsub
    exact f.map_paths (hx p hp)
  · simp at hqp

/-- The GLMY $\partial$-invariant chain submodule $\Omega_n(\Pi; R) \le \mathcal{R}_n(V; R)$. -/
noncomputable def omegaSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) :
    (n : ℕ) → Submodule R (RegChain R V n)
  | 0 => allowedRegSubmodule R P 0
  | n + 1 =>
    allowedRegSubmodule R P (n + 1) ⊓ (allowedRegSubmodule R P n).comap (regBoundary R V n)

/-- At degree `0`, $\Omega_0(\Pi; R)$ coincides with $\mathcal{R}_0^{\mathrm{reg}}(\Pi; R)$. -/
theorem omegaSubmodule_zero (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) :
    omegaSubmodule R P 0 = allowedRegSubmodule R P 0 := rfl

/-- At degree `n + 1`, $\Omega_{n + 1}(\Pi; R)$ consists of allowed regular `(n + 1)`-chains whose
regular boundary lies in $\mathcal{R}_n^{\mathrm{reg}}(\Pi; R)$. -/
theorem omegaSubmodule_succ (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) :
    omegaSubmodule R P (n + 1) =
      allowedRegSubmodule R P (n + 1) ⊓ (allowedRegSubmodule R P n).comap (regBoundary R V n) :=
  rfl

@[simp] theorem mem_omegaSubmodule_succ_iff (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) (x : RegChain R V (n + 1)) :
    x ∈ omegaSubmodule R P (n + 1) ↔
      x ∈ allowedRegSubmodule R P (n + 1) ∧ regBoundary R V n x ∈ allowedRegSubmodule R P n :=
  .rfl

/-- The regular boundary maps $\Omega_{n + 1}(\Pi; R)$ into $\Omega_n(\Pi; R)$. -/
theorem regBoundary_mem_omegaSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) {x : RegChain R V (n + 1)} (hx : x ∈ omegaSubmodule R P (n + 1)) :
    regBoundary R V n x ∈ omegaSubmodule R P n := by
  cases n with
  | zero => exact hx.2
  | succ m =>
    refine ⟨hx.2, ?_⟩
    change regBoundary R V m (regBoundary R V (m + 1) x) ∈ allowedRegSubmodule R P m
    have h0 := LinearMap.congr_fun (regBoundary_comp_regBoundary R V m) x
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [h0]
    exact zero_mem _

/-- Restricted boundary map $\partial_n : \Omega_{n + 1}(\Pi; R) \to \Omega_n(\Pi; R)$. -/
noncomputable def omegaBoundary (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    omegaSubmodule R P (n + 1) →ₗ[R] omegaSubmodule R P n where
  toFun x := ⟨regBoundary R V n x.1, regBoundary_mem_omegaSubmodule R P n x.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp] theorem coe_omegaBoundary (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) (x : omegaSubmodule R P (n + 1)) :
    (omegaBoundary R P n x : RegChain R V n) = regBoundary R V n x.1 := rfl

/-- Boundary squared vanishes on $\Omega_*(\Pi; R)$. -/
theorem omegaBoundary_comp_omegaBoundary (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) :
    (omegaBoundary R P n).comp (omegaBoundary R P (n + 1)) = 0 := by
  ext x
  exact congrArg (fun f : RegChain R V n ↦ f _)
    (LinearMap.congr_fun (regBoundary_comp_regBoundary R V n) x.1)

/-- Cycle submodule $Z_n(\Pi; R) \le \Omega_n(\Pi; R)$. -/
noncomputable def cyclesSubmodule (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) :
    (n : ℕ) → Submodule R (omegaSubmodule R P n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (omegaBoundary R P n)

/-- At degree `0`, every chain in $\Omega_0(\Pi; R)$ is a cycle. -/
theorem cyclesSubmodule_zero (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) :
    cyclesSubmodule R P 0 = ⊤ := rfl

/-- At degree `n + 1`, $Z_{n + 1}(\Pi; R) = \ker \partial_n$. -/
theorem cyclesSubmodule_succ (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) :
    cyclesSubmodule R P (n + 1) = LinearMap.ker (omegaBoundary R P n) := rfl

/-- Membership of `omegaBoundary` in `cyclesSubmodule`. -/
theorem omegaBoundary_mem_cycles (R : Type*) [CommRing R] {V : Type*}
    (P : PathComplex V) (n : ℕ) (x : omegaSubmodule R P (n + 1)) :
    omegaBoundary R P n x ∈ cyclesSubmodule R P n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ m =>
    rw [cyclesSubmodule_succ, LinearMap.mem_ker]
    exact LinearMap.congr_fun (omegaBoundary_comp_omegaBoundary R P m) x

/-- Boundary map $\Omega_{n + 1}(\Pi; R) \to Z_n(\Pi; R)$ landing in cycles. -/
noncomputable def omegaToCycles (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) : omegaSubmodule R P (n + 1) →ₗ[R] cyclesSubmodule R P n :=
  LinearMap.codRestrict (cyclesSubmodule R P n) (omegaBoundary R P n)
    (omegaBoundary_mem_cycles R P n)

@[simp] theorem coe_omegaToCycles (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) (x : omegaSubmodule R P (n + 1)) :
    (omegaToCycles R P n x : omegaSubmodule R P n) = omegaBoundary R P n x := rfl

/-- Boundary submodule $B_n(\Pi; R) \le Z_n(\Pi; R)$. -/
noncomputable def boundariesSubmodule (R : Type*) [CommRing R] {V : Type*}
    (P : PathComplex V) (n : ℕ) : Submodule R (cyclesSubmodule R P n) :=
  LinearMap.range (omegaToCycles R P n)

/-- Regular path homology $H_n(\Pi; R) = Z_n(\Pi; R) / B_n(\Pi; R)$. -/
abbrev pathHomology (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    Type _ :=
  cyclesSubmodule R P n ⧸ boundariesSubmodule R P n

/-- Induced linear map on $\Omega_n$ from a path-complex morphism `f : P₁.Hom P₂`. -/
noncomputable def omegaMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ) :
    omegaSubmodule R P₁ n →ₗ[R] omegaSubmodule R P₂ n where
  toFun x := ⟨regChainMap R f.mapVerts n x.1, by
    cases n with
    | zero => exact regChainMap_mem_allowedRegSubmodule R f 0 x.2
    | succ m =>
      refine ⟨regChainMap_mem_allowedRegSubmodule R f (m + 1) x.2.1, ?_⟩
      change regBoundary R W m (regChainMap R f.mapVerts (m + 1) x.1) ∈ allowedRegSubmodule R P₂ m
      have hcomm := LinearMap.congr_fun (regBoundary_comp_regChainMap R f.mapVerts m) x.1
      simp only [LinearMap.comp_apply] at hcomm
      rw [hcomm]
      exact regChainMap_mem_allowedRegSubmodule R f m x.2.2⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp] theorem coe_omegaMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ)
    (x : omegaSubmodule R P₁ n) :
    (omegaMap R f n x : RegChain R W n) = regChainMap R f.mapVerts n x.1 := rfl

@[simp] theorem omegaMap_id (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V) (n : ℕ) :
    omegaMap R (PathComplex.Hom.id P) n = LinearMap.id := by
  ext x; simp

theorem omegaMap_comp (R : Type*) [CommRing R] {U V W : Type*}
    {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (g : P₂.Hom P₃) (f : P₁.Hom P₂) (n : ℕ) :
    omegaMap R (g.comp f) n = (omegaMap R g n).comp (omegaMap R f n) := by
  ext x; simp [regChainMap_comp]

theorem omegaBoundary_comp_omegaMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ) :
    (omegaBoundary R P₂ n).comp (omegaMap R f (n + 1)) =
      (omegaMap R f n).comp (omegaBoundary R P₁ n) := by
  ext x
  exact congrArg (fun c : RegChain R W n ↦ c _)
    (LinearMap.congr_fun (regBoundary_comp_regChainMap R f.mapVerts n) x.1)

/-- Induced linear map on cycles $Z_n(P_1; R) \to Z_n(P_2; R)$. -/
noncomputable def cyclesMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ) :
    cyclesSubmodule R P₁ n →ₗ[R] cyclesSubmodule R P₂ n where
  toFun z := ⟨omegaMap R f n z.1, by
    cases n with
    | zero => exact Submodule.mem_top
    | succ m =>
      rw [cyclesSubmodule_succ, LinearMap.mem_ker]
      have hz := LinearMap.mem_ker.mp z.2
      have hc := LinearMap.congr_fun (omegaBoundary_comp_omegaMap R f m) z.1
      simp only [LinearMap.comp_apply] at hc
      rw [hc, hz, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul _ r x.1)

@[simp] theorem coe_cyclesMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ)
    (z : cyclesSubmodule R P₁ n) :
    (cyclesMap R f n z : omegaSubmodule R P₂ n) = omegaMap R f n z.1 := rfl

/-- Boundary submodules map into boundary submodules under `cyclesMap`. -/
theorem cyclesMap_boundaries_le (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ) :
    boundariesSubmodule R P₁ n ≤ (boundariesSubmodule R P₂ n).comap (cyclesMap R f n) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨omegaMap R f (n + 1) x, ?_⟩
  apply Subtype.ext
  change omegaBoundary R P₂ n (omegaMap R f (n + 1) x) =
    omegaMap R f n (omegaBoundary R P₁ n x)
  exact LinearMap.congr_fun (omegaBoundary_comp_omegaMap R f n) x

/-- Induced linear map on regular path homology $H_n(f) : H_n(P_1; R) \to H_n(P_2; R)$. -/
noncomputable def pathHomologyMap (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ) :
    pathHomology R P₁ n →ₗ[R] pathHomology R P₂ n :=
  Submodule.mapQ _ _ (cyclesMap R f n) (cyclesMap_boundaries_le R f n)

@[simp] theorem pathHomologyMap_mk (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (f : P₁.Hom P₂) (n : ℕ)
    (z : cyclesSubmodule R P₁ n) :
    pathHomologyMap R f n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (cyclesMap R f n z) :=
  Submodule.mapQ_apply _ _ _ z

@[simp] theorem pathHomologyMap_id (R : Type*) [CommRing R] {V : Type*} (P : PathComplex V)
    (n : ℕ) :
    pathHomologyMap R (PathComplex.Hom.id P) n = LinearMap.id := by
  refine LinearMap.ext fun q ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H z => simp [cyclesMap]

theorem pathHomologyMap_comp (R : Type*) [CommRing R] {U V W : Type*}
    {P₁ : PathComplex U} {P₂ : PathComplex V} {P₃ : PathComplex W}
    (g : P₂.Hom P₃) (f : P₁.Hom P₂) (n : ℕ) :
    pathHomologyMap R (g.comp f) n = (pathHomologyMap R g n).comp (pathHomologyMap R f n) := by
  rw [pathHomologyMap, pathHomologyMap, pathHomologyMap, ← Submodule.mapQ_comp]
  congr 1
  ext z
  simp [omegaMap_comp]

/-- Linear isomorphism $H_n(P_1; R) \simeq_R H_n(P_2; R)$ induced by `e : P₁.Iso P₂`. -/
noncomputable def pathHomologyIso (R : Type*) [CommRing R] {V W : Type*}
    {P₁ : PathComplex V} {P₂ : PathComplex W} (e : P₁.Iso P₂) (n : ℕ) :
    pathHomology R P₁ n ≃ₗ[R] pathHomology R P₂ n :=
  LinearEquiv.ofLinearMap (pathHomologyMap R e.hom n) (pathHomologyMap R e.inv n)
    (by rw [← pathHomologyMap_comp, e.hom_comp_inv, pathHomologyMap_id])
    (by rw [← pathHomologyMap_comp, e.inv_comp_hom, pathHomologyMap_id])

/-- Regular path homology functor $H_n(-; R) : \mathcal{P} \to \mathrm{Mod}_R$. -/
noncomputable def pathHomologyFunctor (R : Type v) [CommRing R] (n : ℕ) :
    PathComplexCat.{u} ⥤ ModuleCat.{max u v} R where
  obj X := ModuleCat.of R (pathHomology R X.complex n)
  map f := ModuleCat.ofHom (pathHomologyMap R f n)
  map_id X := by
    apply ModuleCat.hom_ext
    exact pathHomologyMap_id R X.complex n
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact pathHomologyMap_comp R g f n

section RankNullityAndVanishing

/-- If $\Omega_n(P; R) = \bot$, then $H_n(P; R)$ is a subsingleton. -/
theorem subsingleton_pathHomology_of_omega_eq_bot {R : Type*} [CommRing R] {V : Type*}
    {P : PathComplex V} {n : ℕ} (h : omegaSubmodule R P n = ⊥) :
    Subsingleton (pathHomology R P n) := by
  have hsubOmega : Subsingleton (omegaSubmodule R P n) := h ▸ inferInstance
  have hsubCyc : Subsingleton (cyclesSubmodule R P n) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  exact Quot.Subsingleton

/-- If $\mathcal{R}_n^{\mathrm{reg}}(P; R) = \bot$, then $H_n(P; R)$ is a subsingleton. -/
theorem subsingleton_pathHomology_of_allowed_eq_bot {R : Type*} [CommRing R] {V : Type*}
    {P : PathComplex V} {n : ℕ} (h : allowedRegSubmodule R P n = ⊥) :
    Subsingleton (pathHomology R P n) := by
  refine subsingleton_pathHomology_of_omega_eq_bot (eq_bot_iff.mpr fun x hx ↦ ?_)
  cases n with
  | zero => exact h ▸ hx
  | succ m => exact h ▸ hx.1

section FieldFinite
variable {K : Type*} [Field K] {V : Type*}

/-- Dimension of $\mathcal{R}_n^{\mathrm{reg}}(P; K)$ equals the number of allowed regular
`n`-paths on a finite vertex set `V`. -/
theorem finrank_allowedRegSubmodule [Finite V] (P : PathComplex V) (n : ℕ) :
    Module.finrank K (allowedRegSubmodule K P n) =
      Set.ncard { p : RegPath V n | p.1 ∈ P.paths n } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let s : Set (RegPath V n) := { p | p.1 ∈ P.paths n }
  have heq : allowedRegSubmodule K P n = Finsupp.supported K K s := rfl
  rw [heq, (Finsupp.supportedEquivFinsupp (M := K) (R := K) s).finrank_eq,
    Module.finrank_finsupp_self, Set.ncard_eq_toFinset_card']
  change Fintype.card s = (Set.toFinset s).card
  rw [Set.toFinset_card]

/-- Finite-dimensional rank-nullity relation at degree `0`:
$\dim H_0(P; K) + \mathrm{rk}(\partial_0) = \dim \Omega_0(P; K)$. -/
theorem finrank_pathHomology_zero [Finite V] (P : PathComplex V) :
    Module.finrank K (pathHomology K P 0) +
        Module.finrank K (LinearMap.range (omegaBoundary K P 0)) =
      Module.finrank K (omegaSubmodule K P 0) := by
  have h1 := (boundariesSubmodule K P 0).finrank_quotient_add_finrank
  have htop : Module.finrank K (cyclesSubmodule K P 0) = Module.finrank K (omegaSubmodule K P 0) :=
    (Submodule.topEquiv).finrank_eq
  have hbd : Module.finrank K (boundariesSubmodule K P 0) =
      Module.finrank K (LinearMap.range (omegaBoundary K P 0)) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
      (LinearMap.codRestrict (LinearMap.range (omegaBoundary K P 0))
        (Submodule.subtype (cyclesSubmodule K P 0) |>.comp
          (Submodule.subtype (boundariesSubmodule K P 0)))
        fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, congrArg Subtype.val hx⟩)
      (LinearMap.codRestrict (boundariesSubmodule K P 0)
        (LinearMap.codRestrict (cyclesSubmodule K P 0)
          (Submodule.subtype (LinearMap.range (omegaBoundary K P 0)))
          fun _ ↦ Submodule.mem_top)
        fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩)
      (by ext x; rfl) (by ext x; rfl))
  linarith

/-- Finite-dimensional rank-nullity relation at degree `n + 1`:
$\dim H_{n + 1}(P; K) + \mathrm{rk}(\partial_{n + 1}) + \mathrm{rk}(\partial_n) =
\dim \Omega_{n + 1}(P; K)$. -/
theorem finrank_pathHomology_succ [Finite V] (P : PathComplex V) (n : ℕ) :
    Module.finrank K (pathHomology K P (n + 1)) +
        Module.finrank K (LinearMap.range (omegaBoundary K P (n + 1))) +
        Module.finrank K (LinearMap.range (omegaBoundary K P n)) =
      Module.finrank K (omegaSubmodule K P (n + 1)) := by
  have hquot := (boundariesSubmodule K P (n + 1)).finrank_quotient_add_finrank
  have hrk := (omegaBoundary K P n).finrank_range_add_finrank_ker
  have hcyc : Module.finrank K (cyclesSubmodule K P (n + 1)) =
      Module.finrank K (LinearMap.ker (omegaBoundary K P n)) := rfl
  have hbd : Module.finrank K (boundariesSubmodule K P (n + 1)) =
      Module.finrank K (LinearMap.range (omegaBoundary K P (n + 1))) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap
      (LinearMap.codRestrict (LinearMap.range (omegaBoundary K P (n + 1)))
        (Submodule.subtype (cyclesSubmodule K P (n + 1)) |>.comp
          (Submodule.subtype (boundariesSubmodule K P (n + 1))))
        fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, congrArg Subtype.val hx⟩)
      (LinearMap.codRestrict (boundariesSubmodule K P (n + 1))
        (LinearMap.codRestrict (cyclesSubmodule K P (n + 1))
          (Submodule.subtype (LinearMap.range (omegaBoundary K P (n + 1))))
          fun z ↦ by
            rw [cyclesSubmodule_succ, LinearMap.mem_ker]
            rcases z.2 with ⟨x, hx⟩
            have hz : z.1 = omegaBoundary K P (n + 1) x := hx.symm
            rw [Submodule.coe_subtype, hz]
            exact LinearMap.congr_fun (omegaBoundary_comp_omegaBoundary K P n) x)
        fun ⟨_, ⟨x, hx⟩⟩ ↦ ⟨x, Subtype.ext hx⟩)
      (by ext x; rfl) (by ext x; rfl))
  linarith

/-- Linear equivalence $H_n(P; K) \simeq_K K^d$ from `finrank = d`. -/
theorem pathHomology_equiv_of_finrank_eq [Finite V] (P : PathComplex V) (n d : ℕ)
    (h : Module.finrank K (pathHomology K P n) = d) :
    Nonempty (pathHomology K P n ≃ₗ[K] (Fin d → K)) := by
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- Linear equivalence $H_n(P; K) \simeq_K K$ from `finrank = 1`. -/
theorem pathHomology_equiv_self_of_finrank_eq_one (P : PathComplex V) (n : ℕ)
    (h : Module.finrank K (pathHomology K P n) = 1) :
    Nonempty (pathHomology K P n ≃ₗ[K] K) :=
  (Module.nonempty_linearEquiv_of_finrank_eq_one h).map LinearEquiv.symm

/-- Vanishing of $H_n(P; K)$ from `finrank = 0`. -/
theorem subsingleton_pathHomology_of_finrank_eq_zero [Finite V] (P : PathComplex V) (n : ℕ)
    (h : Module.finrank K (pathHomology K P n) = 0) :
    Subsingleton (pathHomology K P n) :=
  Module.finrank_zero_iff.mp h

/-- For any spanning path complex $P$ on a nonempty finite vertex set `V` whose regular 1-paths
form a weakly connected relation, $H_0(P; K)$ has dimension `1`. -/
theorem finrank_pathHomology_zero_eq_one_of_connected [Finite V] [Nonempty V] (P : PathComplex V)
    (h0 : P.paths 0 = Set.univ)
    (hconn : ∀ u v : V,
      Relation.ReflTransGen (Relation.SymmGen fun a b : V ↦ a ≠ b ∧ ![a, b] ∈ P.paths 1) u v) :
    Module.finrank K (pathHomology K P 0) = 1 := by
  classical
  let aug : omegaSubmodule K P 0 →ₗ[K] K :=
    { toFun := fun x ↦ x.1.sum (fun _ r ↦ r)
      map_add' := fun x y ↦ Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      map_smul' := fun c x ↦ by
        change ((c • x.1).sum fun _ r ↦ r) = c • (x.1.sum fun _ r ↦ r)
        simp only [Finsupp.sum, smul_eq_mul, Finsupp.coe_smul, Pi.smul_apply]
        rw [Finset.sum_subset (Finsupp.support_smul (b := c) (g := x.1)) fun a _ ha ↦ by
          rw [Finsupp.mem_support_iff, not_not] at ha
          have hha : c * x.1 a = 0 := ha
          rw [hha]]
        rw [← Finset.mul_sum] }
  have haug_surj : Function.Surjective aug := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    intro c
    let p₀ : RegPath V 0 := ⟨fun _ ↦ v₀, isRegularPath_zero _⟩
    refine ⟨⟨Finsupp.single p₀ c, single_mem_allowedRegSubmodule K P (h0 ▸ Set.mem_univ _) c⟩, ?_⟩
    change (Finsupp.single p₀ c).sum (fun _ r ↦ r) = c
    simp
  have hrange_eq_ker : LinearMap.range (omegaBoundary K P 0) = LinearMap.ker aug := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      change (regBoundary K V 0 x.1).sum (fun _ r ↦ r) = 0
      rw [← Finsupp.sum_single x.1]
      have hsum_single : ∀ p : RegPath V 1, ∀ r : K,
          (regBoundary K V 0 (Finsupp.single p r)).sum (fun _ s ↦ s) = 0 := by
        intro p r
        rw [regBoundary_single, allBoundary_single]
        have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        rw [hfin, Finset.sum_pair (by decide)]
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
        rw [map_add]
        have ht0 : toRegChain K V 0 (r • Finsupp.single (facePath 0 p.1) (1 : K)) =
            Finsupp.single ⟨facePath 0 p.1, isRegularPath_zero _⟩ r := by
          rw [map_smul, toRegChain_single, dite_eq_left (isRegularPath_zero _),
            Finsupp.smul_single, smul_eq_mul, mul_one]
        have ht1 : toRegChain K V 0 (-r • Finsupp.single (facePath 1 p.1) (1 : K)) =
            Finsupp.single ⟨facePath 1 p.1, isRegularPath_zero _⟩ (-r) := by
          rw [map_smul, toRegChain_single, dite_eq_left (isRegularPath_zero _),
            Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [ht0, ht1, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, add_neg_cancel]
      change (regBoundary K V 0 (∑ p ∈ x.1.support, Finsupp.single p (x.1 p))).sum (fun _ s ↦ s) =
        0
      rw [map_sum]
      induction x.1.support using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          hsum_single a (x.1 a), zero_add, ih]
    · intro y hy
      rw [LinearMap.mem_ker] at hy
      obtain ⟨v₀⟩ := ‹Nonempty V›
      let e (v : V) : omegaSubmodule K P 0 :=
        ⟨Finsupp.single ⟨fun _ ↦ v, isRegularPath_zero _⟩ 1,
          single_mem_allowedRegSubmodule K P (h0 ▸ Set.mem_univ _) 1⟩
      have hdiff_range : ∀ u v : V, e v - e u ∈ LinearMap.range (omegaBoundary K P 0) := by
        have hadj_range : ∀ a b : V, (a ≠ b ∧ ![a, b] ∈ P.paths 1) →
            e b - e a ∈ LinearMap.range (omegaBoundary K P 0) := by
          rintro a b ⟨hab, hp⟩
          let q : Fin 2 → V := ![a, b]
          have hqreg : IsRegularPath q := by
            intro k; fin_cases k; exact hab
          have hqmem : Finsupp.single ⟨q, hqreg⟩ (1 : K) ∈ omegaSubmodule K P 1 := by
            refine ⟨single_mem_allowedRegSubmodule K P hp 1, ?_⟩
            change regBoundary K V 0 (Finsupp.single ⟨q, hqreg⟩ (1 : K)) ∈
              allowedRegSubmodule K P 0
            rw [mem_allowedRegSubmodule_iff]
            intro r _
            rw [h0]; exact Set.mem_univ _
          refine ⟨⟨Finsupp.single ⟨q, hqreg⟩ 1, hqmem⟩, Subtype.ext ?_⟩
          simp only [coe_omegaBoundary, regBoundary_single, allBoundary_single]
          have hfin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [hfin, Finset.sum_pair (by decide), map_add, map_smul, map_smul, toRegChain_single,
            toRegChain_single, dite_eq_left (isRegularPath_zero _),
            dite_eq_left (isRegularPath_zero _)]
          have hf0 : facePath 0 q = fun _ ↦ b := by ext i; fin_cases i; rfl
          have hf1 : facePath 1 q = fun _ ↦ a := by ext i; fin_cases i; rfl
          simp only [Fin.val_zero, pow_zero, one_mul, one_smul, Fin.val_one, pow_one,
            neg_one_mul, neg_smul]
          rw [hf0, hf1, sub_eq_add_neg]
          rfl
        intro u v
        have hreach : Relation.ReflTransGen
            (Relation.SymmGen fun a b : V ↦ a ≠ b ∧ ![a, b] ∈ P.paths 1) u v := hconn u v
        induction hreach with
        | refl => rw [sub_self]; exact zero_mem _
        | tail _ hxy ih =>
          rcases hxy with hxy | hyx
          · convert add_mem (hadj_range _ _ hxy) ih using 1; abel
          · have hsub := (LinearMap.range (omegaBoundary K P 0)).neg_mem (hadj_range _ _ hyx)
            convert add_mem hsub ih using 1; abel
      have hy_eq : y = ∑ p ∈ y.1.support, y.1 p • (e (p.1 0) - e v₀) := by
        apply Subtype.ext
        have hsum_coef : ∑ p ∈ y.1.support, y.1 p = 0 := hy
        have h1 : y.1 = ∑ p ∈ y.1.support, Finsupp.single p (y.1 p) := y.1.sum_single.symm
        have h2 : ∑ p ∈ y.1.support, y.1 p • (e (p.1 0) - e v₀).1 =
            (∑ p ∈ y.1.support, y.1 p • (e (p.1 0)).1) -
              (∑ p ∈ y.1.support, y.1 p) • (e v₀).1 := by
          simp only [Submodule.coe_sub, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
        rw [Submodule.coe_sum]
        conv_rhs => enter [2, p]; rw [Submodule.coe_smul]
        rw [h2, hsum_coef, zero_smul, sub_zero]
        conv_lhs => rw [h1]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hp_eq : p = ⟨fun _ ↦ p.1 0, isRegularPath_zero _⟩ := by
          ext i; fin_cases i; rfl
        have hval : y.1 p = y.1 ⟨fun _ ↦ p.1 0, isRegularPath_zero _⟩ := congrArg y.1 hp_eq
        calc Finsupp.single p (y.1 p)
            = y.1 p • Finsupp.single p (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
          _ = y.1 ⟨fun _ ↦ p.1 0, isRegularPath_zero _⟩ •
                Finsupp.single ⟨fun _ ↦ p.1 0, isRegularPath_zero _⟩ (1 : K) := by
            conv_lhs => rw [hp_eq]
          _ = y.1 p • (e (p.1 0)).1 := by rw [← hval]
      rw [hy_eq]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (hdiff_range v₀ (p.1 0))
  have hrk_aug : Module.finrank K (LinearMap.range aug) = 1 := by
    rw [LinearMap.range_eq_top.mpr haug_surj, finrank_top, Module.finrank_self]
  have hnull_aug := aug.finrank_range_add_finrank_ker
  have hnull_bd := finrank_pathHomology_zero (K := K) P
  rw [← hrange_eq_ker, hrk_aug] at hnull_aug
  linarith

end FieldFinite

end RankNullityAndVanishing

end RegularPathHomology

end Papers.arxiv_2109_09842
