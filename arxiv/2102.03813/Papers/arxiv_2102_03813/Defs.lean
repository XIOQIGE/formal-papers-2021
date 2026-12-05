module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikramaditya Sahu, "A characterization of
   the planes meeting a hyperbolic quadric of $\PG(3,q)$ in a conic", arXiv:2102.03813,
   https://arxiv.org/abs/2102.03813. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.HyperbolicQuadric
public import PaperLib.LinearAlgebra.Projectivization.PlanarConic

/-!
# Definitions and Projective Space Incidence API in $\mathrm{PG}(3, q)$

Core definitions and finite projective incidence counting for `arXiv:2102.03813v1`
(*A characterization of the planes meeting a hyperbolic quadric of $\mathrm{PG}(3,q)$ in a conic*,
Bikramaditya Sahu), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2102_03813.planes`, `Papers.arxiv_2102_03813.lines`:
  projective planes (`finrank = 3`) and projective lines (`finrank = 2`) in `ℙ K V`.
- `Papers.arxiv_2102_03813.planesThroughPoint`,
  `Papers.arxiv_2102_03813.planesThroughLine`:
  subfamilies of planes in `𝒮` passing through a given point or containing a given line.
- `Papers.arxiv_2102_03813.PointPlaneProperty`,
  `Papers.arxiv_2102_03813.LinePlaneProperty`:
  incidence hypotheses `(P1)` and `(P2)` of the main characterization theorem.
- `Papers.arxiv_2102_03813.blackPoints`, `Papers.arxiv_2102_03813.whitePoints`,
  `Papers.arxiv_2102_03813.tangentPlanes`, `Papers.arxiv_2102_03813.blackLines`,
  `Papers.arxiv_2102_03813.planeBlackMultiplicity`,
  `Papers.arxiv_2102_03813.secantPlanes`:
  black and white point sets, tangent planes (`planes \ 𝒮`), black lines, the plane-blackness
  parameter `r`, and the family of secant planes meeting `𝒬 ⊆ ℙ K V` in an irreducible conic.
- Finite incidence and cardinality lemmas in $\mathrm{PG}(3, q)$ (`Module.finrank F V = 4`):
  point and plane counts `q^3 + q^2 + q + 1`, points per plane `q^2 + q + 1`, points per line
  `q + 1`, planes through a point `q^2 + q + 1`, planes through a line `q + 1`, meet of two
  distinct planes, meet of a non-incident line and plane, and join/meet of lines in
  $\mathrm{PG}(3, q)$.

## Source correspondence

- `main.tex` (`arXiv:2102.03813v1`):
  - Section 1 (`main.tex` L40, `` L44–51): `planes`, `lines`, `planesThroughPoint`,
    `planesThroughLine`, `PointPlaneProperty`, `LinePlaneProperty`, `secantPlanes`.
  - Section 2 (`main.tex` L55, L108–111, L180): `blackPoints`, `whitePoints`,
    `planeBlackMultiplicity`, `tangentPlanes`.
  - Section 3 (`main.tex` L209): `blackLines`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_03813

open Projectivization
open scoped LinearAlgebra.Projectivization

/-! ### 1. Subspace families and incidence predicates -/

section Definitions

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

variable (K V) in
/-- The set of projective planes (`Module.finrank K π.submodule = 3`) in `ℙ K V`. -/
def planes : Set (Projectivization.Subspace K V) :=
  {π : Projectivization.Subspace K V | Module.finrank K π.submodule = 3}

variable (K V) in
/-- Definitional unfolding of `planes`. -/
theorem planes_def :
    planes K V = {π : Projectivization.Subspace K V | Module.finrank K π.submodule = 3} := by rfl

@[simp, grind =]
theorem mem_planes_iff {π : Projectivization.Subspace K V} :
    π ∈ planes K V ↔ Module.finrank K π.submodule = 3 := by rfl

variable (K V) in
/-- The set of projective lines (`Module.finrank K l.submodule = 2`) in `ℙ K V`. -/
def lines : Set (Projectivization.Subspace K V) :=
  {l : Projectivization.Subspace K V | Module.finrank K l.submodule = 2}

variable (K V) in
/-- Definitional unfolding of `lines`. -/
theorem lines_def :
    lines K V = {l : Projectivization.Subspace K V | Module.finrank K l.submodule = 2} := by rfl

@[simp, grind =]
theorem mem_lines_iff {l : Projectivization.Subspace K V} :
    l ∈ lines K V ↔ Module.finrank K l.submodule = 2 := by rfl

/-- The set of members of a subspace family `𝒮` passing through a point `x : ℙ K V`. -/
def planesThroughPoint (𝒮 : Set (Projectivization.Subspace K V)) (x : ℙ K V) :
    Set (Projectivization.Subspace K V) :=
  {π ∈ 𝒮 | x ∈ π}

/-- Definitional unfolding of `planesThroughPoint`. -/
theorem planesThroughPoint_def (𝒮 : Set (Projectivization.Subspace K V)) (x : ℙ K V) :
    planesThroughPoint 𝒮 x = {π ∈ 𝒮 | x ∈ π} := by rfl

@[simp, grind =]
theorem mem_planesThroughPoint_iff {𝒮 : Set (Projectivization.Subspace K V)} {x : ℙ K V}
    {π : Projectivization.Subspace K V} :
    π ∈ planesThroughPoint 𝒮 x ↔ π ∈ 𝒮 ∧ x ∈ π := by rfl

/-- The set of members of a subspace family `𝒮` containing a projective subspace `l`. -/
def planesThroughLine (𝒮 : Set (Projectivization.Subspace K V))
    (l : Projectivization.Subspace K V) : Set (Projectivization.Subspace K V) :=
  {π ∈ 𝒮 | l ≤ π}

/-- Definitional unfolding of `planesThroughLine`. -/
theorem planesThroughLine_def (𝒮 : Set (Projectivization.Subspace K V))
    (l : Projectivization.Subspace K V) :
    planesThroughLine 𝒮 l = {π ∈ 𝒮 | l ≤ π} := by rfl

@[simp, grind =]
theorem mem_planesThroughLine_iff {𝒮 : Set (Projectivization.Subspace K V)}
    {l π : Projectivization.Subspace K V} :
    π ∈ planesThroughLine 𝒮 l ↔ π ∈ 𝒮 ∧ l ≤ π := by rfl

/-- Incidence property `(P1)` for a family `𝒮` of planes in $\mathrm{PG}(3, q)$: every point of
`ℙ K V` lies on `q^2 - q` or `q^2` members of `𝒮`, where `q = Nat.card K`. -/
def PointPlaneProperty (𝒮 : Set (Projectivization.Subspace K V)) : Prop :=
  ∀ x : ℙ K V,
    (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K ∨
      (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2

/-- Definitional unfolding of `PointPlaneProperty`. -/
theorem pointPlaneProperty_def (𝒮 : Set (Projectivization.Subspace K V)) :
    PointPlaneProperty 𝒮 =
      (∀ x : ℙ K V,
        (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K ∨
          (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2) := by rfl

@[simp, grind =]
theorem pointPlaneProperty_iff {𝒮 : Set (Projectivization.Subspace K V)} :
    PointPlaneProperty 𝒮 ↔
      ∀ x : ℙ K V,
        (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K ∨
          (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 := by rfl

/-- Incidence property `(P2)` for a family `𝒮` of planes in $\mathrm{PG}(3, q)$: every line of
`ℙ K V` lies on `0`, `q - 1`, `q`, or `q + 1` members of `𝒮`, where `q = Nat.card K`. -/
def LinePlaneProperty (𝒮 : Set (Projectivization.Subspace K V)) : Prop :=
  ∀ l : Projectivization.Subspace K V, Module.finrank K l.submodule = 2 →
    (planesThroughLine 𝒮 l).ncard ∈
      ({0, Nat.card K - 1, Nat.card K, Nat.card K + 1} : Set ℕ)

/-- Definitional unfolding of `LinePlaneProperty`. -/
theorem linePlaneProperty_def (𝒮 : Set (Projectivization.Subspace K V)) :
    LinePlaneProperty 𝒮 =
      (∀ l : Projectivization.Subspace K V, Module.finrank K l.submodule = 2 →
        (planesThroughLine 𝒮 l).ncard ∈
          ({0, Nat.card K - 1, Nat.card K, Nat.card K + 1} : Set ℕ)) := by rfl

@[simp, grind =]
theorem linePlaneProperty_iff {𝒮 : Set (Projectivization.Subspace K V)} :
    LinePlaneProperty 𝒮 ↔
      ∀ l : Projectivization.Subspace K V, Module.finrank K l.submodule = 2 →
        (planesThroughLine 𝒮 l).ncard ∈
          ({0, Nat.card K - 1, Nat.card K, Nat.card K + 1} : Set ℕ) := by rfl

/-- The set `B` of *black points* with respect to `𝒮`: points lying on `q^2 - q` planes of `𝒮`. -/
def blackPoints (𝒮 : Set (Projectivization.Subspace K V)) : Set (ℙ K V) :=
  {x : ℙ K V | (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K}

/-- Definitional unfolding of `blackPoints`. -/
theorem blackPoints_def (𝒮 : Set (Projectivization.Subspace K V)) :
    blackPoints 𝒮 =
      {x : ℙ K V | (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K} := by rfl

@[simp, grind =]
theorem mem_blackPoints_iff {𝒮 : Set (Projectivization.Subspace K V)} {x : ℙ K V} :
    x ∈ blackPoints 𝒮 ↔
      (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 - Nat.card K := by rfl

/-- The set of *white points* with respect to `𝒮`: points lying on `q^2` planes of `𝒮`. -/
def whitePoints (𝒮 : Set (Projectivization.Subspace K V)) : Set (ℙ K V) :=
  {x : ℙ K V | (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2}

/-- Definitional unfolding of `whitePoints`. -/
theorem whitePoints_def (𝒮 : Set (Projectivization.Subspace K V)) :
    whitePoints 𝒮 = {x : ℙ K V | (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2} := by rfl

@[simp, grind =]
theorem mem_whitePoints_iff {𝒮 : Set (Projectivization.Subspace K V)} {x : ℙ K V} :
    x ∈ whitePoints 𝒮 ↔ (planesThroughPoint 𝒮 x).ncard = Nat.card K ^ 2 := by rfl

/-- The set of *tangent planes* with respect to `𝒮`: planes of `ℙ K V` (`finrank = 3`) not
belonging to `𝒮`. -/
def tangentPlanes (𝒮 : Set (Projectivization.Subspace K V)) :
    Set (Projectivization.Subspace K V) :=
  {π : Projectivization.Subspace K V | Module.finrank K π.submodule = 3 ∧ π ∉ 𝒮}

/-- Definitional unfolding of `tangentPlanes`. -/
theorem tangentPlanes_def (𝒮 : Set (Projectivization.Subspace K V)) :
    tangentPlanes 𝒮 =
      {π : Projectivization.Subspace K V | Module.finrank K π.submodule = 3 ∧ π ∉ 𝒮} := by rfl

@[simp, grind =]
theorem mem_tangentPlanes_iff {𝒮 : Set (Projectivization.Subspace K V)}
    {π : Projectivization.Subspace K V} :
    π ∈ tangentPlanes 𝒮 ↔ Module.finrank K π.submodule = 3 ∧ π ∉ 𝒮 := by rfl

/-- `tangentPlanes 𝒮` equals the set difference `planes K V \ 𝒮`. -/
theorem tangentPlanes_eq_sdiff (𝒮 : Set (Projectivization.Subspace K V)) :
    tangentPlanes 𝒮 = planes K V \ 𝒮 := by rfl

/-- The set of *black lines* with respect to `𝒮`: projective lines (`finrank = 2`) all of whose
points belong to `blackPoints 𝒮`. -/
def blackLines (𝒮 : Set (Projectivization.Subspace K V)) :
    Set (Projectivization.Subspace K V) :=
  {l : Projectivization.Subspace K V |
    Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ blackPoints 𝒮}

/-- Definitional unfolding of `blackLines`. -/
theorem blackLines_def (𝒮 : Set (Projectivization.Subspace K V)) :
    blackLines 𝒮 =
      {l : Projectivization.Subspace K V |
        Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ blackPoints 𝒮} := by rfl

@[simp, grind =]
theorem mem_blackLines_iff {𝒮 : Set (Projectivization.Subspace K V)}
    {l : Projectivization.Subspace K V} :
    l ∈ blackLines 𝒮 ↔
      Module.finrank K l.submodule = 2 ∧ (l : Set (ℙ K V)) ⊆ blackPoints 𝒮 := by rfl

/-- The multiplicity parameter `r = (q^3 - |𝒮|) / q`, which equals the quotient `b_π / (q + 1)`
of the constant black-point count in any plane `π ∈ 𝒮` when `(P1)` holds on a nonempty family of
planes in $\mathrm{PG}(3, q)$. -/
noncomputable def planeBlackMultiplicity (𝒮 : Set (Projectivization.Subspace K V)) : ℕ :=
  (Nat.card K ^ 3 - 𝒮.ncard) / Nat.card K

/-- Definitional unfolding of `planeBlackMultiplicity`. -/
theorem planeBlackMultiplicity_def (𝒮 : Set (Projectivization.Subspace K V)) :
    planeBlackMultiplicity 𝒮 = (Nat.card K ^ 3 - 𝒮.ncard) / Nat.card K := by rfl

end Definitions

section SecantPlanes

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The family of *secant planes* to a point set `𝒬 ⊆ ℙ K V`: planes `π` (`finrank = 3`) meeting
`𝒬` in an irreducible conic in `π`. -/
def secantPlanes (𝒬 : Set (ℙ K V)) : Set (Projectivization.Subspace K V) :=
  {π : Projectivization.Subspace K V |
    Module.finrank K π.submodule = 3 ∧ IsIrreducibleConicInPlane π ((π : Set (ℙ K V)) ∩ 𝒬)}

/-- Definitional unfolding of `secantPlanes`. -/
theorem secantPlanes_def (𝒬 : Set (ℙ K V)) :
    secantPlanes 𝒬 =
      {π : Projectivization.Subspace K V |
        Module.finrank K π.submodule = 3 ∧
          IsIrreducibleConicInPlane π ((π : Set (ℙ K V)) ∩ 𝒬)} := by rfl

@[simp, grind =]
theorem mem_secantPlanes_iff {𝒬 : Set (ℙ K V)} {π : Projectivization.Subspace K V} :
    π ∈ secantPlanes 𝒬 ↔
      Module.finrank K π.submodule = 3 ∧
        IsIrreducibleConicInPlane π ((π : Set (ℙ K V)) ∩ 𝒬) := by rfl

/-- Since `IsIrreducibleConicInPlane π C` already encodes `Module.finrank K π.submodule = 3`,
membership in `secantPlanes 𝒬` is equivalent to `IsIrreducibleConicInPlane π (π ∩ 𝒬)`. -/
theorem mem_secantPlanes_iff_isIrreducibleConicInPlane {𝒬 : Set (ℙ K V)}
    {π : Projectivization.Subspace K V} :
    π ∈ secantPlanes 𝒬 ↔ IsIrreducibleConicInPlane π ((π : Set (ℙ K V)) ∩ 𝒬) := by
  rw [mem_secantPlanes_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every secant plane has underlying vector dimension `3`. -/
theorem secantPlanes_subset_planes (𝒬 : Set (ℙ K V)) : secantPlanes 𝒬 ⊆ planes K V := by
  intro π hπ
  exact (mem_planes_iff).mpr ((mem_secantPlanes_iff.mp hπ).1)

end SecantPlanes

/-! ### 2. Subspace dimension and incidence geometry in 3-dimensional projective space -/

section SubspaceGeometry

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For two distinct planes `π ≠ σ` in a `4`-dimensional vector space `V`, their meet `π ⊓ σ` is
a projective line (`Module.finrank K (π ⊓ σ).submodule = 2`). -/
theorem finrank_inf_of_planes_ne (hV : Module.finrank K V = 4)
    {π σ : Projectivization.Subspace K V}
    (hπ : Module.finrank K π.submodule = 3) (hσ : Module.finrank K σ.submodule = 3)
    (hne : π ≠ σ) : Module.finrank K (π ⊓ σ).submodule = 2 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hsup_le : Module.finrank K ↥(π.submodule ⊔ σ.submodule) ≤ 4 :=
    (Submodule.finrank_le _).trans_eq hV
  have hnot_le : ¬ π.submodule ≤ σ.submodule := fun hle ↦
    hne (Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq hle (hπ.trans hσ.symm)))
  obtain ⟨v, hvπ, hvσ⟩ := Set.not_subset.mp hnot_le
  have hlt : Module.finrank K σ.submodule < Module.finrank K ↥(π.submodule ⊔ σ.submodule) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_right fun heq ↦ hvσ (heq ▸ Submodule.mem_sup_left hvπ))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq π.submodule σ.submodule
  rw [Projectivization.Subspace.submodule_inf]; omega

/-- For a line `l` (`finrank = 2`) and a plane `π` (`finrank = 3`) in a `4`-dimensional space `V`
with `¬ l ≤ π`, their meet `l ⊓ π` is a single projective point
(`Module.finrank K (l ⊓ π).submodule = 1`). -/
theorem finrank_inf_line_plane_of_not_le (hV : Module.finrank K V = 4)
    {l π : Projectivization.Subspace K V}
    (hl : Module.finrank K l.submodule = 2) (hπ : Module.finrank K π.submodule = 3)
    (hnot : ¬ l ≤ π) : Module.finrank K (l ⊓ π).submodule = 1 := by
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hsup_le : Module.finrank K ↥(l.submodule ⊔ π.submodule) ≤ 4 :=
    (Submodule.finrank_le _).trans_eq hV
  have hnot_sub : ¬ l.submodule ≤ π.submodule := fun hle ↦
    hnot (Projectivization.Subspace.submodule.map_rel_iff.mp hle)
  obtain ⟨v, hvl, hvπ⟩ := Set.not_subset.mp hnot_sub
  have hlt : Module.finrank K π.submodule < Module.finrank K ↥(l.submodule ⊔ π.submodule) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_of_ne le_sup_right fun heq ↦ hvπ (heq ▸ Submodule.mem_sup_left hvl))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l.submodule π.submodule
  rw [Projectivization.Subspace.submodule_inf]; omega

/-- Two distinct lines `l ≠ m` that share a point `x ∈ (l : Set (ℙ K V)) ∩ m` span a plane
(`Module.finrank K (l ⊔ m).submodule = 3`). -/
theorem finrank_sup_of_lines_ne_inter_nonempty {l m : Projectivization.Subspace K V}
    (hl : Module.finrank K l.submodule = 2) (hm : Module.finrank K m.submodule = 2)
    (hne : l ≠ m) (hinter : ((l : Set (ℙ K V)) ∩ m).Nonempty) :
    Module.finrank K (l ⊔ m).submodule = 3 := by
  have : Module.Finite K l.submodule := Module.finite_of_finrank_eq_succ hl
  have : Module.Finite K m.submodule := Module.finite_of_finrank_eq_succ hm
  obtain ⟨x, hxl, hxm⟩ := hinter
  have hx_le : x.submodule ≤ l.submodule ⊓ m.submodule :=
    le_inf ((Submodule.mem_projectivization_iff_submodule_le _ x).mp
        (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hxl))
      ((Submodule.mem_projectivization_iff_submodule_le _ x).mp
        (by simpa [Projectivization.Subspace.submodule.symm_apply_apply] using hxm))
  have hinf_ge : 1 ≤ Module.finrank K ↥(l.submodule ⊓ m.submodule) := by
    simpa [x.finrank_submodule] using Submodule.finrank_mono hx_le
  have hinf_lt : Module.finrank K ↥(l.submodule ⊓ m.submodule) < 2 := by
    by_contra! hge
    have hle : Module.finrank K ↥(l.submodule ⊓ m.submodule) ≤ 2 :=
      hl ▸ Submodule.finrank_mono inf_le_left
    have heq2 : Module.finrank K ↥(l.submodule ⊓ m.submodule) = 2 := le_antisymm hle hge
    have heq_l : l.submodule ⊓ m.submodule = l.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (heq2.trans hl.symm)
    have heq_m : l.submodule ⊓ m.submodule = m.submodule :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (heq2.trans hm.symm)
    exact hne (Projectivization.Subspace.submodule.injective (heq_l.symm.trans heq_m))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l.submodule m.submodule
  have hsup : (l ⊔ m).submodule = l.submodule ⊔ m.submodule :=
    Projectivization.Subspace.submodule.map_sup l m
  rw [hsup]; omega

/-- Any two lines `l, m ≤ π` contained in a plane `π` (`Module.finrank K π.submodule = 3`)
intersect in at least one point. -/
theorem nonempty_inter_of_lines_le_plane {π l m : Projectivization.Subspace K V}
    (hπ : Module.finrank K π.submodule = 3)
    (hl : Module.finrank K l.submodule = 2) (hm : Module.finrank K m.submodule = 2)
    (hlπ : l ≤ π) (hmπ : m ≤ π) : ((l : Set (ℙ K V)) ∩ m).Nonempty := by
  have : Module.Finite K π.submodule := Module.finite_of_finrank_eq_succ hπ
  have : Module.Finite K l.submodule := Module.finite_of_finrank_eq_succ hl
  have : Module.Finite K m.submodule := Module.finite_of_finrank_eq_succ hm
  have hsup_le : Module.finrank K ↥(l.submodule ⊔ m.submodule) ≤ 3 :=
    hπ ▸ Submodule.finrank_mono (sup_le (Projectivization.Subspace.submodule.monotone hlπ)
      (Projectivization.Subspace.submodule.monotone hmπ))
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq l.submodule m.submodule
  have hinf_pos : 1 ≤ Module.finrank K (l ⊓ m).submodule := by
    rw [Projectivization.Subspace.submodule_inf]; omega
  rw [Projectivization.Subspace.nonempty_inter_iff_inf_ne_bot]
  intro hbot
  rw [hbot, Projectivization.Subspace.submodule.map_bot, finrank_bot] at hinf_pos
  omega

/-- Two distinct lines `l ≠ m` meet in at most one point
(`((l : Set (ℙ K V)) ∩ m).Subsingleton`). -/
theorem subsingleton_inter_of_lines_ne {l m : Projectivization.Subspace K V}
    (hl : Module.finrank K l.submodule = 2) (hm : Module.finrank K m.submodule = 2)
    (hne : l ≠ m) : ((l : Set (ℙ K V)) ∩ m).Subsingleton := by
  intro x ⟨hxl, hxm⟩ y ⟨hyl, hym⟩
  by_contra hxy
  have hjl : l = joinLine x y :=
    eq_joinLine_of_mem_linePencil ⟨hxl, hl⟩ hyl (Ne.symm hxy)
  have hjm : m = joinLine x y :=
    eq_joinLine_of_mem_linePencil ⟨hxm, hm⟩ hym (Ne.symm hxy)
  exact hne (hjl.trans hjm.symm)

end SubspaceGeometry

/-! ### 3. Finite projective space counting in $\mathrm{PG}(3, q)$ -/

section FiniteCounting

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Every finite field has cardinality at least `2`. -/
theorem two_le_card_field : 2 ≤ Nat.card F := Finite.one_lt_card

/-- In a `4`-dimensional vector space `V` over a finite field `F`, both `ℙ F V` and
`Projectivization.Subspace F V` are finite types. -/
theorem finite_ambient_and_subspace (hV : Module.finrank F V = 4) :
    Finite (ℙ F V) ∧ Finite (Projectivization.Subspace F V) := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have : Finite V := Module.finite_of_finite F
  have hprod : Finite (ℙ F V × Fˣ) :=
    Finite.of_equiv {v : V // v ≠ 0} (Projectivization.nonZeroEquivProjectivizationProdUnits F V)
  have hP : Finite (ℙ F V) :=
    Finite.of_injective (fun p : ℙ F V ↦ (p, (1 : Fˣ))) (fun _ _ h ↦ (Prod.mk.inj h).1)
  exact ⟨hP, Finite.of_injective
    (fun L : Projectivization.Subspace F V ↦ (L : Set (ℙ F V))) SetLike.coe_injective⟩

/-- Total number of points in $\mathrm{PG}(3, q)$: `|ℙ F V| = q^3 + q^2 + q + 1`. -/
theorem ncard_univ_points (hV : Module.finrank F V = 4) :
    (Set.univ : Set (ℙ F V)).ncard =
      Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  rw [ncard_univ_eq_qSum, hV, qSum_succ, qSum_succ, qSum_succ, qSum_one, pow_one]; ring

/-- Number of points on any plane `π` (`finrank = 3`) in `ℙ F V`: `|π| = q^2 + q + 1`. -/
theorem ncard_plane_points (hV : Module.finrank F V = 4) {π : Projectivization.Subspace F V}
    (hπ : Module.finrank F π.submodule = 3) :
    (π : Set (ℙ F V)).ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  rw [ncard_subspace_eq_qSum, hπ, qSum_succ, qSum_succ, qSum_one, pow_one]; ring

/-- Number of points on any line `l` (`finrank = 2`) in `ℙ F V`: `|l| = q + 1`. -/
theorem ncard_line_points (hV : Module.finrank F V = 4) {l : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2) :
    (l : Set (ℙ F V)).ncard = Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  rw [ncard_subspace_eq_qSum, hl, qSum_succ, qSum_one, pow_one]; ring

/-- Total number of planes in $\mathrm{PG}(3, q)$: `|planes F V| = q^3 + q^2 + q + 1`. -/
theorem ncard_planes (hV : Module.finrank F V = 4) :
    (planes F V).ncard = Nat.card F ^ 3 + Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have h := ncard_hyperplanes_containing (⊥ : Projectivization.Subspace F V)
    (by omega : 1 ≤ Module.finrank F V)
  rw [hV, Projectivization.Subspace.submodule.map_bot, finrank_bot, Nat.sub_zero] at h
  have hset : {H : Projectivization.Subspace F V | ⊥ ≤ H ∧ Module.finrank F H.submodule = 3} =
      planes F V := by
    ext H; simp [planes]
  rw [hset, qSum_succ, qSum_succ, qSum_succ, qSum_one, pow_one] at h
  linarith

/-- Number of planes in $\mathrm{PG}(3, q)$ passing through a point `x`: `q^2 + q + 1`. -/
theorem ncard_all_planes_through_point (hV : Module.finrank F V = 4) (x : ℙ F V) :
    {π ∈ planes F V | x ∈ π}.ncard = Nat.card F ^ 2 + Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have h := ncard_hyperplanes_containing (Projectivization.Subspace.span {x})
    (by omega : 1 ≤ Module.finrank F V)
  rw [hV, Projectivization.Subspace.submodule_span_singleton, x.finrank_submodule] at h
  have hset : {H : Projectivization.Subspace F V |
      Projectivization.Subspace.span {x} ≤ H ∧ Module.finrank F H.submodule = 3} =
      {π ∈ planes F V | x ∈ π} := by
    ext H
    simp [planes, Projectivization.Subspace.span_le_subspace_iff, and_comm]
  rw [hset, qSum_succ, qSum_succ, qSum_one, pow_one] at h
  linarith

/-- Number of planes in $\mathrm{PG}(3, q)$ containing a line `l` (`finrank = 2`): `q + 1`. -/
theorem ncard_all_planes_through_line (hV : Module.finrank F V = 4)
    {l : Projectivization.Subspace F V} (hl : Module.finrank F l.submodule = 2) :
    {π ∈ planes F V | l ≤ π}.ncard = Nat.card F + 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  have h := ncard_hyperplanes_containing l (by omega : 1 ≤ Module.finrank F V)
  rw [hV, hl] at h
  have hset : {H : Projectivization.Subspace F V | l ≤ H ∧ Module.finrank F H.submodule = 3} =
      {π ∈ planes F V | l ≤ π} := by
    ext H; simp [planes, and_comm]
  rw [hset, qSum_succ, qSum_one, pow_one] at h
  linarith

/-- Two distinct planes `π ≠ σ` in $\mathrm{PG}(3, q)$ intersect in `q + 1` points. -/
theorem ncard_inter_planes_of_ne (hV : Module.finrank F V = 4)
    {π σ : Projectivization.Subspace F V}
    (hπ : Module.finrank F π.submodule = 3) (hσ : Module.finrank F σ.submodule = 3)
    (hne : π ≠ σ) :
    ((π : Set (ℙ F V)) ∩ σ).ncard = Nat.card F + 1 := by
  rw [← Projectivization.Subspace.coe_inf]
  exact ncard_line_points hV (finrank_inf_of_planes_ne hV hπ hσ hne)

/-- A line `l` and a plane `π` in $\mathrm{PG}(3, q)$ with `¬ l ≤ π` intersect in `1` point. -/
theorem ncard_inter_line_plane_of_not_le (hV : Module.finrank F V = 4)
    {l π : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2) (hπ : Module.finrank F π.submodule = 3)
    (hnot : ¬ l ≤ π) :
    ((l : Set (ℙ F V)) ∩ π).ncard = 1 := by
  have : FiniteDimensional F V := Module.finite_of_finrank_eq_succ hV
  rw [← Projectivization.Subspace.coe_inf, ncard_subspace_eq_qSum,
    finrank_inf_line_plane_of_not_le hV hl hπ hnot, qSum_one]

/-- Two distinct intersecting lines `l ≠ m` in $\mathrm{PG}(3, q)$ have union of cardinality
`2 * q + 1`. -/
theorem ncard_union_lines_of_ne_inter_nonempty (hV : Module.finrank F V = 4)
    {l m : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2) (hm : Module.finrank F m.submodule = 2)
    (hne : l ≠ m) (hinter : ((l : Set (ℙ F V)) ∩ m).Nonempty) :
    ((l : Set (ℙ F V)) ∪ m).ncard = 2 * Nat.card F + 1 := by
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  have h1 : ((l : Set (ℙ F V)) ∩ m).ncard = 1 := by
    obtain ⟨x, hx⟩ := hinter
    have heq : (l : Set (ℙ F V)) ∩ m = {x} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy ↦
        subsingleton_inter_of_lines_ne hl hm hne hy hx⟩
    rw [heq, Set.ncard_singleton]
  have hu := Set.ncard_union_add_ncard_inter (l : Set (ℙ F V)) m (Set.toFinite _) (Set.toFinite _)
  rw [ncard_line_points hV hl, ncard_line_points hV hm, h1] at hu
  omega

/-- Over a finite field `F` in $\mathrm{PG}(3, q)$, a line `l` (`finrank = 2`) is a black line if
and only if `((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1`. -/
theorem mem_blackLines_iff_ncard_inter (hV : Module.finrank F V = 4)
    {𝒮 : Set (Projectivization.Subspace F V)} {l : Projectivization.Subspace F V}
    (hl : Module.finrank F l.submodule = 2) :
    l ∈ blackLines 𝒮 ↔ ((l : Set (ℙ F V)) ∩ blackPoints 𝒮).ncard = Nat.card F + 1 := by
  have ⟨hP, _⟩ := finite_ambient_and_subspace hV
  rw [mem_blackLines_iff]
  refine ⟨fun ⟨_, hsub⟩ ↦ by rw [Set.inter_eq_left.mpr hsub, ncard_line_points hV hl], fun hc ↦ ?_⟩
  refine ⟨hl, ?_⟩
  have heq : (l : Set (ℙ F V)) ∩ blackPoints 𝒮 = l :=
    Set.eq_of_subset_of_ncard_le Set.inter_subset_left
      (by rw [hc, ncard_line_points hV hl]) (Set.toFinite _)
  exact Set.inter_eq_left.mp heq

end FiniteCounting

end Papers.arxiv_2102_03813
