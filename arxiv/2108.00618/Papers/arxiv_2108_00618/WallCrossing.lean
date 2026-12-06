module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip D. Jevtić, Rade T. Živaljević, "Bier
   spheres of extremal volume and generalized permutohedra", arXiv:2108.00618,
   https://arxiv.org/abs/2108.00618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00618.BierFans
public import PaperLib.Geometry.Convex.PolyhedralFan.WallCrossing

/-!
# Wall-Crossing Functions, Boundary Pairs, and Ridge Classification

Formalization of Section 4, Part 1 (Proposition 14, Definition 15, and
Proposition 16, lines 561–610) of `arXiv:2108.00618v1`
(`bier_fans-3.tex`) under standard Lean axioms (`K`-submodularity
and threshold polytopality continue in `KSubmodularPolytopality.lean`).

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Proposition 14 (`bier_fans-3.tex:566-586`): `prop_wall_crossing`, `prop_wall_crossing_pos_shift`.
- Definition 15 (`bier_fans-3.tex:588-590`): `IsBoundarySimplex`, `IsBoundaryNonSimplex`,
  `IsBoundaryPair`, `isBoundaryPair_iff_facet`, `boundaryPairEquivFacet`.
- Proposition 16 (`bier_fans-3.tex:594-609`, Figure 2 `l-conf.tex`, `v-conf.tex`,
  `x-conf.tex`): `IsRidgeInterval`, `IsLambdaConfig`, `IsVConfig`, `IsXConfig`, `prop_ridges`,
  `areAdjacentChambers_bierFan_iff`, `adjacentChambersEquivRidgeConfig`.

## Formalization Notes

None in this module (see `KSubmodularPolytopality.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function Set Sum
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Wall-crossing criterion (Proposition 14) and boundary pairs (Definition 15) -/

section PropWallCrossingAndDef15

/-- **Proposition 14** (`bier_fans-3.tex:566-586`): for a complete simplicial fan `Δ` with
ray generators `v`, `facetPolyhedron v h` is a full-dimensional polytope with normal fan `Δ` iff
`h` satisfies wall crossing. -/
theorem prop_wall_crossing {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {Δ : Convex.PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) (h : ι → ℝ) :
    (∃ (hP : Convex.IsPolytope (Convex.PolyhedralFan.facetPolyhedron v h))
      (hInt : (interior (Convex.PolyhedralFan.facetPolyhedron v h)).Nonempty),
      hP.normalFan hInt = Δ) ↔
    Δ.SatisfiesWallCrossing v h :=
  Convex.PolyhedralFan.normalFan_facetPolyhedron_eq_iff_satisfiesWallCrossing hComp hSimp hv h

/-- Positive interior translation of a wall-crossing height vector
(used for polar realizations in Theorem 18). -/
theorem prop_wall_crossing_pos_shift {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {Δ : Convex.PolyhedralFan E} {v : ι → E}
    (hComp : Δ.IsComplete) (hSimp : Δ.IsSimplicial) (hv : Δ.HasRayGenerators v) {h : ι → ℝ}
    (hWC : Δ.SatisfiesWallCrossing v h) :
    ∃ x₀ : E, Δ.SatisfiesWallCrossing v (fun i ↦ h i - ⟪v i, x₀⟫) ∧
      ∀ i, 0 < h i - ⟪v i, x₀⟫ :=
  Convex.PolyhedralFan.exists_pos_shift_satisfiesWallCrossing hComp hSimp hv hWC

/-- Definition 15 (`bier_fans-3.tex:589`): `A` is a **boundary simplex** of `K` if `A` belongs to
`K.faceIdeal` and `insert c A ∉ K` for some `c`. -/
def IsBoundarySimplex {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : Prop :=
  (A : Set (Fin n)) ∈ K.faceIdeal ∧ ∃ c : Fin n, insert c A ∉ K

theorem isBoundarySimplex_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (A : Finset (Fin n)) : IsBoundarySimplex K A =
      ((A : Set (Fin n)) ∈ K.faceIdeal ∧ ∃ c : Fin n, insert c A ∉ K) := by rfl

@[simp]
theorem isBoundarySimplex_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {A : Finset (Fin n)} : IsBoundarySimplex K A ↔
      (A : Set (Fin n)) ∈ K.faceIdeal ∧ ∃ c : Fin n, insert c A ∉ K := by rfl

/-- Definition 15 (`bier_fans-3.tex:589`): `B` is a **boundary non-simplex** of `K` if `B ∉ K`,
`B` is nonempty, and `B.erase c ∈ K.faceIdeal` for some `c ∈ B`. -/
def IsBoundaryNonSimplex {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (B : Finset (Fin n)) : Prop :=
  B ∉ K ∧ B.Nonempty ∧ ∃ c ∈ B, ((B.erase c : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal

theorem isBoundaryNonSimplex_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (B : Finset (Fin n)) : IsBoundaryNonSimplex K B = (B ∉ K ∧ B.Nonempty ∧
      ∃ c ∈ B, ((B.erase c : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal) := by rfl

@[simp]
theorem isBoundaryNonSimplex_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {B : Finset (Fin n)} : IsBoundaryNonSimplex K B ↔ B ∉ K ∧ B.Nonempty ∧
      ∃ c ∈ B, ((B.erase c : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal := by rfl

/-- Definition 15 (`bier_fans-3.tex:590`): `(A, B)` is a **boundary pair** if `A ∈ K.faceIdeal`,
`B ∉ K`, and `B = insert c A` for some `c ∉ A`. -/
def IsBoundaryPair {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (A B : Finset (Fin n)) : Prop :=
  (A : Set (Fin n)) ∈ K.faceIdeal ∧ B ∉ K ∧ ∃ c ∉ A, B = insert c A

theorem isBoundaryPair_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (A B : Finset (Fin n)) : IsBoundaryPair K A B =
      ((A : Set (Fin n)) ∈ K.faceIdeal ∧ B ∉ K ∧ ∃ c ∉ A, B = insert c A) := by rfl

@[simp]
theorem isBoundaryPair_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {A B : Finset (Fin n)} : IsBoundaryPair K A B ↔
      (A : Set (Fin n)) ∈ K.faceIdeal ∧ B ∉ K ∧ ∃ c ∉ A, B = insert c A := by rfl

private lemma mem_dual_ideal_iff_w {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (S : Finset (Fin n)) :
    (S : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Sᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  obtain ⟨hn, hu⟩ := isProperComplex_iff.mp hK; have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hu, LowerSet.mem_alexanderDual_iff,
    ← Finset.coe_compl]

private lemma upper_eq_compl_snd {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) : τ.upper = τ.sndᶜ :=
  Finset.ext fun _ ↦ by simp [BierExtendedFace.mem_upper_iff]

private def mkBierExtendedFace {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (hA : (A : Set (Fin n)) ∈ K.faceIdeal)
    (hB : B ∉ K) (hBne : B.Nonempty) (hAB : A ⊆ B) : BierExtendedFace K :=
  ⟨A, Bᶜ, hA, (mem_dual_ideal_iff_w hK Bᶜ).mpr (by
    rw [compl_compl, PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff, not_or]
    exact ⟨hBne.ne_empty, hB⟩),
    Finset.disjoint_left.mpr fun _ hi hci ↦ (Finset.mem_compl.mp hci) (hAB hi)⟩

/-- Under `IsProperComplex K`, `τ : BierExtendedFace K` is a facet (`τ.rest.card = 1`) iff
`(τ.fst, τ.upper)` is a boundary pair. -/
theorem isBoundaryPair_iff_facet {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    τ.rest.card = 1 ↔ IsBoundaryPair K τ.fst τ.upper := by
  have hup := upper_eq_compl_snd τ
  rw [τ.rest_card_eq_one_iff_interval hK, isBoundaryPair_iff, and_iff_right τ.fst_mem]
  exact ⟨fun ⟨ν, hν, hsnd, hnot⟩ ↦
      let hu : τ.upper = insert ν τ.fst := by rw [hup, hsnd, compl_compl]
      ⟨hu ▸ hnot, ν, hν, hu⟩,
    fun ⟨hnot, ν, hν, hEq⟩ ↦ ⟨ν, hν, by rw [← hEq, hup, compl_compl], hEq ▸ hnot⟩⟩

/-- Explicit bijection between boundary pairs of `K` and facets `τ : BierExtendedFace K`. -/
def boundaryPairEquivFacet {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) :
    {p : Finset (Fin n) × Finset (Fin n) // IsBoundaryPair K p.1 p.2} ≃
      {τ : BierExtendedFace K // τ.rest.card = 1} where
  toFun p :=
    let hp := p.2
    let τ := mkBierExtendedFace hK hp.1 hp.2.1
      (by obtain ⟨c, _, hc⟩ := hp.2.2; exact hc ▸ Finset.insert_nonempty _ _)
      (fun _ hi ↦ by obtain ⟨c, _, hc⟩ := hp.2.2; exact hc ▸ Finset.mem_insert_of_mem hi)
    ⟨τ, (isBoundaryPair_iff_facet hK τ).mpr (by
      have hu : τ.upper = p.1.2 := by
        rw [upper_eq_compl_snd]; exact compl_compl _
      rw [hu]; exact hp)⟩
  invFun τ := ⟨(τ.1.fst, τ.1.upper), (isBoundaryPair_iff_facet hK τ.1).mp τ.2⟩
  left_inv p := Subtype.ext <| Prod.ext rfl (by
    dsimp only; rw [upper_eq_compl_snd]; exact compl_compl _)
  right_inv τ := Subtype.ext <| BierExtendedFace.ext rfl (by
    change τ.1.upperᶜ = τ.1.snd
    rw [upper_eq_compl_snd, compl_compl])

/-- Forward `fst` coordinate of `boundaryPairEquivFacet`. -/
@[simp] theorem boundaryPairEquivFacet_apply_fst {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (p : {p : Finset (Fin n) × Finset (Fin n) // IsBoundaryPair K p.1 p.2}) :
    (boundaryPairEquivFacet hK p).1.fst = p.1.1 := by rfl

/-- Inverse of `boundaryPairEquivFacet`. -/
@[simp] theorem boundaryPairEquivFacet_symm_apply {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (τ : {τ : BierExtendedFace K // τ.rest.card = 1}) :
    ((boundaryPairEquivFacet hK).symm τ).1 = (τ.1.fst, τ.1.upper) := by rfl

end PropWallCrossingAndDef15

/-! ### 2. Ridges, configurations ($\Lambda$, $V$, $X$), and Proposition 16 -/

section PropRidges

/-- Ridge interval `(X, Y)` (Proposition 16, `bier_fans-3.tex:594-596`): `X ∈ K.faceIdeal`,
`Y ∉ K`, `X ⊂ Y`, `(Y \ X).card = 2`, and `(X, Y) ≠ (∅, univ)`. -/
def IsRidgeInterval {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X Y : Finset (Fin n)) : Prop :=
  (X : Set (Fin n)) ∈ K.faceIdeal ∧ Y ∉ K ∧ X ⊂ Y ∧ (Y \ X).card = 2 ∧
    ¬ (X = ∅ ∧ Y = Finset.univ)

theorem isRidgeInterval_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X Y : Finset (Fin n)) : IsRidgeInterval K X Y = ((X : Set (Fin n)) ∈ K.faceIdeal ∧
      Y ∉ K ∧ X ⊂ Y ∧ (Y \ X).card = 2 ∧ ¬ (X = ∅ ∧ Y = Finset.univ)) := by rfl

@[simp]
theorem isRidgeInterval_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X Y : Finset (Fin n)} : IsRidgeInterval K X Y ↔ (X : Set (Fin n)) ∈ K.faceIdeal ∧
      Y ∉ K ∧ X ⊂ Y ∧ (Y \ X).card = 2 ∧ ¬ (X = ∅ ∧ Y = Finset.univ) := by rfl

/-- $\Lambda$-configuration (`l-conf.tex`): `X, insert c₁ X, insert c₂ X ∈ K`, `X ∪ {c₁, c₂} ∉ K`.
-/
def IsLambdaConfig {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : Prop :=
  c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
    insert c₁ X ∈ K ∧ insert c₂ X ∈ K ∧ (X ∪ {c₁, c₂}) ∉ K

theorem isLambdaConfig_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : IsLambdaConfig K X c₁ c₂ =
      (c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₁ X ∈ K ∧ insert c₂ X ∈ K ∧ (X ∪ {c₁, c₂}) ∉ K) := by rfl

@[simp]
theorem isLambdaConfig_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} : IsLambdaConfig K X c₁ c₂ ↔
      c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₁ X ∈ K ∧ insert c₂ X ∈ K ∧ (X ∪ {c₁, c₂}) ∉ K := by rfl

/-- $V$-configuration (`v-conf.tex`):
`X ∈ K.faceIdeal`, `insert c₁ X, insert c₂ X, X ∪ {c₁, c₂} ∉ K`. -/
def IsVConfig {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : Prop :=
  c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
    insert c₁ X ∉ K ∧ insert c₂ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K

theorem isVConfig_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : IsVConfig K X c₁ c₂ =
      (c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₁ X ∉ K ∧ insert c₂ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K) := by rfl

@[simp]
theorem isVConfig_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} : IsVConfig K X c₁ c₂ ↔
      c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₁ X ∉ K ∧ insert c₂ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K := by rfl

/-- $X$-configuration (`x-conf.tex`): `X ∈ K.faceIdeal`, `insert c₂ X ∈ K`, `insert c₁ X ∉ K`,
and `X ∪ {c₁, c₂} ∉ K`. -/
def IsXConfig {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : Prop :=
  c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
    insert c₂ X ∈ K ∧ insert c₁ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K

theorem isXConfig_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (X : Finset (Fin n)) (c₁ c₂ : Fin n) : IsXConfig K X c₁ c₂ =
      (c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₂ X ∈ K ∧ insert c₁ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K) := by rfl

@[simp]
theorem isXConfig_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} : IsXConfig K X c₁ c₂ ↔
      c₁ ≠ c₂ ∧ c₁ ∉ X ∧ c₂ ∉ X ∧ (X : Set (Fin n)) ∈ K.faceIdeal ∧
        insert c₂ X ∈ K ∧ insert c₁ X ∉ K ∧ (X ∪ {c₁, c₂}) ∉ K := by rfl

private lemma mem_bierVertices_inl_w {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {i : Fin n} (h : ({i} : Finset (Fin n)) ∈ K) : Sum.inl i ∈ bierVertices K :=
  mem_bierVertices_iff.mpr (mem_bierSphere_iff.mpr ⟨⟨.inl i, Finset.mem_singleton_self _⟩,
    .inr ((by ext; simp [Finset.mem_toLeft] :
      ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toLeft = {i}) ▸ h),
    .inl (by ext; simp [Finset.mem_toRight]),
    by rw [show ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toRight = ∅ by
      ext; simp [Finset.mem_toRight]]; exact Finset.disjoint_empty_right _⟩)

private lemma mem_bierVertices_inr_w {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {j : Fin n} (h : ({j} : Finset (Fin n)) ∈ K.alexanderDual) : Sum.inr j ∈ bierVertices K :=
  mem_bierVertices_iff.mpr (mem_bierSphere_iff.mpr ⟨⟨.inr j, Finset.mem_singleton_self _⟩,
    .inl (by ext; simp [Finset.mem_toLeft]),
    .inr ((by ext; simp [Finset.mem_toRight] :
      ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toRight = {j}) ▸ h),
    by rw [show ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toLeft = ∅ by
      ext; simp [Finset.mem_toLeft]]; exact Finset.disjoint_empty_left _⟩)

/-- A vertex `Sum.inr j` belongs to `bierVertices K` if `j ∉ Y` for some nonempty `Y ∉ K`. -/
theorem mem_bierVertices_inr_of_notMem_subset {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {Y : Finset (Fin n)} (hYne : Y.Nonempty)
    (hY : Y ∉ K) {j : Fin n} (hj : j ∉ Y) : Sum.inr j ∈ bierVertices K :=
  mem_bierVertices_inr_w (PreAbstractSimplicialComplex.mem_alexanderDual_iff.mpr
    ⟨Finset.singleton_nonempty j, fun hmem ↦ hY
      ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (K.faceIdeal.lower
        (Finset.coe_singleton j ▸ Set.subset_compl_singleton_iff.mpr hj) hmem)).resolve_left
        hYne.ne_empty)⟩)

/-- A vertex `Sum.inl i` belongs to `bierVertices K` if `i ∈ S` for some `S ∈ K.faceIdeal`. -/
theorem mem_bierVertices_inl_of_ideal {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {S : Finset (Fin n)} (hS : (S : Set (Fin n)) ∈ K.faceIdeal) {i : Fin n} (hi : i ∈ S) :
    Sum.inl i ∈ bierVertices K :=
  mem_bierVertices_inl_w ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (K.faceIdeal.lower
    (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hi)) hS)).resolve_left
    (Finset.singleton_ne_empty i))

/-- Every element of `τ.toFinset` is an active vertex in `bierVertices K`. -/
theorem mem_bierVertices_of_mem_toFinset {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) {x : Fin n ⊕ Fin n} (hx : x ∈ τ.toFinset) : x ∈ bierVertices K := by
  rw [BierExtendedFace.toFinset_def] at hx
  rcases Finset.mem_disjSum.mp hx with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩
  · exact mem_bierVertices_inl_of_ideal τ.fst_mem hi
  · exact mem_bierVertices_inr_w ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
      (K.alexanderDual.faceIdeal.lower (Finset.coe_subset.mpr
        (Finset.singleton_subset_iff.mpr hj)) τ.snd_mem)).resolve_left
      (Finset.singleton_ne_empty _))

/-- Active vertex characterization: for `v : bierVertices K`, `bierRayGen v ∈ bierCone τ` iff
`v.1 ∈ τ.toFinset`. -/
theorem bierRayGen_mem_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {τ : BierExtendedFace K} {v : bierVertices K} :
    bierRayGen v ∈ bierCone τ ↔ v.1 ∈ τ.toFinset := by
  have hm := mem_bierSphere_iff.mp (mem_bierVertices_iff.mp v.2)
  rcases hv : v.1 with i | j
  · have hiK : ({i} : Finset (Fin n)) ∈ K := ((by ext; simp [Finset.mem_toLeft] :
      ({Sum.inl i} : Finset (Fin n ⊕ Fin n)).toLeft = {i}) ▸ (hv ▸ hm.2.1)).resolve_left
      (Finset.singleton_ne_empty i)
    rw [bierRayGen_apply, hv, Sum.elim_inl, BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum]
    refine ⟨fun h ↦ by_contra fun hif ↦ ?_, fun hi ↦ by
      rw [bierCone_eq_hull hK τ]; exact PointedCone.subset_hull (.inl ⟨i, hi, rfl⟩)⟩
    rw [mem_bierCone_iff] at h
    have hs : ∀ a b, bierGenRel τ a b → b = i → a = i := fun a b hab hbi ↦ by
      have h0 := h a b hab; subst hbi; by_contra hai; simp [stdCircuit_apply, hai] at h0; linarith
    have his : i ∉ τ.snd := fun his ↦ let ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      (τ.mem_rest_iff.mp hb₀).2
        (hs b₀ i ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hb₀, his⟩))) rfl ▸ his)
    have hir := τ.mem_rest_iff.mpr ⟨hif, his⟩
    have hsub : (({i}ᶜ : Finset (Fin n)) : Set (Fin n)) ⊆ (τ.snd : Set (Fin n)) := by
      intro x hx; have hxi : x ≠ i := by simpa using hx
      by_contra hxs
      rcases em (x ∈ τ.fst) with hxf | hxf
      · exact hxi (hs x i ((bierGenRel_iff τ).mpr (.inl ⟨hxf, hir⟩)) rfl)
      · exact hxi (hs x i ((bierGenRel_iff τ).mpr
          (.inr (.inl ⟨τ.mem_rest_iff.mpr ⟨hxf, hxs⟩, hir⟩))) rfl)
    exact (mem_dual_ideal_iff_w hK _).mp (K.alexanderDual.faceIdeal.lower hsub τ.snd_mem) (by
      rw [compl_compl]; exact PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hiK))
  · have hjK : ({j} : Finset (Fin n)) ∈ K.alexanderDual := ((by
      ext; simp [Finset.mem_toRight] :
      ({Sum.inr j} : Finset (Fin n ⊕ Fin n)).toRight = {j}) ▸ (hv ▸ hm.2.2.1)).resolve_left
      (Finset.singleton_ne_empty j)
    rw [bierRayGen_apply, hv, Sum.elim_inr, BierExtendedFace.toFinset_def, Finset.inr_mem_disjSum]
    refine ⟨fun h ↦ by_contra fun hjs ↦ ?_, fun hj ↦ by
      rw [bierCone_eq_hull hK τ]; exact PointedCone.subset_hull (.inr ⟨j, hj, rfl⟩)⟩
    rw [mem_bierCone_iff] at h
    have hs : ∀ a b, bierGenRel τ a b → a = j → b = j := fun a b hab haj ↦ by
      have h0 := h a b hab; subst haj; by_contra hbj; simp [stdCircuit_apply, hbj] at h0; linarith
    have hjf : j ∉ τ.fst := fun hjf ↦ let ⟨b₀, hb₀⟩ := τ.rest_nonempty hK
      (τ.mem_rest_iff.mp hb₀).1
        (hs j b₀ ((bierGenRel_iff τ).mpr (.inl ⟨hjf, hb₀⟩)) rfl ▸ hjf)
    have hjr := τ.mem_rest_iff.mpr ⟨hjf, hjs⟩
    have hsub : (({j}ᶜ : Finset (Fin n)) : Set (Fin n)) ⊆ (τ.fst : Set (Fin n)) := by
      intro x hx; have hxj : x ≠ j := by simpa using hx
      by_contra hxf
      rcases em (x ∈ τ.snd) with hxs | hxs
      · exact hxj (hs j x ((bierGenRel_iff τ).mpr (.inr (.inr ⟨hjr, hxs⟩))) rfl)
      · exact hxj (hs j x ((bierGenRel_iff τ).mpr
          (.inr (.inl ⟨hjr, τ.mem_rest_iff.mpr ⟨hxf, hxs⟩⟩))) rfl)
    exact (mem_dual_ideal_iff_w hK {j}).mp
      (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hjK))
      (K.faceIdeal.lower hsub τ.fst_mem)

/-- Sum of cardinalities of `τ.toFinset` and `τ.rest` equals `n`. -/
theorem toFinset_card_add_rest_card {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) : τ.toFinset.card + τ.rest.card = n := by
  have hpart : (τ.fst ∪ τ.snd) ∪ τ.rest = Finset.univ := by
    ext i; simp only [Finset.mem_union, BierExtendedFace.mem_rest_iff, Finset.mem_univ,
      iff_true]; tauto
  have hdisj : Disjoint (τ.fst ∪ τ.snd) τ.rest := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    simp only [Finset.mem_union, BierExtendedFace.mem_rest_iff] at h1 h2; tauto
  have hcard : (τ.fst ∪ τ.snd).card + τ.rest.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_union_of_disjoint τ.disjoint] at hcard
  rwa [BierExtendedFace.toFinset_def, Finset.card_disjSum]

private lemma card_activeRays_bierCone {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    (Convex.PolyhedralFan.activeRays (bierRayGen (K := K)) (bierCone τ)).card = τ.toFinset.card :=
  Finset.card_bij (fun v _ ↦ v.1)
    (fun v hv ↦ by
      rwa [Convex.PolyhedralFan.mem_activeRays_iff, bierRayGen_mem_bierCone_iff hK] at hv)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, mem_bierVertices_of_mem_toFinset τ hx⟩, by
      rw [Convex.PolyhedralFan.mem_activeRays_iff, bierRayGen_mem_bierCone_iff hK]; exact hx, rfl⟩)

/-- `bierCone τ` is a chamber of `bierFan hK` iff `τ.rest.card = 1`. -/
theorem isChamber_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) (τ : BierExtendedFace K) :
    (bierFan hK).IsChamber (bierCone τ) ↔ τ.rest.card = 1 := by
  obtain ⟨hn, _⟩ := isProperComplex_iff.mp hK
  have hfin : Module.finrank ℝ (ConvexBody.zeroSumSubspace n) = n - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  rw [Convex.PolyhedralFan.isChamber_iff_card_activeRays (isSimplicial_bierFan hK)
    (hasRayGenerators_bierFan hK), and_iff_right ((mem_bierFan_cones hK).mpr ⟨τ, rfl⟩),
    card_activeRays_bierCone hK τ, hfin]
  have := toFinset_card_add_rest_card τ; have := Finset.card_pos.mpr (τ.rest_nonempty hK); omega

/-- Bijection between codimension-1 simplices of `bierSphere K` and `τ : BierExtendedFace K`
with `τ.rest.card = 2 ∧ τ ≠ ⊥` (`3 ≤ n`). -/
def ridgeSimplexEquivExtendedFace {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hn : 3 ≤ n) :
    {σ : Finset (Fin n ⊕ Fin n) // σ ∈ bierSphere K ∧ σ.card = n - 2} ≃
      {τ : BierExtendedFace K // τ.rest.card = 2 ∧ τ ≠ ⊥} where
  toFun σ :=
    let τ := (bierSphereOrderIsoExtendedFace K ⟨σ.1, σ.2.1⟩).1
    ⟨τ, by have h := toFinset_card_add_rest_card τ
           have hσ : τ.toFinset = σ.1 := by
             rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp [τ]
           rw [hσ, σ.2.2] at h; omega, (bierSphereOrderIsoExtendedFace K ⟨σ.1, σ.2.1⟩).2⟩
  invFun τ := ⟨τ.1.toFinset, τ.1.toFinset_mem_bierSphere_iff.mpr τ.2.2, by
    have := toFinset_card_add_rest_card τ.1; omega⟩
  left_inv σ := Subtype.ext <| by
    dsimp; rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp
  right_inv τ := Subtype.ext <| by ext i <;> simp

/-- Underlying finset of `ridgeSimplexEquivExtendedFace`. -/
@[simp] theorem ridgeSimplexEquivExtendedFace_apply_toFinset {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hn : 3 ≤ n)
    (σ : {σ : Finset (Fin n ⊕ Fin n) // σ ∈ bierSphere K ∧ σ.card = n - 2}) :
    (ridgeSimplexEquivExtendedFace hn σ).1.toFinset = σ.1 := by
  rw [BierExtendedFace.toFinset_def]; ext x; cases x <;> simp [ridgeSimplexEquivExtendedFace]

/-- Inverse of `ridgeSimplexEquivExtendedFace`. -/
@[simp] theorem ridgeSimplexEquivExtendedFace_symm_apply {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hn : 3 ≤ n)
    (τ : {τ : BierExtendedFace K // τ.rest.card = 2 ∧ τ ≠ ⊥}) :
    ((ridgeSimplexEquivExtendedFace hn).symm τ).1 = τ.1.toFinset := by rfl

/-- Bijection between `{τ : BierExtendedFace K // τ.rest.card = 2 ∧ τ ≠ ⊥}` and
`IsRidgeInterval K X Y`. -/
def ridgeExtendedFaceEquivInterval {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) :
    {τ : BierExtendedFace K // τ.rest.card = 2 ∧ τ ≠ ⊥} ≃
      {p : Finset (Fin n) × Finset (Fin n) // IsRidgeInterval K p.1 p.2} where
  toFun τ := ⟨(τ.1.fst, τ.1.upper), by
    have hnot : τ.1.upper ∉ K := fun h ↦ ((mem_dual_ideal_iff_w hK τ.1.snd).mp τ.1.snd_mem)
      (by rw [← upper_eq_compl_snd τ.1]
          exact PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr h))
    have hdiff : τ.1.upper \ τ.1.fst = τ.1.rest := by ext i; simp [and_comm]
    have hsub : τ.1.fst ⊆ τ.1.upper := fun i hi ↦ by
      rw [BierExtendedFace.mem_upper_iff]; exact Finset.disjoint_left.mp τ.1.disjoint hi
    have hne : τ.1.fst ≠ τ.1.upper := fun h ↦ by
      have hc := τ.2.1; rw [← hdiff, h, Finset.sdiff_self, Finset.card_empty] at hc; omega
    refine ⟨τ.1.fst_mem, hnot, hsub.ssubset_of_ne hne, hdiff ▸ τ.2.1, fun ⟨hf, hu⟩ ↦ τ.2.2 ?_⟩
    exact BierExtendedFace.ext hf (Finset.ext fun i ↦ by
      have hi := Finset.ext_iff.mp hu i
      simp only [BierExtendedFace.mem_upper_iff, Finset.mem_univ, iff_true] at hi; simp [hi])⟩
  invFun p :=
    let hp := p.2
    let τ := mkBierExtendedFace hK hp.1 hp.2.1
      (Finset.nonempty_of_ne_empty fun he ↦ Finset.not_ssubset_empty p.1.1 (he ▸ hp.2.2.1))
      hp.2.2.1.subset
    ⟨τ, by rw [show τ.rest = p.1.2 \ p.1.1 from Finset.ext fun _ ↦ by
             simp [τ, mkBierExtendedFace, and_comm]]
           exact hp.2.2.2.1,
      fun hb ↦ hp.2.2.2.2 ⟨congrArg BierExtendedFace.fst hb, by
        have hs := congrArg BierExtendedFace.snd hb
        simp only [τ, mkBierExtendedFace, BierExtendedFace.bot_snd] at hs
        exact Finset.eq_univ_iff_forall.mpr fun i ↦ by simpa using Finset.ext_iff.mp hs i⟩⟩
  left_inv τ := Subtype.ext <| BierExtendedFace.ext rfl (by
    change τ.1.upperᶜ = τ.1.snd
    rw [upper_eq_compl_snd, compl_compl])
  right_inv p := Subtype.ext <| Prod.ext rfl (by
    dsimp only; rw [upper_eq_compl_snd]; exact compl_compl _)

/-- Forward map of `ridgeExtendedFaceEquivInterval`. -/
@[simp] theorem ridgeExtendedFaceEquivInterval_apply {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (τ : {τ : BierExtendedFace K // τ.rest.card = 2 ∧ τ ≠ ⊥}) :
    (ridgeExtendedFaceEquivInterval hK τ).1 = (τ.1.fst, τ.1.upper) := by rfl

/-- Left coordinate of the inverse of `ridgeExtendedFaceEquivInterval`. -/
@[simp] theorem ridgeExtendedFaceEquivInterval_symm_apply_fst {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (p : {p : Finset (Fin n) × Finset (Fin n) // IsRidgeInterval K p.1 p.2}) :
    ((ridgeExtendedFaceEquivInterval hK).symm p).1.fst = p.1.1 := by rfl

/-- **Proposition 16 (ridge classification, `bier_fans-3.tex:594-609`)**: every ridge interval
`(X, Y)` admits `c₁, c₂` with `Y = X ∪ {c₁, c₂}` satisfying `IsLambdaConfig`, `IsVConfig`, or
`IsXConfig`. -/
theorem prop_ridges {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {X Y : Finset (Fin n)}
    (hXY : IsRidgeInterval K X Y) :
    ∃ c₁ c₂ : Fin n, Y = X ∪ {c₁, c₂} ∧
      (IsLambdaConfig K X c₁ c₂ ∨ IsVConfig K X c₁ c₂ ∨ IsXConfig K X c₁ c₂) := by
  obtain ⟨hX, hY, hsub, hcard, _⟩ := hXY
  obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∉ X := (Finset.mem_sdiff.mp (hdiff ▸ Finset.mem_insert_self a {b})).2
  have hb : b ∉ X := (Finset.mem_sdiff.mp (hdiff ▸
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hYeq (u v : Fin n) (huv : ({u, v} : Finset (Fin n)) = {a, b}) : Y = X ∪ {u, v} := by
    rw [← Finset.union_sdiff_of_subset hsub.subset, hdiff, huv]
  by_cases haK : insert a X ∈ K <;> by_cases hbK : insert b X ∈ K
  · exact ⟨a, b, hYeq a b rfl, .inl ⟨hab, ha, hb, hX, haK, hbK, (hYeq a b rfl) ▸ hY⟩⟩
  · exact ⟨b, a, hYeq b a (Finset.pair_comm a b).symm, .inr (.inr ⟨hab.symm, hb, ha, hX,
      haK, hbK, (hYeq b a (Finset.pair_comm a b).symm) ▸ hY⟩)⟩
  · exact ⟨a, b, hYeq a b rfl, .inr (.inr ⟨hab, ha, hb, hX, hbK, haK, (hYeq a b rfl) ▸ hY⟩)⟩
  · exact ⟨a, b, hYeq a b rfl, .inr (.inl ⟨hab, ha, hb, hX, haK, hbK, (hYeq a b rfl) ▸ hY⟩)⟩

/-- Canonical `BierExtendedFace` associated with a boundary pair `(A, B)`. -/
def boundaryPairFacet {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (h : IsBoundaryPair K A B) :
    BierExtendedFace K := (boundaryPairEquivFacet hK ⟨(A, B), h⟩).1

/-- Definitional unfolding of `boundaryPairFacet`. -/
theorem boundaryPairFacet_def {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (h : IsBoundaryPair K A B) :
    boundaryPairFacet hK h = (boundaryPairEquivFacet hK ⟨(A, B), h⟩).1 := by rfl

@[simp]
theorem boundaryPairFacet_fst {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (h : IsBoundaryPair K A B) :
    (boundaryPairFacet hK h).fst = A := by rfl

@[simp]
theorem boundaryPairFacet_snd {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (h : IsBoundaryPair K A B) :
    (boundaryPairFacet hK h).snd = Bᶜ := by rfl

theorem boundaryPairFacet_rest_card {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {A B : Finset (Fin n)} (h : IsBoundaryPair K A B) :
    (boundaryPairFacet hK h).rest.card = 1 := (boundaryPairEquivFacet hK ⟨(A, B), h⟩).2

theorem IsLambdaConfig.isBoundaryPair_left {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hL : IsLambdaConfig K X c₁ c₂) :
    IsBoundaryPair K (insert c₁ X) (X ∪ {c₁, c₂}) :=
  ⟨PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hL.2.2.2.2.1), hL.2.2.2.2.2.2,
    c₂, fun h ↦ (Finset.mem_insert.mp h).elim hL.1.symm hL.2.2.1, by ext k; simp; tauto⟩

theorem IsLambdaConfig.isBoundaryPair_right {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hL : IsLambdaConfig K X c₁ c₂) :
    IsBoundaryPair K (insert c₂ X) (X ∪ {c₁, c₂}) :=
  ⟨PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hL.2.2.2.2.2.1), hL.2.2.2.2.2.2,
    c₁, fun h ↦ (Finset.mem_insert.mp h).elim hL.1 hL.2.1, by ext k; simp⟩

theorem IsVConfig.isBoundaryPair_left {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hV : IsVConfig K X c₁ c₂) :
    IsBoundaryPair K X (insert c₁ X) := ⟨hV.2.2.2.1, hV.2.2.2.2.1, c₁, hV.2.1, rfl⟩

theorem IsVConfig.isBoundaryPair_right {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hV : IsVConfig K X c₁ c₂) :
    IsBoundaryPair K X (insert c₂ X) := ⟨hV.2.2.2.1, hV.2.2.2.2.2.1, c₂, hV.2.2.1, rfl⟩

theorem IsXConfig.isBoundaryPair_left {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hX : IsXConfig K X c₁ c₂) :
    IsBoundaryPair K (insert c₂ X) (X ∪ {c₁, c₂}) :=
  ⟨PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hX.2.2.2.2.1), hX.2.2.2.2.2.2,
    c₁, fun h ↦ (Finset.mem_insert.mp h).elim hX.1 hX.2.1, by ext k; simp⟩

theorem IsXConfig.isBoundaryPair_right {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hX : IsXConfig K X c₁ c₂) :
    IsBoundaryPair K X (insert c₁ X) := ⟨hX.2.2.2.1, hX.2.2.2.2.2.1, c₁, hX.2.1, rfl⟩

/-- Sum of a `Sum.elim` indicator supported inside `S ⊆ bierVertices K` and `T ⊆ bierVertices K`.
-/
theorem sum_bierVertices_elim {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {M : Type*} [AddCommMonoid M] (L R : Fin n → M) (S T : Finset (Fin n))
    (hS : ∀ i ∈ S, Sum.inl i ∈ bierVertices K) (hT : ∀ j ∈ T, Sum.inr j ∈ bierVertices K) :
    (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ S then L i else 0) (fun j ↦ if j ∈ T then R j else 0) t.1) =
      (∑ i ∈ S, L i) + (∑ j ∈ T, R j) := by
  classical
  let g := Sum.elim (fun i ↦ if i ∈ S then L i else 0) (fun j ↦ if j ∈ T then R j else 0)
  rw [show (∑ t : bierVertices K, g t.1) = ∑ v ∈ bierVertices K, g v from
    Finset.sum_coe_sort (bierVertices K) g, Finset.sum_subset (Finset.subset_univ _) ?_,
    Fintype.sum_sum_type]
  · simp [g]
  · rintro (i | j) _ hv <;> simp only [g, Sum.elim_inl, Sum.elim_inr, ite_eq_right_iff]
    · exact fun hi ↦ absurd (hS i hi) hv
    · exact fun hj ↦ absurd (hT j hj) hv

private lemma sum_bierVertices_elim_ray {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (a b : ℝ) (S T : Finset (Fin n)) (hS : ∀ i ∈ S, Sum.inl i ∈ bierVertices K)
    (hT : ∀ j ∈ T, Sum.inr j ∈ bierVertices K) :
    (∑ t : bierVertices K,
      Sum.elim (fun i ↦ if i ∈ S then a else 0) (fun j ↦ if j ∈ T then b else 0) t.1 •
        bierRayGen t) = (∑ i ∈ S, (-a) • stdCircuit i) + ∑ j ∈ T, b • stdCircuit j := by
  rw [← sum_bierVertices_elim (K := K) (fun i ↦ (-a) • stdCircuit i) (fun j ↦ b • stdCircuit j)
    S T hS hT]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases ht : t.1 with i | j <;> simp only [bierRayGen_apply, ht, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> simp

/-- Four-part partition sum identity on `Fin n` for `X ∪ {c₁, c₂}` and its complement. -/
theorem sum_partition_four {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M)
    (X : Finset (Fin n)) {c₁ c₂ : Fin n} (hne : c₁ ≠ c₂) (hc₁ : c₁ ∉ X) (hc₂ : c₂ ∉ X) :
    f c₁ + f c₂ + (∑ i ∈ X, f i) + (∑ j ∈ (X ∪ {c₁, c₂})ᶜ, f j) = ∑ k : Fin n, f k := by
  have h1 : f c₁ + f c₂ + ∑ i ∈ X, f i = ∑ i ∈ X ∪ {c₁, c₂}, f i := by
    rw [Finset.sum_union (Finset.disjoint_insert_right.mpr
      ⟨hc₁, Finset.disjoint_singleton_right.mpr hc₂⟩), Finset.sum_pair hne]; abel
  rw [h1, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

private lemma areAdjacentChambers_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {τ₁ τ₂ : BierExtendedFace K} (h1 : τ₁.rest.card = 1)
    (h2 : τ₂.rest.card = 1) {r s : bierVertices K} :
    (bierFan hK).AreAdjacentChambers bierRayGen (bierCone τ₁) (bierCone τ₂) r s ↔
      r ≠ s ∧ r.1 ∈ τ₁.toFinset ∧ s.1 ∈ τ₂.toFinset ∧
        ∀ v : Fin n ⊕ Fin n, (v ∈ τ₁.toFinset ∧ v ≠ r.1) ↔ (v ∈ τ₂.toFinset ∧ v ≠ s.1) := by
  rw [Convex.PolyhedralFan.areAdjacentChambers_iff,
    and_iff_right ((isChamber_bierCone_iff hK τ₁).mpr h1),
    and_iff_right ((isChamber_bierCone_iff hK τ₂).mpr h2)]
  simp_rw [bierRayGen_mem_bierCone_iff hK]
  have hne_r (t : bierVertices K) : t ≠ r ↔ t.1 ≠ r.1 := not_congr Subtype.ext_iff
  have hne_s (t : bierVertices K) : t ≠ s ↔ t.1 ≠ s.1 := not_congr Subtype.ext_iff
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [hne_r, hne_s]
  exact ⟨fun ht v ↦ if hv : v ∈ bierVertices K then ht ⟨v, hv⟩ else
      ⟨fun h ↦ absurd (mem_bierVertices_of_mem_toFinset τ₁ h.1) hv,
       fun h ↦ absurd (mem_bierVertices_of_mem_toFinset τ₂ h.1) hv⟩,
    fun hv t ↦ hv t.1⟩

private lemma wall_elim_eq_zero {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {τ₁ τ₂ : BierExtendedFace K} (a b : ℝ) (S T : Finset (Fin n))
    (hS : S ⊆ τ₁.fst ∩ τ₂.fst) (hT : T ⊆ τ₁.snd ∩ τ₂.snd) {t : bierVertices K}
    (ht : bierRayGen t ∉ bierCone τ₁ ∨ bierRayGen t ∉ bierCone τ₂) :
    Sum.elim (fun i ↦ if i ∈ S then a else 0) (fun j ↦ if j ∈ T then b else 0) t.1 = 0 := by
  have hk {τ : BierExtendedFace K} (h : bierRayGen t ∉ bierCone τ) : t.1 ∉ τ.toFinset :=
    mt (bierRayGen_mem_bierCone_iff hK).mpr h
  rcases ht1 : t.1 with i | j <;> simp only [Sum.elim_inl, Sum.elim_inr, ite_eq_right_iff]
  · intro hi; have h := Finset.mem_inter.mp (hS hi)
    exact ht.elim (fun h1 ↦ False.elim (hk h1 (by simp [BierExtendedFace.toFinset_def, ht1, h.1])))
      (fun h2 ↦ False.elim (hk h2 (by simp [BierExtendedFace.toFinset_def, ht1, h.2])))
  · intro hj; have h := Finset.mem_inter.mp (hT hj)
    exact ht.elim (fun h1 ↦ False.elim (hk h1 (by simp [BierExtendedFace.toFinset_def, ht1, h.1])))
      (fun h2 ↦ False.elim (hk h2 (by simp [BierExtendedFace.toFinset_def, ht1, h.2])))

/-- **Proposition 16 (adjacent chambers & wall relations for $\Lambda$, $V$, $X$,
`bier_fans-3.tex:594-609`)**: each ridge configuration gives adjacent chambers and its wall
relation. -/
theorem areAdjacentChambers_and_wallRelation_of_isLambdaConfig {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hL : IsLambdaConfig K X c₁ c₂) :
    let τ₁ := boundaryPairFacet hK hL.isBoundaryPair_left
    let τ₂ := boundaryPairFacet hK hL.isBoundaryPair_right
    ∃ (hc₁ : Sum.inl c₁ ∈ bierVertices K) (hc₂ : Sum.inl c₂ ∈ bierVertices K),
      let r : bierVertices K := ⟨.inl c₁, hc₁⟩
      let s : bierVertices K := ⟨.inl c₂, hc₂⟩
      let γ : bierVertices K → ℝ := fun t ↦
        Sum.elim (fun i ↦ if i ∈ X then (1 : ℝ) else 0)
          (fun j ↦ if j ∈ (X ∪ {c₁, c₂})ᶜ then (-1 : ℝ) else 0) t.1
      (bierFan hK).AreAdjacentChambers bierRayGen (bierCone τ₁) (bierCone τ₂) r s ∧
        (∀ t, (bierRayGen t ∉ bierCone τ₁ ∨ bierRayGen t ∉ bierCone τ₂) → γ t = 0) ∧
        (1 : ℝ) • bierRayGen r + (1 : ℝ) • bierRayGen s + ∑ t, γ t • bierRayGen t = 0 := by
  intro τ₁ τ₂
  have hc₁ : Sum.inl c₁ ∈ bierVertices K := mem_bierVertices_inl_of_ideal τ₁.fst_mem
    (by rw [boundaryPairFacet_fst]; exact Finset.mem_insert_self _ _)
  have hc₂ : Sum.inl c₂ ∈ bierVertices K := mem_bierVertices_inl_of_ideal τ₂.fst_mem
    (by rw [boundaryPairFacet_fst]; exact Finset.mem_insert_self _ _)
  refine ⟨hc₁, hc₂, (areAdjacentChambers_bierCone_iff hK (boundaryPairFacet_rest_card hK _)
    (boundaryPairFacet_rest_card hK _)).mpr ⟨fun h ↦ hL.1 (Sum.inl.inj (congrArg Subtype.val h)),
    by simp [BierExtendedFace.toFinset_def], by simp [BierExtendedFace.toFinset_def],
    fun v ↦ ?_⟩, fun t ht ↦ wall_elim_eq_zero hK 1 (-1) X (X ∪ {c₁, c₂})ᶜ
      (Finset.subset_inter (Finset.subset_insert _ _) (Finset.subset_insert _ _))
      (Finset.subset_inter Finset.Subset.rfl Finset.Subset.rfl) ht, ?_⟩
  · rcases v with i | j <;> simp only [BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, boundaryPairFacet_fst, boundaryPairFacet_snd, Finset.mem_insert,
      ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, and_true, iff_self]
    exact ⟨fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ absurd e hne)
        (fun hi ↦ ⟨.inr hi, fun e ↦ hL.2.2.1 (e ▸ hi)⟩),
      fun ⟨h, hne⟩ ↦ h.elim (fun e ↦ absurd e hne)
        (fun hi ↦ ⟨.inr hi, fun e ↦ hL.2.1 (e ▸ hi)⟩)⟩
  · rw [sum_bierVertices_elim_ray (1 : ℝ) (-1 : ℝ) X (X ∪ {c₁, c₂})ᶜ
      (fun i hi ↦ mem_bierVertices_inl_of_ideal hL.2.2.2.1 hi)
      (fun j hj ↦ mem_bierVertices_inr_of_notMem_subset ⟨c₁, by simp⟩ hL.2.2.2.2.2.2
        (Finset.mem_compl.mp hj))]
    have htot := sum_partition_four (fun k : Fin n ↦ -stdCircuit k) X hL.1 hL.2.1 hL.2.2.1
    simp only [Finset.sum_neg_distrib, sum_stdCircuit, neg_zero] at htot
    simpa [one_smul, neg_one_smul, neg_smul, add_assoc, bierRayGen_apply] using htot

theorem areAdjacentChambers_and_wallRelation_of_isVConfig {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hV : IsVConfig K X c₁ c₂) :
    let τ₁ := boundaryPairFacet hK hV.isBoundaryPair_left
    let τ₂ := boundaryPairFacet hK hV.isBoundaryPair_right
    ∃ (hc₂ : Sum.inr c₂ ∈ bierVertices K) (hc₁ : Sum.inr c₁ ∈ bierVertices K),
      let r : bierVertices K := ⟨.inr c₂, hc₂⟩
      let s : bierVertices K := ⟨.inr c₁, hc₁⟩
      let γ : bierVertices K → ℝ := fun t ↦
        Sum.elim (fun i ↦ if i ∈ X then (-1 : ℝ) else 0)
          (fun j ↦ if j ∈ (X ∪ {c₁, c₂})ᶜ then (1 : ℝ) else 0) t.1
      (bierFan hK).AreAdjacentChambers bierRayGen (bierCone τ₁) (bierCone τ₂) r s ∧
        (∀ t, (bierRayGen t ∉ bierCone τ₁ ∨ bierRayGen t ∉ bierCone τ₂) → γ t = 0) ∧
        (1 : ℝ) • bierRayGen r + (1 : ℝ) • bierRayGen s + ∑ t, γ t • bierRayGen t = 0 := by
  intro τ₁ τ₂
  have hc₂ := mem_bierVertices_inr_of_notMem_subset (Finset.insert_nonempty _ _) hV.2.2.2.2.1
    (fun h ↦ (Finset.mem_insert.mp h).elim hV.1.symm hV.2.2.1)
  have hc₁ := mem_bierVertices_inr_of_notMem_subset (Finset.insert_nonempty _ _) hV.2.2.2.2.2.1
    (fun h ↦ (Finset.mem_insert.mp h).elim hV.1 hV.2.1)
  refine ⟨hc₂, hc₁, (areAdjacentChambers_bierCone_iff hK (boundaryPairFacet_rest_card hK _)
    (boundaryPairFacet_rest_card hK _)).mpr ⟨fun h ↦
      hV.1.symm (Sum.inr.inj (congrArg Subtype.val h)),
    by simp [BierExtendedFace.toFinset_def, hV.1.symm, hV.2.2.1],
    by simp [BierExtendedFace.toFinset_def, hV.1, hV.2.1], fun v ↦ ?_⟩,
    fun t ht ↦ wall_elim_eq_zero hK (-1) 1 X (X ∪ {c₁, c₂})ᶜ
      (Finset.subset_inter Finset.Subset.rfl Finset.Subset.rfl)
      (Finset.subset_inter
        (by
          rw [boundaryPairFacet_snd]
          exact Finset.compl_subset_compl.mpr fun _ h ↦ by simp at h ⊢; tauto)
        (by
          rw [boundaryPairFacet_snd]
          exact Finset.compl_subset_compl.mpr fun _ h ↦ by simp at h ⊢; tauto)) ht, ?_⟩
  · rcases v with i | j <;> simp only [BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum,
      Finset.inr_mem_disjSum, boundaryPairFacet_fst, boundaryPairFacet_snd, Finset.mem_compl,
      Finset.mem_insert, not_or, ne_eq, Sum.inr.injEq, reduceCtorEq, not_false_eq_true, and_true,
      iff_self]
    by_cases hjc₁ : j = c₁ <;> by_cases hjc₂ : j = c₂ <;> simp [hjc₁, hjc₂, hV.1, hV.2.1, hV.2.2.1]
  · rw [sum_bierVertices_elim_ray (-1 : ℝ) (1 : ℝ) X (X ∪ {c₁, c₂})ᶜ
      (fun i hi ↦ mem_bierVertices_inl_of_ideal hV.2.2.2.1 hi)
      (fun j hj ↦ mem_bierVertices_inr_of_notMem_subset ⟨c₁, by simp⟩ hV.2.2.2.2.2.2
        (Finset.mem_compl.mp hj))]
    have htot := sum_partition_four (stdCircuit (n := n)) X hV.1.symm hV.2.2.1 hV.2.1
    rw [Finset.pair_comm c₂ c₁] at htot
    simpa [one_smul, neg_neg, add_assoc, bierRayGen_apply, sum_stdCircuit] using htot

theorem areAdjacentChambers_and_wallRelation_of_isXConfig {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {X : Finset (Fin n)} {c₁ c₂ : Fin n} (hX : IsXConfig K X c₁ c₂) :
    let τ₁ := boundaryPairFacet hK hX.isBoundaryPair_left
    let τ₂ := boundaryPairFacet hK hX.isBoundaryPair_right
    ∃ (hc₂L : Sum.inl c₂ ∈ bierVertices K) (hc₂R : Sum.inr c₂ ∈ bierVertices K),
      let r : bierVertices K := ⟨.inl c₂, hc₂L⟩
      let s : bierVertices K := ⟨.inr c₂, hc₂R⟩
      (bierFan hK).AreAdjacentChambers bierRayGen (bierCone τ₁) (bierCone τ₂) r s ∧
        (1 : ℝ) • bierRayGen r + (1 : ℝ) • bierRayGen s + ∑ _t : bierVertices K,
          (0 : ℝ) • bierRayGen _t = 0 := by
  intro τ₁ τ₂
  have hc₂L : Sum.inl c₂ ∈ bierVertices K := mem_bierVertices_inl_of_ideal τ₁.fst_mem
    (by rw [boundaryPairFacet_fst]; exact Finset.mem_insert_self _ _)
  have hc₂R := mem_bierVertices_inr_of_notMem_subset (Finset.insert_nonempty _ _) hX.2.2.2.2.2.1
    (fun h ↦ (Finset.mem_insert.mp h).elim hX.1.symm hX.2.2.1)
  refine ⟨hc₂L, hc₂R, (areAdjacentChambers_bierCone_iff hK (boundaryPairFacet_rest_card hK _)
    (boundaryPairFacet_rest_card hK _)).mpr ⟨by simp [Subtype.ext_iff],
    by simp [BierExtendedFace.toFinset_def],
    by simp [BierExtendedFace.toFinset_def, hX.1.symm, hX.2.2.1], fun v ↦ ?_⟩,
    by simp [bierRayGen_apply]⟩
  rcases v with i | j
  · simp only [BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum,
      boundaryPairFacet_fst, Finset.mem_insert, ne_eq, Sum.inl.injEq]
    by_cases hi : i = c₂ <;> simp [hi, hX.2.2.1]
  · simp only [BierExtendedFace.toFinset_def, Finset.inr_mem_disjSum, boundaryPairFacet_snd,
      Finset.mem_compl, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or, ne_eq,
      Sum.inr.injEq]
    by_cases hjc₁ : j = c₁ <;> by_cases hjc₂ : j = c₂ <;>
      simp [hjc₁, hjc₂, hX.1, hX.2.1, hX.2.2.1]

/-- **Proposition 16 (adjacent-chamber classification, `bier_fans-3.tex:594-609`)**:
adjacent chambers `(σ₁, σ₂)` across `(r, s)` in `bierFan hK` correspond 1-to-1 to $\Lambda$, $V$,
and (oriented) $X$ configurations. -/
theorem areAdjacentChambers_bierFan_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) {σ₁ σ₂ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)}
    {r s : bierVertices K} :
    (bierFan hK).AreAdjacentChambers bierRayGen σ₁ σ₂ r s ↔
      (∃ (X : Finset (Fin n)) (c₁ c₂ : Fin n) (hL : IsLambdaConfig K X c₁ c₂),
        σ₁ = bierCone (boundaryPairFacet hK hL.isBoundaryPair_left) ∧
        σ₂ = bierCone (boundaryPairFacet hK hL.isBoundaryPair_right) ∧
        r.1 = .inl c₁ ∧ s.1 = .inl c₂) ∨
      (∃ (X : Finset (Fin n)) (c₁ c₂ : Fin n) (hV : IsVConfig K X c₁ c₂),
        σ₁ = bierCone (boundaryPairFacet hK hV.isBoundaryPair_left) ∧
        σ₂ = bierCone (boundaryPairFacet hK hV.isBoundaryPair_right) ∧
        r.1 = .inr c₂ ∧ s.1 = .inr c₁) ∨
      (∃ (X : Finset (Fin n)) (c₁ c₂ : Fin n) (hX : IsXConfig K X c₁ c₂),
        σ₁ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_left) ∧
        σ₂ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_right) ∧
        r.1 = .inl c₂ ∧ s.1 = .inr c₂) ∨
      (∃ (X : Finset (Fin n)) (c₁ c₂ : Fin n) (hX : IsXConfig K X c₁ c₂),
        σ₂ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_left) ∧
        σ₁ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_right) ∧
        s.1 = .inl c₂ ∧ r.1 = .inr c₂) := by
  classical
  constructor
  · intro hadj
    have hnotR := hadj.notMem_right; have hnotL := hadj.notMem_left
    have hch := Convex.PolyhedralFan.areAdjacentChambers_iff.mp hadj
    obtain ⟨τ₁, hτ₁⟩ := (mem_bierFan_cones hK).mp hch.1.mem_cones
    obtain ⟨τ₂, hτ₂⟩ := (mem_bierFan_cones hK).mp hch.2.1.mem_cones
    subst hτ₁ hτ₂
    have hc₁ := (isChamber_bierCone_iff hK τ₁).mp hch.1
    have hc₂ := (isChamber_bierCone_iff hK τ₂).mp hch.2.1
    obtain ⟨hrs, hr1, hs2, hmem_iff⟩ := (areAdjacentChambers_bierCone_iff hK hc₁ hc₂).mp hadj
    have hr2 : r.1 ∉ τ₂.toFinset := fun h ↦ hnotR ((bierRayGen_mem_bierCone_iff hK).mpr h)
    have hs1 : s.1 ∉ τ₁.toFinset := fun h ↦ hnotL ((bierRayGen_mem_bierCone_iff hK).mpr h)
    have hmem_snd_iff {τ : BierExtendedFace K} {k : Fin n} (hr : τ.rest = {k}) (j : Fin n) :
        j ∈ τ.snd ↔ j ∉ τ.fst ∧ j ≠ k := by
      have h : j ∈ τ.rest ↔ j = k := by rw [hr, Finset.mem_singleton]
      have hd : j ∈ τ.fst → j ∉ τ.snd := fun h ↦ Finset.disjoint_left.mp τ.disjoint h
      rw [τ.mem_rest_iff] at h; tauto
    have hnotMem_K_of_snd {τ : BierExtendedFace K} {S : Finset (Fin n)} (hs : τ.snd = Sᶜ) :
        S ∉ K := fun hS ↦ ((mem_dual_ideal_iff_w hK τ.snd).mp τ.snd_mem) (hs ▸
      (compl_compl S).symm ▸ PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr hS))
    have hx_case {τ₁ τ₂ : BierExtendedFace K} (hc₁ : τ₁.rest.card = 1) (hc₂ : τ₂.rest.card = 1)
        {a b : Fin n} (ha1 : a ∈ τ₁.fst) (ha2 : a ∉ τ₂.fst) (hb2 : b ∈ τ₂.snd)
        (hm : ∀ v : Fin n ⊕ Fin n,
          (v ∈ τ₁.toFinset ∧ v ≠ .inl a) ↔ (v ∈ τ₂.toFinset ∧ v ≠ .inr b)) :
        ∃ (X : Finset (Fin n)) (c₁ c₂ : Fin n) (hX : IsXConfig K X c₁ c₂),
          bierCone τ₁ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_left) ∧
          bierCone τ₂ = bierCone (boundaryPairFacet hK hX.isBoundaryPair_right) ∧
          Sum.inl a = (.inl c₂ : Fin n ⊕ Fin n) ∧ Sum.inr b = (.inr c₂ : Fin n ⊕ Fin n) := by
      have hab : a = b := by_contra fun hne ↦ by
        have ha2s : a ∉ τ₂.snd := fun h ↦ Finset.disjoint_left.mp τ₁.disjoint ha1 <| by
          simpa [BierExtendedFace.toFinset_def] using ((hm (.inr a)).mpr
            ⟨by simp [BierExtendedFace.toFinset_def, h], by simp [hne]⟩).1
        obtain ⟨ν, hν⟩ := Finset.card_eq_one.mp hc₂
        have hτ₂r : τ₂.rest = {a} :=
          (Finset.mem_singleton.mp (hν ▸ τ₂.mem_rest_iff.mpr ⟨ha2, ha2s⟩)).symm ▸ hν
        have hτ₂s : τ₂.snd = (insert a τ₂.fst)ᶜ := by ext j; simp [hmem_snd_iff hτ₂r, and_comm]
        have hsub : insert a τ₂.fst ⊆ τ₁.fst := Finset.insert_subset_iff.mpr ⟨ha1, fun i hi ↦ by
          simpa [BierExtendedFace.toFinset_def] using ((hm (.inl i)).mpr
            ⟨by simp [BierExtendedFace.toFinset_def, hi], by simp⟩).1⟩
        exact ((mem_dual_ideal_iff_w hK τ₂.snd).mp τ₂.snd_mem) (by
          rw [hτ₂s, compl_compl]; exact K.faceIdeal.lower (Finset.coe_subset.mpr hsub) τ₁.fst_mem)
      subst hab; let X := τ₂.fst
      have h1f : τ₁.fst = insert a X := by
        ext i; by_cases hia : i = a <;> simp [hia, ha1]
        simpa [BierExtendedFace.toFinset_def, hia, X] using hm (.inl i)
      have h2s : τ₂.snd = insert a τ₁.snd := by
        ext j; by_cases hja : j = a <;> simp [hja, hb2]
        simpa [BierExtendedFace.toFinset_def, hja] using (hm (.inr j)).symm
      obtain ⟨c₁, hτ₂r⟩ := Finset.card_eq_one.mp hc₂
      have hc₁m := τ₂.mem_rest_iff.mp (hτ₂r ▸ Finset.mem_singleton_self c₁)
      have hc₁a : c₁ ≠ a := fun e ↦ hc₁m.2 (e ▸ hb2)
      obtain ⟨ν₁, hν₁⟩ := Finset.card_eq_one.mp hc₁
      have hτ₁r : τ₁.rest = {c₁} := (Finset.mem_singleton.mp (hν₁ ▸ τ₁.mem_rest_iff.mpr
        ⟨by simp [h1f, hc₁a, X, hc₁m.1],
          fun h ↦ hc₁m.2 (h2s ▸ Finset.mem_insert_of_mem h)⟩)).symm ▸ hν₁
      have h1s : τ₁.snd = (X ∪ {c₁, a})ᶜ := by ext j; simp [hmem_snd_iff hτ₁r, h1f]; tauto
      have h2s_eq : τ₂.snd = (insert c₁ X)ᶜ := by ext j; simp [hmem_snd_iff hτ₂r, X]; tauto
      have hX : IsXConfig K X c₁ a := ⟨hc₁a, hc₁m.1, ha2, τ₂.fst_mem,
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (h1f ▸ τ₁.fst_mem)).resolve_left
          (Finset.insert_ne_empty _ _), hnotMem_K_of_snd h2s_eq, hnotMem_K_of_snd h1s⟩
      exact ⟨X, c₁, a, hX, congrArg bierCone (BierExtendedFace.ext h1f h1s),
        congrArg bierCone (BierExtendedFace.ext rfl h2s_eq), rfl, rfl⟩
    rcases hr_eq : r.1 with a | a <;> rcases hs_eq : s.1 with b | b
    · have hab : a ≠ b := fun h ↦ hrs (Subtype.ext (hr_eq ▸ hs_eq ▸ h ▸ rfl))
      let X := τ₁.fst ∩ τ₂.fst
      have ha1 : a ∈ τ₁.fst := by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr1
      have hb2 : b ∈ τ₂.fst := by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs2
      have haX : a ∉ X := fun h ↦ hr2 (by
        simpa [BierExtendedFace.toFinset_def, hr_eq] using (Finset.mem_inter.mp h).2)
      have hbX : b ∉ X := fun h ↦ hs1 (by
        simpa [BierExtendedFace.toFinset_def, hs_eq] using (Finset.mem_inter.mp h).1)
      have h1f : τ₁.fst = insert a X := by
        ext i; have h1 := hmem_iff (.inl i)
        simp only [BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum, hr_eq, hs_eq, ne_eq,
          Sum.inl.injEq, X, Finset.mem_inter, Finset.mem_insert] at h1 ⊢
        by_cases hia : i = a
        · simp [hia, ha1]
        · simp [hia] at h1 ⊢; tauto
      have h2f : τ₂.fst = insert b X := by
        ext i; have h1 := hmem_iff (.inl i)
        simp only [BierExtendedFace.toFinset_def, Finset.inl_mem_disjSum, hr_eq, hs_eq, ne_eq,
          Sum.inl.injEq, X, Finset.mem_inter, Finset.mem_insert] at h1 ⊢
        by_cases hib : i = b
        · simp [hib, hb2]
        · simp [hib] at h1 ⊢; tauto
      have hsnd : τ₁.snd = τ₂.snd := by
        ext j; simpa [BierExtendedFace.toFinset_def, hr_eq, hs_eq] using hmem_iff (.inr j)
      obtain ⟨ν, hν⟩ := Finset.card_eq_one.mp hc₁
      have hrest1 : τ₁.rest = {b} := (Finset.mem_singleton.mp (hν ▸ τ₁.mem_rest_iff.mpr ⟨fun h ↦
        hs1 (by simpa [BierExtendedFace.toFinset_def, hs_eq] using h),
        fun h ↦ Finset.disjoint_left.mp τ₂.disjoint hb2 (hsnd ▸ h)⟩)).symm ▸ hν
      have hsnd_eq : τ₁.snd = (X ∪ {a, b})ᶜ := by ext k; simp [hmem_snd_iff hrest1, h1f]; tauto
      have hL : IsLambdaConfig K X a b := ⟨hab, haX, hbX,
        K.faceIdeal.lower (Finset.coe_subset.mpr Finset.inter_subset_left) τ₁.fst_mem,
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (h1f ▸ τ₁.fst_mem)).resolve_left
          (Finset.insert_ne_empty _ _),
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (h2f ▸ τ₂.fst_mem)).resolve_left
          (Finset.insert_ne_empty _ _), hnotMem_K_of_snd hsnd_eq⟩
      exact .inl ⟨X, a, b, hL, congrArg bierCone (BierExtendedFace.ext h1f hsnd_eq),
        congrArg bierCone (BierExtendedFace.ext h2f (hsnd.symm.trans hsnd_eq)), rfl, rfl⟩
    · obtain ⟨X, c₁, c₂, hX, h1, h2, hre, hse⟩ := hx_case hc₁ hc₂
        (by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr1)
        (by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr2)
        (by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs2)
        (fun v ↦ by simpa [hr_eq, hs_eq] using hmem_iff v)
      exact .inr (.inr (.inl ⟨X, c₁, c₂, hX, h1, h2, hre, hse⟩))
    · obtain ⟨X, c₁, c₂, hX, h1, h2, hre, hse⟩ := hx_case hc₂ hc₁
        (by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs2)
        (by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs1)
        (by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr1)
        (fun v ↦ by simpa [hr_eq, hs_eq] using (hmem_iff v).symm)
      exact .inr (.inr (.inr ⟨X, c₁, c₂, hX, h1, h2, hre, hse⟩))
    · have hab : b ≠ a := fun h ↦ hrs (Subtype.ext (hr_eq ▸ hs_eq ▸ h ▸ rfl))
      let X := τ₁.fst
      have ha1 : a ∈ τ₁.snd := by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr1
      have ha2 : a ∉ τ₂.snd := by simpa [BierExtendedFace.toFinset_def, hr_eq] using hr2
      have hb2 : b ∈ τ₂.snd := by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs2
      have hb1 : b ∉ τ₁.snd := by simpa [BierExtendedFace.toFinset_def, hs_eq] using hs1
      have hfst : τ₁.fst = τ₂.fst := by
        ext i; simpa [BierExtendedFace.toFinset_def, hr_eq, hs_eq] using hmem_iff (.inl i)
      have haX : a ∉ X := Finset.disjoint_right.mp τ₁.disjoint ha1
      have hbX : b ∉ X := fun h ↦ Finset.disjoint_right.mp τ₂.disjoint hb2 (hfst ▸ h)
      obtain ⟨ν₁, hν₁⟩ := Finset.card_eq_one.mp hc₁
      have hr1_eq : τ₁.rest = {b} :=
        (Finset.mem_singleton.mp (hν₁ ▸ τ₁.mem_rest_iff.mpr ⟨hbX, hb1⟩)).symm ▸ hν₁
      obtain ⟨ν₂, hν₂⟩ := Finset.card_eq_one.mp hc₂
      have hr2_eq : τ₂.rest = {a} := (Finset.mem_singleton.mp (hν₂ ▸ τ₂.mem_rest_iff.mpr
        ⟨fun h ↦ haX (by change a ∈ τ₁.fst; rwa [hfst]), ha2⟩)).symm ▸ hν₂
      have hs1_eq : τ₁.snd = (insert b X)ᶜ := by ext j; simp [hmem_snd_iff hr1_eq, X]; tauto
      have hs2_eq : τ₂.snd = (insert a X)ᶜ := by
        ext j; simp [hmem_snd_iff hr2_eq, ← hfst, X]; tauto
      have hK_b := hnotMem_K_of_snd hs1_eq; have hK_a := hnotMem_K_of_snd hs2_eq
      have hK_ab : X ∪ {b, a} ∉ K := fun h ↦ hK_b
        ((PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp (K.faceIdeal.lower
          (Finset.coe_subset.mpr fun k hk ↦ by simp at hk ⊢; tauto)
          (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (.inr h)))).resolve_left
          (Finset.insert_ne_empty _ _))
      exact .inr (.inl ⟨X, b, a, ⟨hab, hbX, haX, τ₁.fst_mem, hK_b, hK_a, hK_ab⟩,
        congrArg bierCone (BierExtendedFace.ext rfl hs1_eq),
        congrArg bierCone (BierExtendedFace.ext hfst.symm hs2_eq), rfl, rfl⟩)
  · rintro (⟨X, c₁, c₂, hL, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hV, rfl, rfl, hr, hs⟩ |
      ⟨X, c₁, c₂, hX, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hX, rfl, rfl, hs, hr⟩)
    · obtain ⟨_, _, hadj, _⟩ := areAdjacentChambers_and_wallRelation_of_isLambdaConfig hK hL
      convert hadj using 1 <;> exact Subtype.ext (by simp [hr, hs])
    · obtain ⟨_, _, hadj, _⟩ := areAdjacentChambers_and_wallRelation_of_isVConfig hK hV
      convert hadj using 1 <;> exact Subtype.ext (by simp [hr, hs])
    · obtain ⟨_, _, hadj, _⟩ := areAdjacentChambers_and_wallRelation_of_isXConfig hK hX
      convert hadj using 1 <;> exact Subtype.ext (by simp [hr, hs])
    · obtain ⟨_, _, hadj, _⟩ := areAdjacentChambers_and_wallRelation_of_isXConfig hK hX
      convert hadj.symm using 1 <;> exact Subtype.ext (by simp [hr, hs])

private noncomputable def adjOfRidgeConfig {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    {q : Finset (Fin n) × Fin n × Fin n // IsLambdaConfig K q.1 q.2.1 q.2.2} ⊕
      {q : Finset (Fin n) × Fin n × Fin n // IsVConfig K q.1 q.2.1 q.2.2} ⊕
      ({q : Finset (Fin n) × Fin n × Fin n // IsXConfig K q.1 q.2.1 q.2.2} × Bool) →
    {p : (PointedCone ℝ (ConvexBody.zeroSumSubspace n) ×
          PointedCone ℝ (ConvexBody.zeroSumSubspace n)) ×
        (bierVertices K × bierVertices K) //
      (bierFan hK).AreAdjacentChambers bierRayGen p.1.1 p.1.2 p.2.1 p.2.2}
  | .inl q => let h := areAdjacentChambers_and_wallRelation_of_isLambdaConfig hK q.2
    ⟨((bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)),
      (⟨.inl q.1.2.1, h.choose⟩, ⟨.inl q.1.2.2, h.choose_spec.choose⟩)),
      h.choose_spec.choose_spec.1⟩
  | .inr (.inl q) => let h := areAdjacentChambers_and_wallRelation_of_isVConfig hK q.2
    ⟨((bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)),
      (⟨.inr q.1.2.2, h.choose⟩, ⟨.inr q.1.2.1, h.choose_spec.choose⟩)),
      h.choose_spec.choose_spec.1⟩
  | .inr (.inr (q, false)) => let h := areAdjacentChambers_and_wallRelation_of_isXConfig hK q.2
    ⟨((bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)),
      (⟨.inl q.1.2.2, h.choose⟩, ⟨.inr q.1.2.2, h.choose_spec.choose⟩)),
      h.choose_spec.choose_spec.1⟩
  | .inr (.inr (q, true)) => let h := areAdjacentChambers_and_wallRelation_of_isXConfig hK q.2
    ⟨((bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left)),
      (⟨.inr q.1.2.2, h.choose_spec.choose⟩, ⟨.inl q.1.2.2, h.choose⟩)),
      h.choose_spec.choose_spec.1.symm⟩

/-- **Proposition 16 (1-to-1 ridge correspondence, `bier_fans-3.tex:594-609`)**: ordered pairs of
adjacent chambers `(σ₁, σ₂)` across `(r, s)` in `bierFan hK` correspond bijectively to
$\Lambda$-configurations, $V$-configurations, and Boolean-oriented $X$-configurations. -/
noncomputable def adjacentChambersEquivRidgeConfig {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    {p : (PointedCone ℝ (ConvexBody.zeroSumSubspace n) ×
          PointedCone ℝ (ConvexBody.zeroSumSubspace n)) ×
        (bierVertices K × bierVertices K) //
      (bierFan hK).AreAdjacentChambers bierRayGen p.1.1 p.1.2 p.2.1 p.2.2} ≃
    {q : Finset (Fin n) × Fin n × Fin n // IsLambdaConfig K q.1 q.2.1 q.2.2} ⊕
      {q : Finset (Fin n) × Fin n × Fin n // IsVConfig K q.1 q.2.1 q.2.2} ⊕
      ({q : Finset (Fin n) × Fin n × Fin n // IsXConfig K q.1 q.2.1 q.2.2} × Bool) := by
  have hinj : Function.Injective (adjOfRidgeConfig hK) := by
    intro q₁ q₂ hEq
    have hrs := congrArg (fun p ↦ (p.1.2.1.1, p.1.2.2.1)) hEq
    have hc := congrArg (fun p ↦ p.1.1) hEq
    have hx_eq {X X' : Finset (Fin n)} {c₁ c₁' c₂ : Fin n}
        (hX : IsXConfig K X c₁ c₂) (hX' : IsXConfig K X' c₁' c₂)
        (hτ : boundaryPairFacet hK hX.isBoundaryPair_right =
          boundaryPairFacet hK hX'.isBoundaryPair_right) : X = X' ∧ c₁ = c₁' := by
      have hXeq : X = X' := by simpa [boundaryPairFacet_fst] using congrArg BierExtendedFace.fst hτ
      subst hXeq; have hs := congrArg BierExtendedFace.snd hτ
      simp only [boundaryPairFacet_snd, compl_inj_iff] at hs
      exact ⟨rfl, (Finset.mem_insert.mp (hs ▸ Finset.mem_insert_self _ _)).resolve_right hX.2.1⟩
    rcases q₁ with ⟨⟨X, c₁, c₂⟩, hL⟩ | ⟨⟨X, c₁, c₂⟩, hV⟩ | ⟨⟨⟨X, c₁, c₂⟩, hX⟩, false | true⟩ <;>
      rcases q₂ with ⟨⟨X', c₁', c₂'⟩, hL'⟩ | ⟨⟨X', c₁', c₂'⟩, hV'⟩ |
        ⟨⟨⟨X', c₁', c₂'⟩, hX'⟩, false | true⟩ <;>
      dsimp only [adjOfRidgeConfig] at hrs hc <;>
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
        and_false, false_and] at hrs hc
    · rcases hrs with ⟨rfl, rfl⟩
      have hf := congrArg BierExtendedFace.fst ((bierCone_inj hK).mp hc.1)
      have hXeq : X = X' := by
        simpa [boundaryPairFacet_fst, Finset.erase_insert hL.2.1, Finset.erase_insert hL'.2.1] using
          congrArg (Finset.erase · c₁) hf
      subst hXeq; rfl
    · rcases hrs with ⟨rfl, rfl⟩
      have hXeq : X = X' := by
        simpa [boundaryPairFacet_fst] using
          congrArg BierExtendedFace.fst ((bierCone_inj hK).mp hc.1)
      subst hXeq; rfl
    · rcases hrs with ⟨rfl, -⟩; obtain ⟨rfl, rfl⟩ := hx_eq hX hX' ((bierCone_inj hK).mp hc.2); rfl
    · rcases hrs with ⟨rfl, -⟩; obtain ⟨rfl, rfl⟩ := hx_eq hX hX' ((bierCone_inj hK).mp hc.1); rfl
  have hsurj : Function.Surjective (adjOfRidgeConfig hK) := by
    rintro ⟨⟨⟨σ₁, σ₂⟩, ⟨r, s⟩⟩, hadj⟩
    have mk_eq {σ₁ σ₂ : PointedCone ℝ (ConvexBody.zeroSumSubspace n)} {r' s' r s : bierVertices K}
        (h1 : r' = r) (h2 : s' = s)
        (hadj' : (bierFan hK).AreAdjacentChambers bierRayGen σ₁ σ₂ r' s')
        (hadj : (bierFan hK).AreAdjacentChambers bierRayGen σ₁ σ₂ r s) :
        (⟨((σ₁, σ₂), (r', s')), hadj'⟩ :
          {p : (PointedCone ℝ (ConvexBody.zeroSumSubspace n) ×
                PointedCone ℝ (ConvexBody.zeroSumSubspace n)) ×
              (bierVertices K × bierVertices K) //
            (bierFan hK).AreAdjacentChambers bierRayGen p.1.1 p.1.2 p.2.1 p.2.2}) =
          ⟨((σ₁, σ₂), (r, s)), hadj⟩ :=
      Subtype.ext (Prod.ext rfl (Prod.ext h1 h2))
    rcases (areAdjacentChambers_bierFan_iff hK).mp hadj with
      ⟨X, c₁, c₂, hL, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hV, rfl, rfl, hr, hs⟩ |
      ⟨X, c₁, c₂, hX, rfl, rfl, hr, hs⟩ | ⟨X, c₁, c₂, hX, rfl, rfl, hs, hr⟩
    · exact ⟨.inl ⟨(X, c₁, c₂), hL⟩,
        mk_eq (Subtype.ext hr.symm) (Subtype.ext hs.symm) _ hadj⟩
    · exact ⟨.inr (.inl ⟨(X, c₁, c₂), hV⟩),
        mk_eq (Subtype.ext hr.symm) (Subtype.ext hs.symm) _ hadj⟩
    · exact ⟨.inr (.inr (⟨(X, c₁, c₂), hX⟩, false)),
        mk_eq (Subtype.ext hr.symm) (Subtype.ext hs.symm) _ hadj⟩
    · exact ⟨.inr (.inr (⟨(X, c₁, c₂), hX⟩, true)),
        mk_eq (Subtype.ext hr.symm) (Subtype.ext hs.symm) _ hadj⟩
  exact (Equiv.ofBijective (adjOfRidgeConfig hK) ⟨hinj, hsurj⟩).symm

/-- Chamber pair and vertex pair produced by `(adjacentChambersEquivRidgeConfig hK).symm` on a
$\Lambda$-configuration. -/
theorem adjacentChambersEquivRidgeConfig_symm_apply_inl {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (q : {q : Finset (Fin n) × Fin n × Fin n // IsLambdaConfig K q.1 q.2.1 q.2.2}) :
    ((adjacentChambersEquivRidgeConfig hK).symm (.inl q)).1.1 =
      (bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)) ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inl q)).1.2.1.1 = .inl q.1.2.1 ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inl q)).1.2.2.1 = .inl q.1.2.2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Chamber pair and vertex pair produced by `(adjacentChambersEquivRidgeConfig hK).symm` on a
$V$-configuration. -/
theorem adjacentChambersEquivRidgeConfig_symm_apply_inr_inl {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (q : {q : Finset (Fin n) × Fin n × Fin n // IsVConfig K q.1 q.2.1 q.2.2}) :
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inl q))).1.1 =
      (bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)) ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inl q))).1.2.1.1 = .inr q.1.2.2 ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inl q))).1.2.2.1 = .inr q.1.2.1 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Chamber pair and vertex pair produced by `(adjacentChambersEquivRidgeConfig hK).symm` on a
positively-oriented $X$-configuration. -/
theorem adjacentChambersEquivRidgeConfig_symm_apply_inr_inr_false {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (q : {q : Finset (Fin n) × Fin n × Fin n // IsXConfig K q.1 q.2.1 q.2.2}) :
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, false)))).1.1 =
      (bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)) ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, false)))).1.2.1.1 =
      .inl q.1.2.2 ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, false)))).1.2.2.1 =
      .inr q.1.2.2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Chamber pair and vertex pair produced by `(adjacentChambersEquivRidgeConfig hK).symm` on a
negatively-oriented $X$-configuration. -/
theorem adjacentChambersEquivRidgeConfig_symm_apply_inr_inr_true {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (q : {q : Finset (Fin n) × Fin n × Fin n // IsXConfig K q.1 q.2.1 q.2.2}) :
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, true)))).1.1 =
      (bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right),
       bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left)) ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, true)))).1.2.1.1 =
      .inr q.1.2.2 ∧
    ((adjacentChambersEquivRidgeConfig hK).symm (.inr (.inr (q, true)))).1.2.2.1 =
      .inl q.1.2.2 := by
  exact ⟨rfl, rfl, rfl⟩

/-- Characterization of when `adjacentChambersEquivRidgeConfig` maps to a $\Lambda$-configuration.
-/
theorem adjacentChambersEquivRidgeConfig_eq_inl_iff {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    (p : {p : (PointedCone ℝ (ConvexBody.zeroSumSubspace n) ×
          PointedCone ℝ (ConvexBody.zeroSumSubspace n)) ×
        (bierVertices K × bierVertices K) //
      (bierFan hK).AreAdjacentChambers bierRayGen p.1.1 p.1.2 p.2.1 p.2.2})
    (q : {q : Finset (Fin n) × Fin n × Fin n // IsLambdaConfig K q.1 q.2.1 q.2.2}) :
    adjacentChambersEquivRidgeConfig hK p = .inl q ↔
      p.1.1 = (bierCone (boundaryPairFacet hK q.2.isBoundaryPair_left),
        bierCone (boundaryPairFacet hK q.2.isBoundaryPair_right)) ∧
      p.1.2.1.1 = .inl q.1.2.1 ∧ p.1.2.2.1 = .inl q.1.2.2 := by
  rw [← Equiv.eq_symm_apply]
  refine ⟨fun hp ↦ hp ▸ adjacentChambersEquivRidgeConfig_symm_apply_inl hK q, ?_⟩
  rintro ⟨h1, h2, h3⟩
  exact Subtype.ext (Prod.ext h1 (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))

end PropRidges

end Papers.arxiv_2108_00618
