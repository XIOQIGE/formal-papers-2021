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

public import PaperLib.Geometry.Convex.LpProjectionBody.Bodies
public import PaperLib.Topology.ComplementPolyhedralProduct.AlexanderDual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Shared Definitions for Bier Fans, Extremal Volume, and Generalized Permutohedra

Core carriers, constructions, and `@[simp]` APIs for the formalization of `arXiv:2108.00618v1`
(`bier_fans-3.tex`), built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` types inside `namespace Papers.arxiv_2108_00618`:

- **Zero-sum ambient space & circuits**: `ConvexBody.zeroSumSubspace`, `stdCircuit`,
  `oppFacetBarycenter`, `circuitCombination`, `IsCircuit`, `IsEquiangularCircuit`.
- **Deleted joins, Bier spheres & extended face poset**: `IsProperComplex`, `deletedJoin`,
  `bierSphere`, `bierVertices`, `bierSphereAbstract`, `BierExtendedFace`.
- **Preposets, braid cones & Bier cones**: `IsPreposet`, `IsPreposetContraction`, `bierGenRel`,
  `bierPreposet`, `preposetBraidCone`, `bierCone`, `braidPermCone`.
- **Starshaped realizations, volume & balanced complexes**: `simplexRealization`, `bierSimplex`,
  `bierRealization`, `starBody`, `canonicalStarBody`, `boundaryCount`, `bierFacetCount`,
  `simplexBaseVol`, `vkfPolytope`, `skeletonComplex`, `IsBalancedComplex`, `oddMedianPolytope`.

## Main declarations

- `Papers.arxiv_2108_00618.stdCircuit`, `Papers.arxiv_2108_00618.oppFacetBarycenter`,
  `Papers.arxiv_2108_00618.IsCircuit`, `Papers.arxiv_2108_00618.deletedJoin`,
  `Papers.arxiv_2108_00618.bierSphere`, `Papers.arxiv_2108_00618.BierExtendedFace`
- `Papers.arxiv_2108_00618.bierPreposet`, `Papers.arxiv_2108_00618.bierCone`,
  `Papers.arxiv_2108_00618.braidPermCone`, `Papers.arxiv_2108_00618.starBody`,
  `Papers.arxiv_2108_00618.vkfPolytope`, `Papers.arxiv_2108_00618.IsBalancedComplex`

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Eq. (1), Section 1 (`bier_fans-3.tex:135-155`): `deletedJoin`, `bierSphere`, `BierExtendedFace`,
  `ConvexBody.zeroSumSubspace`, `braidPermCone`.
- Section 1.1, Eq. (3), Eq. (4) (`bier_fans-3.tex:157-176`): `IsPreposet`,
  `IsPreposetContraction`, `bierGenRel`, `bierPreposet`, `preposetBraidCone`, `bierCone`.
- Section 2, Eq. (12)–(16) (`bier_fans-3.tex:296-374`):
  `simplexRealization`, `bierRealization`, `starBody`, `boundaryCount`, `bierFacetCount`,
  `simplexBaseVol`, `vkfPolytope`, `skeletonComplex`, `IsBalancedComplex`.
- Definition 12, Theorem 13 (`bier_fans-3.tex:543-552`): `paperHypersimplex`, `oddMedianPolytope`.

## Formalization Notes

- In Eq. (3) (`bier_fans-3.tex:166-170`), `bierPreposet` uses the
  reflexive-transitive closure `Relation.ReflTransGen` of `bierGenRel` so that `bierPreposet` is a
  genuine preposet and Lemma 2 holds identically (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function MeasureTheory Set Sum
open scoped Pointwise RealInnerProductSpace

/-! ### 1. Zero-sum ambient hyperplane and circuits -/

/-- The canonical zero-sum circuit vector `δᵢ = eᵢ - (1 / n) ∑ₖ eₖ ∈ H₀`. -/
noncomputable def stdCircuit {n : ℕ} (i : Fin n) : ConvexBody.zeroSumSubspace n :=
  ⟨WithLp.toLp 2 (fun j : Fin n ↦ (if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹), by
    rw [ConvexBody.mem_zeroSumSubspace]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
    simp [Finset.sum_sub_distrib, hn]⟩

theorem stdCircuit_def {n : ℕ} (i : Fin n) :
    (stdCircuit i).1 =
      WithLp.toLp 2 (fun j : Fin n ↦ (if j = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) := by
  rfl

@[simp]
theorem stdCircuit_apply {n : ℕ} (i j : Fin n) :
    (stdCircuit i).1 j = (if j = i then 1 else 0) - (n : ℝ)⁻¹ := by
  rfl

/-- The barycenter `δ̂ᵢ` of the facet of `Conv{δₖ}` opposite to `δᵢ`. -/
noncomputable def oppFacetBarycenter {n : ℕ} (i : Fin n) : ConvexBody.zeroSumSubspace n :=
  ((n - 1 : ℝ))⁻¹ • ∑ k ∈ Finset.univ.erase i, stdCircuit k

theorem oppFacetBarycenter_def {n : ℕ} (i : Fin n) :
    oppFacetBarycenter i = ((n - 1 : ℝ))⁻¹ • ∑ k ∈ Finset.univ.erase i, stdCircuit k := by
  rfl

/-- The linear combination map `Λ(λ) = ∑ᵢ λᵢ uᵢ` associated with `u : Fin n → E`. -/
noncomputable def circuitCombination {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (u : Fin n → E) : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun lam := ∑ i : Fin n, lam i • u i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul, Finset.smul_sum]

@[simp]
theorem circuitCombination_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (u : Fin n → E) (lam : Fin n → ℝ) :
    circuitCombination u lam = ∑ i : Fin n, lam i • u i := by
  rfl

/-- A family `u : Fin n → E` is a **circuit** if `Λ(λ) = ∑ᵢ λᵢ uᵢ` is surjective with kernel
spanned by the all-ones vector `(1, …, 1)`. -/
def IsCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E) : Prop :=
  1 ≤ n ∧ Function.Surjective (circuitCombination u) ∧
    LinearMap.ker (circuitCombination u) = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)}

theorem isCircuit_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {u : Fin n → E} :
    IsCircuit u ↔ 1 ≤ n ∧ Function.Surjective (circuitCombination u) ∧
      LinearMap.ker (circuitCombination u) = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)} := by
  rfl

/-- A circuit in an inner product space is **polar-normalized** (equiangular with
`⟪uᵢ, uⱼ⟫ = n δᵢⱼ - 1`) so that the simplex `Δ = Conv{uᵢ}` satisfies `Δ° = -Δ` literally. -/
def IsEquiangularCircuit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (u : Fin n → E) : Prop :=
  IsCircuit u ∧ ∀ i j : Fin n, ⟪u i, u j⟫ = (if i = j then (n : ℝ) else 0) - 1

theorem isEquiangularCircuit_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {u : Fin n → E} :
    IsEquiangularCircuit u ↔
      IsCircuit u ∧ ∀ i j : Fin n, ⟪u i, u j⟫ = (if i = j then (n : ℝ) else 0) - 1 := by
  rfl

/-! ### 2. Proper complexes, deleted joins, Bier spheres, and extended face posets -/

/-- `K` is a proper simplicial complex `∅ ∈ K ⊂neq 2^{[n]}` when `1 ≤ n` and `univ ∉ K`. -/
def IsProperComplex {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) : Prop :=
  1 ≤ n ∧ (Finset.univ : Finset (Fin n)) ∉ K

@[simp]
theorem isProperComplex_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} :
    IsProperComplex K ↔ 1 ≤ n ∧ (Finset.univ : Finset (Fin n)) ∉ K := by
  rfl

/-- Combinatorial deleted join `K *Δ L` of two pre-abstract simplicial complexes on the same vertex
type `ι`, consisting of nonempty faces of `K.join L` with disjoint left and right supports. -/
def deletedJoin {ι : Type*} (K L : PreAbstractSimplicialComplex ι) :
    PreAbstractSimplicialComplex (ι ⊕ ι) where
  faces := {σ : Finset (ι ⊕ ι) | σ ∈ K.join L ∧ Disjoint σ.toLeft σ.toRight}
  isRelLowerSet_faces := by
    intro σ hσ
    rcases hσ with ⟨hjoin, hdisj⟩
    refine ⟨((K.join L).isRelLowerSet_faces hjoin).1, fun {τ} hτσ hτ ↦ ?_⟩
    exact ⟨((K.join L).isRelLowerSet_faces hjoin).2 hτσ hτ,
      hdisj.mono (toLeft_subset_toLeft hτσ) (toRight_subset_toRight hτσ)⟩

@[simp]
theorem mem_deletedJoin_iff {ι : Type*} {K L : PreAbstractSimplicialComplex ι}
    {σ : Finset (ι ⊕ ι)} :
    σ ∈ deletedJoin K L ↔
      σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) ∧ (σ.toRight = ∅ ∨ σ.toRight ∈ L) ∧
        Disjoint σ.toLeft σ.toRight := by
  change (σ ∈ K.join L ∧ Disjoint σ.toLeft σ.toRight) ↔ _
  rw [PreAbstractSimplicialComplex.mem_join_iff]
  tauto

theorem disjSum_mem_deletedJoin_iff {ι : Type*} {K L : PreAbstractSimplicialComplex ι}
    {s t : Finset ι} :
    s.disjSum t ∈ deletedJoin K L ↔
      (s.Nonempty ∨ t.Nonempty) ∧ (s = ∅ ∨ s ∈ K) ∧ (t = ∅ ∨ t ∈ L) ∧ Disjoint s t := by
  rw [mem_deletedJoin_iff, toLeft_disjSum, toRight_disjSum, Finset.nonempty_iff_ne_empty,
    Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty, ne_eq, Finset.disjSum_eq_empty]
  tauto

/-- The **Bier sphere** `Bier(K) = K *Δ K°` of a simplicial complex `K` on `Fin n`. -/
def bierSphere {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    PreAbstractSimplicialComplex (Fin n ⊕ Fin n) :=
  deletedJoin K K.alexanderDual

theorem bierSphere_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    bierSphere K = deletedJoin K K.alexanderDual := by
  rfl

@[simp]
theorem mem_bierSphere_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {σ : Finset (Fin n ⊕ Fin n)} :
    σ ∈ bierSphere K ↔
      σ.Nonempty ∧ (σ.toLeft = ∅ ∨ σ.toLeft ∈ K) ∧
        (σ.toRight = ∅ ∨ σ.toRight ∈ K.alexanderDual) ∧ Disjoint σ.toLeft σ.toRight := by
  rw [bierSphere_def, mem_deletedJoin_iff]

/-- The active vertex finset `Vert(Bier(K))` consisting of all `v : Fin n ⊕ Fin n` with
`{v} ∈ Bier(K)`. -/
noncomputable def bierVertices {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Finset (Fin n ⊕ Fin n) :=
  @Finset.filter (Fin n ⊕ Fin n)
    (fun v ↦ ({v} : Finset (Fin n ⊕ Fin n)) ∈ bierSphere K) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_bierVertices_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {v : Fin n ⊕ Fin n} :
    v ∈ bierVertices K ↔ ({v} : Finset (Fin n ⊕ Fin n)) ∈ bierSphere K := by
  simp [bierVertices]

/-- `Bier(K)` bundled as an `AbstractSimplicialComplex` on its active vertex type
`bierVertices K`. -/
noncomputable def bierSphereAbstract {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    AbstractSimplicialComplex (bierVertices K) where
  faces := {τ : Finset (bierVertices K) | τ.map (Embedding.subtype _) ∈ bierSphere K}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨by
      rcases σ.eq_empty_or_nonempty with rfl | hne
      · exact False.elim (Finset.not_nonempty_empty ((bierSphere K).isRelLowerSet_faces hσ).1)
      · exact hne, fun {τ} hτσ hτ ↦ ?_⟩
    exact ((bierSphere K).isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ) hτ.map
  singleton_mem v := by
    change ({v} : Finset (bierVertices K)).map (Embedding.subtype _) ∈ bierSphere K
    simpa using (mem_bierVertices_iff.mp v.2)

@[simp]
theorem mem_bierSphereAbstract_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {τ : Finset (bierVertices K)} :
    τ ∈ bierSphereAbstract K ↔ τ.map (Embedding.subtype _) ∈ bierSphere K := by
  rfl

/-- An element `τ = (A₁, A₂; B)` of the **extended face poset** `FaceBier₀(K)` (including the empty
simplex `(∅, ∅; [n])`), where `A₁ ∈ K.faceIdeal`, `A₂ ∈ K°.faceIdeal`, and `Disjoint A₁ A₂`. -/
@[ext]
structure BierExtendedFace {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) where
  /-- Left face component `A₁` from `K`. -/
  fst : Finset (Fin n)
  /-- Right face component `A₂` from `K°`. -/
  snd : Finset (Fin n)
  /-- `A₁` belongs to the face ideal of `K` (`A₁ = ∅ ∨ A₁ ∈ K`). -/
  fst_mem : (fst : Set (Fin n)) ∈ K.faceIdeal
  /-- `A₂` belongs to the face ideal of `K°` (`A₂ = ∅ ∨ A₂ ∈ K°`). -/
  snd_mem : (snd : Set (Fin n)) ∈ K.alexanderDual.faceIdeal
  /-- `A₁` and `A₂` are disjoint subsets of `Fin n`. -/
  disjoint : Disjoint fst snd

namespace BierExtendedFace

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}

/-- The complementary block `B = [n] \ (A₁ ∪ A₂)` in the extended notation `τ = (A₁, A₂; B)`. -/
def rest (τ : BierExtendedFace K) : Finset (Fin n) := (τ.fst ∪ τ.snd)ᶜ

@[simp]
theorem mem_rest_iff (τ : BierExtendedFace K) {i : Fin n} :
    i ∈ τ.rest ↔ i ∉ τ.fst ∧ i ∉ τ.snd := by
  simp [rest]

/-- The upper interval endpoint `Y = A₂ᶜ = A₁ ∪ B` in the interval notation `(A₁, A₂ᶜ)`. -/
def upper (τ : BierExtendedFace K) : Finset (Fin n) := τ.sndᶜ

@[simp]
theorem mem_upper_iff (τ : BierExtendedFace K) {i : Fin n} :
    i ∈ τ.upper ↔ i ∉ τ.snd := by
  simp [upper]

/-- Underlying finset in `Fin n ⊕ Fin n` of an extended Bier face. -/
def toFinset (τ : BierExtendedFace K) : Finset (Fin n ⊕ Fin n) := τ.fst.disjSum τ.snd

theorem toFinset_def (τ : BierExtendedFace K) : τ.toFinset = τ.fst.disjSum τ.snd := by
  rfl

@[simp]
theorem toLeft_toFinset (τ : BierExtendedFace K) : τ.toFinset.toLeft = τ.fst := by
  simp [toFinset]

@[simp]
theorem toRight_toFinset (τ : BierExtendedFace K) : τ.toFinset.toRight = τ.snd := by
  simp [toFinset]

instance instPartialOrder : PartialOrder (BierExtendedFace K) where
  le τ₁ τ₂ := τ₁.fst ⊆ τ₂.fst ∧ τ₁.snd ⊆ τ₂.snd
  le_refl τ := ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    BierExtendedFace.ext (Finset.Subset.antisymm h₁₂.1 h₂₁.1)
      (Finset.Subset.antisymm h₁₂.2 h₂₁.2)

@[simp]
theorem le_iff {τ₁ τ₂ : BierExtendedFace K} :
    τ₁ ≤ τ₂ ↔ τ₁.fst ⊆ τ₂.fst ∧ τ₁.snd ⊆ τ₂.snd := by
  rfl

instance instOrderBot : OrderBot (BierExtendedFace K) where
  bot := ⟨∅, ∅, by simp, by simp, disjoint_empty_left _⟩
  bot_le _ := ⟨empty_subset _, empty_subset _⟩

@[simp]
theorem bot_fst : (⊥ : BierExtendedFace K).fst = ∅ := by
  rfl

@[simp]
theorem bot_snd : (⊥ : BierExtendedFace K).snd = ∅ := by
  rfl

@[simp]
theorem bot_rest : (⊥ : BierExtendedFace K).rest = Finset.univ := by
  ext i; simp

instance instSemilatticeInf : SemilatticeInf (BierExtendedFace K) where
  inf τ₁ τ₂ :=
    ⟨τ₁.fst ∩ τ₂.fst, τ₁.snd ∩ τ₂.snd,
      K.faceIdeal.lower (by simp) τ₁.fst_mem,
      K.alexanderDual.faceIdeal.lower (by simp) τ₁.snd_mem,
      τ₁.disjoint.mono inter_subset_left inter_subset_left⟩
  inf_le_left _ _ := ⟨inter_subset_left, inter_subset_left⟩
  inf_le_right _ _ := ⟨inter_subset_right, inter_subset_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨subset_inter h₁.1 h₂.1, subset_inter h₁.2 h₂.2⟩

@[simp]
theorem inf_fst (τ₁ τ₂ : BierExtendedFace K) : (τ₁ ⊓ τ₂).fst = τ₁.fst ∩ τ₂.fst := by
  rfl

@[simp]
theorem inf_snd (τ₁ τ₂ : BierExtendedFace K) : (τ₁ ⊓ τ₂).snd = τ₁.snd ∩ τ₂.snd := by
  rfl

noncomputable instance instFintype : Fintype (BierExtendedFace K) :=
  Fintype.ofInjective (fun τ : BierExtendedFace K ↦ (τ.fst, τ.snd))
    (fun _ _ h ↦ BierExtendedFace.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

end BierExtendedFace

/-! ### 3. Preposets, contractions, braid cones, and Bier cones -/

/-- A binary relation `R` on `α` is a **preposet** if it is reflexive and transitive. -/
def IsPreposet {α : Type*} (R : α → α → Prop) : Prop :=
  (∀ x, R x x) ∧ ∀ x y z, R x y → R y z → R x z

theorem isPreposet_iff {α : Type*} {R : α → α → Prop} :
    IsPreposet R ↔ (∀ x, R x x) ∧ ∀ x y z, R x y → R y z → R x z := by
  rfl

/-- `Q` is a **contraction** of preposet `R` (Postnikov–Reiner–Williams, Section 3.3) if `R` and
`Q` are preposets, `R ≤ Q`, and `Q` is generated transitively by `R` together with reversals
`R b a` of `R`-relations identified in `Q` (`Q a b ∧ Q b a`). -/
def IsPreposetContraction {α : Type*} (R Q : α → α → Prop) : Prop :=
  IsPreposet R ∧ IsPreposet Q ∧ (∀ x y, R x y → Q x y) ∧
    ∀ x y, Q x y → Relation.ReflTransGen (fun a b ↦ R a b ∨ (R b a ∧ Q a b ∧ Q b a)) x y

theorem isPreposetContraction_iff {α : Type*} {R Q : α → α → Prop} :
    IsPreposetContraction R Q ↔
      IsPreposet R ∧ IsPreposet Q ∧ (∀ x y, R x y → Q x y) ∧
        ∀ x y, Q x y →
          Relation.ReflTransGen (fun a b ↦ R a b ∨ (R b a ∧ Q a b ∧ Q b a)) x y := by
  rfl

/-- Generating relation `ρ_τ = (A₁ × B) ∪ (B × B) ∪ (B × A₂)` of an extended Bier face `τ`. -/
def bierGenRel {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (τ : BierExtendedFace K)
    (i j : Fin n) : Prop :=
  (i ∈ τ.fst ∧ j ∈ τ.rest) ∨ (i ∈ τ.rest ∧ j ∈ τ.rest) ∨ (i ∈ τ.rest ∧ j ∈ τ.snd)

@[simp]
theorem bierGenRel_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) {i j : Fin n} :
    bierGenRel τ i j ↔
      (i ∈ τ.fst ∧ j ∈ τ.rest) ∨ (i ∈ τ.rest ∧ j ∈ τ.rest) ∨ (i ∈ τ.rest ∧ j ∈ τ.snd) := by
  rfl

/-- The preposet `≼_τ` generated by `ρ_τ` via reflexive-transitive closure. -/
def bierPreposet {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (τ : BierExtendedFace K) :
    Fin n → Fin n → Prop :=
  Relation.ReflTransGen (bierGenRel τ)

theorem bierPreposet_def {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) :
    bierPreposet τ = Relation.ReflTransGen (bierGenRel τ) := by
  rfl

/-- The braid cone `Cone(R) = {x ∈ H₀ | ∀ i j, R i j → xᵢ ≤ xⱼ}` of a binary relation `R`. -/
noncomputable def preposetBraidCone {n : ℕ} (R : Fin n → Fin n → Prop) :
    PointedCone ℝ (ConvexBody.zeroSumSubspace n) where
  carrier := {x : ConvexBody.zeroSumSubspace n | ∀ i j, R i j → x.1 i ≤ x.1 j}
  add_mem' {_ _} hx hy i j hij := add_le_add (hx i j hij) (hy i j hij)
  zero_mem' _ _ _ := le_rfl
  smul_mem' c {_} hx i j hij := mul_le_mul_of_nonneg_left (hx i j hij) c.2

@[simp]
theorem mem_preposetBraidCone_iff {n : ℕ} {R : Fin n → Fin n → Prop}
    {x : ConvexBody.zeroSumSubspace n} :
    x ∈ preposetBraidCone R ↔ ∀ i j, R i j → x.1 i ≤ x.1 j := by
  change x ∈ (preposetBraidCone R).carrier ↔ _
  rfl

/-- The Bier cone `Cone(≼_τ) ⊆ H₀` associated with `τ ∈ FaceBier₀(K)`. -/
noncomputable def bierCone {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) : PointedCone ℝ (ConvexBody.zeroSumSubspace n) :=
  preposetBraidCone (bierPreposet τ)

theorem bierCone_def {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    (τ : BierExtendedFace K) :
    bierCone τ = preposetBraidCone (bierPreposet τ) := by
  rfl

@[simp]
theorem mem_bierCone_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {τ : BierExtendedFace K} {x : ConvexBody.zeroSumSubspace n} :
    x ∈ bierCone τ ↔ ∀ i j, bierGenRel τ i j → x.1 i ≤ x.1 j := by
  rw [bierCone_def, bierPreposet_def, mem_preposetBraidCone_iff]
  refine ⟨fun h i j hij ↦ h i j (Relation.ReflTransGen.single hij), fun h i j hij ↦ ?_⟩
  induction hij with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

/-- Maximal braid chamber `C_π = {x ∈ H₀ | x_{π(0)} ≤ x_{π(1)} ≤ … ≤ x_{π(n-1)}}`. -/
noncomputable def braidPermCone {n : ℕ} (π : Equiv.Perm (Fin n)) :
    PointedCone ℝ (ConvexBody.zeroSumSubspace n) :=
  preposetBraidCone (fun i j ↦ π.symm i ≤ π.symm j)

@[simp]
theorem mem_braidPermCone_iff {n : ℕ} {π : Equiv.Perm (Fin n)}
    {x : ConvexBody.zeroSumSubspace n} :
    x ∈ braidPermCone π ↔ Monotone (fun k : Fin n ↦ x.1 (π k)) := by
  simp only [braidPermCone, mem_preposetBraidCone_iff, Monotone]
  refine ⟨fun h a b hab ↦ h (π a) (π b) (by simpa using hab),
    fun h i j hij ↦ by simpa using h hij⟩

/-! ### 4. Starshaped realizations, volume invariants, VKF polytopes, and balanced complexes -/

/-- Geometric `b`-realization `R_b(S) = Conv{bᵢ | i ∈ S}` of a subset `S ⊆ Fin n`. -/
def simplexRealization {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S : Finset (Fin n)) : Set E :=
  convexHull ℝ (b '' (S : Set (Fin n)))

theorem simplexRealization_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S : Finset (Fin n)) :
    simplexRealization b S = convexHull ℝ (b '' (S : Set (Fin n))) := by
  rfl

@[simp]
theorem simplexRealization_empty {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) :
    simplexRealization b ∅ = ∅ := by
  simp [simplexRealization]

/-- Geometric join simplex `R_b(S) * R_{-b}(T) = Conv({bᵢ | i ∈ S} ∪ {-bⱼ | j ∈ T})` of a face
`σ ∈ Bier(K)` (with `S = σ.toLeft` and `T = σ.toRight`). -/
def bierSimplex {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) : Set E :=
  convexHull ℝ ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n))))

theorem bierSimplex_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) :
    bierSimplex b S T =
      convexHull ℝ ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n)))) := by
  rfl

/-- The `b`-realization `ℛ_{±b}(Bier(K)) = ⋃_{(S,T) ∈ Bier(K)} (R_b(S) * R_{-b}(T))`. -/
def bierRealization {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (K : PreAbstractSimplicialComplex (Fin n)) : Set E :=
  ⋃ σ ∈ bierSphere K, bierSimplex b σ.toLeft σ.toRight

theorem bierRealization_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (K : PreAbstractSimplicialComplex (Fin n)) :
    bierRealization b K = ⋃ σ ∈ bierSphere K, bierSimplex b σ.toLeft σ.toRight := by
  rfl

/-- The starshaped body `Star_b(K) = {0} * ℛ_{±b}(Bier(K))` in `E`. -/
def starBody {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (K : PreAbstractSimplicialComplex (Fin n)) : Set E :=
  insert (0 : E)
    (⋃ σ ∈ bierSphere K, convexHull ℝ (insert (0 : E) (bierSimplex b σ.toLeft σ.toRight)))

theorem starBody_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (K : PreAbstractSimplicialComplex (Fin n)) :
    starBody b K =
      insert (0 : E)
        (⋃ σ ∈ bierSphere K,
          convexHull ℝ (insert (0 : E) (bierSimplex b σ.toLeft σ.toRight))) := by
  rfl

/-- Canonical starshaped body `Star(K) ⊆ H₀` using `b = stdCircuit`. -/
noncomputable def canonicalStarBody {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) : Set (ConvexBody.zeroSumSubspace n) :=
  starBody stdCircuit K

theorem canonicalStarBody_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    canonicalStarBody K = starBody stdCircuit K := by
  rfl

/-- Directional boundary count `mᵢ(K) = |{S ∈ K | S ∪ {i} ∉ K}|` (including `S = ∅` via
`K.faceIdeal`). -/
noncomputable def boundaryCount {n : ℕ}
    (K : PreAbstractSimplicialComplex (Fin n)) (i : Fin n) : ℕ :=
  (@Finset.filter (Finset (Fin n))
    (fun S ↦ (S : Set (Fin n)) ∈ K.faceIdeal ∧
      ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal)
    (Classical.decPred _) Finset.univ).card

theorem boundaryCount_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) (i : Fin n) :
    boundaryCount K i =
      (@Finset.filter (Finset (Fin n))
        (fun S ↦ (S : Set (Fin n)) ∈ K.faceIdeal ∧
          ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal)
        (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Number of facets (maximal faces) of `Bier(K)`. -/
noncomputable def bierFacetCount {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) : ℕ :=
  (@Finset.filter (Finset (Fin n ⊕ Fin n))
    (fun σ ↦ Maximal (· ∈ bierSphere K) σ) (Classical.decPred _) Finset.univ).card

theorem bierFacetCount_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    bierFacetCount K =
      (@Finset.filter (Finset (Fin n ⊕ Fin n))
        (fun σ ↦ Maximal (· ∈ bierSphere K) σ) (Classical.decPred _) Finset.univ).card := by
  rfl

/-- Elementary facet-cone volume constant `Vol₀` of a circuit `b : Fin n → E`, defined as `(1 / n)`
times the volume of the full simplex `Conv(range b)`. -/
noncomputable def simplexBaseVol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} (b : Fin n → E) : ℝ :=
  (n : ℝ)⁻¹ * volume.real (convexHull ℝ (Set.range b))

theorem simplexBaseVol_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ} (b : Fin n → E) :
    simplexBaseVol b = (n : ℝ)⁻¹ * volume.real (convexHull ℝ (Set.range b)) := by
  rfl

/-- The **Van Kampen–Flores polytope** `Ωₙ = Conv({u₁, …, uₙ, -u₁, …, -uₙ})` of `u : Fin n → E`. -/
def vkfPolytope {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E) : Set E :=
  convexHull ℝ (Set.range u ∪ Set.range (-u))

theorem vkfPolytope_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (u : Fin n → E) :
    vkfPolytope u = convexHull ℝ (Set.range u ∪ Set.range (-u)) := by
  rfl

/-- Canonical Van Kampen–Flores polytope `Ωₙ ⊆ H₀` for `u = stdCircuit`. -/
noncomputable def canonicalVkfPolytope (n : ℕ) : Set (ConvexBody.zeroSumSubspace n) :=
  vkfPolytope (stdCircuit (n := n))

theorem canonicalVkfPolytope_def (n : ℕ) :
    canonicalVkfPolytope n = vkfPolytope (stdCircuit (n := n)) := by
  rfl

/-- Uniform skeleton complex `binom([n], ≤ m) = {S ⊆ [n] | S.Nonempty ∧ |S| ≤ m}`. -/
def skeletonComplex (n m : ℕ) : PreAbstractSimplicialComplex (Fin n) where
  faces := {S : Finset (Fin n) | S.Nonempty ∧ S.card ≤ m}
  isRelLowerSet_faces := fun {_} ⟨hS, hcard⟩ ↦
    ⟨hS, fun _ hsub hne ↦ ⟨hne, (Finset.card_le_card hsub).trans hcard⟩⟩

@[simp]
theorem mem_skeletonComplex_iff {n m : ℕ} {S : Finset (Fin n)} :
    S ∈ skeletonComplex n m ↔ S.Nonempty ∧ S.card ≤ m := by
  rfl

theorem coe_mem_faceIdeal_skeletonComplex_iff {n m : ℕ} {S : Finset (Fin n)} :
    (S : Set (Fin n)) ∈ (skeletonComplex n m).faceIdeal ↔ S.card ≤ m := by
  rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff, mem_skeletonComplex_iff]
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · simp [hne, hne.ne_empty]

/-- `K` is **balanced** (Eq. (15) or Eq. (16)) if either `n = 2m + 1` and
`K = binom([n], ≤ m)`, or `n = 2m` (`1 ≤ m`) and `binom([n], ≤ m - 1) ≤ K ≤ binom([n], ≤ m)`. -/
def IsBalancedComplex {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) : Prop :=
  (∃ m : ℕ, n = 2 * m + 1 ∧ K = skeletonComplex n m) ∨
    (∃ m : ℕ, 1 ≤ m ∧ n = 2 * m ∧ skeletonComplex n (m - 1) ≤ K ∧ K ≤ skeletonComplex n m)

theorem isBalancedComplex_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} :
    IsBalancedComplex K ↔
      (∃ m : ℕ, n = 2 * m + 1 ∧ K = skeletonComplex n m) ∨
        (∃ m : ℕ, 1 ≤ m ∧ n = 2 * m ∧
          skeletonComplex n (m - 1) ≤ K ∧ K ≤ skeletonComplex n m) := by
  rfl

/-- Hypersimplex `Δ_{n,r}` as the convex hull of `{0, 1}`-vectors in `Fin n → ℝ` of sum `r`
(Definition 12, shown equal to `Matroid.hypersimplex (Fin n) r` when `r ≤ n`). -/
def paperHypersimplex (n r : ℕ) : Set (Fin n → ℝ) :=
  convexHull ℝ {x : Fin n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = (r : ℝ)}

theorem paperHypersimplex_def (n r : ℕ) :
    paperHypersimplex n r =
      convexHull ℝ {x : Fin n → ℝ | (∀ i, x i = 0 ∨ x i = 1) ∧ ∑ i, x i = (r : ℝ)} := by
  rfl

/-- Odd-parameter median polytope (Theorem 13): convex hull of vectors in
`Fin (2 * k + 1) → ℝ` with entries in `{0, 1/2, 1}` having `k` zeros and `k` ones. -/
def oddMedianPolytope (k : ℕ) : Set (Fin (2 * k + 1) → ℝ) :=
  convexHull ℝ {lam : Fin (2 * k + 1) → ℝ |
    (∀ i, lam i = 0 ∨ lam i = (2 : ℝ)⁻¹ ∨ lam i = 1) ∧
      (Finset.univ.filter fun j ↦ lam j = 0).card = k ∧
      (Finset.univ.filter fun j ↦ lam j = 1).card = k}

theorem oddMedianPolytope_def (k : ℕ) :
    oddMedianPolytope k =
      convexHull ℝ {lam : Fin (2 * k + 1) → ℝ |
        (∀ i, lam i = 0 ∨ lam i = (2 : ℝ)⁻¹ ∨ lam i = 1) ∧
          (Finset.univ.filter fun j ↦ lam j = 0).card = k ∧
          (Finset.univ.filter fun j ↦ lam j = 1).card = k} := by
  rfl

end Papers.arxiv_2108_00618
