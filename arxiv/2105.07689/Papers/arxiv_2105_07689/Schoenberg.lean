module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Karamanlis, "Simplices and
   Regular Polygonal Tori in Euclidean Ramsey Theory", arXiv:2105.07689 (v3),
   https://arxiv.org/abs/2105.07689 (DOI: https://doi.org/10.37236/10944). Original paper
   copyright (c) 2021-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07689.PolygonalTorus

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Regular Expansions and Schoenberg's Simplex Characterization

Foundational definitions and APIs for regular expansions of families and finite sets
(`IsRegularExpansionFamily`, `IsRegularExpansion`), the product-with-regular-simplex
characterization (`isRegularExpansion_iff_isometry_prod_regularSimplex`,
`IsRegularExpansion.isSimplexSet`), and Schoenberg's theorem that every simplex in an arbitrary
real inner product space is a regular expansion of a lower-dimensional Euclidean simplex
(`simplex_exists_regularExpansion`, `IsSimplexSet.exists_regularExpansion`).

## Main declarations

* `Papers.arxiv_2105_07689.IsRegularExpansionFamily`,
  `Papers.arxiv_2105_07689.isRegularExpansionFamily_def`,
  `Papers.arxiv_2105_07689.isRegularExpansionFamily_iff`,
  `Papers.arxiv_2105_07689.IsRegularExpansionFamily.injective_right`,
  `Papers.arxiv_2105_07689.IsRegularExpansionFamily.comp_embedding`,
  `Papers.arxiv_2105_07689.isRegularExpansionFamily_comp_equiv_iff`,
  `Papers.arxiv_2105_07689.IsRegularExpansionFamily.isRegularExpansion`,
  `Papers.arxiv_2105_07689.IsRegularExpansionFamily.affineIndependent`.
* `Papers.arxiv_2105_07689.IsRegularExpansion`,
  `Papers.arxiv_2105_07689.isRegularExpansion_def`,
  `Papers.arxiv_2105_07689.isRegularExpansion_iff`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.finite_left`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.finite_right`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.finite_iff`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.ncard_eq`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.isRegularExpansionFamily`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.of_subsingleton`,
  `Papers.arxiv_2105_07689.isRegularExpansion_empty`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.isometryEquiv_left`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.isometryEquiv_right`,
  `Papers.arxiv_2105_07689.isRegularExpansion_image_isometryEquiv_left`,
  `Papers.arxiv_2105_07689.isRegularExpansion_image_isometryEquiv_right`.
* `Papers.arxiv_2105_07689.isRegularExpansion_iff_isometry_prod_regularSimplex`,
  `Papers.arxiv_2105_07689.IsRegularExpansion.isSimplexSet`.
* `Papers.arxiv_2105_07689.simplex_exists_regularExpansion`,
  `Papers.arxiv_2105_07689.IsSimplexSet.exists_regularExpansion`.
* Sanity-check benchmarks:
  `Papers.arxiv_2105_07689.isSimplexSet_regularExpansion_collinear`,
  `Papers.arxiv_2105_07689.not_isRegularExpansion_self_two`,
  `Papers.arxiv_2105_07689.exists_regularExpansion_rightTriangle`.

## Source correspondence

* `arXiv:2105.07689`
  `Simplices_and_Regular_Polygonal_Tori_in_Euclidean_Ramsey_Theory_ArXiv_v3.tex` (lines 220–236):
  - Section 3.3, Definition 3.7 (lines 224–227):
    `Papers.arxiv_2105_07689.IsRegularExpansionFamily`,
    `Papers.arxiv_2105_07689.IsRegularExpansion`.
  - Section 3.3, Remark (lines 228–229):
    `Papers.arxiv_2105_07689.isRegularExpansion_iff_isometry_prod_regularSimplex`,
    `Papers.arxiv_2105_07689.IsRegularExpansion.isSimplexSet`.
  - Section 3.3, Lemma 3.8 (lines 230–232):
    `Papers.arxiv_2105_07689.simplex_exists_regularExpansion`,
    `Papers.arxiv_2105_07689.IsSimplexSet.exists_regularExpansion`.

## Formalization notes

None.
-/

public section

open scoped Real InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2105_07689

/-! ### Section 1: Regular Expansions (`IsRegularExpansionFamily`, `IsRegularExpansion`) -/

section RegularExpansionFamily

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {ι : Type*}

/-- A family `y : ι → F` is a regular expansion of `x : ι → E` if there exists `α > 0` such that
`dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2` for all `i ≠ j`. -/
def IsRegularExpansionFamily (x : ι → E) (y : ι → F) : Prop :=
  ∃ α > 0, ∀ i j : ι, i ≠ j → dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2

/-- Definitional equality for `Papers.arxiv_2105_07689.IsRegularExpansionFamily`. -/
theorem isRegularExpansionFamily_def (x : ι → E) (y : ι → F) :
    IsRegularExpansionFamily x y =
      (∃ α > 0, ∀ i j : ι, i ≠ j → dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsRegularExpansionFamily`. -/
@[grind =] theorem isRegularExpansionFamily_iff {x : ι → E} {y : ι → F} :
    IsRegularExpansionFamily x y ↔
      ∃ α > 0, ∀ i j : ι, i ≠ j → dist (y i) (y j) ^ 2 = dist (x i) (x j) ^ 2 + α ^ 2 :=
  Iff.rfl

/-- Every regular expansion family has an injective target family. -/
theorem IsRegularExpansionFamily.injective_right {x : ι → E} {y : ι → F}
    (h : IsRegularExpansionFamily x y) : Function.Injective y := by
  rcases isRegularExpansionFamily_iff.mp h with ⟨α, hα, hdist⟩
  intro i j hy
  by_contra hij
  have hsq := hdist i j hij
  rw [hy, dist_self, zero_pow two_ne_zero] at hsq
  have hpos : 0 < dist (x i) (x j) ^ 2 + α ^ 2 := by positivity
  linarith

/-- Precomposing a regular expansion family with an embedding yields a regular expansion family. -/
theorem IsRegularExpansionFamily.comp_embedding {x : ι → E} {y : ι → F}
    (h : IsRegularExpansionFamily x y) {κ : Type*} (f : κ ↪ ι) :
    IsRegularExpansionFamily (x ∘ f) (y ∘ f) := by
  rcases isRegularExpansionFamily_iff.mp h with ⟨α, hα, hdist⟩
  exact isRegularExpansionFamily_iff.mpr
    ⟨α, hα, fun i j hij ↦ hdist (f i) (f j) (f.injective.ne hij)⟩

/-- Reindexing a regular expansion family along an equivalence preserves
`IsRegularExpansionFamily`. -/
@[simp] theorem isRegularExpansionFamily_comp_equiv_iff {x : ι → E} {y : ι → F}
    {κ : Type*} (e : κ ≃ ι) :
    IsRegularExpansionFamily (x ∘ e) (y ∘ e) ↔ IsRegularExpansionFamily x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_embedding e.toEmbedding⟩
  have h' := h.comp_embedding e.symm.toEmbedding
  simpa [Function.comp_assoc] using h'

end RegularExpansionFamily

section RegularExpansionSet

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A set `Y ⊆ F` is a regular expansion of `X ⊆ E` if there exist `α > 0` and a bijection
`e : X ≃ Y` such that `dist (e a) (e b) ^ 2 = dist a b ^ 2 + α ^ 2` for all distinct `a, b ∈ X`. -/
def IsRegularExpansion (Y : Set F) (X : Set E) : Prop :=
  ∃ (α : ℝ) (e : X ≃ Y), 0 < α ∧
    ∀ a b : X, a ≠ b → dist (e a : F) (e b : F) ^ 2 = dist (a : E) (b : E) ^ 2 + α ^ 2

/-- Definitional equality for `Papers.arxiv_2105_07689.IsRegularExpansion`. -/
theorem isRegularExpansion_def (Y : Set F) (X : Set E) :
    IsRegularExpansion Y X =
      (∃ (α : ℝ) (e : X ≃ Y), 0 < α ∧
        ∀ a b : X, a ≠ b → dist (e a : F) (e b : F) ^ 2 = dist (a : E) (b : E) ^ 2 + α ^ 2) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_07689.IsRegularExpansion`. -/
@[grind =] theorem isRegularExpansion_iff {Y : Set F} {X : Set E} :
    IsRegularExpansion Y X ↔
      ∃ (α : ℝ) (e : X ≃ Y), 0 < α ∧
        ∀ a b : X, a ≠ b → dist (e a : F) (e b : F) ^ 2 = dist (a : E) (b : E) ^ 2 + α ^ 2 :=
  Iff.rfl

/-- If `X` is finite and `Y` is a regular expansion of `X`, then `Y` is finite. -/
theorem IsRegularExpansion.finite_left {Y : Set F} {X : Set E}
    (h : IsRegularExpansion Y X) (hX : X.Finite) : Y.Finite := by
  rcases isRegularExpansion_iff.mp h with ⟨_, e, _, _⟩
  have : Finite X := hX.to_subtype
  have : Finite Y := Finite.of_equiv X e
  exact Set.toFinite Y

/-- If `Y` is finite and `Y` is a regular expansion of `X`, then `X` is finite. -/
theorem IsRegularExpansion.finite_right {Y : Set F} {X : Set E}
    (h : IsRegularExpansion Y X) (hY : Y.Finite) : X.Finite := by
  rcases isRegularExpansion_iff.mp h with ⟨_, e, _, _⟩
  have : Finite Y := hY.to_subtype
  have : Finite X := Finite.of_equiv Y e.symm
  exact Set.toFinite X

/-- Finiteness equivalence across a regular expansion. -/
theorem IsRegularExpansion.finite_iff {Y : Set F} {X : Set E} (h : IsRegularExpansion Y X) :
    Y.Finite ↔ X.Finite :=
  ⟨h.finite_right, h.finite_left⟩

/-- A regular expansion preserves set cardinality. -/
theorem IsRegularExpansion.ncard_eq {Y : Set F} {X : Set E} (h : IsRegularExpansion Y X) :
    Y.ncard = X.ncard := by
  rcases isRegularExpansion_iff.mp h with ⟨_, e, _, _⟩
  rw [← Nat.card_coe_set_eq Y, ← Nat.card_coe_set_eq X, Nat.card_congr e.symm]

/-- Extracting a regular expansion family along the underlying equivalence of a regular
expansion. -/
theorem IsRegularExpansion.isRegularExpansionFamily {Y : Set F} {X : Set E}
    (h : IsRegularExpansion Y X) :
    ∃ e : X ≃ Y, IsRegularExpansionFamily (fun a : X ↦ (a : E)) (fun a : X ↦ (e a : F)) := by
  rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
  exact ⟨e, isRegularExpansionFamily_iff.mpr ⟨α, hα, hdist⟩⟩

/-- Any bijection from a subsingleton set yields a regular expansion. -/
theorem IsRegularExpansion.of_subsingleton {Y : Set F} {X : Set E}
    (hX : X.Subsingleton) (e : X ≃ Y) : IsRegularExpansion Y X :=
  isRegularExpansion_iff.mpr
    ⟨1, e, zero_lt_one, fun a b hab ↦ False.elim (hab (Subtype.ext (hX a.2 b.2)))⟩

/-- The empty set is a regular expansion of the empty set. -/
@[simp] theorem isRegularExpansion_empty : IsRegularExpansion (∅ : Set F) (∅ : Set E) :=
  IsRegularExpansion.of_subsingleton Set.subsingleton_empty (Equiv.equivOfIsEmpty _ _)

/-- Applying an `IsometryEquiv` to the expanded set preserves `IsRegularExpansion`. -/
theorem IsRegularExpansion.isometryEquiv_left {F' : Type*} [PseudoMetricSpace F']
    {Y : Set F} {X : Set E} (h : IsRegularExpansion Y X) (φ : F ≃ᵢ F') :
    IsRegularExpansion (φ '' Y) X := by
  rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
  refine isRegularExpansion_iff.mpr ⟨α, e.trans (φ.toEquiv.image Y), hα, fun a b hab ↦ ?_⟩
  change dist (φ (e a : F)) (φ (e b : F)) ^ 2 = dist (a : E) (b : E) ^ 2 + α ^ 2
  rw [φ.dist_eq]
  exact hdist a b hab

/-- Applying an `IsometryEquiv` to the base set preserves `IsRegularExpansion`. -/
theorem IsRegularExpansion.isometryEquiv_right {E' : Type*} [PseudoMetricSpace E']
    {Y : Set F} {X : Set E} (h : IsRegularExpansion Y X) (φ : E ≃ᵢ E') :
    IsRegularExpansion Y (φ '' X) := by
  rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
  refine isRegularExpansion_iff.mpr ⟨α, (φ.toEquiv.image X).symm.trans e, hα, fun a b hab ↦ ?_⟩
  let a' := (φ.toEquiv.image X).symm a
  let b' := (φ.toEquiv.image X).symm b
  have hne : a' ≠ b' := (φ.toEquiv.image X).symm.injective.ne hab
  have ha : (a : E') = φ (a' : E) := by
    have := congrArg Subtype.val ((φ.toEquiv.image X).apply_symm_apply a)
    exact this.symm
  have hb : (b : E') = φ (b' : E) := by
    have := congrArg Subtype.val ((φ.toEquiv.image X).apply_symm_apply b)
    exact this.symm
  change dist (e a' : F) (e b' : F) ^ 2 = dist (a : E') (b : E') ^ 2 + α ^ 2
  rw [ha, hb, φ.dist_eq]
  exact hdist a' b' hne

/-- An ambient isometry on the expanded set preserves `IsRegularExpansion`. -/
@[simp] theorem isRegularExpansion_image_isometryEquiv_left {F' : Type*} [PseudoMetricSpace F']
    {Y : Set F} {X : Set E} (φ : F ≃ᵢ F') :
    IsRegularExpansion (φ '' Y) X ↔ IsRegularExpansion Y X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isometryEquiv_left φ⟩
  have h' := h.isometryEquiv_left φ.symm
  simpa [Set.image_image] using h'

/-- An ambient isometry on the base set preserves `IsRegularExpansion`. -/
@[simp] theorem isRegularExpansion_image_isometryEquiv_right {E' : Type*} [PseudoMetricSpace E']
    {Y : Set F} {X : Set E} (φ : E ≃ᵢ E') :
    IsRegularExpansion Y (φ '' X) ↔ IsRegularExpansion Y X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isometryEquiv_right φ⟩
  have h' := h.isometryEquiv_right φ.symm
  simpa [Set.image_image] using h'

/-- A regular expansion family on an injective source family induces a regular expansion on ranges.
-/
theorem IsRegularExpansionFamily.isRegularExpansion {ι : Type*} {x : ι → E} {y : ι → F}
    (h : IsRegularExpansionFamily x y) (hx : Function.Injective x) :
    IsRegularExpansion (Set.range y) (Set.range x) := by
  rcases isRegularExpansionFamily_iff.mp h with ⟨α, hα, hdist⟩
  have hy : Function.Injective y := h.injective_right
  let ex : ι ≃ Set.range x := Equiv.ofInjective x hx
  let ey : ι ≃ Set.range y := Equiv.ofInjective y hy
  refine isRegularExpansion_iff.mpr ⟨α, ex.symm.trans ey, hα, fun a b hab ↦ ?_⟩
  have hij : ex.symm a ≠ ex.symm b := ex.symm.injective.ne hab
  have ha : (a : E) = x (ex.symm a) := by
    have := congrArg Subtype.val (ex.apply_symm_apply a)
    exact this.symm
  have hb : (b : E) = x (ex.symm b) := by
    have := congrArg Subtype.val (ex.apply_symm_apply b)
    exact this.symm
  rw [ha, hb]
  exact hdist (ex.symm a) (ex.symm b) hij

end RegularExpansionSet

/-! ### Section 2: Product Characterization and Simplex Permanence -/

section Characterization

private lemma prod_dist_sq_eq_of_L2 {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : WithLp 2 (α × β)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num), ENNReal.toReal_ofNat, Real.rpow_two,
    Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- A finite set `Y` is a regular expansion of a finite set `X` iff there exist `n : ℕ`, a
regular simplex `Δ ⊆ ℝ^n`, and enumerations `e₁ : Fin n ≃ X`, `e₂ : Fin n ≃ Y`, `e₃ : Fin n ≃ Δ`
such that `i ↦ e₂ i` is isometric to `i ↦ (e₁ i, e₃ i)` in `WithLp 2 (E × ℝ^n)`. -/
theorem isRegularExpansion_iff_isometry_prod_regularSimplex
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {X : Set E} {Y : Set F} (hX : X.Finite) :
    IsRegularExpansion Y X ↔
      ∃ (n : ℕ) (Δ : Set (EuclideanSpace ℝ (Fin n))),
        IsRegularSimplexSet Δ ∧
        ∃ (e₁ : Fin n ≃ X) (e₂ : Fin n ≃ Y) (e₃ : Fin n ≃ Δ),
          ∀ i j : Fin n,
            dist (e₂ i : F) (e₂ j : F) =
              dist (WithLp.toLp 2 ((e₁ i : E), (e₃ i : EuclideanSpace ℝ (Fin n))))
                   (WithLp.toLp 2 ((e₁ j : E), (e₃ j : EuclideanSpace ℝ (Fin n)))) := by
  classical
  constructor
  · intro h
    rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
    have : Fintype X := hX.fintype
    let n : ℕ := Fintype.card X
    let e₁ : Fin n ≃ X := (Fintype.equivFin X).symm
    let e₂ : Fin n ≃ Y := e₁.trans e
    let Δ : Set (EuclideanSpace ℝ (Fin n)) := standardRegularSimplexSet n α
    have hΔ : IsRegularSimplexSet Δ := isRegularSimplexSet_standardRegularSimplexSet n hα
    let e₃ : Fin n ≃ Δ :=
      (Equiv.ofInjective (standardRegularSimplexVerts n α)
        (affineIndependent_standardRegularSimplexVerts hα).injective).trans
        (Set.equivOfEq (standardRegularSimplexSet_def n α).symm)
    refine ⟨n, Δ, hΔ, e₁, e₂, e₃, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      simp
    · refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [prod_dist_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.toLp_snd]
      have he₃_i : (e₃ i : EuclideanSpace ℝ (Fin n)) = standardRegularSimplexVerts n α i := rfl
      have he₃_j : (e₃ j : EuclideanSpace ℝ (Fin n)) = standardRegularSimplexVerts n α j := rfl
      rw [he₃_i, he₃_j, dist_standardRegularSimplexVerts hα.le hij]
      exact hdist (e₁ i) (e₁ j) (e₁.injective.ne hij)
  · rintro ⟨n, Δ, hΔ, e₁, e₂, e₃, hdist⟩
    let e : X ≃ Y := e₁.symm.trans e₂
    by_cases hn : n ≤ 1
    · have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr hn
      have : Subsingleton X := Equiv.subsingleton e₁.symm
      exact IsRegularExpansion.of_subsingleton ((Set.subsingleton_coe X).mp inferInstance) e
    · have h2 : 2 ≤ n := by omega
      have hcard_Δ : Δ.ncard = n := by
        rw [← Nat.card_coe_set_eq Δ, Nat.card_congr e₃.symm, Nat.card_fin]
      obtain ⟨α, hα, hΔ_dist⟩ := hΔ.exists_pos_dist_eq (hcard_Δ.symm ▸ h2)
      refine isRegularExpansion_iff.mpr ⟨α, e, hα, fun a b hab ↦ ?_⟩
      let i := e₁.symm a
      let j := e₁.symm b
      have hij : i ≠ j := e₁.symm.injective.ne hab
      have h_eq := congrArg (· ^ 2) (hdist i j)
      rw [prod_dist_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
        WithLp.toLp_fst, WithLp.toLp_snd] at h_eq
      have he₃_ne : (e₃ i : EuclideanSpace ℝ (Fin n)) ≠ (e₃ j : EuclideanSpace ℝ (Fin n)) :=
        fun h ↦ hij (e₃.injective (Subtype.ext h))
      rw [hΔ_dist _ (e₃ i).2 _ (e₃ j).2 he₃_ne] at h_eq
      simpa [e, i, j] using h_eq

/-- Every regular expansion family into a real inner product space is affinely independent. -/
theorem IsRegularExpansionFamily.affineIndependent
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ι : Type*} {x : ι → E} {y : ι → F} (h : IsRegularExpansionFamily x y) :
    AffineIndependent ℝ y := by
  classical
  rcases isRegularExpansionFamily_iff.mp h with ⟨α, hα, hdist⟩
  intro s w hw hsum i hi
  let n : ℕ := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let p : s → WithLp 2 (E × EuclideanSpace ℝ (Fin n)) :=
    fun a ↦ WithLp.toLp 2 (x a.1, standardRegularSimplexVerts n α (e a))
  have hp_ind : AffineIndependent ℝ p := by
    refine AffineIndependent.of_comp (WithLp.sndₗ 2 ℝ E (EuclideanSpace ℝ (Fin n))).toAffineMap ?_
    exact (affineIndependent_standardRegularSimplexVerts hα).comp_embedding e.toEmbedding
  have hdist_yp : ∀ a b : s, dist (y a.1) (y b.1) = dist (p a) (p b) := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp
    · refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
      rw [WithLp.prod_dist_eq_of_L2,
        Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), WithLp.toLp_fst, WithLp.toLp_snd,
        WithLp.toLp_fst, WithLp.toLp_snd]
      rw [dist_standardRegularSimplexVerts hα.le (e.injective.ne hab)]
      exact hdist a.1 b.1 (fun h' ↦ hab (Subtype.ext h'))
  have hy_sub : AffineIndependent ℝ (fun a : s ↦ y a.1) :=
    affineIndependent_of_dist_eq hp_ind hdist_yp
  have hw_sub : ∑ a : s, w a.1 = 0 := (Finset.sum_coe_sort s w).trans hw
  have hsum_sub : Finset.univ.weightedVSub (fun a : s ↦ y a.1) (fun a : s ↦ w a.1) = 0 := by
    let a₀ : s := ⟨i, hi⟩
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sub (y a₀.1),
      Finset.weightedVSubOfPoint_apply]
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero s w y hw (y a₀.1),
      Finset.weightedVSubOfPoint_apply] at hsum
    rw [Finset.sum_coe_sort s (fun j ↦ w j • (y j -ᵥ y a₀.1))]
    exact hsum
  exact hy_sub Finset.univ (fun a : s ↦ w a.1) hw_sub hsum_sub ⟨i, hi⟩ (Finset.mem_univ _)

/-- Every regular expansion of a finite set in a real inner product space is a simplex set. -/
theorem IsRegularExpansion.isSimplexSet
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Set F} {X : Set E} (hX : X.Finite) (h : IsRegularExpansion Y X) :
    IsSimplexSet Y := by
  classical
  have hY : Y.Finite := h.finite_left hX
  rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
  have : Fintype X := hX.fintype
  let n : ℕ := Fintype.card X
  let eX : X ≃ Fin n := Fintype.equivFin X
  let p : X → WithLp 2 (E × EuclideanSpace ℝ (Fin n)) :=
    fun a ↦ WithLp.toLp 2 ((a : E), standardRegularSimplexVerts n α (eX a))
  have hp_inj : Function.Injective p := by
    intro a b hab
    exact Subtype.ext (congrArg WithLp.fst hab)
  have hp_ind : AffineIndependent ℝ p := by
    refine AffineIndependent.of_comp (WithLp.sndₗ 2 ℝ E (EuclideanSpace ℝ (Fin n))).toAffineMap ?_
    exact (affineIndependent_standardRegularSimplexVerts hα).comp_embedding eX.toEmbedding
  have hP_simp : IsSimplexSet (Set.range p) :=
    isSimplexSet_iff.mpr ⟨Set.finite_range p, hp_ind.range⟩
  let eP : X ≃ Set.range p := Equiv.ofInjective p hp_inj
  refine isSimplexSet_of_equiv_dist hP_simp hY (eP.symm.trans e) ?_
  intro u v
  by_cases huv : u = v
  · subst huv; simp
  · refine (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
    let a : X := eP.symm u
    let b : X := eP.symm v
    have hab : a ≠ b := eP.symm.injective.ne huv
    have hu : (u : WithLp 2 (E × EuclideanSpace ℝ (Fin n))) = p a :=
      (congrArg Subtype.val (eP.apply_symm_apply u)).symm
    have hv : (v : WithLp 2 (E × EuclideanSpace ℝ (Fin n))) = p b :=
      (congrArg Subtype.val (eP.apply_symm_apply v)).symm
    rw [hu, hv, WithLp.prod_dist_eq_of_L2,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd]
    rw [dist_standardRegularSimplexVerts hα.le (eX.injective.ne hab)]
    exact hdist a b hab

end Characterization

/-! ### Section 3: Schoenberg's Regular Expansion Theorem -/

section Schoenberg

private lemma spectral_lower_bound {m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) :
    ∃ μ > 0, ∀ c : Fin m → ℝ, μ * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G *ᵥ c) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let μ : ℝ := Finset.univ.inf' hne hG.isHermitian.eigenvalues
  have hμ : 0 < μ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hG.eigenvalues_pos i
  refine ⟨μ, hμ, fun c ↦ ?_⟩
  let U : Matrix (Fin m) (Fin m) ℝ := hG.isHermitian.eigenvectorUnitary
  let w : Fin m → ℝ := Uᴴ *ᵥ c
  have hw_vec : c ᵥ* U = w := by
    ext i
    simp [w, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
  have hw_norm : w ⬝ᵥ w = c ⬝ᵥ c := by
    calc
      w ⬝ᵥ w = (c ᵥ* U) ⬝ᵥ (Uᴴ *ᵥ c) := by rw [hw_vec]
      _ = c ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ c)) := (Matrix.dotProduct_mulVec c U (Uᴴ *ᵥ c)).symm
      _ = c ⬝ᵥ ((U * star U) *ᵥ c) := by rw [Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]
      _ = c ⬝ᵥ (1 *ᵥ c) := by
        rw [show (U * star U) = 1 from
          Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary]
      _ = c ⬝ᵥ c := by rw [Matrix.one_mulVec]
  have hG_quad : c ⬝ᵥ (G *ᵥ c) = ∑ i : Fin m, hG.isHermitian.eigenvalues i * w i ^ 2 := by
    conv_lhs => rw [hG.isHermitian.spectral_theorem, Unitary.conjStarAlgAut_apply]
    change c ⬝ᵥ ((U * Matrix.diagonal (RCLike.ofReal ∘ hG.isHermitian.eigenvalues) * star U) *ᵥ c) =
      _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      hw_vec, Matrix.star_eq_conjTranspose]
    change w ⬝ᵥ (Matrix.diagonal hG.isHermitian.eigenvalues *ᵥ w) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  calc
    μ * (c ⬝ᵥ c) = μ * (w ⬝ᵥ w) := by rw [hw_norm]
    _ = ∑ i : Fin m, μ * w i ^ 2 := by simp [dotProduct, Finset.mul_sum, sq]
    _ ≤ ∑ i : Fin m, hG.isHermitian.eigenvalues i * w i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)
    _ = c ⬝ᵥ (G *ᵥ c) := hG_quad.symm

end Schoenberg

/-- **Schoenberg's regular-expansion lemma for simplices**: every `n`-simplex in an arbitrary
real inner product space is a regular expansion of an `n`-simplex in `EuclideanSpace ℝ (Fin n)`. -/
theorem simplex_exists_regularExpansion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {n : ℕ} (s : Affine.Simplex ℝ F n) :
    ∃ X : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
      IsRegularExpansionFamily X.points s.points := by
  by_cases hn : n = 0
  · subst hn
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    refine ⟨⟨fun _ ↦ 0, affineIndependent_of_subsingleton ℝ _⟩, 1, zero_lt_one, fun i j hij ↦ ?_⟩
    exact False.elim (hij (Subsingleton.elim i j))
  · have hm : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let y : Fin (n + 1) → F := s.points
    let v : Fin n → F := fun i ↦ y i.castSucc - y (Fin.last n)
    have hv : LinearIndependent ℝ v := by
      have hy_vsub := (affineIndependent_iff_linearIndependent_vsub ℝ y (Fin.last n)).mp
        s.independent
      let f : Fin n → { k : Fin (n + 1) // k ≠ Fin.last n } :=
        fun i ↦ ⟨i.castSucc, Fin.castSucc_ne_last i⟩
      have hf_inj : Function.Injective f :=
        fun i j hij ↦ Fin.castSucc_injective n (congrArg Subtype.val hij)
      exact hy_vsub.comp f hf_inj
    have hG : (Matrix.gram ℝ v).PosDef := Matrix.posDef_gram_of_linearIndependent hv
    obtain ⟨μ, hμ, hlb⟩ := spectral_lower_bound hm hG
    let ε : ℝ := μ / (2 * (n + 1 : ℝ))
    have hε : 0 < ε := by positivity
    let α : ℝ := Real.sqrt (2 * ε)
    have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hα_sq : α ^ 2 = 2 * ε := Real.sq_sqrt (by positivity)
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ 1)
    let H : Matrix (Fin n) (Fin n) ℝ := Matrix.gram ℝ v - ε • (1 + J)
    have hJ_herm : J.IsHermitian := Matrix.ext fun _ _ ↦ by simp [J]
    have hH_herm : H.IsHermitian :=
      hG.isHermitian.sub ((Matrix.isHermitian_one.add hJ_herm).smul (IsSelfAdjoint.all ε))
    have hH : H.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hH_herm fun c hc ↦ ?_
      have hcc_eq : c ⬝ᵥ c = ∑ i : Fin n, c i ^ 2 := by simp [dotProduct, sq]
      have hJ_quad : c ⬝ᵥ (J *ᵥ c) = (∑ i : Fin n, c i) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, J, Matrix.of_apply, one_mul, sq, Finset.sum_mul,
          Finset.mul_sum]
        exact Finset.sum_comm
      have hJ_le : c ⬝ᵥ (J *ᵥ c) ≤ (n : ℝ) * (c ⬝ᵥ c) := by
        rw [hJ_quad, hcc_eq]
        simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := c))
      have h_sub : c ⬝ᵥ (H *ᵥ c) =
          c ⬝ᵥ (Matrix.gram ℝ v *ᵥ c) - ε * (c ⬝ᵥ c + c ⬝ᵥ (J *ᵥ c)) := by
        simp only [H, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hc_pos : 0 < c ⬝ᵥ c := by
        rw [hcc_eq]
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
        exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      have hbound : (μ / 2) * (c ⬝ᵥ c) ≤ c ⬝ᵥ (H *ᵥ c) := by
        have h1 := hlb c
        have h2 : ε * (c ⬝ᵥ c + c ⬝ᵥ (J *ᵥ c)) ≤ ε * (n + 1 : ℝ) * (c ⬝ᵥ c) := by
          calc
            ε * (c ⬝ᵥ c + c ⬝ᵥ (J *ᵥ c)) ≤ ε * (c ⬝ᵥ c + (n : ℝ) * (c ⬝ᵥ c)) := by gcongr
            _ = ε * (n + 1 : ℝ) * (c ⬝ᵥ c) := by ring
        have hε_eq : ε * (n + 1 : ℝ) = μ / 2 := by
          dsimp [ε]
          field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]
        rw [hε_eq] at h2
        rw [h_sub]
        linarith [h1, h2]
      rw [star_trivial]
      exact lt_of_lt_of_le (mul_pos (half_pos hμ) hc_pos) hbound
    obtain ⟨A, hA⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hH.posSemidef
    let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun r ↦ A r i)
    have hgram_u : Matrix.gram ℝ u = H := by
      ext i j
      rw [Matrix.gram_apply, EuclideanSpace.inner_toLp_toLp, hA, Matrix.mul_apply]
      simp [dotProduct, Matrix.conjTranspose_apply, mul_comm]
    have hu : LinearIndependent ℝ u :=
      Matrix.linearIndependent_of_posDef_gram (hgram_u ▸ hH)
    let x : Fin (n + 1) → EuclideanSpace ℝ (Fin n) := Fin.snoc u 0
    have hx : AffineIndependent ℝ x := by
      rw [affineIndependent_iff_linearIndependent_vsub ℝ x (Fin.last n)]
      let e : { k : Fin (n + 1) // k ≠ Fin.last n } → Fin n :=
        fun k ↦ ⟨k.1.1, Fin.val_lt_last k.2⟩
      have he_inj : Function.Injective e :=
        fun a b hab ↦ Subtype.ext (Fin.ext (by simpa [e] using congrArg Fin.val hab))
      have hcomp :
          (fun k : { k : Fin (n + 1) // k ≠ Fin.last n } ↦ x k.1 -ᵥ x (Fin.last n)) = u ∘ e := by
        ext k r
        have hk_eq : k.1 = (e k).castSucc := Fin.ext rfl
        dsimp only [x]
        rw [vsub_eq_sub, Function.comp_apply, hk_eq, Fin.snoc_castSucc, Fin.snoc_last, sub_zero]
      rw [hcomp]
      exact hu.comp e he_inj
    have h_last : ∀ i : Fin n,
        dist (y i.castSucc) (y (Fin.last n)) ^ 2 =
          dist (x i.castSucc) (x (Fin.last n)) ^ 2 + α ^ 2 := by
      intro i
      dsimp only [x]
      rw [dist_eq_norm, dist_eq_norm, Fin.snoc_castSucc, Fin.snoc_last, sub_zero,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hii : ⟪u i, u i⟫_ℝ = H i i := by rw [← Matrix.gram_apply (𝕜 := ℝ) u i i, hgram_u]
      rw [hii]
      simp only [H, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.of_apply, smul_eq_mul, Matrix.gram_apply, hα_sq]
      change ⟪v i, v i⟫_ℝ = ⟪v i, v i⟫_ℝ - ε * (1 + 1) + 2 * ε
      ring
    have h_cast : ∀ i j : Fin n, i ≠ j →
        dist (y i.castSucc) (y j.castSucc) ^ 2 =
          dist (x i.castSucc) (x j.castSucc) ^ 2 + α ^ 2 := by
      intro i j hij
      dsimp only [x]
      rw [dist_eq_norm, dist_eq_norm, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hsub_v : y i.castSucc - y j.castSucc = v i - v j := by simp [v]
      rw [hsub_v, norm_sub_sq_real (v i) (v j), norm_sub_sq_real (u i) (u j)]
      have hii : ⟪u i, u i⟫_ℝ = H i i := by rw [← Matrix.gram_apply (𝕜 := ℝ) u i i, hgram_u]
      have hjj : ⟪u j, u j⟫_ℝ = H j j := by rw [← Matrix.gram_apply (𝕜 := ℝ) u j j, hgram_u]
      have hij_ip : ⟪u i, u j⟫_ℝ = H i j := by rw [← Matrix.gram_apply (𝕜 := ℝ) u i j, hgram_u]
      rw [← real_inner_self_eq_norm_sq (u i), ← real_inner_self_eq_norm_sq (u j),
        ← real_inner_self_eq_norm_sq (v i), ← real_inner_self_eq_norm_sq (v j),
        hii, hjj, hij_ip]
      simp [H, J, Matrix.gram_apply, hij, hα_sq]
      ring
    refine ⟨⟨x, hx⟩, α, hα, fun a b hab ↦ ?_⟩
    revert hab
    refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun j hij ↦ ?_) b) a
    · refine Fin.lastCases (fun h ↦ False.elim (h rfl)) (fun j _ ↦ ?_) b
      rw [dist_comm (y (Fin.last n)), dist_comm (x (Fin.last n))]
      exact h_last j
    · intro _
      exact h_last i
    · exact h_cast i j (fun h ↦ hij (congrArg Fin.castSucc h))

/-- **Schoenberg's regular-expansion lemma for simplex sets**: every simplex set `Y` in an
arbitrary real inner product space is a regular expansion of a simplex set
`X ⊆ EuclideanSpace ℝ (Fin k)` with `1 ≤ k`. -/
theorem IsSimplexSet.exists_regularExpansion
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Y : Set F} (hY : IsSimplexSet Y) :
    ∃ (k : ℕ) (X : Set (EuclideanSpace ℝ (Fin k))),
      1 ≤ k ∧ IsSimplexSet X ∧ IsRegularExpansion Y X := by
  rcases Y.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, ∅, le_rfl, isSimplexSet_empty, isRegularExpansion_empty⟩
  · by_cases hcard : Y.ncard ≤ 1
    · have hpos : 0 < Y.ncard := (Set.ncard_pos hY.finite).mpr hne
      have h1 : Y.ncard = 1 := by omega
      obtain ⟨y₀, rfl⟩ := Set.ncard_eq_one.mp h1
      let e : ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) ≃
          ({y₀} : Set F) :=
        { toFun := fun _ ↦ ⟨y₀, rfl⟩
          invFun := fun _ ↦ ⟨0, rfl⟩
          left_inv := fun a ↦ Subtype.ext (Set.mem_singleton_iff.mp a.2).symm
          right_inv := fun b ↦ Subtype.ext (Set.mem_singleton_iff.mp b.2).symm }
      exact ⟨1, {(0 : EuclideanSpace ℝ (Fin 1))}, le_rfl, isSimplexSet_singleton 0,
        IsRegularExpansion.of_subsingleton Set.subsingleton_singleton e⟩
    · have h2 : 2 ≤ Y.ncard := by omega
      obtain ⟨s, hs⟩ := hY.exists_simplex hne
      obtain ⟨X_simp, hexp⟩ := simplex_exists_regularExpansion s
      refine ⟨Y.ncard - 1, Set.range X_simp.points, by omega, simplex_isSimplexSet_range X_simp, ?_⟩
      have hexp' := hexp.isRegularExpansion X_simp.independent.injective
      rwa [hs] at hexp'

/-! ### Section 4: Positive, Negative, and Non-Vacuity Benchmarks -/

section Benchmarks

/-- Positive benchmark: a regular expansion of three collinear points in `ℝ¹` (not a simplex set)
is a simplex set in `ℝ⁴`. -/
theorem isSimplexSet_regularExpansion_collinear :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {!₂[0], !₂[1], !₂[2]}
    let Y : Set (EuclideanSpace ℝ (Fin 4)) :=
      {!₂[0, 1 / Real.sqrt 2, 0, 0], !₂[1, 0, 1 / Real.sqrt 2, 0], !₂[2, 0, 0, 1 / Real.sqrt 2]}
    ¬ IsSimplexSet X ∧ IsRegularExpansion Y X ∧ IsSimplexSet Y := by
  classical
  let x0 : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let x1 : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let x2 : EuclideanSpace ℝ (Fin 1) := !₂[2]
  let X : Set (EuclideanSpace ℝ (Fin 1)) := {x0, x1, x2}
  let s : ℝ := 1 / Real.sqrt 2
  let y0 : EuclideanSpace ℝ (Fin 4) := !₂[0, s, 0, 0]
  let y1 : EuclideanSpace ℝ (Fin 4) := !₂[1, 0, s, 0]
  let y2 : EuclideanSpace ℝ (Fin 4) := !₂[2, 0, 0, s]
  let Y : Set (EuclideanSpace ℝ (Fin 4)) := {y0, y1, y2}
  have hnot : ¬ IsSimplexSet X := by
    intro hX
    have hx0 : x0 ∈ X := by simp [X]
    have hx1 : x1 ∈ X := by simp [X]
    have hx2 : x2 ∈ X := by simp [X]
    let a0 : X := ⟨x0, hx0⟩
    let a1 : X := ⟨x1, hx1⟩
    let a2 : X := ⟨x2, hx2⟩
    have h01 : a0 ≠ a1 := fun h ↦ by
      have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) h
      simp [a0, a1, x0, x1] at this
    have h02 : a0 ≠ a2 := fun h ↦ by
      have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) h
      simp [a0, a2, x0, x2] at this
    have h12 : a1 ≠ a2 := fun h ↦ by
      have := congrArg (fun z : X ↦ (z : EuclideanSpace ℝ (Fin 1)) 0) h
      simp [a1, a2, x1, x2] at this
    let S : Finset X := {a0, a1, a2}
    let w : X → ℝ := fun z ↦ if z = a0 then 1 else if z = a1 then -2 else if z = a2 then 1 else 0
    have hw : ∑ z ∈ S, w z = 0 := by
      rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      simp [w, h01.symm, h02.symm, h12.symm]
      norm_num
    have hcomb : S.weightedVSub ((↑) : X → EuclideanSpace ℝ (Fin 1)) w = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero S w _ hw 0,
        Finset.weightedVSubOfPoint_apply,
        Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton]
      ext k
      fin_cases k
      simp [w, a0, a1, a2, x0, x1, x2, h01.symm, h02.symm, h12.symm]
    have hzero := hX.affineIndependent S w hw hcomb a0 (by simp [S])
    simp [w] at hzero
  have hexp : IsRegularExpansion Y X := by
    let px : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![x0, x1, x2]
    let py : Fin 3 → EuclideanSpace ℝ (Fin 4) := ![y0, y1, y2]
    have hpx_inj : Function.Injective px := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [px, x0, x1, x2] at hij ⊢
    have hX_range : X = Set.range px := by
      ext z
      simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, px]
      tauto
    have hY_range : Y = Set.range py := by
      ext z
      simp only [Y, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, py]
      tauto
    have hfam : IsRegularExpansionFamily px py := by
      refine isRegularExpansionFamily_iff.mpr ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      have hs2 : s ^ 2 + s ^ 2 = 1 := by
        have hsq : s ^ 2 = 2⁻¹ := by
          rw [show s = 1 / Real.sqrt 2 from rfl, div_pow, one_pow,
            Real.sq_sqrt (by norm_num), one_div]
        linarith
      fin_cases i <;> fin_cases j <;>
        simp [px, py, x0, x1, x2, y0, y1, y2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_four] at hij ⊢
      all_goals linarith [hs2]
    rw [hX_range, hY_range]
    exact hfam.isRegularExpansion hpx_inj
  have hX_fin : X.Finite := by simp [X]
  exact ⟨hnot, hexp, hexp.isSimplexSet hX_fin⟩

/-- Negative benchmark: a two-point set `{0, 1} ⊆ ℝ` cannot be a regular expansion of itself. -/
theorem not_isRegularExpansion_self_two :
    ¬ IsRegularExpansion ({(0 : ℝ), 1} : Set ℝ) ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  rcases isRegularExpansion_iff.mp h with ⟨α, e, hα, hdist⟩
  let a : ({(0 : ℝ), 1} : Set ℝ) := ⟨0, by simp⟩
  let b : ({(0 : ℝ), 1} : Set ℝ) := ⟨1, by simp⟩
  have hab : a ≠ b := fun heq ↦ by
    have := congrArg Subtype.val heq
    norm_num [a, b] at this
  have heq := hdist a b hab
  have ha_mem : (e a : ℝ) = 0 ∨ (e a : ℝ) = 1 := (e a).2
  have hb_mem : (e b : ℝ) = 0 ∨ (e b : ℝ) = 1 := (e b).2
  have heab : (e a : ℝ) ≠ (e b : ℝ) := fun heq' ↦ hab (e.injective (Subtype.ext heq'))
  have h_lhs : dist (e a : ℝ) (e b : ℝ) ^ 2 = 1 := by
    rcases ha_mem with ha0 | ha1 <;> rcases hb_mem with hb0 | hb1
    · exact False.elim (heab (ha0.trans hb0.symm))
    · rw [ha0, hb1]; norm_num
    · rw [ha1, hb0]; norm_num
    · exact False.elim (heab (ha1.trans hb1.symm))
  have h_rhs : dist (a : ℝ) (b : ℝ) ^ 2 = 1 := by simp [a, b]
  rw [h_lhs, h_rhs] at heq
  nlinarith [sq_pos_of_pos hα]

/-- Non-vacuity benchmark: the right triangle `{!₂[0, 0], !₂[1, 0], !₂[0, 2]} ⊆ ℝ²` satisfies
the hypotheses of `Papers.arxiv_2105_07689.IsSimplexSet.exists_regularExpansion`
and admits a lower-dimensional Euclidean simplex whose regular expansion it is. -/
theorem exists_regularExpansion_rightTriangle :
    let Y : Set (EuclideanSpace ℝ (Fin 2)) :=
      {(!₂[0, 0] : EuclideanSpace ℝ (Fin 2)), !₂[1, 0], !₂[0, 2]}
    ∃ (k : ℕ) (X : Set (EuclideanSpace ℝ (Fin k))),
      1 ≤ k ∧ IsSimplexSet X ∧ IsRegularExpansion Y X :=
  isSimplexSet_rightTriangle_not_isRegularSimplexSet.1.exists_regularExpansion

end Benchmarks

end Papers.arxiv_2105_07689
