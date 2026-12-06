module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Francois, Hossein Nassajian
   Mojarrad, Duc Hiep Pham, Chun-Yen Shen, "On the two-parameter Erdős-Falconer distance
   problem over finite fields", arXiv:2101.10959v1, https://arxiv.org/abs/2101.10959v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FiniteFieldIncidence.EuclideanDistance
public import PaperLib.Combinatorics.FiniteFieldIncidence.GeneralizedDistance

/-!
# Two-Parameter Distance Sets and Coordinate-Slice Averaging

This module formalizes the two-parameter Euclidean and weighted degree-`s` distance sets
`Δ_{d, d}(E)` and `Δ_{d, d}^s(E)` for point sets `E ⊆ F^d × F^d` from Section 1 of
`arXiv:2101.10959v1`, together with the coordinate-slice decomposition (`E_y`, `Y`) and fiberwise
distance-pair injection from Section 2 (`main.tex` lines 88–105 and 124–144) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2101_10959.twoParamEuclidDistSet`: two-parameter squared Euclidean distance set
  `Δ_{d, d}(E) ⊆ F × F` (`main.tex` lines 88–89).
- `Papers.arxiv_2101_10959.twoParamGenDistSet`: two-parameter weighted degree-`s` distance set
  `Δ_{d, d}^s(E) ⊆ F × F` (`main.tex` line 105).
- `Papers.arxiv_2101_10959.sndSlice`, `Papers.arxiv_2101_10959.fstSlice`: coordinate fibers
  `E_y = {x ∈ F^d | (x, y) ∈ E}` and `E^x = {y ∈ F^d | (x, y) ∈ E}` (`main.tex` line 124).
- `Papers.arxiv_2101_10959.heavySndSlices`, `Papers.arxiv_2101_10959.heavyFstSlices`: heavy
  slice loci `Y = {y ∈ F^d | |E_y| > τ}` (`main.tex` lines 125–127) and symmetric `X`.
- `Papers.arxiv_2101_10959.card_heavySndSlices_ge`,
  `Papers.arxiv_2101_10959.card_heavyFstSlices_ge`: the Section 2 averaging lower bound
  `|(C / 2) B| ≤ |Y|` whenever `C |F|^d B ≤ |E|` (`main.tex` lines 128–141).
- `Papers.arxiv_2101_10959.card_twoParamGenDistSet_ge_mul_of_sndSlice_bound`,
  `Papers.arxiv_2101_10959.card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound`: disjoint-fiber
  lower bound `m |Δ(Y, Y)| ≤ |Δ_{d, d}(E)|`.

## Source correspondence

- `main.tex` (`arXiv:2101.10959v1`):
  - `main.tex` lines 88–89: `Papers.arxiv_2101_10959.twoParamEuclidDistSet`.
  - `main.tex` line 105: `Papers.arxiv_2101_10959.twoParamGenDistSet`.
  - `main.tex` lines 124–127: `Papers.arxiv_2101_10959.sndSlice`,
    `Papers.arxiv_2101_10959.heavySndSlices`.
  - `main.tex` lines 128–141: `Papers.arxiv_2101_10959.card_le_card_heavySndSlices_add_sum_compl`,
    `Papers.arxiv_2101_10959.sum_card_sndSlice_compl_le`,
    `Papers.arxiv_2101_10959.card_heavySndSlices_ge`.
  - `main.tex` line 143:
    `Papers.arxiv_2101_10959.genDistSet_sndSlice_prod_singleton_subset_twoParamGenDistSet`,
    `Papers.arxiv_2101_10959.card_twoParamGenDistSet_ge_mul_of_sndSlice_bound`,
    `Papers.arxiv_2101_10959.card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound`.

## Formalization notes

None in this module (see `README.md#formalization-notes` for downstream theorem notes).
-/

public section

namespace Papers.arxiv_2101_10959

open FiniteFieldIncidence
open scoped BigOperators

/-! ### 1. Two-parameter Euclidean and weighted degree-`s` distance sets -/

/-- Two-parameter squared Euclidean distance set
`Δ_{d, d}(E) = {(‖x₁ - y₁‖, ‖x₂ - y₂‖) : (x₁, x₂), (y₁, y₂) ∈ E} ⊆ F × F` for
`E ⊆ (Fin d → F) × (Fin d → F)`. -/
noncomputable def twoParamEuclidDistSet {F : Type*} [Ring F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) : Finset (F × F) :=
  @Finset.image (((Fin d → F) × (Fin d → F)) × ((Fin d → F) × (Fin d → F))) (F × F)
    (Classical.decEq (F × F))
    (fun pq ↦ (euclidDistSq pq.1.1 pq.2.1, euclidDistSq pq.1.2 pq.2.2)) (E ×ˢ E)

theorem twoParamEuclidDistSet_def {F : Type*} [Ring F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) :
    twoParamEuclidDistSet E =
      @Finset.image (((Fin d → F) × (Fin d → F)) × ((Fin d → F) × (Fin d → F))) (F × F)
        (Classical.decEq (F × F))
        (fun pq ↦ (euclidDistSq pq.1.1 pq.2.1, euclidDistSq pq.1.2 pq.2.2)) (E ×ˢ E) := by
  rfl

@[simp]
theorem mem_twoParamEuclidDistSet_iff {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {uv : F × F} :
    uv ∈ twoParamEuclidDistSet E ↔
      ∃ p ∈ E, ∃ q ∈ E, euclidDistSq p.1 q.1 = uv.1 ∧ euclidDistSq p.2 q.2 = uv.2 := by
  rw [twoParamEuclidDistSet_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.ext_iff]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, h₁, h₂⟩
    exact ⟨p, hp, q, hq, h₁, h₂⟩
  · rintro ⟨p, hp, q, hq, h₁, h₂⟩
    exact ⟨(p, q), ⟨hp, hq⟩, h₁, h₂⟩

/-- Monotonicity of `twoParamEuclidDistSet` with respect to subset inclusion. -/
theorem twoParamEuclidDistSet_mono {F : Type*} [Ring F] {d : ℕ}
    {E₁ E₂ : Finset ((Fin d → F) × (Fin d → F))} (h : E₁ ⊆ E₂) :
    twoParamEuclidDistSet E₁ ⊆ twoParamEuclidDistSet E₂ := by
  intro uv huv
  rcases mem_twoParamEuclidDistSet_iff.mp huv with ⟨p, hp, q, hq, h₁, h₂⟩
  exact mem_twoParamEuclidDistSet_iff.mpr ⟨p, h hp, q, h hq, h₁, h₂⟩

/-- A nonempty point set `E` determines `(0, 0) ∈ twoParamEuclidDistSet E`. -/
theorem zero_mem_twoParamEuclidDistSet {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} (hE : E.Nonempty) :
    ((0 : F), (0 : F)) ∈ twoParamEuclidDistSet E := by
  rcases hE with ⟨p, hp⟩
  exact mem_twoParamEuclidDistSet_iff.mpr ⟨p, hp, p, hp, euclidDistSq_self p.1,
    euclidDistSq_self p.2⟩

/-- Nonemptiness of `twoParamEuclidDistSet E` for nonempty `E`. -/
theorem twoParamEuclidDistSet_nonempty {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} (hE : E.Nonempty) :
    (twoParamEuclidDistSet E).Nonempty :=
  ⟨(0, 0), zero_mem_twoParamEuclidDistSet hE⟩

/-- Two-parameter weighted degree-`s` distance set
`Δ_{d, d}^s(E) = {(‖x₁ - y₁‖_s, ‖x₂ - y₂‖_s) : (x₁, x₂), (y₁, y₂) ∈ E} ⊆ F × F` for weights
`a : Fin d → F`, exponent `s : ℕ`, and `E ⊆ (Fin d → F) × (Fin d → F)`. -/
noncomputable def twoParamGenDistSet {F : Type*} [Ring F] {d : ℕ}
    (a : Fin d → F) (s : ℕ) (E : Finset ((Fin d → F) × (Fin d → F))) : Finset (F × F) :=
  @Finset.image (((Fin d → F) × (Fin d → F)) × ((Fin d → F) × (Fin d → F))) (F × F)
    (Classical.decEq (F × F))
    (fun pq ↦ (genDist a s pq.1.1 pq.2.1, genDist a s pq.1.2 pq.2.2)) (E ×ˢ E)

theorem twoParamGenDistSet_def {F : Type*} [Ring F] {d : ℕ}
    (a : Fin d → F) (s : ℕ) (E : Finset ((Fin d → F) × (Fin d → F))) :
    twoParamGenDistSet a s E =
      @Finset.image (((Fin d → F) × (Fin d → F)) × ((Fin d → F) × (Fin d → F))) (F × F)
        (Classical.decEq (F × F))
        (fun pq ↦ (genDist a s pq.1.1 pq.2.1, genDist a s pq.1.2 pq.2.2)) (E ×ˢ E) := by
  rfl

@[simp]
theorem mem_twoParamGenDistSet_iff {F : Type*} [Ring F] {d : ℕ}
    {a : Fin d → F} {s : ℕ} {E : Finset ((Fin d → F) × (Fin d → F))} {uv : F × F} :
    uv ∈ twoParamGenDistSet a s E ↔
      ∃ p ∈ E, ∃ q ∈ E, genDist a s p.1 q.1 = uv.1 ∧ genDist a s p.2 q.2 = uv.2 := by
  rw [twoParamGenDistSet_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.ext_iff]
  constructor
  · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, h₁, h₂⟩
    exact ⟨p, hp, q, hq, h₁, h₂⟩
  · rintro ⟨p, hp, q, hq, h₁, h₂⟩
    exact ⟨(p, q), ⟨hp, hq⟩, h₁, h₂⟩

/-- Monotonicity of `twoParamGenDistSet` with respect to subset inclusion. -/
theorem twoParamGenDistSet_mono {F : Type*} [Ring F] {d : ℕ}
    {a : Fin d → F} {s : ℕ} {E₁ E₂ : Finset ((Fin d → F) × (Fin d → F))} (h : E₁ ⊆ E₂) :
    twoParamGenDistSet a s E₁ ⊆ twoParamGenDistSet a s E₂ := by
  intro uv huv
  rcases mem_twoParamGenDistSet_iff.mp huv with ⟨p, hp, q, hq, h₁, h₂⟩
  exact mem_twoParamGenDistSet_iff.mpr ⟨p, h hp, q, h hq, h₁, h₂⟩

/-- Nonemptiness of `twoParamGenDistSet a s E` for nonempty `E`. -/
theorem twoParamGenDistSet_nonempty {F : Type*} [Ring F] {d : ℕ}
    (a : Fin d → F) (s : ℕ) {E : Finset ((Fin d → F) × (Fin d → F))} (hE : E.Nonempty) :
    (twoParamGenDistSet a s E).Nonempty := by
  rcases hE with ⟨p, hp⟩
  exact ⟨(genDist a s p.1 p.1, genDist a s p.2 p.2),
    mem_twoParamGenDistSet_iff.mpr ⟨p, hp, p, hp, rfl, rfl⟩⟩

/-- At unit weights `a = 1` and degree `s = 2`, `twoParamGenDistSet` agrees with
`twoParamEuclidDistSet`. -/
theorem twoParamGenDistSet_ones_two_eq_twoParamEuclidDistSet {F : Type*} [Ring F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) :
    twoParamGenDistSet (fun _ ↦ (1 : F)) 2 E = twoParamEuclidDistSet E := by
  ext uv
  simp [genDist_apply, euclidDistSq_apply]

/-! ### 2. Coordinate slices and Section 2 heavy-slice averaging -/

/-- Second-coordinate slice `E_y = {x ∈ α | (x, y) ∈ E}`. -/
noncomputable def sndSlice {α β : Type*} (E : Finset (α × β)) (y : β) : Finset α :=
  @Finset.image (α × β) α (Classical.decEq α) Prod.fst
    (@Finset.filter (α × β) (fun p ↦ p.2 = y) (Classical.decPred _) E)

theorem sndSlice_def {α β : Type*} (E : Finset (α × β)) (y : β) :
    sndSlice E y =
      @Finset.image (α × β) α (Classical.decEq α) Prod.fst
        (@Finset.filter (α × β) (fun p ↦ p.2 = y) (Classical.decPred _) E) := by
  rfl

@[simp]
theorem mem_sndSlice_iff {α β : Type*} {E : Finset (α × β)} {y : β} {x : α} :
    x ∈ sndSlice E y ↔ (x, y) ∈ E := by
  rw [sndSlice_def]
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro hxy
    exact ⟨x, y, ⟨hxy, rfl⟩, rfl⟩

/-- First-coordinate slice `E^x = {y ∈ β | (x, y) ∈ E}`. -/
noncomputable def fstSlice {α β : Type*} (E : Finset (α × β)) (x : α) : Finset β :=
  @Finset.image (α × β) β (Classical.decEq β) Prod.snd
    (@Finset.filter (α × β) (fun p ↦ p.1 = x) (Classical.decPred _) E)

theorem fstSlice_def {α β : Type*} (E : Finset (α × β)) (x : α) :
    fstSlice E x =
      @Finset.image (α × β) β (Classical.decEq β) Prod.snd
        (@Finset.filter (α × β) (fun p ↦ p.1 = x) (Classical.decPred _) E) := by
  rfl

@[simp]
theorem mem_fstSlice_iff {α β : Type*} {E : Finset (α × β)} {x : α} {y : β} :
    y ∈ fstSlice E x ↔ (x, y) ∈ E := by
  rw [fstSlice_def]
  simp only [Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, rfl⟩, rfl⟩
    exact hab
  · intro hxy
    exact ⟨x, y, ⟨hxy, rfl⟩, rfl⟩

@[simp]
theorem sndSlice_map_prodComm {α β : Type*} (E : Finset (α × β)) (x : α) :
    sndSlice (E.map (Equiv.prodComm α β).toEmbedding) x = fstSlice E x := by
  ext y
  simp [Equiv.prodComm_apply]

/-- Each fiber `E_y` has cardinality at most `|α|`. -/
theorem card_sndSlice_le_card_univ {α β : Type*} [Fintype α] (E : Finset (α × β)) (y : β) :
    (sndSlice E y).card ≤ Fintype.card α :=
  Finset.card_le_univ (sndSlice E y)

/-- Partitioning `E` by its second coordinate recovers `∑ y, |E_y| = |E|`. -/
theorem sum_card_sndSlice_eq_card {α β : Type*} [Fintype β] (E : Finset (α × β)) :
    (∑ y : β, (sndSlice E y).card) = E.card := by
  classical
  have hcard : ∀ y : β, (sndSlice E y).card = (E.filter fun p ↦ p.2 = y).card := by
    intro y
    have heq : sndSlice E y = (E.filter fun p ↦ p.2 = y).image Prod.fst := by
      ext x
      simp [mem_sndSlice_iff]
    rw [heq]
    refine Finset.card_image_of_injOn ?_
    rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ (rfl : x₁ = x₂)
    simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    rw [h₁.2, h₂.2]
  simp_rw [hcard]
  exact Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) |>.symm

/-- Set of heavy second-coordinate slices `Y = {y ∈ F^d : |E_y| > τ}`. -/
noncomputable def heavySndSlices {F : Type*} [Fintype F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) : Finset (Fin d → F) :=
  @Finset.filter (Fin d → F) (fun y ↦ τ < ((sndSlice E y).card : ℝ))
    (Classical.decPred _) Finset.univ

theorem heavySndSlices_def {F : Type*} [Fintype F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) :
    heavySndSlices E τ =
      @Finset.filter (Fin d → F) (fun y ↦ τ < ((sndSlice E y).card : ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_heavySndSlices_iff {F : Type*} [Fintype F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {τ : ℝ} {y : Fin d → F} :
    y ∈ heavySndSlices E τ ↔ τ < ((sndSlice E y).card : ℝ) := by
  simp [heavySndSlices]

/-- Set of heavy first-coordinate slices `X = {x ∈ F^d : |E^x| > τ}`. -/
noncomputable def heavyFstSlices {F : Type*} [Fintype F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) : Finset (Fin d → F) :=
  @Finset.filter (Fin d → F) (fun x ↦ τ < ((fstSlice E x).card : ℝ))
    (Classical.decPred _) Finset.univ

theorem heavyFstSlices_def {F : Type*} [Fintype F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) :
    heavyFstSlices E τ =
      @Finset.filter (Fin d → F) (fun x ↦ τ < ((fstSlice E x).card : ℝ))
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_heavyFstSlices_iff {F : Type*} [Fintype F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {τ : ℝ} {x : Fin d → F} :
    x ∈ heavyFstSlices E τ ↔ τ < ((fstSlice E x).card : ℝ) := by
  simp [heavyFstSlices]

@[simp]
theorem heavySndSlices_map_prodComm {F : Type*} [Fintype F] {d : ℕ}
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) :
    heavySndSlices (E.map (Equiv.prodComm (Fin d → F) (Fin d → F)).toEmbedding) τ =
      heavyFstSlices E τ := by
  ext x
  simp

/-- Heavy/light slice decomposition:
`|E| = ∑_{y ∈ Y} |E_y| + ∑_{y ∉ Y} |E_y| ≤ |F|^d |Y| + ∑_{y ∉ Y} |E_y|`. -/
theorem card_le_card_heavySndSlices_add_sum_compl {F : Type*} [Fintype F] {d : ℕ}
    [DecidableEq (Fin d → F)]
    (E : Finset ((Fin d → F) × (Fin d → F))) (τ : ℝ) :
    (E.card : ℝ) ≤
      (Fintype.card F : ℝ) ^ d * ((heavySndSlices E τ).card : ℝ) +
        ∑ y ∈ Finset.univ \ heavySndSlices E τ, ((sndSlice E y).card : ℝ) := by
  have hpart :
      (E.card : ℝ) =
        (∑ y ∈ heavySndSlices E τ, ((sndSlice E y).card : ℝ)) +
          ∑ y ∈ Finset.univ \ heavySndSlices E τ, ((sndSlice E y).card : ℝ) := by
    rw [← sum_card_sndSlice_eq_card E, Nat.cast_sum,
      ← Finset.sum_sdiff (Finset.subset_univ (heavySndSlices E τ)), add_comm]
  have htop :
      (∑ y ∈ heavySndSlices E τ, ((sndSlice E y).card : ℝ)) ≤
        (Fintype.card F : ℝ) ^ d * ((heavySndSlices E τ).card : ℝ) := by
    calc ∑ y ∈ heavySndSlices E τ, ((sndSlice E y).card : ℝ)
        ≤ ∑ _y ∈ heavySndSlices E τ, ((Fintype.card F : ℝ) ^ d) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          have hle := card_sndSlice_le_card_univ E y
          rw [Fintype.card_fun, Fintype.card_fin] at hle
          exact_mod_cast hle
      _ = ((heavySndSlices E τ).card : ℝ) * (Fintype.card F : ℝ) ^ d := by simp
      _ = (Fintype.card F : ℝ) ^ d * ((heavySndSlices E τ).card : ℝ) := mul_comm _ _
  linarith

/-- Light-slice upper bound `∑_{y ∉ Y} |E_y| ≤ τ |F|^d` whenever `0 ≤ τ`. -/
theorem sum_card_sndSlice_compl_le {F : Type*} [Fintype F] {d : ℕ}
    [DecidableEq (Fin d → F)]
    (E : Finset ((Fin d → F) × (Fin d → F))) {τ : ℝ} (hτ : 0 ≤ τ) :
    (∑ y ∈ Finset.univ \ heavySndSlices E τ, ((sndSlice E y).card : ℝ)) ≤
      τ * (Fintype.card F : ℝ) ^ d := by
  calc ∑ y ∈ Finset.univ \ heavySndSlices E τ, ((sndSlice E y).card : ℝ)
      ≤ ∑ _y ∈ Finset.univ \ heavySndSlices E τ, τ := by
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [Finset.mem_sdiff, mem_heavySndSlices_iff, not_lt] at hy
        exact hy.2
    _ = ((Finset.univ \ heavySndSlices E τ).card : ℝ) * τ := by simp
    _ ≤ ((Finset.univ : Finset (Fin d → F)).card : ℝ) * τ := by
        refine mul_le_mul_of_nonneg_right ?_ hτ
        exact_mod_cast Finset.card_le_univ _
    _ = τ * (Fintype.card F : ℝ) ^ d := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm]

/-- Heavy second-coordinate slice cardinality bound: if `C * |F|^d * B ≤ |E|` with `0 ≤ C`,
`0 ≤ B`, and `Nonempty F`, then the heavy slice set `Y = heavySndSlices E ((C / 2) * B)`
satisfies `(C / 2) * B ≤ |Y|`. -/
theorem card_heavySndSlices_ge {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : C * (Fintype.card F : ℝ) ^ d * B ≤ (E.card : ℝ)) :
    (C / 2) * B ≤ ((heavySndSlices E ((C / 2) * B)).card : ℝ) := by
  classical
  have hqd_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ d :=
    pow_pos (Nat.cast_pos.mpr Fintype.card_pos) d
  have h1 := card_le_card_heavySndSlices_add_sum_compl E ((C / 2) * B)
  have h2 := sum_card_sndSlice_compl_le E (mul_nonneg (div_nonneg hC zero_le_two) hB)
  have hcomb :
      (Fintype.card F : ℝ) ^ d * ((C / 2) * B) ≤
        (Fintype.card F : ℝ) ^ d * ((heavySndSlices E ((C / 2) * B)).card : ℝ) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hqd_pos

/-- Symmetric heavy first-coordinate slice bound: if `C * |F|^d * B ≤ |E|` with `0 ≤ C`,
`0 ≤ B`, and `Nonempty F`, then `(C / 2) * B ≤ |heavyFstSlices E ((C / 2) * B)|`. -/
theorem card_heavyFstSlices_ge {F : Type*} [Fintype F] [Nonempty F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {C B : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hE : C * (Fintype.card F : ℝ) ^ d * B ≤ (E.card : ℝ)) :
    (C / 2) * B ≤ ((heavyFstSlices E ((C / 2) * B)).card : ℝ) := by
  let E' := E.map (Equiv.prodComm (Fin d → F) (Fin d → F)).toEmbedding
  have hcard : E'.card = E.card := Finset.card_map _
  rw [← heavySndSlices_map_prodComm]
  exact card_heavySndSlices_ge hC hB (hcard.symm ▸ hE)

/-! ### 3. Section 2 fiberwise Cartesian-inclusion lower bounds -/

/-- Fiberwise inclusion for weighted degree-`s` distances: if `‖z - t‖_s = u`, then
`Δ^s(E_z, E_t) × {u} ⊆ Δ_{d, d}^s(E)`. -/
theorem genDistSet_sndSlice_prod_singleton_subset_twoParamGenDistSet
    {F : Type*} [Ring F] {d : ℕ} {a : Fin d → F} {s : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {z t : Fin d → F} {u : F}
    (hzt : genDist a s z t = u) :
    genDistSet a s (sndSlice E z) (sndSlice E t) ×ˢ ({u} : Finset F) ⊆
      twoParamGenDistSet a s E := by
  rintro ⟨v, u'⟩ hvu
  rw [Finset.mem_product, Finset.mem_singleton] at hvu
  rcases hvu with ⟨hv, rfl⟩
  rcases mem_genDistSet_iff.mp hv with ⟨x, hx, y, hy, hxy⟩
  rw [mem_sndSlice_iff] at hx hy
  exact mem_twoParamGenDistSet_iff.mpr ⟨(x, z), hx, (y, t), hy, hxy, hzt⟩

/-- Fiberwise inclusion for Euclidean distances on second-coordinate slices: if
`‖z - t‖ = u`, then `Δ(E_z, E_t) × {u} ⊆ Δ_{d, d}(E)`. -/
theorem euclidDistSet_sndSlice_prod_singleton_subset_twoParamEuclidDistSet
    {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {z t : Fin d → F} {u : F}
    (hzt : euclidDistSq z t = u) :
    euclidDistSet (sndSlice E z) (sndSlice E t) ×ˢ ({u} : Finset F) ⊆
      twoParamEuclidDistSet E := by
  rintro ⟨v, u'⟩ hvu
  rw [Finset.mem_product, Finset.mem_singleton] at hvu
  rcases hvu with ⟨hv, rfl⟩
  rcases mem_euclidDistSet_iff.mp hv with ⟨x, hx, y, hy, hxy⟩
  rw [mem_sndSlice_iff] at hx hy
  exact mem_twoParamEuclidDistSet_iff.mpr ⟨(x, z), hx, (y, t), hy, hxy, hzt⟩

/-- Symmetric fiberwise inclusion on first-coordinate slices: if `‖x - x'‖ = v`, then
`{v} × Δ(E^x, E^{x'}) ⊆ Δ_{d, d}(E)`. -/
theorem singleton_prod_euclidDistSet_fstSlice_subset_twoParamEuclidDistSet
    {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {x x' : Fin d → F} {v : F}
    (hxx' : euclidDistSq x x' = v) :
    ({v} : Finset F) ×ˢ euclidDistSet (fstSlice E x) (fstSlice E x') ⊆
      twoParamEuclidDistSet E := by
  rintro ⟨v', u⟩ hvu
  rw [Finset.mem_product, Finset.mem_singleton] at hvu
  rcases hvu with ⟨rfl, hu⟩
  rcases mem_euclidDistSet_iff.mp hu with ⟨y, hy, y', hy', hyy'⟩
  rw [mem_fstSlice_iff] at hy hy'
  exact mem_twoParamEuclidDistSet_iff.mpr ⟨(x, y), hy, (x', y'), hy', hxx', hyy'⟩

/-- Disjoint-fiber lower bound for `twoParamGenDistSet`: if every pair `(z, t) ∈ Y × Y`
satisfies `m ≤ |Δ^s(E_z, E_t)|`, then `m * |Δ^s(Y, Y)| ≤ |Δ_{d, d}^s(E)|`. -/
theorem card_twoParamGenDistSet_ge_mul_of_sndSlice_bound
    {F : Type*} [Ring F] {d : ℕ} {a : Fin d → F} {s : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {Y : Finset (Fin d → F)} {m : ℝ}
    (hslice : ∀ z ∈ Y, ∀ t ∈ Y, m ≤ ((genDistSet a s (sndSlice E z) (sndSlice E t)).card : ℝ)) :
    m * ((genDistSet a s Y Y).card : ℝ) ≤ ((twoParamGenDistSet a s E).card : ℝ) := by
  classical
  let D := genDistSet a s Y Y
  let S : F → Finset (F × F) := fun u ↦
    if hu : u ∈ D then
      let z := Classical.choose (mem_genDistSet_iff.mp hu)
      let hz_spec := Classical.choose_spec (mem_genDistSet_iff.mp hu)
      let t := Classical.choose hz_spec.2
      genDistSet a s (sndSlice E z) (sndSlice E t) ×ˢ ({u} : Finset F)
    else ∅
  have hsub : D.biUnion S ⊆ twoParamGenDistSet a s E := by
    intro uv huv
    rw [Finset.mem_biUnion] at huv
    rcases huv with ⟨u, hu, huvS⟩
    simp only [S, hu, ↓reduceDIte] at huvS
    set h1 := Classical.choose_spec (mem_genDistSet_iff.mp hu)
    set h2 := Classical.choose_spec h1.2
    exact genDistSet_sndSlice_prod_singleton_subset_twoParamGenDistSet h2.2 huvS
  have hdisj : (D : Set F).PairwiseDisjoint S := by
    intro u₁ hu₁ u₂ hu₂ hne
    change Disjoint (S u₁) (S u₂)
    rw [Finset.disjoint_left]
    intro uv huv₁ huv₂
    simp only [S, Finset.mem_coe.mp hu₁, Finset.mem_coe.mp hu₂, ↓reduceDIte] at huv₁ huv₂
    rw [Finset.mem_product, Finset.mem_singleton] at huv₁ huv₂
    exact hne (huv₁.2.symm.trans huv₂.2)
  have hcard_ge : ∀ u ∈ D, m ≤ ((S u).card : ℝ) := by
    intro u hu
    simp only [S, hu, ↓reduceDIte, Finset.card_product, Finset.card_singleton, mul_one]
    set h1 := Classical.choose_spec (mem_genDistSet_iff.mp hu)
    set h2 := Classical.choose_spec h1.2
    exact hslice _ h1.1 _ h2.1
  calc m * (D.card : ℝ)
      = ∑ _u ∈ D, m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ u ∈ D, ((S u).card : ℝ) := Finset.sum_le_sum hcard_ge
    _ = ((D.biUnion S).card : ℝ) := by rw [Finset.card_biUnion hdisj, Nat.cast_sum]
    _ ≤ ((twoParamGenDistSet a s E).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

/-- Section 2 disjoint-fiber lower bound for `twoParamEuclidDistSet`: if every pair
`(z, t) ∈ Y × Y` satisfies `m ≤ |Δ(E_z, E_t)|`, then `m * |Δ(Y, Y)| ≤ |Δ_{d, d}(E)|`. -/
theorem card_twoParamEuclidDistSet_ge_mul_of_sndSlice_bound
    {F : Type*} [Ring F] {d : ℕ}
    {E : Finset ((Fin d → F) × (Fin d → F))} {Y : Finset (Fin d → F)} {m : ℝ}
    (hslice : ∀ z ∈ Y, ∀ t ∈ Y, m ≤ ((euclidDistSet (sndSlice E z) (sndSlice E t)).card : ℝ)) :
    m * ((euclidDistSet Y Y).card : ℝ) ≤ ((twoParamEuclidDistSet E).card : ℝ) := by
  have heq : ∀ A B : Finset (Fin d → F),
      genDistSet (fun _ ↦ (1 : F)) 2 A B = euclidDistSet A B := by
    intro A B
    ext t
    simp [genDist_apply, euclidDistSq_apply]
  rw [← twoParamGenDistSet_ones_two_eq_twoParamEuclidDistSet, ← heq Y Y]
  refine card_twoParamGenDistSet_ge_mul_of_sndSlice_bound fun z hz t ht ↦ ?_
  rw [heq]
  exact hslice z hz t ht

end Papers.arxiv_2101_10959
