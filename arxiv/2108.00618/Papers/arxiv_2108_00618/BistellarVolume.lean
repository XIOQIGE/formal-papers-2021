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

public import Papers.arxiv_2108_00618.ExtremalVolume

/-!
# Bistellar Operations and Extremal Volume of Bier Spheres

Formalization of Section 2, Part 2 (Proposition 4 and Proposition 5, lines
326–380) of `arXiv:2108.00618v1` (`bier_fans-3.tex`) under
standard Lean axioms:

- **Bistellar face insertion & volume / inclusion** (Proposition 4):
  `insertMinimalNonFace`, `boundaryCount_insertMinimalNonFace_of_mem`,
  `boundaryCount_insertMinimalNonFace_of_notMem`, `bierFacetCount_insertMinimalNonFace_sub`,
  `volumeReal_starBody_insertMinimalNonFace_sub`, `starBody_subset_insertMinimalNonFace_iff`,
  `starBody_insertMinimalNonFace_subset_iff`, `starBody_ssubset_insertMinimalNonFace_iff`,
  `starBody_eq_insertMinimalNonFace_iff`, `starBody_insertMinimalNonFace_ssubset_iff`.
- **Maximal and minimal facet count & volume** (Proposition 5):
  `bierFacetCount_le_skeletonComplex_odd`, `bierFacetCount_eq_skeletonComplex_odd_iff`,
  `volumeReal_starBody_le_of_odd`, `volumeReal_starBody_eq_of_odd_iff`,
  `bierFacetCount_le_skeletonComplex_even`, `bierFacetCount_eq_skeletonComplex_even_iff`,
  `volumeReal_starBody_le_of_even`, `volumeReal_starBody_eq_of_even_iff`,
  `n_le_bierFacetCount`, `bierFacetCount_eq_iff_of_three_le`,
  `exists_minimal_bierFacetCount_ne_two`, `volumeReal_starBody_ge_mul_simplexBaseVol`,
  `volumeReal_starBody_eq_mul_iff_of_three_le`, `exists_minimal_volumeReal_starBody_ne_two`.

## Source correspondence

Source file: `bier_fans-3.tex` (`arXiv:2108.00618v1`).
- Proposition 4 (`bier_fans-3.tex:329-362`): `insertMinimalNonFace` through
  `starBody_insertMinimalNonFace_ssubset_iff`.
- Proposition 5 (`bier_fans-3.tex:364-380`, Eq. (15), Eq. (16)):
  `bierFacetCount_le_skeletonComplex_odd` through `exists_minimal_volumeReal_starBody_ne_two`.

## Formalization Notes

- In Proposition 4 (`bier_fans-3.tex:334`), the volume change is
  written as `(|B| - |C|) Vol₀`, which reverses the sign relative to `bier_fans-3.tex:338-340`;
  the correct change is `(|C| - |B|) Vol₀` (`volumeReal_starBody_insertMinimalNonFace_sub`).
- In `bier_fans-3.tex:359`, the strict inclusion `Star(K) ⊂neq Star(K')` is stated for `|B| > |C|`;
  the correct condition is `|B| < |C|` (`starBody_ssubset_insertMinimalNonFace_iff`), while
  `|C| < |B|` gives `Star(K') ⊂neq Star(K)` (`starBody_insertMinimalNonFace_ssubset_iff`).
- In Proposition 5 (`bier_fans-3.tex:375`), the minimal-volume uniqueness
  claim fails at `n = 2` (`exists_minimal_bierFacetCount_ne_two`,
  `exists_minimal_volumeReal_starBody_ne_two`) and holds sharply for `3 ≤ n`
  (`bierFacetCount_eq_iff_of_three_le`, `volumeReal_starBody_eq_mul_iff_of_three_le`).
-/

public section

namespace Papers.arxiv_2108_00618

open Finset Function MeasureTheory Set
open scoped BigOperators Nat Pointwise

/-! ### 1. Proposition 4 (`bier_fans-3.tex:329-362`): Bistellar face insertion -/

section BistellarFlip

/-- Adding a minimal non-face `B` (`∀ i ∈ B, B.erase i ∈ K.faceIdeal`) to a simplicial complex
`K` produces `K' = K ∪ {B}` (`bier_fans-3.tex:331`). -/
def insertMinimalNonFace {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (B : Finset (Fin n)) (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := K.faces ∪ {B}
  isRelLowerSet_faces := by
    rintro σ (hσ | rfl)
    · exact ⟨(K.isRelLowerSet_faces hσ).1,
        fun _ hτσ hτ ↦ Or.inl ((K.isRelLowerSet_faces hσ).2 hτσ hτ)⟩
    · refine ⟨hBne, fun τ hτσ hτne ↦ ?_⟩
      by_cases hτ : τ = σ; · exact Or.inr hτ
      obtain ⟨i, hiσ, hiτ⟩ := Finset.not_subset.mp fun h ↦ hτ (Finset.Subset.antisymm hτσ h)
      exact Or.inl (PreAbstractSimplicialComplex.mem_faceIdeal_iff.mp (hBmin i hiσ) hτne
        (Finset.coe_subset.mpr (Finset.subset_erase.mpr ⟨hτσ, hiτ⟩)))

theorem insertMinimalNonFace_def {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (B : Finset (Fin n)) (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal) :
    (insertMinimalNonFace K B hBne hBmin).faces = K.faces ∪ {B} := by
  simp [insertMinimalNonFace]

@[simp]
theorem mem_insertMinimalNonFace_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {B : Finset (Fin n)} {hBne : B.Nonempty}
    {hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal}
    {S : Finset (Fin n)} :
    S ∈ insertMinimalNonFace K B hBne hBmin ↔ S ∈ K ∨ S = B := by rfl

private theorem coe_mem_faceIdeal_insertMinimalNonFace_iff {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {B : Finset (Fin n)} {hBne : B.Nonempty}
    {hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal}
    {S : Finset (Fin n)} :
    (S : Set (Fin n)) ∈ (insertMinimalNonFace K B hBne hBmin).faceIdeal ↔
      (S : Set (Fin n)) ∈ K.faceIdeal ∨ S = B := by
  simp only [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff, mem_insertMinimalNonFace_iff]
  tauto

theorem isProperComplex_insertMinimalNonFace {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBu : B ≠ Finset.univ) :
    IsProperComplex (insertMinimalNonFace K B hBne hBmin) :=
  isProperComplex_iff.mpr ⟨(isProperComplex_iff.mp hK).1, fun h ↦
    (mem_insertMinimalNonFace_iff.mp h).elim (isProperComplex_iff.mp hK).2 (fun h' ↦ hBu h'.symm)⟩

private noncomputable def bFinset {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (i : Fin n) : Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (fun S ↦ (S : Set (Fin n)) ∈ K.faceIdeal ∧
    ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal) (Classical.decPred _) Finset.univ

private lemma mem_bFinset_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {i : Fin n}
    {S : Finset (Fin n)} :
    S ∈ bFinset K i ↔ (S : Set (Fin n)) ∈ K.faceIdeal ∧
      ((insert i S : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by simp [bFinset]

private lemma boundaryCount_eq_card_bFinset {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (i : Fin n) : boundaryCount K i = (bFinset K i).card := by rw [boundaryCount_def]; rfl

private lemma coe_notMem_faceIdeal {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {B : Finset (Fin n)} (hBne : B.Nonempty) (hBK : B ∉ K) : (B : Set (Fin n)) ∉ K.faceIdeal := by
  rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
  rintro (rfl | h); exacts [Finset.not_nonempty_empty hBne, hBK h]

/-- Directional boundary count `mᵢ(K ∪ {B}) + 1 = mᵢ(K)` for `i ∈ B` (`B ∉ K`). -/
theorem boundaryCount_insertMinimalNonFace_of_mem {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) {i : Fin n} (hi : i ∈ B) :
    boundaryCount (insertMinimalNonFace K B hBne hBmin) i + 1 = boundaryCount K i := by
  let K' := insertMinimalNonFace K B hBne hBmin
  have hBi := coe_notMem_faceIdeal hBne hBK
  have hnot : B.erase i ∉ bFinset K' i := by
    rw [mem_bFinset_iff, not_and, not_not, Finset.insert_erase hi]
    exact fun _ ↦ coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inr rfl)
  have heq : bFinset K i = insert (B.erase i) (bFinset K' i) := by
    ext S; simp only [Finset.mem_insert, mem_bFinset_iff]; constructor
    · rintro ⟨hS, hiS⟩; by_cases hSe : S = B.erase i; · exact Or.inl hSe
      refine Or.inr ⟨coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inl hS), fun hm ↦ ?_⟩
      rcases coe_mem_faceIdeal_insertMinimalNonFace_iff.mp hm with h1 | h2
      · exact hiS h1
      · refine hSe (h2 ▸ (Finset.erase_insert fun h ↦ hBi ?_).symm)
        rw [Finset.insert_eq_of_mem h] at h2; exact h2 ▸ hS
    · rintro (rfl | ⟨hS', hiS'⟩); · exact ⟨hBmin i hi, by rwa [Finset.insert_erase hi]⟩
      rcases coe_mem_faceIdeal_insertMinimalNonFace_iff.mp hS' with hS | rfl
      · exact ⟨hS, fun h ↦ hiS' (coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inl h))⟩
      · refine False.elim (hiS' ?_); rw [Finset.insert_eq_of_mem hi]
        exact coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inr rfl)
  rw [boundaryCount_eq_card_bFinset, boundaryCount_eq_card_bFinset, heq,
    Finset.card_insert_of_notMem hnot]

/-- Directional boundary count `mᵢ(K ∪ {B}) = mᵢ(K) + 1` for `i ∉ B` (`B ∉ K`). -/
theorem boundaryCount_insertMinimalNonFace_of_notMem {n : ℕ}
    {K : PreAbstractSimplicialComplex (Fin n)} {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) {i : Fin n} (hi : i ∉ B) :
    boundaryCount (insertMinimalNonFace K B hBne hBmin) i = boundaryCount K i + 1 := by
  let K' := insertMinimalNonFace K B hBne hBmin
  have hBi := coe_notMem_faceIdeal hBne hBK
  have heq : bFinset K' i = insert B (bFinset K i) := by
    ext S; simp only [Finset.mem_insert, mem_bFinset_iff]; constructor
    · rintro ⟨hS', hiS'⟩; rcases coe_mem_faceIdeal_insertMinimalNonFace_iff.mp hS' with hS | rfl
      · exact Or.inr ⟨hS, fun hm ↦
          hiS' (coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inl hm))⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hS, hiS⟩)
      · refine ⟨coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inr rfl), fun hm ↦ ?_⟩
        rcases coe_mem_faceIdeal_insertMinimalNonFace_iff.mp hm with h1 | h2
        exacts [hBi (K.faceIdeal.lower (Finset.coe_subset.mpr (Finset.subset_insert _ _)) h1),
          hi (h2 ▸ Finset.mem_insert_self i S)]
      · refine ⟨coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inl hS), fun hm ↦ ?_⟩
        rcases coe_mem_faceIdeal_insertMinimalNonFace_iff.mp hm with h1 | h2
        exacts [hiS h1, hi (h2 ▸ Finset.mem_insert_self i S)]
  rw [boundaryCount_eq_card_bFinset, boundaryCount_eq_card_bFinset, heq,
    Finset.card_insert_of_notMem fun h ↦ hBi (mem_bFinset_iff.mp h).1]

/-- Facet count change under bistellar insertion of a minimal non-face `B` (`B ∉ K`, `B ≠ univ`):
`f_{n-1}(Bier(K ∪ {B})) - f_{n-1}(Bier(K)) = |[n] \ B| - |B|`. -/
theorem bierFacetCount_insertMinimalNonFace_sub {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    (bierFacetCount (insertMinimalNonFace K B hBne hBmin) : ℤ) - (bierFacetCount K : ℤ) =
      ((Bᶜ : Finset (Fin n)).card : ℤ) - (B.card : ℤ) := by
  let K' := insertMinimalNonFace K B hBne hBmin
  have hK' := isProperComplex_insertMinimalNonFace hK hBne hBmin hBu
  rw [bierFacetCount_eq_sum_boundaryCount hn hK', bierFacetCount_eq_sum_boundaryCount hn hK]
  push_cast; rw [← Finset.sum_sub_distrib, ← Finset.sum_add_sum_compl B]
  have hBsum : ∑ i ∈ B, ((boundaryCount K' i : ℤ) - (boundaryCount K i : ℤ)) = -(B.card : ℤ) := by
    simp [Finset.sum_congr rfl fun i hi ↦ show
      (boundaryCount K' i : ℤ) - (boundaryCount K i : ℤ) = -1 by
      have := boundaryCount_insertMinimalNonFace_of_mem hBne hBmin hBK hi; dsimp only [K']; omega]
  have hCsum : ∑ i ∈ Bᶜ, ((boundaryCount K' i : ℤ) - (boundaryCount K i : ℤ)) =
      ((Bᶜ : Finset (Fin n)).card : ℤ) := by
    simp [Finset.sum_congr rfl fun i hi ↦ show
      (boundaryCount K' i : ℤ) - (boundaryCount K i : ℤ) = 1 by
      have := boundaryCount_insertMinimalNonFace_of_notMem hBne hBmin hBK (Finset.mem_compl.mp hi)
      dsimp only [K']; omega]
  rw [hBsum, hCsum]; ring

/-- Repaired volume difference formula for Proposition 4 (`bier_fans-3.tex:334`, correcting
the sign reversal in `bier_fans-3.tex:334`):
`Vol(Star_b(K ∪ {B})) - Vol(Star_b(K)) = (|Bᶜ| - |B|) Vol₀(b)`. -/
theorem volumeReal_starBody_insertMinimalNonFace_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    volume.real (starBody b (insertMinimalNonFace K B hBne hBmin)) - volume.real (starBody b K) =
      (((Bᶜ : Finset (Fin n)).card : ℝ) - (B.card : ℝ)) * simplexBaseVol b := by
  have hK' := isProperComplex_insertMinimalNonFace hK hBne hBmin hBu
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK',
    volumeReal_starBody_eq_mul_bierFacetCount hn hb hK, ← mul_sub]
  have hsub := congrArg (Int.cast (R := ℝ))
    (bierFacetCount_insertMinimalNonFace_sub hn hK hBne hBmin hBK hBu)
  push_cast at hsub; rw [hsub, mul_comm]

theorem volumeReal_starBody_insertMinimalNonFace_sub_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) (hlt : 2 * B.card < n) :
    0 < volume.real (starBody b (insertMinimalNonFace K B hBne hBmin)) -
      volume.real (starBody b K) := by
  rw [volumeReal_starBody_insertMinimalNonFace_sub hn hb hK hBne hBmin hBK hBu]
  have hc : B.card < (Bᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  exact mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hc)) (simplexBaseVol_pos (by omega) hb)

theorem volumeReal_starBody_insertMinimalNonFace_sub_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) (heq : 2 * B.card = n) :
    volume.real (starBody b (insertMinimalNonFace K B hBne hBmin)) -
      volume.real (starBody b K) = 0 := by
  rw [volumeReal_starBody_insertMinimalNonFace_sub hn hb hK hBne hBmin hBK hBu]
  have hc : (Bᶜ : Finset (Fin n)).card = B.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  simp [hc]

theorem volumeReal_starBody_insertMinimalNonFace_sub_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) (hgt : n < 2 * B.card) :
    volume.real (starBody b (insertMinimalNonFace K B hBne hBmin)) -
      volume.real (starBody b K) < 0 := by
  rw [volumeReal_starBody_insertMinimalNonFace_sub hn hb hK hBne hBmin hBK hBu]
  have hc : (Bᶜ : Finset (Fin n)).card < B.card := by
    rw [Finset.card_compl, Fintype.card_fin]; omega
  exact mul_neg_of_neg_of_pos (sub_neg.mpr (Nat.cast_lt.mpr hc)) (simplexBaseVol_pos (by omega) hb)

private lemma sum_eq_zero_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) : ∑ k : Fin n, b k = 0 := by
  have hker : (fun _ : Fin n ↦ (1 : ℝ)) ∈ LinearMap.ker (circuitCombination b) :=
    (isCircuit_iff.mp hb).2.2 ▸ Submodule.subset_span (Set.mem_singleton _)
  simpa [LinearMap.mem_ker, circuitCombination_apply] using hker

private lemma exists_coeffs_of_isCircuit {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} (hb : IsCircuit b) {c d : Fin n → ℝ}
    (hcd : ∑ k : Fin n, c k • b k = ∑ k : Fin n, d k • b k) :
    ∃ α : ℝ, ∀ k : Fin n, c k - d k = α := by
  have hker : c - d ∈ LinearMap.ker (circuitCombination b) := by
    rw [LinearMap.mem_ker, circuitCombination_apply]
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hcd, sub_self]
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp ((isCircuit_iff.mp hb).2.2 ▸ hker)
  exact ⟨α, fun k ↦ by simpa using (congrFun hα k).symm⟩

private lemma cone_bierSimplex_eq_hull {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) (S T : Finset (Fin n)) :
    convexHull ℝ (insert (0 : E) (bierSimplex b S T)) =
      convexHull ℝ (insert (0 : E) ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n))))) :=
  le_antisymm (convexHull_min (fun _ hy ↦ hy.elim
    (fun h ↦ h.symm ▸ subset_convexHull ℝ _ (Set.mem_insert (0 : E) _))
    fun h ↦ convexHull_mono (Set.subset_insert 0 _) (bierSimplex_def b S T ▸ h))
    (convex_convexHull ℝ _))
    (convexHull_mono (Set.insert_subset_insert (bierSimplex_def b S T ▸ subset_convexHull ℝ _)))

private lemma mem_cone_bierSimplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} {S T : Finset (Fin n)} (hST : Disjoint S T) {x : E} :
    x ∈ convexHull ℝ (insert (0 : E) (bierSimplex b S T)) ↔
      ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∉ S ∪ T, c k = 0) ∧ (∑ k : Fin n, c k ≤ 1) ∧
        x = ∑ k : Fin n, c k • (if k ∈ T then -b k else b k) := by
  classical
  let sgn : Fin n → E := fun k ↦ if k ∈ T then -b k else b k
  let R : Set E := {y | ∃ c : Fin n → ℝ, (∀ k, 0 ≤ c k) ∧ (∀ k ∉ S ∪ T, c k = 0) ∧
    (∑ k : Fin n, c k ≤ 1) ∧ y = ∑ k : Fin n, c k • sgn k}
  have hR : Convex ℝ R := by
    rintro _ ⟨c₁, h1, h1s, h1le, rfl⟩ _ ⟨c₂, h2, h2s, h2le, rfl⟩ a b ha hb hab
    exact ⟨fun k ↦ a * c₁ k + b * c₂ k,
      fun k ↦ add_nonneg (mul_nonneg ha (h1 k)) (mul_nonneg hb (h2 k)),
      fun k hk ↦ by simp [h1s k hk, h2s k hk],
      by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; nlinarith,
      by simp [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]⟩
  rw [cone_bierSimplex_eq_hull]; constructor
  · exact fun hx ↦ convexHull_min (by
      rintro _ (rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp, by simp⟩
      · refine ⟨Pi.single k 1, fun j ↦ by by_cases hj : j = k <;> simp [hj],
          fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by subst h; exact hj (Finset.mem_union_left _ hk))
            _, by simp, ?_⟩
        rw [Finset.sum_eq_single k (fun _ _ hxk ↦ by simp [hxk]) (by simp)]
        simp [sgn, Finset.disjoint_left.mp hST (Finset.mem_coe.mp hk)]
      · refine ⟨Pi.single k 1, fun j ↦ by by_cases hj : j = k <;> simp [hj],
          fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ by
            subst h; exact hj (Finset.mem_union_right _ hk)) _, by simp, ?_⟩
        rw [Finset.sum_eq_single k (fun _ _ hxk ↦ by simp [hxk]) (by simp)]
        simp [sgn, Finset.mem_coe.mp hk]) hR hx
  · rintro ⟨c, hc0, hcs, hcle, rfl⟩
    let v : Option (Fin n) → E := fun | none => 0 | some k => if k ∈ S ∪ T then sgn k else 0
    have hv : ∀ o : Option (Fin n),
        v o ∈ insert (0 : E) ((b '' (S : Set (Fin n))) ∪ ((-b) '' (T : Set (Fin n)))) := by
      rintro (_ | k); · exact Set.mem_insert 0 _
      dsimp only [v]; split_ifs with hk
      · exact Set.mem_insert_of_mem _ ((Finset.mem_union.mp hk).elim
          (fun h ↦ Or.inl ⟨k, h, by simp [sgn, Finset.disjoint_left.mp hST h]⟩)
          fun h ↦ Or.inr ⟨k, h, by simp [sgn, h]⟩)
      · exact Set.mem_insert 0 _
    let w : Option (Fin n) → ℝ := fun | none => 1 - ∑ k : Fin n, c k | some k => c k
    have hsum := (convex_convexHull ℝ _).sum_mem (t := Finset.univ) (w := w) (z := v)
      (fun o _ ↦ match o with | none => sub_nonneg.mpr hcle | some k => hc0 k)
      (by simp [w, Fintype.sum_option]) fun o _ ↦ subset_convexHull ℝ _ (hv o)
    rw [Fintype.sum_option, show w none • v none = 0 by simp [v], zero_add,
      Finset.sum_congr rfl fun k _ ↦ show w (some k) • v (some k) = c k • sgn k by
        dsimp only [w, v]; split_ifs with hk <;> [rfl; simp [hcs k hk]]] at hsum
    exact hsum

private lemma coe_mem_alexanderDual_faceIdeal_iff {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : (Finset.univ : Finset (Fin n)) ∉ K)
    {T : Finset (Fin n)} :
    (T : Set (Fin n)) ∈ K.alexanderDual.faceIdeal ↔
      ((Tᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [PreAbstractSimplicialComplex.faceIdeal_alexanderDual hK, LowerSet.mem_alexanderDual_iff]
  simp

private lemma neg_mem_cone_bierSimplex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {b : Fin n → E} {S T : Finset (Fin n)} (hST : Disjoint S T) {y : E} :
    -y ∈ convexHull ℝ (insert (0 : E) (bierSimplex b S T)) ↔
      y ∈ convexHull ℝ (insert (0 : E) (bierSimplex b T S)) := by
  have swap_aux : ∀ {A B : Finset (Fin n)} (hAB : Disjoint A B) {z : E},
      -z ∈ convexHull ℝ (insert (0 : E) (bierSimplex b A B)) →
        z ∈ convexHull ℝ (insert (0 : E) (bierSimplex b B A)) := fun {A B} hAB z hz ↦ by
    rw [mem_cone_bierSimplex_iff hAB] at hz; obtain ⟨c, hc0, hcs, hcle, hz_eq⟩ := hz
    rw [mem_cone_bierSimplex_iff hAB.symm]
    refine ⟨c, hc0, fun k hk ↦ hcs k (by simpa [Finset.union_comm] using hk), hcle, ?_⟩
    rw [show z = -(-z) by simp, hz_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hkA : k ∈ A <;> by_cases hkB : k ∈ B
    exacts [absurd hkB (Finset.disjoint_left.mp hAB hkA), by simp [hkA, hkB],
      by simp [hkA, hkB], by simp [hcs k (by simp [hkA, hkB])]]
  exact ⟨swap_aux hST, fun hy ↦ swap_aux hST.symm (by simpa using hy)⟩

private lemma starBody_alexanderDual {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (b : Fin n → E) {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    starBody b K.alexanderDual = -starBody b K := by
  have hKK := PreAbstractSimplicialComplex.alexanderDual_alexanderDual_of_univ_notMem
    (isProperComplex_iff.mp hK).2
  ext x; rw [Set.mem_neg, starBody_def, starBody_def]
  simp only [Set.mem_insert_iff, Set.mem_iUnion]
  have swap_mem : ∀ {σ : Finset (Fin n ⊕ Fin n)}, σ.Nonempty →
      σ.toRight.Nonempty ∨ σ.toLeft.Nonempty := fun ⟨v, hv⟩ ↦ by
    rcases v with k | k
    exacts [Or.inr ⟨k, Finset.mem_toLeft.mpr hv⟩, Or.inl ⟨k, Finset.mem_toRight.mpr hv⟩]
  constructor
  · rintro (rfl | ⟨σ, hσ, hx⟩); · exact Or.inl (by simp)
    obtain ⟨hσne, hL, hR, hdisj⟩ := mem_bierSphere_iff.mp hσ
    refine Or.inr ⟨σ.toRight.disjSum σ.toLeft,
      bierSphere_def _ ▸ disjSum_mem_deletedJoin_iff.mpr
        ⟨swap_mem hσne, (hKK ▸ hR).imp id id, hL.imp id id, hdisj.symm⟩, ?_⟩
    rw [toLeft_disjSum, toRight_disjSum]
    exact (neg_mem_cone_bierSimplex_iff hdisj).mp (by simpa using hx)
  · rintro (hx | ⟨τ, hτ, hx⟩); · exact Or.inl (neg_eq_zero.mp hx)
    obtain ⟨hτne, hL, hR, hdisj⟩ := mem_bierSphere_iff.mp hτ
    refine Or.inr ⟨τ.toRight.disjSum τ.toLeft,
      bierSphere_def _ ▸ disjSum_mem_deletedJoin_iff.mpr
        ⟨swap_mem hτne, hR.imp id id, (hKK.symm ▸ hL).imp id id, hdisj.symm⟩, ?_⟩
    rw [toLeft_disjSum, toRight_disjSum]; exact (neg_mem_cone_bierSimplex_iff hdisj).mp hx

/-- Set-inclusion characterization for Proposition 4 (`bier_fans-3.tex:358-359`):
`Star_b(K) ⊆ Star_b(K ∪ {B}) ↔ |B| ≤ |[n] \ B|`. -/
theorem starBody_subset_insertMinimalNonFace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    starBody b K ⊆ starBody b (insertMinimalNonFace K B hBne hBmin) ↔
      B.card ≤ (Bᶜ : Finset (Fin n)).card := by
  classical
  let K' := insertMinimalNonFace K B hBne hBmin
  have hK' := isProperComplex_insertMinimalNonFace hK hBne hBmin hBu
  have hn1 : 1 ≤ n := by omega
  have hu : (Finset.univ : Finset (Fin n)) ∉ K := (isProperComplex_iff.mp hK).2
  have hu' : (Finset.univ : Finset (Fin n)) ∉ K' := (isProperComplex_iff.mp hK').2
  let C : Finset (Fin n) := Bᶜ
  have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    simpa [C, Finset.compl_eq_empty_iff] using hBu)
  have hsum0 := sum_eq_zero_of_isCircuit hb
  constructor
  · intro hsub; by_contra hnot
    have hlt : C.card < B.card := Nat.lt_of_not_ge hnot
    have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
    let y₀ : E := ∑ k ∈ C, (C.card : ℝ)⁻¹ • (-b k)
    have hy₀_sum : y₀ = ∑ k : Fin n, (if k ∈ C then -(C.card : ℝ)⁻¹ else 0) • b k := by
      simp only [y₀, smul_neg, ← neg_smul, ite_smul, zero_smul, Finset.sum_ite_mem,
        Finset.univ_inter]
    have hy₀_mem : y₀ ∈ starBody b K := by
      rw [starBody_def]; refine Or.inr (Set.mem_iUnion₂.mpr ⟨(∅ : Finset _).disjSum C, ?_, ?_⟩)
      · rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
        refine ⟨Or.inr hCne, Or.inl rfl,
          Or.inr (PreAbstractSimplicialComplex.mem_alexanderDual_iff.mpr ⟨hCne, ?_⟩),
          Finset.disjoint_empty_left C⟩
        rw [Finset.coe_compl, compl_compl]; exact coe_notMem_faceIdeal hBne hBK
      · rw [toLeft_disjSum, toRight_disjSum,
          mem_cone_bierSimplex_iff (Finset.disjoint_empty_left C)]
        refine ⟨fun k ↦ if k ∈ C then (C.card : ℝ)⁻¹ else 0,
          fun k ↦ by dsimp only; split_ifs <;> positivity, fun k hk ↦ by simp_all,
          by simp [Finset.sum_ite_mem, hCpos.ne'], ?_⟩
        rw [hy₀_sum]; exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k ∈ C <;> simp [hk]
    rcases starBody_def b K' ▸ hsub hy₀_mem with hy0 | hy1
    · have hcd0 : ∑ k : Fin n, (if k ∈ C then -(C.card : ℝ)⁻¹ else 0) • b k =
          ∑ k : Fin n, (0 : ℝ) • b k := by rw [← hy₀_sum, hy0]; simp
      obtain ⟨α, hα⟩ := exists_coeffs_of_isCircuit hb hcd0
      obtain ⟨i, hiB⟩ := hBne; obtain ⟨j, hjC⟩ := hCne
      have hα0 : α = 0 := by simpa [C, Finset.notMem_compl.mpr hiB] using (hα i).symm
      have hinv : -(C.card : ℝ)⁻¹ = 0 := by simpa [hjC, hα0] using hα j
      linarith [inv_pos.mpr hCpos]
    · simp only [Set.mem_iUnion] at hy1; obtain ⟨σ, hσ, hyσ⟩ := hy1
      obtain ⟨_, _, hTR, hdisj⟩ := mem_bierSphere_iff.mp hσ
      obtain ⟨c, hc0, _, hcle, hc_eq⟩ := (mem_cone_bierSimplex_iff hdisj).mp hyσ
      have hcd : ∑ k : Fin n, ((if k ∈ σ.toRight then -1 else (1 : ℝ)) * c k) • b k =
          ∑ k : Fin n, (if k ∈ C then -(C.card : ℝ)⁻¹ else 0) • b k := by
        rw [← hy₀_sum, hc_eq]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [mul_comm]
      obtain ⟨α, hα⟩ := exists_coeffs_of_isCircuit hb hcd
      have hBC : (B.card : ℝ) + (C.card : ℝ) = n := by
        have h := Finset.card_add_card_compl B; rw [Fintype.card_fin] at h
        dsimp only [C]; exact_mod_cast h
      have hC_ge : ∀ k ∈ C, (C.card : ℝ)⁻¹ - α ≤ c k := fun k hk ↦ by
        have h := hα k; rw [ite_eq_left_iff.mpr fun hC ↦ absurd hk hC] at h
        split_ifs at h <;> linarith [hc0 k]
      have hB_abs : ∀ k ∈ B, α ≤ c k ∧ -α ≤ c k := fun k hk ↦ by
        have h := hα k; rw [ite_eq_right_iff.mpr fun hC ↦ absurd hC
          (Finset.notMem_compl.mpr hk), sub_zero] at h
        split_ifs at h <;> constructor <;> linarith [hc0 k]
      have hsumC : 1 - (C.card : ℝ) * α ≤ ∑ k ∈ C, c k := calc
        1 - (C.card : ℝ) * α = ∑ _k ∈ C, ((C.card : ℝ)⁻¹ - α) := by
          simp [Finset.sum_sub_distrib, mul_inv_cancel₀ hCpos.ne']
        _ ≤ ∑ k ∈ C, c k := Finset.sum_le_sum hC_ge
      have htot : ∑ k : Fin n, c k = ∑ k ∈ B, c k + ∑ k ∈ C, c k :=
        (Finset.sum_add_sum_compl B c).symm
      rcases lt_trichotomy α 0 with hneg | rfl | hpos
      · have hsumB : (B.card : ℝ) * (-α) ≤ ∑ k ∈ B, c k := by
          simpa using Finset.sum_le_sum (s := B) fun k hk ↦ (hB_abs k hk).2
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        nlinarith [mul_pos hn_pos (neg_pos.mpr hneg)]
      · have hCsub : C ⊆ σ.toRight := fun k hkC ↦ by
          by_contra hkT; have h := hα k; simp [hkC, hkT] at h; linarith [hc0 k, inv_pos.mpr hCpos]
        exact (coe_mem_alexanderDual_faceIdeal_iff hn1 hu').mp
          (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hTR)
          (K'.faceIdeal.lower (Finset.coe_subset.mpr fun k hk ↦ by
            by_contra hkB; exact Finset.mem_compl.mp hk (hCsub (Finset.mem_compl.mpr hkB)))
            (coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inr rfl)))
      · have hsumB : (B.card : ℝ) * α ≤ ∑ k ∈ B, c k := by
          simpa using Finset.sum_le_sum (s := B) fun k hk ↦ (hB_abs k hk).1
        nlinarith [mul_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt)) hpos]
  · intro hle x hx; rw [starBody_def] at hx ⊢
    rcases hx with rfl | hx; · exact Or.inl rfl
    simp only [Set.mem_iUnion] at hx; obtain ⟨σ, hσ, hxσ⟩ := hx
    obtain ⟨hσne, hSL, hTR, hdisj⟩ := mem_bierSphere_iff.mp hσ
    have hSL' : (σ.toLeft : Set (Fin n)) ∈ K'.faceIdeal :=
      coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr
        (Or.inl (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hSL))
    by_cases hTB : σ.toRight = C
    · rw [mem_cone_bierSimplex_iff hdisj] at hxσ; obtain ⟨c, hc0, _, hcle, rfl⟩ := hxσ
      obtain ⟨j₀, hj₀C, hj₀⟩ := Finset.exists_min_image C c hCne
      let t : ℝ := c j₀
      let c' : Fin n → ℝ := fun k ↦ if k ∈ C then c k - t else c k + t
      let τ : Finset (Fin n ⊕ Fin n) := B.disjSum (C.erase j₀)
      have hτdisj : Disjoint B (C.erase j₀) :=
        Disjoint.mono_right (Finset.erase_subset _ _) disjoint_compl_right
      have hτmem : τ ∈ bierSphere K' := by
        rw [bierSphere_def, disjSum_mem_deletedJoin_iff]
        refine ⟨Or.inl hBne, Or.inr (mem_insertMinimalNonFace_iff.mpr (Or.inr rfl)), ?_, hτdisj⟩
        have hnot : (((C.erase j₀)ᶜ : Finset (Fin n)) : Set (Fin n)) ∉ K'.faceIdeal := by
          rw [show (C.erase j₀)ᶜ = insert j₀ B by ext k; simp [C],
            coe_mem_faceIdeal_insertMinimalNonFace_iff]
          rintro (hKins | hins)
          · exact coe_notMem_faceIdeal hBne hBK
              (K.faceIdeal.lower (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hKins)
          · exact Finset.mem_compl.mp hj₀C (hins ▸ Finset.mem_insert_self j₀ B)
        exact (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp
          ((coe_mem_alexanderDual_faceIdeal_iff hn1 hu').mpr hnot)).imp id id
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨τ, hτmem, ?_⟩)
      rw [toLeft_disjSum, toRight_disjSum, mem_cone_bierSimplex_iff hτdisj]
      refine ⟨c', fun k ↦ ?_, fun k hk ↦ ?_, ?_, ?_⟩
      · dsimp only [c']; split_ifs with hkC
        exacts [sub_nonneg.mpr (hj₀ k hkC), add_nonneg (hc0 k) (hc0 j₀)]
      · have hkj : k = j₀ := by
          by_contra hne; apply hk; by_cases hkB : k ∈ B
          exacts [Finset.mem_union_left _ hkB,
            Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_compl.mpr hkB⟩)]
        subst hkj; simp [c', hj₀C, t]
      · have hsum : ∑ k : Fin n, c' k =
            (∑ k : Fin n, c k) + ((B.card : ℝ) - (C.card : ℝ)) * t := by
          rw [← Finset.sum_add_sum_compl B c', ← Finset.sum_add_sum_compl B c]
          have h1 : ∑ k ∈ B, c' k = ∑ k ∈ B, c k + (B.card : ℝ) * t := by
            rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_right_iff.mpr
                fun hC ↦ absurd hC (Finset.notMem_compl.mpr hk),
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have h2 : ∑ k ∈ C, c' k = ∑ k ∈ C, c k - (C.card : ℝ) * t := by
            rw [Finset.sum_congr rfl fun k hk ↦ ite_eq_left_iff.mpr fun hC ↦ absurd hk hC,
              Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
          change _ + ∑ k ∈ C, c' k = _ + ∑ k ∈ C, c k + _; rw [h1, h2]; ring
        linarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr hle)) (hc0 j₀)]
      · have hzero : t • ∑ k : Fin n, b k = 0 := by rw [hsum0, smul_zero]
        rw [← add_zero (∑ k : Fin n, c k • if k ∈ σ.toRight then -b k else b k), ← hzero,
          Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [c']
        by_cases hkC : k ∈ C
        · have hkT : k ∈ σ.toRight := hTB ▸ hkC
          by_cases hkj : k = j₀
          · subst hkj; simp [hkC, hkT, t]
          · have hkE : k ∈ C.erase j₀ := Finset.mem_erase.mpr ⟨hkj, hkC⟩
            simp only [hkC, ↓reduceIte, hkT, hkE, smul_neg, sub_smul]; abel
        · have hkT : k ∉ σ.toRight := hTB ▸ hkC
          have hkE : k ∉ C.erase j₀ := fun h ↦ hkC (Finset.erase_subset _ _ h)
          simp only [hkC, ↓reduceIte, hkT, hkE, add_smul]
    · have hTR' : (σ.toRight : Set (Fin n)) ∈ K'.alexanderDual.faceIdeal := by
        rw [coe_mem_alexanderDual_faceIdeal_iff hn1 hu', coe_mem_faceIdeal_insertMinimalNonFace_iff]
        rintro (hK'1 | hB1)
        · exact (coe_mem_alexanderDual_faceIdeal_iff hn1 hu).mp
            (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr hTR) hK'1
        · exact hTB (by rw [← compl_compl σ.toRight, hB1])
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨σ, mem_bierSphere_iff.mpr ⟨hσne,
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hSL').imp id id,
        (PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hTR').imp id id, hdisj⟩, hxσ⟩)

/-- Dual set-inclusion characterization for Proposition 4 (`bier_fans-3.tex:358-359`):
`Star_b(K ∪ {B}) ⊆ Star_b(K) ↔ |[n] \ B| ≤ |B|`. -/
theorem starBody_insertMinimalNonFace_subset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    starBody b (insertMinimalNonFace K B hBne hBmin) ⊆ starBody b K ↔
      (Bᶜ : Finset (Fin n)).card ≤ B.card := by
  let K' := insertMinimalNonFace K B hBne hBmin
  have hK' := isProperComplex_insertMinimalNonFace hK hBne hBmin hBu
  have hn1 : 1 ≤ n := by omega
  have hu' : (Finset.univ : Finset (Fin n)) ∉ K' := (isProperComplex_iff.mp hK').2
  let L := K'.alexanderDual
  have hL : IsProperComplex L :=
    isProperComplex_iff.mpr ⟨hn1, PreAbstractSimplicialComplex.univ_notMem_alexanderDual K'⟩
  have hCne : (Bᶜ : Finset (Fin n)).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    simpa [Finset.compl_eq_empty_iff] using hBu)
  have hCmin : ∀ j ∈ (Bᶜ : Finset (Fin n)),
      (((Bᶜ : Finset (Fin n)).erase j : Finset (Fin n)) : Set (Fin n)) ∈ L.faceIdeal := by
    intro j hj; rw [coe_mem_alexanderDual_faceIdeal_iff hn1 hu']
    rw [show ((Bᶜ : Finset (Fin n)).erase j)ᶜ = insert j B by ext k; simp,
      coe_mem_faceIdeal_insertMinimalNonFace_iff]
    rintro (hKins | hins)
    · exact coe_notMem_faceIdeal hBne hBK
        (K.faceIdeal.lower (Finset.coe_subset.mpr (Finset.subset_insert _ _)) hKins)
    · exact Finset.mem_compl.mp hj (hins ▸ Finset.mem_insert_self j B)
  have hCL : (Bᶜ : Finset (Fin n)) ∉ L := fun h ↦ by
    have := (PreAbstractSimplicialComplex.mem_alexanderDual_iff.mp h).2
    rw [← Finset.coe_compl, compl_compl] at this
    exact this (coe_mem_faceIdeal_insertMinimalNonFace_iff.mpr (Or.inr rfl))
  have hCu : (Bᶜ : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
    rw [← compl_compl B, h, Finset.compl_univ] at hBne; exact Finset.not_nonempty_empty hBne
  have hL_eq : insertMinimalNonFace L Bᶜ hCne hCmin = K.alexanderDual := by
    refine SetLike.ext fun S ↦ ?_
    rw [mem_insertMinimalNonFace_iff]; dsimp only [L]
    rw [PreAbstractSimplicialComplex.mem_alexanderDual_iff,
      PreAbstractSimplicialComplex.mem_alexanderDual_iff, ← Finset.coe_compl S,
      coe_mem_faceIdeal_insertMinimalNonFace_iff]
    constructor
    · rintro (⟨hSne, hnot⟩ | rfl); · exact ⟨hSne, fun hS ↦ hnot (Or.inl hS)⟩
      refine ⟨hCne, fun hS ↦ ?_⟩; rw [compl_compl] at hS; exact coe_notMem_faceIdeal hBne hBK hS
    · rintro ⟨hSne, hnot⟩; by_cases hSB : S = Bᶜ; · exact Or.inr hSB
      refine Or.inl ⟨hSne, ?_⟩; rintro (hK_in | hSB')
      exacts [hnot hK_in, hSB (by rw [← compl_compl S, hSB'])]
  have hiff := starBody_subset_insertMinimalNonFace_iff hn hb hL hCne hCmin hCL hCu
  rw [hL_eq, starBody_alexanderDual b hK', starBody_alexanderDual b hK, compl_compl] at hiff
  simpa [Set.neg_subset_neg] using hiff

/-- Equality `Star_b(K) = Star_b(K ∪ {B}) ↔ |B| = |Bᶜ|` (`bier_fans-3.tex:358`). -/
theorem starBody_eq_insertMinimalNonFace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    starBody b K = starBody b (insertMinimalNonFace K B hBne hBmin) ↔
      B.card = (Bᶜ : Finset (Fin n)).card := by
  rw [Set.Subset.antisymm_iff, starBody_subset_insertMinimalNonFace_iff hn hb hK hBne hBmin hBK hBu,
    starBody_insertMinimalNonFace_subset_iff hn hb hK hBne hBmin hBK hBu]
  omega

/-- Strict inclusion `Star_b(K) ⊂ Star_b(K ∪ {B}) ↔ |B| < |Bᶜ|` (repairing `bier_fans-3.tex:359`).
-/
theorem starBody_ssubset_insertMinimalNonFace_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    starBody b K ⊂ starBody b (insertMinimalNonFace K B hBne hBmin) ↔
      B.card < (Bᶜ : Finset (Fin n)).card := by
  rw [lt_iff_le_and_ne, starBody_subset_insertMinimalNonFace_iff hn hb hK hBne hBmin hBK hBu,
    ne_eq, starBody_eq_insertMinimalNonFace_iff hn hb hK hBne hBmin hBK hBu]
  omega

/-- Reverse strict inclusion `Star_b(K ∪ {B}) ⊂ Star_b(K) ↔ |Bᶜ| < |B|`. -/
theorem starBody_insertMinimalNonFace_ssubset_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBne : B.Nonempty)
    (hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal)
    (hBK : B ∉ K) (hBu : B ≠ Finset.univ) :
    starBody b (insertMinimalNonFace K B hBne hBmin) ⊂ starBody b K ↔
      (Bᶜ : Finset (Fin n)).card < B.card := by
  rw [lt_iff_le_and_ne, starBody_insertMinimalNonFace_subset_iff hn hb hK hBne hBmin hBK hBu,
    ne_eq, eq_comm, starBody_eq_insertMinimalNonFace_iff hn hb hK hBne hBmin hBK hBu]
  omega

end BistellarFlip

/-! ### 2. Proposition 5 (`bier_fans-3.tex:364-376`): Extremal facet count and volume -/

section ExtremalVolumeAndFacetCount

private def eraseMaxFace {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (B : Finset (Fin n)) (hBmax : ∀ C ∈ K, B ⊆ C → C = B) :
    PreAbstractSimplicialComplex (Fin n) where
  faces := K.faces \ {B}
  isRelLowerSet_faces := fun {σ} ⟨hσ, hσB⟩ ↦
    ⟨(K.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, fun hτB ↦ hσB (hBmax σ hσ (hτB ▸ hτσ))⟩⟩

private lemma mem_eraseMaxFace_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {B : Finset (Fin n)} {hBmax : ∀ C ∈ K, B ⊆ C → C = B} {S : Finset (Fin n)} :
    S ∈ eraseMaxFace K B hBmax ↔ S ∈ K ∧ S ≠ B := by
  rfl

private lemma bierFacetCount_eraseMaxFace_sub {n : ℕ} (hn : 2 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K)
    {B : Finset (Fin n)} (hBK : B ∈ K) (hBmax : ∀ C ∈ K, B ⊆ C → C = B) :
    (bierFacetCount K : ℤ) - (bierFacetCount (eraseMaxFace K B hBmax) : ℤ) =
      ((Bᶜ : Finset (Fin n)).card : ℤ) - (B.card : ℤ) := by
  let K₀ := eraseMaxFace K B hBmax
  have hK₀ : IsProperComplex K₀ :=
    isProperComplex_iff.mpr ⟨(isProperComplex_iff.mp hK).1,
      fun h ↦ (isProperComplex_iff.mp hK).2 (mem_eraseMaxFace_iff.mp h).1⟩
  have hBne : B.Nonempty := (K.isRelLowerSet_faces hBK).1
  have hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K₀.faceIdeal := by
    intro i hi; rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    rcases (B.erase i).eq_empty_or_nonempty with h0 | hne
    · exact Or.inl h0
    · refine Or.inr (mem_eraseMaxFace_iff.mpr ⟨(K.isRelLowerSet_faces hBK).2
        (Finset.erase_subset i B) hne, fun heq ↦ Finset.notMem_erase i B (by rw [heq]; exact hi)⟩)
  have hBK₀ : B ∉ K₀ := fun h ↦ (mem_eraseMaxFace_iff.mp h).2 rfl
  have hBu : B ≠ Finset.univ := fun h ↦ (isProperComplex_iff.mp hK).2 (h ▸ hBK)
  have hK_eq : insertMinimalNonFace K₀ B hBne hBmin = K := SetLike.ext fun S ↦ by
    rw [mem_insertMinimalNonFace_iff, mem_eraseMaxFace_iff]
    exact ⟨fun h ↦ h.elim And.left (· ▸ hBK),
      fun h ↦ by by_cases hS : S = B; exacts [Or.inr hS, Or.inl ⟨h, hS⟩]⟩
  simpa [hK_eq] using bierFacetCount_insertMinimalNonFace_sub hn hK₀ hBne hBmin hBK₀ hBu

private noncomputable def facesFinset {n : ℕ} (K : PreAbstractSimplicialComplex (Fin n)) :
    Finset (Finset (Fin n)) :=
  @Finset.filter (Finset (Fin n)) (· ∈ K) (Classical.decPred _) Finset.univ

private lemma mem_facesFinset_iff {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {S : Finset (Fin n)} : S ∈ facesFinset K ↔ S ∈ K := by
  simp [facesFinset]

private lemma facesFinset_sdiff_eq_empty_iff {n : ℕ}
    {K L : PreAbstractSimplicialComplex (Fin n)} :
    facesFinset K \ facesFinset L = ∅ ↔ K ≤ L := by
  rw [Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun h _ hS ↦ mem_facesFinset_iff.mp (h (mem_facesFinset_iff.mpr hS)),
    fun h _ hS ↦ mem_facesFinset_iff.mpr (h (mem_facesFinset_iff.mp hS))⟩

private lemma isProperComplex_skeletonComplex {n m : ℕ} (hn : 1 ≤ n) (hmn : m < n) :
    IsProperComplex (skeletonComplex n m) :=
  isProperComplex_iff.mpr ⟨hn, fun h ↦ by
    have := (mem_skeletonComplex_iff.mp h).2
    rw [Finset.card_univ, Fintype.card_fin] at this; omega⟩

private lemma exists_sandwiched_eq_or_lt_bierFacetCount {n m' m : ℕ} (hn : 2 ≤ n)
    (hm'm : m' ≤ m) (hmn : m < n) (h2m' : 2 * m' < n) (hn2m : n ≤ 2 * m + 1) :
    ∀ d : ℕ, ∀ K : PreAbstractSimplicialComplex (Fin n), IsProperComplex K →
      (facesFinset K \ facesFinset (skeletonComplex n m)).card +
        (facesFinset (skeletonComplex n m') \ facesFinset K).card = d →
      ∃ K' : PreAbstractSimplicialComplex (Fin n),
        skeletonComplex n m' ≤ K' ∧ K' ≤ skeletonComplex n m ∧
        (skeletonComplex n m' ≤ K ∧ K ≤ skeletonComplex n m →
          K' = K ∧ bierFacetCount K = bierFacetCount K') ∧
        (¬ (skeletonComplex n m' ≤ K ∧ K ≤ skeletonComplex n m) →
          bierFacetCount K < bierFacetCount K') := by
  let lower := skeletonComplex n m'
  let upper := skeletonComplex n m
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K hK hd
    by_cases h0 : d = 0
    · rw [h0, Nat.add_eq_zero_iff, Finset.card_eq_zero, Finset.card_eq_zero,
        facesFinset_sdiff_eq_empty_iff, facesFinset_sdiff_eq_empty_iff] at hd
      exact ⟨K, hd.2, hd.1, fun _ ↦ ⟨rfl, rfl⟩, fun h ↦ absurd ⟨hd.2, hd.1⟩ h⟩
    · have hnotbal : ¬ (lower ≤ K ∧ K ≤ upper) := fun ⟨h1, h2⟩ ↦ h0 <| by
        rw [← hd, facesFinset_sdiff_eq_empty_iff.mpr h2, facesFinset_sdiff_eq_empty_iff.mpr h1,
          Finset.card_empty]
      let A := facesFinset K \ facesFinset upper
      by_cases hA : A.Nonempty
      · obtain ⟨B, hBA, hBmax⟩ := Finset.exists_max_image A Finset.card hA
        obtain ⟨hBKf, hBUf⟩ := Finset.mem_sdiff.mp hBA
        have hBK : B ∈ K := mem_facesFinset_iff.mp hBKf
        have hBne : B.Nonempty := (K.isRelLowerSet_faces hBK).1
        have hBgt : m < B.card := Nat.lt_of_not_ge fun hle ↦
          hBUf (mem_facesFinset_iff.mpr (mem_skeletonComplex_iff.mpr ⟨hBne, hle⟩))
        have hmaxK : ∀ C ∈ K, B ⊆ C → C = B := fun C hCK hBC ↦ by
          have hCgt : m < C.card := lt_of_lt_of_le hBgt (Finset.card_le_card hBC)
          have hCA : C ∈ A := Finset.mem_sdiff.mpr ⟨mem_facesFinset_iff.mpr hCK, fun h ↦ by
            have := (mem_skeletonComplex_iff.mp (mem_facesFinset_iff.mp h)).2; omega⟩
          exact (Finset.eq_of_subset_of_card_le hBC (hBmax C hCA)).symm
        let K₀ := eraseMaxFace K B hmaxK
        have hK₀ : IsProperComplex K₀ := isProperComplex_iff.mpr ⟨(isProperComplex_iff.mp hK).1,
          fun h ↦ (isProperComplex_iff.mp hK).2 (mem_eraseMaxFace_iff.mp h).1⟩
        have hfaces₀ : facesFinset K₀ = (facesFinset K).erase B := by
          ext S; simp [mem_facesFinset_iff, K₀, mem_eraseMaxFace_iff, and_comm]
        have hd₀ : (facesFinset K₀ \ facesFinset upper).card +
            (facesFinset lower \ facesFinset K₀).card < d := by
          have h1 : (facesFinset K₀ \ facesFinset upper).card = A.card - 1 := by
            rw [hfaces₀, Finset.erase_sdiff_comm, Finset.card_erase_of_mem hBA]
          have h2 : facesFinset lower \ facesFinset K₀ = facesFinset lower \ facesFinset K := by
            ext S; simp only [Finset.mem_sdiff, hfaces₀, Finset.mem_erase, not_and]
            exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha, fun hc ↦ hb (fun heq ↦ by
              have := (mem_skeletonComplex_iff.mp (mem_facesFinset_iff.mp ha)).2
              rw [heq] at this; omega) hc⟩, fun ⟨ha, hb⟩ ↦ ⟨ha, fun _ hc ↦ hb hc⟩⟩
          have hpos : 0 < A.card := Finset.card_pos.mpr hA
          change _ + _ < d; rw [h1, h2]; dsimp only [A, lower, upper] at *; omega
        obtain ⟨K', hK'1, hK'2, heq', hlt'⟩ := ih _ hd₀ K₀ hK₀ rfl
        have hsub := bierFacetCount_eraseMaxFace_sub hn hK hBK hmaxK
        have hCcard : (Bᶜ : Finset (Fin n)).card < B.card := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        have hlt_fc : bierFacetCount K < bierFacetCount K₀ := by dsimp only [K₀]; omega
        refine ⟨K', hK'1, hK'2, fun h ↦ absurd h hnotbal, fun _ ↦ ?_⟩
        by_cases hbal₀ : lower ≤ K₀ ∧ K₀ ≤ upper
        exacts [hlt_fc.trans_eq (heq' hbal₀).2, hlt_fc.trans (hlt' hbal₀)]
      · have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        have hKupp : K ≤ upper := facesFinset_sdiff_eq_empty_iff.mp hA_empty
        let D := facesFinset lower \ facesFinset K
        have hD : D.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hD0 ↦ h0 (by
          dsimp only [A, D, lower, upper] at hA_empty hD0 hd
          rw [← hd, hA_empty, hD0, Finset.card_empty])
        obtain ⟨B, hBD, hBmin⟩ := Finset.exists_min_image D Finset.card hD
        obtain ⟨hBLf, hBKf⟩ := Finset.mem_sdiff.mp hBD
        obtain ⟨hBne, hBle⟩ := mem_skeletonComplex_iff.mp (mem_facesFinset_iff.mp hBLf)
        have hBK : B ∉ K := fun h ↦ hBKf (mem_facesFinset_iff.mpr h)
        have hBmin_K : ∀ i ∈ B, ((B.erase i : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal := by
          intro i hi; rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
          rcases (B.erase i).eq_empty_or_nonempty with h0' | hne'
          · exact Or.inl h0'
          · refine Or.inr (by_contra fun heK ↦ ?_)
            have hlt_c : (B.erase i).card < B.card := Finset.card_erase_lt_of_mem hi
            have heL : B.erase i ∈ facesFinset lower := mem_facesFinset_iff.mpr
              (mem_skeletonComplex_iff.mpr ⟨hne', le_trans hlt_c.le hBle⟩)
            have := hBmin (B.erase i) (Finset.mem_sdiff.mpr
              ⟨heL, fun h ↦ heK (mem_facesFinset_iff.mp h)⟩)
            omega
        have hBu : B ≠ Finset.univ := fun h ↦ by
          have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
        let K₁ := insertMinimalNonFace K B hBne hBmin_K
        have hK₁ := isProperComplex_insertMinimalNonFace hK hBne hBmin_K hBu
        have hfaces₁ : facesFinset K₁ = insert B (facesFinset K) := by
          ext S; simp [mem_facesFinset_iff, K₁, mem_insertMinimalNonFace_iff, or_comm]
        have hK₁upp : K₁ ≤ upper := fun S hS ↦ (mem_insertMinimalNonFace_iff.mp hS).elim
          (fun h ↦ hKupp h) fun h ↦ h ▸ mem_skeletonComplex_iff.mpr ⟨hBne, by omega⟩
        have hd₁ : (facesFinset K₁ \ facesFinset upper).card +
            (facesFinset lower \ facesFinset K₁).card < d := by
          have h1 : facesFinset K₁ \ facesFinset upper = ∅ :=
            facesFinset_sdiff_eq_empty_iff.mpr hK₁upp
          have h2 : (facesFinset lower \ facesFinset K₁).card = D.card - 1 := by
            rw [hfaces₁, Finset.sdiff_insert, Finset.card_erase_of_mem hBD]
          have hpos : 0 < D.card := Finset.card_pos.mpr hD
          change _ + _ < d; rw [h1, Finset.card_empty, zero_add, h2]
          have hA0 : (facesFinset K \ facesFinset upper).card = 0 := by
            change A.card = 0; rw [hA_empty, Finset.card_empty]
          dsimp only [D, lower, upper] at *; omega
        obtain ⟨K', hK'1, hK'2, heq', hlt'⟩ := ih _ hd₁ K₁ hK₁ rfl
        have hsub := bierFacetCount_insertMinimalNonFace_sub hn hK hBne hBmin_K hBK hBu
        have hCcard : B.card < (Bᶜ : Finset (Fin n)).card := by
          rw [Finset.card_compl, Fintype.card_fin]; omega
        have hlt_fc : bierFacetCount K < bierFacetCount K₁ := by dsimp only [K₁]; omega
        refine ⟨K', hK'1, hK'2, fun h ↦ absurd h hnotbal, fun _ ↦ ?_⟩
        by_cases hbal₁ : lower ≤ K₁ ∧ K₁ ≤ upper
        exacts [hlt_fc.trans_eq (heq' hbal₁).2, hlt_fc.trans (hlt' hbal₁)]

private lemma even_balanced_facetCount_eq {m : ℕ} (hm : 1 ≤ m) :
    ∀ d : ℕ, ∀ K : PreAbstractSimplicialComplex (Fin (2 * m)),
      skeletonComplex (2 * m) (m - 1) ≤ K → K ≤ skeletonComplex (2 * m) m →
      (facesFinset (skeletonComplex (2 * m) m) \ facesFinset K).card = d →
      bierFacetCount K = bierFacetCount (skeletonComplex (2 * m) m) := by
  let lower := skeletonComplex (2 * m) (m - 1)
  let upper := skeletonComplex (2 * m) m
  have hn : 2 ≤ 2 * m := by omega
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro K hlow hupp hd
    by_cases h0 : d = 0
    · rw [h0, Finset.card_eq_zero, facesFinset_sdiff_eq_empty_iff] at hd
      rw [le_antisymm hupp hd]
    · obtain ⟨B, hBD⟩ := Finset.card_pos.mp (by rw [hd]; omega :
        0 < (facesFinset upper \ facesFinset K).card)
      obtain ⟨hBUf, hBKf⟩ := Finset.mem_sdiff.mp hBD
      have hBU := mem_facesFinset_iff.mp hBUf
      obtain ⟨hBne, hBle⟩ := mem_skeletonComplex_iff.mp hBU
      have hBK : B ∉ K := fun h ↦ hBKf (mem_facesFinset_iff.mpr h)
      have hBcard : B.card = m := by
        have hnot : B ∉ lower := fun h ↦ hBK (hlow h)
        rw [mem_skeletonComplex_iff] at hnot; push Not at hnot
        have := hnot hBne; omega
      have hBu : B ≠ Finset.univ := fun h ↦ by
        have := congrArg Finset.card h; rw [Finset.card_univ, Fintype.card_fin] at this; omega
      have hBmin : ∀ i ∈ B, ((B.erase i : Finset (Fin (2 * m))) : Set (Fin (2 * m))) ∈
          K.faceIdeal := fun i hi ↦ by
        rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
        rcases (B.erase i).eq_empty_or_nonempty with h0' | hne'
        · exact Or.inl h0'
        · refine Or.inr (hlow (mem_skeletonComplex_iff.mpr ⟨hne', ?_⟩))
          rw [Finset.card_erase_of_mem hi, hBcard]
      let K' := insertMinimalNonFace K B hBne hBmin
      have hK : IsProperComplex K := isProperComplex_iff.mpr ⟨by omega, fun h ↦
        (isProperComplex_iff.mp
          (isProperComplex_skeletonComplex (by omega) (by omega : m < 2 * m))).2 (hupp h)⟩
      have hfaces' : facesFinset K' = insert B (facesFinset K) := by
        ext S; simp [mem_facesFinset_iff, K', mem_insertMinimalNonFace_iff, or_comm]
      have hd' : (facesFinset upper \ facesFinset K').card < d := by
        rw [hfaces', Finset.sdiff_insert, Finset.card_erase_of_mem hBD, hd]; omega
      have hsub := bierFacetCount_insertMinimalNonFace_sub hn hK hBne hBmin hBK hBu
      have hCc : (Bᶜ : Finset (Fin (2 * m))).card = B.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      have heq_fc : bierFacetCount K' = bierFacetCount K := by dsimp only [K']; omega
      rw [← heq_fc]
      exact ih _ hd' K' (fun S hS ↦ mem_insertMinimalNonFace_iff.mpr (Or.inl (hlow hS)))
        (fun S hS ↦ (mem_insertMinimalNonFace_iff.mp hS).elim (fun h1 ↦ hupp h1) (· ▸ hBU)) rfl

private lemma eq_skeletonComplex_one_zero {K : PreAbstractSimplicialComplex (Fin (2 * 0 + 1))}
    (hK : IsProperComplex K) : K = skeletonComplex (2 * 0 + 1) 0 := SetLike.ext fun S ↦ by
  constructor
  · intro hS
    have hSu : S = Finset.univ := Finset.eq_univ_iff_forall.mpr fun x ↦ by
      obtain ⟨y, hy⟩ := (K.isRelLowerSet_faces hS).1
      rwa [Fin.ext (by omega : x.1 = y.1)]
    exact False.elim ((isProperComplex_iff.mp hK).2 (hSu ▸ hS))
  · intro hS; obtain ⟨hSne, hSle⟩ := mem_skeletonComplex_iff.mp hS
    have := Finset.card_pos.mpr hSne; omega

/-- Maximal facet count in the odd case `n = 2 * m + 1` (`bier_fans-3.tex:365-369`, Eq. (14)). -/
theorem bierFacetCount_le_skeletonComplex_odd (m : ℕ)
    {K : PreAbstractSimplicialComplex (Fin (2 * m + 1))} (hK : IsProperComplex K) :
    bierFacetCount K ≤ bierFacetCount (skeletonComplex (2 * m + 1) m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [eq_skeletonComplex_one_zero hK]
  · obtain ⟨K', h1, h2, heq', hlt'⟩ := exists_sandwiched_eq_or_lt_bierFacetCount (by omega)
      (le_refl m) (by omega : m < 2 * m + 1) (by omega) (by omega) _ K hK rfl
    have hK' : K' = skeletonComplex (2 * m + 1) m := le_antisymm h2 h1
    rw [hK'] at heq' hlt'
    by_cases hKeq : K = skeletonComplex (2 * m + 1) m
    · exact (heq' ⟨hKeq.ge, hKeq.le⟩).2.le
    · exact (hlt' fun ⟨ha, hb⟩ ↦ hKeq (le_antisymm hb ha)).le

/-- Uniqueness of the odd-dimension maximizer `skeletonComplex (2 * m + 1) m`
(`bier_fans-3.tex:365-369`, Eq. (14)). -/
theorem bierFacetCount_eq_skeletonComplex_odd_iff (m : ℕ)
    {K : PreAbstractSimplicialComplex (Fin (2 * m + 1))} (hK : IsProperComplex K) :
    bierFacetCount K = bierFacetCount (skeletonComplex (2 * m + 1) m) ↔
      K = skeletonComplex (2 * m + 1) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [eq_skeletonComplex_one_zero hK]
  · obtain ⟨K', h1, h2, _, hlt'⟩ := exists_sandwiched_eq_or_lt_bierFacetCount (by omega)
      (le_refl m) (by omega : m < 2 * m + 1) (by omega) (by omega) _ K hK rfl
    have hK' : K' = skeletonComplex (2 * m + 1) m := le_antisymm h2 h1
    rw [hK'] at hlt'
    exact ⟨fun heq ↦ by_contra fun hne ↦ (hlt' fun ⟨ha, hb⟩ ↦ hne (le_antisymm hb ha)).ne heq,
      fun heq ↦ by rw [heq]⟩

/-- Maximal starshaped body volume in odd dimension `n = 2 * m + 1` (`1 ≤ m`). -/
theorem volumeReal_starBody_le_of_odd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m + 1) → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin (2 * m + 1))} (hK : IsProperComplex K) :
    volume.real (starBody b K) ≤ volume.real (starBody b (skeletonComplex (2 * m + 1) m)) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hT := isProperComplex_skeletonComplex (by omega) (by omega : m < 2 * m + 1)
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK,
    volumeReal_starBody_eq_mul_bierFacetCount hn hb hT]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bierFacetCount_le_skeletonComplex_odd m hK))
    (simplexBaseVol_pos (by omega) hb).le

theorem volumeReal_starBody_eq_of_odd_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m + 1) → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin (2 * m + 1))} (hK : IsProperComplex K) :
    volume.real (starBody b K) = volume.real (starBody b (skeletonComplex (2 * m + 1) m)) ↔
      K = skeletonComplex (2 * m + 1) m := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hT := isProperComplex_skeletonComplex (by omega) (by omega : m < 2 * m + 1)
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK,
    volumeReal_starBody_eq_mul_bierFacetCount hn hb hT,
    mul_right_inj' (simplexBaseVol_pos (by omega) hb).ne', Nat.cast_inj,
    bierFacetCount_eq_skeletonComplex_odd_iff m hK]

/-- Maximal facet count in the even case `n = 2 * m` (`1 ≤ m`, `bier_fans-3.tex:370-374`,
Eq. (15)). -/
theorem bierFacetCount_le_skeletonComplex_even {m : ℕ} (hm : 1 ≤ m)
    {K : PreAbstractSimplicialComplex (Fin (2 * m))} (hK : IsProperComplex K) :
    bierFacetCount K ≤ bierFacetCount (skeletonComplex (2 * m) m) := by
  obtain ⟨K', h1, h2, heq', hlt'⟩ := exists_sandwiched_eq_or_lt_bierFacetCount (by omega)
    (Nat.sub_le m 1) (by omega : m < 2 * m) (by omega) (by omega) _ K hK rfl
  have hK' : bierFacetCount K' = bierFacetCount (skeletonComplex (2 * m) m) :=
    even_balanced_facetCount_eq hm _ K' h1 h2 rfl
  rw [← hK']
  by_cases hbal : skeletonComplex (2 * m) (m - 1) ≤ K ∧ K ≤ skeletonComplex (2 * m) m
  · exact (heq' hbal).2.le
  · exact (hlt' hbal).le

/-- Characterization of even-dimension maximizers: balanced complexes
(`bier_fans-3.tex:370-374`, Eq. (15)). -/
theorem bierFacetCount_eq_skeletonComplex_even_iff {m : ℕ} (hm : 1 ≤ m)
    {K : PreAbstractSimplicialComplex (Fin (2 * m))} (hK : IsProperComplex K) :
    bierFacetCount K = bierFacetCount (skeletonComplex (2 * m) m) ↔
      skeletonComplex (2 * m) (m - 1) ≤ K ∧ K ≤ skeletonComplex (2 * m) m := by
  obtain ⟨K', h1, h2, _, hlt'⟩ := exists_sandwiched_eq_or_lt_bierFacetCount (by omega)
    (Nat.sub_le m 1) (by omega : m < 2 * m) (by omega) (by omega) _ K hK rfl
  have hK' : bierFacetCount K' = bierFacetCount (skeletonComplex (2 * m) m) :=
    even_balanced_facetCount_eq hm _ K' h1 h2 rfl
  exact ⟨fun heq ↦ by_contra fun hnot ↦ (hlt' hnot).ne (heq.trans hK'.symm),
    fun ⟨hlow, hupp⟩ ↦ even_balanced_facetCount_eq hm _ K hlow hupp rfl⟩

/-- Maximal starshaped body volume in even dimension `n = 2 * m` (`1 ≤ m`). -/
theorem volumeReal_starBody_le_of_even {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m) → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin (2 * m))} (hK : IsProperComplex K) :
    volume.real (starBody b K) ≤ volume.real (starBody b (skeletonComplex (2 * m) m)) := by
  have hn : 2 ≤ 2 * m := by omega
  have hT := isProperComplex_skeletonComplex (by omega) (by omega : m < 2 * m)
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK,
    volumeReal_starBody_eq_mul_bierFacetCount hn hb hT]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (bierFacetCount_le_skeletonComplex_even hm hK))
    (simplexBaseVol_pos (by omega) hb).le

theorem volumeReal_starBody_eq_of_even_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m) → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin (2 * m))} (hK : IsProperComplex K) :
    volume.real (starBody b K) = volume.real (starBody b (skeletonComplex (2 * m) m)) ↔
      skeletonComplex (2 * m) (m - 1) ≤ K ∧ K ≤ skeletonComplex (2 * m) m := by
  have hn : 2 ≤ 2 * m := by omega
  have hT := isProperComplex_skeletonComplex (by omega) (by omega : m < 2 * m)
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK,
    volumeReal_starBody_eq_mul_bierFacetCount hn hb hT,
    mul_right_inj' (simplexBaseVol_pos (by omega) hb).ne', Nat.cast_inj,
    bierFacetCount_eq_skeletonComplex_even_iff hm hK]

private def prefixSet {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k).image π

private lemma prefixSet_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : prefixSet π 0 = ∅ := by
  simp [prefixSet]

private lemma prefixSet_univ {n : ℕ} (π : Equiv.Perm (Fin n)) : prefixSet π n = Finset.univ := by
  ext i; simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨π.symm i, (π.symm i).isLt, by simp⟩⟩

private lemma prefixSet_succ {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    prefixSet π (k + 1) = insert (π ⟨k, hk⟩) (prefixSet π k) := by
  ext i; simp only [prefixSet, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    exacts [Or.inr ⟨j, hj', rfl⟩, Or.inl (congrArg π (Fin.ext hj'))]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    exacts [⟨⟨k, hk⟩, Nat.lt_succ_self k, rfl⟩, ⟨j, Nat.lt_succ_of_lt hj, rfl⟩]

private lemma prefixSet_card {n : ℕ} (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (prefixSet π k).card = k := by
  rw [prefixSet, Finset.card_image_of_injective _ π.injective]
  refine (Finset.card_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun m _ ↦ ⟨⟨m.1, lt_of_lt_of_le m.2 hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, Fin.ext rfl⟩)).trans (Fintype.card_fin k)

private lemma prefixSet_mono {n : ℕ} (π : Equiv.Perm (Fin n)) {a b : ℕ} (hab : a ≤ b) :
    prefixSet π a ⊆ prefixSet π b := fun _ hi ↦ by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hab⟩, rfl⟩

private lemma bFinset_notMem_and_le {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {i : Fin n} {S : Finset (Fin n)} (hS : S ∈ bFinset K i) : i ∉ S ∧ S.card ≤ n - 1 := by
  obtain ⟨hp1, hp2⟩ := mem_bFinset_iff.mp hS
  have hnot : i ∉ S := fun h ↦ hp2 (by rwa [Finset.insert_eq_of_mem h])
  have hle := Finset.card_le_univ (insert i S)
  rw [Finset.card_insert_of_notMem hnot, Fintype.card_fin] at hle
  exact ⟨hnot, by omega⟩

private lemma lym_perm_partition {n : ℕ} (hn : 1 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    n ! = ∑ p ∈ Finset.univ.sigma (bFinset K), p.2.card ! * (n - 1 - p.2.card)! := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu_ideal : ((Finset.univ : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal := by
    rw [PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff]
    rintro (h0 | h); exacts [Finset.univ_nonempty.ne_empty h0, (isProperComplex_iff.mp hK).2 h]
  let P (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
    ((prefixSet π (k + 1) : Finset (Fin n)) : Set (Fin n)) ∉ K.faceIdeal
  have hP_ex : ∀ π : Equiv.Perm (Fin n), ∃ k, P π k := fun π ↦
    ⟨n - 1, by dsimp only [P]; rw [Nat.sub_add_cancel hn, prefixSet_univ]; exact hu_ideal⟩
  let cutIdx (π : Equiv.Perm (Fin n)) : ℕ := Nat.find (hP_ex π)
  have hcut_lt : ∀ π : Equiv.Perm (Fin n), cutIdx π < n := fun π ↦
    lt_of_le_of_lt (Nat.find_min' (hP_ex π) (by
      dsimp only [P]; rw [Nat.sub_add_cancel hn, prefixSet_univ]; exact hu_ideal))
      (Nat.sub_lt hn zero_lt_one)
  have hcut_in : ∀ π : Equiv.Perm (Fin n),
      ((prefixSet π (cutIdx π) : Finset (Fin n)) : Set (Fin n)) ∈ K.faceIdeal := fun π ↦ by
    rcases Nat.eq_zero_or_pos (cutIdx π) with h0 | hpos
    · rw [h0, prefixSet_zero]; simp
    · have := Nat.find_min (hP_ex π) (Nat.sub_lt hpos Nat.zero_lt_one)
      dsimp only [P] at this; rwa [Nat.sub_add_cancel hpos, not_not] at this
  have hcut_not : ∀ π : Equiv.Perm (Fin n),
      ((insert (π ⟨cutIdx π, hcut_lt π⟩) (prefixSet π (cutIdx π)) : Finset (Fin n)) :
        Set (Fin n)) ∉ K.faceIdeal := fun π ↦ by
    rw [← prefixSet_succ π (hcut_lt π)]; exact Nat.find_spec (hP_ex π)
  let F := Finset.univ.sigma (bFinset K)
  let toSig (π : Equiv.Perm (Fin n)) : F :=
    ⟨⟨π ⟨cutIdx π, hcut_lt π⟩, prefixSet π (cutIdx π)⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, mem_bFinset_iff.mpr ⟨hcut_in π, hcut_not π⟩⟩⟩
  let fib (p : F) := {π : Equiv.Perm (Fin n) // toSig π = p}
  let Fiber (p : F) := (Fin p.1.2.card ≃ p.1.2) ×
    (Fin (n - 1 - p.1.2.card) ≃ ((insert p.1.1 p.1.2)ᶜ : Finset (Fin n)))
  have fib_equiv : ∀ p : F, fib p ≃ Fiber p := fun ⟨⟨i, S⟩, hp⟩ ↦ by
    dsimp only [fib, Fiber]
    have hSb := (Finset.mem_sigma.mp hp).2
    change S ∈ bFinset K i at hSb
    obtain ⟨hp1, hp2⟩ := mem_bFinset_iff.mp hSb
    obtain ⟨hnot, hS_le⟩ := bFinset_notMem_and_le hSb
    have hSn : S.card < n := by omega
    have hCcard : Fintype.card ((insert i S)ᶜ : Finset (Fin n)) = n - 1 - S.card := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        Finset.card_insert_of_notMem hnot]; omega
    have hchar : ∀ π : Equiv.Perm (Fin n),
        toSig π = ⟨⟨i, S⟩, hp⟩ ↔ π ⟨S.card, hSn⟩ = i ∧ prefixSet π S.card = S := fun π ↦ by
      constructor
      · intro h
        have h1 : π ⟨cutIdx π, hcut_lt π⟩ = i := congrArg (fun x : F ↦ x.1.1) h
        have h2 : prefixSet π (cutIdx π) = S := congrArg (fun x : F ↦ x.1.2) h
        have hcut : cutIdx π = S.card := by rw [← h2, prefixSet_card π (hcut_lt π).le]
        exact ⟨by rwa [← show (⟨cutIdx π, hcut_lt π⟩ : Fin n) = ⟨S.card, hSn⟩ from Fin.ext hcut],
          by rwa [← hcut]⟩
      · rintro ⟨hpi, hpre⟩
        have hcut : cutIdx π = S.card := le_antisymm
          (Nat.find_le (by dsimp only [P]; rw [prefixSet_succ π hSn, hpre, hpi]; exact hp2))
          ((Nat.le_find_iff (hP_ex π) S.card).mpr fun k hk hPk ↦ hPk
            (K.faceIdeal.lower (Finset.coe_subset.mpr ((prefixSet_mono π hk).trans hpre.subset))
              hp1))
        refine Subtype.ext (Sigma.ext ?_ (heq_of_eq (by dsimp only [toSig]; rw [hcut, hpre])))
        dsimp only [toSig]
        rwa [show (⟨cutIdx π, hcut_lt π⟩ : Fin n) = ⟨S.card, hSn⟩ from Fin.ext hcut]
    let mkFun (eL : Fin S.card ≃ S)
        (eR : Fin (n - 1 - S.card) ≃ ((insert i S)ᶜ : Finset (Fin n))) (j : Fin n) : Fin n :=
      if h1 : (j : ℕ) < S.card then (eL ⟨j, h1⟩).1
      else if _ : (j : ℕ) = S.card then i else (eR ⟨j - (S.card + 1), by omega⟩).1
    have hmkPerm_bij : ∀ eL eR, Function.Bijective (mkFun eL eR) := fun eL eR ↦ by
      have hEi : ∀ x, (eL x).1 ≠ i := fun x h ↦ hnot (h ▸ (eL x).2)
      have hER : ∀ x y, (eL x).1 ≠ (eR y).1 := fun x y h ↦
        Finset.mem_compl.mp (eR y).2 (h ▸ Finset.mem_insert_of_mem (eL x).2)
      have hiR : ∀ y, i ≠ (eR y).1 := fun y h ↦
        Finset.mem_compl.mp (eR y).2 (h ▸ Finset.mem_insert_self i S)
      refine Finite.injective_iff_bijective.mp fun a b hab ↦ ?_
      dsimp only [mkFun] at hab
      split_ifs at hab with ha1 hb1 hb2 ha2 hb3
      · exact Fin.ext (Fin.mk.inj (eL.injective (Subtype.ext hab)))
      · exact absurd hab (hEi _)
      · exact absurd hab (hER _ _)
      · exact absurd hab.symm (hEi _)
      · exact Fin.ext (by omega)
      · exact absurd hab (hiR _)
      · exact absurd hab.symm (hER _ _)
      · exact absurd hab.symm (hiR _)
      · have := Fin.mk.inj (eR.injective (Subtype.ext hab)); exact Fin.ext (by omega)
    let mkPerm (eL : Fin S.card ≃ S)
        (eR : Fin (n - 1 - S.card) ≃ ((insert i S)ᶜ : Finset (Fin n))) : Equiv.Perm (Fin n) :=
      Equiv.ofBijective (mkFun eL eR) (hmkPerm_bij eL eR)
    refine
      { toFun := fun ⟨π, hπ⟩ ↦ ?_
        invFun := fun ⟨eL, eR⟩ ↦ ?_
        left_inv := fun ⟨π, hπ⟩ ↦ ?_
        right_inv := fun ⟨eL, eR⟩ ↦ ?_ }
    · have ⟨hpi, hpre⟩ := (hchar π).mp hπ
      refine ⟨Equiv.ofBijective (fun m : Fin S.card ↦ ⟨π ⟨m.1, lt_trans m.2 hSn⟩, ?_⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ Fin.ext <|
            Fin.mk.inj (π.injective (Subtype.mk.inj hab)), by simp⟩),
        Equiv.ofBijective (fun m : Fin (n - 1 - S.card) ↦
            ⟨π ⟨S.card + 1 + m.1, by omega⟩, ?_⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ Fin.ext <| by
            have := Fin.mk.inj (π.injective (Subtype.mk.inj hab)); omega, by
              rw [Fintype.card_fin, hCcard]⟩)⟩
      · exact hpre.subset (Finset.mem_image.mpr ⟨⟨m.1, lt_trans m.2 hSn⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩, rfl⟩)
      · rw [Finset.mem_compl, Finset.mem_insert]
        rintro (heq | hmem)
        · have := Fin.mk.inj (π.injective (heq.trans hpi.symm)); omega
        · obtain ⟨j, hj, hj_eq⟩ := Finset.mem_image.mp (hpre.symm.subset hmem)
          have := Fin.mk.inj (π.injective hj_eq)
          have hjlt := (Finset.mem_filter.mp hj).2; omega
    · refine ⟨mkPerm eL eR, (hchar (mkPerm eL eR)).mpr ⟨?_, ?_⟩⟩
      · change mkFun eL eR ⟨S.card, hSn⟩ = i
        dsimp only [mkFun]; rw [dite_eq_right (Nat.lt_irrefl _), dite_eq_left rfl]
      · ext s; simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩
          change mkFun eL eR j ∈ S
          dsimp only [mkFun]; rw [dite_eq_left hj]; exact (eL ⟨j, hj⟩).2
        · intro hs; obtain ⟨m, hm⟩ := eL.surjective ⟨s, hs⟩
          refine ⟨⟨m.1, lt_trans m.2 hSn⟩, m.2, ?_⟩
          change mkFun eL eR ⟨m.1, lt_trans m.2 hSn⟩ = s
          dsimp only [mkFun]; rw [dite_eq_left m.2]; exact congrArg Subtype.val hm
    · refine Subtype.ext (Equiv.ext fun j ↦ ?_)
      have ⟨hpi, _⟩ := (hchar π).mp hπ
      change mkFun _ _ j = π j
      dsimp only [mkFun]
      by_cases h1 : (j : ℕ) < S.card
      · rw [dite_eq_left h1]; exact congrArg π (Fin.ext rfl)
      · rw [dite_eq_right h1]
        by_cases h2 : (j : ℕ) = S.card
        · rw [dite_eq_left h2]; exact hpi.symm.trans (congrArg π (Fin.ext h2.symm))
        · rw [dite_eq_right h2]; exact congrArg π (Fin.ext (by simp only; omega))
    · refine Prod.ext (Equiv.ext fun m ↦ Subtype.ext ?_) (Equiv.ext fun m ↦ Subtype.ext ?_)
      · change mkFun eL eR ⟨m.1, lt_trans m.2 hSn⟩ = (eL m).1
        dsimp only [mkFun]; rw [dite_eq_left m.2]
      · change mkFun eL eR ⟨S.card + 1 + m.1, _⟩ = (eR m).1
        dsimp only [mkFun]
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg (fun k ↦ (eR k).1) (Fin.ext (by simp))
  have hcard_fib : ∀ p : F, Fintype.card (fib p) = p.1.2.card ! * (n - 1 - p.1.2.card)! := by
    intro p; rw [Fintype.card_congr (fib_equiv p), Fintype.card_prod]
    rcases p with ⟨⟨i, S⟩, hp⟩
    have hSb := (Finset.mem_sigma.mp hp).2
    change S ∈ bFinset K i at hSb
    obtain ⟨hnot, _⟩ := bFinset_notMem_and_le hSb
    have hCcard : Fintype.card ((insert i S)ᶜ : Finset (Fin n)) = n - 1 - S.card := by
      rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
        Finset.card_insert_of_notMem hnot]; omega
    dsimp only [Fiber]
    rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq (Fintype.card_coe S))),
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivFinOfCardEq hCcard)),
      Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  let e_split : Equiv.Perm (Fin n) ≃ Σ p : F, fib p :=
    { toFun := fun π ↦ ⟨toSig π, π, rfl⟩, invFun := fun x ↦ x.2.1,
      left_inv := fun _ ↦ rfl, right_inv := by rintro ⟨_, _, rfl⟩; rfl }
  calc n ! = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ = Fintype.card (Σ p : F, fib p) := Fintype.card_congr e_split
    _ = ∑ p : F, Fintype.card (fib p) := Fintype.card_sigma
    _ = ∑ p : F, p.1.2.card ! * (n - 1 - p.1.2.card)! := Finset.sum_congr rfl fun p _ ↦ hcard_fib p
    _ = ∑ p ∈ F, p.2.card ! * (n - 1 - p.2.card)! := by
      rw [Finset.sum_coe_sort F fun p ↦ p.2.card ! * (n - 1 - p.2.card)!]

private lemma factorial_mul_factorial_le {m k : ℕ} (hk : k ≤ m) :
    k ! * (m - k)! ≤ m ! :=
  calc k ! * (m - k)!
      ≤ m.choose k * (k ! * (m - k)!) := Nat.le_mul_of_pos_left _ (Nat.choose_pos hk)
    _ = m ! := by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]

private lemma factorial_mul_factorial_eq_iff {m k : ℕ} (hm : 2 ≤ m) (hk : k ≤ m) :
    k ! * (m - k)! = m ! ↔ k = 0 ∨ k = m := by
  constructor
  · intro heq; by_contra hnot
    have hk1 : 1 ≤ k := by omega
    have hk2 : k ≤ m - 1 := by omega
    have hc : 2 ≤ m.choose k := by
      rw [show m = (m - 1) + 1 by omega, show k = (k - 1) + 1 by omega, Nat.choose_succ_succ]
      have h1 := Nat.choose_pos (by omega : k - 1 ≤ m - 1)
      have h2 := Nat.choose_pos (by omega : (k - 1).succ ≤ m - 1)
      omega
    have hmul : m.choose k * (k ! * (m - k)!) = m ! := by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]
    have : 2 * (k ! * (m - k)!) ≤ m.choose k * (k ! * (m - k)!) := Nat.mul_le_mul_right _ hc
    rw [hmul, heq] at this
    have hpos : 0 < k ! * (m - k)! := Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k))
    omega
  · rintro (rfl | rfl) <;> simp

/-- Lower bound on Bier sphere facet count (`bier_fans-3.tex:375`): `n ≤ f_{n-1}(Bier(K))`
for any proper complex `K` on `Fin n` (`2 ≤ n`). -/
theorem n_le_bierFacetCount {n : ℕ} (hn : 2 ≤ n) {K : PreAbstractSimplicialComplex (Fin n)}
    (hK : IsProperComplex K) :
    n ≤ bierFacetCount K := by
  have hpart := lym_perm_partition (by omega : 1 ≤ n) hK
  have hle_sum : n ! ≤ ∑ _p ∈ Finset.univ.sigma (bFinset K), (n - 1)! := by
    rw [hpart]; refine Finset.sum_le_sum fun p hp ↦ ?_
    exact factorial_mul_factorial_le (bFinset_notMem_and_le (Finset.mem_sigma.mp hp).2).2
  rw [Finset.sum_const, smul_eq_mul, Finset.card_sigma,
    show ∑ i : Fin n, (bFinset K i).card = bierFacetCount K by
      rw [bierFacetCount_eq_sum_boundaryCount hn hK]
      exact Finset.sum_congr rfl fun i _ ↦ (boundaryCount_eq_card_bFinset K i).symm,
    ← Nat.mul_factorial_pred (by omega : n ≠ 0)] at hle_sum
  exact Nat.le_of_mul_le_mul_right hle_sum (Nat.factorial_pos (n - 1))

private lemma bierFacetCount_bot {n : ℕ} (hn : 2 ≤ n) :
    bierFacetCount (⊥ : PreAbstractSimplicialComplex (Fin n)) = n := by
  have hK : IsProperComplex (⊥ : PreAbstractSimplicialComplex (Fin n)) :=
    isProperComplex_iff.mpr ⟨by omega, fun h ↦ h⟩
  rw [bierFacetCount_eq_sum_boundaryCount hn hK]
  have h1 : ∀ i : Fin n,
      boundaryCount (⊥ : PreAbstractSimplicialComplex (Fin n)) i = 1 := fun i ↦ by
    rw [boundaryCount_eq_card_bFinset]
    have heq : bFinset (⊥ : PreAbstractSimplicialComplex (Fin n)) i = {∅} := by
      ext S; simp only [mem_bFinset_iff, PreAbstractSimplicialComplex.faceIdeal_bot,
        LowerSet.mem_Iic_iff, Set.subset_empty_iff, Finset.coe_eq_empty,
        Finset.insert_nonempty i S |>.ne_empty, not_false_eq_true, and_true, Finset.mem_singleton]
    rw [heq, Finset.card_singleton]
  simp [h1]

private lemma bierFacetCount_simplexBoundary_univ {n : ℕ} (hn : 2 ≤ n) :
    bierFacetCount (PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin n))) =
      n := by
  let K := PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin n))
  have hK : IsProperComplex K := isProperComplex_iff.mpr ⟨by omega, by simp [K]⟩
  rw [bierFacetCount_eq_sum_boundaryCount hn hK]
  have h1 : ∀ i : Fin n, boundaryCount K i = 1 := fun i ↦ by
    rw [boundaryCount_eq_card_bFinset]
    have heq : bFinset K i = {Finset.univ.erase i} := by
      ext S; simp only [mem_bFinset_iff, Finset.mem_singleton, K]
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      rw [PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff,
        PreAbstractSimplicialComplex.mem_faceIdeal_simplexBoundary_univ_iff, not_not,
        ← Finset.coe_univ, ne_eq, Finset.coe_inj, Finset.coe_inj]
      refine ⟨fun ⟨hSu, hiS⟩ ↦ Finset.ext fun x ↦ ⟨fun hx ↦ Finset.mem_erase.mpr ⟨fun hx' ↦ ?_,
        Finset.mem_univ _⟩, fun hx ↦ ?_⟩, fun h ↦ h ▸ ⟨fun h' ↦ ?_, by simp⟩⟩
      · subst hx'; exact hSu (Finset.insert_eq_of_mem hx ▸ hiS)
      · have hx' : x ∈ insert i S := hiS ▸ Finset.mem_univ x
        exact (Finset.mem_insert.mp hx').resolve_left (Finset.mem_erase.mp hx).1
      · exact (Finset.mem_erase.mp (h' ▸ Finset.mem_univ i)).1 rfl
    rw [heq, Finset.card_singleton]
  simp [h1]

/-- Sharp characterization of minimal facet count for `3 ≤ n` (`bier_fans-3.tex:375`):
`f_{n-1}(Bier(K)) = n ↔ K = ⊥ ∨ K = ∂Δ_{[n]}`. -/
theorem bierFacetCount_eq_iff_of_three_le {n : ℕ} (hn : 3 ≤ n)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    bierFacetCount K = n ↔
      K = ⊥ ∨ K = PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
  constructor
  · intro heq
    have hpart := lym_perm_partition (by omega : 1 ≤ n) hK
    let F := Finset.univ.sigma (bFinset K)
    have hFcard : F.card = n := by
      rw [Finset.card_sigma, show ∑ i : Fin n, (bFinset K i).card = bierFacetCount K by
        rw [bierFacetCount_eq_sum_boundaryCount (by omega) hK]
        exact Finset.sum_congr rfl fun i _ ↦ (boundaryCount_eq_card_bFinset K i).symm, heq]
    have hsum_eq : ∑ p ∈ F, p.2.card ! * (n - 1 - p.2.card)! = ∑ _p ∈ F, (n - 1)! := by
      rw [← hpart, Finset.sum_const, smul_eq_mul, hFcard, Nat.mul_factorial_pred (by omega)]
    have h_each : ∀ p ∈ F, p.2.card ! * (n - 1 - p.2.card)! = (n - 1)! := fun p hp ↦ by
      by_contra hne
      have hle : ∀ q ∈ F, q.2.card ! * (n - 1 - q.2.card)! ≤ (n - 1)! := fun q hq ↦
        factorial_mul_factorial_le (bFinset_notMem_and_le (Finset.mem_sigma.mp hq).2).2
      exact (Finset.sum_lt_sum hle ⟨p, hp, lt_of_le_of_ne (hle p hp) hne⟩).ne hsum_eq
    have hcard_alt : ∀ (i : Fin n) (S : Finset (Fin n)), S ∈ bFinset K i →
        S.card = 0 ∨ S.card = n - 1 := fun i S hS ↦
      (factorial_mul_factorial_eq_iff (by omega) (bFinset_notMem_and_le hS).2).mp
        (h_each ⟨i, S⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ i, hS⟩))
    by_cases hbot : K = ⊥
    · exact Or.inl hbot
    · refine Or.inr (SetLike.ext fun T ↦ ⟨fun hT ↦
        PreAbstractSimplicialComplex.mem_simplexBoundary.mpr ⟨(K.isRelLowerSet_faces hT).1,
          Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ T, fun h ↦ (isProperComplex_iff.mp hK).2 (h ▸ hT)⟩⟩,
        fun hT ↦ ?_⟩)
      obtain ⟨hTne, hTsub⟩ := PreAbstractSimplicialComplex.mem_simplexBoundary.mp hT
      have hK_ne : ∃ A : Finset (Fin n), A ∈ K := by
        by_contra h0; push Not at h0
        exact hbot (SetLike.ext fun S ↦ ⟨fun hS ↦ False.elim (h0 S hS), False.elim⟩)
      obtain ⟨A, hAK⟩ := hK_ne
      obtain ⟨v₀, hv₀⟩ := (K.isRelLowerSet_faces hAK).1
      have hv₀K : ({v₀} : Finset (Fin n)) ∈ K :=
        (K.isRelLowerSet_faces hAK).2 (Finset.singleton_subset_iff.mpr hv₀)
          (Finset.singleton_nonempty v₀)
      have hstep : ∀ S : Finset (Fin n), S ∈ K → 1 ≤ S.card → S.card ≤ n - 2 →
          ∀ j ∉ S, insert j S ∈ K := fun S hSK hS1 hS2 j hjS ↦ by
        by_contra hnot
        have hSb : S ∈ bFinset K j := mem_bFinset_iff.mpr
          ⟨PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mpr (Or.inr hSK), fun hm ↦ by
            rcases PreAbstractSimplicialComplex.coe_mem_faceIdeal_iff.mp hm with h0 | hmem
            exacts [(Finset.insert_nonempty j S).ne_empty h0, hnot hmem]⟩
        rcases hcard_alt j S hSb with h0 | hn1 <;> omega
      have hsing : ∀ v : Fin n, ({v} : Finset (Fin n)) ∈ K := fun v ↦ by
        by_cases hvv : v = v₀
        · exact hvv ▸ hv₀K
        · have hins := hstep {v₀} hv₀K (by simp) (by simp; omega) v
            (by simp [hvv])
          exact (K.isRelLowerSet_faces hins).2
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {v₀}))
            (Finset.singleton_nonempty v)
      have hall_faces : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
          ∀ S : Finset (Fin n), S.card = k → S ∈ K := fun k ↦ by
        induction k with
        | zero => intro h1; omega
        | succ k ih =>
          intro _ hkn S hSc
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hSc; exact hsing v
          · obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
            have hTc : (S.erase v).card = k := by rw [Finset.card_erase_of_mem hvS, hSc]; omega
            have hins := hstep (S.erase v) (ih hkpos (by omega) (S.erase v) hTc)
              (by omega) (by omega) v (Finset.notMem_erase v S)
            rwa [Finset.insert_erase hvS] at hins
      have hTcard_le : T.card ≤ n - 1 := by
        have := Finset.card_lt_card hTsub; rw [Finset.card_univ, Fintype.card_fin] at this; omega
      exact hall_faces T.card (Finset.card_pos.mpr hTne) hTcard_le T rfl
  · rintro (rfl | rfl)
    exacts [bierFacetCount_bot (by omega), bierFacetCount_simplexBoundary_univ (by omega)]

/-- Counterexample showing the minimal-facet-count uniqueness claim in Proposition 5
(`bier_fans-3.tex:375`) fails at `n = 2`: `K = {{0}}` is proper with
`bierFacetCount K = 2`, yet `K ≠ ⊥` and `K ≠ ∂Δ_{[2]}`. -/
theorem exists_minimal_bierFacetCount_ne_two :
    ∃ (K : PreAbstractSimplicialComplex (Fin 2)) (_ : IsProperComplex K),
      bierFacetCount K = 2 ∧ K ≠ ⊥ ∧
        K ≠ PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
  let K : PreAbstractSimplicialComplex (Fin 2) :=
    { faces := {({0} : Finset (Fin 2))}
      isRelLowerSet_faces := fun {_} h ↦ ⟨by subst h; simp, fun {_} hsub hne ↦ by
        subst h; rwa [Finset.subset_singleton_iff, or_iff_right hne.ne_empty] at hsub⟩ }
  have hK : IsProperComplex K := isProperComplex_iff.mpr ⟨by decide, fun h ↦
    absurd (congrArg Finset.card (Set.mem_singleton_iff.mp h)) (by decide)⟩
  have hsk : skeletonComplex 2 1 =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 2)) :=
    SetLike.ext fun S ↦ by
      rw [mem_skeletonComplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary,
        Finset.ssubset_iff_subset_ne]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨Finset.subset_univ S, fun hu ↦ by
        have := congrArg Finset.card hu; rw [Finset.card_univ, Fintype.card_fin] at this; omega⟩,
        fun h ↦ by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr h)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega⟩
  have hfc : bierFacetCount K = 2 := le_antisymm (by
    have hle : bierFacetCount K ≤ bierFacetCount (skeletonComplex 2 1) :=
      bierFacetCount_le_skeletonComplex_even (m := 1) le_rfl hK
    rw [hsk, bierFacetCount_simplexBoundary_univ (by decide)] at hle; exact hle)
    (n_le_bierFacetCount (by decide) hK)
  have hbot : K ≠ ⊥ := fun h ↦ by
    have hm : ({0} : Finset (Fin 2)) ∈ K := rfl; rw [h] at hm; exact hm
  have hbd : K ≠ PreAbstractSimplicialComplex.simplexBoundary Finset.univ := fun h ↦ by
    have hm : ({1} : Finset (Fin 2)) ∈
        PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 2)) :=
      PreAbstractSimplicialComplex.mem_simplexBoundary.mpr
        ⟨Finset.singleton_nonempty 1, by decide⟩
    rw [← h] at hm; exact absurd (Set.mem_singleton_iff.mp hm) (by decide)
  exact ⟨K, hK, hfc, hbot, hbd⟩

/-- Minimal starshaped body volume (`bier_fans-3.tex:375`): `n * Vol₀(b) ≤ Vol(Star_b(K))`. -/
theorem volumeReal_starBody_ge_mul_simplexBaseVol {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 2 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    (n : ℝ) * simplexBaseVol b ≤ volume.real (starBody b K) := by
  rw [volumeReal_starBody_eq_mul_bierFacetCount hn hb hK, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (n_le_bierFacetCount hn hK))
    (simplexBaseVol_pos (by omega) hb).le

/-- Uniqueness of the minimal-volume complexes `⊥` and `∂Δ_{[n]}` for `3 ≤ n`
(`bier_fans-3.tex:375`). -/
theorem volumeReal_starBody_eq_mul_iff_of_three_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} (hn : 3 ≤ n) {b : Fin n → E} (hb : IsCircuit b)
    {K : PreAbstractSimplicialComplex (Fin n)} (hK : IsProperComplex K) :
    volume.real (starBody b K) = (n : ℝ) * simplexBaseVol b ↔
      K = ⊥ ∨ K = PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
  rw [volumeReal_starBody_eq_mul_bierFacetCount (by omega) hb hK, mul_comm,
    mul_left_inj' (simplexBaseVol_pos (by omega) hb).ne', Nat.cast_inj,
    bierFacetCount_eq_iff_of_three_le hn hK]

/-- Counterexample showing the minimal-volume uniqueness claim in Proposition 5
(`bier_fans-3.tex:375`) fails at `n = 2` for any circuit `b : Fin 2 → E`. -/
theorem exists_minimal_volumeReal_starBody_ne_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {b : Fin 2 → E} (hb : IsCircuit b) :
    ∃ (K : PreAbstractSimplicialComplex (Fin 2)) (_ : IsProperComplex K),
      volume.real (starBody b K) = (2 : ℝ) * simplexBaseVol b ∧ K ≠ ⊥ ∧
        K ≠ PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
  obtain ⟨K, hK, hfc, hbot, hbd⟩ := exists_minimal_bierFacetCount_ne_two
  refine ⟨K, hK, ?_, hbot, hbd⟩
  rw [volumeReal_starBody_eq_mul_bierFacetCount (by decide) hb hK, hfc, mul_comm]
  norm_num

end ExtremalVolumeAndFacetCount

end Papers.arxiv_2108_00618
