module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09295.DistributedGridTraceDefs

import Mathlib.Tactic

/-!
# Loop 3 Witness Trace Lemmas for Algorithm 2 Erratum (`SecRef{PA}`)

This module provides a finite `Fin 9` cubical-incidence and priority-queue trace engine for the
nine cells incident to `(1, 4)` in the `2 × 2` Algorithm 2 Loop 3 counterexample, and proves the
four patch-overlap memberships `loop3_mem_V10`, `loop3_notMem_V11`, `loop3_mem_L2`, and
`loop3_mem_U0` used in `Papers.arxiv-2111.09295.DistributedGridErrata`.

## Main declarations

- **Loop 3 patch-overlap membership witnesses**:
  `loop3_mem_V10`, `loop3_notMem_V11`, `loop3_mem_L2`, and `loop3_mem_U0`.

## Source correspondence

- Supports Algorithm 2 Loop 3 (`stubbornly.tex`, line 878)
  erratum proof in `Papers.arxiv-2111.09295.DistributedGridErrata`.

## Formalization Notes

- Supports the Loop 3 erratum witness proved in `Papers.arxiv-2111.09295.DistributedGridErrata`.
-/

public section

namespace Papers.arxiv_2111_09295

section Loop3FiniteTrace

/-- Enumeration of the nine cubical cells incident to `(1, 4)` in the Loop 3 witness. -/
private def l3Cell : Fin 9 → Subcube (ℕ ⊕ ℕ)
  | 0 => l3v14
  | 1 => l3eU
  | 2 => l3eL
  | 3 => l3eD
  | 4 => l3eR
  | 5 => l3Q1
  | 6 => l3Q01
  | 7 => l3Q2
  | 8 => l3Q00

/-- Dimension lookup table for the nine cells enumerated by `l3Cell`. -/
private def l3Dim : Fin 9 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | 4 => 1
  | _ => 2

/-- Covering relation `(σ ≤ τ ∧ τ.dim = σ.dim + 1)` on `Fin 9` for cells incident to `(1, 4)`. -/
private def l3CoverBool (i j : Fin 9) : Bool :=
  match i, j with
  | 0, 1 | 0, 2 | 0, 3 | 0, 4 => true
  | 1, 5 | 1, 6 => true
  | 2, 6 | 2, 8 => true
  | 3, 8 | 3, 7 => true
  | 4, 5 | 4, 7 => true
  | _, _ => false

/-- Combinatorial unpaired-face filter on `Fin 9`. -/
private def l3Unpaired (S U : Finset (Fin 9)) (j : Fin 9) : Finset (Fin 9) :=
  S.filter fun i ↦ decide (i ∉ U) && l3CoverBool i j

/-- Combinatorial ready-coface filter on `Fin 9`. -/
private def l3Ready (S U : Finset (Fin 9)) (i : Fin 9) : Finset (Fin 9) :=
  S.filter fun j ↦ decide (j ∉ U) && l3CoverBool i j && decide ((l3Unpaired S U j).card = 1)

/-- Strict linear rank ordering the positive-dimensional cells `1..8` by `cellSignature`. -/
private def l3Rank : Fin 9 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 6 => 3
  | 3 => 4
  | 8 => 5
  | 4 => 6
  | 7 => 7
  | 5 => 8

private def l3Head2 : Fin 9 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | 4 => 6
  | 5 => 8
  | 6 => 4
  | 7 => 7
  | 8 => 5

private def l3Tail2 : Fin 9 → List ℝ
  | 5 => [6, 1]
  | 6 => [2, 1]
  | 7 => [6, 5]
  | 8 => [3, 2]
  | _ => []

/-- Dimension identity `(l3Cell i).dim = l3Dim i`. -/
private theorem l3Cell_dim (i : Fin 9) : (l3Cell i).dim = l3Dim i := by
  fin_cases i <;>
    first
      | exact l3_dim_v14 | exact l3_dim_eU | exact l3_dim_eL | exact l3_dim_eD
      | exact l3_dim_eR | exact l3_dim_Q1 | exact l3_dim_Q01 | exact l3_dim_Q2
      | exact l3_dim_Q00

/-- Injectivity of the nine-cell enumeration `l3Cell`. -/
private theorem l3Cell_injective : Function.Injective l3Cell := by
  intro i j hij
  by_cases hdim : l3Dim i = l3Dim j
  · fin_cases i <;> fin_cases j <;> simp only [l3Dim] at hdim <;> try contradiction
    all_goals
      first
        | rfl
        | exact absurd hij l3_eU_ne_eL | exact absurd hij l3_eU_ne_eD
        | exact absurd hij l3_eU_ne_eR | exact absurd hij l3_eU_ne_eL.symm
        | exact absurd hij l3_eL_ne_eD | exact absurd hij l3_eL_ne_eR
        | exact absurd hij l3_eU_ne_eD.symm | exact absurd hij l3_eL_ne_eD.symm
        | exact absurd hij l3_eD_ne_eR | exact absurd hij l3_eU_ne_eR.symm
        | exact absurd hij l3_eL_ne_eR.symm | exact absurd hij l3_eD_ne_eR.symm
        | exact absurd hij l3_Q01_ne_Q1.symm | exact absurd hij l3_Q1_ne_Q2
        | exact absurd hij l3_Q00_ne_Q1.symm | exact absurd hij l3_Q01_ne_Q1
        | exact absurd hij l3_Q01_ne_Q2 | exact absurd hij l3_Q01_ne_Q00
        | exact absurd hij l3_Q1_ne_Q2.symm | exact absurd hij l3_Q01_ne_Q2.symm
        | exact absurd hij l3_Q00_ne_Q2.symm | exact absurd hij l3_Q00_ne_Q1
        | exact absurd hij l3_Q01_ne_Q00.symm | exact absurd hij l3_Q00_ne_Q2
  · exact absurd (by rw [← l3Cell_dim i, ← l3Cell_dim j, hij]) hdim

/-- Exact characterization of the codimension-`1` face relation on `l3Cell`. -/
private theorem l3CoverBool_iff (i j : Fin 9) :
    l3CoverBool i j = true ↔ l3Cell i ≤ l3Cell j ∧ (l3Cell j).dim = (l3Cell i).dim + 1 := by
  by_cases hd : l3Dim j = l3Dim i + 1
  · fin_cases i <;> fin_cases j <;> simp only [l3Dim] at hd <;> try contradiction
    all_goals dsimp only [l3Cell, l3CoverBool]
    all_goals
      first
        | exact ⟨fun _ ↦ ⟨l3_v14_le_eU, by rw [l3_dim_eU, l3_dim_v14]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_v14_le_eL, by rw [l3_dim_eL, l3_dim_v14]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_v14_le_eD, by rw [l3_dim_eD, l3_dim_v14]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_v14_le_eR, by rw [l3_dim_eR, l3_dim_v14]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eU_le_Q1, by rw [l3_dim_Q1, l3_dim_eU]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eU_le_Q01, by rw [l3_dim_Q01, l3_dim_eU]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eL_le_Q01, by rw [l3_dim_Q01, l3_dim_eL]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eL_le_Q00, by rw [l3_dim_Q00, l3_dim_eL]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eD_le_Q00, by rw [l3_dim_Q00, l3_dim_eD]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eD_le_Q2, by rw [l3_dim_Q2, l3_dim_eD]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eR_le_Q1, by rw [l3_dim_Q1, l3_dim_eR]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun _ ↦ ⟨l3_eR_le_Q2, by rw [l3_dim_Q2, l3_dim_eR]⟩, fun _ ↦ rfl⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eU_le_Q2 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eU_le_Q00 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eL_le_Q1 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eL_le_Q2 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eD_le_Q1 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eD_le_Q01 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eR_le_Q01 h)⟩
        | exact ⟨fun h ↦ by contradiction, fun ⟨h, _⟩ ↦ False.elim (l3_not_eR_le_Q00 h)⟩
  · constructor
    · intro h
      have hfalse : l3Dim j = l3Dim i + 1 := by revert i j h; decide
      exact (hd hfalse).elim
    · rintro ⟨_, hdim⟩
      rw [l3Cell_dim i, l3Cell_dim j] at hdim
      exact (hd hdim).elim

private theorem l3Cell_sig_eq (i : Fin 9) (hi : i ≠ 0) :
    cellSignature loop3CounterG (l3Cell i) = [100, (l3Head2 i : ℝ)] ++ l3Tail2 i := by
  fin_cases i
  · exact (hi rfl).elim
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_eU
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_eL
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_eD
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_eR
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_Q1
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_Q01
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_Q2
  · simpa [l3Cell, l3Head2, l3Tail2] using l3_sig_Q00

private theorem l3_lex_of_rank_lt {i j : Fin 9} (hi : i ≠ 0) (hj : j ≠ 0)
    (hlt : l3Rank i < l3Rank j) :
    List.Lex (· < ·) (cellSignature loop3CounterG (l3Cell i))
      (cellSignature loop3CounterG (l3Cell j)) := by
  by_cases hh : l3Head2 i < l3Head2 j
  · rw [l3Cell_sig_eq i hi, l3Cell_sig_eq j hj]
    exact List.Lex.cons (List.Lex.rel (by exact_mod_cast hh))
  · have h38 : i = 3 ∧ j = 8 := by revert i j hi hj hlt hh; decide
    rcases h38 with ⟨rfl, rfl⟩
    rw [l3Cell, l3Cell, l3_sig_eD, l3_sig_Q00]
    exact List.Lex.cons (List.Lex.cons List.Lex.nil)

private theorem erase_image_l3Cell [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S : Finset (Fin 9)) (i : Fin 9) :
    (S.image l3Cell).erase (l3Cell i) = (S.erase i).image l3Cell := by
  ext σ
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hne, k, hkS, rfl⟩
    exact ⟨k, ⟨fun hk ↦ hne (congrArg l3Cell hk), hkS⟩, rfl⟩
  · rintro ⟨k, ⟨hki, hkS⟩, rfl⟩
    exact ⟨fun h ↦ hki (l3Cell_injective h), k, hkS, rfl⟩

private theorem sdiff_image_l3Cell [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U : Finset (Fin 9)) :
    (S.image l3Cell) \ (U.image l3Cell) = (S \ U).image l3Cell := by
  ext σ
  simp only [Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, hiS, rfl⟩, hnot⟩
    exact ⟨i, ⟨hiS, fun hiU ↦ hnot ⟨i, hiU, rfl⟩⟩, rfl⟩
  · rintro ⟨i, ⟨hiS, hiU⟩, rfl⟩
    refine ⟨⟨i, hiS, rfl⟩, ?_⟩
    rintro ⟨j, hjU, hj⟩
    exact hiU (l3Cell_injective hj ▸ hjU)

private theorem unpairedFacesIn_image_l3Cell [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U : Finset (Fin 9)) (j : Fin 9) :
    unpairedFacesIn (S.image l3Cell) (U.image l3Cell) (l3Cell j) =
      (l3Unpaired S U j).image l3Cell := by
  ext σ
  simp only [mem_unpairedFacesIn, l3Unpaired, Finset.mem_image, Finset.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨⟨i, hiS, rfl⟩, hle, hdim, hnotU⟩
    exact ⟨i, hiS, fun hiU ↦ hnotU ⟨i, hiU, rfl⟩, (l3CoverBool_iff i j).mpr ⟨hle, hdim⟩, rfl⟩
  · rintro ⟨i, hiS, hiU, hcov, rfl⟩
    have ⟨hle, hdim⟩ := (l3CoverBool_iff i j).mp hcov
    refine ⟨⟨i, hiS, rfl⟩, hle, hdim, ?_⟩
    rintro ⟨k, hkU, hk⟩
    exact hiU (l3Cell_injective hk ▸ hkU)

private theorem readyCofacesIn_image_l3Cell [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U : Finset (Fin 9)) (i : Fin 9) :
    readyCofacesIn (S.image l3Cell) (U.image l3Cell) (l3Cell i) =
      (l3Ready S U i).image l3Cell := by
  ext τ
  simp only [mem_readyCofacesIn, l3Ready, Finset.mem_image, Finset.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨⟨j, hjS, rfl⟩, hle, hdim, hnotU, hcard⟩
    rw [unpairedFacesIn_image_l3Cell, Finset.card_image_of_injective _ l3Cell_injective] at hcard
    exact ⟨j, hjS, fun hjU ↦ hnotU ⟨j, hjU, rfl⟩, (l3CoverBool_iff i j).mpr ⟨hle, hdim⟩,
      hcard, rfl⟩
  · rintro ⟨j, hjS, hjU, hcov, hcard, rfl⟩
    have ⟨hle, hdim⟩ := (l3CoverBool_iff i j).mp hcov
    refine ⟨⟨j, hjS, rfl⟩, hle, hdim, ?_, ?_⟩
    · rintro ⟨k, hkU, hk⟩
      exact hjU (l3Cell_injective hk ▸ hkU)
    · rw [unpairedFacesIn_image_l3Cell, Finset.card_image_of_injective _ l3Cell_injective]
      exact hcard

private theorem minCellByG_image_l3Cell [DecidableEq (Subcube (ℕ ⊕ ℕ))] {P : Finset (Fin 9)}
    (hne : (P.image l3Cell).Nonempty) {i : Fin 9} (hi : i ∈ P) (hi0 : i ≠ 0)
    (h0P : (0 : Fin 9) ∉ P) (hlt : ∀ k ∈ P, k ≠ i → l3Rank i < l3Rank k) :
    minCellByG loop3CounterG (P.image l3Cell) hne = l3Cell i := by
  refine minCellByG_eq_of_lt loop3CounterG hne (Finset.mem_image_of_mem _ hi) fun b hb hne_b ↦ ?_
  rcases Finset.mem_image.mp hb with ⟨k, hkP, rfl⟩
  have hk0 : k ≠ 0 := fun hk ↦ h0P (hk ▸ hkP)
  have hki : k ≠ i := fun hk ↦ hne_b (congrArg l3Cell hk)
  exact l3_lex_of_rank_lt hi0 hk0 (hlt k hkP hki)

/-- Reduction of `l3pw ∈ processLowerStars (rectComplex a d e f) loop3CounterG` to the lower star
at `(1, 4)` whenever `[a, d] × [e, f] ⊆ [0, 6] × [0, 6]` contains `(1, 4)`. -/
private theorem l3pw_mem_processLowerStars_iff {a d e f : ℕ}
    (ha : a ≤ 1) (hd : 1 ≤ d) (he : e ≤ 4) (hf : 4 ≤ f) (hd6 : d ≤ 6) (hf6 : f ≤ 6) :
    l3pw ∈ processLowerStars (rectComplex a d e f) loop3CounterG ↔
      l3pw ∈ lowerStarPairs (rectComplex a d e f) loop3CounterG (rectVertex 1 4) := by
  have hface : l3pw.face ∈ lowerStar (rectComplex 0 6 0 6) loop3CounterG (rectVertex 1 4) := by
    rw [l3pw_face]
    exact (l3_lowerStar_iff (by omega) (by omega) (by omega) (by omega) l3eR).mpr
      (by right; right; right; right; left; exact ⟨by omega, rfl⟩)
  exact mem_processLowerStars_iff_lowerStarPairs_of_subcomplex
    (rectComplex_mono (Nat.zero_le a) hd6 (Nat.zero_le e) hf6)
    loop3CounterG_injOn
    (mem_vertexSet_rectComplex_iff.mpr ⟨1, 4, by omega, by omega, by omega, by omega, rfl⟩)
    hface

/-- Identification of `lowerStar (rectComplex a d e f) loop3CounterG (rectVertex 1 4)` with a
finite `Fin 9` image `S.image l3Cell`. -/
private theorem l3_lowerStar_eq_image [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    {a d e f : ℕ} (ha : a ≤ 1) (hd : 1 ≤ d) (he : e ≤ 4) (hf : 4 ≤ f) (S : Finset (Fin 9))
    (hS : ∀ i : Fin 9, i ∈ S ↔
      i = 0 ∨ (i = 1 ∧ 4 < f) ∨ (i = 2 ∧ a < 1) ∨ (i = 3 ∧ e < 4) ∨ (i = 4 ∧ 1 < d) ∨
      (i = 5 ∧ 1 < d ∧ 4 < f) ∨ (i = 6 ∧ a < 1 ∧ 4 < f) ∨
      (i = 7 ∧ 1 < d ∧ e < 4) ∨ (i = 8 ∧ a < 1 ∧ e < 4)) :
    lowerStar (rectComplex a d e f) loop3CounterG (rectVertex 1 4) =
      ((S.image l3Cell : Finset (Subcube (ℕ ⊕ ℕ))) : Set (Subcube (ℕ ⊕ ℕ))) := by
  ext σ
  rw [Finset.mem_coe, Finset.mem_image, l3_lowerStar_iff ha hd he hf]
  constructor
  · rintro (rfl | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ |
      ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩)
    · exact ⟨0, (hS 0).mpr (Or.inl rfl), rfl⟩
    · exact ⟨1, (hS 1).mpr (Or.inr (Or.inl ⟨rfl, h1⟩)), rfl⟩
    · exact ⟨2, (hS 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))), rfl⟩
    · exact ⟨3, (hS 3).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩)))), rfl⟩
    · exact ⟨4, (hS 4).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))))), rfl⟩
    · exact ⟨5, (hS 5).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))))),
        rfl⟩
    · exact ⟨6, (hS 6).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩))))))), rfl⟩
    · exact ⟨7, (hS 7).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2⟩)))))))),
        rfl⟩
    · exact ⟨8, (hS 8).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2⟩)))))))),
        rfl⟩
  · rintro ⟨i, hiS, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · have hi : 4 < f := by simpa using (hS 1).mp hiS
      exact Or.inr (Or.inl ⟨hi, rfl⟩)
    · have hi : a < 1 := by simpa using (hS 2).mp hiS
      exact Or.inr (Or.inr (Or.inl ⟨hi, rfl⟩))
    · have hi : e < 4 := by simpa using (hS 3).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, rfl⟩)))
    · have hi : 1 < d := by simpa using (hS 4).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi, rfl⟩))))
    · have hi : 1 < d ∧ 4 < f := by simpa using (hS 5).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi.1, hi.2, rfl⟩)))))
    · have hi : a < 1 ∧ 4 < f := by simpa using (hS 6).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi.1, hi.2, rfl⟩))))))
    · have hi : 1 < d ∧ e < 4 := by simpa using (hS 7).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi.1, hi.2, rfl⟩)))))))
    · have hi : a < 1 ∧ e < 4 := by simpa using (hS 8).mp hiS
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨hi.1, hi.2, rfl⟩)))))))

/-- Initial step of `runLowerStarFinset` on `S.image l3Cell` pairing vertex `0` with `i₁`. -/
private theorem l3_runLowerStarFinset_step [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S : Finset (Fin 9)) (i₁ : Fin 9) (U₀ P1₀ P0₀ : Finset (Fin 9))
    (hcov : l3CoverBool 0 i₁ = true)
    (hstep : (0 : Fin 9) ∈ S ∧ i₁ ∈ S ∧ l3Dim i₁ = 1 ∧ i₁ ≠ 0 ∧
      (∀ k ∈ S.filter (fun i ↦ l3Dim i = 1), k ≠ i₁ → l3Rank i₁ < l3Rank k) ∧
      U₀ = {0, i₁} ∧ P1₀ = l3Ready S U₀ i₁ ∧ P0₀ = (S.filter fun i ↦ l3Dim i = 1).erase i₁) :
    runLowerStarFinset loop3CounterG (rectVertex 1 4) (S.image l3Cell) =
      runLowerStarLoop loop3CounterG (S.image l3Cell) (U₀.image l3Cell)
        (P1₀.image l3Cell) (P0₀.image l3Cell)
        {⟨l3Cell 0, l3Cell i₁, ((l3CoverBool_iff 0 i₁).mp hcov).1,
          ((l3CoverBool_iff 0 i₁).mp hcov).2⟩} ∅ := by
  rcases hstep with ⟨h0, hi₁, hdim, hi₁0, hlt, hU₀, hP1₀, hP0₀⟩
  subst hU₀ hP1₀ hP0₀
  have hfilt : (S.image l3Cell).filter (fun σ ↦ σ.dim = 1) =
      (S.filter fun i ↦ l3Dim i = 1).image l3Cell := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hkS, rfl⟩, hkd⟩
      exact ⟨k, ⟨hkS, (l3Cell_dim k).symm.trans hkd⟩, rfl⟩
    · rintro ⟨k, ⟨hkS, hkd⟩, rfl⟩
      exact ⟨⟨k, hkS, rfl⟩, (l3Cell_dim k).trans hkd⟩
  have h1 : ((S.image l3Cell).filter (fun σ ↦ σ.dim = 1)).Nonempty := by
    rw [hfilt]
    exact ⟨l3Cell i₁, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi₁, hdim⟩)⟩
  have h0F : (0 : Fin 9) ∉ S.filter (fun i ↦ l3Dim i = 1) := fun h ↦ by
    have := (Finset.mem_filter.mp h).2; simp [l3Dim] at this
  have hmin : minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1 =
      l3Cell i₁ := by
    let hneF : ((S.filter fun i ↦ l3Dim i = 1).image l3Cell).Nonempty := hfilt ▸ h1
    have := minCellByG_image_l3Cell hneF (Finset.mem_filter.mpr ⟨hi₁, hdim⟩) hi₁0 h0F hlt
    convert this using 2
  have hpair : Subcube.vertex (rectVertex 1 4) ≤
      minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1 ∧
      (minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1).dim =
        (Subcube.vertex (rectVertex 1 4)).dim + 1 := by
    rw [hmin, ← l3v14_def]
    exact (l3CoverBool_iff 0 i₁).mp hcov
  rw [runLowerStarFinset_of_nonempty loop3CounterG (rectVertex 1 4) (S.image l3Cell)
    (l3v14_def ▸ Finset.mem_image_of_mem _ h0) h1 hpair]
  dsimp only
  have hu : insert (Subcube.vertex (rectVertex 1 4))
      {minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1} =
      ({0, i₁} : Finset (Fin 9)).image l3Cell := by
    rw [hmin, ← l3v14_def]; simp [Finset.image_insert, l3Cell]
  have hpairEq :
      (⟨Subcube.vertex (rectVertex 1 4),
        minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1,
        hpair.1, hpair.2⟩ : CubicalCellPair (ℕ ⊕ ℕ)) =
      ⟨l3Cell 0, l3Cell i₁, ((l3CoverBool_iff 0 i₁).mp hcov).1,
        ((l3CoverBool_iff 0 i₁).mp hcov).2⟩ := by
    ext1 <;> [exact l3v14_def.symm; exact hmin]
  have hrc : readyCofacesIn (S.image l3Cell)
      (insert (Subcube.vertex (rectVertex 1 4))
        {minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1})
      (minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1) =
      (l3Ready S {0, i₁} i₁).image l3Cell := by
    rw [hu, hmin, readyCofacesIn_image_l3Cell]
  have hp0 : ((S.image l3Cell).filter fun σ ↦ σ.dim = 1).erase
      (minCellByG loop3CounterG ((S.image l3Cell).filter fun σ ↦ σ.dim = 1) h1) =
      ((S.filter fun i ↦ l3Dim i = 1).erase i₁).image l3Cell := by
    rw [hmin, hfilt, erase_image_l3Cell]
  rw [hrc, hu, hp0, hpairEq]

/-- Combinatorial Step 1a transition on `Finset (Fin 9)` states. -/
private theorem l3_runLowerStarLoop_step1a [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U P1 P0 U' P1' P0' : Finset (Fin 9))
    (paired : Finset (CubicalCellPair (ℕ ⊕ ℕ))) (crit : Finset (Subcube (ℕ ⊕ ℕ)))
    (i j : Fin 9) (hcov : l3CoverBool i j = true)
    (hstep : P1 ⊆ S \ U ∧ P0 ⊆ S \ U ∧ j ∈ P1 ∧ j ≠ 0 ∧ (0 : Fin 9) ∉ P1 ∧
      (∀ k ∈ P1, k ≠ j → l3Rank j < l3Rank k) ∧ l3Unpaired S U j = {i} ∧
      U' = insert i (insert j U) ∧
      P1' = ((P1.erase j).erase i) ∪ l3Ready S U' i ∪ l3Ready S U' j ∧ P0' = P0.erase i) :
    runLowerStarLoop loop3CounterG (S.image l3Cell) (U.image l3Cell)
        (P1.image l3Cell) (P0.image l3Cell) paired crit =
      runLowerStarLoop loop3CounterG (S.image l3Cell) (U'.image l3Cell)
        (P1'.image l3Cell) (P0'.image l3Cell)
        (insert ⟨l3Cell i, l3Cell j, ((l3CoverBool_iff i j).mp hcov).1,
          ((l3CoverBool_iff i j).mp hcov).2⟩ paired) crit := by
  rcases hstep with ⟨hsub1, hsub0, hj, hj0, h0P1, hlt, hunp, hU', hP1', hP0'⟩
  have hp1ne : (P1.image l3Cell).Nonempty := ⟨l3Cell j, Finset.mem_image_of_mem _ hj⟩
  have hsub : P1.image l3Cell ⊆ S.image l3Cell \ U.image l3Cell ∧
      P0.image l3Cell ⊆ S.image l3Cell \ U.image l3Cell := by
    rw [sdiff_image_l3Cell]
    exact ⟨Finset.image_subset_image hsub1, Finset.image_subset_image hsub0⟩
  have hmin := minCellByG_image_l3Cell hp1ne hj hj0 h0P1 hlt
  have hunp' : unpairedFacesIn (S.image l3Cell) (U.image l3Cell) (l3Cell j) = {l3Cell i} := by
    rw [unpairedFacesIn_image_l3Cell, hunp, Finset.image_singleton]
  have hu' : U'.image l3Cell = insert (l3Cell i) (insert (l3Cell j) (U.image l3Cell)) := by
    rw [hU', Finset.image_insert, Finset.image_insert]
  have hp1' : P1'.image l3Cell =
      (((P1.image l3Cell).erase (l3Cell j)).erase (l3Cell i)) ∪
        readyCofacesIn (S.image l3Cell) (U'.image l3Cell) (l3Cell i) ∪
        readyCofacesIn (S.image l3Cell) (U'.image l3Cell) (l3Cell j) := by
    rw [hP1', Finset.image_union, Finset.image_union, ← erase_image_l3Cell, ← erase_image_l3Cell,
      ← readyCofacesIn_image_l3Cell, ← readyCofacesIn_image_l3Cell]
  have hp0' : P0'.image l3Cell = (P0.image l3Cell).erase (l3Cell i) := by
    rw [hP0', erase_image_l3Cell]
  have hcov' := (l3CoverBool_iff i j).mp hcov
  exact runLowerStarLoop_step1a_unpaired loop3CounterG (S.image l3Cell) (U.image l3Cell)
    (P1.image l3Cell) (P0.image l3Cell) paired crit hsub hp1ne hmin hunp' hcov'.1 hcov'.2
    hu' hp1' hp0' rfl

/-- Combinatorial Step 1b transition on `Finset (Fin 9)` states. -/
private theorem l3_runLowerStarLoop_step1b [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U P1 P0 P1' P0' : Finset (Fin 9))
    (paired : Finset (CubicalCellPair (ℕ ⊕ ℕ))) (crit : Finset (Subcube (ℕ ⊕ ℕ))) (j : Fin 9)
    (hstep : P1 ⊆ S \ U ∧ P0 ⊆ S \ U ∧ j ∈ P1 ∧ j ≠ 0 ∧ (0 : Fin 9) ∉ P1 ∧
      (∀ k ∈ P1, k ≠ j → l3Rank j < l3Rank k) ∧ (l3Unpaired S U j).card ≠ 1 ∧
      P1' = P1.erase j ∧ P0' = insert j P0) :
    runLowerStarLoop loop3CounterG (S.image l3Cell) (U.image l3Cell)
        (P1.image l3Cell) (P0.image l3Cell) paired crit =
      runLowerStarLoop loop3CounterG (S.image l3Cell) (U.image l3Cell)
        (P1'.image l3Cell) (P0'.image l3Cell) paired crit := by
  rcases hstep with ⟨hsub1, hsub0, hj, hj0, h0P1, hlt, hunp, hP1', hP0'⟩
  have hp1ne : (P1.image l3Cell).Nonempty := ⟨l3Cell j, Finset.mem_image_of_mem _ hj⟩
  have hsub : P1.image l3Cell ⊆ S.image l3Cell \ U.image l3Cell ∧
      P0.image l3Cell ⊆ S.image l3Cell \ U.image l3Cell := by
    rw [sdiff_image_l3Cell]
    exact ⟨Finset.image_subset_image hsub1, Finset.image_subset_image hsub0⟩
  have hmin := minCellByG_image_l3Cell hp1ne hj hj0 h0P1 hlt
  have hunp' : (unpairedFacesIn (S.image l3Cell) (U.image l3Cell) (l3Cell j)).card ≠ 1 := by
    rwa [unpairedFacesIn_image_l3Cell, Finset.card_image_of_injective _ l3Cell_injective]
  rw [runLowerStarLoop_step1b_unpaired loop3CounterG (S.image l3Cell) (U.image l3Cell)
    (P1.image l3Cell) (P0.image l3Cell) paired crit hsub hp1ne hmin hunp',
    hP1', hP0', erase_image_l3Cell, Finset.image_insert]

/-- Combinatorial Step 2 transition on `Finset (Fin 9)` states. -/
private theorem l3_runLowerStarLoop_step2 [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U P0 U' P1' P0' : Finset (Fin 9))
    (paired : Finset (CubicalCellPair (ℕ ⊕ ℕ))) (crit : Finset (Subcube (ℕ ⊕ ℕ))) (j : Fin 9)
    (hstep : P0 ⊆ S \ U ∧ j ∈ P0 ∧ j ≠ 0 ∧ (0 : Fin 9) ∉ P0 ∧
      (∀ k ∈ P0, k ≠ j → l3Rank j < l3Rank k) ∧
      U' = insert j U ∧ P1' = l3Ready S U' j ∧ P0' = P0.erase j) :
    runLowerStarLoop loop3CounterG (S.image l3Cell) (U.image l3Cell)
        ∅ (P0.image l3Cell) paired crit =
      runLowerStarLoop loop3CounterG (S.image l3Cell) (U'.image l3Cell)
        (P1'.image l3Cell) (P0'.image l3Cell) paired (insert (l3Cell j) crit) := by
  rcases hstep with ⟨hsub0, hj, hj0, h0P0, hlt, hU', hP1', hP0'⟩
  have hp0ne : (P0.image l3Cell).Nonempty := ⟨l3Cell j, Finset.mem_image_of_mem _ hj⟩
  have hsub : (∅ : Finset (Subcube (ℕ ⊕ ℕ))) ⊆ S.image l3Cell \ U.image l3Cell ∧
      P0.image l3Cell ⊆ S.image l3Cell \ U.image l3Cell := by
    rw [sdiff_image_l3Cell]
    exact ⟨Finset.empty_subset _, Finset.image_subset_image hsub0⟩
  have hmin := minCellByG_image_l3Cell hp0ne hj hj0 h0P0 hlt
  rw [runLowerStarLoop_step2_min loop3CounterG (S.image l3Cell) (U.image l3Cell)
    ∅ (P0.image l3Cell) paired crit hsub Finset.not_nonempty_empty hp0ne hmin,
    ← Finset.image_insert, ← hU', readyCofacesIn_image_l3Cell, hP1', hP0', erase_image_l3Cell]

/-- Equality of `l3pw` with any `CubicalCellPair` formed from `(l3Cell 4, l3Cell 7)`. -/
private theorem l3pw_mk_eq (hle : l3Cell 4 ≤ l3Cell 7)
    (hdim : (l3Cell 7).dim = (l3Cell 4).dim + 1) :
    l3pw = ⟨l3Cell 4, l3Cell 7, hle, hdim⟩ := by
  ext1 <;> [exact l3pw_face; exact l3pw_coface]

/-- Inequality of `l3pw` with any `CubicalCellPair` formed from `(l3Cell i, l3Cell j)` when
`i ≠ 4 ∨ j ≠ 7`. -/
private theorem l3pw_ne_of_idx {i j : Fin 9} (hne : i ≠ 4 ∨ j ≠ 7)
    (hle : l3Cell i ≤ l3Cell j) (hdim : (l3Cell j).dim = (l3Cell i).dim + 1) :
    l3pw ≠ ⟨l3Cell i, l3Cell j, hle, hdim⟩ := by
  intro h
  rcases hne with hi | hj
  · exact hi (l3Cell_injective (l3pw_face.symm.trans (congrArg CubicalCellPair.face h)).symm)
  · exact hj (l3Cell_injective (l3pw_coface.symm.trans (congrArg CubicalCellPair.coface h)).symm)

end Loop3FiniteTrace

section Loop3PatchMemberships

private abbrev l3SV10 : Finset (Fin 9) := {0, 3, 4, 7}
private abbrev l3SV11 : Finset (Fin 9) := {0, 1, 3, 4, 5, 7}
private abbrev l3SL2 : Finset (Fin 9) := {0, 2, 3, 4, 7, 8}

/-- Terminal value of the paired-cell set `(runLowerStarLoop ...).1` once both queues are empty. -/
private theorem l3_runLowerStarLoop_done_eq [DecidableEq (Subcube (ℕ ⊕ ℕ))]
    (S U : Finset (Fin 9)) (paired : Finset (CubicalCellPair (ℕ ⊕ ℕ)))
    (crit : Finset (Subcube (ℕ ⊕ ℕ))) :
    (runLowerStarLoop loop3CounterG (S.image l3Cell) (U.image l3Cell)
      ((∅ : Finset (Fin 9)).image l3Cell) ((∅ : Finset (Fin 9)).image l3Cell)
      paired crit).1 = paired := by
  simp only [Finset.image_empty]
  rw [runLowerStarLoop_eq_done loop3CounterG (S.image l3Cell) (U.image l3Cell)
    ∅ ∅ paired crit ⟨Finset.empty_subset _, Finset.empty_subset _⟩
    Finset.not_nonempty_empty Finset.not_nonempty_empty]

/-- On `V_{0,0}^\cap[1, 0] = rectComplex 1 5 2 4`, the witness pair `l3pw` is present. -/
theorem loop3_mem_V10 :
    l3pw ∈ processLowerStars (rectComplex 1 5 2 4) loop3CounterG := by
  rw [l3pw_mem_processLowerStars_iff (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)]
  classical
  have hlowL : lowerStar (rectComplex 1 5 2 4) loop3CounterG (rectVertex 1 4) =
      ((l3SV10.image l3Cell : Finset _) : Set _) :=
    l3_lowerStar_eq_image (by omega) (by omega) (by omega) le_rfl l3SV10 fun i ↦ by
      fin_cases i <;> decide
  rw [lowerStarPairs_eq_of_finset hlowL,
    l3_runLowerStarFinset_step l3SV10 3 {0, 3} {7} {4} rfl (by decide),
    l3_runLowerStarLoop_step1a l3SV10 {0, 3} {7} {4} l3SV10 ∅ ∅ _ _ 4 7 rfl (by decide),
    l3_runLowerStarLoop_done_eq]
  exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (l3pw_mk_eq _ _)))

/-- On `V_{0,0}^\cap[1, 1] = rectComplex 1 5 1 5`, the witness pair `l3pw` is absent. -/
theorem loop3_notMem_V11 :
    l3pw ∉ processLowerStars (rectComplex 1 5 1 5) loop3CounterG := by
  rw [l3pw_mem_processLowerStars_iff (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)]
  classical
  have hlowL : lowerStar (rectComplex 1 5 1 5) loop3CounterG (rectVertex 1 4) =
      ((l3SV11.image l3Cell : Finset _) : Set _) :=
    l3_lowerStar_eq_image (by omega) (by omega) (by omega) (by omega) l3SV11 fun i ↦ by
      fin_cases i <;> decide
  rw [lowerStarPairs_eq_of_finset hlowL,
    l3_runLowerStarFinset_step l3SV11 1 {0, 1} {5} {3, 4} rfl (by decide),
    l3_runLowerStarLoop_step1a l3SV11 {0, 1} {5} {3, 4} {0, 1, 4, 5} {7} {3} _ _ 4 5 rfl
      (by decide),
    l3_runLowerStarLoop_step1a l3SV11 {0, 1, 4, 5} {7} {3} l3SV11 ∅ ∅ _ _ 3 7 rfl (by decide),
    l3_runLowerStarLoop_done_eq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (h | h | h)
  · exact l3pw_ne_of_idx (Or.inl (by decide)) _ _ h
  · exact l3pw_ne_of_idx (Or.inr (by decide)) _ _ h
  · exact l3pw_ne_of_idx (Or.inl (by decide)) _ _ h

/-- On the horizontal strip overlap `(P_{0,0} ∩ P_{0,1})^* = rectComplex 0 6 2 4`, the witness
pair `l3pw` is present. -/
theorem loop3_mem_L2 :
    l3pw ∈ processLowerStars (rectComplex 0 6 2 4) loop3CounterG := by
  rw [l3pw_mem_processLowerStars_iff (by omega) (by omega) (by omega) (by omega) le_rfl
    (by omega)]
  classical
  have hlowL : lowerStar (rectComplex 0 6 2 4) loop3CounterG (rectVertex 1 4) =
      ((l3SL2.image l3Cell : Finset _) : Set _) :=
    l3_lowerStar_eq_image (by omega) (by omega) (by omega) le_rfl l3SL2 fun i ↦ by
      fin_cases i <;> decide
  rw [lowerStarPairs_eq_of_finset hlowL,
    l3_runLowerStarFinset_step l3SL2 2 {0, 2} {8} {3, 4} rfl (by decide),
    l3_runLowerStarLoop_step1a l3SL2 {0, 2} {8} {3, 4} {0, 2, 3, 8} {7} {4} _ _ 3 8 rfl
      (by decide),
    l3_runLowerStarLoop_step1a l3SL2 {0, 2, 3, 8} {7} {4} l3SL2 ∅ ∅ _ _ 4 7 rfl (by decide),
    l3_runLowerStarLoop_done_eq]
  exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (l3pw_mk_eq _ _)))

private abbrev l3SU0 : Finset (Fin 9) := {0, 1, 2, 3, 4, 5, 6, 7, 8}

/-- On `(P_{0,0}[0,1] ∩ P_{0,1}[0,1])^* = rectComplex 0 4 1 5`, the witness pair `l3pw` is
present. -/
theorem loop3_mem_U0 :
    l3pw ∈ processLowerStars (rectComplex 0 4 1 5) loop3CounterG := by
  rw [l3pw_mem_processLowerStars_iff (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)]
  classical
  have hlowL : lowerStar (rectComplex 0 4 1 5) loop3CounterG (rectVertex 1 4) =
      ((l3SU0.image l3Cell : Finset _) : Set _) :=
    l3_lowerStar_eq_image (by omega) (by omega) (by omega) (by omega) l3SU0 fun i ↦ by
      fin_cases i <;> decide
  rw [lowerStarPairs_eq_of_finset hlowL,
    l3_runLowerStarFinset_step l3SU0 1 {0, 1} {5, 6} {2, 3, 4} rfl (by decide),
    l3_runLowerStarLoop_step1a l3SU0 {0, 1} {5, 6} {2, 3, 4} {0, 1, 2, 6} {5, 8} {3, 4} _ _
      2 6 rfl (by decide),
    l3_runLowerStarLoop_step1a l3SU0 {0, 1, 2, 6} {5, 8} {3, 4} {0, 1, 2, 3, 6, 8} {5, 7} {4} _ _
      3 8 rfl (by decide),
    l3_runLowerStarLoop_step1a l3SU0 {0, 1, 2, 3, 6, 8} {5, 7} {4} {0, 1, 2, 3, 4, 6, 7, 8} {5} ∅
      _ _ 4 7 rfl (by decide),
    l3_runLowerStarLoop_step1b l3SU0 {0, 1, 2, 3, 4, 6, 7, 8} {5} ∅ ∅ {5} _ _ 5 (by decide),
    Finset.image_empty,
    l3_runLowerStarLoop_step2 l3SU0 {0, 1, 2, 3, 4, 6, 7, 8} {5} l3SU0 ∅ ∅ _ _ 5 (by decide),
    l3_runLowerStarLoop_done_eq]
  exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (Or.inl (l3pw_mk_eq _ _)))

end Loop3PatchMemberships

end Papers.arxiv_2111_09295
