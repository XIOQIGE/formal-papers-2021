module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, Kenneth Edwards,
   "Connections between two classes of generalized Fibonacci numbers squared and permanents of
   (0,1) Toeplitz matrices", arXiv:2107.02589, https://arxiv.org/abs/2107.02589, DOI:
   https://doi.org/10.1080/03081087.2022.2107979. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02589.AdjacentWalks
public import Papers.arxiv_2107_02589.HalfSquareCombs
public import Papers.arxiv_2107_02589.RestrictedPermRecurrences

/-!
# Mixed `(m + 1, m + 2)`-Comb Metatiles and `{-2, m - 1, m}`-Fence Tilings

This module completes the minimal-length classification, interior digraph bijection, and
mixed-metatile enumeration in Section 4 of Michael A. Allen and Kenneth Edwards,
*Connections between two classes of generalized Fibonacci numbers squared and permanents of (0,1)
Toeplitz matrices* (`arXiv:2107.02589`, `GenFibSqr_04.tex`),
building on `Papers.arxiv_2107_02589.AdjacentWalks`.

## Main declarations

* `isValidSection4Walk_zero_iff`, `isValidSection4Walk_zero_nil`: Section 4 empty walks at `n = 0`.
* `ccCcMetatile`, `isMixedCombMetatile_succ_add_two_smallest_iff`,
  `mixedCombMetatile_succ_add_two_min_length_classification`,
  `mixedCombMetatileCount_succ_add_two_min`: Unlabelled Section 4 corollary,
  classifying `CcCc` and `cC^2c` (`1 ≤ m`) and proving `\mu_{2m+3}^{(m+1,m+2)} = 2`.
* `ccHeadedMixedMetatilesEquivWFenceTilings4`, `boolProdWFenceTilingsEquivAdjacentMixed`:
  Lemma 4.3 bijection with `{-2, m - 1, m}`-fence tilings.
* `mixedCombMetatileCount_succ_add_two`: Theorem 4.4, proving
  `\mu_l^{(m+1,m+2)} = 2 * P_{l - 2m - 3}^{\{-2, m - 1, m\}}` for all `m ≥ 0` and `l ≥ 2 * m + 3`.
* `adjacentFences_witness_one`, `adjacentFences_witness_two`, `adjacentFences_sharpness`:
  non-vacuity and sharpness checks.

## Source correspondence (`GenFibSqr_04.tex`, Section 4)

* Unlabelled corollary: `isMixedCombMetatile_succ_add_two_smallest_iff`,
  `mixedCombMetatile_succ_add_two_min_length_classification`,
  `mixedCombMetatileCount_succ_add_two_min`.
* Lemma 4.3: `ccHeadedMixedMetatilesEquivWFenceTilings4`,
  `boolProdWFenceTilingsEquivAdjacentMixed`.
* Theorem 4.4: `mixedCombMetatileCount_succ_add_two`.
* Errata: none here (Section 4 OEIS A080013 note is in `AdjacentIdentities`).
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Minimal-Length Mixed `(m + 1, m + 2)`-Comb Metatiles -/

section MinLengthMixedMetatiles

/-- At `n = 0`, the unique valid interior digraph walk is the empty walk `[]`. -/
theorem isValidSection4Walk_zero_iff (m : ℕ) (w : List Bool) :
    IsValidSection4Walk m 0 w ↔ w = [] := by
  cases w with
  | nil => simp
  | cons b bs =>
    cases b <;> simp only [isValidSection4Walk_iff, isValidSection4WalkFrom_cons_false,
      isValidSection4WalkFrom_cons_true, List.cons_ne_nil, iff_false] <;> omega

/-- The empty walk `[]` is a valid interior digraph walk for `n = 0`. -/
theorem isValidSection4Walk_zero_nil (m : ℕ) : IsValidSection4Walk m 0 [] := by simp

private noncomputable def castRangePartition {a b : ℕ} (h : a = b)
    (T : Finpartition (Finset.range (2 * a))) : Finpartition (Finset.range (2 * b)) :=
  Finpartition.ofExistsUnique T.parts (fun _ hI _ hx ↦ h ▸ T.subset hI hx)
    (fun _ hx ↦ h ▸ T.existsUnique_mem (h ▸ hx))
    fun hbot ↦ (T.nonempty_of_mem_parts hbot).ne_empty rfl

@[simp]
private lemma parts_castRangePartition {a b : ℕ} (h : a = b)
    (T : Finpartition (Finset.range (2 * a))) :
    (castRangePartition h T).parts = T.parts := Finpartition.ofExistsUnique_parts _ _ _ _

private lemma isMixedCombMetatile_castRangePartition_iff {m₁ m₂ a b : ℕ} (h : a = b)
    {T : Finpartition (Finset.range (2 * a))} :
    IsMixedCombMetatile m₁ m₂ b (castRangePartition h T) ↔ IsMixedCombMetatile m₁ m₂ a T := by
  subst h
  simp only [isMixedCombMetatile_iff, isCombMetatile_iff, isTwoCombTiling_iff,
    isSplittableAt_iff, parts_castRangePartition]

private def ccCcParts (m : ℕ) : Finset (Finset ℕ) :=
  {combCells 2 0 (m + 2), combCells 2 1 (m + 1),
    combCells 2 (2 * m + 3) (m + 2), combCells 2 (2 * m + 4) (m + 1)}

/-- The canonical minimal-length mixed `(m + 1, m + 2)`-comb metatile `CcCc` of board length
`2 * m + 3` (`1 ≤ m`), corresponding to the empty interior digraph walk `[]`. -/
noncomputable def ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    Finpartition (Finset.range (2 * (2 * m + 3))) :=
  castRangePartition (by omega : 0 + 2 * m + 3 = 2 * m + 3)
    ((mixedCombMetatileToWalkEquiv hm 0).symm ⟨[], isValidSection4Walk_zero_nil m⟩).1

/-- `ccCcMetatile hm` is a mixed `(m + 1, m + 2)`-comb metatile of length `2 * m + 3`. -/
theorem isMixedCombMetatile_ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    IsMixedCombMetatile (m + 1) (m + 2) (2 * m + 3) (ccCcMetatile hm) := by
  dsimp only [ccCcMetatile]; rw [isMixedCombMetatile_castRangePartition_iff]
  exact ((mixedCombMetatileToWalkEquiv hm 0).symm ⟨[], isValidSection4Walk_zero_nil m⟩).2.1

private lemma ccCc_parts_eq_of_mem {m : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * (2 * m + 3)))}
    (hT : IsMixedCombMetatile (m + 1) (m + 2) (2 * m + 3) T)
    (hC0 : combCells 2 0 (m + 2) ∈ T.parts) : T.parts = ccCcParts m := by
  rcases mixedCombMetatile_succ_add_two_start_end hm hT with ⟨_, hstart, hend⟩
  have hne : ∀ {a₁ a₂ k₁ k₂ : ℕ}, 0 < k₁ → 0 < k₂ → a₁ ≠ a₂ →
      combCells 2 a₁ k₁ ≠ combCells 2 a₂ k₂ := fun h1 h2 ha heq ↦
    ha (combCells_inj (by omega) h1 h2 heq).1
  have hc0 : combCells 2 1 (m + 1) ∈ T.parts := by
    rcases hstart with ⟨_, hc⟩ | ⟨h0, _⟩
    · exact hc
    · have := (combCells_inj (by omega) (by omega) (by omega) (T.eq_of_mem_parts hC0 h0
        (start_mem_combCells (by omega)) (start_mem_combCells (by omega)))).2; omega
  have hend' : combCells 2 (2 * m + 3) (m + 2) ∈ T.parts ∧
      combCells 2 (2 * m + 4) (m + 1) ∈ T.parts := by
    rcases hend with ⟨hCe, _⟩ | ⟨hCo, hco⟩
    · exfalso; rw [show 2 * (2 * m + 3) - 2 * m - 4 = 2 * m + 2 by omega] at hCe
      exact hne (by omega) (by omega) (by omega) (T.eq_of_mem_parts hC0 hCe
        (mem_combCells_iff.mpr ⟨m + 1, by omega, by omega⟩) (start_mem_combCells (by omega)))
    · rw [show 2 * (2 * m + 3) - 2 * m - 3 = 2 * m + 3 by omega] at hCo
      exact ⟨hCo, by rw [show 2 * (2 * m + 3) - 2 * m - 2 = 2 * m + 4 by omega] at hco; exact hco⟩
  have hsub : ccCcParts m ⊆ T.parts := fun J hJ ↦ by
    simp only [ccCcParts, Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl | rfl | rfl <;> [exact hC0; exact hc0; exact hend'.1; exact hend'.2]
  have hbi_eq : (ccCcParts m).biUnion id = Finset.range (2 * (2 * m + 3)) := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.biUnion_subset.mpr fun J hJ ↦ T.subset (hsub hJ)) ?_
    rw [Finset.card_range, Finset.card_biUnion fun A hA B hB h ↦ T.disjoint (hsub hA) (hsub hB) h]
    dsimp only [ccCcParts]
    rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne ?_ ?_ ?_, hne ?_ ?_ ?_, hne ?_ ?_ ?_⟩ <;> omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨hne ?_ ?_ ?_, hne ?_ ?_ ?_⟩ <;> omega),
      Finset.sum_pair (hne (by omega) (by omega) (by omega))]
    simp only [id_eq, card_combCells (by omega : 0 < 2)]; omega
  ext J; refine ⟨fun hJ ↦ ?_, fun hJ ↦ hsub hJ⟩
  rcases T.nonempty_of_mem_parts hJ with ⟨x, hxJ⟩
  rcases Finset.mem_biUnion.mp (hbi_eq ▸ T.subset hJ hxJ) with ⟨K, hK, hxK⟩
  rwa [T.eq_of_mem_parts hJ (hsub hK) hxJ hxK]

/-- The parts of `ccCcMetatile hm` are the four `CcCc` combs at slots
`0, 1, 2 * m + 3, 2 * m + 4`. -/
theorem parts_ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    (ccCcMetatile hm).parts =
      {combCells 2 0 (m + 2), combCells 2 1 (m + 1),
        combCells 2 (2 * m + 3) (m + 2), combCells 2 (2 * m + 4) (m + 1)} := by
  refine ccCc_parts_eq_of_mem hm (isMixedCombMetatile_ccCcMetatile hm) ?_
  dsimp only [ccCcMetatile]; rw [parts_castRangePartition]
  exact ((mixedCombMetatileToWalkEquiv hm 0).symm ⟨[], isValidSection4Walk_zero_nil m⟩).2.2

/-- The parts of `slotSwapPartition (ccCcMetatile hm)` (`cC^2c`) are the four combs at slots
`0, 1, 2 * m + 2, 2 * m + 5`. -/
theorem parts_slotSwap_ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    (slotSwapPartition (ccCcMetatile hm)).parts =
      {combCells 2 0 (m + 1), combCells 2 1 (m + 2),
        combCells 2 (2 * m + 2) (m + 2), combCells 2 (2 * m + 5) (m + 1)} := by
  rw [parts_slotSwapPartition, parts_ccCcMetatile hm]
  simp only [Finset.image_insert, Finset.image_singleton, image_slotSwap_combCells,
    show slotSwap 0 = 1 by decide, show slotSwap 1 = 0 by decide,
    show slotSwap (2 * m + 3) = 2 * m + 2 by
      rw [slotSwap_eq_ite, ite_eq_right_iff.mpr (by omega)]; omega,
    show slotSwap (2 * m + 4) = 2 * m + 5 by rw [slotSwap_eq_ite, ite_eq_left_iff.mpr (by omega)]]
  ext I; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Exact classification of length-`(2 * m + 3)` mixed `(m + 1, m + 2)`-comb metatiles (`1 ≤ m`):
`T` is a mixed metatile iff `T = ccCcMetatile hm` (`CcCc`) or
`T = slotSwapPartition (ccCcMetatile hm)` (`cC^2c`). -/
theorem isMixedCombMetatile_succ_add_two_smallest_iff {m : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * (2 * m + 3)))} :
    IsMixedCombMetatile (m + 1) (m + 2) (2 * m + 3) T ↔
      T = ccCcMetatile hm ∨ T = slotSwapPartition (ccCcMetatile hm) := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · rcases (mixedCombMetatile_succ_add_two_start_end hm hT).2.1 with ⟨hC0, _⟩ | ⟨_, hC1⟩
    · exact Or.inl (Finpartition.ext
        ((ccCc_parts_eq_of_mem hm hT hC0).trans (parts_ccCcMetatile hm).symm))
    · have hswap_C0 : combCells 2 0 (m + 2) ∈ (slotSwapPartition T).parts := by
        rw [parts_slotSwapPartition, Finset.mem_image]
        exact ⟨combCells 2 1 (m + 2), hC1,
          by rw [image_slotSwap_combCells, show slotSwap 1 = 0 by decide]⟩
      have heq : slotSwapPartition T = ccCcMetatile hm := Finpartition.ext
        ((ccCc_parts_eq_of_mem hm (isMixedCombMetatile_slotSwapPartition_iff.mpr hT)
          hswap_C0).trans (parts_ccCcMetatile hm).symm)
      exact Or.inr (by rw [← slotSwapPartition_slotSwapPartition T, heq])
  · rintro (rfl | rfl)
    · exact isMixedCombMetatile_ccCcMetatile hm
    · exact isMixedCombMetatile_slotSwapPartition_iff.mpr (isMixedCombMetatile_ccCcMetatile hm)

private lemma symbolicCombWord_of_four_parts {l a₀ a₁ a₂ a₃ k₀ k₁ k₂ k₃ : ℕ}
    {T : Finpartition (Finset.range (2 * l))}
    (hk₀ : 0 < k₀) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (ha₀₁ : a₀ < a₁) (ha₁₂ : a₁ < a₂) (ha₂₃ : a₂ < a₃)
    (hparts : T.parts =
      {combCells 2 a₀ k₀, combCells 2 a₁ k₁, combCells 2 a₂ k₂, combCells 2 a₃ k₃}) :
    symbolicCombWord T = [k₀, k₁, k₂, k₃] := by
  have hS : (T.parts.image fun I ↦ if h : I.Nonempty then I.min' h else 0) = {a₀, a₁, a₂, a₃} := by
    rw [hparts]; simp only [Finset.image_insert, Finset.image_singleton, combCells_nonempty hk₀,
      combCells_nonempty hk₁, combCells_nonempty hk₂, combCells_nonempty hk₃, ↓reduceDIte,
      combCells_min' hk₀, combCells_min' hk₁, combCells_min' hk₂, combCells_min' hk₃]
  have hsort : (T.parts.image fun I ↦ if h : I.Nonempty then I.min' h else 0).sort (· ≤ ·) =
      [a₀, a₁, a₂, a₃] := by
    rw [hS, Finset.sort_insert (· ≤ ·) (by simp; omega) (by simp; omega),
      Finset.sort_insert (· ≤ ·) (by simp; omega) (by simp; omega),
      Finset.sort_insert (· ≤ ·) (by simp; omega) (by simp; omega), Finset.sort_singleton]
  have hcard : ∀ a k, 0 < k → combCells 2 a k ∈ T.parts → (T.part a).card = k := fun a k hk h ↦ by
    rw [T.part_eq_of_mem h (start_mem_combCells hk), card_combCells (by omega)]
  rw [symbolicCombWord_def, hsort]; simp only [List.map_cons, List.map_nil,
    hcard a₀ k₀ hk₀ (by rw [hparts]; simp), hcard a₁ k₁ hk₁ (by rw [hparts]; simp),
    hcard a₂ k₂ hk₂ (by rw [hparts]; simp), hcard a₃ k₃ hk₃ (by rw [hparts]; simp)]

/-- Symbolic word of `ccCcMetatile hm` (`CcCc`) is `[m + 2, m + 1, m + 2, m + 1]`. -/
theorem symbolicCombWord_ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    symbolicCombWord (ccCcMetatile hm) = [m + 2, m + 1, m + 2, m + 1] :=
  symbolicCombWord_of_four_parts (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (parts_ccCcMetatile hm)

/-- Symbolic word of `slotSwapPartition (ccCcMetatile hm)` (`cC^2c`) is
`[m + 1, m + 2, m + 2, m + 1]`. -/
theorem symbolicCombWord_slotSwap_ccCcMetatile {m : ℕ} (hm : 1 ≤ m) :
    symbolicCombWord (slotSwapPartition (ccCcMetatile hm)) = [m + 1, m + 2, m + 2, m + 1] :=
  symbolicCombWord_of_four_parts (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (parts_slotSwap_ccCcMetatile hm)

/-- Combined partition and symbolic-word classification of all length-`(2 * m + 3)` mixed
`(m + 1, m + 2)`-comb metatiles (`1 ≤ m`). -/
theorem mixedCombMetatile_succ_add_two_min_length_classification {m : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * (2 * m + 3)))}
    (hT : IsMixedCombMetatile (m + 1) (m + 2) (2 * m + 3) T) :
    (T = ccCcMetatile hm ∧ symbolicCombWord T = [m + 2, m + 1, m + 2, m + 1]) ∨
      (T = slotSwapPartition (ccCcMetatile hm) ∧
        symbolicCombWord T = [m + 1, m + 2, m + 2, m + 1]) := by
  rcases (isMixedCombMetatile_succ_add_two_smallest_iff hm).mp hT with rfl | rfl
  · exact Or.inl ⟨rfl, symbolicCombWord_ccCcMetatile hm⟩
  · exact Or.inr ⟨rfl, symbolicCombWord_slotSwap_ccCcMetatile hm⟩

/-- Exact count of length-`(2 * m + 3)` mixed `(m + 1, m + 2)`-comb metatiles:
for `1 ≤ m`, there are precisely `2` mixed metatiles (`CcCc` and `cC^2c`). -/
theorem mixedCombMetatileCount_succ_add_two_min {m : ℕ} (hm : 1 ≤ m) :
    mixedCombMetatileCount (m + 1) (m + 2) (2 * m + 3) = 2 := by
  rw [mixedCombMetatileCount_def, show mixedCombMetatiles (m + 1) (m + 2) (2 * m + 3) =
      {ccCcMetatile hm, slotSwapPartition (ccCcMetatile hm)} by
    ext T; rw [mem_mixedCombMetatiles, isMixedCombMetatile_succ_add_two_smallest_iff hm]; simp]
  exact Finset.card_pair (slotSwapPartition_ne_of_isMixedCombMetatile (Nat.succ_pos m) (by omega)
    (isMixedCombMetatile_ccCcMetatile hm)).symm

end MinLengthMixedMetatiles

/-! ### Interior Fence Automaton and Bijection -/

section FenceWalkBijection4

private def fenceFrontier4 (m s p : ℕ) : Finset ℕ :=
  Finset.range s ∪
    if p = 0 then ∅ else if m = 1 then {s + 2} else {s + 2, s + 2 * p - 1}

private def fencePotential4 (m s p : ℕ) : ℕ :=
  s + if m = 1 ∧ 0 < p then 1 else 0

private def fenceAdvance4 (m s p : ℕ) : Bool → ℕ × ℕ
  | false => if m = 1 then (s + 2, 0) else if p = 0 then (s + 2, m - 1)
      else (s + 2 * p + 2, m - 1 - p)
  | true => if m = 1 then if p = 0 then (s + 1, 1) else (s + 5, 0)
      else if p = 0 then (s + 2, m) else (s + 2 * p + 2, m - p)

private def fenceStepTiles4Ge2 (s p j : ℕ) : Finset (Finset ℕ) :=
  if p = 0 then {fenceCells j s, fenceCells 1 (s + 1)}
  else {fenceCells j s} ∪ ((Finset.range (p - 1)).image fun t ↦ fenceCells 1 (s + 2 * t + 1)) ∪
    (if p = j then ∅ else {fenceCells 1 (s + 2 * p + 1)})

private def fenceStepTiles4 (m s p : ℕ) : Bool → Finset (Finset ℕ)
  | false => if m = 1 then {fenceCells 0 s} else fenceStepTiles4Ge2 s p (m - 1)
  | true => if m = 1 then
      if p = 0 then {fenceCells 1 s} else {fenceCells 1 s, fenceCells 1 (s + 1)}
      else fenceStepTiles4Ge2 s p m

private def walkToFenceParts4 (m : ℕ) : ℕ → ℕ → List Bool → Finset (Finset ℕ)
  | _, _, [] => ∅
  | s, p, b :: ws => fenceStepTiles4 m s p b ∪
      walkToFenceParts4 m (fenceAdvance4 m s p b).1 (fenceAdvance4 m s p b).2 ws

private lemma mem_fenceFrontier4_of_lt {m s p x : ℕ} (hx : x < s) : x ∈ fenceFrontier4 m s p :=
  Finset.mem_union_left _ (Finset.mem_range.mpr hx)

private lemma range_subset_fenceFrontier4 (m s p : ℕ) :
    Finset.range s ⊆ fenceFrontier4 m s p := fun _ hx ↦ Finset.mem_union_left _ hx

private lemma not_mem_fenceFrontier4_self {m s p : ℕ} : s ∉ fenceFrontier4 m s p := by
  by_cases hp : p = 0
  · simp [fenceFrontier4, hp]
  · by_cases hm1 : m = 1
    · simp [fenceFrontier4, hp, hm1]
    · simp [fenceFrontier4, hp, hm1]; omega

private lemma mem_biUnion_fenceStepTiles4Ge2_pos {s p j x : ℕ} (hp : 1 ≤ p) :
    x ∈ (fenceStepTiles4Ge2 s p j).biUnion id ↔
      (x = s ∨ x = s + 2 * j + 1) ∨
        (∃ t < p - 1, x = s + 2 * t + 1 ∨ x = s + 2 * t + 4) ∨
        (p ≠ j ∧ (x = s + 2 * p + 1 ∨ x = s + 2 * p + 4)) := by
  have hp0 : p ≠ 0 := by omega
  simp only [fenceStepTiles4Ge2, hp0, ↓reduceIte, Finset.mem_biUnion, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_range, id_eq]
  constructor
  · rintro ⟨I, (rfl | ⟨t, ht, rfl⟩) | htop, hx⟩
    · exact Or.inl (mem_fenceCells_iff.mp hx)
    · simp only [mem_fenceCells_iff] at hx; exact Or.inr (Or.inl ⟨t, ht, by omega⟩)
    · split_ifs at htop with heq
      · simp at htop
      · rw [Finset.mem_singleton] at htop; subst htop
        simp only [mem_fenceCells_iff] at hx; exact Or.inr (Or.inr ⟨heq, by omega⟩)
  · rintro (hx | ⟨t, ht, hx⟩ | ⟨hne, hx⟩)
    · exact ⟨fenceCells j s, Or.inl (Or.inl rfl), mem_fenceCells_iff.mpr hx⟩
    · exact ⟨fenceCells 1 (s + 2 * t + 1), Or.inl (Or.inr ⟨t, ht, rfl⟩),
        by simp only [mem_fenceCells_iff]; omega⟩
    · exact ⟨fenceCells 1 (s + 2 * p + 1), Or.inr (by
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]; exact Finset.mem_singleton_self _),
        by simp only [mem_fenceCells_iff]; omega⟩

private lemma fenceFrontier4_union_ge2 {m s p j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) (hpj : p ≤ j) :
    fenceFrontier4 m s p ∪ (fenceStepTiles4Ge2 s p j).biUnion id =
      fenceFrontier4 m (if p = 0 then s + 2 else s + 2 * p + 2) (if p = 0 then j else j - p) := by
  have hm1 : m ≠ 1 := by omega
  by_cases hp0 : p = 0
  · subst hp0; have hj0 : j ≠ 0 := by omega
    ext x; simp [fenceFrontier4, fenceStepTiles4Ge2, hm1, hj0, mem_fenceCells_iff]; omega
  · have hrhs : ∀ x, x ∈ fenceFrontier4 m (s + 2 * p + 2) (j - p) ↔
        x < s + 2 * p + 2 ∨ (p ≠ j ∧ (x = s + 2 * p + 4 ∨ x = s + 2 * j + 1)) := fun x ↦ by
      simp only [fenceFrontier4, hm1, ↓reduceIte, Finset.mem_union, Finset.mem_range]
      split_ifs <;> [simp; simp] <;> omega
    ext x; simp only [hp0, ↓reduceIte]
    rw [Finset.mem_union, mem_biUnion_fenceStepTiles4Ge2_pos (Nat.pos_of_ne_zero hp0), hrhs]
    simp only [fenceFrontier4, hp0, hm1, ↓reduceIte, Finset.mem_union, Finset.mem_range,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun h ↦ by rcases h with (h | h | h) | (h | h) | ⟨t, ht, h⟩ | ⟨hne, h⟩ <;> omega, ?_⟩
    rintro (hx | ⟨hne, rfl | rfl⟩)
    · exact if hxtop : x = s + 2 * p + 1 then
        (eq_or_ne p j).elim (fun h ↦ h ▸ Or.inr (Or.inl (Or.inr hxtop)))
          (fun hne ↦ Or.inr (Or.inr (Or.inr ⟨hne, Or.inl hxtop⟩)))
      else if hxs : x < s then Or.inl (Or.inl hxs)
      else if hx0 : x = s then Or.inr (Or.inl (Or.inl hx0))
      else if hx2 : x = s + 2 then Or.inl (Or.inr (Or.inl hx2))
      else if hx2p1 : x = s + 2 * p - 1 then Or.inl (Or.inr (Or.inr hx2p1))
      else if hpar : (x - s) % 2 = 0 then
        Or.inr (Or.inr (Or.inl ⟨(x - s - 4) / 2, by omega, Or.inr (by omega)⟩))
      else Or.inr (Or.inr (Or.inl ⟨(x - s - 1) / 2, by omega, Or.inl (by omega)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hne, Or.inr rfl⟩))
    · exact Or.inr (Or.inl (Or.inr rfl))

private lemma fenceStepTiles4Ge2_mem_elim {s p j : ℕ} (hp0 : p ≠ 0) {I : Finset ℕ}
    (hI : I ∈ fenceStepTiles4Ge2 s p j) :
    I = fenceCells j s ∨
      ∃ t < p + 1, (t < p - 1 ∨ (t = p ∧ p ≠ j)) ∧ I = fenceCells 1 (s + 2 * t + 1) := by
  simp only [fenceStepTiles4Ge2, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_range] at hI
  rcases hI with (rfl | ⟨t, ht, rfl⟩) | htop
  · exact Or.inl rfl
  · exact Or.inr ⟨t, by omega, Or.inl ht, rfl⟩
  · split_ifs at htop with heq
    · simp at htop
    · rw [Finset.mem_singleton] at htop; subst htop
      exact Or.inr ⟨p, by omega, Or.inr ⟨rfl, heq⟩, rfl⟩

private lemma fenceStepTiles4Ge2_properties {m s p j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j)
    (hj_eq : j = m - 1 ∨ j = m) (hpj : p ≤ j) (heven : Even s) :
    (∀ I ∈ fenceStepTiles4Ge2 s p j, I.Nonempty) ∧
    (∀ I ∈ fenceStepTiles4Ge2 s p j, Disjoint I (fenceFrontier4 m s p)) ∧
    (Set.Pairwise (fenceStepTiles4Ge2 s p j : Set (Finset ℕ)) Disjoint) ∧
    (∀ I ∈ fenceStepTiles4Ge2 s p j,
      (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
        I = fenceCells g a) ∨
      (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
        I = fenceCells (g - 1) a)) := by
  have hm1 : m ≠ 1 := by omega
  have hgW : (j : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rcases hj_eq with rfl | rfl <;> omega
  by_cases hp0 : p = 0
  · subst hp0; simp only [fenceStepTiles4Ge2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro I (rfl | rfl) <;> exact fenceCells_nonempty _ _,
      by rintro I (rfl | rfl) <;> rw [Finset.disjoint_left] <;> intro x hx hxF <;>
        simp [fenceFrontier4, mem_fenceCells_iff] at hx hxF <;> omega, ?_,
      by rintro I (rfl | rfl) <;>
        [exact Or.inl ⟨j, s, heven, hgW, rfl⟩;
         exact Or.inr ⟨2, s + 1, heven.add_one, by omega, by simp, rfl⟩]⟩
    simp only [Set.Pairwise, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    rintro I (rfl | rfl) J (rfl | rfl) hne <;> first | exact (hne rfl).elim |
      (rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_fenceCells_iff] at h1 h2; omega)
  · have hodd_t : ∀ t : ℕ, Odd (s + 2 * t + 1) := fun t ↦ by
      rcases heven with ⟨k, rfl⟩; exact ⟨k + t, by omega⟩
    refine ⟨fun I hI ↦ ?_, fun I hI ↦ ?_, fun I hI J hJ hne ↦ ?_, fun I hI ↦ ?_⟩
    · rcases fenceStepTiles4Ge2_mem_elim hp0 hI with rfl | ⟨_, _, _, rfl⟩ <;>
        exact fenceCells_nonempty _ _
    · rw [Finset.disjoint_left]; intro x hx hxF
      simp only [fenceFrontier4, hp0, hm1, ↓reduceIte, Finset.mem_union, Finset.mem_range,
        Finset.mem_insert, Finset.mem_singleton] at hxF
      rcases fenceStepTiles4Ge2_mem_elim hp0 hI with rfl | ⟨t, _, htc, rfl⟩ <;>
        simp only [mem_fenceCells_iff] at hx
      · rcases hx with rfl | rfl <;> rcases hxF with h | h | h <;> omega
      · rcases htc with ht | ⟨rfl, _⟩ <;> rcases hx with rfl | rfl <;>
          rcases hxF with h | h | h <;> omega
    · rw [Finset.disjoint_left]; intro x hxI hxJ
      rcases fenceStepTiles4Ge2_mem_elim hp0 hI with rfl | ⟨t₁, _, ht₁, rfl⟩ <;>
        rcases fenceStepTiles4Ge2_mem_elim hp0 hJ with rfl | ⟨t₂, _, ht₂, rfl⟩ <;>
        simp only [mem_fenceCells_iff] at hxI hxJ
      · exact hne rfl
      · rcases ht₂ with ht₂ | ⟨rfl, _⟩ <;> omega
      · rcases ht₁ with ht₁ | ⟨rfl, _⟩ <;> omega
      · exact hne (by rw [show t₁ = t₂ by omega])
    · rcases fenceStepTiles4Ge2_mem_elim hp0 hI with rfl | ⟨t, _, _, rfl⟩
      · exact Or.inl ⟨j, s, heven, hgW, rfl⟩
      · exact Or.inr ⟨2, s + 2 * t + 1, hodd_t t, by omega, by simp, rfl⟩

private lemma fenceStepTiles4_properties {m s p : ℕ} (hm : 1 ≤ m) (b : Bool)
    (hinv : (m = 1 → (p = 0 ↔ Even s)) ∧ (2 ≤ m → Even s) ∧ p ≤ m)
    (hb : b = false → p < m) :
    (∀ I ∈ fenceStepTiles4 m s p b, I.Nonempty) ∧
    (∀ I ∈ fenceStepTiles4 m s p b, Disjoint I (fenceFrontier4 m s p)) ∧
    (Set.Pairwise (fenceStepTiles4 m s p b : Set (Finset ℕ)) Disjoint) ∧
    (∀ I ∈ fenceStepTiles4 m s p b,
      (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
        I = fenceCells g a) ∨
      (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
        I = fenceCells (g - 1) a)) := by
  by_cases hm1 : m = 1
  · subst hm1; have hp0_ev : p = 0 ↔ Even s := hinv.1 rfl
    by_cases hp0 : p = 0
    · subst hp0; have hev := hp0_ev.mp rfl; let j : ℕ := if b then 1 else 0
      have htile : fenceStepTiles4 1 s 0 b = {fenceCells j s} := by
        cases b <;> simp [fenceStepTiles4, j]
      rw [htile, Finset.coe_singleton]
      refine ⟨fun I hI ↦ (Finset.mem_singleton.mp hI) ▸ fenceCells_nonempty _ _,
        fun I hI ↦ by rw [Finset.mem_singleton.mp hI, Finset.disjoint_left]; intro x hx hxF
                      simp [fenceFrontier4, mem_fenceCells_iff] at hx hxF; omega,
        Set.pairwise_singleton _ _, fun I hI ↦ by
          rw [Finset.mem_singleton.mp hI]; exact Or.inl ⟨j, s, hev, by cases b <;> simp [j], rfl⟩⟩
    · have hbt : b = true := by cases b <;> [exact absurd (hb rfl) (by omega); rfl]
      subst hbt; have hp1 : p = 1 := by omega
      subst hp1; have hodd : Odd s := Nat.not_even_iff_odd.mp fun hs ↦ one_ne_zero (hp0_ev.mpr hs)
      simp only [fenceStepTiles4, one_ne_zero, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨by rintro I (rfl | rfl) <;> exact fenceCells_nonempty _ _,
        by rintro I (rfl | rfl) <;> rw [Finset.disjoint_left] <;> intro x hx hxF <;>
          simp [fenceFrontier4, mem_fenceCells_iff] at hx hxF <;> omega, ?_,
        by rintro I (rfl | rfl) <;>
          [exact Or.inr ⟨2, s, hodd, by omega, by simp, rfl⟩;
           exact Or.inl ⟨1, s + 1, hodd.add_one, by simp, rfl⟩]⟩
      simp only [Set.Pairwise, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      rintro I (rfl | rfl) J (rfl | rfl) hne <;> first | exact (hne rfl).elim |
        (rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_fenceCells_iff] at h1 h2; omega)
  · have hm2 : 2 ≤ m := by omega
    have hev := hinv.2.1 hm2; cases b
    · have := hb rfl; simpa [fenceStepTiles4, hm1] using
        fenceStepTiles4Ge2_properties hm2 (j := m - 1) (by omega) (Or.inl rfl) (by omega) hev
    · simpa [fenceStepTiles4, hm1] using
        fenceStepTiles4Ge2_properties hm2 (j := m) (by omega) (Or.inr rfl) hinv.2.2 hev

private lemma fenceAdvance4_inv {m s p : ℕ} (hm : 1 ≤ m) (b : Bool)
    (hinv : (m = 1 → (p = 0 ↔ Even s)) ∧ (2 ≤ m → Even s) ∧ p ≤ m)
    (hb : b = false → p < m) :
    let s' := (fenceAdvance4 m s p b).1; let p' := (fenceAdvance4 m s p b).2
    (m = 1 → (p' = 0 ↔ Even s')) ∧ (2 ≤ m → Even s') ∧ p' ≤ m ∧
      fencePotential4 m s' p' = fencePotential4 m s p + 2 * (p + 1) ∧
      p' = (if b then m - p else m - 1 - p) ∧ s' ≥ s + 1 := by
  by_cases hm1 : m = 1
  · subst hm1; have hp0_ev : p = 0 ↔ Even s := hinv.1 rfl; cases b
    · have hp0 : p = 0 := by have := hb rfl; omega
      subst hp0; obtain ⟨k, rfl⟩ := hp0_ev.mp rfl
      refine ⟨fun _ ↦ ⟨fun _ ↦ ⟨k + 1, by simp [fenceAdvance4]; omega⟩,
        fun _ ↦ by simp [fenceAdvance4]⟩, by omega, ?_, ?_, ?_, ?_⟩ <;>
        simp [fenceAdvance4, fencePotential4]
    · by_cases hp0 : p = 0
      · subst hp0; obtain ⟨k, rfl⟩ := hp0_ev.mp rfl
        refine ⟨fun _ ↦ ⟨fun h ↦ by simp [fenceAdvance4] at h, fun ⟨r, hr⟩ ↦ by
          simp [fenceAdvance4] at hr; omega⟩, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [fenceAdvance4, fencePotential4]
      · have hp1 : p = 1 := by omega
        subst hp1; obtain ⟨k, hk⟩ : Odd s := Nat.not_even_iff_odd.mp fun hs ↦
          one_ne_zero (hp0_ev.mpr hs)
        refine ⟨fun _ ↦ ⟨fun _ ↦ ⟨k + 3, by simp [fenceAdvance4]; omega⟩, fun _ ↦ by
          simp [fenceAdvance4]⟩, by omega, ?_, ?_, ?_, ?_⟩ <;>
          simp [fenceAdvance4, fencePotential4]
  · obtain ⟨r, rfl⟩ := hinv.2.1 (by omega)
    cases b <;> by_cases hp0 : p = 0 <;> dsimp only [fenceAdvance4, fencePotential4]
    · subst hp0; refine ⟨fun h ↦ (hm1 h).elim, fun _ ↦ ⟨r + 1, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hm1, false_and, ↓reduceIte, Bool.false_eq_true] <;> omega
    · have := hb rfl; refine ⟨fun h ↦ (hm1 h).elim, fun _ ↦ ⟨r + p + 1, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hm1, hp0, false_and, ↓reduceIte, Bool.false_eq_true] <;> omega
    · subst hp0; refine ⟨fun h ↦ (hm1 h).elim, fun _ ↦ ⟨r + 1, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hm1, false_and, ↓reduceIte] <;> omega
    · refine ⟨fun h ↦ (hm1 h).elim, fun _ ↦ ⟨r + p + 1, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
        simp only [hm1, hp0, false_and, ↓reduceIte] <;> omega

private lemma fenceFrontier4_union_step {m s p : ℕ} (hm : 1 ≤ m) (b : Bool)
    (hpm : p ≤ m) (hb : b = false → p < m) :
    fenceFrontier4 m s p ∪ (fenceStepTiles4 m s p b).biUnion id =
      fenceFrontier4 m (fenceAdvance4 m s p b).1 (fenceAdvance4 m s p b).2 := by
  by_cases hm1 : m = 1
  · subst hm1
    have hcase : (b = false ∧ p = 0) ∨ (b = true ∧ p = 0) ∨ (b = true ∧ p = 1) := by
      cases b
      · exact Or.inl ⟨rfl, by have := hb rfl; omega⟩
      · rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> simp
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · ext x; simp [fenceFrontier4, fenceStepTiles4, fenceAdvance4, mem_fenceCells_iff]; omega
  · cases b
    · have := hb rfl; have h := fenceFrontier4_union_ge2 (m := m) (s := s) (p := p) (by omega)
        (j := m - 1) (by omega) (by omega)
      by_cases hp0 : p = 0 <;> simpa [fenceStepTiles4, fenceAdvance4, hm1, hp0] using h
    · have h := fenceFrontier4_union_ge2 (m := m) (s := s) (p := p) (by omega) (j := m)
        (by omega) hpm
      by_cases hp0 : p = 0 <;> simpa [fenceStepTiles4, fenceAdvance4, hm1, hp0] using h

private lemma walkToFenceParts4_spec {m : ℕ} (hm : 1 ≤ m) (w : List Bool) :
    ∀ s p n, (m = 1 → (p = 0 ↔ Even s)) → (2 ≤ m → Even s) → p ≤ m →
      IsValidSection4WalkFrom m p n w →
      let S := walkToFenceParts4 m s p w
      (∀ I ∈ S, I.Nonempty) ∧ (∀ I ∈ S, Disjoint I (fenceFrontier4 m s p)) ∧
      (Set.Pairwise (S : Set (Finset ℕ)) Disjoint) ∧
      (∀ I ∈ S,
        (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
          I = fenceCells g a) ∨
        (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ∧
          I = fenceCells (g - 1) a)) ∧
      (fenceFrontier4 m s p ∪ S.biUnion id = Finset.range (fencePotential4 m s p + 2 * n)) := by
  induction w with
  | nil => intro s p n h1 h2 _ hw
           rcases (isValidSection4WalkFrom_nil m p n).mp hw with ⟨rfl, rfl⟩
           by_cases hm1 : m = 1 <;> simp [walkToFenceParts4, fenceFrontier4, fencePotential4, hm1]
  | cons b ws ih =>
    intro s p n h1 h2 hpm hw
    have hb_pos : b = false → p < m := by
      rintro rfl; exact ((isValidSection4WalkFrom_cons_false m p n ws).mp hw).1
    have hadv := fenceAdvance4_inv hm b ⟨h1, h2, hpm⟩ hb_pos
    have hpn : p + 1 ≤ n := by
      cases b <;> [exact ((isValidSection4WalkFrom_cons_false m p n ws).mp hw).2.1;
        exact ((isValidSection4WalkFrom_cons_true m p n ws).mp hw).2.1]
    have hw' : IsValidSection4WalkFrom m (fenceAdvance4 m s p b).2 (n - (p + 1)) ws := by
      rw [hadv.2.2.2.2.1]
      cases b <;> [exact ((isValidSection4WalkFrom_cons_false m p n ws).mp hw).2.2;
        exact ((isValidSection4WalkFrom_cons_true m p n ws).mp hw).2.2]
    have ih' := ih _ _ (n - (p + 1)) hadv.1 hadv.2.1 hadv.2.2.1 hw'
    have hstep := fenceStepTiles4_properties hm b ⟨h1, h2, hpm⟩ hb_pos
    have hfront := fenceFrontier4_union_step (s := s) hm b hpm hb_pos
    refine ⟨fun I hI ↦ (Finset.mem_union.mp hI).elim (hstep.1 I) (ih'.1 I),
      fun I hI ↦ (Finset.mem_union.mp hI).elim (hstep.2.1 I)
        fun h ↦ Disjoint.mono_right (hfront ▸ Finset.subset_union_left) (ih'.2.1 I h), ?_,
      fun I hI ↦ (Finset.mem_union.mp hI).elim (hstep.2.2.2 I) (ih'.2.2.2.1 I), ?_⟩
    · rw [walkToFenceParts4, Finset.coe_union, Set.pairwise_union]
      refine ⟨hstep.2.2.1, ih'.2.2.1, fun I hI J hJ _ ↦ ?_⟩
      have hdisj := ih'.2.1 J hJ; rw [← hfront, Finset.disjoint_union_right] at hdisj
      have hJI := Disjoint.mono_right (Finset.subset_biUnion_of_mem id hI) hdisj.2
      exact ⟨hJI.symm, hJI⟩
    · rw [walkToFenceParts4, Finset.union_biUnion, ← Finset.union_assoc, hfront, ih'.2.2.2.2,
        hadv.2.2.2.1, show fencePotential4 m s p + 2 * (p + 1) + 2 * (n - (p + 1)) =
          fencePotential4 m s p + 2 * n by omega]

private noncomputable def walkToFencePartition4 {m n : ℕ} (hm : 1 ≤ m) (w : List Bool)
    (hw : IsValidSection4Walk m n w) : Finpartition (Finset.range (2 * n)) :=
  have hspec := walkToFenceParts4_spec hm w 0 0 n (by simp) (by simp) (Nat.zero_le m)
    (isValidSection4Walk_iff.mp hw)
  have hunion : (walkToFenceParts4 m 0 0 w).biUnion id = Finset.range (2 * n) := by
    simpa [fenceFrontier4, fencePotential4] using hspec.2.2.2.2
  Finpartition.ofExistsUnique (walkToFenceParts4 m 0 0 w)
    (fun I hI x hx ↦ hunion ▸ Finset.mem_biUnion.mpr ⟨I, hI, hx⟩) (fun x hx ↦ by
      rcases Finset.mem_biUnion.mp (hunion.symm ▸ hx) with ⟨I, hI, hxI⟩
      exact ⟨I, ⟨hI, hxI⟩, fun J ⟨hJ, hxJ⟩ ↦ by
        by_contra hne; exact (Finset.disjoint_left.mp (hspec.2.2.1 hJ hI hne) hxJ hxI).elim⟩)
    (fun h ↦ (hspec.1 ∅ h).ne_empty rfl)

private lemma walkToFencePartition4_parts {m n : ℕ} (hm : 1 ≤ m) (w : List Bool)
    (hw : IsValidSection4Walk m n w) :
    (walkToFencePartition4 hm w hw).parts = walkToFenceParts4 m 0 0 w := by
  dsimp only [walkToFencePartition4]; exact Finpartition.ofExistsUnique_parts _ _ _ _

private lemma walkToFencePartition4_isWFence {m n : ℕ} (hm : 1 ≤ m) (w : List Bool)
    (hw : IsValidSection4Walk m n w) :
    IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) (walkToFencePartition4 hm w hw) := by
  have hspec := walkToFenceParts4_spec hm w 0 0 n (by simp) (by simp) (Nat.zero_le m)
    (isValidSection4Walk_iff.mp hw)
  rw [isWFenceTiling_iff]; intro I hI; rw [walkToFencePartition4_parts] at hI
  exact hspec.2.2.2.1 I hI

private lemma fencePotential4_lt_advance (m s p : ℕ) (b : Bool) :
    fencePotential4 m s p <
      fencePotential4 m (fenceAdvance4 m s p b).1 (fenceAdvance4 m s p b).2 := by
  cases b <;> simp only [fenceAdvance4, fencePotential4] <;> split_ifs <;> omega

private noncomputable def fenceStepChoice4 (m n : ℕ)
    (T : Finpartition (Finset.range (2 * n))) (s p : ℕ) : Bool :=
  if m = 1 then if p = 0 then if s + 1 ∈ T.part s then false else true else true
  else if s + 2 * m + 1 ∈ T.part s then true else false

private noncomputable def fenceToWalkAux4 (m n : ℕ)
    (T : Finpartition (Finset.range (2 * n))) (s p : ℕ) : List Bool :=
  if _hlt : fencePotential4 m s p < 2 * n then
    fenceStepChoice4 m n T s p ::
      fenceToWalkAux4 m n T (fenceAdvance4 m s p (fenceStepChoice4 m n T s p)).1
        (fenceAdvance4 m s p (fenceStepChoice4 m n T s p)).2
  else []
termination_by 2 * n - fencePotential4 m s p
decreasing_by exact Nat.sub_lt_sub_left ‹_› (fencePotential4_lt_advance m s p _)

private lemma fenceToWalkAux4_eq (m n : ℕ) (T : Finpartition (Finset.range (2 * n))) (s p : ℕ) :
    fenceToWalkAux4 m n T s p =
      if fencePotential4 m s p < 2 * n then
        fenceStepChoice4 m n T s p ::
          fenceToWalkAux4 m n T (fenceAdvance4 m s p (fenceStepChoice4 m n T s p)).1
            (fenceAdvance4 m s p (fenceStepChoice4 m n T s p)).2
      else [] := by
  conv_lhs => rw [fenceToWalkAux4]
  split_ifs <;> rfl

private lemma fence_part_of_min4 {m n : ℕ} (_hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T)
    {s : ℕ} (hs : s < 2 * n) (hmin : ∀ x ∈ T.part s, s ≤ x) :
    (Even s → T.part s = fenceCells (m - 1) s ∨ T.part s = fenceCells m s) ∧
      (Odd s → T.part s = fenceCells 1 s) := by
  have hsr := Finset.mem_range.mpr hs; have hpm := T.part_mem.mpr hsr; have hsm := T.mem_part hsr
  have hgeta : ∀ {g a}, T.part s = fenceCells g a → a = s := fun hIa ↦ by
    have := hmin _ (hIa ▸ mem_fenceCells_iff.mpr (Or.inl rfl))
    have := mem_fenceCells_iff.mp (hIa ▸ hsm); omega
  rcases (isWFenceTiling_iff.mp hT) (T.part s) hpm with
      ⟨g, a, ha_ev, hgW, hIa⟩ | ⟨g, a, ha_odd, _, hgW, hIa⟩ <;>
    have has := hgeta hIa <;> simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgW
  · exact ⟨fun _ ↦ by rcases (by omega : g = m - 1 ∨ g = m) with rfl | rfl <;> simp [hIa, has],
      fun hodd ↦ absurd (has ▸ ha_ev) (Nat.not_even_iff_odd.mpr hodd)⟩
  · exact ⟨fun hev ↦ absurd (has ▸ ha_odd) (Nat.not_odd_iff_even.mpr hev),
      fun _ ↦ by rw [hIa, has, show g = 2 by omega]⟩

private lemma fence_part_at_closed4 {m n : ℕ} (hm : 1 ≤ m) (k : ℕ)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T) {F : Finset ℕ}
    (hF : IsClosedFrontier T F) (hsub : Finset.range k ⊆ F) (hkF : k ∉ F) (hk : k < 2 * n) :
    T.part k ∈ T.parts ∧ Disjoint (T.part k) F ∧
      (Even k → T.part k = fenceCells (m - 1) k ∨ T.part k = fenceCells m k) ∧
      (Odd k → T.part k = fenceCells 1 k) := by
  have hkr := Finset.mem_range.mpr hk; have hpm := T.part_mem.mpr hkr
  have hdisj : Disjoint (T.part k) F :=
    ((isClosedFrontier_iff.mp hF).2 (T.part k) hpm).elim
      (fun hs ↦ absurd (hs (T.mem_part hkr)) hkF) id
  have hfp := fence_part_of_min4 hm hT hk fun x hx ↦ by
    by_contra hlt; exact Finset.disjoint_left.mp hdisj hx (hsub (Finset.mem_range.mpr (by omega)))
  exact ⟨hpm, hdisj, hfp.1, hfp.2⟩

private lemma filter_disjoint_union_block4 {N : ℕ} {T : Finpartition (Finset.range N)}
    {F : Finset ℕ} {B : Finset (Finset ℕ)}
    (hB : ∀ J ∈ B, J ∈ T.parts) (hBdisj : ∀ J ∈ B, Disjoint J F) :
    T.parts.filter (fun I ↦ Disjoint I F) =
      B ∪ T.parts.filter (fun I ↦ Disjoint I (F ∪ B.biUnion id)) := by
  ext I; simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_union_right]
  refine ⟨fun ⟨hI, hIdF⟩ ↦ if hIB : I ∈ B then Or.inl hIB else Or.inr ⟨hI, hIdF,
      (Finset.disjoint_biUnion_right _ _ _).mpr fun J hJ ↦
        T.disjoint hI (hB J hJ) (fun heq ↦ hIB (heq ▸ hJ))⟩,
    fun h ↦ h.elim (fun hIB ↦ ⟨hB I hIB, hBdisj I hIB⟩) (fun ⟨hI, hIdF, _⟩ ↦ ⟨hI, hIdF⟩)⟩

private lemma isClosedFrontier_union_block4 {N : ℕ} {T : Finpartition (Finset.range N)}
    {F : Finset ℕ} {B : Finset (Finset ℕ)} (hF : IsClosedFrontier T F)
    (hB : ∀ J ∈ B, J ∈ T.parts) : IsClosedFrontier T (F ∪ B.biUnion id) := by
  rw [isClosedFrontier_iff]
  refine ⟨Finset.union_subset (isClosedFrontier_iff.mp hF).1
      (Finset.biUnion_subset.mpr fun J hJ ↦ T.subset (hB J hJ)), fun I hI ↦ ?_⟩
  rcases (isClosedFrontier_iff.mp hF).2 I hI with hIF | hIdF
  · exact Or.inl (Finset.Subset.trans hIF Finset.subset_union_left)
  · exact if hIB : I ∈ B then
      Or.inl (Finset.Subset.trans (Finset.subset_biUnion_of_mem id hIB) Finset.subset_union_right)
    else Or.inr (Finset.disjoint_union_right.mpr ⟨hIdF,
      (Finset.disjoint_biUnion_right _ _ _).mpr
        fun J hJ ↦ T.disjoint hI (hB J hJ) (fun heq ↦ hIB (heq ▸ hJ))⟩)

private lemma fenceToWalkAux4_ge2_block {m n s p j : ℕ} (hm : 2 ≤ m)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T)
    (hclosed : IsClosedFrontier T (fenceFrontier4 m s p))
    (hev : Even s) (hj : 1 ≤ j) (hj_eq : j = m - 1 ∨ j = m) (hpj : p ≤ j)
    (hs : s < 2 * n) (hTs_mem : T.part s ∈ T.parts) (hTs : T.part s = fenceCells j s) :
    (∀ I ∈ fenceStepTiles4Ge2 s p j, I ∈ T.parts) ∧
      (if p = 0 then s + 2 else s + 2 * p + 2) ≤ 2 * n := by
  have hm1 : m ≠ 1 := by omega
  have htop_j : s + 2 * j + 1 < 2 * n :=
    Finset.mem_range.mp (T.subset hTs_mem (hTs ▸ mem_fenceCells_iff.mpr (Or.inr rfl)))
  have hcl0 : IsClosedFrontier T (fenceFrontier4 m s p ∪ fenceCells j s) :=
    hTs ▸ isClosedFrontier_union hclosed hTs_mem
  by_cases hp0 : p = 0
  · subst hp0
    have hfp1 := fence_part_at_closed4 (by omega) (s + 1) hT hcl0
      (fun x hx ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))).elim
        (fun h ↦ Finset.mem_union_left _ (mem_fenceFrontier4_of_lt h))
        (fun e ↦ e ▸ Finset.mem_union_right _ (mem_fenceCells_iff.mpr (Or.inl rfl))))
      (by simp [fenceFrontier4, mem_fenceCells_iff]; omega) (by omega)
    refine ⟨fun I hI ↦ ?_, by simp only [↓reduceIte]; omega⟩
    simp only [fenceStepTiles4Ge2, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl <;> [exact hTs ▸ hTs_mem; exact (hfp1.2.2.2 hev.add_one) ▸ hfp1.1]
  · have hodd_t : ∀ t : ℕ, Odd (s + 2 * t + 1) := fun t ↦ by
      rcases hev with ⟨k, rfl⟩; exact ⟨k + t, by omega⟩
    have hodd_step : ∀ (q t : ℕ), q < j → q ≠ p - 1 → q ≤ p → t ≤ q →
        (∀ r < q, r ≠ p - 1 → r < t) →
        IsClosedFrontier T (fenceFrontier4 m s p ∪ fenceCells j s ∪
          (Finset.range t).biUnion fun r ↦ fenceCells 1 (s + 2 * r + 1)) →
        fenceCells 1 (s + 2 * q + 1) ∈ T.parts := fun q t hq_lt hq_ne hq_le htq hqt hcl_q ↦ by
      have hfpq := fence_part_at_closed4 (by omega) (s + 2 * q + 1) hT hcl_q
        (fun x hx ↦ by
          rw [Finset.mem_range] at hx
          exact if hxs : x < s then
            Finset.mem_union_left _ (Finset.mem_union_left _ (mem_fenceFrontier4_of_lt hxs))
          else if hx0 : x = s then
            Finset.mem_union_left _ (Finset.mem_union_right _
              (mem_fenceCells_iff.mpr (Or.inl hx0)))
          else if hxF : x = s + 2 ∨ x = s + 2 * p - 1 then
            Finset.mem_union_left _ (Finset.mem_union_left _
              (by rcases hxF with rfl | rfl <;> simp [fenceFrontier4, hp0, hm1]))
          else Finset.mem_union_right _ (Finset.mem_biUnion.mpr <|
            if hpar : (x - s) % 2 = 0 then
              ⟨(x - s - 4) / 2, Finset.mem_range.mpr (hqt _ (by omega) (by omega)),
                mem_fenceCells_iff.mpr (Or.inr (by omega))⟩
            else ⟨(x - s - 1) / 2, Finset.mem_range.mpr (hqt _ (by omega) (by omega)),
                mem_fenceCells_iff.mpr (Or.inl (by omega))⟩))
        (by simp only [Finset.mem_union, fenceFrontier4, hp0, hm1, ↓reduceIte, Finset.mem_range,
              Finset.mem_insert, Finset.mem_singleton, mem_fenceCells_iff, Finset.mem_biUnion]
            rintro ((h | h) | ⟨r, hr, h⟩) <;> omega) (by omega)
      exact (hfpq.2.2.2 (hodd_t q)) ▸ hfpq.1
    have hstep_base : ∀ t ≤ p - 1, (∀ k < t, fenceCells 1 (s + 2 * k + 1) ∈ T.parts) ∧
        IsClosedFrontier T (fenceFrontier4 m s p ∪ fenceCells j s ∪
          (Finset.range t).biUnion fun r ↦ fenceCells 1 (s + 2 * r + 1)) := fun t ↦ by
      induction t with
      | zero => intro _; exact ⟨fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, by simpa using hcl0⟩
      | succ t' iht =>
        intro ht'; rcases iht (by omega) with ⟨ihm, ihcl⟩
        have hmem := hodd_step t' t' (by omega) (by omega) (by omega) le_rfl
          (fun _ hr _ ↦ hr) ihcl
        refine ⟨fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (ihm k) (fun e ↦ e ▸ hmem), ?_⟩
        rw [Finset.range_add_one, Finset.biUnion_insert,
          Finset.union_comm (fenceCells 1 (s + 2 * t' + 1)), ← Finset.union_assoc]
        exact isClosedFrontier_union ihcl hmem
    have hbase := hstep_base (p - 1) le_rfl
    by_cases hpeq : p = j
    · subst hpeq; refine ⟨fun I hI ↦ ?_, by simp only [hp0, ↓reduceIte]; omega⟩
      simp only [fenceStepTiles4Ge2, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.notMem_empty, or_false] at hI
      rcases hI with rfl | ⟨t, ht, rfl⟩ <;>
        [exact hTs ▸ hTs_mem; exact hbase.1 t (Finset.mem_range.mp ht)]
    · have htop_mem := hodd_step p (p - 1) (Nat.lt_of_le_of_ne hpj hpeq) (by omega) le_rfl
        (Nat.sub_le p 1) (fun _ hr _ ↦ by omega) hbase.2
      have htop_end : s + 2 * p + 4 < 2 * n :=
        Finset.mem_range.mp (T.subset htop_mem (mem_fenceCells_iff.mpr (Or.inr rfl)))
      refine ⟨fun I hI ↦ ?_, by simp only [hp0, ↓reduceIte]; omega⟩
      simp only [fenceStepTiles4Ge2, hp0, hpeq, ↓reduceIte, Finset.mem_union,
        Finset.mem_singleton, Finset.mem_image] at hI
      rcases hI with (rfl | ⟨t, ht, rfl⟩) | rfl <;>
        [exact hTs ▸ hTs_mem; exact hbase.1 t (Finset.mem_range.mp ht); exact htop_mem]

private lemma fenceToWalkAux4_ge2_step {m n s p : ℕ} (hm : 2 ≤ m)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T)
    (hclosed : IsClosedFrontier T (fenceFrontier4 m s p)) (hev : Even s) (hpm : p ≤ m)
    (hs : s < 2 * n) (hTs_mem : T.part s ∈ T.parts) (b : Bool) (hbp : b = false → p < m)
    (hFs : T.part s = fenceCells (if b then m else m - 1) s) :
    (∀ I ∈ fenceStepTiles4 m s p b, I ∈ T.parts) ∧
      fencePotential4 m (fenceAdvance4 m s p b).1 (fenceAdvance4 m s p b).2 ≤ 2 * n := by
  have hm1 : m ≠ 1 := by omega
  have hblk := fenceToWalkAux4_ge2_block hm hT hclosed hev (by cases b <;> simp <;> omega)
    (by cases b <;> simp)
    (by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      [exact Nat.le_pred_of_lt (hbp rfl); exact hpm])
    hs hTs_mem hFs
  refine ⟨by cases b <;> simpa [fenceStepTiles4, hm1] using hblk.1, ?_⟩
  have hs'_eq : (fenceAdvance4 m s p b).1 = if p = 0 then s + 2 else s + 2 * p + 2 := by
    cases b <;> simp [fenceAdvance4, hm1] <;> split_ifs <;> rfl
  rw [hs'_eq]; simp only [fencePotential4, hm1, false_and, ↓reduceIte, add_zero]; exact hblk.2

private lemma fenceToWalkAux4_spec {m n : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T) :
    ∀ d s p, 2 * n - fencePotential4 m s p = d →
      (m = 1 → (p = 0 ↔ Even s)) → (2 ≤ m → Even s) → p ≤ m →
      fencePotential4 m s p ≤ 2 * n → IsClosedFrontier T (fenceFrontier4 m s p) →
      let w := fenceToWalkAux4 m n T s p
      IsValidSection4WalkFrom m p ((2 * n - fencePotential4 m s p) / 2) w ∧
        T.parts.filter (fun I ↦ Disjoint I (fenceFrontier4 m s p)) =
          walkToFenceParts4 m s p w := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s p hd h1 h2 hpm hle hclosed; subst hd
    have hcl := isClosedFrontier_iff.mp hclosed
    have hpot_ev : Even (fencePotential4 m s p) := by
      by_cases hm1 : m = 1
      · subst hm1; by_cases hp0 : p = 0
        · subst hp0; simpa [fencePotential4] using (h1 rfl).mp rfl
        · have hodd : Odd s := Nat.not_even_iff_odd.mp fun hs ↦ hp0 ((h1 rfl).mpr hs)
          simpa [fencePotential4, Nat.pos_of_ne_zero hp0] using hodd.add_one
      · simpa [fencePotential4, hm1] using h2 (by omega)
    obtain ⟨r, hr⟩ : ∃ r : ℕ, fencePotential4 m s p + 2 * r = 2 * n := by
      rcases hpot_ev with ⟨k, hk⟩; exact ⟨n - k, by omega⟩
    rw [show (2 * n - fencePotential4 m s p) / 2 = r by omega]
    by_cases hlt : fencePotential4 m s p < 2 * n
    · have hs_lt : s < 2 * n := by dsimp only [fencePotential4] at hlt; split_ifs at hlt <;> omega
      have hfp := fence_part_at_closed4 hm s hT hclosed (range_subset_fenceFrontier4 m s p)
        not_mem_fenceFrontier4_self hs_lt
      have step_from : ∀ (b : Bool), fenceStepChoice4 m n T s p = b → (b = false → p < m) →
          (∀ I ∈ fenceStepTiles4 m s p b, I ∈ T.parts) →
          fencePotential4 m (fenceAdvance4 m s p b).1 (fenceAdvance4 m s p b).2 ≤ 2 * n →
          IsValidSection4WalkFrom m p r (fenceToWalkAux4 m n T s p) ∧
            T.parts.filter (fun I ↦ Disjoint I (fenceFrontier4 m s p)) =
              walkToFenceParts4 m s p (fenceToWalkAux4 m n T s p) := by
        intro b hbc hbp hB hle'
        have hadv := fenceAdvance4_inv hm b ⟨h1, h2, hpm⟩ hbp
        have hfront := fenceFrontier4_union_step (s := s) hm b hpm hbp
        have hih := ih (2 * n - fencePotential4 m (fenceAdvance4 m s p b).1
            (fenceAdvance4 m s p b).2) (by rw [hadv.2.2.2.1]; omega) _ _ rfl hadv.1 hadv.2.1
          hadv.2.2.1 hle' (hfront ▸ isClosedFrontier_union_block4 hclosed hB)
        rw [show (2 * n - fencePotential4 m (fenceAdvance4 m s p b).1
            (fenceAdvance4 m s p b).2) / 2 = r - (p + 1) by rw [hadv.2.2.2.1]; omega] at hih
        have hfilt := filter_disjoint_union_block4 hB
          (fenceStepTiles4_properties hm b ⟨h1, h2, hpm⟩ hbp).2.1
        rw [hfront] at hfilt; rw [fenceToWalkAux4_eq, ite_eq_left_iff.mpr (fun h ↦ (h hlt).elim),
          hbc]; refine ⟨?_, by rw [hfilt, walkToFenceParts4, hih.2]⟩
        cases b
        · exact (isValidSection4WalkFrom_cons_false m p r _).mpr
            ⟨hbp rfl, by omega, by simpa [hadv.2.2.2.2.1] using hih.1⟩
        · exact (isValidSection4WalkFrom_cons_true m p r _).mpr
            ⟨hpm, by omega, by simpa [hadv.2.2.2.2.1] using hih.1⟩
      by_cases hm1 : m = 1
      · subst hm1; have hp0_ev : p = 0 ↔ Even s := h1 rfl
        by_cases hp0 : p = 0
        · subst hp0; have hev := hp0_ev.mp rfl
          rcases hfp.2.2.1 hev with hF0 | hF1
          · have hs1 : s + 1 ∈ T.part s := by rw [hF0, mem_fenceCells_iff]; omega
            have htop := Finset.mem_range.mp (T.subset hfp.1 hs1)
            exact step_from false (by simp [fenceStepChoice4, hs1]) (fun _ ↦ by omega)
              (fun I hI ↦ by
                simp only [fenceStepTiles4, ↓reduceIte, Finset.mem_singleton] at hI
                exact hI ▸ hF0 ▸ hfp.1)
              (by simp [fenceAdvance4, fencePotential4]; rcases hev with ⟨k, rfl⟩; omega)
          · have hs1 : s + 1 ∉ T.part s := by rw [hF1, mem_fenceCells_iff]; omega
            exact step_from true (by simp [fenceStepChoice4, hs1]) (fun h ↦ by cases h)
              (fun I hI ↦ by
                simp only [fenceStepTiles4, ↓reduceIte, Finset.mem_singleton] at hI
                exact hI ▸ hF1 ▸ hfp.1)
              (by simp [fenceAdvance4, fencePotential4]; rcases hev with ⟨k, rfl⟩; omega)
        · have hp1 : p = 1 := by omega
          subst hp1
          have hodd : Odd s := Nat.not_even_iff_odd.mp fun hs ↦ one_ne_zero (hp0_ev.mpr hs)
          have hFs : T.part s = fenceCells 1 s := hfp.2.2.2 hodd
          have hs1_lt : s + 1 < 2 * n := by simp [fencePotential4] at hlt; omega
          have hfp1 := fence_part_at_closed4 le_rfl (s + 1) hT
            (hFs ▸ isClosedFrontier_union hclosed hfp.1)
            (fun x hx ↦ (lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))).elim
              (fun h ↦ Finset.mem_union_left _ (mem_fenceFrontier4_of_lt h))
              (fun e ↦ e ▸ Finset.mem_union_right _ (mem_fenceCells_iff.mpr (Or.inl rfl))))
            (by simp [fenceFrontier4, mem_fenceCells_iff]) hs1_lt
          have hF1 : T.part (s + 1) = fenceCells 1 (s + 1) :=
            (hfp1.2.2.1 hodd.add_one).resolve_left fun h0 ↦ absurd (Finset.mem_union_left _
                (by simp [fenceFrontier4]) : s + 2 ∈ fenceFrontier4 1 s 1 ∪ fenceCells 1 s)
              (Finset.disjoint_left.mp hfp1.2.1 (by rw [h0, mem_fenceCells_iff]; omega))
          have htop := Finset.mem_range.mp (T.subset hfp1.1 (hF1 ▸ mem_fenceCells_iff.mpr
            (Or.inr rfl)))
          rcases hodd with ⟨k_odd, rfl⟩
          exact step_from true (by simp [fenceStepChoice4]) (fun h ↦ by cases h) (fun I hI ↦ by
            simp only [fenceStepTiles4, one_ne_zero, ↓reduceIte, Finset.mem_insert,
              Finset.mem_singleton] at hI
            rcases hI with rfl | rfl <;> [exact hFs ▸ hfp.1; exact hF1 ▸ hfp1.1])
            (by simp [fenceAdvance4, fencePotential4]; omega)
      · have hm2 : 2 ≤ m := by omega
        have hev := h2 hm2
        by_cases htop_m : s + 2 * m + 1 ∈ T.part s
        · have hFs : T.part s = fenceCells m s := (hfp.2.2.1 hev).elim
            (fun h ↦ by exfalso; rw [h, mem_fenceCells_iff] at htop_m; omega) id
          have hstep := fenceToWalkAux4_ge2_step hm2 hT hclosed hev hpm hs_lt hfp.1 true
            (fun h ↦ by cases h) (by simpa using hFs)
          exact step_from true (by simp [fenceStepChoice4, hm1, htop_m]) (fun h ↦ by cases h)
            hstep.1 hstep.2
        · have hFs : T.part s = fenceCells (m - 1) s := (hfp.2.2.1 hev).elim id
            fun h ↦ (htop_m (h ▸ mem_fenceCells_iff.mpr (Or.inr rfl))).elim
          have hpm_strict : p < m := by
            by_contra hge; have hpeq : p = m := le_antisymm hpm (Nat.le_of_not_lt hge)
            have hmem2 : s + 2 * (m - 1) + 1 ∈ fenceFrontier4 m s p := Finset.mem_union_right _ <|
              by rw [hpeq]; simp [show m ≠ 0 by omega, hm1]; omega
            exact Finset.disjoint_left.mp hfp.2.1 (hFs ▸ mem_fenceCells_iff.mpr (Or.inr rfl)) hmem2
          have hstep := fenceToWalkAux4_ge2_step hm2 hT hclosed hev hpm hs_lt hfp.1 false
            (fun _ ↦ hpm_strict) (by simpa using hFs)
          exact step_from false (by simp [fenceStepChoice4, hm1, htop_m]) (fun _ ↦ hpm_strict)
            hstep.1 hstep.2
    · have hp_eq : s = 2 * n ∧ p = 0 := by
        by_cases hp0 : p = 0
        · simp only [fencePotential4, hp0, Nat.lt_irrefl, and_false, ↓reduceIte,
            add_zero] at hlt hle; exact ⟨by omega, hp0⟩
        · have := Finset.mem_range.mp (hcl.1 (show s + 2 ∈ fenceFrontier4 m s p by
            by_cases hm1 : m = 1 <;> simp [fenceFrontier4, hp0, hm1]))
          simp only [fencePotential4] at hlt; split_ifs at hlt <;> omega
      rcases hp_eq with ⟨rfl, rfl⟩
      have hr0 : r = 0 := by simp [fencePotential4] at hr; omega
      subst hr0; rw [show fenceToWalkAux4 m n T (2 * n) 0 = [] by
        rw [fenceToWalkAux4_eq]; simp [fencePotential4]]
      have hfilt : T.parts.filter (fun I ↦ Disjoint I (fenceFrontier4 m (2 * n) 0)) = ∅ := by
        ext I; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hI, hId⟩; rcases T.nonempty_of_mem_parts hI with ⟨x, hx⟩
        exact Finset.disjoint_left.mp hId hx (mem_fenceFrontier4_of_lt
          (Finset.mem_range.mp (T.subset hI hx)))
      exact ⟨(isValidSection4WalkFrom_nil m 0 0).mpr ⟨rfl, rfl⟩,
        by simp [walkToFenceParts4, hfilt]⟩

private lemma head_mem_fenceStepTiles4 {m s p : ℕ} (b : Bool) :
    fenceCells (if b then m else m - 1) s ∈ fenceStepTiles4 m s p b := by
  by_cases hm1 : m = 1 <;> cases b <;> by_cases hp0 : p = 0 <;>
    simp [fenceStepTiles4, fenceStepTiles4Ge2, hm1, hp0]

private lemma mem_fenceStepTiles4_of_self {m s p : ℕ} (b : Bool) {I : Finset ℕ}
    (hI : I ∈ fenceStepTiles4 m s p b) (hsI : s ∈ I) :
    I = fenceCells (if b then m else m - 1) s := by
  by_cases hm1 : m = 1
  · subst hm1; cases b
    · simpa [fenceStepTiles4] using hI
    · by_cases hp0 : p = 0
      · simpa [fenceStepTiles4, hp0] using hI
      · simp only [fenceStepTiles4, ↓reduceIte, hp0, Finset.mem_insert,
          Finset.mem_singleton] at hI
        rcases hI with rfl | rfl <;> [simp; exact absurd (mem_fenceCells_iff.mp hsI) (by omega)]
  · have hI' : I ∈ fenceStepTiles4Ge2 s p (if b then m else m - 1) := by
      cases b <;> simpa [fenceStepTiles4, hm1] using hI
    by_cases hp0 : p = 0
    · simp only [fenceStepTiles4Ge2, hp0, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hI'
      rcases hI' with rfl | rfl <;> [rfl; exact absurd (mem_fenceCells_iff.mp hsI) (by omega)]
    · rcases fenceStepTiles4Ge2_mem_elim hp0 hI' with rfl | ⟨_, _, _, rfl⟩ <;>
        [rfl; exact absurd (mem_fenceCells_iff.mp hsI) (by omega)]

private lemma walkToFenceParts4_inj {m : ℕ} (hm : 1 ≤ m) (w₁ : List Bool) :
    ∀ s p n₁ n₂ (w₂ : List Bool), (m = 1 → (p = 0 ↔ Even s)) → (2 ≤ m → Even s) → p ≤ m →
      IsValidSection4WalkFrom m p n₁ w₁ → IsValidSection4WalkFrom m p n₂ w₂ →
      walkToFenceParts4 m s p w₁ = walkToFenceParts4 m s p w₂ → w₁ = w₂ := by
  have hnil : ∀ s p b ws, walkToFenceParts4 m s p [] = walkToFenceParts4 m s p (b :: ws) →
      False := fun s p b ws h ↦ by
    have : fenceCells (if b then m else m - 1) s ∈ walkToFenceParts4 m s p [] :=
      h ▸ Finset.mem_union_left _ (head_mem_fenceStepTiles4 b)
    simp [walkToFenceParts4] at this
  induction w₁ with
  | nil => intro s p _ _ w₂ _ _ _ _ _ heq
           cases w₂ with | nil => rfl | cons b ws => exact (hnil s p b ws heq).elim
  | cons b₁ ws₁ ih =>
    intro s p n₁ n₂ w₂ h1 h2 hpm hw₁ hw₂ heq
    cases w₂ with
    | nil => exact (hnil s p b₁ ws₁ heq.symm).elim
    | cons b₂ ws₂ =>
      have hbp : ∀ {b n ws}, IsValidSection4WalkFrom m p n (b :: ws) → b = false → p < m := by
        rintro _ _ _ hws rfl; exact ((isValidSection4WalkFrom_cons_false m p _ _).mp hws).1
      have htail : ∀ (b : Bool) {n : ℕ} {ws : List Bool},
          IsValidSection4WalkFrom m p n (b :: ws) →
          IsValidSection4WalkFrom m (fenceAdvance4 m s p b).2 (n - (p + 1)) ws := by
        intro b n ws hws; rw [(fenceAdvance4_inv hm b ⟨h1, h2, hpm⟩ (hbp hws)).2.2.2.2.1]
        cases b <;> [exact ((isValidSection4WalkFrom_cons_false m p _ _).mp hws).2.2;
          exact ((isValidSection4WalkFrom_cons_true m p _ _).mp hws).2.2]
      have hadv₁ := fenceAdvance4_inv hm b₁ ⟨h1, h2, hpm⟩ (hbp hw₁)
      have hw₁' := htail b₁ hw₁; have hw₂' := htail b₂ hw₂
      have hb_eq : b₁ = b₂ := by
        have hmem : fenceCells (if b₁ then m else m - 1) s ∈
            walkToFenceParts4 m s p (b₂ :: ws₂) :=
          heq ▸ Finset.mem_union_left _ (head_mem_fenceStepTiles4 b₁)
        rcases Finset.mem_union.mp hmem with hstep | htail_mem
        · have htop : s + 2 * (if b₁ then m else m - 1) + 1 ∈
              fenceCells (if b₂ then m else m - 1) s :=
            (mem_fenceStepTiles4_of_self b₂ hstep (mem_fenceCells_iff.mpr (Or.inl rfl))) ▸
              mem_fenceCells_iff.mpr (Or.inr rfl)
          simp only [mem_fenceCells_iff] at htop
          cases b₁ <;> cases b₂ <;> simp at htop ⊢ <;> omega
        · have hadv₂ := fenceAdvance4_inv hm b₂ ⟨h1, h2, hpm⟩ (hbp hw₂)
          have hspec₂ := walkToFenceParts4_spec hm ws₂ _ _ (n₂ - (p + 1)) hadv₂.1 hadv₂.2.1
            hadv₂.2.2.1 hw₂'
          exact (Finset.disjoint_left.mp (hspec₂.2.1 _ htail_mem)
            (mem_fenceCells_iff.mpr (Or.inl rfl))
            (mem_fenceFrontier4_of_lt hadv₂.2.2.2.2.2)).elim
      subst hb_eq
      have hdisj : ∀ {n ws}, IsValidSection4WalkFrom m p n (b₁ :: ws) →
          Disjoint (fenceStepTiles4 m s p b₁) (walkToFenceParts4 m
            (fenceAdvance4 m s p b₁).1 (fenceAdvance4 m s p b₁).2 ws) := fun hws ↦ by
        rw [Finset.disjoint_left]; intro J hJ hJmem
        have hbp' := hbp hws; have hadvb := fenceAdvance4_inv hm b₁ ⟨h1, h2, hpm⟩ hbp'
        have hspec := walkToFenceParts4_spec hm _ _ _ (_ - (p + 1)) hadvb.1 hadvb.2.1
          hadvb.2.2.1 (htail b₁ hws)
        have hsub : J ⊆ fenceFrontier4 m (fenceAdvance4 m s p b₁).1 (fenceAdvance4 m s p b₁).2 :=
          (fenceFrontier4_union_step (s := s) hm b₁ hpm hbp') ▸
            Finset.Subset.trans (Finset.subset_biUnion_of_mem id hJ) Finset.subset_union_right
        rcases (fenceStepTiles4_properties hm b₁ ⟨h1, h2, hpm⟩ hbp').1 J hJ with ⟨x, hxJ⟩
        exact Finset.disjoint_left.mp (Disjoint.mono_right hsub (hspec.2.1 J hJmem)) hxJ hxJ
      have htail_eq := congrArg (fun S ↦ S \ fenceStepTiles4 m s p b₁) heq
      dsimp only [walkToFenceParts4] at htail_eq
      rw [Finset.union_sdiff_cancel_left (hdisj hw₁), Finset.union_sdiff_cancel_left (hdisj hw₂)]
        at htail_eq
      congr 1; exact ih _ _ (n₁ - (p + 1)) (n₂ - (p + 1)) ws₂ hadv₁.1 hadv₁.2.1 hadv₁.2.2.1
        hw₁' hw₂' htail_eq

private lemma fenceToWalkAux4_zero {m n : ℕ} (hm : 1 ≤ m)
    {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T) :
    IsValidSection4Walk m n (fenceToWalkAux4 m n T 0 0) ∧
      T.parts = walkToFenceParts4 m 0 0 (fenceToWalkAux4 m n T 0 0) := by
  have hspec := fenceToWalkAux4_spec hm hT (2 * n) 0 0 (by simp [fencePotential4])
    (by simp) (by simp) (Nat.zero_le m) (by simp [fencePotential4])
    (by rw [isClosedFrontier_iff]; simp [fenceFrontier4])
  exact ⟨isValidSection4Walk_iff.mpr (by simpa [fencePotential4] using hspec.1),
    by simpa [fenceFrontier4] using hspec.2⟩

private noncomputable def fenceTilingEquivWalk4 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T' } ≃
      { w : List Bool // IsValidSection4Walk m n w } where
  toFun T := ⟨fenceToWalkAux4 m n T.1 0 0, (fenceToWalkAux4_zero hm T.2).1⟩
  invFun w := ⟨walkToFencePartition4 hm w.1 w.2, walkToFencePartition4_isWFence hm w.1 w.2⟩
  left_inv T := Subtype.ext (Finpartition.ext
    (by rw [walkToFencePartition4_parts, ← (fenceToWalkAux4_zero hm T.2).2]))
  right_inv w := Subtype.ext <| by
    have h0 := fenceToWalkAux4_zero hm (walkToFencePartition4_isWFence hm w.1 w.2)
    exact walkToFenceParts4_inj hm _ 0 0 n n w.1 (by simp) (by simp) (Nat.zero_le m)
      (isValidSection4Walk_iff.mp h0.1) (isValidSection4Walk_iff.mp w.2)
      (by rw [← h0.2, walkToFencePartition4_parts])

end FenceWalkBijection4

/-! ### Mixed `(m + 1, m + 2)`-Metatile Enumeration -/

section MixedMetatileEnumeration4

/-- Explicit bijection between `Cc`-headed mixed `(m + 1, m + 2)`-comb
metatiles of length `n + 2 * m + 3` (`1 ≤ m`, `n ≥ 0`) and `{-2, m - 1, m}`-fence tilings of an
`n`-board (`Finset.range (2 * n)`). -/
noncomputable def ccHeadedMixedMetatilesEquivWFenceTilings4 {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    { T : Finpartition (Finset.range (2 * (n + 2 * m + 3))) //
        IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) T ∧
          combCells 2 0 (m + 2) ∈ T.parts } ≃
      { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T' } :=
  (mixedCombMetatileToWalkEquiv hm n).trans (fenceTilingEquivWalk4 hm n).symm

private lemma slotSwap_mem_zero_iff_one4 {m l : ℕ} (T : Finpartition (Finset.range (2 * l))) :
    combCells 2 0 (m + 2) ∈ (slotSwapPartition T).parts ↔ combCells 2 1 (m + 2) ∈ T.parts := by
  rw [parts_slotSwapPartition, Finset.mem_image]
  refine ⟨fun ⟨I, hI, hIeq⟩ ↦ ?_, fun hC1 ↦ ⟨combCells 2 1 (m + 2), hC1,
    by rw [image_slotSwap_combCells, show slotSwap 1 = 0 by decide]⟩⟩
  have hinv := congrArg (Finset.image slotSwap) hIeq
  have hinv' : (I.image slotSwap).image slotSwap = I := by
    ext x; simp [Finset.mem_image, slotSwap_slotSwap]
  rw [hinv', image_slotSwap_combCells, show slotSwap 0 = 1 by decide] at hinv; rwa [← hinv]

/-- Explicit `2`-to-`1` equivalence partitioning all mixed `(m + 1, m + 2)`-comb metatiles of
length `n + 2 * m + 3` (`1 ≤ m`, `n ≥ 0`) into slot-swapped pairs indexed by
`Bool × wFenceTilings {-2, m - 1, m} n`. -/
noncomputable def boolProdWFenceTilingsEquivAdjacentMixed {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Bool × { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) T' } ≃
      { T : Finpartition (Finset.range (2 * (n + 2 * m + 3))) //
        IsMixedCombMetatile (m + 1) (m + 2) (n + 2 * m + 3) T } where
  toFun p :=
    let T₀ := (ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).symm p.2
    if p.1 then ⟨slotSwapPartition T₀.1, isMixedCombMetatile_slotSwapPartition_iff.mpr T₀.2.1⟩
    else ⟨T₀.1, T₀.2.1⟩
  invFun T := by
    classical
    exact if hC0 : combCells 2 0 (m + 2) ∈ T.1.parts then
      (false, ccHeadedMixedMetatilesEquivWFenceTilings4 hm n ⟨T.1, T.2, hC0⟩)
    else
      (true, ccHeadedMixedMetatilesEquivWFenceTilings4 hm n ⟨slotSwapPartition T.1,
        isMixedCombMetatile_slotSwapPartition_iff.mpr T.2, (slotSwap_mem_zero_iff_one4 T.1).mpr
          (((mixedCombMetatile_succ_add_two_start_end hm T.2).2.1).elim
            (fun h ↦ (hC0 h.1).elim) (·.2))⟩)
  left_inv p := by
    classical
    rcases p with ⟨b, T'⟩; let T₀ := (ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).symm T'
    cases b with
    | false =>
      dsimp only
      have hT₀ : combCells 2 0 (m + 2) ∈
          ((ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).symm T').1.parts := T₀.2.2
      simp only [Bool.false_eq_true, ↓reduceIte, eq_true hT₀, ↓reduceDIte]
      exact Prod.ext rfl ((ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).apply_symm_apply T')
    | true =>
      dsimp only; simp only [↓reduceIte]
      have hnot0 : combCells 2 0 (m + 2) ∉ (slotSwapPartition T₀.1).parts := by
        intro h0; have h1 := (slotSwap_mem_zero_iff_one4 T₀.1).mp h0
        have hinj : ∀ {a}, combCells 2 a (m + 1) ∈ T₀.1.parts →
            combCells 2 a (m + 2) ∈ T₀.1.parts → False := fun ha hc ↦ by
          have := (combCells_inj (by omega) (by omega) (by omega) (T₀.1.eq_of_mem_parts ha hc
            (start_mem_combCells (by omega)) (start_mem_combCells (by omega)))).2; omega
        rcases (mixedCombMetatile_succ_add_two_start_end hm T₀.2.1).2.1 with
          ⟨_, hc1⟩ | ⟨hc0, _⟩ <;> [exact hinj hc1 h1; exact hinj hc0 T₀.2.2]
      dsimp only [T₀] at hnot0; simp only [eq_false hnot0, ↓reduceDIte]
      exact Prod.ext rfl <| ((ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).eq_symm_apply).mp
        (Subtype.ext (slotSwapPartition_slotSwapPartition T₀.1))
  right_inv T := by
    classical
    dsimp only; by_cases hC0 : combCells 2 0 (m + 2) ∈ T.1.parts
    · simp only [eq_true hC0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      apply Subtype.ext; dsimp only
      exact congrArg Subtype.val
        ((ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).symm_apply_apply ⟨T.1, T.2, hC0⟩)
    · simp only [eq_false hC0, ↓reduceDIte, ↓reduceIte]
      have hval := congrArg Subtype.val
        ((ccHeadedMixedMetatilesEquivWFenceTilings4 hm n).symm_apply_apply ⟨slotSwapPartition T.1,
          isMixedCombMetatile_slotSwapPartition_iff.mpr T.2, (slotSwap_mem_zero_iff_one4 T.1).mpr
            (((mixedCombMetatile_succ_add_two_start_end hm T.2).2.1).elim
              (fun h ↦ (hC0 h.1).elim) (·.2))⟩)
      apply Subtype.ext; dsimp only at hval ⊢; rw [hval, slotSwapPartition_slotSwapPartition]

/-- Enumeration of mixed `(m + 1, m + 2)`-comb metatiles: for
all `m ≥ 0` and `l ≥ 2 * m + 3`, `mixedCombMetatileCount (m + 1) (m + 2) l` equals
`2 * P_{l - 2m - 3}^{\{-2, m - 1, m\}}`. -/
theorem mixedCombMetatileCount_succ_add_two (m : ℕ) {l : ℕ} (hl : 2 * m + 3 ≤ l) :
    mixedCombMetatileCount (m + 1) (m + 2) l =
      2 * restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 2 * m - 3) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [zero_add, mixedCombMetatileCount_one_add_two 0 (by omega),
      show ((l : ℤ) - 1) = ((l - 1 : ℕ) : ℤ) by omega,
      show ((l : ℤ) - 2 * ((0 : ℕ) : ℤ) - 3) = ((l - 3 : ℕ) : ℤ) by omega,
      show ({-2, ((0 : ℕ) : ℤ) - 1, ((0 : ℕ) : ℤ)} : Set ℤ) = {-2, -1, 0} by ext x; simp,
      Nat.cast_zero, restrictedPermCount_neg_two_neg_one_zero,
      restrictedPermCount_neg_two_neg_one_zero]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n + 2 * m + 3 := ⟨l - (2 * m + 3), by omega⟩
    rw [mixedCombMetatileCount_def,
      ← Fintype.card_coe (mixedCombMetatiles (m + 1) (m + 2) (n + 2 * m + 3)),
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_mixedCombMetatiles),
      ← Fintype.card_congr (boolProdWFenceTilingsEquivAdjacentMixed hm n), Fintype.card_prod,
      Fintype.card_bool, ← Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_wFenceTilings),
      Fintype.card_coe, card_wFenceTilings_eq_restrictedPermCount,
      show ((n + 2 * m + 3 : ℕ) : ℤ) - 2 * m - 3 = (n : ℤ) by omega]

end MixedMetatileEnumeration4

/-! ### Concrete Non-Vacuity and Sharpness Checks -/

section Witnesses

/-- Non-vacuity witness at `m = 1`: `P_3^{\{-2, 0, 1\}} = 2`, giving
`mixedCombMetatileCount 2 3 5 = 2` and `mixedCombMetatileCount 2 3 8 = 4`, with distinct explicit
`Cc`-headed metatile and `{-2, 0, 1}`-fence realizations for `[false, false, false]` and
`[true, true]`. -/
theorem adjacentFences_witness_one :
    mixedCombMetatileCount (1 + 1) (1 + 2) 5 = 2 ∧
      restrictedPermCount ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) 3 = 2 ∧
      mixedCombMetatileCount (1 + 1) (1 + 2) 8 = 4 ∧
      ∃ (T₀ T₁ : Finpartition (Finset.range (2 * 8)))
        (T₀' T₁' : Finpartition (Finset.range (2 * 3)))
        (h₀ : IsMixedCombMetatile 2 3 8 T₀ ∧ combCells 2 0 3 ∈ T₀.parts)
        (h₁ : IsMixedCombMetatile 2 3 8 T₁ ∧ combCells 2 0 3 ∈ T₁.parts)
        (h₀' : IsWFenceTiling ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) T₀')
        (h₁' : IsWFenceTiling ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) T₁'),
        ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 1) 3 ⟨T₀, h₀⟩ = ⟨T₀', h₀'⟩ ∧
          ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 1) 3 ⟨T₁, h₁⟩ =
            ⟨T₁', h₁'⟩ ∧ T₀ ≠ T₁ := by
  have hp3 : restrictedPermCount ({-2, (1 : ℤ) - 1, (1 : ℤ)} : Set ℤ) 3 = 2 := by
    simpa [show (1 : ℤ) - 1 = 0 by decide] using restrictedPermCount_neg_two_zero_one_three.1
  let e := mixedCombMetatileToWalkEquiv (by omega : 1 ≤ 1) 3
  let T₀ := e.symm ⟨[false, false, false], by simp⟩; let T₁ := e.symm ⟨[true, true], by simp⟩
  have hne : T₀.1 ≠ T₁.1 := fun h ↦ by
    have := congrArg (fun x ↦ (e x).1) (Subtype.ext h : T₀ = T₁); simp [T₀, T₁] at this
  exact ⟨mixedCombMetatileCount_succ_add_two_min (by omega : 1 ≤ 1), hp3,
    by rw [mixedCombMetatileCount_succ_add_two 1 (by omega),
        show ((8 : ℕ) : ℤ) - 2 * ((1 : ℕ) : ℤ) - 3 = 3 by decide,
        show ((1 : ℕ) : ℤ) = 1 by rfl, hp3],
    T₀.1, T₁.1, (ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 1) 3 T₀).1,
    (ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 1) 3 T₁).1,
    T₀.2, T₁.2, _, _, rfl, rfl, hne⟩

/-- Non-vacuity witness at `m = 2`: `P_3^{\{-2, 1, 2\}} = 1`, so
`mixedCombMetatileCount 3 4 10 = 2`, realized explicitly via `[false, false]`. -/
theorem adjacentFences_witness_two :
    restrictedPermCount ({-2, (2 : ℤ) - 1, (2 : ℤ)} : Set ℤ) 3 = 1 ∧
      mixedCombMetatileCount (2 + 1) (2 + 2) 10 = 2 ∧
      ∃ (T : Finpartition (Finset.range (2 * 10))) (T' : Finpartition (Finset.range (2 * 3)))
        (hT : IsMixedCombMetatile 3 4 10 T ∧ combCells 2 0 4 ∈ T.parts)
        (hT' : IsWFenceTiling ({-2, (2 : ℤ) - 1, (2 : ℤ)} : Set ℤ) T'),
        ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 2) 3 ⟨T, hT⟩ = ⟨T', hT'⟩ := by
  have hp3 : restrictedPermCount ({-2, (2 : ℤ) - 1, (2 : ℤ)} : Set ℤ) 3 = 1 := by
    rw [show (2 : ℤ) - 1 = 1 by decide, show ({-2, 1, (2 : ℤ)} : Set ℤ) =
        {x : ℤ | -x ∈ ({-2, -1, 2} : Set ℤ)} by ext x; simp; omega, restrictedPermCount_neg_eq]
    exact restrictedPermCount_neg_two_neg_one_two_three.1
  let T := (mixedCombMetatileToWalkEquiv (by omega : 1 ≤ 2) 3).symm ⟨[false, false], by simp⟩
  exact ⟨hp3, by rw [mixedCombMetatileCount_succ_add_two 2 (by omega),
      show ((10 : ℕ) : ℤ) - 2 * ((2 : ℕ) : ℤ) - 3 = 3 by decide,
      show ((2 : ℕ) : ℤ) = 2 by rfl, hp3],
    T.1, (ccHeadedMixedMetatilesEquivWFenceTilings4 (by omega : 1 ≤ 2) 3 T).1, T.2, _, rfl⟩

/-- Sharpness witness for `2 * m + 3 ≤ l` in `mixedCombMetatileCount_succ_add_two`: for every
`1 ≤ m`, at `l = 2 * m + 2`, `mixedCombMetatileCount (m + 1) (m + 2) (2 * m + 2) = 0 ≠ 2`. -/
theorem adjacentFences_sharpness {m : ℕ} (hm : 1 ≤ m) :
    mixedCombMetatileCount (m + 1) (m + 2) (2 * m + 2) = 0 ∧
      mixedCombMetatileCount (m + 1) (m + 2) (2 * m + 2) ≠
        2 * restrictedPermCount ({-2, (m : ℤ) - 1, (m : ℤ)} : Set ℤ) 0 := by
  have h0 := mixedCombMetatileCount_succ_add_two_eq_zero_of_lt hm (by omega : 2 * m + 2 < 2 * m + 3)
  exact ⟨h0, by rw [h0, restrictedPermCount_zero]; decide⟩

end Witnesses

end Papers.arxiv_2107_02589
