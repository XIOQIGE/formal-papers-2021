module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, János Pach, Dömötör
   Pálvölgyi, "Exchange properties of finite set-systems", arXiv:2103.14358v3,
   https://arxiv.org/abs/2103.14358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2103_14358.Basic

import Mathlib.Tactic.Positivity

/-!
# The Adiprasito–Avvakumov–Karasev Grid Set-System Construction (under standard Lean axioms)

This module formalizes the grid set-system construction of Adiprasito, Avvakumov, and Karasev on a
partitioned `t × s` ground set (`Fin t × Fin s` and `Fin (t * s)`) inside
`namespace Papers.arxiv_2103_14358`, proving under standard Lean axioms that it forms an AAK
set-system of exact rank `s + (t - 1)` and exact cardinality
`(t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1)`, deriving the strict base-2 logarithmic
upper bound for `aakMinCard`, and establishing the sharp `s > 4` versus `s ≤ 4` dichotomy for
directed exchange.

## Main declarations (in `Papers.arxiv_2103_14358`)

1. **Grid construction (`aakGridSlice`, `aakGridFamily`, `aakFinFamily`)**:
   - `aakGridSlice`, `aakGridSlice_def`, `mem_aakGridSlice_iff`.
   - `aakGridFamily`, `aakGridFamily_def`, `mem_aakGridFamily_iff_exists_slice`,
     `mem_aakGridFamily_iff`, `subset_aakGridFamily_of_slice`.
   - `aakFinFamily`, `aakFinFamily_def`, `mem_aakFinFamily_iff_map`, `mem_aakFinFamily_iff`,
     `card_aakFinFamily`, `setSystemRank_aakFinFamily_eq`.
2. **AAK system verification and exact rank**:
   - `isLowerSet_aakGridSlice`, `isLowerSet_aakGridFamily`, `isLowerSet_aakFinFamily`.
   - `isAtomicFamily_aakGridFamily`, `isAtomicFamily_aakFinFamily`.
   - `hasAAKExchange_aakGridFamily`, `hasAAKExchange_aakFinFamily`,
     `hasWeakExchange_aakGridFamily`, `hasWeakExchange_aakFinFamily`.
   - `isAAKSystem_aakGridFamily`, `isAAKSystem_aakFinFamily`.
   - `setSystemRank_aakGridSlice`, `setSystemRank_aakGridFamily`, `setSystemRank_aakFinFamily`.
3. **Exact cardinality formula and base-2 logarithmic upper bound**:
   - `add_one_mul_sub_one_lt_mul_two_pow`, `add_one_mul_sub_one_le_mul_two_pow`,
     `card_aakGridSlice`, `card_aakGridFamily`, `card_aakFinFamily_eq_formula`,
     `card_aakGridFamily_real`.
   - `card_aakGridFamily_lt_two_rpow`, `card_aakFinFamily_lt_two_rpow`,
     `aakMinCard_mul_le`, `aakMinCard_mul_comm_le`.
4. **Directed-exchange dichotomy (`s > 4` vs `s ≤ 4`) and linear-rank regime**:
   - `exists_disjoint_aakGridFamily_card_lt_not_insert`,
     `not_hasDirectedExchange_aakGridFamily`, `not_hasDirectedExchange_aakFinFamily`.
   - `hasDirectedExchange_aakGridFamily_of_le_one`,
     `hasDirectedExchange_aakGridFamily_of_le_four`, `hasDirectedExchange_aakGridFamily_iff`,
     `hasDirectedExchange_aakGridFamily_iff_eq_one_or_le_four`,
     `hasDirectedExchange_aakFinFamily_iff`,
     `hasDirectedExchange_aakFinFamily_iff_eq_one_or_le_four`.
   - `mul_le_four_mul_setSystemRank_aakGridFamily`, `setSystemRank_aakGridFamily_le_mul`,
     `two_rpow_mul_div_four_le_card_aakGridFamily`, `card_aakGridFamily_le_two_pow_mul`,
     `card_aakGridFamily_real_le_two_pow_mul`, `aakGridFamily_small_part_regime`.

## Source correspondence

From `main.tex` (`arXiv:2103.14358v3`):

* Section 1 (``, lines 117–123): `aakGridSlice`, `aakGridFamily`, `aakFinFamily`,
  `isAtomicFamily_aakGridFamily`, `isLowerSet_aakGridFamily`, `hasAAKExchange_aakGridFamily`,
  `isAAKSystem_aakGridFamily`, `isAAKSystem_aakFinFamily`.
* Section 1 (lines 124–125): `add_one_mul_sub_one_le_mul_two_pow`, `card_aakGridFamily`,
  `card_aakGridFamily_real`, `card_aakGridFamily_lt_two_rpow`, `aakMinCard_mul_le`,
  `aakMinCard_mul_comm_le`.
* Section 1 (lines 180–185): `setSystemRank_aakGridFamily`,
  `exists_disjoint_aakGridFamily_card_lt_not_insert`, `not_hasDirectedExchange_aakGridFamily`,
  `hasDirectedExchange_aakGridFamily_of_le_four`,
  `hasDirectedExchange_aakGridFamily_iff_eq_one_or_le_four`, `aakGridFamily_small_part_regime`.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset

/-! ### 1. Grid Construction (`aakGridSlice`, `aakGridFamily`, `aakFinFamily`) -/

section Construction

/-- Slice `ℱ_i` of the grid set-system on `Fin t × Fin s`: all subsets `F` intersecting every
part `{j} × Fin s` for `j ≠ i` in at most one element, with no restriction on `{i} × Fin s`. -/
def aakGridSlice (t s : ℕ) (i : Fin t) : Finset (Finset (Fin t × Fin s)) :=
  univ.filter fun F ↦ ∀ j : Fin t, j ≠ i → #(F.filter (fun p ↦ p.1 = j)) ≤ 1

/-- Definitional unfolding of `aakGridSlice`. -/
theorem aakGridSlice_def (t s : ℕ) (i : Fin t) :
    aakGridSlice t s i =
      univ.filter fun F ↦ ∀ j : Fin t, j ≠ i → #(F.filter (fun p ↦ p.1 = j)) ≤ 1 := by
  rw [aakGridSlice]

@[simp, grind =]
theorem mem_aakGridSlice_iff {t s : ℕ} {i : Fin t} {F : Finset (Fin t × Fin s)} :
    F ∈ aakGridSlice t s i ↔ ∀ j : Fin t, j ≠ i → #(F.filter (fun p ↦ p.1 = j)) ≤ 1 := by
  simp [aakGridSlice]

/-- The Adiprasito–Avvakumov–Karasev grid set-system `ℱ = ⋃ᵢ ℱ_i` on `Fin t × Fin s`: all subsets
intersecting every part `{j} × Fin s` except at most one in at most one element. -/
def aakGridFamily (t s : ℕ) : Finset (Finset (Fin t × Fin s)) :=
  univ.biUnion (aakGridSlice t s)

/-- Definitional unfolding of `aakGridFamily`. -/
theorem aakGridFamily_def (t s : ℕ) :
    aakGridFamily t s = univ.biUnion (aakGridSlice t s) := by
  rw [aakGridFamily]

/-- Membership in `aakGridFamily` via existence of a containing slice. -/
theorem mem_aakGridFamily_iff_exists_slice {t s : ℕ} {F : Finset (Fin t × Fin s)} :
    F ∈ aakGridFamily t s ↔ ∃ i : Fin t, F ∈ aakGridSlice t s i := by
  simp only [aakGridFamily, mem_biUnion, mem_univ, true_and]

@[simp, grind =]
theorem mem_aakGridFamily_iff {t s : ℕ} {F : Finset (Fin t × Fin s)} :
    F ∈ aakGridFamily t s ↔
      ∃ i : Fin t, ∀ j : Fin t, j ≠ i → #(F.filter (fun p ↦ p.1 = j)) ≤ 1 := by
  simp [aakGridFamily]

/-- Every slice `aakGridSlice t s i` is contained in `aakGridFamily t s`. -/
theorem subset_aakGridFamily_of_slice (t s : ℕ) (i : Fin t) :
    aakGridSlice t s i ⊆ aakGridFamily t s :=
  fun _ hF ↦ mem_aakGridFamily_iff_exists_slice.mpr ⟨i, hF⟩

/-- Transfer of `aakGridFamily t s` to the canonical ground set `Fin (t * s)` along
`finProdFinEquiv.symm`. -/
noncomputable def aakFinFamily (t s : ℕ) : Finset (Finset (Fin (t * s))) :=
  pullbackEmb finProdFinEquiv.symm.toEmbedding (aakGridFamily t s)

/-- Definitional unfolding of `aakFinFamily`. -/
theorem aakFinFamily_def (t s : ℕ) :
    aakFinFamily t s = pullbackEmb finProdFinEquiv.symm.toEmbedding (aakGridFamily t s) := by
  rw [aakFinFamily]

/-- Membership in `aakFinFamily` in terms of the mapped subset in `aakGridFamily`. -/
theorem mem_aakFinFamily_iff_map {t s : ℕ} {F : Finset (Fin (t * s))} :
    F ∈ aakFinFamily t s ↔ F.map finProdFinEquiv.symm.toEmbedding ∈ aakGridFamily t s := by
  rw [aakFinFamily_def, mem_pullbackEmb_iff]

@[simp, grind =]
theorem mem_aakFinFamily_iff {t s : ℕ} {F : Finset (Fin (t * s))} :
    F ∈ aakFinFamily t s ↔
      ∃ i : Fin t, ∀ j : Fin t, j ≠ i →
        #((F.filter (fun x ↦ (finProdFinEquiv.symm x).1 = j)).map
          finProdFinEquiv.symm.toEmbedding) ≤ 1 := by
  simp [aakFinFamily, filter_map]

/-- `aakFinFamily` has the same cardinality as `aakGridFamily`. -/
theorem card_aakFinFamily (t s : ℕ) : #(aakFinFamily t s) = #(aakGridFamily t s) :=
  card_pullbackEmb_equiv finProdFinEquiv.symm (aakGridFamily t s)

/-- `aakFinFamily` has the same rank as `aakGridFamily`. -/
theorem setSystemRank_aakFinFamily_eq (t s : ℕ) :
    setSystemRank (aakFinFamily t s) = setSystemRank (aakGridFamily t s) :=
  setSystemRank_pullbackEmb_equiv finProdFinEquiv.symm (aakGridFamily t s)

end Construction

/-! ### 2. Fiber Calculus, AAK System Verification, and Exact Rank -/

section VerificationAndRank

/-- Second-coordinate fiber `{y : Fin s | (j, y) ∈ F}` of a grid subset `F` at part `j`. -/
private def gridCoordFiber {t s : ℕ} (F : Finset (Fin t × Fin s)) (j : Fin t) : Finset (Fin s) :=
  univ.filter fun y ↦ (j, y) ∈ F

@[simp]
private lemma mem_gridCoordFiber_iff {t s : ℕ} {F : Finset (Fin t × Fin s)} {j : Fin t}
    {y : Fin s} : y ∈ gridCoordFiber F j ↔ (j, y) ∈ F := by
  simp [gridCoordFiber]

/-- Reconstructs a subset of `Fin t × Fin s` from its tuple of `Fin s`-fibers. -/
private def ofGridCoordFibers {t s : ℕ} (g : Fin t → Finset (Fin s)) :
    Finset (Fin t × Fin s) :=
  univ.filter fun p ↦ p.2 ∈ g p.1

@[simp]
private lemma mem_ofGridCoordFibers_iff {t s : ℕ} {g : Fin t → Finset (Fin s)}
    {p : Fin t × Fin s} : p ∈ ofGridCoordFibers g ↔ p.2 ∈ g p.1 := by
  simp [ofGridCoordFibers]

@[simp]
private lemma gridCoordFiber_ofGridCoordFibers {t s : ℕ} (g : Fin t → Finset (Fin s))
    (j : Fin t) : gridCoordFiber (ofGridCoordFibers g) j = g j := by
  ext y
  simp

/-- Canonical equivalence between subsets of `Fin t × Fin s` and `Fin t`-tuples of subsets of
`Fin s`. -/
private def gridCoordEquiv (t s : ℕ) :
    Finset (Fin t × Fin s) ≃ (Fin t → Finset (Fin s)) where
  toFun := gridCoordFiber
  invFun := ofGridCoordFibers
  left_inv F := by
    ext ⟨j, y⟩
    simp
  right_inv g := by
    ext j y
    simp

@[simp]
private lemma gridCoordEquiv_apply {t s : ℕ} (F : Finset (Fin t × Fin s)) :
    gridCoordEquiv t s F = gridCoordFiber F :=
  rfl

@[simp]
private lemma gridCoordEquiv_symm_apply {t s : ℕ} (g : Fin t → Finset (Fin s)) :
    (gridCoordEquiv t s).symm g = ofGridCoordFibers g :=
  rfl

private lemma filter_fst_eq_map_gridCoordFiber {t s : ℕ} (F : Finset (Fin t × Fin s)) (j : Fin t) :
    F.filter (fun p ↦ p.1 = j) =
      (gridCoordFiber F j).map ⟨Prod.mk j, Prod.mk_right_injective j⟩ := by
  ext ⟨j', y⟩
  simp only [mem_filter, mem_map, mem_gridCoordFiber_iff, Function.Embedding.coeFn_mk,
    Prod.mk.injEq]
  exact ⟨fun ⟨hF, h⟩ ↦ ⟨y, h ▸ hF, h.symm, rfl⟩,
    fun ⟨_, hy', hj, hy⟩ ↦ ⟨hj ▸ hy ▸ hy', hj.symm⟩⟩

private lemma card_filter_fst_eq_card_gridCoordFiber {t s : ℕ} (F : Finset (Fin t × Fin s))
    (j : Fin t) : #(F.filter (fun p ↦ p.1 = j)) = #(gridCoordFiber F j) := by
  rw [filter_fst_eq_map_gridCoordFiber, card_map]

private lemma mem_aakGridSlice_iff_gridCoordFiber {t s : ℕ} {i : Fin t}
    {F : Finset (Fin t × Fin s)} :
    F ∈ aakGridSlice t s i ↔ ∀ j : Fin t, j ≠ i → #(gridCoordFiber F j) ≤ 1 := by
  simp_rw [mem_aakGridSlice_iff, card_filter_fst_eq_card_gridCoordFiber]

private lemma card_eq_sum_card_gridCoordFiber {t s : ℕ} (F : Finset (Fin t × Fin s)) :
    #F = ∑ j : Fin t, #(gridCoordFiber F j) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ ↦ mem_univ _)]
  exact sum_congr rfl fun j _ ↦ card_filter_fst_eq_card_gridCoordFiber F j

private lemma disjoint_gridCoordFiber_of_disjoint {t s : ℕ} {A B : Finset (Fin t × Fin s)}
    (hdisj : Disjoint A B) (j : Fin t) :
    Disjoint (gridCoordFiber A j) (gridCoordFiber B j) :=
  disjoint_left.mpr fun _ hyA hyB ↦
    disjoint_left.mp hdisj (mem_gridCoordFiber_iff.mp hyA) (mem_gridCoordFiber_iff.mp hyB)

private lemma card_gridCoordFiber_add_le {t s : ℕ} {A B : Finset (Fin t × Fin s)}
    (hdisj : Disjoint A B) (j : Fin t) :
    #(gridCoordFiber A j) + #(gridCoordFiber B j) ≤ s := by
  rw [← card_union_of_disjoint (disjoint_gridCoordFiber_of_disjoint hdisj j)]
  simpa [Fintype.card_fin] using card_le_univ (gridCoordFiber A j ∪ gridCoordFiber B j)

private lemma gridCoordFiber_subset_of_subset {t s : ℕ} {A B : Finset (Fin t × Fin s)}
    (hAB : A ⊆ B) (j : Fin t) : gridCoordFiber A j ⊆ gridCoordFiber B j :=
  fun _ hy ↦ mem_gridCoordFiber_iff.mpr (hAB (mem_gridCoordFiber_iff.mp hy))

private lemma gridCoordFiber_insert_eq_of_eq {t s : ℕ} (F : Finset (Fin t × Fin s))
    (p : Fin t × Fin s) :
    gridCoordFiber (insert p F) p.1 = insert p.2 (gridCoordFiber F p.1) := by
  ext y
  simp only [mem_gridCoordFiber_iff, mem_insert]
  exact ⟨fun h ↦ h.imp (congrArg Prod.snd) id,
    fun h ↦ h.elim (fun hy ↦ Or.inl (Prod.ext rfl hy)) Or.inr⟩

private lemma gridCoordFiber_insert_eq_of_ne {t s : ℕ} (F : Finset (Fin t × Fin s))
    (p : Fin t × Fin s) {j : Fin t} (hj : j ≠ p.1) :
    gridCoordFiber (insert p F) j = gridCoordFiber F j := by
  ext y
  simp only [mem_gridCoordFiber_iff, mem_insert]
  exact ⟨fun h ↦ h.resolve_left fun heq ↦ hj (congrArg Prod.fst heq), Or.inr⟩

private lemma gridCoordFiber_erase_subset {t s : ℕ} (F : Finset (Fin t × Fin s))
    (p : Fin t × Fin s) (j : Fin t) :
    gridCoordFiber (F.erase p) j ⊆ gridCoordFiber F j :=
  gridCoordFiber_subset_of_subset (erase_subset p F) j

private lemma card_gridCoordFiber_insert_erase_le {t s : ℕ} (B : Finset (Fin t × Fin s))
    {a b : Fin t × Fin s} (hb : b ∈ B) (hab : a.1 = b.1) (j : Fin t) :
    #(gridCoordFiber (insert a (B.erase b)) j) ≤ #(gridCoordFiber B j) := by
  by_cases hj : j = a.1
  · subst hj
    rw [gridCoordFiber_insert_eq_of_eq]
    have hb_mem : b.2 ∈ gridCoordFiber B a.1 := by
      rw [mem_gridCoordFiber_iff]
      have hbeq : (a.1, b.2) = b := Prod.ext hab rfl
      exact hbeq ▸ hb
    have herase_sub : gridCoordFiber (B.erase b) a.1 ⊆ (gridCoordFiber B a.1).erase b.2 := by
      intro y hy
      rw [mem_gridCoordFiber_iff, mem_erase] at hy
      rw [mem_erase, mem_gridCoordFiber_iff]
      refine ⟨fun hyb ↦ hy.1 ?_, hy.2⟩
      exact Prod.ext hab (hyb ▸ rfl)
    calc
      #(insert a.2 (gridCoordFiber (B.erase b) a.1))
        ≤ #(gridCoordFiber (B.erase b) a.1) + 1 := card_insert_le _ _
      _ ≤ #((gridCoordFiber B a.1).erase b.2) + 1 :=
        Nat.add_le_add_right (card_le_card herase_sub) 1
      _ = #(gridCoordFiber B a.1) := by
        rw [card_erase_of_mem hb_mem, Nat.sub_add_cancel (card_pos.mpr ⟨b.2, hb_mem⟩)]
  · rw [gridCoordFiber_insert_eq_of_ne _ _ hj]
    exact card_le_card (gridCoordFiber_erase_subset B b j)

private lemma insert_mem_aakGridFamily_of_all_le_one {t s : ℕ} {F : Finset (Fin t × Fin s)}
    (hF : ∀ j : Fin t, #(gridCoordFiber F j) ≤ 1) (p : Fin t × Fin s) :
    insert p F ∈ aakGridFamily t s := by
  refine subset_aakGridFamily_of_slice t s p.1 (mem_aakGridSlice_iff_gridCoordFiber.mpr ?_)
  intro j hj
  rw [gridCoordFiber_insert_eq_of_ne F p hj]
  exact hF j

private lemma insert_mem_aakGridSlice_self {t s : ℕ} {i : Fin t} {F : Finset (Fin t × Fin s)}
    (hF : F ∈ aakGridSlice t s i) {p : Fin t × Fin s} (hp : p.1 = i) :
    insert p F ∈ aakGridSlice t s i := by
  rw [mem_aakGridSlice_iff_gridCoordFiber] at hF ⊢
  intro j hj
  rw [gridCoordFiber_insert_eq_of_ne F p (hp ▸ hj)]
  exact hF j hj

private lemma insert_mem_aakGridSlice_of_fiber_empty {t s : ℕ} {k : Fin t}
    {B : Finset (Fin t × Fin s)} (hB : B ∈ aakGridSlice t s k) {a : Fin t × Fin s}
    (ha_emp : gridCoordFiber B a.1 = ∅) :
    insert a B ∈ aakGridSlice t s k := by
  rw [mem_aakGridSlice_iff_gridCoordFiber] at hB ⊢
  intro j hj
  by_cases hja : j = a.1
  · subst hja
    rw [gridCoordFiber_insert_eq_of_eq, ha_emp]
    simp
  · rw [gridCoordFiber_insert_eq_of_ne B a hja]
    exact hB j hj

private lemma insert_erase_mem_aakGridSlice_of_fst_eq {t s : ℕ} {k : Fin t}
    {B : Finset (Fin t × Fin s)} (hB : B ∈ aakGridSlice t s k) {a b : Fin t × Fin s}
    (hb : b ∈ B) (hab : a.1 = b.1) :
    insert a (B.erase b) ∈ aakGridSlice t s k := by
  rw [mem_aakGridSlice_iff_gridCoordFiber] at hB ⊢
  intro j hj
  exact (card_gridCoordFiber_insert_erase_le B hb hab j).trans (hB j hj)

/-- Every slice `aakGridSlice t s i` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_aakGridSlice (t s : ℕ) (i : Fin t) :
    IsLowerSet ((aakGridSlice t s i) : Set (Finset (Fin t × Fin s))) := by
  intro A B hBA hA
  rw [mem_coe, mem_aakGridSlice_iff_gridCoordFiber] at hA ⊢
  intro j hj
  exact (card_le_card (gridCoordFiber_subset_of_subset hBA j)).trans (hA j hj)

/-- The grid family `aakGridFamily t s` is downward closed (`IsLowerSet`) for all `t, s : ℕ`. -/
theorem isLowerSet_aakGridFamily (t s : ℕ) :
    IsLowerSet ((aakGridFamily t s) : Set (Finset (Fin t × Fin s))) := by
  rw [aakGridFamily_def]
  exact isLowerSet_biUnion fun i _ ↦ isLowerSet_aakGridSlice t s i

/-- The `Fin (t * s)` grid family `aakFinFamily t s` is downward closed (`IsLowerSet`). -/
theorem isLowerSet_aakFinFamily (t s : ℕ) :
    IsLowerSet ((aakFinFamily t s) : Set (Finset (Fin (t * s)))) := by
  rw [aakFinFamily_def]
  exact isLowerSet_pullbackEmb (isLowerSet_aakGridFamily t s) finProdFinEquiv.symm.toEmbedding

/-- Whenever `1 ≤ t`, `aakGridFamily t s` is an atomic family on `Fin t × Fin s`. -/
theorem isAtomicFamily_aakGridFamily {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    IsAtomicFamily (aakGridFamily t s) := by
  let i₀ : Fin t := ⟨0, ht⟩
  rw [isAtomicFamily_iff]
  refine ⟨subset_aakGridFamily_of_slice t s i₀ ?_, fun p ↦ subset_aakGridFamily_of_slice t s p.1 ?_⟩
  · simp
  · rw [mem_aakGridSlice_iff]
    intro j _
    exact (card_le_card (filter_subset _ {p})).trans (by simp)

/-- Whenever `1 ≤ t`, `aakFinFamily t s` is an atomic family on `Fin (t * s)`. -/
theorem isAtomicFamily_aakFinFamily {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    IsAtomicFamily (aakFinFamily t s) := by
  rw [aakFinFamily_def]
  exact (isAtomicFamily_aakGridFamily ht s).pullbackEmb finProdFinEquiv.symm.toEmbedding

private lemma aakExchange_step_of_all_le_one {t s : ℕ} {A B : Finset (Fin t × Fin s)}
    {k : Fin t} (hA_all : ∀ j : Fin t, #(gridCoordFiber A j) ≤ 1)
    (hB : B ∈ aakGridSlice t s k) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ a ∈ A, ∃ b ∈ B,
      (insert a B ∈ aakGridFamily t s ∧ insert b (A.erase a) ∈ aakGridFamily t s) ∨
      (insert b A ∈ aakGridFamily t s ∧ insert a (B.erase b) ∈ aakGridFamily t s) := by
  obtain ⟨a, ha⟩ := hAne
  by_cases hfib : (gridCoordFiber B a.1).Nonempty
  · obtain ⟨y, hy⟩ := hfib
    rw [mem_gridCoordFiber_iff] at hy
    refine ⟨a, ha, (a.1, y), hy, Or.inr
      ⟨insert_mem_aakGridFamily_of_all_le_one hA_all (a.1, y),
       subset_aakGridFamily_of_slice t s k
         (insert_erase_mem_aakGridSlice_of_fst_eq hB hy rfl)⟩⟩
  · have ha_emp : gridCoordFiber B a.1 = ∅ := not_nonempty_iff_eq_empty.mp hfib
    obtain ⟨b, hb⟩ := hBne
    have hA_erase : ∀ j : Fin t, #(gridCoordFiber (A.erase a) j) ≤ 1 := fun j ↦
      (card_le_card (gridCoordFiber_erase_subset A a j)).trans (hA_all j)
    refine ⟨a, ha, b, hb, Or.inl
      ⟨subset_aakGridFamily_of_slice t s k (insert_mem_aakGridSlice_of_fiber_empty hB ha_emp),
       insert_mem_aakGridFamily_of_all_le_one hA_erase b⟩⟩

/-- The grid family `aakGridFamily t s` satisfies the AAK exchange condition `HasAAKExchange`
for all `t, s : ℕ`. -/
theorem hasAAKExchange_aakGridFamily (t s : ℕ) :
    HasAAKExchange (aakGridFamily t s) := by
  rw [hasAAKExchange_iff]
  intro A hA B hB hAne hBne _
  obtain ⟨i, hAi⟩ := mem_aakGridFamily_iff_exists_slice.mp hA
  obtain ⟨k, hBk⟩ := mem_aakGridFamily_iff_exists_slice.mp hB
  by_cases hAi_le : #(gridCoordFiber A i) ≤ 1
  · have hA_all : ∀ j : Fin t, #(gridCoordFiber A j) ≤ 1 := fun j ↦ by
      by_cases hji : j = i
      · exact hji ▸ hAi_le
      · exact mem_aakGridSlice_iff_gridCoordFiber.mp hAi j hji
    exact aakExchange_step_of_all_le_one hA_all hBk hAne hBne
  · by_cases hBk_le : #(gridCoordFiber B k) ≤ 1
    · have hB_all : ∀ j : Fin t, #(gridCoordFiber B j) ≤ 1 := fun j ↦ by
        by_cases hjk : j = k
        · exact hjk ▸ hBk_le
        · exact mem_aakGridSlice_iff_gridCoordFiber.mp hBk j hjk
      obtain ⟨b, hb, a, ha, h1 | h2⟩ := aakExchange_step_of_all_le_one hB_all hAi hBne hAne
      · exact ⟨a, ha, b, hb, Or.inr h1⟩
      · exact ⟨a, ha, b, hb, Or.inl h2⟩
    · have hAi_ne : (gridCoordFiber A i).Nonempty := card_pos.mp (by omega)
      have hBk_ne : (gridCoordFiber B k).Nonempty := card_pos.mp (by omega)
      obtain ⟨ya, hya⟩ := hAi_ne
      obtain ⟨yb, hyb⟩ := hBk_ne
      rw [mem_gridCoordFiber_iff] at hya hyb
      by_cases hik : i = k
      · subst hik
        have hA_er : A.erase (i, ya) ∈ aakGridSlice t s i :=
          isLowerSet_aakGridSlice t s i (erase_subset _ A) hAi
        refine ⟨(i, ya), hya, (i, yb), hyb, Or.inl
          ⟨subset_aakGridFamily_of_slice t s i (insert_mem_aakGridSlice_self hBk rfl),
           subset_aakGridFamily_of_slice t s i (insert_mem_aakGridSlice_self hA_er rfl)⟩⟩
      · by_cases hBi : (gridCoordFiber B i).Nonempty
        · obtain ⟨yb', hyb'⟩ := hBi
          rw [mem_gridCoordFiber_iff] at hyb'
          refine ⟨(i, ya), hya, (i, yb'), hyb', Or.inr
            ⟨subset_aakGridFamily_of_slice t s i (insert_mem_aakGridSlice_self hAi rfl),
             subset_aakGridFamily_of_slice t s k
               (insert_erase_mem_aakGridSlice_of_fst_eq hBk hyb' rfl)⟩⟩
        · by_cases hAk : (gridCoordFiber A k).Nonempty
          · obtain ⟨ya', hya'⟩ := hAk
            rw [mem_gridCoordFiber_iff] at hya'
            refine ⟨(k, ya'), hya', (k, yb), hyb, Or.inl
              ⟨subset_aakGridFamily_of_slice t s k (insert_mem_aakGridSlice_self hBk rfl),
               subset_aakGridFamily_of_slice t s i
                 (insert_erase_mem_aakGridSlice_of_fst_eq hAi hya' rfl)⟩⟩
          · have hBi_emp : gridCoordFiber B i = ∅ := not_nonempty_iff_eq_empty.mp hBi
            have hAk0 : gridCoordFiber A k = ∅ := not_nonempty_iff_eq_empty.mp hAk
            have hAk_emp : gridCoordFiber (A.erase (i, ya)) k = ∅ :=
              subset_empty.mp (hAk0 ▸ gridCoordFiber_erase_subset A (i, ya) k)
            have hA_er : A.erase (i, ya) ∈ aakGridSlice t s i :=
              isLowerSet_aakGridSlice t s i (erase_subset _ A) hAi
            refine ⟨(i, ya), hya, (k, yb), hyb, Or.inl
              ⟨subset_aakGridFamily_of_slice t s k
                 (insert_mem_aakGridSlice_of_fiber_empty hBk hBi_emp),
               subset_aakGridFamily_of_slice t s i
                 (insert_mem_aakGridSlice_of_fiber_empty hA_er hAk_emp)⟩⟩

/-- The `Fin (t * s)` grid family `aakFinFamily t s` satisfies `HasAAKExchange`. -/
theorem hasAAKExchange_aakFinFamily (t s : ℕ) :
    HasAAKExchange (aakFinFamily t s) := by
  rw [aakFinFamily_def]
  exact (hasAAKExchange_aakGridFamily t s).pullbackEmb finProdFinEquiv.symm.toEmbedding

/-- The grid family `aakGridFamily t s` satisfies `HasWeakExchange`. -/
theorem hasWeakExchange_aakGridFamily (t s : ℕ) :
    HasWeakExchange (aakGridFamily t s) :=
  (hasAAKExchange_aakGridFamily t s).hasWeakExchange

/-- The `Fin (t * s)` grid family `aakFinFamily t s` satisfies `HasWeakExchange`. -/
theorem hasWeakExchange_aakFinFamily (t s : ℕ) :
    HasWeakExchange (aakFinFamily t s) :=
  (hasAAKExchange_aakFinFamily t s).hasWeakExchange

/-- Whenever `1 ≤ t`, `aakGridFamily t s` is an AAK set-system on `Fin t × Fin s`. -/
theorem isAAKSystem_aakGridFamily {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    IsAAKSystem (aakGridFamily t s) :=
  isAAKSystem_iff.mpr
    ⟨isAtomicFamily_aakGridFamily ht s, isLowerSet_aakGridFamily t s,
      hasAAKExchange_aakGridFamily t s⟩

/-- Whenever `1 ≤ t`, `aakFinFamily t s` is an AAK set-system on `Fin (t * s)`. -/
theorem isAAKSystem_aakFinFamily {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    IsAAKSystem (aakFinFamily t s) :=
  isAAKSystem_iff.mpr
    ⟨isAtomicFamily_aakFinFamily ht s, isLowerSet_aakFinFamily t s,
      hasAAKExchange_aakFinFamily t s⟩

private lemma card_le_add_sub_one_of_mem_aakGridSlice {t s : ℕ} {i : Fin t}
    {F : Finset (Fin t × Fin s)} (hF : F ∈ aakGridSlice t s i) :
    #F ≤ s + (t - 1) := by
  rw [mem_aakGridSlice_iff_gridCoordFiber] at hF
  rw [card_eq_sum_card_gridCoordFiber, ← add_sum_erase univ _ (mem_univ i)]
  have hi_le : #(gridCoordFiber F i) ≤ s := by
    simpa [Fintype.card_fin] using card_le_univ (gridCoordFiber F i)
  have hrest_le : ∑ j ∈ univ.erase i, #(gridCoordFiber F j) ≤ t - 1 :=
    (sum_le_sum fun j hj ↦ hF j (ne_of_mem_erase hj)).trans_eq
      (by simp [card_erase_of_mem (mem_univ i), Fintype.card_fin])
  exact Nat.add_le_add hi_le hrest_le

/-- For `1 ≤ s`, each slice `aakGridSlice t s i` has exact rank `s + (t - 1)`. -/
theorem setSystemRank_aakGridSlice {t s : ℕ} (hs : 1 ≤ s) (i : Fin t) :
    setSystemRank (aakGridSlice t s i) = s + (t - 1) := by
  refine le_antisymm
    (setSystemRank_le_iff.mpr fun _ hF ↦ card_le_add_sub_one_of_mem_aakGridSlice hF) ?_
  let y₀ : Fin s := ⟨0, hs⟩
  let W : Finset (Fin t × Fin s) := ofGridCoordFibers (fun j ↦ if j = i then univ else {y₀})
  have hW_mem : W ∈ aakGridSlice t s i :=
    mem_aakGridSlice_iff_gridCoordFiber.mpr fun j hj ↦ by simp [W, hj]
  have hW_card : #W = s + (t - 1) := by
    rw [card_eq_sum_card_gridCoordFiber, ← add_sum_erase univ _ (mem_univ i)]
    simp only [W, gridCoordFiber_ofGridCoordFibers, ↓reduceIte, card_univ, Fintype.card_fin]
    rw [sum_congr rfl (g := fun _ ↦ 1) fun j hj ↦ by simp [ne_of_mem_erase hj]]
    simp [card_erase_of_mem (mem_univ i), Fintype.card_fin]
  exact hW_card ▸ card_le_setSystemRank hW_mem

/-- For `1 ≤ t` and `1 ≤ s`, the grid family `aakGridFamily t s` has exact rank `s + (t - 1)`. -/
theorem setSystemRank_aakGridFamily {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    setSystemRank (aakGridFamily t s) = s + (t - 1) := by
  refine le_antisymm (setSystemRank_le_iff.mpr fun F hF ↦ ?_) ?_
  · obtain ⟨i, hFi⟩ := mem_aakGridFamily_iff_exists_slice.mp hF
    exact card_le_add_sub_one_of_mem_aakGridSlice hFi
  · exact (setSystemRank_aakGridSlice hs ⟨0, ht⟩).symm.trans_le
      (setSystemRank_mono (subset_aakGridFamily_of_slice t s ⟨0, ht⟩))

/-- For `1 ≤ t` and `1 ≤ s`, `aakFinFamily t s` has exact rank `s + (t - 1)`. -/
theorem setSystemRank_aakFinFamily {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    setSystemRank (aakFinFamily t s) = s + (t - 1) := by
  rw [setSystemRank_aakFinFamily_eq, setSystemRank_aakGridFamily ht hs]

end VerificationAndRank

/-! ### 3. Exact Cardinality Formula and Base-2 Logarithmic Upper Bound -/

section ExactCardinality

private lemma add_one_le_two_pow (s : ℕ) : s + 1 ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by norm_num)
    rw [Nat.pow_succ]
    omega

/-- For `1 ≤ t` and any `s : ℕ`, `(s + 1) * (t - 1) < t * 2 ^ s`. -/
theorem add_one_mul_sub_one_lt_mul_two_pow {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    (s + 1) * (t - 1) < t * 2 ^ s := by
  have hs_le : s + 1 ≤ 2 ^ s := add_one_le_two_pow s
  calc
    (s + 1) * (t - 1) < (s + 1) * (t - 1) + (s + 1) := Nat.lt_add_of_pos_right (Nat.succ_pos s)
    _ = (s + 1) * t := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel ht]
    _ ≤ 2 ^ s * t := Nat.mul_le_mul_right t hs_le
    _ = t * 2 ^ s := Nat.mul_comm _ _

/-- For `1 ≤ t` and any `s : ℕ`, `(s + 1) * (t - 1) ≤ t * 2 ^ s`. -/
theorem add_one_mul_sub_one_le_mul_two_pow {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    (s + 1) * (t - 1) ≤ t * 2 ^ s :=
  (add_one_mul_sub_one_lt_mul_two_pow ht s).le

private lemma card_filter_card_le_one_fin (s : ℕ) :
    #((univ : Finset (Finset (Fin s))).filter fun S ↦ #S ≤ 1) = s + 1 := by
  let singletons : Finset (Finset (Fin s)) :=
    (univ : Finset (Fin s)).map ⟨singleton, singleton_injective⟩
  have hnot : ∅ ∉ singletons := by
    simp only [singletons, mem_map, Function.Embedding.coeFn_mk]
    rintro ⟨y, -, hy⟩
    exact singleton_ne_empty y hy
  have heq :
      ((univ : Finset (Finset (Fin s))).filter fun S ↦ #S ≤ 1) = cons ∅ singletons hnot := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_cons, singletons, mem_map,
      Function.Embedding.coeFn_mk]
    by_cases hS : S = ∅
    · subst hS
      simp
    · obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hS
      constructor
      · intro hle
        refine Or.inr ⟨y, ?_⟩
        ext z
        simp only [mem_singleton]
        exact ⟨fun hzy ↦ hzy ▸ hy, fun hz ↦ card_le_one.mp hle z hz y hy⟩
      · rintro (rfl | ⟨z, rfl⟩)
        · exact absurd rfl hS
        · simp
  rw [heq, card_cons, card_map, card_univ, Fintype.card_fin]

private lemma card_filter_two_le_card_fin (s : ℕ) :
    #((univ : Finset (Finset (Fin s))).filter fun S ↦ 2 ≤ #S) = 2 ^ s - (s + 1) := by
  let small := (univ : Finset (Finset (Fin s))).filter fun S ↦ #S ≤ 1
  have hcompl : ((univ : Finset (Finset (Fin s))).filter fun S ↦ 2 ≤ #S) = univ \ small := by
    ext S; simp only [small, mem_filter, mem_sdiff, mem_univ, true_and]; omega
  rw [hcompl, card_sdiff_of_subset (subset_univ small)]
  simp only [small, card_filter_card_le_one_fin, card_univ, Fintype.card_finset, Fintype.card_fin]

/-- Each slice `aakGridSlice t s i` has exact cardinality `2 ^ s * (s + 1) ^ (t - 1)`. -/
theorem card_aakGridSlice (t s : ℕ) (i : Fin t) :
    #(aakGridSlice t s i) = 2 ^ s * (s + 1) ^ (t - 1) := by
  let small : Finset (Finset (Fin s)) := univ.filter fun S ↦ #S ≤ 1
  let slicePi : Finset (Fin t → Finset (Fin s)) :=
    Fintype.piFinset fun j ↦ if j = i then univ else small
  have himg : (aakGridSlice t s i).map (gridCoordEquiv t s).toEmbedding = slicePi := by
    ext g
    simp only [mem_map, Equiv.coe_toEmbedding, gridCoordEquiv_apply, slicePi, Fintype.mem_piFinset]
    constructor
    · rintro ⟨F, hF, rfl⟩ j
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte, small, mem_filter, mem_univ, true_and]
        exact mem_aakGridSlice_iff_gridCoordFiber.mp hF j hji
    · intro hg
      refine ⟨ofGridCoordFibers g, mem_aakGridSlice_iff_gridCoordFiber.mpr fun j hji ↦ ?_,
        (gridCoordEquiv t s).right_inv g⟩
      have hgj := hg j
      simp only [hji, ↓reduceIte, small, mem_filter, mem_univ, true_and] at hgj
      simpa using hgj
  rw [← card_map (gridCoordEquiv t s).toEmbedding, himg, Fintype.card_piFinset,
    ← mul_prod_erase univ _ (mem_univ i)]
  simp only [↓reduceIte, card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [prod_congr rfl (g := fun _ ↦ s + 1) fun j hj ↦ by
    simp [ne_of_mem_erase hj, small, card_filter_card_le_one_fin]]
  simp [card_erase_of_mem (mem_univ i), Fintype.card_fin]

/-- Exact cardinality of `aakGridFamily t s` for `1 ≤ t`:
`#(aakGridFamily t s) = (t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1)`. -/
theorem card_aakGridFamily {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    #(aakGridFamily t s) = (t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1) := by
  let small : Finset (Finset (Fin s)) := univ.filter fun S ↦ #S ≤ 1
  let large : Finset (Finset (Fin s)) := univ.filter fun S ↦ 2 ≤ #S
  let allSmall : Finset (Fin t → Finset (Fin s)) := Fintype.piFinset fun _ ↦ small
  let oneLarge (i : Fin t) : Finset (Fin t → Finset (Fin s)) :=
    Fintype.piFinset fun j ↦ if j = i then large else small
  have himg : (aakGridFamily t s).map (gridCoordEquiv t s).toEmbedding =
      allSmall ∪ univ.biUnion oneLarge := by
    ext g
    simp only [mem_map, Equiv.coe_toEmbedding, gridCoordEquiv_apply, mem_union, allSmall, oneLarge,
      mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨F, hF, rfl⟩
      obtain ⟨i, hFi⟩ := mem_aakGridFamily_iff_exists_slice.mp hF
      rw [mem_aakGridSlice_iff_gridCoordFiber] at hFi
      by_cases hgi : #(gridCoordFiber F i) ≤ 1
      · refine Or.inl fun j ↦ ?_
        simp only [small, mem_filter, mem_univ, true_and]
        by_cases hji : j = i
        · exact hji ▸ hgi
        · exact hFi j hji
      · refine Or.inr ⟨i, fun j ↦ ?_⟩
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, large, mem_filter, mem_univ, true_and]; omega
        · simp only [hji, ↓reduceIte, small, mem_filter, mem_univ, true_and]; exact hFi j hji
    · intro hg
      refine ⟨ofGridCoordFibers g, ?_, (gridCoordEquiv t s).right_inv g⟩
      rcases hg with hall | ⟨i, hi⟩
      · refine subset_aakGridFamily_of_slice t s ⟨0, ht⟩
          (mem_aakGridSlice_iff_gridCoordFiber.mpr fun j _ ↦ ?_)
        have hgj := hall j; simp only [small, mem_filter, mem_univ, true_and] at hgj
        simpa using hgj
      · refine subset_aakGridFamily_of_slice t s i
          (mem_aakGridSlice_iff_gridCoordFiber.mpr fun j hji ↦ ?_)
        have hgj := hi j; simp only [hji, ↓reduceIte, small, mem_filter, mem_univ, true_and] at hgj
        simpa using hgj
  have hdisj_union : Disjoint allSmall (univ.biUnion oneLarge) :=
    disjoint_left.mpr fun g hs0 hl ↦ by
      obtain ⟨i, -, hi⟩ := mem_biUnion.mp hl
      have h1 := Fintype.mem_piFinset.mp hs0 i; have h2 := Fintype.mem_piFinset.mp hi i
      simp only [small, large, ↓reduceIte, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hdisj_biUnion : Set.PairwiseDisjoint ((univ : Finset (Fin t)) : Set (Fin t)) oneLarge :=
    fun i _ k _ hik ↦ disjoint_left.mpr fun g hi hk ↦ by
      have h1 := Fintype.mem_piFinset.mp hi i; have h2 := Fintype.mem_piFinset.mp hk i
      simp only [↓reduceIte, hik, small, large, mem_filter, mem_univ, true_and] at h1 h2
      omega
  have hcard_small : #allSmall = (s + 1) * (s + 1) ^ (t - 1) := by
    rw [Fintype.card_piFinset]
    simp only [small, card_filter_card_le_one_fin, prod_const, card_univ, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel ht, Nat.pow_succ, Nat.mul_comm]
  have hcard_oneLarge : ∀ i : Fin t, #(oneLarge i) = (2 ^ s - (s + 1)) * (s + 1) ^ (t - 1) := by
    intro i
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i)]
    simp only [↓reduceIte, large, card_filter_two_le_card_fin]
    rw [prod_congr rfl (g := fun _ ↦ s + 1) fun j hj ↦ by
      simp [ne_of_mem_erase hj, small, card_filter_card_le_one_fin]]
    simp [card_erase_of_mem (mem_univ i), Fintype.card_fin]
  rw [← card_map (gridCoordEquiv t s).toEmbedding, himg, card_union_of_disjoint hdisj_union,
    card_biUnion hdisj_biUnion, hcard_small]
  simp only [hcard_oneLarge, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [← Nat.mul_assoc, ← Nat.add_mul]
  congr 1
  have hmul_le : t * (s + 1) ≤ t * 2 ^ s := Nat.mul_le_mul_left t (add_one_le_two_pow s)
  have ht_eq : t * (s + 1) = (s + 1) * (t - 1) + (s + 1) := by
    rw [Nat.mul_comm t (s + 1), ← Nat.mul_add_one, Nat.sub_add_cancel ht]
  rw [Nat.mul_sub]; omega

/-- Exact cardinality of `aakFinFamily t s` for `1 ≤ t`. -/
theorem card_aakFinFamily_eq_formula {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    #(aakFinFamily t s) = (t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1) := by
  rw [card_aakFinFamily, card_aakGridFamily ht s]

/-- Real-valued exact cardinality identity for `aakGridFamily t s` when `1 ≤ t`, free of
truncated `ℕ` subtraction in the main factor. -/
theorem card_aakGridFamily_real {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    (#(aakGridFamily t s) : ℝ) =
      ((t : ℝ) * (2 : ℝ) ^ s - ((s : ℝ) + 1) * ((t : ℝ) - 1)) * ((s : ℝ) + 1) ^ (t - 1) := by
  rw [card_aakGridFamily ht s, Nat.cast_mul, Nat.cast_sub (add_one_mul_sub_one_le_mul_two_pow ht s)]
  push_cast; rw [Nat.cast_sub ht]; ring

/-- Strict base-2 logarithmic upper bound on `#(aakGridFamily t s)` for `1 ≤ t` and `1 ≤ s`:
`(#(aakGridFamily t s) : ℝ) < 2 ^ (s + t * log₂ (s + 1) + log₂ t)`. -/
theorem card_aakGridFamily_lt_two_rpow {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (#(aakGridFamily t s) : ℝ) <
      (2 : ℝ) ^ ((s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) + Real.logb 2 (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_ge_one : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hs1_gt_one : (1 : ℝ) < (s : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hs1_pos : (0 : ℝ) < (s : ℝ) + 1 := by linarith
  have hnonneg : 0 ≤ ((s : ℝ) + 1) * ((t : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  have hpow_nonneg : 0 ≤ ((s : ℝ) + 1) ^ (t - 1) := by positivity
  have hpow_lt : ((s : ℝ) + 1) ^ (t - 1) < ((s : ℝ) + 1) ^ t :=
    pow_lt_pow_right₀ hs1_gt_one (Nat.sub_lt ht Nat.one_pos)
  have hstep1 : (#(aakGridFamily t s) : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ (t - 1) := by
    rw [card_aakGridFamily_real ht s]; nlinarith
  have hstep2 : (t : ℝ) * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ (t - 1) <
      (t : ℝ) * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ t :=
    mul_lt_mul_of_pos_left hpow_lt (by positivity)
  have hrhs_eq : (t : ℝ) * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ t =
      (2 : ℝ) ^ ((s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) + Real.logb 2 (t : ℝ)) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ≠ 1 := by norm_num
    have hs_rpow : ((s : ℝ) + 1) ^ t = (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 ((s : ℝ) + 1)) := by
      rw [← Real.rpow_natCast ((s : ℝ) + 1) t]
      conv_lhs => rw [← Real.rpow_logb h2pos h2ne hs1_pos]
      rw [← Real.rpow_mul h2pos.le, mul_comm]
    calc
      (t : ℝ) * (2 : ℝ) ^ s * ((s : ℝ) + 1) ^ t
        = (2 : ℝ) ^ Real.logb 2 (t : ℝ) * (2 : ℝ) ^ (s : ℝ) *
            (2 : ℝ) ^ ((t : ℝ) * Real.logb 2 ((s : ℝ) + 1)) := by
          rw [Real.rpow_logb h2pos h2ne ht_pos, Real.rpow_natCast, hs_rpow]
      _ = (2 : ℝ) ^ (Real.logb 2 (t : ℝ) + (s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1)) := by
          rw [← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      _ = (2 : ℝ) ^ ((s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) + Real.logb 2 (t : ℝ)) := by
          congr 1; ring
  exact (hstep1.trans_lt hstep2).trans_eq hrhs_eq

/-- Strict base-2 logarithmic upper bound on `#(aakFinFamily t s)` for `1 ≤ t` and `1 ≤ s`. -/
theorem card_aakFinFamily_lt_two_rpow {t s : ℕ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    (#(aakFinFamily t s) : ℝ) <
      (2 : ℝ) ^ ((s : ℝ) + (t : ℝ) * Real.logb 2 ((s : ℝ) + 1) + Real.logb 2 (t : ℝ)) := by
  rw [card_aakFinFamily]; exact card_aakGridFamily_lt_two_rpow ht hs

/-- Explicit non-asymptotic upper bound on `aakMinCard (t * s)` for `1 ≤ t`. -/
theorem aakMinCard_mul_le {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    aakMinCard (t * s) ≤ (t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1) :=
  (isAAKSystem_aakFinFamily ht s).aakMinCard_le.trans_eq (card_aakFinFamily_eq_formula ht s)

/-- Explicit non-asymptotic upper bound on `aakMinCard (s * t)` for `1 ≤ t`. -/
theorem aakMinCard_mul_comm_le {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    aakMinCard (s * t) ≤ (t * 2 ^ s - (s + 1) * (t - 1)) * (s + 1) ^ (t - 1) := by
  rw [Nat.mul_comm]; exact aakMinCard_mul_le ht s

end ExactCardinality

/-! ### 4. Directed-Exchange Dichotomy (`s > 4` vs `s ≤ 4`) and Linear-Rank Regime -/

section DirectedExchangeDichotomy

/-- For `2 ≤ t` and `4 < s`, there exist nonempty disjoint sets `A, B ∈ aakGridFamily t s` with
`#A = 3 < s - 1 = #B` such that `insert b A ∉ aakGridFamily t s` for every `b ∈ B`. -/
theorem exists_disjoint_aakGridFamily_card_lt_not_insert {t s : ℕ} (ht : 2 ≤ t) (hs : 4 < s) :
    ∃ A ∈ aakGridFamily t s, ∃ B ∈ aakGridFamily t s,
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ #A = 3 ∧ #B = s - 1 ∧ #A < #B ∧
      ∀ b ∈ B, insert b A ∉ aakGridFamily t s := by
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let y₀ : Fin s := ⟨0, by omega⟩
  let y₁ : Fin s := ⟨1, by omega⟩
  have hy₀₁ : y₀ ≠ y₁ := by simp [y₀, y₁, Fin.ext_iff]
  let A : Finset (Fin t × Fin s) :=
    ofGridCoordFibers fun j ↦ if j = i₀ then {y₀} else if j = i₁ then {y₀, y₁} else ∅
  let B : Finset (Fin t × Fin s) :=
    ofGridCoordFibers fun j ↦ if j = i₀ then univ.erase y₀ else ∅
  have hA_mem : A ∈ aakGridFamily t s :=
    subset_aakGridFamily_of_slice t s i₁ (mem_aakGridSlice_iff_gridCoordFiber.mpr fun j hj ↦ by
      simp only [A, gridCoordFiber_ofGridCoordFibers, hj, ↓reduceIte]; split_ifs <;> simp)
  have hB_mem : B ∈ aakGridFamily t s :=
    subset_aakGridFamily_of_slice t s i₀
      (mem_aakGridSlice_iff_gridCoordFiber.mpr fun j hj ↦ by simp [B, hj])
  have hA_card : #A = 3 := by
    rw [card_eq_sum_card_gridCoordFiber, ← add_sum_erase univ _ (mem_univ i₀),
      ← add_sum_erase (univ.erase i₀) _ (mem_erase.mpr ⟨hi₀₁.symm, mem_univ i₁⟩)]
    have hrest : ∑ j ∈ (univ.erase i₀).erase i₁, #(gridCoordFiber A j) = 0 :=
      sum_eq_zero fun j hj ↦ by
        simp [A, (mem_erase.mp (mem_erase.mp hj).2).1, (mem_erase.mp hj).1]
    rw [hrest]; simp [A, hi₀₁.symm, card_pair hy₀₁]
  have hB_card : #B = s - 1 := by
    rw [card_eq_sum_card_gridCoordFiber, ← add_sum_erase univ _ (mem_univ i₀)]
    have hrest : ∑ j ∈ univ.erase i₀, #(gridCoordFiber B j) = 0 :=
      sum_eq_zero fun j hj ↦ by simp [B, ne_of_mem_erase hj]
    rw [hrest]; simp [B, card_erase_of_mem (mem_univ y₀), Fintype.card_fin]
  have hlt : #A < #B := by omega
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hdisj : Disjoint A B := disjoint_left.mpr fun ⟨j, y⟩ hpA hpB ↦ by
    simp only [A, B, mem_ofGridCoordFibers_iff] at hpA hpB
    by_cases hj₀ : j = i₀
    · subst hj₀; simp only [↓reduceIte, mem_singleton, mem_erase] at hpA hpB; exact hpB.1 hpA
    · simp [hj₀] at hpB
  refine ⟨A, hA_mem, B, hB_mem, hAne, hBne, hdisj, hA_card, hB_card, hlt, ?_⟩
  intro ⟨j, y⟩ hb hins
  have hj₀ : j = i₀ := by by_contra hne; simp [B, hne] at hb
  subst hj₀
  have hy_ne : y ≠ y₀ := by
    simp only [B, mem_ofGridCoordFibers_iff, ↓reduceIte, mem_erase] at hb; exact hb.1
  obtain ⟨k, hk⟩ := mem_aakGridFamily_iff_exists_slice.mp hins
  rw [mem_aakGridSlice_iff_gridCoordFiber] at hk
  have hfib₀ : #(gridCoordFiber (insert (i₀, y) A) i₀) = 2 := by
    rw [gridCoordFiber_insert_eq_of_eq]; simp [A, card_pair hy_ne]
  have hfib₁ : #(gridCoordFiber (insert (i₀, y) A) i₁) = 2 := by
    rw [gridCoordFiber_insert_eq_of_ne _ _ hi₀₁.symm]; simp [A, hi₀₁.symm, card_pair hy₀₁]
  by_cases hki₀ : i₀ = k
  · have hle := hk i₁ (hki₀ ▸ hi₀₁.symm); omega
  · have hle := hk i₀ hki₀; omega

/-- For `2 ≤ t` and `4 < s`, `aakGridFamily t s` fails `HasDirectedExchange`. -/
theorem not_hasDirectedExchange_aakGridFamily {t s : ℕ} (ht : 2 ≤ t) (hs : 4 < s) :
    ¬ HasDirectedExchange (aakGridFamily t s) := fun hdir ↦ by
  obtain ⟨A, hA, B, hB, hAne, -, hdisj, -, -, hlt, hno⟩ :=
    exists_disjoint_aakGridFamily_card_lt_not_insert ht hs
  obtain ⟨b, hb, hins⟩ := hdir.exists_insert_of_card_lt hA hB hAne hdisj hlt
  exact hno b hb hins

/-- For `2 ≤ t` and `4 < s`, `aakFinFamily t s` fails `HasDirectedExchange`. -/
theorem not_hasDirectedExchange_aakFinFamily {t s : ℕ} (ht : 2 ≤ t) (hs : 4 < s) :
    ¬ HasDirectedExchange (aakFinFamily t s) := by
  rw [aakFinFamily_def, hasDirectedExchange_pullbackEmb_equiv_iff finProdFinEquiv.symm]
  exact not_hasDirectedExchange_aakGridFamily ht hs

/-- Whenever `t ≤ 1`, `aakGridFamily t s` satisfies `HasDirectedExchange` for every `s : ℕ`. -/
theorem hasDirectedExchange_aakGridFamily_of_le_one {t : ℕ} (ht : t ≤ 1) (s : ℕ) :
    HasDirectedExchange (aakGridFamily t s) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · rw [hasDirectedExchange_iff]; intro A hA; simp at hA
  · obtain rfl : t = 1 := by omega
    have huniv : aakGridFamily 1 s = univ := by
      ext F; simp only [mem_aakGridFamily_iff, mem_univ, iff_true]
      exact ⟨0, fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
    rw [huniv]; exact hasDirectedExchange_univ

/-- Whenever `s ≤ 4`, `aakGridFamily t s` satisfies `HasDirectedExchange` for every `t : ℕ`. -/
theorem hasDirectedExchange_aakGridFamily_of_le_four (t : ℕ) {s : ℕ} (hs : s ≤ 4) :
    HasDirectedExchange (aakGridFamily t s) := by
  rw [hasDirectedExchange_iff]
  intro A hA B hB hAne hBne hdisj
  refine ⟨hasWeakExchange_aakGridFamily t s A hA B hB hAne hBne hdisj, fun hlt ↦ ?_⟩
  by_contra! hno
  obtain ⟨i, hAi⟩ := mem_aakGridFamily_iff_exists_slice.mp hA
  obtain ⟨k, hBk⟩ := mem_aakGridFamily_iff_exists_slice.mp hB
  have hAi_two : 2 ≤ #(gridCoordFiber A i) := by
    by_contra! hle1
    have hA_all : ∀ j : Fin t, #(gridCoordFiber A j) ≤ 1 := fun j ↦ by
      by_cases hji : j = i
      · exact hji ▸ (by omega)
      · exact mem_aakGridSlice_iff_gridCoordFiber.mp hAi j hji
    obtain ⟨b, hb⟩ := hBne
    exact hno b hb (insert_mem_aakGridFamily_of_all_le_one hA_all b)
  have hBi_zero : #(gridCoordFiber B i) = 0 := by
    by_contra hne0
    obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hne0)
    rw [mem_gridCoordFiber_iff] at hy
    exact hno (i, y) hy
      (subset_aakGridFamily_of_slice t s i (insert_mem_aakGridSlice_self hAi rfl))
  have hB_imp_A : ∀ j : Fin t, 0 < #(gridCoordFiber B j) → 1 ≤ #(gridCoordFiber A j) := by
    intro j hj_pos
    by_contra! hj0
    have hAj_emp : gridCoordFiber A j = ∅ := card_eq_zero.mp (by omega)
    obtain ⟨y, hy⟩ := card_pos.mp hj_pos
    rw [mem_gridCoordFiber_iff] at hy
    exact hno (j, y) hy
      (subset_aakGridFamily_of_slice t s i (insert_mem_aakGridSlice_of_fiber_empty hAi hAj_emp))
  have hle_off_k : ∀ j : Fin t, j ≠ k → #(gridCoordFiber B j) ≤ #(gridCoordFiber A j) := by
    intro j hjk
    rcases Nat.eq_zero_or_pos #(gridCoordFiber B j) with hj0 | hj_pos
    · omega
    · have hBj1 : #(gridCoordFiber B j) ≤ 1 :=
        mem_aakGridSlice_iff_gridCoordFiber.mp hBk j hjk
      have hAj1 : 1 ≤ #(gridCoordFiber A j) := hB_imp_A j hj_pos
      omega
  by_cases hBk_case : k = i ∨ #(gridCoordFiber B k) = 0
  · have hB_le_A : #B ≤ #A := by
      rw [card_eq_sum_card_gridCoordFiber B, card_eq_sum_card_gridCoordFiber A]
      refine sum_le_sum fun j _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; rcases hBk_case with rfl | h0 <;> omega
      · exact hle_off_k j hjk
    omega
  · push Not at hBk_case
    obtain ⟨hki, hBk_ne0⟩ := hBk_case
    have hAk1 : 1 ≤ #(gridCoordFiber A k) := hB_imp_A k (Nat.pos_of_ne_zero hBk_ne0)
    have hsum_k : #(gridCoordFiber A k) + #(gridCoordFiber B k) ≤ 4 :=
      (card_gridCoordFiber_add_le hdisj k).trans hs
    have hk_mem : k ∈ (univ : Finset (Fin t)).erase i := mem_erase.mpr ⟨hki, mem_univ k⟩
    have hB_le_A : #B ≤ #A := by
      rw [card_eq_sum_card_gridCoordFiber B, card_eq_sum_card_gridCoordFiber A,
        ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase (univ.erase i) _ hk_mem,
        ← add_sum_erase univ _ (mem_univ i), ← add_sum_erase (univ.erase i) _ hk_mem]
      have hrest := sum_le_sum (s := (univ.erase i).erase k) fun j hj ↦
        hle_off_k j (ne_of_mem_erase hj)
      omega
    omega

/-- Exact unconditional characterization of `HasDirectedExchange` on `aakGridFamily t s`. -/
theorem hasDirectedExchange_aakGridFamily_iff (t s : ℕ) :
    HasDirectedExchange (aakGridFamily t s) ↔ t ≤ 1 ∨ s ≤ 4 := by
  constructor
  · intro hdir
    by_contra! hnot
    exact not_hasDirectedExchange_aakGridFamily (by omega) hnot.2 hdir
  · rintro (ht | hs)
    · exact hasDirectedExchange_aakGridFamily_of_le_one ht s
    · exact hasDirectedExchange_aakGridFamily_of_le_four t hs

/-- Exact characterization of `HasDirectedExchange` on `aakGridFamily t s` for `1 ≤ t`. -/
theorem hasDirectedExchange_aakGridFamily_iff_eq_one_or_le_four {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    HasDirectedExchange (aakGridFamily t s) ↔ t = 1 ∨ s ≤ 4 := by
  rw [hasDirectedExchange_aakGridFamily_iff]
  omega

/-- Exact unconditional characterization of `HasDirectedExchange` on `aakFinFamily t s`. -/
theorem hasDirectedExchange_aakFinFamily_iff (t s : ℕ) :
    HasDirectedExchange (aakFinFamily t s) ↔ t ≤ 1 ∨ s ≤ 4 := by
  rw [aakFinFamily_def, hasDirectedExchange_pullbackEmb_equiv_iff finProdFinEquiv.symm,
    hasDirectedExchange_aakGridFamily_iff]

/-- Exact characterization of `HasDirectedExchange` on `aakFinFamily t s` for `1 ≤ t`. -/
theorem hasDirectedExchange_aakFinFamily_iff_eq_one_or_le_four {t : ℕ} (ht : 1 ≤ t) (s : ℕ) :
    HasDirectedExchange (aakFinFamily t s) ↔ t = 1 ∨ s ≤ 4 := by
  rw [hasDirectedExchange_aakFinFamily_iff]
  omega

/-- For `s ≤ 4`, `t * s ≤ 4 * setSystemRank (aakGridFamily t s)`. -/
theorem mul_le_four_mul_setSystemRank_aakGridFamily (t : ℕ) {s : ℕ} (hs : s ≤ 4) :
    t * s ≤ 4 * setSystemRank (aakGridFamily t s) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · simp
    · rw [setSystemRank_aakGridFamily ht hs_pos]
      have hmul : t * s ≤ 4 * t := by
        calc
          t * s ≤ t * 4 := Nat.mul_le_mul_left t hs
          _ = 4 * t := Nat.mul_comm _ _
      omega

/-- The rank of `aakGridFamily t s` never exceeds `t * s`. -/
theorem setSystemRank_aakGridFamily_le_mul (t s : ℕ) :
    setSystemRank (aakGridFamily t s) ≤ t * s := by
  simpa [Fintype.card_prod, Fintype.card_fin] using
    setSystemRank_le_fintype_card (aakGridFamily t s)

/-- For `1 ≤ t` and `s ≤ 4`, `aakGridFamily t s` has exponential cardinality at least
`2 ^ ((t * s) / 4)`. -/
theorem two_rpow_mul_div_four_le_card_aakGridFamily {t s : ℕ} (ht : 1 ≤ t) (hs : s ≤ 4) :
    (2 : ℝ) ^ (((t * s : ℕ) : ℝ) / 4) ≤ (#(aakGridFamily t s) : ℝ) := by
  have hpow_nat : 2 ^ setSystemRank (aakGridFamily t s) ≤ #(aakGridFamily t s) :=
    two_pow_setSystemRank_le_card_of_isLowerSet
      (isAtomicFamily_aakGridFamily ht s).nonempty (isLowerSet_aakGridFamily t s)
  have hrank_real : (((t * s : ℕ) : ℝ) / 4) ≤ (setSystemRank (aakGridFamily t s) : ℝ) := by
    have hnat : ((t * s : ℕ) : ℝ) ≤ ((4 * setSystemRank (aakGridFamily t s) : ℕ) : ℝ) := by
      exact_mod_cast mul_le_four_mul_setSystemRank_aakGridFamily t hs
    push_cast at hnat ⊢
    linarith
  calc
    (2 : ℝ) ^ (((t * s : ℕ) : ℝ) / 4)
      ≤ (2 : ℝ) ^ (setSystemRank (aakGridFamily t s) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hrank_real
    _ = ((2 ^ setSystemRank (aakGridFamily t s) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast
    _ ≤ (#(aakGridFamily t s) : ℝ) := by exact_mod_cast hpow_nat

/-- The cardinality of `aakGridFamily t s` never exceeds `2 ^ (t * s)`. -/
theorem card_aakGridFamily_le_two_pow_mul (t s : ℕ) :
    #(aakGridFamily t s) ≤ 2 ^ (t * s) := by
  simpa [Fintype.card_prod, Fintype.card_fin] using
    card_le_univ (aakGridFamily t s)

/-- Real-valued upper bound `(#(aakGridFamily t s) : ℝ) ≤ 2 ^ (t * s)`. -/
theorem card_aakGridFamily_real_le_two_pow_mul (t s : ℕ) :
    (#(aakGridFamily t s) : ℝ) ≤ (2 : ℝ) ^ (t * s) := by
  exact_mod_cast card_aakGridFamily_le_two_pow_mul t s

/-- Summary of the `1 ≤ t, 1 ≤ s ≤ 4` regime: `aakGridFamily t s` satisfies `HasDirectedExchange`,
has linear rank `s + (t - 1) ∈ [(t * s) / 4, t * s]`, and has exponential size in
`[2 ^ ((t * s) / 4), 2 ^ (t * s)]`. -/
theorem aakGridFamily_small_part_regime {t s : ℕ} (ht : 1 ≤ t) (hs₁ : 1 ≤ s) (hs₄ : s ≤ 4) :
    HasDirectedExchange (aakGridFamily t s) ∧
      setSystemRank (aakGridFamily t s) = s + (t - 1) ∧
      t * s ≤ 4 * setSystemRank (aakGridFamily t s) ∧
      setSystemRank (aakGridFamily t s) ≤ t * s ∧
      (2 : ℝ) ^ (((t * s : ℕ) : ℝ) / 4) ≤ (#(aakGridFamily t s) : ℝ) ∧
      (#(aakGridFamily t s) : ℝ) ≤ (2 : ℝ) ^ (t * s) :=
  ⟨hasDirectedExchange_aakGridFamily_of_le_four t hs₄,
   setSystemRank_aakGridFamily ht hs₁,
   mul_le_four_mul_setSystemRank_aakGridFamily t hs₄,
   setSystemRank_aakGridFamily_le_mul t s,
   two_rpow_mul_div_four_le_card_aakGridFamily ht hs₄,
   card_aakGridFamily_real_le_two_pow_mul t s⟩

end DirectedExchangeDichotomy

end Papers.arxiv_2103_14358
