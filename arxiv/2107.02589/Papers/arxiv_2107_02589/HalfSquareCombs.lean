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

public import Papers.arxiv_2107_02589.HalfSquareWalks
public import Papers.arxiv_2107_02589.CombDecomposition
public import Papers.arxiv_2107_02589.RestrictedPermRecurrences

/-!
# Mixed `(1, m + 2)`-Comb Metatiles and `{-2, -1, m}`-Fence Tilings

This module completes the digraph bijection and mixed-metatile enumeration in Section 3 of
Michael A. Allen and Kenneth Edwards, *Connections between two classes of
generalized Fibonacci numbers squared and permanents of (0,1) Toeplitz matrices*
(`arXiv:2107.02589`, `GenFibSqr_04.tex`), building on
`Papers.arxiv_2107_02589.HalfSquareWalks`.

## Main declarations

* `headZeroMixedMetatilesEquivWFenceTilings`: Lemma 3.2, explicit bijection
  between `{0}`-headed mixed `(1, m + 2)`-comb metatiles of length `n + 1` (`1 ≤ n`) and
  `{-2, -1, m}`-fence tilings of an `n`-board (`Finset.range (2 * n)`).
* `boolProdWFenceTilingsEquivMixedCombMetatiles`: explicit `2`-to-`1` equivalence partitioning
  `mixedCombMetatiles 1 (m + 2) (n + 1)` into slot-swapped pairs indexed by
  `Bool × wFenceTilings {-2, -1, m} n`.
* `mixedCombMetatileCount_one_add_two`: Theorem 3.3, proving
  `\mu_l^{(1, m + 2)} = 2 * P_{l - 1}^{\{-2, -1, m\}}` for all `m ≥ 0` and `l > 1`.
* `mixedCombMetatileCount_one_add_two_of_one`: `l = 1` sharpness witness
  (`mixedCombMetatileCount 1 (m + 2) 1 = 0`).
* `halfSquareCombs_witness_one_three`, `halfSquareCombs_witness_two_four`,
  `halfSquareCombs_sharpness`: concrete non-vacuity and sharpness checks.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`, Section 3):
* Lemma 3.2: `headZeroMixedMetatilesEquivWFenceTilings`,
  `boolProdWFenceTilingsEquivMixedCombMetatiles`.
* Theorem 3.3: `mixedCombMetatileCount_one_add_two`,
  `mixedCombMetatileCount_one_add_two_of_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

section FenceWalkBijection

private def fenceFrontier (s p : ℕ) : Finset ℕ :=
  Finset.range s ∪ if p = 0 then ∅ else {s + 2 * p}

private def fenceAdvance (m s p : ℕ) : Bool → ℕ × ℕ
  | true =>
    if p = 0 then (if m = 0 then s + 2 else s + 1, m)
    else (if p = m then s + 2 * p + 3 else s + 2 * p + 2, m - p)
  | false => (if p = 1 then s + 3 else s + 2, p - 1)

private def fenceStepTiles (m s p : ℕ) : Bool → Finset (Finset ℕ)
  | true =>
    if p = 0 then {fenceCells m s}
    else {fenceCells 1 s, fenceCells m (s + 1)} ∪
      (Finset.range (p - 1)).image (fun t ↦ fenceCells 1 (s + 2 * t + 2))
  | false => {fenceCells 0 s}

private def walkToFenceParts (m : ℕ) : ℕ → ℕ → List Bool → Finset (Finset ℕ)
  | _, _, [] => ∅
  | s, p, b :: ws =>
    fenceStepTiles m s p b ∪
      walkToFenceParts m (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 ws

private lemma not_mem_fenceFrontier_self (s p : ℕ) : s ∉ fenceFrontier s p := by
  simp only [fenceFrontier, Finset.mem_union, Finset.mem_range]
  split_ifs with hp
  · simp
  · simp only [Finset.mem_singleton]; omega

private lemma mem_fenceFrontier_of_lt {s p x : ℕ} (hx : x < s) : x ∈ fenceFrontier s p :=
  Finset.mem_union_left _ (Finset.mem_range.mpr hx)

private lemma range_subset_fenceFrontier (s p : ℕ) : Finset.range s ⊆ fenceFrontier s p :=
  fun _ hx ↦ Finset.mem_union_left _ hx

private lemma fenceFrontier_union_F_zero {m s : ℕ} :
    fenceFrontier s 0 ∪ fenceCells m s =
      fenceFrontier (if m = 0 then s + 2 else s + 1) m := by
  by_cases hm : m = 0
  · subst hm
    ext x
    simp only [fenceFrontier, ↓reduceIte, Finset.union_empty, Finset.mem_union, Finset.mem_range,
      mem_fenceCells_iff]
    omega
  · ext x
    simp only [fenceFrontier, hm, ↓reduceIte, Finset.union_empty, Finset.mem_union,
      Finset.mem_range, Finset.mem_singleton, mem_fenceCells_iff]
    omega

private lemma fenceFrontier_union_S_bar {s p : ℕ} (hp : 1 ≤ p) :
    fenceFrontier s p ∪ fenceCells 0 s =
      fenceFrontier (if p = 1 then s + 3 else s + 2) (p - 1) := by
  have hp0 : p ≠ 0 := by omega
  by_cases hp1 : p = 1
  · subst hp1
    ext x
    simp only [fenceFrontier, hp0, ↓reduceIte, Nat.sub_self, Finset.union_empty, Finset.mem_union,
      Finset.mem_range, Finset.mem_singleton, mem_fenceCells_iff]
    omega
  · have hp1' : p - 1 ≠ 0 := by omega
    ext x
    simp only [fenceFrontier, hp0, hp1, hp1', ↓reduceIte, Finset.mem_union, Finset.mem_range,
      Finset.mem_singleton, mem_fenceCells_iff]
    omega

private lemma fenceFrontier_union_block {m s p : ℕ} (hp : 1 ≤ p) (hpm : p ≤ m) :
    fenceFrontier s p ∪ (fenceStepTiles m s p true).biUnion id =
      fenceFrontier (if p = m then s + 2 * p + 3 else s + 2 * p + 2) (m - p) := by
  have hp0 : p ≠ 0 := by omega
  have hbi : (fenceStepTiles m s p true).biUnion id =
      {s, s + 3} ∪ {s + 1, s + 2 * m + 2} ∪
        (Finset.range (p - 1)).biUnion (fun t ↦ {s + 2 * t + 2, s + 2 * t + 5}) := by
    ext x
    simp only [fenceStepTiles, hp0, ↓reduceIte, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨I, (rfl | rfl) | ⟨t, ht, rfl⟩, hx⟩ <;> simp only [mem_fenceCells_iff] at hx
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inr ⟨t, ht, by omega⟩
    · rintro ((hx | hx) | ⟨t, ht, hx⟩)
      · exact ⟨fenceCells 1 s, Or.inl (Or.inl rfl), by simpa [mem_fenceCells_iff] using hx⟩
      · exact ⟨fenceCells m (s + 1), Or.inl (Or.inr rfl),
          by simp only [mem_fenceCells_iff]; omega⟩
      · exact ⟨fenceCells 1 (s + 2 * t + 2), Or.inr ⟨t, ht, rfl⟩,
          by simp only [mem_fenceCells_iff]; omega⟩
  have hback : ∀ x : ℕ, x < s + 2 * p + 2 →
      (x < s ∨ x = s + 2 * p) ∨
        ((x = s ∨ x = s + 3) ∨ (x = s + 1 ∨ x = s + 2 * m + 2)) ∨
          ∃ t < p - 1, x = s + 2 * t + 2 ∨ x = s + 2 * t + 5 := fun x hlt ↦ by
    by_cases hxs : x < s
    · exact Or.inl (Or.inl hxs)
    by_cases hx0 : x = s
    · exact Or.inr (Or.inl (Or.inl (Or.inl hx0)))
    by_cases hx1 : x = s + 1
    · exact Or.inr (Or.inl (Or.inr (Or.inl hx1)))
    by_cases hx2p : x = s + 2 * p
    · exact Or.inl (Or.inr hx2p)
    by_cases hxpar : (x - s) % 2 = 0
    · exact Or.inr (Or.inr ⟨(x - s - 2) / 2, by omega, Or.inl (by omega)⟩)
    by_cases hx3 : x = s + 3
    · exact Or.inr (Or.inl (Or.inl (Or.inr hx3)))
    exact Or.inr (Or.inr ⟨(x - s - 5) / 2, by omega, Or.inr (by omega)⟩)
  by_cases heq : p = m
  · subst heq
    ext x
    rw [Finset.mem_union, hbi]
    simp only [fenceFrontier, hp0, ↓reduceIte, Nat.sub_self, Finset.union_empty, Finset.mem_union,
      Finset.mem_range, Finset.mem_singleton, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ((hx | hx) | ((hx | hx) | ⟨t, ht, hx⟩)) <;> omega
    · intro hx
      by_cases hxtop : x = s + 2 * p + 2
      · exact Or.inr (Or.inl (Or.inr (Or.inr (by omega))))
      · exact hback x (by omega)
  · have hne : m - p ≠ 0 := by omega
    ext x
    rw [Finset.mem_union, hbi]
    simp only [fenceFrontier, hp0, heq, hne, ↓reduceIte, Finset.mem_union, Finset.mem_range,
      Finset.mem_singleton, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ((hx | hx) | ((hx | hx) | ⟨t, ht, hx⟩))
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · exact Or.inl (by omega)
      · rcases hx with rfl | rfl
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · rintro (hx | hx)
      · exact hback x hx
      · exact Or.inr (Or.inl (Or.inr (Or.inr (by omega))))

private lemma fenceStepTiles_properties {m s p : ℕ} (b : Bool)
    (hinv : (p = 0 ↔ Even s) ∧ p ≤ m) (hb : b = false → 0 < p) :
    (∀ I ∈ fenceStepTiles m s p b, I.Nonempty) ∧
    (∀ I ∈ fenceStepTiles m s p b, Disjoint I (fenceFrontier s p)) ∧
    (Set.Pairwise (fenceStepTiles m s p b : Set (Finset ℕ)) Disjoint) ∧
    (∀ I ∈ fenceStepTiles m s p b,
      (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ ({-2, -1, (m : ℤ)} : Set ℤ) ∧ I = fenceCells g a) ∨
        (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ ({-2, -1, (m : ℤ)} : Set ℤ) ∧
          I = fenceCells (g - 1) a)) := by
  have heven_of : p = 0 → Even s := hinv.1.mp
  have hodd_of : p ≠ 0 → Odd s := fun hp ↦ Nat.not_even_iff_odd.mp (fun hs ↦ hp (hinv.1.mpr hs))
  cases b with
  | false =>
    have hp1 := hb rfl
    have hodd := hodd_of (by omega)
    simp only [fenceStepTiles, Finset.mem_singleton, Finset.coe_singleton, Set.pairwise_singleton]
    refine ⟨fun I hI ↦ hI ▸ fenceCells_nonempty 0 s, fun I hI ↦ ?_, trivial, fun I hI ↦ ?_⟩
    · subst hI; rw [Finset.disjoint_left]; intro x hx hxF
      simp only [mem_fenceCells_iff] at hx
      simp only [fenceFrontier, show p ≠ 0 by omega, ↓reduceIte, Finset.mem_union,
        Finset.mem_range, Finset.mem_singleton] at hxF
      rcases hx with rfl | rfl <;> rcases hxF with h | h <;> omega
    · subst hI; exact Or.inr ⟨1, s, hodd, le_rfl, by simp, rfl⟩
  | true =>
    by_cases hp0 : p = 0
    · subst hp0
      have heven := heven_of rfl
      simp only [fenceStepTiles, ↓reduceIte, Finset.mem_singleton, Finset.coe_singleton,
        Set.pairwise_singleton]
      refine ⟨fun I hI ↦ hI ▸ fenceCells_nonempty m s, fun I hI ↦ ?_, trivial, fun I hI ↦ ?_⟩
      · subst hI; rw [Finset.disjoint_left]; intro x hx hxF
        simp only [mem_fenceCells_iff] at hx
        simp only [fenceFrontier, ↓reduceIte, Finset.union_empty, Finset.mem_range] at hxF
        rcases hx with rfl | rfl <;> omega
      · subst hI; exact Or.inl ⟨m, s, heven, by simp, rfl⟩
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      have hodd := hodd_of hp0
      have hodd_t : ∀ t : ℕ, Odd (s + 2 * t + 2) := fun t ↦ by
        rcases hodd with ⟨k, rfl⟩; exact ⟨k + t + 1, by omega⟩
      have hpm := hinv.2
      simp only [Set.Pairwise, Finset.mem_coe, fenceStepTiles, hp0, ↓reduceIte, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro I ((rfl | rfl) | ⟨t, _, rfl⟩) <;> exact fenceCells_nonempty _ _
      · rintro I hI; rw [Finset.disjoint_left]; intro x hx hxF
        simp only [fenceFrontier, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_range,
          Finset.mem_singleton] at hxF
        rcases hI with (rfl | rfl) | ⟨t, ht, rfl⟩ <;> simp only [mem_fenceCells_iff] at hx
        · rcases hx with rfl | rfl <;> rcases hxF with h | h <;> omega
        · rcases hx with rfl | rfl <;> rcases hxF with h | h <;> omega
        · rw [Finset.mem_range] at ht
          rcases hx with rfl | rfl <;> rcases hxF with h | h <;> omega
      · intro I hI J hJ hne; rw [Finset.disjoint_left]; intro x hxI hxJ
        rcases hI with (rfl | rfl) | ⟨t₁, ht₁, rfl⟩ <;>
          rcases hJ with (rfl | rfl) | ⟨t₂, ht₂, rfl⟩ <;>
          simp only [mem_fenceCells_iff] at hxI hxJ
        · exact hne rfl
        · omega
        · rw [Finset.mem_range] at ht₂; omega
        · omega
        · exact hne rfl
        · rw [Finset.mem_range] at ht₂; omega
        · rw [Finset.mem_range] at ht₁; omega
        · rw [Finset.mem_range] at ht₁; omega
        · rw [Finset.mem_range] at ht₁ ht₂
          have ht_eq : t₁ = t₂ := by omega
          exact hne (by subst ht_eq; rfl)
      · rintro I ((rfl | rfl) | ⟨t, _, rfl⟩)
        · exact Or.inr ⟨2, s, hodd, by omega, by simp, rfl⟩
        · exact Or.inl ⟨m, s + 1, hodd.add_one, by simp, rfl⟩
        · exact Or.inr ⟨2, s + 2 * t + 2, hodd_t t, by omega, by simp, rfl⟩

private lemma fenceAdvance_inv {m s p : ℕ} (b : Bool)
    (hinv : (p = 0 ↔ Even s) ∧ p ≤ m) (hb : b = false → 0 < p) :
    let s' := (fenceAdvance m s p b).1
    let p' := (fenceAdvance m s p b).2
    (p' = 0 ↔ Even s') ∧ p' ≤ m ∧
      (s' + (if p' = 0 then 0 else 1) =
        s + (if p = 0 then 0 else 1) + 2 * (if b then p + 1 else 1)) ∧
      p' = if b then m - p else p - 1 := by
  have heven_of : p = 0 → Even s := hinv.1.mp
  have hodd_of : p ≠ 0 → Odd s := fun hp ↦ Nat.not_even_iff_odd.mp (fun hs ↦ hp (hinv.1.mpr hs))
  cases b with
  | false =>
    have hp1 := hb rfl
    have hodd := hodd_of (by omega)
    by_cases hp1' : p = 1
    · subst hp1'
      refine ⟨⟨fun _ ↦ ?_, fun _ ↦ by simp [fenceAdvance]⟩,
        by simp [fenceAdvance], by simp [fenceAdvance], by simp [fenceAdvance]⟩
      rcases hodd with ⟨k, rfl⟩
      simp only [fenceAdvance, ↓reduceIte]
      exact ⟨k + 2, by omega⟩
    · have hp0 : p ≠ 0 := by omega
      have hp1_ne : p - 1 ≠ 0 := by omega
      refine ⟨⟨fun h ↦ absurd (by simpa [fenceAdvance, hp1'] using h) hp1_ne, fun hs' ↦ ?_⟩,
        by simp [fenceAdvance, hp1']; omega,
        by simp [fenceAdvance, hp1', hp0, hp1_ne],
        by simp [fenceAdvance, hp1']⟩
      exfalso; simp only [fenceAdvance, hp1', ↓reduceIte] at hs'
      rcases hodd with ⟨k, rfl⟩; rcases hs' with ⟨r, hr⟩; omega
  | true =>
    by_cases hp0 : p = 0
    · subst hp0
      have heven := heven_of rfl
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨⟨fun _ ↦ ?_, fun _ ↦ by simp [fenceAdvance]⟩,
          by simp [fenceAdvance], by simp [fenceAdvance], by simp [fenceAdvance]⟩
        rcases heven with ⟨k, rfl⟩
        simp only [fenceAdvance, ↓reduceIte]
        exact ⟨k + 1, by omega⟩
      · refine ⟨⟨fun h ↦ absurd (by simpa [fenceAdvance] using h) hm0, fun hs' ↦ ?_⟩,
          by simp [fenceAdvance], by simp [fenceAdvance, hm0], by simp [fenceAdvance]⟩
        exfalso; simp only [fenceAdvance, ↓reduceIte, hm0] at hs'
        rcases heven with ⟨k, rfl⟩; rcases hs' with ⟨r, hr⟩; omega
    · have hodd := hodd_of hp0
      have hpm := hinv.2
      by_cases hpm' : p = m
      · subst hpm'
        refine ⟨⟨fun _ ↦ ?_, fun _ ↦ by simp [fenceAdvance, hp0]⟩,
          by simp [fenceAdvance, hp0], by simp [fenceAdvance, hp0]; omega,
          by simp [fenceAdvance, hp0]⟩
        rcases hodd with ⟨k, rfl⟩
        simp only [fenceAdvance, hp0, ↓reduceIte]
        exact ⟨k + p + 2, by omega⟩
      · have hne : m - p ≠ 0 := by omega
        refine ⟨⟨fun h ↦ absurd (by simpa [fenceAdvance, hp0] using h) hne, fun hs' ↦ ?_⟩,
          by simp [fenceAdvance, hp0],
          by simp [fenceAdvance, hp0, hpm', hne]; omega,
          by simp [fenceAdvance, hp0]⟩
        exfalso; simp only [fenceAdvance, hp0, ↓reduceIte, hpm'] at hs'
        rcases hodd with ⟨k, rfl⟩; rcases hs' with ⟨r, hr⟩; omega

private lemma walkToFenceParts_spec {m : ℕ} (w : List Bool) :
    ∀ s p, (p = 0 ↔ Even s) → p ≤ m → walkState m p w = some 0 →
      let S := walkToFenceParts m s p w
      (∀ I ∈ S, I.Nonempty) ∧
      (∀ I ∈ S, Disjoint I (fenceFrontier s p)) ∧
      (Set.Pairwise (S : Set (Finset ℕ)) Disjoint) ∧
      (∀ I ∈ S,
        (∃ g a : ℕ, Even a ∧ (g : ℤ) ∈ ({-2, -1, (m : ℤ)} : Set ℤ) ∧ I = fenceCells g a) ∨
          (∃ g a : ℕ, Odd a ∧ 1 ≤ g ∧ -(g : ℤ) ∈ ({-2, -1, (m : ℤ)} : Set ℤ) ∧
            I = fenceCells (g - 1) a)) ∧
      (fenceFrontier s p ∪ S.biUnion id =
        Finset.range (s + (if p = 0 then 0 else 1) + 2 * walkFenceTiles m p w)) := by
  induction w with
  | nil =>
    intro s p hinv _ hw
    simp only [walkState_nil, Option.some.injEq] at hw
    subst hw
    simp [walkToFenceParts, fenceFrontier]
  | cons b ws ih =>
    intro s p hinv hpm hw
    have hb_pos : b = false → 0 < p := by
      rintro rfl
      simp only [walkState_cons_false] at hw
      split_ifs at hw with hpos; exact hpos
    have hadv := fenceAdvance_inv b ⟨hinv, hpm⟩ hb_pos
    have hw' : walkState m (fenceAdvance m s p b).2 ws = some 0 := by
      rw [hadv.2.2.2]
      cases b with
      | true => simpa using hw
      | false => simp only [walkState_cons_false] at hw; split_ifs at hw; exact hw
    have ih' := ih (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 hadv.1 hadv.2.1 hw'
    have hstep := fenceStepTiles_properties (m := m) (s := s) (p := p) b ⟨hinv, hpm⟩ hb_pos
    have hfront_eq :
        fenceFrontier (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 =
          fenceFrontier s p ∪ (fenceStepTiles m s p b).biUnion id := by
      cases b with
      | false =>
        have hp1 := hb_pos rfl
        dsimp only [fenceAdvance, fenceStepTiles]
        rw [Finset.singleton_biUnion, id_eq, fenceFrontier_union_S_bar hp1]
      | true =>
        by_cases hp0 : p = 0
        · subst hp0
          dsimp only [fenceAdvance, fenceStepTiles]
          simp only [↓reduceIte, Finset.singleton_biUnion, id_eq, fenceFrontier_union_F_zero]
        · dsimp only [fenceAdvance]
          simp only [hp0, ↓reduceIte]
          exact (fenceFrontier_union_block (Nat.pos_of_ne_zero hp0) hpm).symm
    have htiles_eq :
        (fenceAdvance m s p b).1 + (if (fenceAdvance m s p b).2 = 0 then 0 else 1) +
            2 * walkFenceTiles m (fenceAdvance m s p b).2 ws =
          s + (if p = 0 then 0 else 1) + 2 * walkFenceTiles m p (b :: ws) := by
      have hlen : walkFenceTiles m p (b :: ws) =
          (if b then p + 1 else 1) + walkFenceTiles m (fenceAdvance m s p b).2 ws := by
        rw [hadv.2.2.2]
        cases b <;> simp
      rw [hadv.2.2.1, hlen]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro I hI
      rw [walkToFenceParts, Finset.mem_union] at hI
      exact hI.elim (hstep.1 I) (ih'.1 I)
    · intro I hI
      rw [walkToFenceParts, Finset.mem_union] at hI
      rcases hI with hI | hI
      · exact hstep.2.1 I hI
      · exact Disjoint.mono_right (by rw [hfront_eq]; exact Finset.subset_union_left) (ih'.2.1 I hI)
    · rw [walkToFenceParts, Finset.coe_union, Set.pairwise_union]
      refine ⟨hstep.2.2.1, ih'.2.2.1, fun I hI J hJ _ ↦ ?_⟩
      have hdisj := ih'.2.1 J hJ
      rw [hfront_eq, Finset.disjoint_union_right] at hdisj
      have hsub : I ⊆ (fenceStepTiles m s p b).biUnion id := Finset.subset_biUnion_of_mem id hI
      have hJI := Disjoint.mono_right hsub hdisj.2
      exact ⟨hJI.symm, hJI⟩
    · intro I hI
      rw [walkToFenceParts, Finset.mem_union] at hI
      exact hI.elim (hstep.2.2.2 I) (ih'.2.2.2.1 I)
    · calc
        fenceFrontier s p ∪ (walkToFenceParts m s p (b :: ws)).biUnion id
          = fenceFrontier s p ∪ ((fenceStepTiles m s p b).biUnion id ∪
              (walkToFenceParts m (fenceAdvance m s p b).1
                (fenceAdvance m s p b).2 ws).biUnion id) := by
              rw [walkToFenceParts, Finset.union_biUnion]
        _ = (fenceFrontier s p ∪ (fenceStepTiles m s p b).biUnion id) ∪
              (walkToFenceParts m (fenceAdvance m s p b).1
                (fenceAdvance m s p b).2 ws).biUnion id := (Finset.union_assoc _ _ _).symm
        _ = Finset.range (s + (if p = 0 then 0 else 1) + 2 * walkFenceTiles m p (b :: ws)) := by
              rw [← hfront_eq, ih'.2.2.2.2, htiles_eq]

private noncomputable def walkToFencePartition (m n : ℕ) (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    Finpartition (Finset.range (2 * n)) :=
  have hspec := walkToFenceParts_spec w 0 0 (by simp) (Nat.zero_le m) hw_state
  have hunion : (walkToFenceParts m 0 0 w).biUnion id = Finset.range (2 * n) := by
    have h1 := hspec.2.2.2.2
    have hF0 : fenceFrontier 0 0 = ∅ := by simp [fenceFrontier]
    simp only [hF0, Finset.empty_union, ↓reduceIte, add_zero, zero_add, hw_len] at h1
    exact h1
  Finpartition.ofExistsUnique
    (walkToFenceParts m 0 0 w)
    (fun I hI x hx ↦ by rw [← hunion]; exact Finset.mem_biUnion.mpr ⟨I, hI, hx⟩)
    (fun x hx ↦ by
      rw [← hunion, Finset.mem_biUnion] at hx
      rcases hx with ⟨I, hI, hxI⟩
      refine ⟨I, ⟨hI, hxI⟩, ?_⟩
      rintro J ⟨hJ, hxJ⟩
      by_contra hne
      exact (Finset.disjoint_left.mp (hspec.2.2.1 hJ hI hne) hxJ hxI).elim)
    (fun h ↦ (hspec.1 ∅ h).ne_empty rfl)

private lemma walkToFencePartition_parts {m n : ℕ} (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    (walkToFencePartition m n w hw_state hw_len).parts = walkToFenceParts m 0 0 w := by
  dsimp only [walkToFencePartition]
  exact Finpartition.ofExistsUnique_parts _ _ _ _

private lemma walkToFencePartition_isWFence {m n : ℕ} (w : List Bool)
    (hw_state : walkState m 0 w = some 0) (hw_len : walkFenceTiles m 0 w = n) :
    IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) (walkToFencePartition m n w hw_state hw_len) := by
  have hspec := walkToFenceParts_spec w 0 0 (by simp) (Nat.zero_le m) hw_state
  rw [isWFenceTiling_iff]
  intro I hI
  rw [walkToFencePartition_parts] at hI
  exact hspec.2.2.2.1 I hI

private noncomputable def fenceToWalkAux (m n : ℕ)
    (T : Finpartition (Finset.range (2 * n))) (s p : ℕ) : List Bool :=
  if hlt : s + (if p = 0 then 0 else 1) < 2 * n then
    if hp0 : p = 0 then
      let s' := if m = 0 then s + 2 else s + 1
      have hdec : 2 * n - (s' + (if m = 0 then 0 else 1)) <
          2 * n - (s + (if p = 0 then 0 else 1)) := by
        dsimp only [s']; simp only [hp0, ↓reduceIte] at hlt ⊢; split_ifs <;> omega
      true :: fenceToWalkAux m n T s' m
    else
      if hs1 : s + 1 ∈ T.part s then
        let s' := if p = 1 then s + 3 else s + 2
        have hdec : 2 * n - (s' + (if p - 1 = 0 then 0 else 1)) <
            2 * n - (s + (if p = 0 then 0 else 1)) := by
          dsimp only [s']; simp only [hp0, ↓reduceIte] at hlt ⊢; split_ifs <;> omega
        false :: fenceToWalkAux m n T s' (p - 1)
      else
        let s' := if p = m then s + 2 * p + 3 else s + 2 * p + 2
        have hdec : 2 * n - (s' + (if m - p = 0 then 0 else 1)) <
            2 * n - (s + (if p = 0 then 0 else 1)) := by
          dsimp only [s']; simp only [hp0, ↓reduceIte] at hlt ⊢; split_ifs <;> omega
        true :: fenceToWalkAux m n T s' (m - p)
  else []
termination_by 2 * n - (s + (if p = 0 then 0 else 1))

private lemma fenceToWalkAux_eq (m n : ℕ)
    (T : Finpartition (Finset.range (2 * n))) (s p : ℕ) :
    fenceToWalkAux m n T s p =
      if s + (if p = 0 then 0 else 1) < 2 * n then
        if p = 0 then true :: fenceToWalkAux m n T (if m = 0 then s + 2 else s + 1) m
        else if s + 1 ∈ T.part s then
          false :: fenceToWalkAux m n T (if p = 1 then s + 3 else s + 2) (p - 1)
        else
          true :: fenceToWalkAux m n T (if p = m then s + 2 * p + 3 else s + 2 * p + 2) (m - p)
      else [] := by
  conv_lhs => rw [fenceToWalkAux]
  rfl

private lemma fence_part_of_min {m n : ℕ}
    {T : Finpartition (Finset.range (2 * n))} (hT : IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T)
    {s : ℕ} (hs : s < 2 * n) (hmin : ∀ x ∈ T.part s, s ≤ x) :
    (Even s → T.part s = fenceCells m s) ∧
      (Odd s → T.part s = fenceCells 0 s ∨ T.part s = fenceCells 1 s) := by
  have hsr := Finset.mem_range.mpr hs
  have hpm := T.part_mem.mpr hsr
  have hsm := T.mem_part hsr
  rw [isWFenceTiling_iff] at hT
  rcases hT (T.part s) hpm with ⟨g, a, ha_ev, hgW, hIa⟩ | ⟨g, a, ha_odd, _, hgW, hIa⟩
  · have has : a = s := by
      have ha_ge : s ≤ a := hmin a (hIa ▸ mem_fenceCells_iff.mpr (Or.inl rfl))
      have hsm' := hIa ▸ hsm; rw [mem_fenceCells_iff] at hsm'
      rcases hsm' with h | h <;> omega
    have hgm : g = m := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgW; omega
    refine ⟨fun _ ↦ by rw [hIa, has, hgm], fun hodd ↦ ?_⟩
    exfalso; subst has; exact (Nat.not_odd_iff_even.mpr ha_ev) hodd
  · have has : a = s := by
      have ha_ge : s ≤ a := hmin a (hIa ▸ mem_fenceCells_iff.mpr (Or.inl rfl))
      have hsm' := hIa ▸ hsm; rw [mem_fenceCells_iff] at hsm'
      rcases hsm' with h | h <;> omega
    have hg12 : g = 1 ∨ g = 2 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hgW; omega
    refine ⟨fun hev ↦ ?_, fun _ ↦ ?_⟩
    · exfalso; subst has; exact (Nat.not_even_iff_odd.mpr ha_odd) hev
    · rcases hg12 with rfl | rfl
      · exact Or.inl (by rw [hIa, has])
      · exact Or.inr (by rw [hIa, has])

private lemma fence_part_at_closed {m n : ℕ} (k : ℕ) {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T) {F : Finset ℕ}
    (hF : IsClosedFrontier T F) (hsub : Finset.range k ⊆ F) (hkF : k ∉ F) (hk : k < 2 * n) :
    T.part k ∈ T.parts ∧ Disjoint (T.part k) F ∧
      (Even k → T.part k = fenceCells m k) ∧
      (Odd k → T.part k = fenceCells 0 k ∨ T.part k = fenceCells 1 k) := by
  have hkr := Finset.mem_range.mpr hk
  have hpm := T.part_mem.mpr hkr
  have hdisj : Disjoint (T.part k) F := by
    rcases (isClosedFrontier_iff.mp hF).2 (T.part k) hpm with hs | hd
    · exact absurd (hs (T.mem_part hkr)) hkF
    · exact hd
  have hmin : ∀ x ∈ T.part k, k ≤ x := fun x hx ↦ by
    by_contra hlt; exact Finset.disjoint_left.mp hdisj hx (hsub (Finset.mem_range.mpr (by omega)))
  have hfp := fence_part_of_min hT hk hmin
  exact ⟨hpm, hdisj, hfp.1, hfp.2⟩

private lemma filter_disjoint_union_block {N : ℕ} {T : Finpartition (Finset.range N)}
    {F : Finset ℕ} {B : Finset (Finset ℕ)}
    (hB : ∀ J ∈ B, J ∈ T.parts) (hBdisj : ∀ J ∈ B, Disjoint J F) :
    T.parts.filter (fun I ↦ Disjoint I F) =
      B ∪ T.parts.filter (fun I ↦ Disjoint I (F ∪ B.biUnion id)) := by
  ext I
  simp only [Finset.mem_union, Finset.mem_filter, Finset.disjoint_union_right]
  constructor
  · rintro ⟨hI, hIdF⟩
    by_cases hIB : I ∈ B
    · exact Or.inl hIB
    · refine Or.inr ⟨hI, hIdF, ?_⟩
      rw [Finset.disjoint_biUnion_right]
      intro J hJ
      exact T.disjoint hI (hB J hJ) (fun heq ↦ hIB (heq ▸ hJ))
  · rintro (hIB | ⟨hI, hIdF, _⟩)
    · exact ⟨hB I hIB, hBdisj I hIB⟩
    · exact ⟨hI, hIdF⟩

private lemma isClosedFrontier_union_block {N : ℕ} {T : Finpartition (Finset.range N)}
    {F : Finset ℕ} {B : Finset (Finset ℕ)} (hF : IsClosedFrontier T F)
    (hB : ∀ J ∈ B, J ∈ T.parts) :
    IsClosedFrontier T (F ∪ B.biUnion id) := by
  rw [isClosedFrontier_iff]
  refine ⟨Finset.union_subset (isClosedFrontier_iff.mp hF).1
      (Finset.biUnion_subset.mpr fun J hJ ↦ T.subset (hB J hJ)), fun I hI ↦ ?_⟩
  rcases (isClosedFrontier_iff.mp hF).2 I hI with hIF | hIdF
  · exact Or.inl (Finset.Subset.trans hIF Finset.subset_union_left)
  · by_cases hIB : I ∈ B
    · exact Or.inl (Finset.Subset.trans (Finset.subset_biUnion_of_mem id hIB)
        Finset.subset_union_right)
    · refine Or.inr (Finset.disjoint_union_right.mpr ⟨hIdF, ?_⟩)
      rw [Finset.disjoint_biUnion_right]
      intro J hJ
      exact T.disjoint hI (hB J hJ) (fun heq ↦ hIB (heq ▸ hJ))

private lemma fenceToWalkAux_spec {m n : ℕ} {T : Finpartition (Finset.range (2 * n))}
    (hT : IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T) :
    ∀ d s p, 2 * n - (s + (if p = 0 then 0 else 1)) = d →
      (p = 0 ↔ Even s) → p ≤ m →
      s + (if p = 0 then 0 else 1) ≤ 2 * n →
      IsClosedFrontier T (fenceFrontier s p) →
      let w := fenceToWalkAux m n T s p
      walkState m p w = some 0 ∧
        s + (if p = 0 then 0 else 1) + 2 * walkFenceTiles m p w = 2 * n ∧
        T.parts.filter (fun I ↦ Disjoint I (fenceFrontier s p)) = walkToFenceParts m s p w := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro s p hd hinv hpm hle hclosed
    subst hd
    have hcl := isClosedFrontier_iff.mp hclosed
    by_cases hlt : s + (if p = 0 then 0 else 1) < 2 * n
    · have hs_lt : s < 2 * n := by split_ifs at hlt <;> omega
      have hfp := fence_part_at_closed s hT hclosed (range_subset_fenceFrontier s p)
        (not_mem_fenceFrontier_self s p) hs_lt
      by_cases hp0 : p = 0
      · subst hp0
        have hev := hinv.mp rfl
        have hF : T.part s = fenceCells m s := hfp.2.2.1 hev
        have hw_eq : fenceToWalkAux m n T s 0 =
            true :: fenceToWalkAux m n T (if m = 0 then s + 2 else s + 1) m := by
          rw [fenceToWalkAux_eq]; simp [hs_lt]
        rw [hw_eq]
        have hadv := fenceAdvance_inv (m := m) (s := s) (p := 0) true ⟨hinv, hpm⟩
          (fun h ↦ by cases h)
        dsimp only [fenceAdvance] at hadv
        have hadv_len : (if m = 0 then s + 2 else s + 1) + (if m = 0 then 0 else 1) = s + 2 := by
          simpa using hadv.2.2.1
        have hclosed' : IsClosedFrontier T (fenceFrontier (if m = 0 then s + 2 else s + 1) m) := by
          rw [← fenceFrontier_union_F_zero, ← hF]; exact isClosedFrontier_union hclosed hfp.1
        have hle' : (if m = 0 then s + 2 else s + 1) + (if m = 0 then 0 else 1) ≤ 2 * n := by
          have htop := Finset.mem_range.mp (T.subset hfp.1
            (hF ▸ mem_fenceCells_iff.mpr (Or.inr rfl)))
          split_ifs with hm0 <;> omega
        have hih := ih (2 * n - ((if m = 0 then s + 2 else s + 1) + (if m = 0 then 0 else 1)))
          (by rw [hadv_len]; simp only [↓reduceIte, add_zero] at hlt ⊢; omega)
          (if m = 0 then s + 2 else s + 1) m rfl hadv.1 le_rfl hle' hclosed'
        have hfilt_eq := filter_disjoint_union_block (B := {fenceCells m s})
          (fun J hJ ↦ by rw [Finset.mem_singleton] at hJ; subst hJ; exact hF ▸ hfp.1)
          (fun J hJ ↦ by rw [Finset.mem_singleton] at hJ; subst hJ; exact hF ▸ hfp.2.1)
        rw [Finset.singleton_biUnion, id_eq, fenceFrontier_union_F_zero] at hfilt_eq
        refine ⟨?_, ?_, ?_⟩
        · rw [walkState_cons_true, Nat.sub_zero]; exact hih.1
        · rw [walkFenceTiles_cons_true, zero_add, Nat.sub_zero]
          rw [hadv_len] at hih; simp only [↓reduceIte, add_zero] at hih ⊢; omega
        · rw [hfilt_eq, walkToFenceParts]; dsimp only [fenceStepTiles, fenceAdvance]
          simp only [↓reduceIte, Finset.singleton_union]; rw [hih.2.2]
      · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
        have hlt1 : s + 1 < 2 * n := by simpa [hp0] using hlt
        have hodd : Odd s := Nat.not_even_iff_odd.mp fun hs ↦ hp0 (hinv.mpr hs)
        have hs2p_lt : s + 2 * p < 2 * n :=
          Finset.mem_range.mp (hcl.1 (by simp [fenceFrontier, hp0]))
        rcases hfp.2.2.2 hodd with hS | hf
        · have hs1 : s + 1 ∈ T.part s := by rw [hS]; simp [mem_fenceCells_iff]
          have hw_eq : fenceToWalkAux m n T s p =
              false :: fenceToWalkAux m n T (if p = 1 then s + 3 else s + 2) (p - 1) := by
            rw [fenceToWalkAux_eq]; simp [hlt1, hp0, hs1]
          rw [hw_eq]
          have hadv := fenceAdvance_inv (m := m) (s := s) (p := p) false ⟨hinv, hpm⟩ (fun _ ↦ hp1)
          dsimp only [fenceAdvance] at hadv
          have hadv_len : (if p = 1 then s + 3 else s + 2) + (if p - 1 = 0 then 0 else 1) =
              s + 3 := by
            simpa [hp0] using hadv.2.2.1
          have hclosed' : IsClosedFrontier T
              (fenceFrontier (if p = 1 then s + 3 else s + 2) (p - 1)) := by
            rw [← fenceFrontier_union_S_bar hp1, ← hS]; exact isClosedFrontier_union hclosed hfp.1
          have hle' : (if p = 1 then s + 3 else s + 2) + (if p - 1 = 0 then 0 else 1) ≤ 2 * n := by
            rw [hadv_len]; omega
          have hih := ih (2 * n - ((if p = 1 then s + 3 else s + 2) + (if p - 1 = 0 then 0 else 1)))
            (by rw [hadv_len]; simp only [hp0, ↓reduceIte] at hlt ⊢; omega)
            (if p = 1 then s + 3 else s + 2) (p - 1) rfl hadv.1 hadv.2.1 hle' hclosed'
          have hfilt_eq := filter_disjoint_union_block (B := {fenceCells 0 s})
            (fun J hJ ↦ by rw [Finset.mem_singleton] at hJ; subst hJ; exact hS ▸ hfp.1)
            (fun J hJ ↦ by rw [Finset.mem_singleton] at hJ; subst hJ; exact hS ▸ hfp.2.1)
          rw [Finset.singleton_biUnion, id_eq, fenceFrontier_union_S_bar hp1] at hfilt_eq
          refine ⟨?_, ?_, ?_⟩
          · rw [walkState_cons_false]; simp only [show 0 < p from hp1, ↓reduceIte]; exact hih.1
          · rw [walkFenceTiles_cons_false]
            rw [hadv_len] at hih; simp only [hp0, ↓reduceIte] at hih ⊢; omega
          · rw [hfilt_eq, walkToFenceParts]; dsimp only [fenceStepTiles, fenceAdvance]
            simp only [Finset.singleton_union]; rw [hih.2.2]
        · have hs1_not : s + 1 ∉ T.part s := by rw [hf, mem_fenceCells_iff]; omega
          have hw_eq : fenceToWalkAux m n T s p =
              true :: fenceToWalkAux m n T (if p = m then s + 2 * p + 3 else s + 2 * p + 2)
                (m - p) := by
            rw [fenceToWalkAux_eq]; simp [hlt1, hp0, hs1_not]
          rw [hw_eq]
          have hadv := fenceAdvance_inv (m := m) (s := s) (p := p) true ⟨hinv, hpm⟩
            (fun h ↦ by cases h)
          dsimp only [fenceAdvance] at hadv
          have hadv_len : (if p = m then s + 2 * p + 3 else s + 2 * p + 2) +
              (if m - p = 0 then 0 else 1) = s + 2 * p + 3 := by
            have h := hadv.2.2.1; simp [hp0] at h; omega
          have hcl0 : IsClosedFrontier T (fenceFrontier s p ∪ fenceCells 1 s) :=
            hf ▸ isClosedFrontier_union hclosed hfp.1
          have hfp1 := fence_part_at_closed (s + 1) hT hcl0
            (fun x hx ↦ by
              rw [Finset.mem_range] at hx
              by_cases hxs : x < s
              · exact Finset.mem_union_left _ (mem_fenceFrontier_of_lt hxs)
              · exact Finset.mem_union_right _ (mem_fenceCells_iff.mpr (Or.inl (by omega))))
            (by simp only [Finset.mem_union, fenceFrontier, hp0, ↓reduceIte, Finset.mem_range,
                  Finset.mem_singleton, mem_fenceCells_iff]; omega)
            (by omega)
          have hF1 : T.part (s + 1) = fenceCells m (s + 1) := hfp1.2.2.1 hodd.add_one
          have hcl1 : IsClosedFrontier T
              (fenceFrontier s p ∪ fenceCells 1 s ∪ fenceCells m (s + 1)) :=
            hF1 ▸ isClosedFrontier_union hcl0 hfp1.1
          have hstep_base : ∀ t ≤ p - 1,
              (∀ k < t, fenceCells 1 (s + 2 * k + 2) ∈ T.parts) ∧
                IsClosedFrontier T (fenceFrontier s p ∪ fenceCells 1 s ∪ fenceCells m (s + 1) ∪
                  (Finset.range t).biUnion (fun r ↦ fenceCells 1 (s + 2 * r + 2))) := by
            intro t
            induction t with
            | zero => intro _; exact ⟨fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, by simpa using hcl1⟩
            | succ t' iht =>
              intro ht'
              rcases iht (by omega) with ⟨ihm, ihcl⟩
              let sk := s + 2 * t' + 2
              have hfpk := fence_part_at_closed sk hT ihcl
                (fun x hx ↦ by
                  rw [Finset.mem_range] at hx
                  dsimp [sk] at hx
                  by_cases hxs : x < s
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_union_left _ (mem_fenceFrontier_of_lt hxs)))
                  · by_cases hx0 : x = s
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_right _ (mem_fenceCells_iff.mpr (Or.inl hx0))))
                    · by_cases hx1 : x = s + 1
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _
                          (mem_fenceCells_iff.mpr (Or.inl hx1)))
                      · by_cases hx3 : x = s + 3
                        · exact Finset.mem_union_left _ (Finset.mem_union_left _
                            (Finset.mem_union_right _ (mem_fenceCells_iff.mpr (Or.inr hx3))))
                        · by_cases hpar : (x - s) % 2 = 0
                          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                              ⟨(x - s - 2) / 2, Finset.mem_range.mpr (by omega),
                                mem_fenceCells_iff.mpr (Or.inl (by omega))⟩)
                          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                              ⟨(x - s - 5) / 2, Finset.mem_range.mpr (by omega),
                                mem_fenceCells_iff.mpr (Or.inr (by omega))⟩))
                (by simp only [sk, Finset.mem_union, fenceFrontier, hp0, ↓reduceIte,
                      Finset.mem_range, Finset.mem_singleton, mem_fenceCells_iff,
                      Finset.mem_biUnion]; omega)
                (by omega)
              have hodd_k : Odd sk := by
                rcases hodd with ⟨q, rfl⟩; exact ⟨q + t' + 1, by dsimp [sk]; omega⟩
              have hsk1_in : sk + 1 ∈ fenceFrontier s p ∪ fenceCells 1 s ∪ fenceCells m (s + 1) ∪
                  (Finset.range t').biUnion (fun r ↦ fenceCells 1 (s + 2 * r + 2)) := by
                rcases Nat.eq_zero_or_pos t' with rfl | ht'0
                · refine Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ ?_))
                  simp [sk, mem_fenceCells_iff]
                · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨t' - 1, Finset.mem_range.mpr (by omega), ?_⟩)
                  simp only [sk, mem_fenceCells_iff]; omega
              have hfk : T.part sk = fenceCells 1 sk := by
                rcases hfpk.2.2.2 hodd_k with hSk | hfk
                · exact absurd (Finset.disjoint_left.mp hfpk.2.1
                    (hSk ▸ mem_fenceCells_iff.mpr (Or.inr rfl)) hsk1_in) id
                · exact hfk
              refine ⟨fun k hk ↦ ?_, ?_⟩
              · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkt | rfl
                · exact ihm k hkt
                · exact hfk ▸ hfpk.1
              · rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm
                  (fenceCells 1 (s + 2 * t' + 2)), ← Finset.union_assoc]
                exact hfk ▸ isClosedFrontier_union ihcl hfpk.1
          have hblock_sub : ∀ I ∈ fenceStepTiles m s p true, I ∈ T.parts := by
            intro I hI
            simp only [fenceStepTiles, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton, Finset.mem_image] at hI
            rcases hI with (rfl | rfl) | ⟨t, ht, rfl⟩
            · exact hf ▸ hfp.1
            · exact hF1 ▸ hfp1.1
            · exact (hstep_base (p - 1) le_rfl).1 t (Finset.mem_range.mp ht)
          have hclosed' : IsClosedFrontier T
              (fenceFrontier (if p = m then s + 2 * p + 3 else s + 2 * p + 2) (m - p)) := by
            rw [← fenceFrontier_union_block hp1 hpm]
            exact isClosedFrontier_union_block hclosed hblock_sub
          have hle' : (if p = m then s + 2 * p + 3 else s + 2 * p + 2) +
              (if m - p = 0 then 0 else 1) ≤ 2 * n := by
            have hm_mem : fenceCells m (s + 1) ∈ fenceStepTiles m s p true := by
              simp [fenceStepTiles, hp0]
            have htop_lt := Finset.mem_range.mp (T.subset (hblock_sub _ hm_mem)
              (mem_fenceCells_iff.mpr (Or.inr rfl)))
            rw [hadv_len]
            omega
          have hadv1' : (m - p = 0 ↔ Even (if p = m then s + 2 * p + 3 else s + 2 * p + 2)) := by
            simpa [hp0] using hadv.1
          have hadv2' : m - p ≤ m := Nat.sub_le m p
          have hih := ih (2 * n - ((if p = m then s + 2 * p + 3 else s + 2 * p + 2) +
              (if m - p = 0 then 0 else 1)))
            (by rw [hadv_len]; simp only [hp0, ↓reduceIte] at hlt ⊢; omega)
            (if p = m then s + 2 * p + 3 else s + 2 * p + 2) (m - p) rfl hadv1' hadv2' hle'
            hclosed'
          have hfilt_eq := filter_disjoint_union_block hblock_sub
            ((fenceStepTiles_properties true ⟨hinv, hpm⟩ (fun h ↦ by cases h)).2.1)
          rw [fenceFrontier_union_block hp1 hpm] at hfilt_eq
          refine ⟨?_, ?_, ?_⟩
          · rw [walkState_cons_true]; exact hih.1
          · rw [walkFenceTiles_cons_true]
            rw [hadv_len] at hih; simp only [hp0, ↓reduceIte] at hih ⊢; omega
          · rw [hfilt_eq, walkToFenceParts]; dsimp only [fenceAdvance]
            simp only [hp0, ↓reduceIte]; rw [hih.2.2]
    · have hs_eq : s = 2 * n ∧ p = 0 := by
        split_ifs at hlt with hp0
        · exact ⟨by omega, hp0⟩
        · have hmem : s + 2 * p ∈ fenceFrontier s p := by simp [fenceFrontier, hp0]
          have := Finset.mem_range.mp (hcl.1 hmem)
          omega
      rcases hs_eq with ⟨rfl, rfl⟩
      have hw_eq : fenceToWalkAux m n T (2 * n) 0 = [] := by
        rw [fenceToWalkAux_eq]; simp
      rw [hw_eq]
      have hfilt : T.parts.filter (fun I ↦ Disjoint I (fenceFrontier (2 * n) 0)) = ∅ := by
        ext I; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hI, hId⟩
        rcases T.nonempty_of_mem_parts hI with ⟨x, hx⟩
        have hxr := Finset.mem_range.mp (T.subset hI hx)
        exact Finset.disjoint_left.mp hId hx (mem_fenceFrontier_of_lt hxr)
      exact ⟨by simp, by simp, by simp [walkToFenceParts, hfilt]⟩

private lemma walkToFenceParts_inj {m : ℕ} (w₁ : List Bool) :
    ∀ s p (w₂ : List Bool), (p = 0 ↔ Even s) → p ≤ m →
      walkState m p w₁ = some 0 → walkState m p w₂ = some 0 →
      walkToFenceParts m s p w₁ = walkToFenceParts m s p w₂ → w₁ = w₂ := by
  induction w₁ with
  | nil =>
    intro s p w₂ _ _ _ hw₂ heq
    cases w₂ with
    | nil => rfl
    | cons b ws =>
      exfalso
      have hne : (fenceStepTiles m s p b).Nonempty := by
        cases b with
        | false => exact ⟨fenceCells 0 s, by simp [fenceStepTiles]⟩
        | true =>
          by_cases hp0 : p = 0
          · exact ⟨fenceCells m s, by simp [fenceStepTiles, hp0]⟩
          · exact ⟨fenceCells 1 s, by simp [fenceStepTiles, hp0]⟩
      rcases hne with ⟨I, hI⟩
      have hmem : I ∈ walkToFenceParts m s p [] := by
        rw [heq, walkToFenceParts]; exact Finset.mem_union_left _ hI
      simp [walkToFenceParts] at hmem
  | cons b₁ ws₁ ih =>
    intro s p w₂ hinv hpm hw₁ hw₂ heq
    cases w₂ with
    | nil =>
      exfalso
      have hne : (fenceStepTiles m s p b₁).Nonempty := by
        cases b₁ with
        | false => exact ⟨fenceCells 0 s, by simp [fenceStepTiles]⟩
        | true =>
          by_cases hp0 : p = 0
          · exact ⟨fenceCells m s, by simp [fenceStepTiles, hp0]⟩
          · exact ⟨fenceCells 1 s, by simp [fenceStepTiles, hp0]⟩
      rcases hne with ⟨I, hI⟩
      have hmem : I ∈ walkToFenceParts m s p [] := by
        rw [← heq, walkToFenceParts]; exact Finset.mem_union_left _ hI
      simp [walkToFenceParts] at hmem
    | cons b₂ ws₂ =>
      have hb_pos : ∀ b (ws : List Bool), walkState m p (b :: ws) = some 0 → b = false → 0 < p := by
        rintro b ws hws rfl
        simp only [walkState_cons_false] at hws; split_ifs at hws with hpos; exact hpos
      have hadv₁ := fenceAdvance_inv b₁ ⟨hinv, hpm⟩ (hb_pos b₁ ws₁ hw₁)
      have hadv₂ := fenceAdvance_inv b₂ ⟨hinv, hpm⟩ (hb_pos b₂ ws₂ hw₂)
      have hw_tail : ∀ b (ws : List Bool) (hbp : b = false → 0 < p),
          walkState m p (b :: ws) = some 0 →
          walkState m (fenceAdvance m s p b).2 ws = some 0 := by
        intro b ws hbp hws
        rw [(fenceAdvance_inv b ⟨hinv, hpm⟩ hbp).2.2.2]
        cases b with
        | true => simpa using hws
        | false => simp only [walkState_cons_false] at hws; split_ifs at hws; exact hws
      have hw₁' := hw_tail b₁ ws₁ (hb_pos b₁ ws₁ hw₁) hw₁
      have hw₂' := hw_tail b₂ ws₂ (hb_pos b₂ ws₂ hw₂) hw₂
      have hnot_in_tail : ∀ b (ws : List Bool) (hbp : b = false → 0 < p),
          walkState m (fenceAdvance m s p b).2 ws = some 0 →
          ∀ J ∈ fenceStepTiles m s p b,
            J ∉ walkToFenceParts m (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 ws := by
        intro b ws hbp hws J hJ hJmem
        have hadvb := fenceAdvance_inv b ⟨hinv, hpm⟩ hbp
        have hspec := walkToFenceParts_spec ws (fenceAdvance m s p b).1 (fenceAdvance m s p b).2
          hadvb.1 hadvb.2.1 hws
        have hsub : J ⊆ fenceFrontier (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 := by
          cases b with
          | false =>
            dsimp only [fenceAdvance, fenceStepTiles] at hJ ⊢
            rw [Finset.mem_singleton] at hJ; subst hJ
            rw [← fenceFrontier_union_S_bar (hbp rfl)]; exact Finset.subset_union_right
          | true =>
            by_cases hp0 : p = 0
            · subst hp0; dsimp only [fenceAdvance, fenceStepTiles] at hJ ⊢
              simp only [↓reduceIte, Finset.mem_singleton] at hJ; subst hJ
              simp only [↓reduceIte]
              rw [← fenceFrontier_union_F_zero]; exact Finset.subset_union_right
            · dsimp only [fenceAdvance]
              simp only [hp0, ↓reduceIte]
              rw [← fenceFrontier_union_block (Nat.pos_of_ne_zero hp0) hpm]
              exact Finset.Subset.trans (Finset.subset_biUnion_of_mem id hJ)
                Finset.subset_union_right
        have hdisj := Disjoint.mono_right hsub (hspec.2.1 J hJmem)
        rcases (fenceStepTiles_properties b ⟨hinv, hpm⟩ hbp).1 J hJ with ⟨x, hxJ⟩
        exact (Finset.disjoint_left.mp hdisj hxJ hxJ).elim
      have hb_eq : b₁ = b₂ := by
        by_cases hp0 : p = 0
        · subst hp0
          cases b₁ <;> cases b₂
          · simp at hw₁
          · simp at hw₁
          · simp at hw₂
          · rfl
        · have hs_not_tail : ∀ b (ws : List Bool) (hbp : b = false → 0 < p),
              walkState m (fenceAdvance m s p b).2 ws = some 0 →
              ∀ I ∈ walkToFenceParts m (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 ws,
                s ∉ I := by
            intro b ws hbp hws I hI hsI
            have hadvb := fenceAdvance_inv b ⟨hinv, hpm⟩ hbp
            have hspec := walkToFenceParts_spec ws (fenceAdvance m s p b).1
              (fenceAdvance m s p b).2 hadvb.1 hadvb.2.1 hws
            have hsF : s ∈ fenceFrontier (fenceAdvance m s p b).1 (fenceAdvance m s p b).2 := by
              cases b <;> dsimp only [fenceAdvance] <;> split_ifs <;>
                exact mem_fenceFrontier_of_lt (by omega)
            exact Finset.disjoint_left.mp (hspec.2.1 I hI) hsI hsF
          cases b₁ <;> cases b₂
          · rfl
          · exfalso
            have hmem : fenceCells 0 s ∈ walkToFenceParts m s p (true :: ws₂) := by
              rw [← heq, walkToFenceParts]; exact Finset.mem_union_left _ (by simp [fenceStepTiles])
            rw [walkToFenceParts, Finset.mem_union] at hmem
            rcases hmem with hstep | htail
            · simp only [fenceStepTiles, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_image] at hstep
              rcases hstep with (h | h) | ⟨t, _, h⟩
              · have hs1 := h ▸ (mem_fenceCells_iff.mpr (Or.inr rfl) : s + 1 ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs1; omega
              · have hs0 := h ▸ (mem_fenceCells_iff.mpr (Or.inl rfl) : s ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs0; omega
              · have hs0 := h ▸ (mem_fenceCells_iff.mpr (Or.inl rfl) : s ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs0; omega
            · exact hs_not_tail true ws₂ (hb_pos true ws₂ hw₂) hw₂' _ htail
                (mem_fenceCells_iff.mpr (Or.inl rfl))
          · exfalso
            have hmem : fenceCells 0 s ∈ walkToFenceParts m s p (true :: ws₁) := by
              rw [heq, walkToFenceParts]; exact Finset.mem_union_left _ (by simp [fenceStepTiles])
            rw [walkToFenceParts, Finset.mem_union] at hmem
            rcases hmem with hstep | htail
            · simp only [fenceStepTiles, hp0, ↓reduceIte, Finset.mem_union, Finset.mem_insert,
                Finset.mem_singleton, Finset.mem_image] at hstep
              rcases hstep with (h | h) | ⟨t, _, h⟩
              · have hs1 := h ▸ (mem_fenceCells_iff.mpr (Or.inr rfl) : s + 1 ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs1; omega
              · have hs0 := h ▸ (mem_fenceCells_iff.mpr (Or.inl rfl) : s ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs0; omega
              · have hs0 := h ▸ (mem_fenceCells_iff.mpr (Or.inl rfl) : s ∈ fenceCells 0 s)
                simp only [mem_fenceCells_iff] at hs0; omega
            · exact hs_not_tail true ws₁ (hb_pos true ws₁ hw₁) hw₁' _ htail
                (mem_fenceCells_iff.mpr (Or.inl rfl))
          · rfl
      subst hb_eq
      have hdisj₁ : Disjoint (fenceStepTiles m s p b₁)
          (walkToFenceParts m (fenceAdvance m s p b₁).1 (fenceAdvance m s p b₁).2 ws₁) :=
        Finset.disjoint_left.mpr fun J hJ ↦ hnot_in_tail b₁ ws₁ (hb_pos b₁ ws₁ hw₁) hw₁' J hJ
      have hdisj₂ : Disjoint (fenceStepTiles m s p b₁)
          (walkToFenceParts m (fenceAdvance m s p b₁).1 (fenceAdvance m s p b₁).2 ws₂) :=
        Finset.disjoint_left.mpr fun J hJ ↦ hnot_in_tail b₁ ws₂ (hb_pos b₁ ws₂ hw₂) hw₂' J hJ
      have htail_eq :
          walkToFenceParts m (fenceAdvance m s p b₁).1 (fenceAdvance m s p b₁).2 ws₁ =
            walkToFenceParts m (fenceAdvance m s p b₁).1 (fenceAdvance m s p b₁).2 ws₂ := by
        have hsdiff := congrArg (fun S ↦ S \ fenceStepTiles m s p b₁) heq
        dsimp only [walkToFenceParts] at hsdiff
        rwa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] at hsdiff
      congr 1
      exact ih (fenceAdvance m s p b₁).1 (fenceAdvance m s p b₁).2 ws₂ hadv₁.1 hadv₁.2.1
        hw₁' hw₂' htail_eq

private lemma isClosedFrontier_fenceFrontier_zero_zero {n : ℕ}
    (T : Finpartition (Finset.range (2 * n))) :
    IsClosedFrontier T (fenceFrontier 0 0) := by
  rw [isClosedFrontier_iff]; simp [fenceFrontier]

private noncomputable def fenceTilingEquivWalk (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T' } ≃
      { w : List Bool // IsValidSection3Walk m n w } where
  toFun T :=
    have hspec := fenceToWalkAux_spec T.2 (2 * n) 0 0 rfl (by simp) (Nat.zero_le m)
      (by simp) (isClosedFrontier_fenceFrontier_zero_zero T.1)
    have hlen : walkFenceTiles m 0 (fenceToWalkAux m n T.1 0 0) = n := by
      have h2 := hspec.2.1
      simp only [↓reduceIte, zero_add] at h2; omega
    ⟨fenceToWalkAux m n T.1 0 0, isValidSection3Walk_iff.mpr
      ⟨walk_nonempty_of_fenceTiles_pos (by rw [hlen]; exact hn), hspec.1, hlen⟩⟩
  invFun w :=
    have hw := isValidSection3Walk_iff.mp w.2
    ⟨walkToFencePartition m n w.1 hw.2.1 hw.2.2,
      walkToFencePartition_isWFence w.1 hw.2.1 hw.2.2⟩
  left_inv T := by
    apply Subtype.ext; ext I
    have hspec := fenceToWalkAux_spec T.2 (2 * n) 0 0 rfl (by simp) (Nat.zero_le m)
      (by simp) (isClosedFrontier_fenceFrontier_zero_zero T.1)
    dsimp only
    rw [walkToFencePartition_parts, ← hspec.2.2]
    have hF0 : fenceFrontier 0 0 = ∅ := by simp [fenceFrontier]
    rw [hF0]; simp
  right_inv w := by
    apply Subtype.ext; dsimp only
    have hw := isValidSection3Walk_iff.mp w.2
    let T := walkToFencePartition m n w.1 hw.2.1 hw.2.2
    have hT := walkToFencePartition_isWFence w.1 hw.2.1 hw.2.2
    have hspec := fenceToWalkAux_spec hT (2 * n) 0 0 rfl (by simp) (Nat.zero_le m)
      (by simp) (isClosedFrontier_fenceFrontier_zero_zero T)
    have hF0 : fenceFrontier 0 0 = ∅ := by simp [fenceFrontier]
    have hparts_eq :
        walkToFenceParts m 0 0 (fenceToWalkAux m n T 0 0) = walkToFenceParts m 0 0 w.1 := by
      rw [← hspec.2.2, walkToFencePartition_parts, hF0]; simp
    exact walkToFenceParts_inj (fenceToWalkAux m n T 0 0) 0 0 w.1 (by simp) (Nat.zero_le m)
      hspec.1 hw.2.1 hparts_eq

end FenceWalkBijection

section MixedMetatileEnumeration

/-- Explicit bijection between canonical pair representatives of mixed `(1, m + 2)`-comb metatiles
of length `n + 1` (`1 ≤ n`, starting with `{0}`) and `{-2, -1, m}`-fence tilings of an `n`-board
(`Finset.range (2 * n)`). -/
noncomputable def headZeroMixedMetatilesEquivWFenceTilings (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    { T : Finpartition (Finset.range (2 * (n + 1))) //
        IsMixedCombMetatile 1 (m + 2) (n + 1) T ∧ {0} ∈ T.parts } ≃
      { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T' } :=
  (headZeroCombEquivWalk m hn).trans (fenceTilingEquivWalk m hn).symm

private lemma slotSwap_one_eq_zero : slotSwap 1 = 0 := by decide
private lemma slotSwap_zero_eq_one : slotSwap 0 = 1 := by decide

/-- Explicit `2`-to-`1` equivalence partitioning all mixed `(1, m + 2)`-comb metatiles of length
`n + 1` (`1 ≤ n`) into slot-swapped pairs indexed by `Bool × wFenceTilings {-2, -1, m} n`. -/
noncomputable def boolProdWFenceTilingsEquivMixedCombMetatiles (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Bool × { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T' } ≃
      { T : Finpartition (Finset.range (2 * (n + 1))) //
        IsMixedCombMetatile 1 (m + 2) (n + 1) T } where
  toFun p :=
    let T₀ := (headZeroMixedMetatilesEquivWFenceTilings m hn).symm p.2
    if p.1 then ⟨slotSwapPartition T₀.1, isMixedCombMetatile_slotSwapPartition_iff.mpr T₀.2.1⟩
    else ⟨T₀.1, T₀.2.1⟩
  invFun T := by
    classical
    exact if h0 : {0} ∈ T.1.parts then
      (false, headZeroMixedMetatilesEquivWFenceTilings m hn ⟨T.1, T.2, h0⟩)
    else
      have h1 : {1} ∈ T.1.parts := by
        rcases part_zero_or_one_singleton_of_isMixed T.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact (h0 h).elim
        · exact h
      have hswap0 : {0} ∈ (slotSwapPartition T.1).parts := by
        rw [parts_slotSwapPartition, Finset.mem_image]
        exact ⟨{1}, h1, by rw [Finset.image_singleton, slotSwap_one_eq_zero]⟩
      (true, headZeroMixedMetatilesEquivWFenceTilings m hn
        ⟨slotSwapPartition T.1, isMixedCombMetatile_slotSwapPartition_iff.mpr T.2, hswap0⟩)
  left_inv p := by
    classical
    rcases p with ⟨b, T'⟩
    let T₀ := (headZeroMixedMetatilesEquivWFenceTilings m hn).symm T'
    cases b with
    | false =>
      dsimp only
      have hT₀ : {0} ∈ ((headZeroMixedMetatilesEquivWFenceTilings m hn).symm T').1.parts :=
        T₀.2.2
      simp only [Bool.false_eq_true, ↓reduceIte, eq_true hT₀, ↓reduceDIte]
      exact Prod.ext rfl ((headZeroMixedMetatilesEquivWFenceTilings m hn).apply_symm_apply T')
    | true =>
      dsimp only
      simp only [↓reduceIte]
      have hnot0 : {0} ∉ (slotSwapPartition T₀.1).parts := by
        intro h0
        have h1 : {1} ∈ T₀.1.parts := by
          rw [parts_slotSwapPartition, Finset.mem_image] at h0
          rcases h0 with ⟨I, hI, hIeq⟩
          have hinv := congrArg (Finset.image slotSwap) hIeq
          have hinv' : (I.image slotSwap).image slotSwap = I := by
            ext x; simp only [Finset.mem_image]
            exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ by rw [← hx, ← hy, slotSwap_slotSwap]; exact hz,
              fun hx ↦ ⟨slotSwap x, ⟨x, hx, rfl⟩, slotSwap_slotSwap x⟩⟩
          rw [hinv', Finset.image_singleton, slotSwap_zero_eq_one] at hinv
          rwa [← hinv]
        rcases part_zero_or_one_singleton_of_isMixed T₀.2.1 with ⟨_, hno1⟩ | ⟨_, hno0⟩
        · exact hno1 h1
        · exact hno0 T₀.2.2
      dsimp only [T₀] at hnot0
      simp only [eq_false hnot0, ↓reduceDIte]
      refine Prod.ext rfl ?_
      have hsub :
          (⟨slotSwapPartition (slotSwapPartition T₀.1),
            isMixedCombMetatile_slotSwapPartition_iff.mpr
              (isMixedCombMetatile_slotSwapPartition_iff.mpr T₀.2.1),
            by simpa using T₀.2.2⟩ :
            { T // IsMixedCombMetatile 1 (m + 2) (n + 1) T ∧ {0} ∈ T.parts }) = T₀ :=
        Subtype.ext (slotSwapPartition_slotSwapPartition T₀.1)
      rw [hsub]
      exact (headZeroMixedMetatilesEquivWFenceTilings m hn).apply_symm_apply T'
  right_inv T := by
    classical
    dsimp only
    by_cases h0 : {0} ∈ T.1.parts
    · simp only [eq_true h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hsymm := (headZeroMixedMetatilesEquivWFenceTilings m hn).symm_apply_apply
        ⟨T.1, T.2, h0⟩
      have hval := congrArg Subtype.val hsymm
      exact Subtype.ext hval
    · simp only [eq_false h0, ↓reduceDIte, ↓reduceIte]
      have h1 : {1} ∈ T.1.parts := by
        rcases part_zero_or_one_singleton_of_isMixed T.2 with ⟨h, _⟩ | ⟨h, _⟩
        · exact (h0 h).elim
        · exact h
      have hswap0 : {0} ∈ (slotSwapPartition T.1).parts := by
        rw [parts_slotSwapPartition, Finset.mem_image]
        exact ⟨{1}, h1, by rw [Finset.image_singleton, slotSwap_one_eq_zero]⟩
      have hsymm := (headZeroMixedMetatilesEquivWFenceTilings m hn).symm_apply_apply
        ⟨slotSwapPartition T.1, isMixedCombMetatile_slotSwapPartition_iff.mpr T.2, hswap0⟩
      have hval := congrArg Subtype.val hsymm
      dsimp only at hval
      apply Subtype.ext
      dsimp only
      rw [hval, slotSwapPartition_slotSwapPartition]

/-- For all `m ≥ 0` and `l > 1`, the number of mixed `(1, m + 2)`-comb metatiles of length `l`
equals `2 * P_{l - 1}^{\{-2, -1, m\}}`. -/
theorem mixedCombMetatileCount_one_add_two (m : ℕ) {l : ℕ} (hl : 1 < l) :
    mixedCombMetatileCount 1 (m + 2) l =
      2 * restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((l : ℤ) - 1) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, l = n + 1 := ⟨l - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  rw [mixedCombMetatileCount_def, ← Fintype.card_coe (mixedCombMetatiles 1 (m + 2) (n + 1))]
  have he1 : ↥(mixedCombMetatiles 1 (m + 2) (n + 1)) ≃
      { T : Finpartition (Finset.range (2 * (n + 1))) //
        IsMixedCombMetatile 1 (m + 2) (n + 1) T } :=
    Equiv.subtypeEquivRight fun _ ↦ mem_mixedCombMetatiles
  have he2 : ↥(wFenceTilings ({-2, -1, (m : ℤ)} : Set ℤ) n) ≃
      { T' : Finpartition (Finset.range (2 * n)) //
        IsWFenceTiling ({-2, -1, (m : ℤ)} : Set ℤ) T' } :=
    Equiv.subtypeEquivRight fun _ ↦ mem_wFenceTilings
  rw [Fintype.card_congr he1,
    ← Fintype.card_congr (boolProdWFenceTilingsEquivMixedCombMetatiles m hn),
    Fintype.card_prod, Fintype.card_bool, ← Fintype.card_congr he2,
    Fintype.card_coe (wFenceTilings ({-2, -1, (m : ℤ)} : Set ℤ) n),
    card_wFenceTilings_eq_restrictedPermCount, show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]

/-- At `l = 1`, `mixedCombMetatileCount 1 (m + 2) 1 = 0`, showing that `1 < l` is sharp in
`mixedCombMetatileCount_one_add_two` (`2 * P_0^{\{-2, -1, m\}} = 2 ≠ 0`). -/
theorem mixedCombMetatileCount_one_add_two_of_one (m : ℕ) :
    mixedCombMetatileCount 1 (m + 2) 1 = 0 :=
  mixedCombMetatileCount_eq_zero_of_lt Nat.zero_lt_one (by omega) (by omega)

end MixedMetatileEnumeration

/-! ### Concrete Non-Vacuity and Sharpness Checks -/

section Witnesses

/-- Non-vacuity witness at `m = 1, l = 3`: `mixedCombMetatileCount 1 3 3 = 2`, matching
`2 * P_2^{\{-2, -1, 1\}} = 2 * 1 = 2`, with explicit `{0}`-headed metatile and `{-2, -1, 1}`-fence
tiling realizations via `headZeroMixedMetatilesEquivWFenceTilings`. -/
theorem halfSquareCombs_witness_one_three :
    restrictedPermCount ({-2, -1, (1 : ℤ)} : Set ℤ) 2 = 1 ∧
      mixedCombMetatileCount 1 (1 + 2) 3 = 2 ∧
      ∃ (T : Finpartition (Finset.range (2 * 3)))
        (T' : Finpartition (Finset.range (2 * 2)))
        (hT : IsMixedCombMetatile 1 (1 + 2) 3 T ∧ {0} ∈ T.parts)
        (hT' : IsWFenceTiling ({-2, -1, (1 : ℤ)} : Set ℤ) T'),
        headZeroMixedMetatilesEquivWFenceTilings 1 (by omega : 1 ≤ 2) ⟨T, hT⟩ =
          ⟨T', hT'⟩ := by
  have hp : restrictedPermCount ({-2, -1, (1 : ℤ)} : Set ℤ) 2 = 1 := by
    have hrec := restrictedPermCount_neg_two_neg_one_one_recurrence 2
    rw [show ((2 : ℕ) : ℤ) = 2 by rfl, show (2 : ℤ) - 2 = 0 by decide,
      show (2 : ℤ) - 3 = -1 by decide, restrictedPermCount_zero,
      restrictedPermCount_of_neg _ (by decide : (-1 : ℤ) < 0)] at hrec
    simpa using hrec
  have hmu : mixedCombMetatileCount 1 (1 + 2) 3 = 2 := by
    rw [mixedCombMetatileCount_one_add_two 1 (by omega),
      show ((3 : ℕ) : ℤ) - 1 = 2 by decide, show ((1 : ℕ) : ℤ) = 1 by rfl, hp]
  let w : List Bool := [true, false]
  have hw : IsValidSection3Walk 1 2 w :=
    isValidSection3Walk_iff.mpr ⟨by decide, by decide, by decide⟩
  let T := (headZeroCombEquivWalk 1 (by omega : 1 ≤ 2)).symm ⟨w, hw⟩
  let T' := headZeroMixedMetatilesEquivWFenceTilings 1 (by omega : 1 ≤ 2) T
  exact ⟨hp, hmu, T.1, T'.1, T.2, T'.2, rfl⟩

/-- Non-vacuity witness at `m = 2, l = 4`: `P_3^{\{-2, -1, 2\}} = 1` (witnessed by the 3-cycle
`(0 2 1)`), so `mixedCombMetatileCount 1 4 4 = 2`, with an explicit pair of corresponding
`(1, 4)`-comb metatile and `{-2, -1, 2}`-fence tiling. -/
theorem halfSquareCombs_witness_two_four :
    restrictedPermCount ({-2, -1, (2 : ℤ)} : Set ℤ) 3 = 1 ∧
      mixedCombMetatileCount 1 (2 + 2) 4 = 2 ∧
      ∃ (T : Finpartition (Finset.range (2 * 4)))
        (T' : Finpartition (Finset.range (2 * 3)))
        (hT : IsMixedCombMetatile 1 (2 + 2) 4 T ∧ {0} ∈ T.parts)
        (hT' : IsWFenceTiling ({-2, -1, (2 : ℤ)} : Set ℤ) T'),
        headZeroMixedMetatilesEquivWFenceTilings 2 (by omega : 1 ≤ 3) ⟨T, hT⟩ =
          ⟨T', hT'⟩ := by
  have hp : restrictedPermCount ({-2, -1, (2 : ℤ)} : Set ℤ) 3 = 1 := by
    simpa using restrictedPermCount_neg_two_neg_one_two_three.1
  have hmu : mixedCombMetatileCount 1 (2 + 2) 4 = 2 := by
    rw [mixedCombMetatileCount_one_add_two 2 (by omega),
      show ((4 : ℕ) : ℤ) - 1 = 3 by decide, show ((2 : ℕ) : ℤ) = 2 by rfl, hp]
  let w : List Bool := [true, false, false]
  have hw : IsValidSection3Walk 2 3 w :=
    isValidSection3Walk_iff.mpr ⟨by decide, by decide, by decide⟩
  let T := (headZeroCombEquivWalk 2 (by omega : 1 ≤ 3)).symm ⟨w, hw⟩
  let T' := headZeroMixedMetatilesEquivWFenceTilings 2 (by omega : 1 ≤ 3) T
  exact ⟨hp, hmu, T.1, T'.1, T.2, T'.2, rfl⟩

/-- Sharpness witness for `1 < l` in `mixedCombMetatileCount_one_add_two`: for every `m : ℕ`,
at `l = 1`, `mixedCombMetatileCount 1 (m + 2) 1 = 0 ≠ 2 = 2 * P_0^{\{-2, -1, m\}}`. -/
theorem halfSquareCombs_sharpness (m : ℕ) :
    mixedCombMetatileCount 1 (m + 2) 1 ≠
      2 * restrictedPermCount ({-2, -1, (m : ℤ)} : Set ℤ) ((1 : ℤ) - 1) := by
  rw [mixedCombMetatileCount_one_add_two_of_one,
    show (1 : ℤ) - 1 = 0 by decide,
    restrictedPermCount_zero]
  decide

end Witnesses

end Papers.arxiv_2107_02589
