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

public import Papers.arxiv_2107_02589.ToeplitzPermanent
public import PaperLib.Combinatorics.BoardTiling.Counting

/-!
# Generalized Fibonacci Sequences and Colored Comb Tilings

This module formalizes generalized Fibonacci sequences, comb tiles, Theorem 2.1, and Corollary
2.2 from Section 2 (`\label{s:C}`, *Combs*)
of Michael A. Allen and Kenneth Edwards, *Connections between two classes of generalized Fibonacci
numbers squared and permanents of (0,1) Toeplitz matrices* (`arXiv:2107.02589`,
`GenFibSqr_04.tex`). Half-cell metatiles and Lemma 2.3 are formalized in
`Papers.arxiv-2107.02589.CombMetatiles`.

## Main declarations

* `genFibSeq`, `genFibPair`, `genFibPair_eq_genFibSeq`: generalized Fibonacci sequences `s_n`
  with weights `v_i` and step lengths `m_i`, and the two-step unweighted sequence
  `s_n^{(p,q)} = boardTilingCount {p, q} n`.
* `combCells`, `ColoredCombTiling`, `IsCombTiling`, `combTilings`,
  `coloredCombTilingsUnitEquivFinpartition`: colored `(1, p - 1; m_i)`-comb tilings of
  `Finset.range N` and uncolored `Finpartition` representation.
* `combTilingSplitEquiv`, `card_coloredCombTilings_mul_add`, `card_coloredCombTilings_mul`:
  Theorem 2.1 giving `A_{pn+r} = s_n^{p-r} s_{n+1}^r` and Corollary 2.2 giving `A_n = s_n^p` for
  `(1/p, 1 - 1/p; m_i)`-comb tilings.

## Source correspondence

From `GenFibSqr_04.tex` (`arXiv:2107.02589`):
* Section 2 (definition of combs): `combCells`, `ColoredCombTiling`.
* Theorem 2.1: `combTilingSplitEquiv`, `card_coloredCombTilings_mul_add`.
* Corollary 2.2: `card_coloredCombTilings_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_02589

open Finset

/-! ### Generalized Fibonacci Sequences -/

section GeneralizedFibonacci

/-- Generalized Fibonacci sequence `s_n` with weights `v : Fin q → ℕ` and positive steps
`m : Fin q → ℕ`, satisfying `s_n = 0` for `n < 0`, `s_0 = 1`, and
`s_n = ∑ i, v i * s_{n - m i}` for `n > 0` (summing over steps with `0 < m i` for termination). -/
@[expose] def genFibSeq {q : ℕ} (v m : Fin q → ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0
  else if n = 0 then 1
  else ∑ i : Fin q, if 0 < m i then v i * genFibSeq v m (n - m i) else 0
termination_by n.toNat
decreasing_by omega

/-- Definitional unfolding of `genFibSeq`. -/
theorem genFibSeq_def {q : ℕ} (v m : Fin q → ℕ) (n : ℤ) :
    genFibSeq v m n =
      if n < 0 then 0
      else if n = 0 then 1
      else ∑ i : Fin q, if 0 < m i then v i * genFibSeq v m (n - m i) else 0 := by
  conv_lhs => rw [genFibSeq]

@[simp, grind =]
theorem genFibSeq_of_neg {q : ℕ} (v m : Fin q → ℕ) {n : ℤ} (hn : n < 0) :
    genFibSeq v m n = 0 := by
  rw [genFibSeq_def]
  simp [hn]

@[simp, grind =]
theorem genFibSeq_zero {q : ℕ} (v m : Fin q → ℕ) : genFibSeq v m 0 = 1 := by
  rw [genFibSeq_def]
  simp

theorem genFibSeq_of_pos {q : ℕ} (v m : Fin q → ℕ) {n : ℤ} (hn : 0 < n) (hm : ∀ i, 0 < m i) :
    genFibSeq v m n = ∑ i : Fin q, v i * genFibSeq v m (n - m i) := by
  rw [genFibSeq_def]
  simp only [show ¬ n < 0 by omega, ↓reduceIte, show n ≠ 0 by omega]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hm i]

/-- Linear recurrence for `genFibSeq` for all `n ≥ 0` when every step `m i` is positive. -/
theorem genFibSeq_recurrence {q : ℕ} (v m : Fin q → ℕ) {n : ℤ} (hn : 0 ≤ n)
    (hm : ∀ i, 0 < m i) :
    genFibSeq v m n =
      (∑ i : Fin q, v i * genFibSeq v m (n - m i)) + if n = 0 then 1 else 0 := by
  rcases eq_or_lt_of_le hn with rfl | hpos
  · simp [hm]
  · rw [genFibSeq_of_pos v m hpos hm]
    simp [show n ≠ 0 by omega]

/-- Two-step unweighted generalized Fibonacci sequence `s_n^{(p,q)}`, realized canonically as
`Finpartition.boardTilingCount {p, q} n`. -/
@[expose] noncomputable def genFibPair (p q : ℕ) (n : ℤ) : ℕ :=
  Finpartition.boardTilingCount ({p, q} : Set ℕ) n

/-- Definitional unfolding of `genFibPair`. -/
theorem genFibPair_def (p q : ℕ) (n : ℤ) :
    genFibPair p q n = Finpartition.boardTilingCount ({p, q} : Set ℕ) n := rfl

@[simp, grind =]
theorem genFibPair_of_neg (p q : ℕ) {n : ℤ} (hn : n < 0) : genFibPair p q n = 0 :=
  Finpartition.boardTilingCount_of_neg hn

@[simp, grind =]
theorem genFibPair_zero (p q : ℕ) : genFibPair p q 0 = 1 :=
  Finpartition.boardTilingCount_zero _

theorem genFibPair_comm (p q : ℕ) (n : ℤ) : genFibPair p q n = genFibPair q p n := by
  simp only [genFibPair, Set.pair_comm]

/-- Identification of `genFibPair p q n` with `genFibSeq ![1, 1] ![p, q] n` when `0 < p`, `0 < q`,
and `p ≠ q`. -/
theorem genFibPair_eq_genFibSeq {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) (n : ℤ) :
    genFibPair p q n = genFibSeq ![1, 1] ![p, q] n := by
  by_cases hn : n < 0
  · rw [genFibPair_of_neg p q hn, genFibSeq_of_neg _ _ hn]
  · have hnonneg : 0 ≤ n := le_of_not_gt hn
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ℤ) = n := ⟨n.toNat, Int.toNat_of_nonneg hnonneg⟩
    clear hn hnonneg
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hm : ∀ i : Fin 2, 0 < ![p, q] i := fun i ↦ by fin_cases i <;> assumption
        have h0 : (0 : ℕ) ∉ ({p, q} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        have hrec := Finpartition.boardTilingCount_finset_eq_sum h0 (m := (k : ℤ)) (by omega)
        rw [Finset.coe_insert, Finset.coe_singleton] at hrec
        rw [Finset.sum_pair hpq] at hrec
        rw [genFibPair, hrec, genFibSeq_of_pos _ _ (by omega) hm, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        congr 1
        · by_cases hkp : k < p
          · rw [Finpartition.boardTilingCount_of_neg (by omega), genFibSeq_of_neg _ _ (by omega)]
          · rw [show (k : ℤ) - p = ((k - p : ℕ) : ℤ) by omega]
            exact ih (k - p) (by omega)
        · by_cases hkq : k < q
          · rw [Finpartition.boardTilingCount_of_neg (by omega), genFibSeq_of_neg _ _ (by omega)]
          · rw [show (k : ℤ) - q = ((k - q : ℕ) : ℤ) by omega]
            exact ih (k - q) (by omega)

/-- Linear recurrence for `genFibPair p q n` (`0 < p`, `0 < q`, `p ≠ q`, `n ≥ 0`). -/
theorem genFibPair_recurrence {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) {n : ℤ}
    (hn : 0 ≤ n) :
    genFibPair p q n =
      genFibPair p q (n - p) + genFibPair p q (n - q) + if n = 0 then 1 else 0 := by
  have hm : ∀ i : Fin 2, 0 < ![p, q] i := fun i ↦ by fin_cases i <;> assumption
  rw [genFibPair_eq_genFibSeq hp hq hpq n,
    genFibPair_eq_genFibSeq hp hq hpq (n - p),
    genFibPair_eq_genFibSeq hp hq hpq (n - q),
    genFibSeq_recurrence _ _ hn hm, Fin.sum_univ_two]
  simp

end GeneralizedFibonacci

/-! ### Comb Cells and Colored `(1, p - 1; m_i)`-Comb Tilings -/

section CombCells

/-- The set of cells (or sub-cells) `{a, a + p, ..., a + (m - 1) * p}` occupied by a comb of `m`
teeth separated by stride `p` starting at `a`. -/
@[expose] def combCells (p a m : ℕ) : Finset ℕ :=
  (Finset.range m).image fun k ↦ a + k * p

/-- Definitional unfolding of `combCells`. -/
theorem combCells_def (p a m : ℕ) :
    combCells p a m = (Finset.range m).image fun k ↦ a + k * p := rfl

@[simp, grind =]
theorem mem_combCells_iff {p a m x : ℕ} :
    x ∈ combCells p a m ↔ ∃ k < m, a + k * p = x := by
  simp [combCells]

@[simp]
theorem combCells_zero (p a : ℕ) : combCells p a 0 = ∅ := by
  simp [combCells]

theorem combCells_one_eq_Ico (a m : ℕ) : combCells 1 a m = Finset.Ico a (a + m) := by
  ext x
  simp only [mem_combCells_iff, mul_one, Finset.mem_Ico]
  exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨x - a, by omega, by omega⟩⟩

@[simp]
theorem card_combCells {p a m : ℕ} (hp : 0 < p) : #(combCells p a m) = m := by
  rw [combCells, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
    have : k₁ * p = k₂ * p := by omega
    exact Nat.mul_right_cancel hp this), Finset.card_range]

theorem combCells_nonempty {p a m : ℕ} (hm : 0 < m) : (combCells p a m).Nonempty :=
  ⟨a, mem_combCells_iff.mpr ⟨0, hm, by simp⟩⟩

theorem start_mem_combCells {p a m : ℕ} (hm : 0 < m) : a ∈ combCells p a m :=
  mem_combCells_iff.mpr ⟨0, hm, by simp⟩

theorem combCells_min' {p a m : ℕ} (hm : 0 < m) :
    (combCells p a m).min' (combCells_nonempty hm) = a := by
  refine le_antisymm (Finset.min'_le _ a (start_mem_combCells hm)) ?_
  refine Finset.le_min' _ _ _ fun x hx ↦ ?_
  rcases mem_combCells_iff.mp hx with ⟨k, _, rfl⟩
  omega

theorem combCells_inj {p a₁ a₂ m₁ m₂ : ℕ} (hp : 0 < p) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h : combCells p a₁ m₁ = combCells p a₂ m₂) : a₁ = a₂ ∧ m₁ = m₂ := by
  have ha : a₁ = a₂ := by
    have h1 := combCells_min' (p := p) (a := a₁) hm₁
    have h2 := combCells_min' (p := p) (a := a₂) hm₂
    simp_rw [h] at h1
    exact h1.symm.trans h2
  have hm : m₁ = m₂ := by
    have hc := congrArg Finset.card h
    rwa [card_combCells hp, card_combCells hp] at hc
  exact ⟨ha, hm⟩

theorem combCells_subset_range_iff {p a m N : ℕ} (hm : 0 < m) :
    combCells p a m ⊆ Finset.range N ↔ a + (m - 1) * p < N := by
  refine ⟨fun h ↦ Finset.mem_range.mp (h (mem_combCells_iff.mpr ⟨m - 1, by omega, rfl⟩)), ?_⟩
  intro hlt x hx
  rcases mem_combCells_iff.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range]
  have hk1 : k ≤ m - 1 := by omega
  have hmul : k * p ≤ (m - 1) * p := Nat.mul_le_mul_right p hk1
  omega

end CombCells

section ColoredCombTilings

/-- A tiling of `Finset.range N` using `v i` colors of `(1, p - 1; m i)`-combs (`i : Fin q`),
canonically represented by its finite set of `(startPos, kindIdx, colorIdx)` triples. -/
@[ext]
structure ColoredCombTiling (p : ℕ) {q : ℕ} (v m : Fin q → ℕ) (N : ℕ) where
  /-- The finite set of tiles `(a, i, c)` (start cell `a`, type index `i`, color `c`). -/
  tiles : Finset (ℕ × Fin q × ℕ)
  /-- Every tile has a positive number of teeth. -/
  pos_length : ∀ t ∈ tiles, 0 < m t.2.1
  /-- Every tile's cells lie within `Finset.range N`. -/
  subset_range : ∀ t ∈ tiles, combCells p t.1 (m t.2.1) ⊆ Finset.range N
  /-- Every tile's color index is valid (`< v i`). -/
  color_lt : ∀ t ∈ tiles, t.2.2 < v t.2.1
  /-- Every cell in `Finset.range N` lies in a unique tile in `tiles`. -/
  existsUnique_mem : ∀ x ∈ Finset.range N, ∃! t ∈ tiles, x ∈ combCells p t.1 (m t.2.1)

instance instDecidableEqColoredCombTiling {p q : ℕ} {v m : Fin q → ℕ} {N : ℕ} :
    DecidableEq (ColoredCombTiling p v m N) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.tiles = T₂.tiles) ColoredCombTiling.ext_iff.symm

noncomputable instance instFintypeColoredCombTiling {p q : ℕ} {v m : Fin q → ℕ} {N : ℕ} :
    Fintype (ColoredCombTiling p v m N) := by
  let U : Finset (ℕ × Fin q × ℕ) :=
    Finset.range N ×ˢ (Finset.univ ×ˢ Finset.range (Finset.univ.sup v))
  refine Fintype.ofInjective (fun T : ColoredCombTiling p v m N ↦
    (⟨T.tiles, Finset.mem_powerset.mpr fun t ht ↦ ?_⟩ : ↥(U.powerset)))
    (fun T₁ T₂ h ↦ ColoredCombTiling.ext (congrArg Subtype.val h))
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  · exact T.subset_range t ht (start_mem_combCells (T.pos_length t ht))
  · exact Finset.mem_range.mpr (lt_of_lt_of_le (T.color_lt t ht)
      (Finset.le_sup (Finset.mem_univ t.2.1)))

theorem ColoredCombTiling.pairwiseDisjoint {p q : ℕ} {v m : Fin q → ℕ} {N : ℕ}
    (T : ColoredCombTiling p v m N) {t₁ t₂ : ℕ × Fin q × ℕ}
    (ht₁ : t₁ ∈ T.tiles) (ht₂ : t₂ ∈ T.tiles) (hne : t₁ ≠ t₂) :
    Disjoint (combCells p t₁.1 (m t₁.2.1)) (combCells p t₂.1 (m t₂.2.1)) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hxN : x ∈ Finset.range N := T.subset_range t₁ ht₁ hx₁
  rcases T.existsUnique_mem x hxN with ⟨t, _, ht_uniq⟩
  exact hne ((ht_uniq t₁ ⟨ht₁, hx₁⟩).trans (ht_uniq t₂ ⟨ht₂, hx₂⟩).symm)

theorem ColoredCombTiling.eq_empty_of_zero {p q : ℕ} {v m : Fin q → ℕ}
    (T : ColoredCombTiling p v m 0) : T.tiles = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  have hmem := T.subset_range t ht (start_mem_combCells (T.pos_length t ht))
  simp at hmem

instance instUniqueColoredCombTilingZero {p q : ℕ} {v m : Fin q → ℕ} :
    Unique (ColoredCombTiling p v m 0) where
  default :=
    { tiles := ∅
      pos_length := by simp
      subset_range := by simp
      color_lt := by simp
      existsUnique_mem := by simp }
  uniq T := ColoredCombTiling.ext (T.eq_empty_of_zero)

theorem card_coloredCombTilings_zero (p : ℕ) {q : ℕ} (v m : Fin q → ℕ) :
    Fintype.card (ColoredCombTiling p v m 0) = 1 :=
  Fintype.card_unique

private lemma mem_combCells_one_zero_iff {m x : ℕ} :
    x ∈ combCells 1 0 m ↔ x < m := by
  simp [combCells_one_eq_Ico]

private def shiftTileDown {q : ℕ} (d : ℕ) (t : ℕ × Fin q × ℕ) : ℕ × Fin q × ℕ :=
  (t.1 - d, t.2)

private def shiftTileUp {q : ℕ} (d : ℕ) (t : ℕ × Fin q × ℕ) : ℕ × Fin q × ℕ :=
  (t.1 + d, t.2)

private lemma shiftTileDown_shiftTileUp {q : ℕ} (d : ℕ) (t : ℕ × Fin q × ℕ) :
    shiftTileDown d (shiftTileUp d t) = t :=
  Prod.ext (Nat.add_sub_cancel _ _) rfl

private lemma shiftTileUp_shiftTileDown {q : ℕ} (d : ℕ) {t : ℕ × Fin q × ℕ} (ht : d ≤ t.1) :
    shiftTileUp d (shiftTileDown d t) = t :=
  Prod.ext (Nat.sub_add_cancel ht) rfl

private noncomputable def peelFirstTileInv {q : ℕ} {v m : Fin q → ℕ} (hm : ∀ i, 0 < m i)
    {K : ℕ}
    (p : Σ i : { i : Fin q // m i ≤ K }, Fin (v i.1) × ColoredCombTiling 1 v m (K - m i.1)) :
    ColoredCombTiling 1 v m K :=
  match p with
  | ⟨⟨i, hi⟩, c, T'⟩ =>
    let t₀ : ℕ × Fin q × ℕ := (0, i, c.1)
    { tiles := insert t₀ (T'.tiles.image (shiftTileUp (m i)))
      pos_length := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact hm i
        · rcases Finset.mem_image.mp ht' with ⟨u, _, rfl⟩
          exact hm u.2.1
      subset_range := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · rw [combCells_subset_range_iff (hm i)]
          simp only [t₀, zero_add, mul_one]
          have := hm i
          omega
        · rcases Finset.mem_image.mp ht' with ⟨u, hu, rfl⟩
          dsimp only [shiftTileUp]
          rw [combCells_subset_range_iff (hm u.2.1)]
          have hsub := (combCells_subset_range_iff (hm u.2.1)).mp (T'.subset_range u hu)
          simp only [mul_one] at hsub ⊢
          omega
      color_lt := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact c.2
        · rcases Finset.mem_image.mp ht' with ⟨u, hu, rfl⟩
          exact T'.color_lt u hu
      existsUnique_mem := fun x hx ↦ by
        rw [Finset.mem_range] at hx
        by_cases hxm : x < m i
        · refine ⟨t₀, ⟨Finset.mem_insert_self _ _, ?_⟩, ?_⟩
          · exact mem_combCells_one_zero_iff.mpr hxm
          · rintro t ⟨ht_mem, hxt⟩
            rcases Finset.mem_insert.mp ht_mem with rfl | ht'
            · rfl
            · rcases Finset.mem_image.mp ht' with ⟨u, _, rfl⟩
              rw [combCells_one_eq_Ico] at hxt
              simp only [shiftTileUp, Finset.mem_Ico] at hxt
              omega
        · have hx' : x - m i ∈ Finset.range (K - m i) := by
            rw [Finset.mem_range]
            omega
          rcases T'.existsUnique_mem (x - m i) hx' with ⟨u, ⟨hu_mem, hxu⟩, hu_uniq⟩
          refine ⟨shiftTileUp (m i) u,
            ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu_mem), ?_⟩, ?_⟩
          · rw [combCells_one_eq_Ico] at hxu ⊢
            simp only [shiftTileUp, Finset.mem_Ico] at hxu ⊢
            omega
          · rintro t ⟨ht_mem, hxt⟩
            rcases Finset.mem_insert.mp ht_mem with rfl | ht'
            · dsimp only [t₀] at hxt
              rw [mem_combCells_one_zero_iff] at hxt
              omega
            · rcases Finset.mem_image.mp ht' with ⟨w, hw_mem, rfl⟩
              have hxw : x - m i ∈ combCells 1 w.1 (m w.2.1) := by
                rw [combCells_one_eq_Ico] at hxt ⊢
                simp only [shiftTileUp, Finset.mem_Ico] at hxt ⊢
                omega
              rw [hu_uniq w ⟨hw_mem, hxw⟩] }

private lemma sigma_peel_ext {q : ℕ} {v m : Fin q → ℕ} {K : ℕ}
    {i₁ i₂ : { i : Fin q // m i ≤ K }} (hi : i₁.1 = i₂.1)
    {c₁ : Fin (v i₁.1)} {c₂ : Fin (v i₂.1)} (hc : c₁.1 = c₂.1)
    {T₁ : ColoredCombTiling 1 v m (K - m i₁.1)}
    {T₂ : ColoredCombTiling 1 v m (K - m i₂.1)} (hT : T₁.tiles = T₂.tiles) :
    (⟨i₁, c₁, T₁⟩ : Σ i : { i : Fin q // m i ≤ K },
      Fin (v i.1) × ColoredCombTiling 1 v m (K - m i.1)) = ⟨i₂, c₂, T₂⟩ := by
  rcases i₁ with ⟨u₁, hu₁⟩
  rcases i₂ with ⟨u₂, hu₂⟩
  dsimp only at hi
  subst hi
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hc) (ColoredCombTiling.ext hT)))

private noncomputable def peelFirstTileEquiv {q : ℕ} {v m : Fin q → ℕ} (hm : ∀ i, 0 < m i)
    {K : ℕ} (hK : 0 < K) :
    ColoredCombTiling 1 v m K ≃
      Σ i : { i : Fin q // m i ≤ K }, Fin (v i.1) × ColoredCombTiling 1 v m (K - m i.1) where
  toFun T := by
    classical
    let h0 := T.existsUnique_mem 0 (Finset.mem_range.mpr hK)
    let t₀ := h0.choose
    have ht₀_spec := h0.choose_spec
    have ht₀_mem : t₀ ∈ T.tiles := ht₀_spec.1.1
    have ht₀_zero : 0 ∈ combCells 1 t₀.1 (m t₀.2.1) := ht₀_spec.1.2
    have ht₀_start : t₀.1 = 0 := by
      rcases mem_combCells_iff.mp ht₀_zero with ⟨k, _, hk⟩
      omega
    have hm_le : m t₀.2.1 ≤ K := by
      have hsub := T.subset_range t₀ ht₀_mem
      rw [ht₀_start, combCells_one_eq_Ico, zero_add] at hsub
      have hmem : m t₀.2.1 - 1 ∈ Finset.Ico 0 (m t₀.2.1) := by
        simp [hm t₀.2.1]
      have hr := Finset.mem_range.mp (hsub hmem)
      omega
    have hdisj_ge : ∀ t ∈ T.tiles.erase t₀, m t₀.2.1 ≤ t.1 := by
      intro t ht
      rcases Finset.mem_erase.mp ht with ⟨hne, ht_mem⟩
      have hdisj := T.pairwiseDisjoint ht_mem ht₀_mem hne
      have hst : t.1 ∈ combCells 1 t.1 (m t.2.1) := start_mem_combCells (hm t.2.1)
      have hnot : t.1 ∉ combCells 1 t₀.1 (m t₀.2.1) :=
        Finset.disjoint_left.mp hdisj hst
      rw [ht₀_start, mem_combCells_one_zero_iff] at hnot
      omega
    let T' : ColoredCombTiling 1 v m (K - m t₀.2.1) :=
      { tiles := (T.tiles.erase t₀).image (shiftTileDown (m t₀.2.1))
        pos_length := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨u, _, rfl⟩
          exact hm u.2.1
        subset_range := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
          have hu_mem : u ∈ T.tiles := Finset.mem_of_mem_erase hu
          have hge := hdisj_ge u hu
          dsimp only [shiftTileDown]
          rw [combCells_subset_range_iff (hm u.2.1)]
          have hsub := (combCells_subset_range_iff (hm u.2.1)).mp (T.subset_range u hu_mem)
          simp only [mul_one] at hsub ⊢
          omega
        color_lt := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
          exact T.color_lt u (Finset.mem_of_mem_erase hu)
        existsUnique_mem := fun x hx ↦ by
          have hx' : x + m t₀.2.1 ∈ Finset.range K := by
            rw [Finset.mem_range] at hx ⊢
            omega
          rcases T.existsUnique_mem (x + m t₀.2.1) hx' with ⟨u, ⟨hu_mem, hxu⟩, hu_uniq⟩
          have hu_ne : u ≠ t₀ := by
            rintro rfl
            rw [ht₀_start, mem_combCells_one_zero_iff] at hxu
            omega
          have hu_er : u ∈ T.tiles.erase t₀ := Finset.mem_erase.mpr ⟨hu_ne, hu_mem⟩
          have hge : m t₀.2.1 ≤ u.1 := hdisj_ge u hu_er
          refine ⟨shiftTileDown (m t₀.2.1) u, ⟨Finset.mem_image_of_mem _ hu_er, ?_⟩, ?_⟩
          · rw [combCells_one_eq_Ico] at hxu ⊢
            simp only [shiftTileDown, Finset.mem_Ico] at hxu ⊢
            omega
          · rintro s ⟨hs_mem, hxs⟩
            rcases Finset.mem_image.mp hs_mem with ⟨w, hw_er, rfl⟩
            have hge_w := hdisj_ge w hw_er
            have hxw : x + m t₀.2.1 ∈ combCells 1 w.1 (m w.2.1) := by
              rw [combCells_one_eq_Ico] at hxs ⊢
              simp only [shiftTileDown, Finset.mem_Ico] at hxs ⊢
              omega
            have hweq := hu_uniq w ⟨Finset.mem_of_mem_erase hw_er, hxw⟩
            rw [hweq] }
    exact ⟨⟨t₀.2.1, hm_le⟩, ⟨t₀.2.2, T.color_lt t₀ ht₀_mem⟩, T'⟩
  invFun := peelFirstTileInv hm
  left_inv T := by
    classical
    ext t
    dsimp only [peelFirstTileInv]
    let h0 := T.existsUnique_mem 0 (Finset.mem_range.mpr hK)
    let t₀ := h0.choose
    have ht₀_spec := h0.choose_spec
    have ht₀_mem : t₀ ∈ T.tiles := ht₀_spec.1.1
    have ht₀_start : t₀.1 = 0 := by
      rcases mem_combCells_iff.mp ht₀_spec.1.2 with ⟨k, _, hk⟩
      change t₀.1 + k * 1 = 0 at hk
      omega
    have ht₀_eq : (0, t₀.2.1, t₀.2.2) = t₀ :=
      Prod.ext ht₀_start.symm rfl
    simp only [Finset.mem_insert, Finset.mem_image]
    change (t = (0, t₀.2.1, t₀.2.2) ∨ ∃ s, _) ↔ t ∈ T.tiles
    rw [ht₀_eq]
    constructor
    · rintro (rfl | ⟨s, ⟨u, hu, rfl⟩, rfl⟩)
      · exact ht₀_mem
      · have hdisj := T.pairwiseDisjoint (Finset.mem_of_mem_erase hu) ht₀_mem
          (Finset.ne_of_mem_erase hu)
        have hnot : u.1 ∉ combCells 1 t₀.1 (m t₀.2.1) :=
          Finset.disjoint_left.mp hdisj (start_mem_combCells (hm u.2.1))
        rw [ht₀_start, mem_combCells_one_zero_iff] at hnot
        rw [shiftTileUp_shiftTileDown (m t₀.2.1) (by omega)]
        exact Finset.mem_of_mem_erase hu
    · intro ht
      by_cases hteq : t = t₀
      · exact Or.inl hteq
      · refine Or.inr ⟨shiftTileDown (m t₀.2.1) t,
          ⟨t, Finset.mem_erase.mpr ⟨hteq, ht⟩, rfl⟩, ?_⟩
        have hdisj := T.pairwiseDisjoint ht ht₀_mem hteq
        have hnot : t.1 ∉ combCells 1 t₀.1 (m t₀.2.1) :=
          Finset.disjoint_left.mp hdisj (start_mem_combCells (hm t.2.1))
        rw [ht₀_start, mem_combCells_one_zero_iff] at hnot
        exact shiftTileUp_shiftTileDown (m t₀.2.1) (by omega)
  right_inv p := by
    classical
    rcases p with ⟨⟨i, hi⟩, ⟨c, hc⟩, T'⟩
    let t₀ : ℕ × Fin q × ℕ := (0, i, c)
    let T := peelFirstTileInv hm (⟨⟨i, hi⟩, ⟨c, hc⟩, T'⟩ :
      Σ i : { i : Fin q // m i ≤ K }, Fin (v i.1) × ColoredCombTiling 1 v m (K - m i.1))
    have hT_tiles : T.tiles = insert t₀ (T'.tiles.image (shiftTileUp (m i))) := rfl
    have hpickT : (T.existsUnique_mem 0 (Finset.mem_range.mpr hK)).choose = t₀ := by
      have hspec := (T.existsUnique_mem 0 (Finset.mem_range.mpr hK)).choose_spec
      refine (hspec.2 t₀ ⟨?_, start_mem_combCells (hm i)⟩).symm
      rw [hT_tiles]
      exact Finset.mem_insert_self _ _
    dsimp only
    have hfirst : (T.existsUnique_mem 0 (Finset.mem_range.mpr hK)).choose.2.1 = i :=
      congrArg (fun x ↦ x.2.1) hpickT
    have hsec : (T.existsUnique_mem 0 (Finset.mem_range.mpr hK)).choose.2.2 = c :=
      congrArg (fun x ↦ x.2.2) hpickT
    refine sigma_peel_ext hfirst hsec ?_
    ext u
    simp only [Finset.mem_image, Finset.mem_erase]
    rw [hpickT]
    change (∃ w, (w ≠ t₀ ∧ w ∈ T.tiles) ∧ shiftTileDown (m i) w = u) ↔ u ∈ T'.tiles
    rw [hT_tiles]
    constructor
    · rintro ⟨w, ⟨hwne, hwins⟩, rfl⟩
      rcases Finset.mem_insert.mp hwins with rfl | hw'
      · exact (hwne rfl).elim
      · rcases Finset.mem_image.mp hw' with ⟨z, hz, rfl⟩
        rwa [shiftTileDown_shiftTileUp]
    · intro hu
      refine ⟨shiftTileUp (m i) u, ⟨?_, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ hu)⟩, shiftTileDown_shiftTileUp (m i) u⟩
      intro hweq
      have h0eq := congrArg Prod.fst hweq
      simp only [shiftTileUp, t₀] at h0eq
      have := hm i
      omega

/-- For `p = 1`, the number of `v_i`-colored `m_i`-omino tilings of `Finset.range K` equals
`genFibSeq v m K`. -/
theorem card_coloredCombTilings_one {q : ℕ} (v m : Fin q → ℕ) (hm : ∀ i, 0 < m i) (K : ℕ) :
    Fintype.card (ColoredCombTiling 1 v m K) = genFibSeq v m K := by
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp
    · rw [Fintype.card_congr (peelFirstTileEquiv hm hK)]
      rw [Fintype.card_sigma]
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hsum :
          (∑ i : { i : Fin q // m i ≤ K },
              v i.1 * Fintype.card (ColoredCombTiling 1 v m (K - m i.1))) =
            ∑ i : Fin q,
              if m i ≤ K then
                v i * Fintype.card (ColoredCombTiling 1 v m (K - m i))
              else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i _ ↦ i.1)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum, genFibSeq_of_pos v m (by omega) hm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hle : m i ≤ K
      · simp only [hle, ↓reduceIte]
        rw [ih (K - m i) (by have := hm i; omega),
          show (K : ℤ) - m i = ((K - m i : ℕ) : ℤ) by omega]
      · simp only [hle, ↓reduceIte]
        rw [genFibSeq_of_neg _ _ (by omega), mul_zero]

private def strandLen (p n r : ℕ) (j : Fin p) : ℕ :=
  if (j : ℕ) < r then n + 1 else n

private lemma lt_mul_add_iff_div_lt {p n r x : ℕ} (hp : 0 < p) (hr : r < p) :
    x < p * n + r ↔ x / p < strandLen p n r ⟨x % p, Nat.mod_lt x hp⟩ := by
  have hdiv : x = p * (x / p) + x % p := (Nat.div_add_mod x p).symm
  have hmod : x % p < p := Nat.mod_lt x hp
  simp only [strandLen]
  split_ifs with hlt
  · constructor
    · intro hx
      by_contra hge
      have hle : n + 1 ≤ x / p := Nat.le_of_not_lt hge
      have : p * (n + 1) ≤ p * (x / p) := Nat.mul_le_mul_left p hle
      rw [Nat.mul_add, mul_one] at this
      omega
    · intro hx
      have hle : x / p ≤ n := Nat.le_of_lt_succ hx
      have : p * (x / p) ≤ p * n := Nat.mul_le_mul_left p hle
      omega
  · constructor
    · intro hx
      by_contra hge
      have hle : n ≤ x / p := Nat.le_of_not_lt hge
      have : p * n ≤ p * (x / p) := Nat.mul_le_mul_left p hle
      omega
    · intro hx
      have h1 : x / p + 1 ≤ n := hx
      have : p * (x / p + 1) ≤ p * n := Nat.mul_le_mul_left p h1
      rw [Nat.mul_add, mul_one] at this
      omega

private lemma combCells_div_add_mod {p a m x : ℕ} (hp : 0 < p) :
    x ∈ combCells p a m ↔
      x % p = a % p ∧ x / p ∈ combCells 1 (a / p) m := by
  simp only [mem_combCells_iff, mul_one]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨by simp [Nat.add_mul_mod_self_right], k, hk, ?_⟩
    rw [Nat.add_mul_div_right _ _ hp]
  · rintro ⟨hmod, k, hk, hdiv⟩
    refine ⟨k, hk, ?_⟩
    have hx := (Nat.div_add_mod x p).symm
    have ha := (Nat.div_add_mod a p).symm
    rw [hx, hmod, ← hdiv, Nat.mul_add, mul_comm p k]
    omega

private lemma mul_add_mod_self {p y j : ℕ} (hj : j < p) : (p * y + j) % p = j := by
  simp [Nat.mod_eq_of_lt hj]

private lemma mul_add_div_self {p y j : ℕ} (hp : 0 < p) (hj : j < p) : (p * y + j) / p = y := by
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj, add_zero]

/-- Theorem 2.1, explicit bijection: colored `(1, p - 1; m_i)`-comb tilings
of a `(p * n + r)`-board (`0 < p`, `r < p`) are in canonical bijection with `p`-tuples of colored
`m_i`-omino tilings of `r` `(n + 1)`-boards followed by `p - r` `n`-boards. -/
def combTilingSplitEquiv {p q : ℕ} {v m : Fin q → ℕ} (hp : 0 < p) (hm : ∀ i, 0 < m i)
    (n : ℕ) {r : ℕ} (hr : r < p) :
    ColoredCombTiling p v m (p * n + r) ≃
      ∀ j : Fin p, ColoredCombTiling 1 v m (if (j : ℕ) < r then n + 1 else n) where
  toFun T j :=
    { tiles := (T.tiles.filter fun t ↦ t.1 % p = j).image fun t ↦ (t.1 / p, t.2)
      pos_length := fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        exact hm u.2.1
      subset_range := fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        rcases Finset.mem_filter.mp hu with ⟨hu_mem, hu_mod⟩
        intro y hy
        rw [Finset.mem_range]
        rcases mem_combCells_iff.mp hy with ⟨k, hk, rfl⟩
        have hx : u.1 + k * p ∈ combCells p u.1 (m u.2.1) :=
          mem_combCells_iff.mpr ⟨k, hk, rfl⟩
        have hlt : u.1 + k * p < p * n + r := Finset.mem_range.mp (T.subset_range u hu_mem hx)
        have hdiv := (lt_mul_add_iff_div_lt hp hr).mp hlt
        have hmod : (u.1 + k * p) % p = j := by
          rw [Nat.add_mul_mod_self_right, hu_mod]
        have hfin : (⟨(u.1 + k * p) % p, Nat.mod_lt _ hp⟩ : Fin p) = j := Fin.ext hmod
        rw [hfin, Nat.add_mul_div_right _ _ hp] at hdiv
        dsimp only [strandLen] at hdiv
        simpa [mul_one] using hdiv
      color_lt := fun t ht ↦ by
        rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
        exact T.color_lt u (Finset.mem_filter.mp hu).1
      existsUnique_mem := fun y hy ↦ by
        rw [Finset.mem_range] at hy
        let x := p * y + j
        have hx_mod : x % p = j := mul_add_mod_self j.2
        have hx_div : x / p = y := mul_add_div_self hp j.2
        have hx_lt : x < p * n + r := by
          rw [lt_mul_add_iff_div_lt hp hr]
          have hfin : (⟨x % p, Nat.mod_lt x hp⟩ : Fin p) = j := Fin.ext hx_mod
          rw [hfin, hx_div]
          exact hy
        rcases T.existsUnique_mem x (Finset.mem_range.mpr hx_lt) with ⟨u, ⟨hu_mem, hxu⟩, hu_uniq⟩
        rcases (combCells_div_add_mod hp).mp hxu with ⟨humod, hudiv⟩
        have hu_filt : u ∈ T.tiles.filter fun t ↦ t.1 % p = j :=
          Finset.mem_filter.mpr ⟨hu_mem, humod.symm.trans hx_mod⟩
        refine ⟨(u.1 / p, u.2), ⟨Finset.mem_image_of_mem _ hu_filt, hx_div ▸ hudiv⟩, ?_⟩
        rintro s ⟨hs_mem, hys⟩
        rcases Finset.mem_image.mp hs_mem with ⟨w, hw_filt, rfl⟩
        rcases Finset.mem_filter.mp hw_filt with ⟨hw_mem, hw_mod⟩
        have hxw : x ∈ combCells p w.1 (m w.2.1) :=
          (combCells_div_add_mod hp).mpr ⟨hx_mod.trans hw_mod.symm, hx_div ▸ hys⟩
        have hweq := hu_uniq w ⟨hw_mem, hxw⟩
        rw [hweq] }
  invFun f :=
    { tiles := Finset.univ.biUnion fun j : Fin p ↦ (f j).tiles.image fun t ↦ (p * t.1 + j, t.2)
      pos_length := fun t ht ↦ by
        rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
        exact hm u.2.1
      subset_range := fun t ht ↦ by
        rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
        intro x hx
        rw [Finset.mem_range, lt_mul_add_iff_div_lt hp hr]
        rcases (combCells_div_add_mod hp).mp hx with ⟨hx_mod, hx_div⟩
        have hmod : (p * u.1 + j) % p = j := mul_add_mod_self j.2
        have hdiv : (p * u.1 + j) / p = u.1 := mul_add_div_self hp j.2
        have hfin : (⟨x % p, Nat.mod_lt x hp⟩ : Fin p) = j := Fin.ext (hx_mod.trans hmod)
        rw [hfin]
        dsimp only at hx_div
        rw [hdiv] at hx_div
        exact Finset.mem_range.mp ((f j).subset_range u hu hx_div)
      color_lt := fun t ht ↦ by
        rcases Finset.mem_biUnion.mp ht with ⟨j, _, hj⟩
        rcases Finset.mem_image.mp hj with ⟨u, hu, rfl⟩
        exact (f j).color_lt u hu
      existsUnique_mem := fun x hx ↦ by
        rw [Finset.mem_range, lt_mul_add_iff_div_lt hp hr] at hx
        let j : Fin p := ⟨x % p, Nat.mod_lt x hp⟩
        rcases (f j).existsUnique_mem (x / p) (Finset.mem_range.mpr hx) with
          ⟨u, ⟨hu_mem, hxu⟩, hu_uniq⟩
        have hmod : (p * u.1 + j) % p = x % p := mul_add_mod_self j.2
        have hdiv : (p * u.1 + j) / p = u.1 := mul_add_div_self hp j.2
        refine ⟨(p * u.1 + j, u.2),
          ⟨Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image_of_mem _ hu_mem⟩, ?_⟩, ?_⟩
        · exact (combCells_div_add_mod hp).mpr ⟨hmod.symm, by dsimp only; rw [hdiv]; exact hxu⟩
        · rintro t ⟨ht_mem, hxt⟩
          rcases Finset.mem_biUnion.mp ht_mem with ⟨j', _, hj'⟩
          rcases Finset.mem_image.mp hj' with ⟨w, hw_mem, rfl⟩
          rcases (combCells_div_add_mod hp).mp hxt with ⟨hx_mod', hx_div'⟩
          have hw_mod : (p * w.1 + j') % p = j' := mul_add_mod_self j'.2
          have hw_div : (p * w.1 + j') / p = w.1 := mul_add_div_self hp j'.2
          have hj_eq : j' = j := Fin.ext (hw_mod.symm.trans hx_mod'.symm)
          subst hj_eq
          dsimp only at hx_div'
          rw [hw_div] at hx_div'
          have hweq := hu_uniq w ⟨hw_mem, hx_div'⟩
          rw [hweq] }
  left_inv T := by
    ext t
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter, true_and]
    constructor
    · rintro ⟨j, s, ⟨u, ⟨hu_mem, hu_mod⟩, rfl⟩, rfl⟩
      have heq : (p * (u.1 / p) + j, u.2) = u := by
        refine Prod.ext ?_ rfl
        have := Nat.div_add_mod u.1 p
        omega
      rwa [heq]
    · intro ht
      let j : Fin p := ⟨t.1 % p, Nat.mod_lt t.1 hp⟩
      refine ⟨j, (t.1 / p, t.2), ⟨t, ⟨ht, rfl⟩, rfl⟩, ?_⟩
      exact Prod.ext (Nat.div_add_mod t.1 p) rfl
  right_inv f := by
    funext j
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, ⟨⟨j', w, hw_mem, rfl⟩, hu_mod⟩, rfl⟩
      have hj' : j' = j := by
        refine Fin.ext ?_
        have hw_mod : (p * w.1 + j') % p = j' := mul_add_mod_self j'.2
        exact hw_mod.symm.trans hu_mod
      subst hj'
      have hdiv : ((p * w.1 + j') / p, w.2) = w :=
        Prod.ext (mul_add_div_self hp j'.2) rfl
      rwa [hdiv]
    · intro ht
      refine ⟨(p * t.1 + j, t.2), ⟨⟨j, t, ht, rfl⟩, ?_⟩, ?_⟩
      · exact mul_add_mod_self j.2
      · exact Prod.ext (mul_add_div_self hp j.2) rfl

/-- Theorem 2.1: the number of tilings of a `(p * n + r)`-board (`0 < p`,
`r < p`) with `v_i` colors of `(1, p - 1; m_i)`-combs (`∀ i, 0 < m i`) equals
`s_n^{p - r} * s_{n + 1}^r`. -/
theorem card_coloredCombTilings_mul_add {p q : ℕ} (v m : Fin q → ℕ) (hp : 0 < p)
    (hm : ∀ i, 0 < m i) (n : ℕ) {r : ℕ} (hr : r < p) :
    Fintype.card (ColoredCombTiling p v m (p * n + r)) =
      (genFibSeq v m n) ^ (p - r) * (genFibSeq v m (n + 1)) ^ r := by
  rw [Fintype.card_congr (combTilingSplitEquiv hp hm n hr), Fintype.card_pi]
  have hprod :
      (∏ j : Fin p, Fintype.card (ColoredCombTiling 1 v m (if (j : ℕ) < r then n + 1 else n))) =
        ∏ j : Fin p, if (j : ℕ) < r then genFibSeq v m (n + 1) else genFibSeq v m n := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp [card_coloredCombTilings_one v m hm]
  rw [hprod, Finset.prod_ite]
  have hcard_lt : #{j : Fin p | (j : ℕ) < r} = r := by
    have heq : (Finset.univ.filter fun j : Fin p ↦ (j : ℕ) < r) =
        (Finset.range r).attach.map ⟨fun k ↦ ⟨k.1, lt_trans (Finset.mem_range.mp k.2) hr⟩,
          fun k₁ k₂ h ↦ Subtype.ext (congrArg Fin.val h)⟩ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun hj ↦ ⟨j.1, hj, Fin.ext rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk⟩
    rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
  have hcard_ge : #{j : Fin p | ¬ (j : ℕ) < r} = p - r := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin p ↦ (j : ℕ) < r)
    rw [Finset.card_univ, Fintype.card_fin, hcard_lt] at hadd
    omega
  simp only [Finset.prod_const, hcard_lt, hcard_ge, mul_comm]

/-- Corollary 2.2: the number of tilings of an `n`-board with `v_i` colors of
`(1/p, 1 - 1/p; m_i)`-combs (`0 < p`, `∀ i, 0 < m i`) equals `s_n^p`. -/
theorem card_coloredCombTilings_mul {p q : ℕ} (v m : Fin q → ℕ) (hp : 0 < p)
    (hm : ∀ i, 0 < m i) (n : ℕ) :
    Fintype.card (ColoredCombTiling p v m (p * n)) = (genFibSeq v m n) ^ p := by
  have h := card_coloredCombTilings_mul_add v m hp hm n hp (r := 0)
  simpa using h

/-- Uncolored `(1, p - 1; m)`-comb tiling predicate for `Finpartition (Finset.range N)` with
comb lengths in `Λ : Set ℕ`. -/
@[expose] def IsCombTiling (p : ℕ) (Λ : Set ℕ) {N : ℕ}
    (T : Finpartition (Finset.range N)) : Prop :=
  ∀ I ∈ T.parts, ∃ a m : ℕ, m ∈ Λ ∧ I = combCells p a m

theorem isCombTiling_def (p : ℕ) (Λ : Set ℕ) {N : ℕ} (T : Finpartition (Finset.range N)) :
    IsCombTiling p Λ T = ∀ I ∈ T.parts, ∃ a m : ℕ, m ∈ Λ ∧ I = combCells p a m := rfl

@[simp, grind =]
theorem isCombTiling_iff {p : ℕ} {Λ : Set ℕ} {N : ℕ} {T : Finpartition (Finset.range N)} :
    IsCombTiling p Λ T ↔ ∀ I ∈ T.parts, ∃ a m : ℕ, m ∈ Λ ∧ I = combCells p a m := Iff.rfl

/-- The finite set of all uncolored `(1, p - 1; m)`-comb tilings (`m ∈ Λ`) of `Finset.range N`. -/
@[expose] noncomputable def combTilings (p : ℕ) (Λ : Set ℕ) (N : ℕ) :
    Finset (Finpartition (Finset.range N)) := by
  classical exact Finset.univ.filter fun T ↦ IsCombTiling p Λ T

theorem combTilings_def (p : ℕ) (Λ : Set ℕ) (N : ℕ)
    [DecidablePred fun T : Finpartition (Finset.range N) ↦ IsCombTiling p Λ T] :
    combTilings p Λ N =
      Finset.univ.filter fun T : Finpartition (Finset.range N) ↦ IsCombTiling p Λ T := by
  classical ext T; simp [combTilings]

@[simp, grind =]
theorem mem_combTilings {p : ℕ} {Λ : Set ℕ} {N : ℕ} {T : Finpartition (Finset.range N)} :
    T ∈ combTilings p Λ N ↔ IsCombTiling p Λ T := by classical simp [combTilings]

/-- Canonical equivalence between uncolored `ColoredCombTiling p (fun _ ↦ 1) m N` and
`Finpartition (Finset.range N)` tilings in `IsCombTiling p (Set.range m)` when `0 < p`,
`∀ i, 0 < m i`, and `StrictMono m`. -/
noncomputable def coloredCombTilingsUnitEquivFinpartition {p q : ℕ} {m : Fin q → ℕ}
    (hp : 0 < p) (hm : ∀ i, 0 < m i) (hsm : StrictMono m) (N : ℕ) :
    ColoredCombTiling p (fun _ ↦ 1) m N ≃
      { T : Finpartition (Finset.range N) // IsCombTiling p (Set.range m) T } where
  toFun T :=
    ⟨Finpartition.ofExistsUnique
      (T.tiles.image fun t ↦ combCells p t.1 (m t.2.1))
      (fun I hI ↦ by
        rcases Finset.mem_image.mp hI with ⟨t, ht, rfl⟩
        exact T.subset_range t ht)
      (fun x hx ↦ by
        rcases T.existsUnique_mem x hx with ⟨t, ⟨ht, hxt⟩, huniq⟩
        refine ⟨combCells p t.1 (m t.2.1), ⟨Finset.mem_image_of_mem _ ht, hxt⟩, ?_⟩
        rintro I ⟨hI, hxI⟩
        rcases Finset.mem_image.mp hI with ⟨u, hu, rfl⟩
        rw [huniq u ⟨hu, hxI⟩])
      (fun h ↦ by
        rcases Finset.mem_image.mp h with ⟨t, ht, ht_empty⟩
        exact (combCells_nonempty (hm t.2.1)).ne_empty ht_empty),
      fun I hI ↦ by
        rw [Finpartition.ofExistsUnique_parts] at hI
        rcases Finset.mem_image.mp hI with ⟨t, _, rfl⟩
        exact ⟨t.1, m t.2.1, ⟨t.2.1, rfl⟩, rfl⟩⟩
  invFun T := by
    classical
    have hpart_info : ∀ I ∈ T.1.parts, ∃ a : ℕ, ∃ i : Fin q, I = combCells p a (m i) := by
      intro I hI
      rcases T.2 I hI with ⟨a, _, ⟨i, rfl⟩, hIa⟩
      exact ⟨a, i, hIa⟩
    let pick (I : Finset ℕ) (hI : I ∈ T.1.parts) : ℕ × Fin q × ℕ :=
      ((hpart_info I hI).choose, (hpart_info I hI).choose_spec.choose, 0)
    have hpick_eq : ∀ I (hI : I ∈ T.1.parts),
        combCells p (pick I hI).1 (m (pick I hI).2.1) = I := fun I hI ↦
      (hpart_info I hI).choose_spec.choose_spec.symm
    exact
      { tiles := T.1.parts.attach.image fun I ↦ pick I.1 I.2
        pos_length := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨I, _, rfl⟩
          exact hm _
        subset_range := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨I, _, rfl⟩
          rw [hpick_eq I.1 I.2]
          exact T.1.subset I.2
        color_lt := fun t ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨I, _, rfl⟩
          exact Nat.zero_lt_one
        existsUnique_mem := fun x hx ↦ by
          refine ⟨pick (T.1.part x) (T.1.part_mem.mpr hx),
            ⟨Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨T.1.part x, T.1.part_mem.mpr hx⟩),
              ?_⟩, ?_⟩
          · rw [hpick_eq (T.1.part x) (T.1.part_mem.mpr hx)]
            exact T.1.mem_part hx
          · rintro t ⟨ht, hxt⟩
            rcases Finset.mem_image.mp ht with ⟨I, _, rfl⟩
            rw [hpick_eq I.1 I.2] at hxt
            have hIeq : I.1 = T.1.part x :=
              T.1.eq_of_mem_parts I.2 (T.1.part_mem.mpr hx) hxt (T.1.mem_part hx)
            have hcomb : combCells p (pick I.1 I.2).1 (m (pick I.1 I.2).2.1) =
                combCells p (pick (T.1.part x) (T.1.part_mem.mpr hx)).1
                  (m (pick (T.1.part x) (T.1.part_mem.mpr hx)).2.1) :=
              (hpick_eq I.1 I.2).trans
                (hIeq.trans (hpick_eq (T.1.part x) (T.1.part_mem.mpr hx)).symm)
            rcases combCells_inj hp (hm _) (hm _) hcomb with ⟨ha, hm_eq⟩
            have hi := hsm.injective hm_eq
            exact Prod.ext ha (Prod.ext hi rfl) }
  left_inv T := by
    classical
    ext t
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finpartition.ofExistsUnique_parts]
    constructor
    · rintro ⟨I, ⟨u, hu, rfl⟩, rfl⟩
      have hex : ∃ a, ∃ i : Fin q, combCells p u.1 (m u.2.1) = combCells p a (m i) :=
        ⟨u.1, u.2.1, rfl⟩
      have hspec := (Classical.choose_spec hex).choose_spec
      rcases combCells_inj hp (hm _) (hm _) hspec with ⟨ha, hm_eq⟩
      have hi := hsm.injective hm_eq
      have hc0 : u.2.2 = 0 := Nat.lt_one_iff.mp (T.color_lt u hu)
      have heq : (Classical.choose hex, Classical.choose (Classical.choose_spec hex), 0) = u :=
        Prod.ext ha.symm (Prod.ext hi.symm hc0.symm)
      rwa [heq]
    · intro ht
      refine ⟨combCells p t.1 (m t.2.1), ⟨t, ht, rfl⟩, ?_⟩
      have hex : ∃ a, ∃ i : Fin q, combCells p t.1 (m t.2.1) = combCells p a (m i) :=
        ⟨t.1, t.2.1, rfl⟩
      have hspec := (Classical.choose_spec hex).choose_spec
      rcases combCells_inj hp (hm _) (hm _) hspec with ⟨ha, hm_eq⟩
      have hi := hsm.injective hm_eq
      have hc0 : t.2.2 = 0 := Nat.lt_one_iff.mp (T.color_lt t ht)
      exact Prod.ext ha.symm (Prod.ext hi.symm hc0.symm)
  right_inv T := by
    classical
    ext I
    simp only [Finpartition.ofExistsUnique_parts, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨t, ⟨J, hJ, rfl⟩, rfl⟩
      have hspec :=
        (Classical.choose_spec (show ∃ a, ∃ i : Fin q, J = combCells p a (m i) from by
          rcases T.2 J hJ with ⟨a, _, ⟨i, rfl⟩, hJa⟩
          exact ⟨a, i, hJa⟩)).choose_spec
      rwa [← hspec]
    · intro hI
      refine ⟨_, ⟨I, hI, rfl⟩, ?_⟩
      have hspec :=
        (Classical.choose_spec (show ∃ a, ∃ i : Fin q, I = combCells p a (m i) from by
          rcases T.2 I hI with ⟨a, _, ⟨i, rfl⟩, hIa⟩
          exact ⟨a, i, hIa⟩)).choose_spec
      exact hspec.symm

end ColoredCombTilings

end Papers.arxiv_2107_02589
