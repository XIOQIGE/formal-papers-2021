module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toufik Mansour, Reza Rastegar, "Pattern
   occurrences in k-ary words revisited: A few new and old observations", arXiv:2102.00443,
   https://arxiv.org/abs/2102.00443, DOI: https://doi.org/10.1016/j.jcta.2022.105596. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.PatternOccurrence
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Papers.arxiv_2102_00443.PermutationSieve

/-!
# Counterexamples to Source Statement Discrepancies

Formal counterexamples witnessing three statement discrepancies in Mansour and Rastegar's paper
*Pattern occurrences in $k$-ary words revisited: a few new and old observations*
(`arXiv:2102.00443`, `main.tex`) under standard Lean axioms (the
Corollary 1.3 `1324` vs `2413` transposition witness is formalized separately in
`Papers/arxiv-2102.00443/Perm1324Witness.lean`):

1. **Block-pattern gap and growth rate**: for `m ≥ 1`, every ordered pair `a < b` contributes `0`,
   `1`, or `≥ m + 1` occurrences of `0^m 1^m` (`blockPattern m`). At `m = 4, k = 3, r = 4`, no
   ternary word has `4` occurrences, so the `n`-th root limit is `0 ≠ d - 1 = 1`
   (`theorem_1_1_b_counterexample`, `not_theorem_1_1_b`).
2. **Word polynomial-exponential refutations**: `v = [0, 0]` (`d = 1, k = 2`) refutes
   `∑_{i=0}^n a_i(n) (d - 1)^i` over `ℚ[X]` and `ℤ[X]`; `v = 0123` (`d = 4`) and `v = 012`
   (`d = 3`) over `k = 7` refute it over `ℤ[X]` via congruence mod `d - 1` (`not_theorem_1_1_c`);
   and `v = [0, 1]` (`d = 2, k = 3`) refutes even an eventual `∑_{j=0}^{d-1} a_j(n) j^n` over
   `ℤ[X]` (`binom(n + 2, 2) ∉ ℤ[n]`).
3. **Permutation polynomial-exponential refutations**: the RHS of Eq. (16) is independent of `r`
   (refuted at `v = [0, 1], n = 3`: `r = 0` gives `1`, `r = 1` gives `2`; `not_eq16`), and
   transient-free `ℚ[X]` substitution fails at `v = [0, 0]` (`d = 1`), where `f_0^v([k]^n) = 0`
   (`n > k`) but `f_0^v(S_n) = n! ≠ 0`.

## Main declarations

- `blockPattern`, `blockPattern_def`, `length_blockPattern`, `toFinset_blockPattern`,
  `get_blockPattern_of_lt`, `get_blockPattern_of_le`.
- `pairOccCount`, `pairOccCount_def`, `pairOccCount_eq_card_endpoints`,
  `patternOccCount_blockPattern_eq_sum`, `pairOccCount_gap`.
- `patternOccCount_blockPattern_four_ne_four`, `card_exactOccWords_blockPattern_four_eq_zero`,
  `theorem_1_1_b_counterexample`, `not_theorem_1_1_b`, `not_sec3_avoid_le_exactOcc`.
- `card_exactOccWords_zero_of_lt`, `card_exactOccWords_zero_constTwo_eq_zero`,
  `card_exactOccWords_zero_constTwo_two_one`, `card_exactOccWords_zero_constTwo_two_two`,
  `card_exactOccWords_zero_inc_eq_length`.
- `theorem_1_1_c_counterexample_d1`, `theorem_1_1_c_counterexample_d1_int`,
  `theorem_1_1_c_counterexample_d4`, `theorem_1_1_c_counterexample_d3`,
  `theorem_1_1_c_intended_int_poly_counterexample`, `not_theorem_1_1_c`,
  `not_theorem_1_1_c_rat`.
- `card_exactOccPerm_inc2_three`, `eq16_r_independence_counterexample`, `not_eq16`,
  `card_exactOccPerm_constTwo_zero`, `eq16_transient_free_counterexample`,
  `standing_hypotheses_nonempty`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2102.00443`):
- Standing hypotheses (`main.tex:162--189`): `standing_hypotheses_nonempty`.
- `\label{BM_theorem}` part (b) (line 186), `\label{f_decom2}` (line 535), and lines 538--540:
  `patternOccCount_blockPattern_four_ne_four`, `card_exactOccWords_blockPattern_four_eq_zero`,
  `theorem_1_1_b_counterexample`, `not_theorem_1_1_b`, `not_sec3_avoid_le_exactOcc`.
- `\label{BM_theorem}` part (c) (lines 187--188): `theorem_1_1_c_counterexample_d1`,
  `theorem_1_1_c_counterexample_d1_int`, `theorem_1_1_c_counterexample_d4`,
  `theorem_1_1_c_counterexample_d3`, `theorem_1_1_c_intended_int_poly_counterexample`,
  `not_theorem_1_1_c`, `not_theorem_1_1_c_rat`.
- `\label{Sn_poly}` (line 606): `eq16_r_independence_counterexample`, `not_eq16`,
  `eq16_transient_free_counterexample`.

## Formalization notes

See `Papers/arxiv-2102.00443/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2102_00443

open List

open scoped Polynomial
section BlockPatternCounterexample

/-- The two-letter block pattern `0^m 1^m` of length `2 * m` over `Fin 2`. -/
def blockPattern (m : ℕ) : List (Fin 2) := List.replicate m 0 ++ List.replicate m 1
lemma blockPattern_def (m : ℕ) : blockPattern m = List.replicate m 0 ++ List.replicate m 1 := rfl
@[simp, grind =] theorem length_blockPattern (m : ℕ) : (blockPattern m).length = 2 * m := by
  simp [blockPattern_def, two_mul]
@[simp, grind =] theorem toFinset_blockPattern {m : ℕ} (hm : 1 ≤ m) :
    (blockPattern m).toFinset = Finset.univ := by
  ext x
  have hm0 : m ≠ 0 := by omega
  fin_cases x <;> simp [blockPattern_def, hm0]

/-- Every index in the first block (`i < m`) of `blockPattern m` carries letter `0`. -/
theorem get_blockPattern_of_lt {m : ℕ} {i : Fin (blockPattern m).length} (hi : i.val < m) :
    (blockPattern m).get i = 0 := by
  rw [List.get_eq_getElem]; simp only [blockPattern_def]
  rw [List.getElem_append_left (by simp [hi])]; simp

/-- Every index in the second block (`m ≤ i`) of `blockPattern m` carries letter `1`. -/
theorem get_blockPattern_of_le {m : ℕ} {i : Fin (blockPattern m).length} (hi : m ≤ i.val) :
    (blockPattern m).get i = 1 := by
  rw [List.get_eq_getElem]; simp only [blockPattern_def]
  rw [List.getElem_append_right (by simp [hi])]; simp

/-- Number of occurrences of `blockPattern m` in `w` whose first `m` positions map to letter `a`
and whose last `m` positions map to letter `b`. -/
def pairOccCount {α : Type*} [LinearOrder α] (m : ℕ) (w : List α) (a b : α) : ℕ :=
  ((patternOccFinset (blockPattern m) w).filter fun f ↦
    ∀ i : Fin (blockPattern m).length,
      (i.val < m → w.get (f i) = a) ∧ (m ≤ i.val → w.get (f i) = b)).card
lemma pairOccCount_def {α : Type*} [LinearOrder α] (m : ℕ) (w : List α) (a b : α) :
    pairOccCount m w a b = ((patternOccFinset (blockPattern m) w).filter fun f ↦
      ∀ i : Fin (blockPattern m).length,
        (i.val < m → w.get (f i) = a) ∧ (m ≤ i.val → w.get (f i) = b)).card := rfl

/-- For `1 ≤ m`, `pairOccCount m w a b` equals the number of pattern occurrence embeddings
sending position `0` to `a` and position `m` to `b`. -/
theorem pairOccCount_eq_card_endpoints {α : Type*} [LinearOrder α] {m : ℕ} (hm : 1 ≤ m)
    (w : List α) (a b : α) :
    pairOccCount m w a b =
      ((patternOccFinset (blockPattern m) w).filter fun f ↦
        w.get (f ⟨0, by rw [length_blockPattern]; omega⟩) = a ∧
          w.get (f ⟨m, by rw [length_blockPattern]; omega⟩) = b).card := by
  rw [pairOccCount_def]; congr 1; ext f
  simp only [Finset.mem_filter, mem_patternOccFinset, true_and]
  let i₀ : Fin (blockPattern m).length := ⟨0, by rw [length_blockPattern]; omega⟩
  let i₁ : Fin (blockPattern m).length := ⟨m, by rw [length_blockPattern]; omega⟩
  refine ⟨fun h ↦ ⟨(h i₀).1 (by change 0 < m; omega), (h i₁).2 le_rfl⟩, fun ⟨h0, h1⟩ i ↦ ⟨?_, ?_⟩⟩
  · intro hi
    have hget : (blockPattern m).get i = (blockPattern m).get i₀ := by
      rw [get_blockPattern_of_lt hi, get_blockPattern_of_lt (by change 0 < m; omega)]
    exact ((isOrderIsomorphic_eq_iff f.orderIso_values i i₀).mpr hget).trans h0
  · intro hi
    have hget : (blockPattern m).get i = (blockPattern m).get i₁ := by
      rw [get_blockPattern_of_le hi, get_blockPattern_of_le (by change m ≤ m; exact le_rfl)]
    exact ((isOrderIsomorphic_eq_iff f.orderIso_values i i₁).mpr hget).trans h1

/-- For `1 ≤ m`, the total occurrence count of `blockPattern m` in `w` decomposes as the sum of
`pairOccCount m w a b` over all strictly ordered letter pairs `a < b`. -/
theorem patternOccCount_blockPattern_eq_sum {α : Type*} [LinearOrder α] [Fintype α]
    {m : ℕ} (hm : 1 ≤ m) (w : List α) :
    patternOccCount (blockPattern m) w =
      ∑ p ∈ ((Finset.univ : Finset α) ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2),
        pairOccCount m w p.1 p.2 := by
  let i₀ : Fin (blockPattern m).length := ⟨0, by rw [length_blockPattern]; omega⟩
  let i₁ : Fin (blockPattern m).length := ⟨m, by rw [length_blockPattern]; omega⟩
  let F : PatternOccEmbedding (blockPattern m) w → α × α := fun f ↦ (w.get (f i₀), w.get (f i₁))
  have hmaps : ∀ f ∈ patternOccFinset (blockPattern m) w,
      F f ∈ ((Finset.univ : Finset α) ×ˢ Finset.univ).filter fun p ↦ p.1 < p.2 := fun f _ ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    change w.get (f i₀) < w.get (f i₁)
    rw [f.get_apply_lt_iff i₀ i₁, get_blockPattern_of_lt (by change 0 < m; omega),
      get_blockPattern_of_le (by change m ≤ m; exact le_rfl)]
    decide
  rw [patternOccCount_def, Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [pairOccCount_eq_card_endpoints hm w p.1 p.2]
  exact congrArg Finset.card (by ext f; simp [F, i₀, i₁, Prod.ext_iff])

private def separatedPairs {ι : Type*} [LinearOrder ι] (Pa Pb : Finset ι) (m : ℕ) :
    Finset (Finset ι × Finset ι) :=
  ((Pa.powersetCard m) ×ˢ (Pb.powersetCard m)).filter fun p ↦ ∀ x ∈ p.1, ∀ y ∈ p.2, x < y
private lemma mem_separatedPairs {ι : Type*} [LinearOrder ι] {Pa Pb : Finset ι} {m : ℕ}
    {p : Finset ι × Finset ι} : p ∈ separatedPairs Pa Pb m ↔
      p ∈ (Pa.powersetCard m) ×ˢ (Pb.powersetCard m) ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, x < y :=
  Finset.mem_filter

private lemma card_separatedPairs_gap {ι : Type*} [LinearOrder ι] (Pa Pb : Finset ι) (m : ℕ) :
    (separatedPairs Pa Pb m).card = 0 ∨ (separatedPairs Pa Pb m).card = 1 ∨
      m + 1 ≤ (separatedPairs Pa Pb m).card := by
  by_cases hP : (separatedPairs Pa Pb m).card = 0
  · exact Or.inl hP
  obtain ⟨⟨X₀, Y₀⟩, hXY₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hP)
  obtain ⟨hXY₀_prod, hXY₀_lt⟩ := mem_separatedPairs.mp hXY₀
  have hX₀ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY₀_prod).1
  have hY₀ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hXY₀_prod).2
  have hmA : m ≤ Pa.card := hX₀.2 ▸ Finset.card_le_card hX₀.1
  have hmB : m ≤ Pb.card := hY₀.2 ▸ Finset.card_le_card hY₀.1
  let eA := Pa.orderEmbOfFin rfl; let eB := Pb.orderEmbOfFin rfl
  let Xmin : Finset ι := Finset.univ.map ⟨fun j : Fin m ↦ eA ⟨j.val, lt_of_lt_of_le j.isLt hmA⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj (eA.injective h))⟩
  let Ymax : Finset ι := Finset.univ.map ⟨fun j : Fin m ↦ eB ⟨Pb.card - m + j.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj (eB.injective h); omega)⟩
  have hXmin_pc : Xmin ∈ Pa.powersetCard m := Finset.mem_powersetCard.mpr
    ⟨fun _ hx ↦ by
      rcases Finset.mem_map.mp hx with ⟨_, _, rfl⟩; exact Finset.orderEmbOfFin_mem Pa rfl _,
      by simp [Xmin]⟩
  have hYmax_pc : Ymax ∈ Pb.powersetCard m := Finset.mem_powersetCard.mpr
    ⟨fun _ hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨_, _, rfl⟩; exact Finset.orderEmbOfFin_mem Pb rfl _,
      by simp [Ymax]⟩
  have hmin_lt : ∀ {X : Finset ι} {y : ι}, X ∈ Pa.powersetCard m →
      (∀ z ∈ X, z < y) → ∀ x ∈ Xmin, x < y := by
    intro X y hX hXy x hx; rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩; by_contra hnot
    have hsub : X ⊆ (Finset.univ : Finset (Fin j.val)).image
        (fun k ↦ eA ⟨k.val, lt_of_lt_of_le (lt_trans k.isLt j.isLt) hmA⟩) := fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
        ((Finset.image_orderEmbOfFin_univ Pa rfl).symm ▸ (Finset.mem_powersetCard.mp hX).1 hz)
      exact Finset.mem_image.mpr
        ⟨⟨k.val, Fin.lt_def.mp (eA.lt_iff_lt.mp (lt_of_lt_of_le (hXy _ hz) (le_of_not_gt hnot)))⟩,
          Finset.mem_univ _, rfl⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [(Finset.mem_powersetCard.mp hX).2, Finset.card_univ, Fintype.card_fin] at hcard
    exact absurd hcard (not_le_of_gt j.isLt)
  have hlt_max : ∀ {Y : Finset ι} {x : ι}, Y ∈ Pb.powersetCard m →
      (∀ z ∈ Y, x < z) → ∀ y ∈ Ymax, x < y := by
    intro Y x hY hxY y hy; rcases Finset.mem_map.mp hy with ⟨j, _, rfl⟩; by_contra hnot
    have hsub : Y ⊆ (Finset.univ : Finset (Fin (m - 1 - j.val))).image
        (fun k ↦ eB ⟨Pb.card - m + j.val + 1 + k.val, by omega⟩) := fun z hz ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
        ((Finset.image_orderEmbOfFin_univ Pb rfl).symm ▸ (Finset.mem_powersetCard.mp hY).1 hz)
      have hjk : Pb.card - m + j.val < k.val :=
        Fin.lt_def.mp (eB.lt_iff_lt.mp (lt_of_le_of_lt (le_of_not_gt hnot) (hxY _ hz)))
      exact Finset.mem_image.mpr ⟨⟨k.val - (Pb.card - m + j.val + 1), by omega⟩,
        Finset.mem_univ _, by congr 1; apply Fin.ext; dsimp; omega⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [(Finset.mem_powersetCard.mp hY).2, Finset.card_univ, Fintype.card_fin] at hcard
    have := j.isLt; omega
  have hXY_minmax : ∀ x ∈ Xmin, ∀ y ∈ Ymax, x < y := fun x hx y hy ↦
    hlt_max (Finset.mem_product.mp hXY₀_prod).2 (fun z hz ↦
      hmin_lt (Finset.mem_product.mp hXY₀_prod).1 (fun u hu ↦ hXY₀_lt u hu z hz) x hx) y hy
  let A := Pa.filter fun x ↦ ∀ y ∈ Ymax, x < y; let B := Pb.filter fun y ↦ ∀ x ∈ Xmin, x < y
  have hXminA : Xmin ⊆ A := fun x hx ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_powersetCard.mp hXmin_pc).1 hx, fun y hy ↦ hXY_minmax x hx y hy⟩
  have hYmaxB : Ymax ⊆ B := fun y hy ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_powersetCard.mp hYmax_pc).1 hy, fun x hx ↦ hXY_minmax x hx y hy⟩
  by_cases hA : m + 1 ≤ A.card
  · refine Or.inr (Or.inr ((Nat.choose_succ_self_right m).symm.trans_le
      ((Nat.choose_le_choose m hA).trans ?_)))
    rw [← Finset.card_powersetCard m A, ← Finset.card_image_of_injective (A.powersetCard m)
      (f := fun X ↦ (X, Ymax)) fun _ _ h ↦ (Prod.mk.inj h).1]
    refine Finset.card_le_card fun _ hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨X, hX, rfl⟩
    obtain ⟨hXA, hXc⟩ := Finset.mem_powersetCard.mp hX
    exact mem_separatedPairs.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hXA.trans (Finset.filter_subset _ _), hXc⟩, hYmax_pc⟩,
      fun x hx y hy ↦ (Finset.mem_filter.mp (hXA hx)).2 y hy⟩
  by_cases hB : m + 1 ≤ B.card
  · refine Or.inr (Or.inr ((Nat.choose_succ_self_right m).symm.trans_le
      ((Nat.choose_le_choose m hB).trans ?_)))
    rw [← Finset.card_powersetCard m B, ← Finset.card_image_of_injective (B.powersetCard m)
      (f := fun Y ↦ (Xmin, Y)) fun _ _ h ↦ (Prod.mk.inj h).2]
    refine Finset.card_le_card fun _ hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨Y, hY, rfl⟩
    obtain ⟨hYB, hYc⟩ := Finset.mem_powersetCard.mp hY
    exact mem_separatedPairs.mpr ⟨Finset.mem_product.mpr
      ⟨hXmin_pc, Finset.mem_powersetCard.mpr ⟨hYB.trans (Finset.filter_subset _ _), hYc⟩⟩,
      fun x hx y hy ↦ (Finset.mem_filter.mp (hYB hy)).2 x hx⟩
  have hA_is : Xmin = A :=
    Finset.eq_of_subset_of_card_le hXminA (by rw [(Finset.mem_powersetCard.mp hXmin_pc).2]; omega)
  have hB_is : Ymax = B :=
    Finset.eq_of_subset_of_card_le hYmaxB (by rw [(Finset.mem_powersetCard.mp hYmax_pc).2]; omega)
  have hP_sing : separatedPairs Pa Pb m = {(Xmin, Ymax)} := by
    ext ⟨X, Y⟩; simp only [Finset.mem_singleton, Prod.mk.injEq]; constructor
    · intro hXY; obtain ⟨hprod, hlt⟩ := mem_separatedPairs.mp hXY
      obtain ⟨hX, hY⟩ := Finset.mem_product.mp hprod
      exact ⟨(Finset.eq_of_subset_of_card_le (t := A) (fun x hx ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_powersetCard.mp hX).1 hx,
            fun y hy ↦ hlt_max hY (fun z hz ↦ hlt x hx z hz) y hy⟩)
          (by rw [(Finset.mem_powersetCard.mp hX).2]; omega)).trans hA_is.symm,
        (Finset.eq_of_subset_of_card_le (t := B) (fun y hy ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_powersetCard.mp hY).1 hy,
            fun x hx ↦ hmin_lt hX (fun z hz ↦ hlt z hz y hy) x hx⟩)
          (by rw [(Finset.mem_powersetCard.mp hY).2]; omega)).trans hB_is.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact mem_separatedPairs.mpr ⟨Finset.mem_product.mpr ⟨hXmin_pc, hYmax_pc⟩, hXY_minmax⟩
  exact Or.inr (Or.inl (by rw [hP_sing, Finset.card_singleton]))

private lemma mem_orderEmbOfFin_range_iff {ι : Type*} [LinearOrder ι] {m : ℕ}
    (S : Finset ι) (hS : S.card = m) (z : ι) : (∃ j : Fin m, S.orderEmbOfFin hS j = z) ↔ z ∈ S :=
  ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem S hS j, fun hz ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ((Finset.image_orderEmbOfFin_univ S hS).symm ▸ hz)
    exact ⟨j, rfl⟩⟩

private lemma pairOccCount_eq_card_separatedPairs {α : Type*} [LinearOrder α]
    (m : ℕ) (w : List α) {a b : α} (hab : a < b) :
    pairOccCount m w a b = (separatedPairs (w.letterPositions a) (w.letterPositions b) m).card := by
  rw [pairOccCount_def]
  let toPair : PatternOccEmbedding (blockPattern m) w →
      Finset (Fin w.length) × Finset (Fin w.length) := fun f ↦
    (Finset.univ.image fun j : Fin m ↦ f ⟨j.val, by rw [length_blockPattern]; omega⟩,
      Finset.univ.image fun j : Fin m ↦ f ⟨m + j.val, by rw [length_blockPattern]; omega⟩)
  refine Finset.card_bij (fun f _ ↦ toPair f) ?_ ?_ ?_
  · intro f hf; have hval := (Finset.mem_filter.mp hf).2
    refine mem_separatedPairs.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, fun x hx y hy ↦ ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨fun _ hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact mem_letterPositions.mpr ((hval _).1 j.isLt), by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦
          Fin.ext (by simpa using congrArg Fin.val (f.injective h)),
          Finset.card_univ, Fintype.card_fin]⟩
    · refine Finset.mem_powersetCard.mpr ⟨fun _ hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
        exact mem_letterPositions.mpr ((hval _).2 (by dsimp; omega)), by
        rw [Finset.card_image_of_injective _ fun _ _ h ↦
          Fin.ext (by have := congrArg Fin.val (f.injective h); dsimp at this; omega),
          Finset.card_univ, Fintype.card_fin]⟩
    · rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩
      exact f.strictMono (Fin.lt_def.mpr (by dsimp; omega))
  · intro f₁ _ f₂ _ hEq
    have himg : ∀ f : PatternOccEmbedding (blockPattern m) w, f.img = (toPair f).1 ∪ (toPair f).2 :=
      fun f ↦ by
        ext x; simp only [PatternOccEmbedding.mem_img, Finset.mem_union, toPair, Finset.mem_image,
          Finset.mem_univ, true_and]; constructor
        · rintro ⟨i, rfl⟩; by_cases hi : i.val < m
          · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
          · have hilt : i.val < 2 * m := by simpa [length_blockPattern] using i.isLt
            exact Or.inr ⟨⟨i.val - m, by omega⟩, congrArg f (Fin.ext (by dsimp; omega))⟩
        · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact ⟨_, rfl⟩
    exact PatternOccEmbedding.eq_of_img_eq (by rw [himg f₁, himg f₂, hEq])
  · rintro ⟨X, Y⟩ hXY; obtain ⟨hprod, hlt⟩ := mem_separatedPairs.mp hXY
    obtain ⟨hXsub, hXcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).1
    obtain ⟨hYsub, hYcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_product.mp hprod).2
    let raw : Fin (blockPattern m).length → Fin w.length := fun i ↦
      if hi : i.val < m then X.orderEmbOfFin hXcard ⟨i.val, hi⟩
      else Y.orderEmbOfFin hYcard ⟨i.val - m, by
        have hilt : i.val < 2 * m := by simpa [length_blockPattern] using i.isLt
        omega⟩
    have hsm : StrictMono raw := fun i j hij ↦ by
      by_cases hi : i.val < m <;> by_cases hj : j.val < m <;> simp only [raw, hi, hj, ↓reduceDIte]
      · exact (X.orderEmbOfFin hXcard).strictMono (Fin.lt_def.mpr hij)
      · exact hlt _ (Finset.orderEmbOfFin_mem X hXcard _) _ (Finset.orderEmbOfFin_mem Y hYcard _)
      · exact absurd hij (not_lt_of_ge (by omega))
      · exact (Y.orderEmbOfFin hYcard).strictMono (Fin.lt_def.mpr (by dsimp; omega))
    have hget_lt : ∀ i : Fin (blockPattern m).length, i.val < m → w.get (raw i) = a := fun i hi ↦ by
      simp only [raw, hi, ↓reduceDIte]
      exact mem_letterPositions.mp (hXsub (Finset.orderEmbOfFin_mem X hXcard _))
    have hget_ge : ∀ i : Fin (blockPattern m).length, m ≤ i.val → w.get (raw i) = b := fun i hi ↦ by
      simp only [raw, not_lt_of_ge hi, ↓reduceDIte]
      exact mem_letterPositions.mp (hYsub (Finset.orderEmbOfFin_mem Y hYcard _))
    let f : PatternOccEmbedding (blockPattern m) w :=
      { toOrderEmbedding := OrderEmbedding.ofStrictMono raw hsm
        orderIso_values := fun i j ↦ by
          change w.get (raw i) < w.get (raw j) ↔ (blockPattern m).get i < (blockPattern m).get j
          by_cases hi : i.val < m <;> by_cases hj : j.val < m
          · rw [hget_lt i hi, hget_lt j hj, get_blockPattern_of_lt hi, get_blockPattern_of_lt hj]
            simp
          · rw [hget_lt i hi, hget_ge j (not_lt.mp hj), get_blockPattern_of_lt hi,
              get_blockPattern_of_le (not_lt.mp hj)]; exact ⟨fun _ ↦ by decide, fun _ ↦ hab⟩
          · rw [hget_ge i (not_lt.mp hi), hget_lt j hj, get_blockPattern_of_le (not_lt.mp hi),
              get_blockPattern_of_lt hj]
            exact ⟨fun h ↦ absurd h (not_lt_of_gt hab), fun h ↦ absurd h (by decide)⟩
          · rw [hget_ge i (not_lt.mp hi), hget_ge j (not_lt.mp hj),
              get_blockPattern_of_le (not_lt.mp hi), get_blockPattern_of_le (not_lt.mp hj)]; simp }
    refine ⟨f, Finset.mem_filter.mpr ⟨mem_patternOccFinset _ _ _, fun i ↦
      ⟨hget_lt i, hget_ge i⟩⟩, Prod.ext ?_ ?_⟩
    · ext x; simp only [toPair, Finset.mem_image, Finset.mem_univ, true_and]
      change (∃ j : Fin m, raw ⟨j.val, _⟩ = x) ↔ x ∈ X
      simpa only [raw, Fin.is_lt, ↓reduceDIte] using mem_orderEmbOfFin_range_iff X hXcard x
    · ext y; simp only [toPair, Finset.mem_image, Finset.mem_univ, true_and]
      change (∃ j : Fin m, raw ⟨m + j.val, _⟩ = y) ↔ y ∈ Y
      have hnot : ∀ j : Fin m, ¬ (m + j.val < m) := fun _ ↦ by omega
      simpa only [raw, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta] using
        mem_orderEmbOfFin_range_iff Y hYcard y

/-- Occurrence-count gap for `blockPattern m`: for every strictly ordered letter pair `a < b`,
the number of occurrences of `0^m 1^m` using letters `(a, b)` is `0`, `1`, or at least `m + 1`. -/
theorem pairOccCount_gap {α : Type*} [LinearOrder α] (m : ℕ) (w : List α) {a b : α} (hab : a < b) :
    pairOccCount m w a b = 0 ∨ pairOccCount m w a b = 1 ∨ m + 1 ≤ pairOccCount m w a b := by
  rw [pairOccCount_eq_card_separatedPairs m w hab]
  exact card_separatedPairs_gap (w.letterPositions a) (w.letterPositions b) m

/-- No ternary word can contain `blockPattern 4` (`00001111`) exactly `4` times. -/
theorem patternOccCount_blockPattern_four_ne_four (w : List (Fin 3)) :
    patternOccCount (blockPattern 4) w ≠ 4 := by
  rw [patternOccCount_blockPattern_eq_sum (by omega : 1 ≤ 4) w]
  have hpairs : ((Finset.univ : Finset (Fin 3)) ×ˢ Finset.univ).filter (fun p ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [hpairs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  dsimp only
  have h01 := pairOccCount_gap 4 w (show (0 : Fin 3) < 1 by decide)
  have h02 := pairOccCount_gap 4 w (show (0 : Fin 3) < 2 by decide)
  have h12 := pairOccCount_gap 4 w (show (1 : Fin 3) < 2 by decide); omega

/-- For every length `n`, there are zero ternary words containing `blockPattern 4` exactly `4`
times. -/
theorem card_exactOccWords_blockPattern_four_eq_zero (n : ℕ) :
    (exactOccWords (blockPattern 4) 4 (Finset.univ : Finset (Fin 3)) n).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
  exact patternOccCount_blockPattern_four_ne_four w (mem_exactOccWords.mp hw).2

/-- Counterexample showing that for `v = blockPattern 4` (length `8 ≥ 2`, `d = 2` distinct letters)
over `Fin 3` (`3 > 2`) with `r = 4`, the `n`-th root of exact-occurrence word counts tends to `0`
and therefore does not tend to `d - 1 = 1`. -/
theorem theorem_1_1_b_counterexample :
    let v := blockPattern 4
    2 ≤ v.length ∧ v.toFinset.card = 2 ∧ v.toFinset.card < 3 ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ((exactOccWords v 4 (Finset.univ : Finset (Fin 3)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds 0) ∧
    ¬ Filter.Tendsto
      (fun n : ℕ ↦ ((exactOccWords v 4 (Finset.univ : Finset (Fin 3)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
      Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ)) := by
  dsimp only; have hcard : (blockPattern 4).toFinset.card = 2 := by
    rw [toFinset_blockPattern (by omega)]; decide
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ ((exactOccWords (blockPattern 4) 4 (Finset.univ : Finset (Fin 3)) n).card : ℝ) ^
        ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [card_exactOccWords_blockPattern_four_eq_zero n, Nat.cast_zero,
      Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))]
  refine ⟨by simp, hcard, by omega, htend, fun h1 ↦ ?_⟩
  have h01 := tendsto_nhds_unique htend h1; rw [hcard] at h01; norm_num at h01
end BlockPatternCounterexample

section SmallLengthAvoidanceAndPolyExpCounterexamples

/-- Every `k`-ary word of length strictly smaller than `v.length` avoids `v`, giving `k ^ n`
avoiding words. -/
theorem card_exactOccWords_zero_of_lt {α : Type*} [LinearOrder α] (v : List α)
    {k n : ℕ} (h : n < v.length) :
    (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card = k ^ n := by
  have heq : exactOccWords v 0 (Finset.univ : Finset (Fin k)) n =
      wordsOn (Finset.univ : Finset (Fin k)) n := by
    ext w; simp only [mem_exactOccWords, and_iff_left_iff_imp]
    exact fun hw ↦ patternOccCount_eq_zero_of_length_lt ((mem_wordsOn.mp hw).1.symm ▸ h)
  rw [heq, card_wordsOn, Finset.card_univ, Fintype.card_fin]

private lemma patternOccCount_constTwo_eq_zero_iff {β : Type*} [LinearOrder β] (w : List β) :
    patternOccCount ([0, 0] : List (Fin 1)) w = 0 ↔ Function.Injective w.get := by
  rw [← avoidsWordPattern_def, avoidsWordPattern_iff_forall]
  constructor
  · intro h i j hij
    have haux : ∀ p q : Fin w.length, p < q → w.get p = w.get q → False := fun p q hpq hval ↦ by
      let f : Fin ([0, 0] : List (Fin 1)).length ↪o Fin w.length := OrderEmbedding.ofStrictMono
        (fun t : Fin 2 ↦ if t = 0 then p else q) fun a b hab ↦ by
          fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact hpq
      refine h f fun a b ↦ ?_
      change w.get (f a) < w.get (f b) ↔
        ([0, 0] : List (Fin 1)).get a < ([0, 0] : List (Fin 1)).get b
      have hfalse : ¬ ([0, 0] : List (Fin 1)).get a < ([0, 0] : List (Fin 1)).get b := by
        fin_cases a <;> fin_cases b <;> decide
      have hf0 : f 0 = p := rfl; have hf1 : f 1 = q := rfl
      have heq : w.get (f a) = w.get (f b) := by
        fin_cases a <;> fin_cases b <;>
          first | rfl | exact hf0 ▸ hf1 ▸ hval | exact hf0 ▸ hf1 ▸ hval.symm
      exact ⟨fun h' ↦ absurd h' (by rw [heq]; exact lt_irrefl _), fun h' ↦ absurd h' hfalse⟩
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ haux i j hlt hij) (fun hgt ↦ haux j i hgt hij.symm)
  · intro hinj f hiso
    have hget : ([0, 0] : List (Fin 1)).get 0 = ([0, 0] : List (Fin 1)).get 1 := by decide
    exact absurd (f.injective (hinj ((isOrderIsomorphic_eq_iff hiso 0 1).mpr hget))) (by decide)

/-- By the pigeonhole principle, no word of length `n > k` over `Fin k` can avoid `[0, 0]`. -/
theorem card_exactOccWords_zero_constTwo_eq_zero {k n : ℕ} (h : k < n) :
    (exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin k)) n).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_)
  obtain ⟨hwon, hcnt⟩ := mem_exactOccWords.mp hw
  have hle := Fintype.card_le_of_injective w.get ((patternOccCount_constTwo_eq_zero_iff w).mp hcnt)
  simp only [Fintype.card_fin, (mem_wordsOn.mp hwon).1] at hle; omega

/-- There are `2` binary words of length `1` avoiding `[0, 0]`. -/
theorem card_exactOccWords_zero_constTwo_two_one :
    (exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 2)) 1).card = 2 := by
  simpa using card_exactOccWords_zero_of_lt ([0, 0] : List (Fin 1)) (k := 2) (n := 1) (by decide)

/-- There are `2` binary words of length `2` avoiding `[0, 0]`. -/
theorem card_exactOccWords_zero_constTwo_two_two :
    (exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 2)) 2).card = 2 := by decide

/-- The number of `k`-ary words of length `d` avoiding the strictly increasing pattern
`List.ofFn (id : Fin d → Fin d)` equals `k ^ d - k.choose d`. -/
theorem card_exactOccWords_zero_inc_eq_length (d k : ℕ) :
    (exactOccWords (List.ofFn (id : Fin d → Fin d)) 0 (Finset.univ : Finset (Fin k)) d).card =
      k ^ d - k.choose d := by
  let v : List (Fin d) := List.ofFn id
  have hvlen : v.length = d := List.length_ofFn
  have hchar : ∀ w ∈ wordsOn (Finset.univ : Finset (Fin k)) d,
      patternOccCount v w = 0 ↔ ¬ StrictMono w.get := fun w hw ↦ by
    have hwlen : w.length = d := (mem_wordsOn.mp hw).1
    rw [← avoidsWordPattern_def, avoidsWordPattern_iff_isEmpty, ← not_nonempty_iff]
    refine not_congr ⟨fun ⟨f⟩ i j hij ↦ ?_, fun hsm ↦ ?_⟩
    · have hcard : (Finset.univ : Finset (Fin w.length)).card = v.length := by
        rw [Finset.card_univ, Fintype.card_fin, hwlen, hvlen]
      have hord : f.toOrderEmbedding =
          (Fin.castOrderIso (hvlen.trans hwlen.symm)).toOrderEmbedding :=
        (Finset.orderEmbOfFin_unique' hcard fun _ ↦ Finset.mem_univ _).trans
          (Finset.orderEmbOfFin_unique' hcard fun _ ↦ Finset.mem_univ _).symm
      have hfcast : ∀ t : Fin w.length, f (t.cast (hwlen.trans hvlen.symm)) = t := fun t ↦ by
        change f.toOrderEmbedding _ = t; rw [hord]; exact Fin.ext rfl
      rw [← hfcast i, ← hfcast j, f.get_apply_lt_iff]; simpa [v, List.get_eq_getElem] using hij
    · refine ⟨{ toOrderEmbedding := (Fin.castOrderIso (hvlen.trans hwlen.symm)).toOrderEmbedding
                orderIso_values := fun i j ↦ ?_ }⟩
      change w.get (i.cast (hvlen.trans hwlen.symm)) < w.get (j.cast (hvlen.trans hwlen.symm)) ↔
        v.get i < v.get j
      rw [hsm.lt_iff_lt, Fin.lt_def, Fin.lt_def]; simp [v, List.get_eq_getElem]
  let W := wordsOn (Finset.univ : Finset (Fin k)) d
  have hpart : (exactOccWords v 0 (Finset.univ : Finset (Fin k)) d).card +
      (W.filter fun w ↦ StrictMono w.get).card = k ^ d := by
    have hfilt : exactOccWords v 0 (Finset.univ : Finset (Fin k)) d =
        W.filter fun w ↦ ¬ StrictMono w.get := by
      ext w; simp only [mem_exactOccWords, Finset.mem_filter, W]
      exact ⟨fun ⟨hw, h0⟩ ↦ ⟨hw, (hchar w hw).mp h0⟩, fun ⟨hw, hns⟩ ↦ ⟨hw, (hchar w hw).mpr hns⟩⟩
    rw [hfilt, add_comm, Finset.card_filter_add_card_filter_not, card_wordsOn, Finset.card_univ,
      Fintype.card_fin]
  have hsm_card : (W.filter fun w ↦ StrictMono w.get).card = k.choose d := by
    rw [← (by simp : ((Finset.univ : Finset (Fin k)).powersetCard d).card = k.choose d)]
    refine (Finset.card_bij
      (fun (T : Finset (Fin k)) (hT : T ∈ (Finset.univ : Finset (Fin k)).powersetCard d) ↦
        List.ofFn (T.orderEmbOfFin (Finset.mem_powersetCard.mp hT).2)) ?_ ?_ ?_).symm
    · intro T hT; have hcard := (Finset.mem_powersetCard.mp hT).2
      refine Finset.mem_filter.mpr ⟨mem_wordsOn.mpr ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩,
        fun i j hij ↦ by
          have hlt : (⟨i.val, by simpa using i.isLt⟩ : Fin d) < ⟨j.val, by simpa using j.isLt⟩ :=
            hij
          simpa [List.get_eq_getElem] using (T.orderEmbOfFin hcard).strictMono hlt⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have htoF : ∀ (T : Finset (Fin k)) (hT : T.card = d),
          (List.ofFn (T.orderEmbOfFin hT)).toFinset = T := fun T hT ↦ by
        ext x; simpa [List.mem_toFinset, List.mem_ofFn] using mem_orderEmbOfFin_range_iff T hT x
      rw [← htoF T₁ (Finset.mem_powersetCard.mp hT₁).2,
        ← htoF T₂ (Finset.mem_powersetCard.mp hT₂).2, heq]
    · intro w hw; obtain ⟨hwon, hsm⟩ := Finset.mem_filter.mp hw
      have hwlen : w.length = d := (mem_wordsOn.mp hwon).1
      have hTcard : w.toFinset.card = d := by
        have himg : Finset.univ.image w.get = w.toFinset := by ext x; simp [List.mem_iff_get]
        rw [← himg, Finset.card_image_of_injective _ hsm.injective, Finset.card_univ,
          Fintype.card_fin, hwlen]
      refine ⟨w.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩, ?_⟩
      let e : Fin d ↪o Fin k := OrderEmbedding.ofStrictMono (fun i ↦ w.get (i.cast hwlen.symm))
        fun _ _ h ↦ hsm (Fin.lt_def.mpr h)
      have he : e = w.toFinset.orderEmbOfFin hTcard :=
        Finset.orderEmbOfFin_unique' hTcard fun i ↦ List.mem_toFinset.mpr (List.get_mem w _)
      refine List.ext_getElem (by simp [hwlen]) fun i hi _ ↦ ?_
      rw [List.getElem_ofFn]; simpa [e, List.get_eq_getElem] using
        congrArg (fun f : Fin d ↪o Fin k ↦ f ⟨i, by simpa using hi⟩) he.symm
  change (exactOccWords v 0 (Finset.univ : Finset (Fin k)) d).card = k ^ d - k.choose d; omega

private lemma polynomial_eq_zero_of_forall_ge_eval_natCast {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] {p : R[X]} {M : ℕ}
    (h : ∀ n : ℕ, M ≤ n → p.eval (n : R) = 0) : p = 0 := by
  classical
  by_contra hp
  let S : Finset R := (Finset.Ico M (M + p.natDegree + 1)).image (Nat.cast : ℕ → R)
  have hSsub : S ⊆ p.roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (h n (Finset.mem_Ico.mp hn).1))
  have hScard : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]; omega
  have hle := ((Finset.card_le_card hSsub).trans (Multiset.toFinset_card_le _)).trans
    (Polynomial.card_roots' p); omega

/-- Refutation over `ℚ[X]` at `v = [0, 0]` (`d = 1`, `k = 2`) of representing `0`-occurrence word
counts as `∑_{i=0}^n a_i(n) (d - 1)^i` for all `n ≥ 1`. -/
theorem theorem_1_1_c_counterexample_d1 :
    ¬ ∃ a : ℕ → ℚ[X], ∀ n : ℕ, 1 ≤ n →
      ((exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 2)) n).card : ℚ) =
        ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℚ) * ((1 - 1 : ℚ) ^ i) := by
  rintro ⟨a, ha⟩
  have hcol : ∀ n : ℕ,
      ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℚ) * ((1 - 1 : ℚ) ^ i) = (a 0).eval (n : ℚ) :=
    fun n ↦ by rw [sub_self, Finset.sum_eq_single 0 (fun _ _ h0 ↦ by simp [zero_pow h0])
      (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]; simp
  have ha0 : a 0 = 0 := polynomial_eq_zero_of_forall_ge_eval_natCast (M := 3) fun n hn ↦ by
    have h := ha n (by omega)
    rw [hcol n, card_exactOccWords_zero_constTwo_eq_zero (by omega), Nat.cast_zero] at h
    exact h.symm
  have h1 := ha 1 le_rfl
  rw [hcol 1, ha0, Polynomial.eval_zero, card_exactOccWords_zero_constTwo_two_one] at h1
  norm_num at h1

/-- Refutation over `ℤ[X]` at `v = [0, 0]` (`d = 1`, `k = 2`) of representing `0`-occurrence word
counts as `∑_{i=0}^n a_i(n) (d - 1)^i` for all `n ≥ 1`. -/
theorem theorem_1_1_c_counterexample_d1_int :
    ¬ ∃ a : ℕ → ℤ[X], ∀ n : ℕ, 1 ≤ n →
      ((exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 2)) n).card : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℤ) * ((1 - 1 : ℤ) ^ i) := by
  rintro ⟨a, ha⟩
  refine theorem_1_1_c_counterexample_d1 ⟨fun i ↦ (a i).map (Int.castRingHom ℚ), fun n hn ↦ ?_⟩
  simpa [Polynomial.eval_map, Polynomial.eval₂_hom] using congrArg (Int.cast : ℤ → ℚ) (ha n hn)

private lemma sum_eval_mul_pow_modEq (a : ℕ → ℤ[X]) (m n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℤ) * (m : ℤ) ^ i ≡
      (a 0).eval (n : ℤ) [ZMOD (m : ℤ)] := by
  rw [Finset.sum_range_succ', pow_zero, mul_one]
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_); rw [add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ ↦ by rw [pow_succ]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _

private lemma eval_add_modEq (p : ℤ[X]) (m n : ℕ) :
    p.eval ((n + m : ℕ) : ℤ) ≡ p.eval (n : ℤ) [ZMOD (m : ℤ)] := by
  refine Int.ModEq.symm (Int.modEq_iff_dvd.mpr ?_)
  have h := Polynomial.sub_dvd_eval_sub ((n + m : ℕ) : ℤ) (n : ℤ) p
  rwa [show ((n + m : ℕ) : ℤ) - (n : ℤ) = (m : ℤ) by push_cast; ring] at h

private lemma not_poly_exp_int_of_inc_modEq_ne {d k : ℕ} (hd : 2 ≤ d)
    (hne : ¬ ((k ^ d - k.choose d : ℕ) : ℤ) ≡ ((k ^ 1 : ℕ) : ℤ) [ZMOD ((d - 1 : ℕ) : ℤ)]) :
    ¬ ∃ a : ℕ → ℤ[X], ∀ n : ℕ, 1 ≤ n →
      ((exactOccWords (List.ofFn (id : Fin d → Fin d)) 0 (Finset.univ : Finset (Fin k)) n).card :
          ℤ) = ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℤ) * (((d - 1 : ℕ) : ℤ) ^ i) := by
  rintro ⟨a, ha⟩
  have h1 := ha 1 le_rfl; rw [card_exactOccWords_zero_of_lt _ (by simp; omega)] at h1
  have hd_eq := ha d (by omega); rw [card_exactOccWords_zero_inc_eq_length d k] at hd_eq
  have hm1 : ((k ^ 1 : ℕ) : ℤ) ≡ (a 0).eval (1 : ℤ) [ZMOD ((d - 1 : ℕ) : ℤ)] :=
    h1 ▸ sum_eval_mul_pow_modEq a (d - 1) 1
  have hmd : ((k ^ d - k.choose d : ℕ) : ℤ) ≡ (a 0).eval (d : ℤ) [ZMOD ((d - 1 : ℕ) : ℤ)] :=
    hd_eq ▸ sum_eval_mul_pow_modEq a (d - 1) d
  have hstep : (a 0).eval (d : ℤ) ≡ (a 0).eval (1 : ℤ) [ZMOD ((d - 1 : ℕ) : ℤ)] := by
    simpa [show 1 + (d - 1) = d by omega] using eval_add_modEq (a 0) (d - 1) 1
  exact hne ((hmd.trans hstep).trans hm1.symm)

/-- Refutation over `ℤ[X]` at `v = 0123` (`d = 4`, `k = 7 > 4`) of representing `0`-occurrence word
counts as `∑_{i=0}^n a_i(n) (d - 1)^i` for all `n ≥ 1`, via congruence modulo `3`. -/
theorem theorem_1_1_c_counterexample_d4 :
    let v : List (Fin 4) := List.ofFn id
    2 ≤ v.length ∧ v.toFinset.card = 4 ∧ v.toFinset.card < 7 ∧
    ¬ ∃ a : ℕ → ℤ[X], ∀ n : ℕ, 1 ≤ n →
      ((exactOccWords v 0 (Finset.univ : Finset (Fin 7)) n).card : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℤ) * ((4 - 1 : ℤ) ^ i) := by
  dsimp only; have hcard : (List.ofFn (id : Fin 4 → Fin 4)).toFinset.card = 4 := by decide
  refine ⟨by simp, hcard, by omega, ?_⟩
  simpa [show ((4 - 1 : ℕ) : ℤ) = (4 - 1 : ℤ) by norm_num] using
    not_poly_exp_int_of_inc_modEq_ne (d := 4) (k := 7) (by omega) (by decide)

/-- Refutation over `ℤ[X]` at `v = 012` (`d = 3`, `k = 7 > 3`) of representing `0`-occurrence word
counts as `∑_{i=0}^n a_i(n) (d - 1)^i` for all `n ≥ 1`, via parity modulo `2`. -/
theorem theorem_1_1_c_counterexample_d3 :
    let v : List (Fin 3) := List.ofFn id
    2 ≤ v.length ∧ v.toFinset.card = 3 ∧ v.toFinset.card < 7 ∧
    ¬ ∃ a : ℕ → ℤ[X], ∀ n : ℕ, 1 ≤ n →
      ((exactOccWords v 0 (Finset.univ : Finset (Fin 7)) n).card : ℤ) =
        ∑ i ∈ Finset.range (n + 1), (a i).eval (n : ℤ) * ((3 - 1 : ℤ) ^ i) := by
  dsimp only; have hcard : (List.ofFn (id : Fin 3 → Fin 3)).toFinset.card = 3 := by decide
  refine ⟨by simp, hcard, by omega, ?_⟩
  simpa [show ((3 - 1 : ℕ) : ℤ) = (3 - 1 : ℤ) by norm_num] using
    not_poly_exp_int_of_inc_modEq_ne (d := 3) (k := 7) (by omega) (by decide)

/-- Refutation over `ℤ[X]` at `v = [0, 1]` (`d = 2`, `k = 3 > 2`) of even an eventual
polynomial-exponential representation `∑_{j=0}^{1} a_j(n) j^n` (`∀ n ≥ N₀`). -/
theorem theorem_1_1_c_intended_int_poly_counterexample :
    ¬ ∃ (N₀ : ℕ) (a : ℕ → ℤ[X]), ∀ n : ℕ, N₀ ≤ n →
      ((exactOccWords ([0, 1] : List (Fin 2)) 0 (Finset.univ : Finset (Fin 3)) n).card : ℤ) =
        ∑ j ∈ Finset.range 2, (a j).eval (n : ℤ) * (j : ℤ) ^ n := by
  rintro ⟨N₀, a, ha⟩
  let q : ℤ[X] := 2 * a 1 - (Polynomial.X ^ 2 + 3 * Polynomial.X + 2)
  have hq : q = 0 := polynomial_eq_zero_of_forall_ge_eval_natCast (M := max N₀ 1) fun n hn ↦ by
    have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have h := ha n (le_trans (le_max_left N₀ 1) hn)
    rw [card_exactOccWords_inc2_zero 3 n, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, show n + 3 - 1 = n + 2 by omega,
      Nat.cast_zero, zero_pow (by omega : n ≠ 0), mul_zero, zero_add,
      Nat.cast_one, one_pow, mul_one] at h
    have hchoose : 2 * (n + 2).choose n = (n + 2) * (n + 1) := by
      rw [show (n + 2).choose n = (n + 2).choose 2 by
        simpa [Nat.add_sub_cancel_left] using (Nat.choose_symm (by omega : n ≤ n + 2)).symm,
        Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
      exact Nat.mul_div_cancel'
        (mul_comm (n + 1) (n + 2) ▸ (Nat.even_mul_succ_self (n + 1)).two_dvd)
    have hchoose_z : (2 : ℤ) * ((n + 2).choose n : ℤ) = ((n : ℤ) + 2) * ((n : ℤ) + 1) := by
      exact_mod_cast hchoose
    simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; rw [← h]; linarith
  have h2 : q.coeff 2 = 0 := by rw [hq, Polynomial.coeff_zero]
  have hcoeff : q.coeff 2 = 2 * (a 1).coeff 2 - 1 := by
    simp [q, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  omega
end SmallLengthAvoidanceAndPolyExpCounterexamples

section PermPolyExpCounterexamples

/-- Exact counts of permutations in `Equiv.Perm (Fin 3)` with `0` and `1` occurrences of `[0, 1]`.
-/
theorem card_exactOccPerm_inc2_three :
    (exactOccPerm ([0, 1] : List (Fin 2)) 0 3).card = 1 ∧
      (exactOccPerm ([0, 1] : List (Fin 2)) 1 3).card = 2 := by decide

/-- Refutation of representing `|(exactOccPerm v r n)|` by an `r`-independent alternating sum of
polynomials in `n`, witnessed by `v = [0, 1]` at `n = 3` (`r = 0` vs `r = 1`). -/
theorem eq16_r_independence_counterexample :
    ¬ ∃ a : ℕ → ℕ → ℤ[X], ∀ r n : ℕ, 1 ≤ n →
      ((exactOccPerm ([0, 1] : List (Fin 2)) r n).card : ℤ) =
        ∑ i ∈ Finset.range (n + 1), ((2 - 1 : ℤ) ^ i) *
          ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (a i k).eval (n : ℤ) := by
  rintro ⟨a, ha⟩
  have h01 := (ha 0 3 (by omega)).trans (ha 1 3 (by omega)).symm
  rw [card_exactOccPerm_inc2_three.1, card_exactOccPerm_inc2_three.2] at h01; norm_num at h01

/-- Every permutation in `Equiv.Perm (Fin n)` has pairwise distinct letters and therefore avoids
`[0, 0]`, so there are `n!` such permutations. -/
theorem card_exactOccPerm_constTwo_zero (n : ℕ) :
    (exactOccPerm ([0, 0] : List (Fin 1)) 0 n).card = n.factorial := by
  have huniv : exactOccPerm ([0, 0] : List (Fin 1)) 0 n = Finset.univ := by
    ext ω; simp only [mem_exactOccPerm, Finset.mem_univ, iff_true,
      patternOccCount_constTwo_eq_zero_iff]; intro i j hij
    rw [List.get_eq_getElem, List.get_eq_getElem, Equiv.Perm.getElem_toWord,
      Equiv.Perm.getElem_toWord] at hij
    exact Fin.ext (by simpa using congrArg Fin.val (ω.injective hij))
  rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Counterexample at `v = [0, 0]` (`d = 1`) showing that word avoidance counts vanish for all
`n > k`, whereas every permutation avoids `[0, 0]` (`n!` permutations), disagreeing for every `n`
with the empty transient-free rational polynomial-exponential sum over `j ∈ [1, d - 1]`. -/
theorem eq16_transient_free_counterexample :
    let v : List (Fin 1) := [0, 0]
    (∀ k n : ℕ, k < n →
      (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card = 0) ∧
    (∀ n : ℕ, (exactOccPerm v 0 n).card = n.factorial) ∧
    (∀ (q : ℕ → ℕ → ℚ[X]) (n : ℕ),
      ((exactOccPerm v 0 n).card : ℚ) ≠
        ∑ j ∈ Finset.Ico 1 1,
          (∑ k ∈ Finset.Icc 1 n,
            (-1 : ℚ) ^ (n - k) * (n.choose k : ℚ) * (q j k).eval (n : ℚ)) * (j : ℚ) ^ n) := by
  refine ⟨fun _ _ h ↦ card_exactOccWords_zero_constTwo_eq_zero h,
    card_exactOccPerm_constTwo_zero, fun _ n ↦ ?_⟩
  rw [card_exactOccPerm_constTwo_zero n, Finset.Ico_self, Finset.sum_empty]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
end PermPolyExpCounterexamples

section UniversalStatementRefutations

/-- Explicit universal refutation of Theorem 1.1(b) (`main.tex:186`) under all standing
hypotheses (`1 ≤ k`, `2 ≤ v.length`, `v.toFinset.card < k`), instantiated at `k = 3`,
`v = (blockPattern 4).map Fin.castSucc` (`d = 2`), and `r = 4`. -/
theorem not_theorem_1_1_b :
    ¬ (∀ (k : ℕ) (v : List (Fin k)) (r : ℕ),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k →
      Filter.Tendsto
        (fun n : ℕ ↦
          ((exactOccWords v r (Finset.univ : Finset (Fin k)) n).card : ℝ) ^ ((n : ℝ)⁻¹))
        Filter.atTop (nhds ((v.toFinset.card - 1 : ℕ) : ℝ))) := by
  intro h
  let v : List (Fin 3) := (blockPattern 4).map Fin.castSucc
  have hv_len : 2 ≤ v.length := by simp [v]
  have hv_card : v.toFinset.card = 2 := by decide
  have htend := h 3 v 4 (by omega) hv_len (by omega)
  have heq : ∀ n : ℕ,
      exactOccWords v 4 (Finset.univ : Finset (Fin 3)) n =
        exactOccWords (blockPattern 4) 4 (Finset.univ : Finset (Fin 3)) n := fun n ↦ by
    ext w
    simp only [v, mem_exactOccWords]
    rw [patternOccCount_map_left_of_strictMono
      (Fin.strictMono_castSucc (n := 2)) (blockPattern 4) w]
  have hce := theorem_1_1_b_counterexample
  dsimp only at hce
  simp only [heq, hv_card] at htend
  exact hce.2.2.2.2 (by simpa [hce.2.1] using htend)

/-- Explicit universal refutation of Theorem 1.1(c) over `ℤ[X]` (`main.tex:187--188`) under all
standing hypotheses (`1 ≤ k`, `2 ≤ v.length`, `v.toFinset.card < k`), instantiated at `k = 7` and
`v = List.ofFn (Fin.castLE (by decide : 3 ≤ 7))` (`d = 3`). -/
theorem not_theorem_1_1_c :
    ¬ (∀ (k : ℕ) (v : List (Fin k)),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k →
      ∃ a : ℕ → ℤ[X], ∀ n : ℕ, 1 ≤ n →
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℤ) =
          ∑ i ∈ Finset.range (n + 1),
            (a i).eval (n : ℤ) * (((v.toFinset.card - 1 : ℕ) : ℤ) ^ i)) := by
  intro h
  let f : Fin 3 → Fin 7 := Fin.castLE (by decide : 3 ≤ 7)
  let v : List (Fin 7) := List.ofFn f
  have hv_len : 2 ≤ v.length := by decide
  have hv_card : v.toFinset.card = 3 := by decide
  have hv_map : v = (List.ofFn (id : Fin 3 → Fin 3)).map f := by decide
  obtain ⟨a, ha⟩ := h 7 v (by omega) hv_len (by omega)
  have hce := theorem_1_1_c_counterexample_d3
  dsimp only at hce
  refine hce.2.2.2 ⟨a, fun n hn ↦ ?_⟩
  have hcnt : exactOccWords v 0 (Finset.univ : Finset (Fin 7)) n =
      exactOccWords (List.ofFn (id : Fin 3 → Fin 3)) 0 (Finset.univ : Finset (Fin 7)) n := by
    ext w
    simp only [mem_exactOccWords]
    rw [hv_map, patternOccCount_map_left_of_strictMono
      (Fin.strictMono_castLE (by decide : 3 ≤ 7)) (List.ofFn (id : Fin 3 → Fin 3)) w]
  have hbase : (((v.toFinset.card - 1 : ℕ) : ℤ)) = (3 - 1 : ℤ) := by
    rw [hv_card]; norm_num
  simpa only [hcnt, hbase] using ha n hn

/-- Explicit universal refutation of Eq. (16) (`main.tex:606`) under all standing hypotheses
(`1 ≤ k`, `2 ≤ v.length`, `v.toFinset.card < k`), instantiated at `k = 3` and
`v = ([0, 1] : List (Fin 3))` (`d = 2`). -/
theorem not_eq16 :
    ¬ (∀ (k : ℕ) (v : List (Fin k)),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k →
      ∃ a : ℕ → ℕ → ℤ[X], ∀ r n : ℕ, 1 ≤ n →
        ((exactOccPerm v r n).card : ℤ) =
          ∑ i ∈ Finset.range (n + 1), (((v.toFinset.card - 1 : ℕ) : ℤ) ^ i) *
            ∑ m ∈ Finset.Icc 1 n,
              (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * (a i m).eval (n : ℤ)) := by
  intro h
  let v : List (Fin 3) := [0, 1]
  have hv_len : 2 ≤ v.length := by decide
  have hv_card : v.toFinset.card = 2 := by decide
  have hv_map : v = ([0, 1] : List (Fin 2)).map Fin.castSucc := by decide
  obtain ⟨a, ha⟩ := h 3 v (by omega) hv_len (by omega)
  refine eq16_r_independence_counterexample ⟨a, fun r n hn ↦ ?_⟩
  have hcnt : exactOccPerm v r n = exactOccPerm ([0, 1] : List (Fin 2)) r n := by
    ext ω
    simp only [mem_exactOccPerm]
    rw [hv_map, patternOccCount_map_left_of_strictMono
      (Fin.strictMono_castSucc (n := 2)) ([0, 1] : List (Fin 2)) ω.toWord]
  have hbase : (((v.toFinset.card - 1 : ℕ) : ℤ)) = (2 - 1 : ℤ) := by
    rw [hv_card]; norm_num
  simpa only [hcnt, hbase] using ha r n hn

/-- Explicit universal refutation of Theorem 1.1(c) even over `ℚ[X]` (`main.tex:187--188`)
under all standing hypotheses (`1 ≤ k`, `2 ≤ v.length`, `v.toFinset.card < k`), instantiated at
`k = 2` and `v = ([0, 0] : List (Fin 2))` (`d = 1`). -/
theorem not_theorem_1_1_c_rat :
    ¬ (∀ (k : ℕ) (v : List (Fin k)),
      1 ≤ k → 2 ≤ v.length → v.toFinset.card < k →
      ∃ a : ℕ → ℚ[X], ∀ n : ℕ, 1 ≤ n →
        ((exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card : ℚ) =
          ∑ i ∈ Finset.range (n + 1),
            (a i).eval (n : ℚ) * (((v.toFinset.card - 1 : ℕ) : ℚ) ^ i)) := by
  intro h
  let v : List (Fin 2) := [0, 0]
  have hv_len : 2 ≤ v.length := by decide
  have hv_card : v.toFinset.card = 1 := by decide
  have hv_map : v = ([0, 0] : List (Fin 1)).map Fin.castSucc := by decide
  obtain ⟨a, ha⟩ := h 2 v (by omega) hv_len (by omega)
  refine theorem_1_1_c_counterexample_d1 ⟨a, fun n hn ↦ ?_⟩
  have hcnt : exactOccWords v 0 (Finset.univ : Finset (Fin 2)) n =
      exactOccWords ([0, 0] : List (Fin 1)) 0 (Finset.univ : Finset (Fin 2)) n := by
    ext w
    simp only [mem_exactOccWords]
    rw [hv_map, patternOccCount_map_left_of_strictMono
      (Fin.strictMono_castSucc (n := 1)) ([0, 0] : List (Fin 1)) w]
  have hbase : (((v.toFinset.card - 1 : ℕ) : ℚ)) = (1 - 1 : ℚ) := by
    rw [hv_card]; norm_num
  simpa only [hcnt, hbase] using ha n hn

/-- Explicit universal refutation of the Section 3 lower bound
`f_0^v([k]^{n - r * v.length}) ≤ f_r^v([k]^n)` (`main.tex:538--540`) under all standing and
asymptotic hypotheses (`1 ≤ k`, `2 ≤ v.length`, `2 ≤ v.toFinset.card < k`, `1 ≤ r`, and
arbitrarily large `n > max (r * ℓ) (ℓ * k.choose d)`), instantiated at `k = 3`,
`v = (blockPattern 4).map Fin.castSucc` (`ℓ = 8`, `d = 2`), and `r = 4` for `n = max N₀ 32`. -/
theorem not_sec3_avoid_le_exactOcc :
    ¬ (∀ (k : ℕ) (v : List (Fin k)) (r : ℕ),
      1 ≤ k → 2 ≤ v.length → 2 ≤ v.toFinset.card → v.toFinset.card < k → 1 ≤ r →
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → r * v.length ≤ n →
        v.length * k.choose v.toFinset.card < n →
        (exactOccWords v 0 (Finset.univ : Finset (Fin k)) (n - r * v.length)).card ≤
          (exactOccWords v r (Finset.univ : Finset (Fin k)) n).card) := by
  intro h
  let v : List (Fin 3) := (blockPattern 4).map Fin.castSucc
  have hv_len : v.length = 8 := by simp [v]
  have hv_card : v.toFinset.card = 2 := by decide
  obtain ⟨N₀, hN₀⟩ := h 3 v 4 (by omega) (by omega) (by omega) (by omega) (by omega)
  let n : ℕ := max N₀ 32
  have hn_le_N₀ : N₀ ≤ n := le_max_left _ _
  have hn_ge_32 : 32 ≤ n := le_max_right _ _
  have hn_choose : v.length * (3 : ℕ).choose v.toFinset.card < n := by
    rw [hv_len, hv_card, show (3 : ℕ).choose 2 = 3 by decide]
    exact lt_of_lt_of_le (by decide) hn_ge_32
  have hinst := hN₀ n hn_le_N₀ (by rw [hv_len]; exact le_trans (by decide) hn_ge_32) hn_choose
  have heq : ∀ r' n' : ℕ,
      exactOccWords v r' (Finset.univ : Finset (Fin 3)) n' =
        exactOccWords (blockPattern 4) r' (Finset.univ : Finset (Fin 3)) n' := fun r' n' ↦ by
    ext w
    simp only [v, mem_exactOccWords]
    rw [patternOccCount_map_left_of_strictMono
      (Fin.strictMono_castSucc (n := 2)) (blockPattern 4) w]
  rw [heq, heq, card_exactOccWords_blockPattern_four_eq_zero n] at hinst
  have hpos : 0 < (exactOccWords (blockPattern 4) 0
      (Finset.univ : Finset (Fin 3)) (n - 4 * v.length)).card := by
    let w : List (Fin 3) := List.replicate (n - 4 * v.length) 0
    refine Finset.card_pos.mpr ⟨w, mem_exactOccWords.mpr ⟨mem_wordsOn.mpr
      ⟨List.length_replicate, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩⟩
    rw [← avoidsWordPattern_def, avoidsWordPattern_iff_forall]
    intro f hiso
    have h04 : (⟨0, by rw [length_blockPattern]; omega⟩ : Fin (blockPattern 4).length) <
        ⟨4, by rw [length_blockPattern]; omega⟩ := Fin.lt_def.mpr (by simp)
    have hval04 : (blockPattern 4).get ⟨0, by rw [length_blockPattern]; omega⟩ <
        (blockPattern 4).get ⟨4, by rw [length_blockPattern]; omega⟩ := by
      rw [get_blockPattern_of_lt (by simp), get_blockPattern_of_le (by simp)]
      decide
    have hlt := ((isOrderIsomorphic_def _ _).mp hiso _ _).mpr hval04
    have hgetw : ∀ i : Fin w.length, w.get i = (0 : Fin 3) := fun i ↦ by
      rw [List.get_eq_getElem]; exact List.getElem_replicate (i.isLt)
    rw [hgetw, hgetw] at hlt
    exact lt_irrefl _ hlt
  omega

/-- Standing-hypothesis non-vacuity witness (`main.tex:162--189`, `535`): there exist `k : ℕ`,
`v : List (Fin k)`, and `r s n : ℕ` simultaneously satisfying all standing and local hypotheses of
the paper (`1 ≤ k`, `2 ≤ v.length`, `2 ≤ v.toFinset.card < k`, `1 ≤ r`,
`v.length * k.choose v.toFinset.card < n`, `v.length + r - 1 ≤ s ≤ min n (r * v.length)`), with
nonempty avoiding and `r`-occurrence word sets. -/
theorem standing_hypotheses_nonempty :
    ∃ (k : ℕ) (v : List (Fin k)) (r s n : ℕ),
      1 ≤ k ∧ 2 ≤ v.length ∧ 2 ≤ v.toFinset.card ∧ v.toFinset.card < k ∧
      1 ≤ r ∧ v.length * k.choose v.toFinset.card < n ∧
      v.length + r - 1 ≤ s ∧ s ≤ r * v.length ∧ s ≤ n ∧
      0 < (exactOccWords v 0 (Finset.univ : Finset (Fin k)) n).card ∧
      0 < (exactOccWords v r (Finset.univ : Finset (Fin k)) n).card := by
  refine ⟨3, ([0, 1] : List (Fin 3)), 1, 2, 7,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · refine Finset.card_pos.mpr ⟨([0, 0, 0, 0, 0, 0, 0] : List (Fin 3)), ?_⟩
    rw [mem_exactOccWords, mem_wordsOn, ← avoidsWordPattern_def, avoidsWordPattern_iff_forall]
    refine ⟨⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, fun f hiso ↦ ?_⟩
    have hlt := ((isOrderIsomorphic_def _ _).mp hiso 0 1).mpr (by decide)
    have hget : ∀ j : Fin ([0, 0, 0, 0, 0, 0, 0] : List (Fin 3)).length,
        ([0, 0, 0, 0, 0, 0, 0] : List (Fin 3)).get j = 0 := fun j ↦ by fin_cases j <;> rfl
    rw [hget (f 0), hget (f 1)] at hlt
    exact lt_irrefl _ hlt
  · let w₁ : List (Fin 3) := [0, 1, 0, 0, 0, 0, 0]
    refine Finset.card_pos.mpr ⟨w₁, ?_⟩
    rw [mem_exactOccWords, mem_wordsOn]
    refine ⟨⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
    rw [patternOccCount_eq_card_fintype, Fintype.card_eq_one_iff]
    let f₀ : PatternOccEmbedding ([0, 1] : List (Fin 3)) w₁ :=
      { toOrderEmbedding := OrderEmbedding.ofStrictMono (fun i : Fin 2 ↦ if i = 0 then 0 else 1)
          fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
        orderIso_values := fun i j ↦ by fin_cases i <;> fin_cases j <;> decide }
    have hget1 : ∀ k : Fin w₁.length, w₁.get k = if k = 1 then 1 else 0 :=
      fun k ↦ by fin_cases k <;> rfl
    refine ⟨f₀, fun g ↦ PatternOccEmbedding.ext fun i ↦ ?_⟩
    have hlt : w₁.get (g 0) < w₁.get (g 1) := (g.get_apply_lt_iff 0 1).mpr (by decide)
    rw [hget1 (g 0), hget1 (g 1)] at hlt
    have hg1 : g 1 = 1 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hlt
      split_ifs at hlt <;> exact absurd hlt (by decide)
    have hg0 : g 0 = 0 := by
      have h01 : (g 0).val < (g 1).val := Fin.lt_def.mp (g.strictMono (by decide))
      have hv1 : (g 1).val = 1 := congrArg Fin.val hg1
      exact Fin.ext (Nat.lt_one_iff.mp (h01.trans_eq hv1))
    fin_cases i
    · exact hg0
    · exact hg1

end UniversalStatementRefutations

end Papers.arxiv_2102_00443
