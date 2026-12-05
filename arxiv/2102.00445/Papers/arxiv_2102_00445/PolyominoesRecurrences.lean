module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mansour Toufik, Reza Rastegar, Armend
   Shabani, "On column-convex and convex Carlitz polyominoes", arXiv:2102.00445,
   https://arxiv.org/abs/2102.00445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00445.PolyominoesSeries

/-!
# First-Column Decomposition Recurrences and Diagonal Generating Series Bridges

First-column decomposition recurrences (`F_a_rec`, `G_bt_a_rec`, `G_t_a_rec`, `G_a_rec`),
symmetry `G_b_a_eq_swap_pq`, diagonal `Combinatorics.ogf` specializations, and `DualNumber`
total-level-moment extractions for `arXiv:2102.00445v1`, proved in Lean with standard Lean
axioms.
-/

@[expose] public section

namespace Papers.arxiv_2102_00445

open Combinatorics.Grid
open scoped PowerSeries
private lemma sum_Icc_split_at {M : Type*} [AddCommMonoid M] {l m r : ℤ}
    (hlm : l ≤ m) (hmr : m ≤ r) (f : ℤ → M) :
    ∑ x ∈ Finset.Icc l r, f x =
      (∑ x ∈ Finset.Icc l (m - 1), f x) + f m + (∑ x ∈ Finset.Icc (m + 1) r, f x) := by
  have hu : Finset.Icc l r = (Finset.Icc l (m - 1) ∪ {m}) ∪ Finset.Icc (m + 1) r := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
  rw [hu, Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
  · simp only [Finset.disjoint_singleton_right, Finset.mem_Icc]; omega
  · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hx₁ hx₂; omega

private lemma glueTerm_zero_lt {a s : ℕ} (hsa : s < a) :
    glueTerm a s 0 = pSer * xSer * ySer ^ (a - s) := by
  have h1 : (0 : ℤ) + (s : ℤ) ≠ (a : ℤ) := by omega
  have h2 : ((a : ℤ) - (min (a : ℤ) ((0 : ℤ) + s) - max 0 0)).toNat = a - s := by omega
  rw [glueTerm_def]; simp only [↓reduceIte, h1, h2, mul_one]

private lemma glueTerm_eq_top_lt {a s : ℕ} (_hs : 1 ≤ s) (hsa : s < a) :
    glueTerm a s ((a : ℤ) - s) = qSer * xSer * ySer ^ (a - s) := by
  have h1 : (a : ℤ) - s ≠ 0 := by omega
  have h2 : (a : ℤ) - s + s = (a : ℤ) := by omega
  rw [glueTerm_def]; simp only [h1, h2, ↓reduceIte, one_mul]
  rw [show ((a : ℤ) - (min (a : ℤ) a - max 0 ((a : ℤ) - s))).toNat = a - s by omega]

private lemma glueTerm_zero_eq (a : ℕ) : glueTerm a a 0 = pSer * qSer * xSer := by
  rw [glueTerm_def]; simp

private lemma sum_glueTerm_strict_interior {a s : ℕ} (_hs : 1 ≤ s) (hsa : s < a) :
    ∑ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1), glueTerm a s b₂ =
      ((a - 1 - s : ℕ) : BivSeries) * xSer * ySer ^ (a - s) := by
  have hconst : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1),
      glueTerm a s b₂ = xSer * ySer ^ (a - s) := by
    intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
    have h1 : b₂ ≠ 0 := by omega
    have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
    have h3 : ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat = a - s := by omega
    rw [glueTerm_def]; simp [h1, h2, h3]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Icc]
  have hcard : ((a : ℤ) - s - 1 + 1 - 1).toNat = a - 1 - s := by omega
  rw [hcard, nsmul_eq_mul, mul_assoc]

private lemma sum_glueTerm_neg_le {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) (hsa : s ≤ a) :
    ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1), glueTerm a s b₂ =
      if 2 ≤ s then xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) else 0 := by
  split_ifs with hs2
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b₂ _ ↦ ((a : ℤ) - (b₂ + s)).toNat) ?_ ?_ ?_ ?_
    · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂ ⊢; omega
    · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      refine ⟨(a : ℤ) - s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
      have h1 : b₂ ≠ 0 := by omega
      have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
      have h3 : min (a : ℤ) (b₂ + s) - max 0 b₂ = b₂ + s := by omega
      rw [glueTerm_def]; simp [h1, h2, h3]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_glueTerm_pos_le {a s : ℕ} (ha : 1 ≤ a) (hs : 1 ≤ s) (hsa : s ≤ a) :
    ∑ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) ((a : ℤ) - 1), glueTerm a s b₂ =
      if 2 ≤ s then xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) else 0 := by
  split_ifs with hs2
  · rw [Finset.mul_sum]
    refine Finset.sum_bij (fun b₂ _ ↦ b₂.toNat) ?_ ?_ ?_ ?_
    · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂ ⊢; omega
    · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
    · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
      have h1 : b₂ ≠ 0 := by omega
      have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
      have h3 : ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat = b₂.toNat := by omega
      rw [glueTerm_def]; simp [h1, h2, h3]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_glueTerm_neg_gt {a s : ℕ} (ha : 1 ≤ a) (hsa : a + 1 ≤ s) :
    ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - s - 1), glueTerm a s b₂ =
      xSer * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun b₂ _ ↦ ((a : ℤ) - (b₂ + s)).toNat) ?_ ?_ ?_ ?_
  · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂ ⊢; omega
  · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    refine ⟨(a : ℤ) - s - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
    have h1 : b₂ ≠ 0 := by omega
    have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
    have h3 : min (a : ℤ) (b₂ + s) - max 0 b₂ = b₂ + s := by omega
    rw [glueTerm_def]; simp [h1, h2, h3]

private lemma sum_glueTerm_pos_gt {a s : ℕ} (ha : 1 ≤ a) (hsa : a + 1 ≤ s) :
    ∑ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - 1), glueTerm a s b₂ =
      xSer * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun b₂ _ ↦ b₂.toNat) ?_ ?_ ?_ ?_
  · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂ ⊢; omega
  · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_Icc] at hb₁ hb₂; omega
  · intro j hj; rw [Finset.mem_Icc] at hj
    exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
  · intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
    have h1 : b₂ ≠ 0 := by omega
    have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
    have h3 : ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat = b₂.toNat := by omega
    rw [glueTerm_def]; simp [h1, h2, h3]

private lemma sum_glueTerm_cover {a s : ℕ} (_ha : 1 ≤ a) (hsa : a + 1 ≤ s) :
    glueTerm a s ((a : ℤ) - s) = qSer * xSer ∧
      glueTerm a s 0 = pSer * xSer ∧
      ∑ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) (-1), glueTerm a s b₂ =
        ((s - 1 - a : ℕ) : BivSeries) * xSer := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (a : ℤ) - s ≠ 0 := by omega
    have h2 : (a : ℤ) - s + s = (a : ℤ) := by omega
    rw [glueTerm_def]; simp only [h1, h2, ↓reduceIte, one_mul]
    rw [show ((a : ℤ) - (min (a : ℤ) a - max 0 ((a : ℤ) - s))).toNat = 0 by omega,
      pow_zero, mul_one]
  · have h2 : (0 : ℤ) + s ≠ (a : ℤ) := by omega
    have h3 : ((a : ℤ) - (min (a : ℤ) ((0 : ℤ) + s) - max 0 0)).toNat = 0 := by omega
    rw [glueTerm_def]; simp only [↓reduceIte, h2, mul_one]; rw [h3, pow_zero, mul_one]
  · have hconst : ∀ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) (-1), glueTerm a s b₂ = xSer := by
      intro b₂ hb₂; rw [Finset.mem_Icc] at hb₂
      have h1 : b₂ ≠ 0 := by omega
      have h2 : b₂ + (s : ℤ) ≠ (a : ℤ) := by omega
      have h3 : ((a : ℤ) - (min (a : ℤ) (b₂ + s) - max 0 b₂)).toNat = 0 := by omega
      rw [glueTerm_def]; simp [h1, h2, h3]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Icc]
    have hcard : (-1 + 1 - ((a : ℤ) - s + 1)).toNat = s - 1 - a := by omega
    rw [hcard, nsmul_eq_mul]

private lemma bivCoeff_sum_Icc_of_graded {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (U : ℕ → BivSeries)
    {u v : ℕ} (hu1 : 1 ≤ u) (m k : ℕ) :
    bivCoeff m k (∑ s ∈ Finset.Icc u v, U s * H s) =
      ∑ s ∈ Finset.Icc 1 k, if u ≤ s ∧ s ≤ v then bivCoeff m k (U s * H s) else 0 := by
  rw [bivCoeff_sum, ← Finset.sum_filter]
  have hsub : (Finset.Icc 1 k).filter (fun s ↦ u ≤ s ∧ s ≤ v) ⊆ Finset.Icc u v := by
    intro s hs; simp only [Finset.mem_filter, Finset.mem_Icc] at hs ⊢; omega
  exact (Finset.sum_subset hsub fun s hs hns ↦ by
    simp only [Finset.mem_Icc, Finset.mem_filter] at hs hns
    exact bivCoeff_mul_eq_zero_of_gt hH (U s) (by omega)).symm

private lemma bivCoeff_sumFrom_of_graded {H : ℕ → BivSeries}
    (hH : ∀ s m j, j < s → bivCoeff m j (H s) = 0) (U : BivSeries)
    {a₀ : ℕ} (ha₀ : 1 ≤ a₀) (m k : ℕ) :
    bivCoeff m k (U * sumFrom H a₀) =
      ∑ s ∈ Finset.Icc 1 k, if a₀ ≤ s then bivCoeff m k (U * H s) else 0 := by
  rw [bivCoeff_mul_sumFrom hH U a₀ m k, Nat.max_eq_right ha₀, ← Finset.sum_filter]
  congr 1; ext s; simp only [Finset.mem_Icc, Finset.mem_filter]; omega

private lemma if_t {α : Type*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h' ↦ absurd h h'

private lemma if_f {α : Type*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- First-column decomposition recurrence for $F_a(x, y; p, q)$ over $\mathcal{CCP}_a$. -/
theorem F_a_rec {a : ℕ} (ha : 1 ≤ a) :
    F_a a = xSer * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + pSer + qSer) * xSer * ySer ^ (a - s) * F_a s +
      pSer * qSer * xSer * F_a a +
      2 * ∑ s ∈ Finset.Icc 2 a,
        xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * F_a s +
      xSer * (2 * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) + pSer + qSer) *
        sumFrom F_a (a + 1) +
      xSer * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * F_a s) (a + 2) := by
  have hdec := chainGenSeries_decomp ha (fun _ ↦ True) (fun _ _ _ ↦ True) trivial
    (fun _ _ _ _ _ ↦ Iff.rfl)
  simp only [← F_a_eq_chainGenSeries] at hdec
  have hH : ∀ s m j, j < s → bivCoeff m j (F_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHs : ∀ s m j, j < s → bivCoeff m j (((s - 1 - a : ℕ) : BivSeries) * F_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_mul_eq_zero_of_gt hH _ hjs
  conv_lhs => rw [hdec]
  refine bivSeries_ext fun m k ↦ ?_
  have hsingle_a : bivCoeff m k (pSer * qSer * xSer * F_a a) =
      bivCoeff m k (∑ s ∈ Finset.Icc a a, (pSer * qSer * xSer) * F_a s) := by simp
  have h2sum : 2 * ∑ s ∈ Finset.Icc 2 a,
      xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * F_a s =
      ∑ s ∈ Finset.Icc 2 a,
        (2 * (xSer * ∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j)) * F_a s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h2sum]
  simp only [bivCoeff_add,
    bivCoeff_sum_Icc_of_graded hH _ le_rfl,
    bivCoeff_sum_Icc_of_graded hH _ (by omega : 1 ≤ 2),
    bivCoeff_sumFrom_of_graded hH _ (by omega : 1 ≤ a + 1),
    bivCoeff_sumFrom_of_graded hHs _ (by omega : 1 ≤ a + 2)]
  rw [hsingle_a, bivCoeff_sum_Icc_of_graded hH _ ha]
  have hmk : bivCoeff m k (PowerSeries.mk fun m' ↦ PowerSeries.mk fun k' ↦
      ∑ s ∈ Finset.Icc 1 k', ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m' k' (glueTerm a s b₂ * F_a s)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ * F_a s) := bivCoeff_mk _ m k
  rw [hmk, add_assoc (bivCoeff m k (xSer * ySer ^ a)), add_assoc, add_assoc, add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  simp only [← bivCoeff_sum, ← Finset.sum_mul]
  rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
  simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
  rcases lt_trichotomy s a with hsa | rfl | has
  · rw [sum_Icc_split_at (l := 1) (m := (a : ℤ) - s) (by omega) (by omega),
      sum_glueTerm_neg_le ha hs1 hsa.le, glueTerm_zero_lt hsa,
      sum_glueTerm_strict_interior hs1 hsa, glueTerm_eq_top_lt hs1 hsa,
      sum_glueTerm_pos_le ha hs1 hsa.le]
    simp only [if_t (p := 1 ≤ s ∧ s ≤ a - 1) ⟨hs1, by omega⟩,
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := a + 1 ≤ s) (by omega),
      if_f (p := a + 2 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ a) ⟨hs2, hsa.le⟩, add_zero, ← bivCoeff_add]
      congr 1; ring
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ a) (by omega), zero_add, add_zero]
      congr 1; ring
  · rw [sum_glueTerm_neg_le ha hs1 le_rfl, glueTerm_zero_eq]
    have hp1 := sum_glueTerm_pos_le ha hs1 le_rfl
    rw [show (s : ℤ) - s + 1 = 1 by omega] at hp1
    rw [hp1]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ s - 1) (by omega),
      if_t (p := s ≤ s ∧ s ≤ s) ⟨le_rfl, le_rfl⟩,
      if_f (p := s + 1 ≤ s) (by omega),
      if_f (p := s + 2 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ s) ⟨hs2, le_rfl⟩, zero_add, add_zero,
        ← bivCoeff_add]
      congr 1; ring
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ s) (by omega), zero_add, add_zero]
  · have hsa1 : a + 1 ≤ s := by omega
    rw [sum_Icc_split_at (r := -1) (m := (a : ℤ) - s) (by omega) (by omega),
      sum_glueTerm_neg_gt ha hsa1, (sum_glueTerm_cover ha hsa1).1,
      (sum_glueTerm_cover ha hsa1).2.1, (sum_glueTerm_cover ha hsa1).2.2,
      sum_glueTerm_pos_gt ha hsa1]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ a - 1) (by omega),
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := 2 ≤ s ∧ s ≤ a) (by omega),
      if_t (p := a + 1 ≤ s) hsa1]
    by_cases hs2 : a + 2 ≤ s
    · simp only [if_t (p := a + 2 ≤ s) hs2, zero_add, ← bivCoeff_add]
      congr 1; ring
    · have hse : s = a + 1 := by omega
      subst hse
      simp only [if_f (p := a + 2 ≤ a + 1) (by omega), zero_add, add_zero,
        Nat.add_sub_cancel_right, tsub_self, Nat.cast_zero, zero_mul]
      congr 1; ring

private lemma head_snd_eq_firstColHeight {C : ColChain} {s : ℕ}
    (hfch : firstColHeight (chainCells C.cols) = s) :
    (C.cols.head C.ne_nil).2 = s := by
  have hfh := firstColHeight_chainCells C; rw [hfch] at hfh
  have hpos : 0 < C.cols.length := List.length_pos_iff.mpr C.ne_nil
  have hlt := C.valid_intervals _ (List.getElem_mem hpos)
  rw [List.getElem_zero hpos, C.head_fst] at hlt; omega

/-- First-column decomposition recurrence for $G_a^{bt}(x, y; p, q)$ over $\mathcal{CP}_a^{bt}$. -/
theorem G_bt_a_rec {a : ℕ} (ha : 1 ≤ a) :
    G_bt_a a = xSer * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        (((a - 1 - s : ℕ) : BivSeries) + pSer + qSer) * xSer * ySer ^ (a - s) * G_bt_a s +
      pSer * qSer * xSer * G_bt_a a := by
  let Qbt : ColChain → Prop := fun C ↦
    C.IsUnimodal ∧ IsBotMonotone (chainCells C.cols) ∧ IsTopMonotone (chainCells C.cols)
  have hsingle : Qbt (singleColChain a ha) :=
    ⟨⟨fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp,
      fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp⟩,
      (isBotMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl,
      (isTopMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  have hdec := chainGenSeries_decomp ha Qbt
    (fun s b₂ C' ↦ 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a ∧ Qbt C') hsingle
    (fun s b₂ C' hov hfch ↦ by
      have hh2 := head_snd_eq_firstColHeight hfch
      dsimp only [Qbt]
      rw [isUnimodal_prependChain_iff, isBotMonotone_prependChain_iff,
        isTopMonotone_prependChain_iff, hh2]
      constructor
      · rintro ⟨⟨hu, _, _⟩, ⟨hb0, hbm⟩, ⟨hua, htm⟩⟩
        exact ⟨hb0, hua, hu, hbm, htm⟩
      · rintro ⟨hb0, hua, hu, hbm, htm⟩
        exact ⟨⟨hu, fun _ ↦ (isBotMonotone_chainCells C').mp hbm,
          fun _ ↦ (isTopMonotone_chainCells C').mp htm⟩, ⟨hb0, hbm⟩, ⟨hua, htm⟩⟩)
  rw [← G_bt_a_eq_chainGenSeries] at hdec
  have htail : ∀ (s : ℕ) (b₂ : ℤ),
      chainGenSeries (fun C' ↦ 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a ∧ Qbt C') s =
        if 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a then G_bt_a s else 0 := by
    intro s b₂; split_ifs with h
    · rw [G_bt_a_eq_chainGenSeries]; congr 1; ext C'; simp [Qbt, h]
    · refine bivSeries_ext fun m k ↦ ?_
      rw [chainGenSeries_def, bivCoeff_genSeriesOf, bivCoeff_zero]
      exact Finset.sum_eq_zero fun ν hν ↦
        False.elim (h (let hh := ((Set.Finite.mem_toFinset _).mp hν).1.1; ⟨hh.1, hh.2.1⟩))
  have hH : ∀ s m j, j < s → bivCoeff m j (G_bt_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  refine bivSeries_ext fun m k ↦ ?_
  have hsingle_a : bivCoeff m k (pSer * qSer * xSer * G_bt_a a) =
      bivCoeff m k (∑ s ∈ Finset.Icc a a, (pSer * qSer * xSer) * G_bt_a s) := by simp
  conv_lhs => rw [hdec]
  have hmk : bivCoeff m k (PowerSeries.mk fun m' ↦ PowerSeries.mk fun k' ↦
      ∑ s ∈ Finset.Icc 1 k', ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m' k' (glueTerm a s b₂ *
          chainGenSeries (fun C' ↦ 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a ∧ Qbt C') s)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ *
          chainGenSeries (fun C' ↦ 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a ∧ Qbt C') s) :=
    bivCoeff_mk _ m k
  rw [bivCoeff_add, hmk, bivCoeff_add, bivCoeff_add, hsingle_a,
    bivCoeff_sum_Icc_of_graded hH _ le_rfl,
    bivCoeff_sum_Icc_of_graded hH _ ha, add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  simp only [htail, mul_ite, mul_zero]
  have hsum_eq : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
      bivCoeff m k (if 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a then glueTerm a s b₂ * G_bt_a s else 0)) =
      bivCoeff m k ((∑ b₂ ∈ Finset.Icc (0 : ℤ) ((a : ℤ) - s), glueTerm a s b₂) * G_bt_a s) := by
    rw [Finset.sum_mul, bivCoeff_sum]
    have h1 : ∀ b₂, bivCoeff m k (if 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a then glueTerm a s b₂ * G_bt_a s
        else 0) = if 0 ≤ b₂ ∧ b₂ + (s : ℤ) ≤ a then bivCoeff m k (glueTerm a s b₂ * G_bt_a s)
        else 0 := fun b₂ ↦ by split_ifs with hcond <;> [rfl; exact bivCoeff_zero m k]
    simp only [h1, ← Finset.sum_filter]
    congr 1; ext b₂; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hsum_eq]
  rcases lt_trichotomy s a with hsa | rfl | has
  · rw [sum_Icc_split_at (l := 0) (m := 0) le_rfl (by omega),
      show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num,
      Finset.Icc_eq_empty_of_lt (by omega : (-1 : ℤ) < 0), Finset.sum_empty, zero_add,
      sum_Icc_split_at (l := 1) (m := (a : ℤ) - s) (by omega) le_rfl,
      Finset.Icc_eq_empty_of_lt (by omega : (a : ℤ) - s < (a : ℤ) - s + 1), Finset.sum_empty,
      add_zero, glueTerm_zero_lt hsa, sum_glueTerm_strict_interior hs1 hsa,
      glueTerm_eq_top_lt hs1 hsa]
    rw [if_t (p := 1 ≤ s ∧ s ≤ a - 1) ⟨hs1, by omega⟩,
      if_f (p := a ≤ s ∧ s ≤ a) (by omega), add_zero]
    congr 1; ring
  · simp only [sub_self, Finset.Icc_self, Finset.sum_singleton, glueTerm_zero_eq]
    rw [if_f (p := 1 ≤ s ∧ s ≤ s - 1) (by omega),
      if_t (p := s ≤ s ∧ s ≤ s) ⟨le_rfl, le_rfl⟩, zero_add]
  · rw [Finset.Icc_eq_empty_of_lt (by omega : (a : ℤ) - s < 0), Finset.sum_empty, zero_mul,
      bivCoeff_zero]
    rw [if_f (p := 1 ≤ s ∧ s ≤ a - 1) (by omega),
      if_f (p := a ≤ s ∧ s ≤ a) (by omega), add_zero]

/-- First-column decomposition recurrence for $G_a^t(x, y; p, q)$ over $\mathcal{CP}_a^t$. -/
theorem G_t_a_rec {a : ℕ} (ha : 1 ≤ a) :
    G_t_a a = xSer * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * xSer * ySer ^ (a - s) * G_bt_a s +
      qSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_bt_a s +
      pSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_t_a s +
      pSer * qSer * xSer * G_t_a a +
      ∑ s ∈ Finset.Icc 2 a,
        xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * G_t_a s +
      xSer * ((∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) + qSer) * sumFrom G_t_a (a + 1) := by
  let Qt : ColChain → Prop := fun C ↦ C.IsUnimodal ∧ IsTopMonotone (chainCells C.cols)
  let Qbt : ColChain → Prop := fun C ↦
    C.IsUnimodal ∧ IsBotMonotone (chainCells C.cols) ∧ IsTopMonotone (chainCells C.cols)
  have hsingle : Qt (singleColChain a ha) :=
    ⟨⟨fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp,
      fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp⟩,
      (isTopMonotone_chainCells _).mpr fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  have hdec := chainGenSeries_decomp ha Qt
    (fun s b₂ C' ↦ b₂ + (s : ℤ) ≤ a ∧ ((0 < b₂ ∧ Qbt C') ∨ (b₂ ≤ 0 ∧ Qt C'))) hsingle
    (fun s b₂ C' hov hfch ↦ by
      have hh2 := head_snd_eq_firstColHeight hfch
      dsimp only [Qt, Qbt]
      rw [isUnimodal_prependChain_iff, isTopMonotone_prependChain_iff, hh2,
        ← isBotMonotone_chainCells, ← isTopMonotone_chainCells]
      by_cases hb : 0 < b₂
      · have hnb : ¬ b₂ ≤ 0 := by omega
        simp only [hb, hnb, true_imp_iff, true_and, false_and, or_false]
        exact ⟨fun ⟨⟨hu, hbm, _⟩, hua, htm⟩ ↦ ⟨hua, hu, hbm, htm⟩,
          fun ⟨hua, hu, hbm, htm⟩ ↦ ⟨⟨hu, hbm, fun _ ↦ htm⟩, hua, htm⟩⟩
      · have hle : b₂ ≤ 0 := by omega
        simp only [hb, hle, false_imp_iff, false_and, true_and, false_or]
        exact ⟨fun ⟨⟨hu, _⟩, hua, htm⟩ ↦ ⟨hua, hu, htm⟩,
          fun ⟨hua, hu, htm⟩ ↦ ⟨⟨hu, fun _ ↦ htm⟩, hua, htm⟩⟩)
  rw [← G_t_a_eq_chainGenSeries] at hdec
  have htail : ∀ (s : ℕ) (b₂ : ℤ),
      chainGenSeries (fun C' ↦ b₂ + (s : ℤ) ≤ a ∧ ((0 < b₂ ∧ Qbt C') ∨ (b₂ ≤ 0 ∧ Qt C'))) s =
        if b₂ + (s : ℤ) ≤ a then (if 0 < b₂ then G_bt_a s else G_t_a s) else 0 := by
    intro s b₂; split_ifs with h1 h2
    · rw [G_bt_a_eq_chainGenSeries]; congr 1; ext C'
      have hnb : ¬ b₂ ≤ 0 := by omega
      simp [Qbt, h1, h2, hnb]
    · rw [G_t_a_eq_chainGenSeries]; congr 1; ext C'
      have hle : b₂ ≤ 0 := by omega
      simp [Qt, h1, h2, hle]
    · refine bivSeries_ext fun m k ↦ ?_
      rw [chainGenSeries_def, bivCoeff_genSeriesOf, bivCoeff_zero]
      exact Finset.sum_eq_zero fun ν hν ↦
        False.elim (h1 ((Set.Finite.mem_toFinset _).mp hν).1.1.1)
  have hHbt : ∀ s m j, j < s → bivCoeff m j (G_bt_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHt : ∀ s m j, j < s → bivCoeff m j (G_t_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  refine bivSeries_ext fun m k ↦ ?_
  have hq_in : qSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_bt_a s =
      ∑ s ∈ Finset.Icc 1 (a - 1), (qSer * xSer * ySer ^ (a - s)) * G_bt_a s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp_in : pSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_t_a s =
      ∑ s ∈ Finset.Icc 1 (a - 1), (pSer * xSer * ySer ^ (a - s)) * G_t_a s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsingle_a : bivCoeff m k (pSer * qSer * xSer * G_t_a a) =
      bivCoeff m k (∑ s ∈ Finset.Icc a a, (pSer * qSer * xSer) * G_t_a s) := by simp
  conv_lhs => rw [hdec]
  rw [hq_in, hp_in]
  simp only [bivCoeff_add]
  have hmk : bivCoeff m k (PowerSeries.mk fun m' ↦ PowerSeries.mk fun k' ↦
      ∑ s ∈ Finset.Icc 1 k', ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m' k' (glueTerm a s b₂ * chainGenSeries
          (fun C' ↦ b₂ + (s : ℤ) ≤ a ∧ ((0 < b₂ ∧ Qbt C') ∨ (b₂ ≤ 0 ∧ Qt C'))) s)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ * chainGenSeries
          (fun C' ↦ b₂ + (s : ℤ) ≤ a ∧ ((0 < b₂ ∧ Qbt C') ∨ (b₂ ≤ 0 ∧ Qt C'))) s) :=
    bivCoeff_mk _ m k
  rw [hmk, hsingle_a,
    bivCoeff_sum_Icc_of_graded hHbt _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHbt _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHt _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHt _ ha,
    bivCoeff_sum_Icc_of_graded hHt _ (by omega : 1 ≤ 2),
    bivCoeff_sumFrom_of_graded hHt _ (by omega : 1 ≤ a + 1),
    add_assoc (bivCoeff m k (xSer * ySer ^ a)), add_assoc, add_assoc, add_assoc, add_assoc,
    add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  simp only [htail]
  rcases lt_trichotomy s a with hsa | rfl | has
  · have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ *
          if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0)) =
        bivCoeff m k (((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1), glueTerm a s b₂) +
          glueTerm a s 0) * G_t_a s +
          ((∑ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1), glueTerm a s b₂) +
            glueTerm a s ((a : ℤ) - s)) * G_bt_a s) := by
      rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
      simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
      conv_lhs =>
        arg 2
        rw [sum_Icc_split_at (l := 1) (m := (a : ℤ) - s) (by omega) (by omega)]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1),
          bivCoeff m k (glueTerm a s b₂ *
            if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0) =
          bivCoeff m k (glueTerm a s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show b₂ + (s : ℤ) ≤ a by omega, show ¬ 0 < b₂ by omega]
      have h2 : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0) =
          bivCoeff m k (glueTerm a s b₂ * G_bt_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show b₂ + (s : ℤ) ≤ a by omega, show 0 < b₂ by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) ((a : ℤ) - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0) = 0 :=
        fun b₂ hb₂ ↦ by
          rw [Finset.mem_Icc] at hb₂
          rw [if_f (p := b₂ + (s : ℤ) ≤ a) (by omega), mul_zero, bivCoeff_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_eq_zero h3, add_zero]
      simp only [show (0 : ℤ) + s ≤ a by omega, lt_irrefl, ite_false, ite_true,
        show (a : ℤ) - s + s ≤ a by omega, show (0 : ℤ) < (a : ℤ) - s by omega]
      simp only [bivCoeff_add, bivCoeff_sum, add_mul, Finset.sum_mul, add_assoc]
    rw [hsplit, sum_glueTerm_neg_le ha hs1 hsa.le, glueTerm_zero_lt hsa,
      sum_glueTerm_strict_interior hs1 hsa, glueTerm_eq_top_lt hs1 hsa]
    simp only [if_t (p := 1 ≤ s ∧ s ≤ a - 1) ⟨hs1, by omega⟩,
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := a + 1 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ a) ⟨hs2, hsa.le⟩, zero_add, add_zero]
      rw [← bivCoeff_add, ← bivCoeff_add, ← bivCoeff_add]
      exact congrArg (bivCoeff m k) (by ring)
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ a) (by omega), zero_add, add_zero]
      rw [← bivCoeff_add, ← bivCoeff_add]
      exact congrArg (bivCoeff m k) (by ring)
  · have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((s : ℤ) - 1),
        bivCoeff m k (glueTerm s s b₂ *
          if b₂ + (s : ℤ) ≤ s then if 0 < b₂ then G_bt_a s else G_t_a s else 0)) =
        bivCoeff m k (((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1), glueTerm s s b₂) +
          glueTerm s s 0) * G_t_a s) := by
      rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
      simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1),
          bivCoeff m k (glueTerm s s b₂ *
            if b₂ + (s : ℤ) ≤ s then if 0 < b₂ then G_bt_a s else G_t_a s else 0) =
          bivCoeff m k (glueTerm s s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show b₂ + (s : ℤ) ≤ s by omega, show ¬ 0 < b₂ by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((s : ℤ) - 1),
          bivCoeff m k (glueTerm s s b₂ *
            if b₂ + (s : ℤ) ≤ s then if 0 < b₂ then G_bt_a s else G_t_a s else 0) = 0 :=
        fun b₂ hb₂ ↦ by
          rw [Finset.mem_Icc] at hb₂
          rw [if_f (p := b₂ + (s : ℤ) ≤ s) (by omega), mul_zero, bivCoeff_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h3, add_zero]
      simp only [zero_add, le_refl, lt_self_iff_false, ↓reduceIte,
        bivCoeff_add, bivCoeff_sum, add_mul, Finset.sum_mul]
    rw [hsplit, sum_glueTerm_neg_le ha hs1 le_rfl, glueTerm_zero_eq]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ s - 1) (by omega),
      if_t (p := s ≤ s ∧ s ≤ s) ⟨le_rfl, le_rfl⟩,
      if_f (p := s + 1 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ s) ⟨hs2, le_rfl⟩, zero_add, add_zero,
        ← bivCoeff_add]
      congr 1; ring
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ s) (by omega), zero_add, add_zero]
  · have hsa1 : a + 1 ≤ s := by omega
    have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ *
          if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0)) =
        bivCoeff m k (((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - s - 1), glueTerm a s b₂) +
          glueTerm a s ((a : ℤ) - s)) * G_t_a s) := by
      rw [sum_Icc_split_at (m := (a : ℤ) - s) (by omega) (by omega)]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - s - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0) =
          bivCoeff m k (glueTerm a s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show b₂ + (s : ℤ) ≤ a by omega, show ¬ 0 < b₂ by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) ((a : ℤ) - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if b₂ + (s : ℤ) ≤ a then if 0 < b₂ then G_bt_a s else G_t_a s else 0) = 0 :=
        fun b₂ hb₂ ↦ by
          rw [Finset.mem_Icc] at hb₂
          rw [if_f (p := b₂ + (s : ℤ) ≤ a) (by omega), mul_zero, bivCoeff_zero]
      rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h3, add_zero]
      simp only [show (a : ℤ) - s + s ≤ a by omega, show ¬ (0 : ℤ) < (a : ℤ) - s by omega,
        ite_false, ite_true, bivCoeff_add, bivCoeff_sum, add_mul, Finset.sum_mul]
    rw [hsplit, sum_glueTerm_neg_gt ha hsa1, (sum_glueTerm_cover ha hsa1).1]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ a - 1) (by omega),
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := 2 ≤ s ∧ s ≤ a) (by omega),
      if_t (p := a + 1 ≤ s) hsa1, zero_add]
    congr 1; ring

/-- Symmetry identity $G_a^b(x, y; p, q) = G_a^t(x, y; q, p)$ induced by `cpTopEquivBot`. -/
theorem G_b_a_eq_swap_pq (a : ℕ) :
    G_b_a a = PowerSeries.map (PowerSeries.map swapPQ.toRingHom) (G_t_a a) := by
  refine bivSeries_ext fun m k ↦ ?_
  rw [G_b_a_def, bivCoeff_genSeriesOf, bivCoeff_def, PowerSeries.coeff_map, PowerSeries.coeff_map,
    ← bivCoeff_def, G_t_a_def, bivCoeff_genSeriesOf, map_sum]
  symm
  refine Finset.sum_bij (fun ν _ ↦ cpTopEquivBot ν) ?_
    (fun _ _ _ _ h ↦ cpTopEquivBot.injective h) ?_ ?_
  · intro ν hν
    obtain ⟨hfch, hcc, hhh⟩ := (Set.Finite.mem_toFinset _).mp hν
    refine (Set.Finite.mem_toFinset _).mpr ⟨?_, ?_, ?_⟩
    · rw [firstColHeight_cpTopEquivBot]; exact hfch
    · change colCount (cpTopEquivBot ν).1 = m
      rw [colCount_cpTopEquivBot]; exact hcc
    · change horizHalfPerim (cpTopEquivBot ν).1 = k
      rw [horizHalfPerim_cpTopEquivBot]; exact hhh
  · intro ν hν
    obtain ⟨hfch, hcc, hhh⟩ := (Set.Finite.mem_toFinset _).mp hν
    refine ⟨cpTopEquivBot.symm ν, (Set.Finite.mem_toFinset _).mpr ?_,
      cpTopEquivBot.apply_symm_apply ν⟩
    have h1 := firstColHeight_cpTopEquivBot (cpTopEquivBot.symm ν)
    have h2 := colCount_cpTopEquivBot (cpTopEquivBot.symm ν)
    have h3 := horizHalfPerim_cpTopEquivBot (cpTopEquivBot.symm ν)
    rw [cpTopEquivBot.apply_symm_apply] at h1 h2 h3
    exact ⟨h1.symm.trans hfch, h2.symm.trans hcc, h3.symm.trans hhh⟩
  · intro ν _
    change swapPQ (polyWeight ν.1) = polyWeight (cpTopEquivBot ν).1
    rw [polyWeight_def, polyWeight_def, map_mul, map_pow, map_pow, swapPQ_pVar, swapPQ_qVar,
      botLevels_cpTopEquivBot, topLevels_cpTopEquivBot, mul_comm]

/-- First-column decomposition recurrence for $G_a(x, y; p, q)$ over $\mathcal{CP}_a$
(with the three typographical misprints in `main.tex` lines 593–595 corrected). -/
theorem G_a_rec {a : ℕ} (ha : 1 ≤ a) :
    G_a a = xSer * ySer ^ a +
      ∑ s ∈ Finset.Icc 1 (a - 1),
        ((a - 1 - s : ℕ) : BivSeries) * xSer * ySer ^ (a - s) * G_bt_a s +
      pSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_t_a s +
      qSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_b_a s +
      pSer * qSer * xSer * G_a a +
      ∑ s ∈ Finset.Icc 2 a,
        xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * G_t_a s +
      ∑ s ∈ Finset.Icc 2 a,
        xSer * (∑ j ∈ Finset.Icc (a + 1 - s) (a - 1), ySer ^ j) * G_b_a s +
      xSer * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom G_t_a (a + 1) +
      xSer * (∑ j ∈ Finset.Icc 1 (a - 1), ySer ^ j) * sumFrom G_b_a (a + 1) +
      (pSer + qSer) * xSer * sumFrom G_a (a + 1) +
      xSer * sumFrom (fun s ↦ ((s - 1 - a : ℕ) : BivSeries) * G_a s) (a + 1) := by
  let Qcp : ColChain → Prop := ColChain.IsUnimodal
  have hsingle : Qcp (singleColChain a ha) :=
    ⟨fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp,
      fun i j k _ _ ↦ by fin_cases i; fin_cases j; fin_cases k; simp⟩
  let Q_tail (s : ℕ) (b₂ : ℤ) (C' : ColChain) : Prop :=
    C'.IsUnimodal ∧
      (0 < b₂ → IsBotMonotone (chainCells C'.cols)) ∧
      (b₂ + (s : ℤ) < a → IsTopMonotone (chainCells C'.cols))
  have hdec := chainGenSeries_decomp ha Qcp Q_tail hsingle
    (fun s b₂ C' hov hfch ↦ by
      have hh2 := head_snd_eq_firstColHeight hfch
      dsimp only [Qcp, Q_tail]
      rw [isUnimodal_prependChain_iff, hh2, ← isBotMonotone_chainCells,
        ← isTopMonotone_chainCells])
  rw [← G_a_eq_chainGenSeries] at hdec
  have htail : ∀ (s : ℕ) (b₂ : ℤ), chainGenSeries (Q_tail s b₂) s =
      if 0 < b₂ then (if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s)
      else (if b₂ + (s : ℤ) < a then G_t_a s else G_a s) := by
    intro s b₂; split_ifs with h1 h2 h2
    · rw [G_bt_a_eq_chainGenSeries]; congr 1; ext C'; simp [Q_tail, h1, h2]
    · rw [G_b_a_eq_chainGenSeries]; congr 1; ext C'; simp [Q_tail, h1, h2]
    · rw [G_t_a_eq_chainGenSeries]; congr 1; ext C'; simp [Q_tail, h1, h2]
    · rw [G_a_eq_chainGenSeries]; congr 1; ext C'; simp [Q_tail, h1, h2]
  have hHbt : ∀ s m j, j < s → bivCoeff m j (G_bt_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHt : ∀ s m j, j < s → bivCoeff m j (G_t_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHb : ∀ s m j, j < s → bivCoeff m j (G_b_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHg : ∀ s m j, j < s → bivCoeff m j (G_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_genSeriesOf_eq_zero_of_lt _ _ hjs
  have hHgs : ∀ s m j, j < s → bivCoeff m j (((s - 1 - a : ℕ) : BivSeries) * G_a s) = 0 :=
    fun s m j hjs ↦ bivCoeff_mul_eq_zero_of_gt hHg _ hjs
  refine bivSeries_ext fun m k ↦ ?_
  have hp_in : pSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_t_a s =
      ∑ s ∈ Finset.Icc 1 (a - 1), (pSer * xSer * ySer ^ (a - s)) * G_t_a s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq_in : qSer * ∑ s ∈ Finset.Icc 1 (a - 1), xSer * ySer ^ (a - s) * G_b_a s =
      ∑ s ∈ Finset.Icc 1 (a - 1), (qSer * xSer * ySer ^ (a - s)) * G_b_a s := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsingle_a : bivCoeff m k (pSer * qSer * xSer * G_a a) =
      bivCoeff m k (∑ s ∈ Finset.Icc a a, (pSer * qSer * xSer) * G_a s) := by simp
  conv_lhs => rw [hdec]
  rw [hp_in, hq_in]
  simp only [bivCoeff_add]
  have hmk : bivCoeff m k (PowerSeries.mk fun m' ↦ PowerSeries.mk fun k' ↦
      ∑ s ∈ Finset.Icc 1 k', ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m' k' (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s)) =
      ∑ s ∈ Finset.Icc 1 k, ∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ * chainGenSeries (Q_tail s b₂) s) :=
    bivCoeff_mk _ m k
  rw [hmk, hsingle_a,
    bivCoeff_sum_Icc_of_graded hHbt _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHt _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHb _ le_rfl,
    bivCoeff_sum_Icc_of_graded hHg _ ha,
    bivCoeff_sum_Icc_of_graded hHt _ (by omega : 1 ≤ 2),
    bivCoeff_sum_Icc_of_graded hHb _ (by omega : 1 ≤ 2),
    bivCoeff_sumFrom_of_graded hHt _ (by omega : 1 ≤ a + 1),
    bivCoeff_sumFrom_of_graded hHb _ (by omega : 1 ≤ a + 1),
    bivCoeff_sumFrom_of_graded hHg _ (by omega : 1 ≤ a + 1),
    bivCoeff_sumFrom_of_graded hHgs _ (by omega : 1 ≤ a + 1)]
  simp only [add_assoc (bivCoeff m k (xSer * ySer ^ a)), add_assoc]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
  simp only [htail]
  rcases lt_trichotomy s a with hsa | rfl | has
  · have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ *
          if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
          else if b₂ + (s : ℤ) < a then G_t_a s else G_a s)) =
        bivCoeff m k (((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1), glueTerm a s b₂) +
          glueTerm a s 0) * G_t_a s +
          (∑ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1), glueTerm a s b₂) * G_bt_a s +
          (glueTerm a s ((a : ℤ) - s) +
            ∑ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) ((a : ℤ) - 1), glueTerm a s b₂) * G_b_a s) := by
      rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
      simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
      conv_lhs =>
        arg 2
        rw [sum_Icc_split_at (l := 1) (r := (a : ℤ) - 1) (m := (a : ℤ) - s) (by omega) (by omega)]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂; simp [show ¬ 0 < b₂ by omega, show b₂ + (s : ℤ) < a by omega]
      have h2 : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - s - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_bt_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂; simp [show 0 < b₂ by omega, show b₂ + (s : ℤ) < a by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) ((a : ℤ) - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_b_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show 0 < b₂ by omega, show ¬ b₂ + (s : ℤ) < a by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
      simp only [lt_irrefl, show (0 : ℤ) + s < a by omega,
        show (0 : ℤ) < (a : ℤ) - s by omega, show ¬ (a : ℤ) - s + s < a by omega,
        ite_false, ite_true]
      simp only [bivCoeff_add, bivCoeff_sum, add_mul, Finset.sum_mul, add_assoc]
    rw [hsplit, sum_glueTerm_neg_le ha hs1 hsa.le, glueTerm_zero_lt hsa,
      sum_glueTerm_strict_interior hs1 hsa, glueTerm_eq_top_lt hs1 hsa,
      sum_glueTerm_pos_le ha hs1 hsa.le]
    simp only [if_t (p := 1 ≤ s ∧ s ≤ a - 1) ⟨hs1, by omega⟩,
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := a + 1 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ a) ⟨hs2, hsa.le⟩, zero_add, add_zero]
      rw [← bivCoeff_add, ← bivCoeff_add, ← bivCoeff_add, ← bivCoeff_add]
      exact congrArg (bivCoeff m k) (by ring)
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ a) (by omega), zero_add, add_zero]
      rw [← bivCoeff_add, ← bivCoeff_add]
      exact congrArg (bivCoeff m k) (by ring)
  · have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((s : ℤ) - 1),
        bivCoeff m k (glueTerm s s b₂ *
          if 0 < b₂ then if b₂ + (s : ℤ) < s then G_bt_a s else G_b_a s
          else if b₂ + (s : ℤ) < s then G_t_a s else G_a s)) =
        bivCoeff m k ((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1), glueTerm s s b₂) * G_t_a s +
          glueTerm s s 0 * G_a s +
          (∑ b₂ ∈ Finset.Icc (1 : ℤ) ((s : ℤ) - 1), glueTerm s s b₂) * G_b_a s) := by
      rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
      simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) (-1),
          bivCoeff m k (glueTerm s s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < s then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < s then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm s s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂; simp [show ¬ 0 < b₂ by omega, show b₂ + (s : ℤ) < s by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((s : ℤ) - 1),
          bivCoeff m k (glueTerm s s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < s then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < s then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm s s b₂ * G_b_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show 0 < b₂ by omega, show ¬ b₂ + (s : ℤ) < s by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h3]
      simp only [lt_irrefl, zero_add, ite_false, bivCoeff_add, bivCoeff_sum, Finset.sum_mul,
        add_assoc]
    have hp1 := sum_glueTerm_pos_le ha hs1 le_rfl
    rw [show (s : ℤ) - s + 1 = 1 by omega] at hp1
    rw [hsplit, sum_glueTerm_neg_le ha hs1 le_rfl, glueTerm_zero_eq, hp1]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ s - 1) (by omega),
      if_t (p := s ≤ s ∧ s ≤ s) ⟨le_rfl, le_rfl⟩,
      if_f (p := s + 1 ≤ s) (by omega)]
    by_cases hs2 : 2 ≤ s
    · simp only [if_t hs2, if_t (p := 2 ≤ s ∧ s ≤ s) ⟨hs2, le_rfl⟩, zero_add, add_zero]
      rw [← bivCoeff_add, ← bivCoeff_add]
      exact congrArg (bivCoeff m k) (by ring)
    · simp only [if_f hs2, if_f (p := 2 ≤ s ∧ s ≤ s) (by omega), zero_mul, zero_add, add_zero]
  · have hsa1 : a + 1 ≤ s := by omega
    have hsplit : (∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - 1),
        bivCoeff m k (glueTerm a s b₂ *
          if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
          else if b₂ + (s : ℤ) < a then G_t_a s else G_a s)) =
        bivCoeff m k ((∑ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - s - 1), glueTerm a s b₂) *
          G_t_a s +
          (glueTerm a s ((a : ℤ) - s) +
            (∑ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) (-1), glueTerm a s b₂) +
            glueTerm a s 0) * G_a s +
          (∑ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - 1), glueTerm a s b₂) * G_b_a s) := by
      rw [sum_Icc_split_at (m := 0) (by omega) (by omega)]
      simp only [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
      conv_lhs =>
        arg 1; arg 1
        rw [sum_Icc_split_at (l := 1 - (s : ℤ)) (r := -1) (m := (a : ℤ) - s) (by omega) (by omega)]
      have h1 : ∀ b₂ ∈ Finset.Icc (1 - (s : ℤ)) ((a : ℤ) - s - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_t_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂; simp [show ¬ 0 < b₂ by omega, show b₂ + (s : ℤ) < a by omega]
      have h2 : ∀ b₂ ∈ Finset.Icc ((a : ℤ) - s + 1) (-1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show ¬ 0 < b₂ by omega, show ¬ b₂ + (s : ℤ) < a by omega]
      have h3 : ∀ b₂ ∈ Finset.Icc (1 : ℤ) ((a : ℤ) - 1),
          bivCoeff m k (glueTerm a s b₂ *
            if 0 < b₂ then if b₂ + (s : ℤ) < a then G_bt_a s else G_b_a s
            else if b₂ + (s : ℤ) < a then G_t_a s else G_a s) =
          bivCoeff m k (glueTerm a s b₂ * G_b_a s) := fun b₂ hb₂ ↦ by
        rw [Finset.mem_Icc] at hb₂
        simp [show 0 < b₂ by omega, show ¬ b₂ + (s : ℤ) < a by omega]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_congr rfl h3]
      simp only [show ¬ (0 : ℤ) < (a : ℤ) - s by omega, show ¬ (a : ℤ) - s + s < a by omega,
        lt_irrefl, show ¬ (0 : ℤ) + s < a by omega, ite_false]
      simp only [bivCoeff_add, bivCoeff_sum, add_mul, Finset.sum_mul, add_assoc]
    rw [hsplit, sum_glueTerm_neg_gt ha hsa1, (sum_glueTerm_cover ha hsa1).1,
      (sum_glueTerm_cover ha hsa1).2.1, (sum_glueTerm_cover ha hsa1).2.2,
      sum_glueTerm_pos_gt ha hsa1]
    simp only [if_f (p := 1 ≤ s ∧ s ≤ a - 1) (by omega),
      if_f (p := a ≤ s ∧ s ≤ a) (by omega),
      if_f (p := 2 ≤ s ∧ s ≤ a) (by omega),
      if_t (p := a + 1 ≤ s) hsa1, zero_add, ← bivCoeff_add]
    congr 1; ring

/-! ### 5. Diagonal Specialization, `Combinatorics.ogf`, and `DualNumber` Bridges -/

/-- Ring homomorphism $\mathbb{Q}[p, q] \to \mathbb{Q}$ evaluating $p \mapsto p_0$,
$q \mapsto q_0$. -/
noncomputable def evalPQ (p₀ q₀ : ℚ) : CoeffPQ →+* ℚ :=
  MvPolynomial.eval₂Hom (RingHom.id ℚ) fun b ↦ if b then q₀ else p₀

lemma evalPQ_def (p₀ q₀ : ℚ) :
    evalPQ p₀ q₀ = MvPolynomial.eval₂Hom (RingHom.id ℚ) fun b ↦ if b then q₀ else p₀ := rfl

@[simp] lemma evalPQ_pVar (p₀ q₀ : ℚ) : evalPQ p₀ q₀ pVar = p₀ := by
  rw [evalPQ_def, pVar_def]; simp

@[simp] lemma evalPQ_qVar (p₀ q₀ : ℚ) : evalPQ p₀ q₀ qVar = q₀ := by
  rw [evalPQ_def, qVar_def]; simp

/-- Diagonal evaluation ring homomorphism `BivSeries →+* R⟦X⟧` induced by a coefficient map
`φ : CoeffPQ →+* R`, sending `xSer ↦ X`, `ySer ↦ X`, and `C (C c) ↦ C (φ c)`. -/
noncomputable def diagMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) : BivSeries →+* R⟦X⟧ where
  toFun S := PowerSeries.mk fun n ↦ ∑ m ∈ Finset.range (n + 1), φ (bivCoeff m (n - m) S)
  map_one' := by
    ext n; rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self, ↓reduceIte,
        bivCoeff_def, PowerSeries.coeff_one, map_one]
    | succ n' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      rw [bivCoeff_def, PowerSeries.coeff_one]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [PowerSeries.coeff_one]
      · simp [hm0]
  map_mul' S₁ S₂ := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hmul : ∀ m ∈ Finset.range (n + 1),
        φ (bivCoeff m (n - m) (S₁ * S₂)) =
          ∑ p ∈ Finset.antidiagonal m, ∑ q ∈ Finset.antidiagonal (n - m),
            φ (bivCoeff p.1 q.1 S₁) * φ (bivCoeff p.2 q.2 S₂) := by
      intro m _
      rw [bivCoeff_def, PowerSeries.coeff_mul, map_sum, map_sum, Finset.sum_congr rfl]
      intro p _
      rw [PowerSeries.coeff_mul, map_sum, Finset.sum_congr rfl]
      intro q _
      rw [map_mul, bivCoeff_def, bivCoeff_def]
    rw [Finset.sum_congr rfl hmul]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    let Lset : Finset (Σ m : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) :=
      (Finset.range (n + 1)).sigma fun m ↦ Finset.antidiagonal m ×ˢ Finset.antidiagonal (n - m)
    let Rset : Finset (Σ ij : ℕ × ℕ, ℕ × ℕ) :=
      (Finset.antidiagonal n).sigma fun ij ↦ Finset.range (ij.1 + 1) ×ˢ Finset.range (ij.2 + 1)
    have hL : ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal m,
        ∑ q ∈ Finset.antidiagonal (n - m),
          φ (bivCoeff p.1 q.1 S₁) * φ (bivCoeff p.2 q.2 S₂) =
        ∑ x ∈ Lset, φ (bivCoeff x.2.1.1 x.2.2.1 S₁) * φ (bivCoeff x.2.1.2 x.2.2.2 S₂) := by
      dsimp only [Lset]
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun m _ ↦
        (Finset.sum_product' (Finset.antidiagonal m) (Finset.antidiagonal (n - m)) _).symm
    have hR : ∑ ij ∈ Finset.antidiagonal n, ∑ m₁ ∈ Finset.range (ij.1 + 1),
        ∑ m₂ ∈ Finset.range (ij.2 + 1),
          φ (bivCoeff m₁ (ij.1 - m₁) S₁) * φ (bivCoeff m₂ (ij.2 - m₂) S₂) =
        ∑ y ∈ Rset, φ (bivCoeff y.2.1 (y.1.1 - y.2.1) S₁) *
          φ (bivCoeff y.2.2 (y.1.2 - y.2.2) S₂) := by
      dsimp only [Rset]
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun ij _ ↦
        (Finset.sum_product' (Finset.range (ij.1 + 1)) (Finset.range (ij.2 + 1)) _).symm
    have hbij : (∑ x ∈ Lset, φ (bivCoeff x.2.1.1 x.2.2.1 S₁) * φ (bivCoeff x.2.1.2 x.2.2.2 S₂)) =
        ∑ y ∈ Rset, φ (bivCoeff y.2.1 (y.1.1 - y.2.1) S₁) *
          φ (bivCoeff y.2.2 (y.1.2 - y.2.2) S₂) := by
      refine Finset.sum_bij (fun x _ ↦
          ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), (x.2.1.1, x.2.1.2)⟩) ?_ ?_ ?_ ?_
      · rintro ⟨m, ⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hx
        simp only [Lset, Rset, Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal] at hx ⊢
        exact ⟨by omega, ⟨by omega, by omega⟩⟩
      · rintro ⟨m, ⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ hx ⟨m', ⟨p₁', p₂'⟩, ⟨q₁', q₂'⟩⟩ hx' heq
        simp only [Lset, Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
          Finset.mem_antidiagonal] at hx hx'
        have h1 : (p₁ + q₁, p₂ + q₂) = (p₁' + q₁', p₂' + q₂') := congrArg Sigma.fst heq
        have h2 : (p₁, p₂) = (p₁', p₂') := congrArg Sigma.snd heq
        obtain ⟨hp1, hp2⟩ := Prod.mk.inj h2
        obtain ⟨h11, h12⟩ := Prod.mk.inj h1
        have hq1 : q₁ = q₁' := by omega
        have hq2 : q₂ = q₂' := by omega
        have hm : m = m' := by omega
        subst hm; subst hp1; subst hp2; subst hq1; subst hq2; rfl
      · rintro ⟨⟨i, j⟩, ⟨m₁, m₂⟩⟩ hy
        simp only [Rset, Finset.mem_sigma, Finset.mem_product, Finset.mem_antidiagonal,
          Finset.mem_range] at hy
        refine ⟨⟨m₁ + m₂, ⟨(m₁, m₂), (i - m₁, j - m₂)⟩⟩, ?_, ?_⟩
        · dsimp only [Lset]
          rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_range,
            Finset.mem_antidiagonal, Finset.mem_antidiagonal]
          dsimp only
          exact ⟨by omega, ⟨rfl, by omega⟩⟩
        · dsimp only
          exact congrArg (fun p ↦ Sigma.mk p (m₁, m₂)) (Prod.ext (by omega) (by omega))
      · intro ⟨m, ⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ _
        dsimp only
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]
    rw [hL, hbij, ← hR]
  map_zero' := by ext n; simp [PowerSeries.coeff_mk, bivCoeff_zero]
  map_add' S₁ S₂ := by
    ext n; simp only [PowerSeries.coeff_mk, map_add, bivCoeff_add, Finset.sum_add_distrib]

@[simp] lemma coeff_diagMap {R : Type*} [CommRing R] (φ : CoeffPQ →+* R)
    (S : BivSeries) (n : ℕ) :
    PowerSeries.coeff n (diagMap φ S) =
      ∑ m ∈ Finset.range (n + 1), φ (bivCoeff m (n - m) S) :=
  PowerSeries.coeff_mk n (fun n ↦ ∑ m ∈ Finset.range (n + 1), φ (bivCoeff m (n - m) S))

@[simp] lemma diagMap_xSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    diagMap φ xSer = PowerSeries.X := by
  ext n; rw [coeff_diagMap, PowerSeries.coeff_X]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      tsub_zero, tsub_self, ↓reduceIte, xSer_def, bivCoeff_def, PowerSeries.coeff_zero_X,
      map_zero, PowerSeries.coeff_one_X, PowerSeries.coeff_one, map_one, zero_add]
  · simp only [hn1, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [xSer_def, bivCoeff_def, PowerSeries.coeff_X]
    split_ifs with hm1
    · rw [hm1] at hm ⊢
      rw [PowerSeries.coeff_one, ite_eq_right_iff.mpr (by omega), map_zero]
    · simp

@[simp] lemma diagMap_ySer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    diagMap φ ySer = PowerSeries.X := by
  ext n; rw [coeff_diagMap, PowerSeries.coeff_X]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      tsub_zero, tsub_self, ↓reduceIte, ySer_def, bivCoeff_def,
      PowerSeries.coeff_one_X, map_one, PowerSeries.coeff_C, one_ne_zero, ↓reduceIte,
      map_zero, add_zero]
  · simp only [hn1, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [ySer_def, bivCoeff_def, PowerSeries.coeff_C]
    split_ifs with hm0
    · rw [hm0, tsub_zero, PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hn1,
        map_zero]
    · simp

@[simp] lemma diagMap_pSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    diagMap φ pSer = PowerSeries.C (φ pVar) := by
  ext n; rw [coeff_diagMap, PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [pSer_def, bivCoeff_def]
  · simp only [hn0, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [pSer_def, bivCoeff_def, PowerSeries.coeff_C]
    split_ifs with hm0
    · rw [hm0, tsub_zero, PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
        map_zero]
    · simp

@[simp] lemma diagMap_qSer {R : Type*} [CommRing R] (φ : CoeffPQ →+* R) :
    diagMap φ qSer = PowerSeries.C (φ qVar) := by
  ext n; rw [coeff_diagMap, PowerSeries.coeff_C]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [qSer_def, bivCoeff_def]
  · simp only [hn0, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    rw [qSer_def, bivCoeff_def, PowerSeries.coeff_C]
    split_ifs with hm0
    · rw [hm0, tsub_zero, PowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
        map_zero]
    · simp

/-- Diagonal univariate specialization $S(X, X; p_0, q_0) \in \mathbb{Q}\llbracket X \rrbracket$. -/
noncomputable def diagEval (p₀ q₀ : ℚ) : BivSeries →+* ℚ⟦X⟧ := diagMap (evalPQ p₀ q₀)

lemma diagEval_def (p₀ q₀ : ℚ) (S : BivSeries) : diagEval p₀ q₀ S = diagMap (evalPQ p₀ q₀) S := rfl

@[simp] lemma coeff_diagEval (p₀ q₀ : ℚ) (S : BivSeries) (n : ℕ) :
    PowerSeries.coeff n (diagEval p₀ q₀ S) =
      ∑ m ∈ Finset.range (n + 1), evalPQ p₀ q₀ (bivCoeff m (n - m) S) :=
  coeff_diagMap (evalPQ p₀ q₀) S n

private lemma diagEval_zero_zero_genSeriesOf {α β : Type}
    (g : α → β) (hg : Function.Injective g) (f : β → CCP) (hf : Function.Injective f)
    (w : α → ℕ) [Combinatorics.IsLocallyFiniteSize w] (hw : ∀ x, w x = semiPerim (f (g x)).1)
    (hcarl : ∀ b : β, IsCarlitz (f b).1 ↔ ∃ x : α, g x = b) :
    diagEval 0 0 (genSeriesOf f hf fun _ ↦ True) = Combinatorics.ogf ℚ w := by
  classical
  ext n
  rw [coeff_diagEval, Combinatorics.coeff_ogf, Combinatorics.countingSeq_def,
    Set.ncard_eq_toFinset_card (Combinatorics.sizeFiber w n)
      (Combinatorics.IsLocallyFiniteSize.finite n)]
  simp only [bivCoeff_genSeriesOf, map_sum, polyWeight_def, map_mul, map_pow,
    evalPQ_pVar, evalPQ_qVar]
  have h00 : ∀ P : Finset (ℤ × ℤ),
      ((0 : ℚ) ^ botLevels P * (0 : ℚ) ^ topLevels P) = if IsCarlitz P then 1 else 0 := fun P ↦ by
    rw [isCarlitz_iff]; cases botLevels P <;> cases topLevels P <;> simp
  simp only [h00]
  let Sα := (Combinatorics.IsLocallyFiniteSize.finite (w := w) n).toFinset
  change _ = (Sα.card : ℚ)
  have hcast : (Sα.card : ℚ) = ∑ _ ∈ Sα, (1 : ℚ) := by simp
  rw [hcast, sum_partition_by Sα (Finset.range (n + 1)) (fun x ↦ colCount (f (g x)).1)
    (fun x hx ↦ by
      have hsp := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hx)
      rw [hw, semiPerim_def] at hsp; exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x _ ↦ g x) ?_ (fun _ _ _ _ h ↦ hg h) ?_ (fun _ _ ↦ rfl)
  · intro x hx
    obtain ⟨hxS, hxm⟩ := Finset.mem_filter.mp hx
    have hsp := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hxS)
    rw [hw, semiPerim_def] at hsp
    have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
    exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨trivial, hxm, by omega⟩,
      (hcarl (g x)).mpr ⟨x, rfl⟩⟩
  · intro b hb
    obtain ⟨hbS, hbc⟩ := Finset.mem_filter.mp hb
    obtain ⟨_, hbm, hbk⟩ := (Set.Finite.mem_toFinset _).mp hbS
    obtain ⟨x, rfl⟩ := (hcarl b).mp hbc
    have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
    refine ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hbm⟩, rfl⟩
    rw [Combinatorics.mem_sizeFiber_iff, hw, semiPerim_def, hbm, hbk]; omega

/-- $F(1; X, X, 0, 0)$ equals `Combinatorics.ogf` of `CCarlitz` by `semiPerim`. -/
theorem diagEval_zero_zero_F_series :
    diagEval 0 0 F_series = Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ semiPerim ν.1) := by
  rw [F_series_def]
  exact diagEval_zero_zero_genSeriesOf CCarlitz.toCCP
    (fun _ _ h ↦ CCarlitz.ext (congrArg CCP.val h)) id Function.injective_id
    (fun ν : CCarlitz ↦ semiPerim ν.1) (fun _ ↦ rfl)
    fun ν ↦ ⟨fun hc ↦ ⟨⟨ν.1, ν.isPolyomino, ν.isColumnConvex, ν.isOriginAnchored, hc⟩, rfl⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ x.isCarlitz⟩

/-- $G(1; X, X, 0, 0)$ equals `Combinatorics.ogf` of `ConvexCarlitz` by `rowSemiPerim`. -/
theorem diagEval_zero_zero_G_series :
    diagEval 0 0 G_series = Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ rowSemiPerim ν.1) := by
  rw [G_series_def]
  exact diagEval_zero_zero_genSeriesOf ConvexCarlitz.toCP
    (fun _ _ h ↦ ConvexCarlitz.ext (congrArg CP.val h)) CP.toCCP inj_cp
    (fun ν : ConvexCarlitz ↦ rowSemiPerim ν.1) (fun ν ↦ (semiPerim_eq_rowSemiPerim ν.toCP).symm)
    fun ν ↦ ⟨fun hc ↦ ⟨⟨ν.1, ν.isConvexPolyomino, ν.isOriginAnchored, hc⟩, rfl⟩,
      fun ⟨x, hx⟩ ↦ hx ▸ x.isCarlitz⟩

private lemma expand_two_ogf_double {α : Type} (w p : α → ℕ)
    [Combinatorics.IsLocallyFiniteSize w] [Combinatorics.IsLocallyFiniteSize p]
    (hp : ∀ x, p x = 2 * w x) :
    PowerSeries.expand 2 (by norm_num) (Combinatorics.ogf ℚ w) = Combinatorics.ogf ℚ p := by
  ext n
  rw [PowerSeries.coeff_expand, Combinatorics.coeff_ogf]
  split_ifs with h
  · obtain ⟨r, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ (by omega), Combinatorics.coeff_ogf,
      Combinatorics.countingSeq_def, Combinatorics.countingSeq_def,
      Set.ncard_eq_toFinset_card (Combinatorics.sizeFiber w r)
        (Combinatorics.IsLocallyFiniteSize.finite r),
      Set.ncard_eq_toFinset_card (Combinatorics.sizeFiber p (2 * r))
        (Combinatorics.IsLocallyFiniteSize.finite (2 * r))]
    congr 1
    refine Finset.card_bij (fun x _ ↦ x) ?_ (fun _ _ _ _ h ↦ h) ?_
    · intro x hx
      have hxr := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hx)
      exact (Set.Finite.mem_toFinset _).mpr (Combinatorics.mem_sizeFiber_iff.mpr (by rw [hp, hxr]))
    · intro x hx
      have hxr := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hx)
      rw [hp] at hxr
      exact ⟨x, (Set.Finite.mem_toFinset _).mpr
        (Combinatorics.mem_sizeFiber_iff.mpr (by omega)), rfl⟩
  · symm
    rw [Combinatorics.coeff_ogf, Combinatorics.countingSeq_def,
      Set.ncard_eq_toFinset_card (Combinatorics.sizeFiber p n)
        (Combinatorics.IsLocallyFiniteSize.finite n),
      Nat.cast_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    have hxn := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hx)
    exact h ⟨w x, by rw [← hxn, hp]⟩

/-- $F(1; X^2, X^2, 0, 0)$ equals `Combinatorics.ogf` of `CCarlitz` by `polyominoPerimeter`. -/
theorem expand_two_diagEval_zero_zero_F_series :
    PowerSeries.expand 2 (by norm_num) (diagEval 0 0 F_series) =
      Combinatorics.ogf ℚ (fun ν : CCarlitz ↦ polyominoPerimeter ν.1) := by
  rw [diagEval_zero_zero_F_series]
  exact expand_two_ogf_double _ _ fun ν ↦ polyominoPerimeter_eq_two_mul_semiPerim ν.isColumnConvex

/-- $G(1; X^2, X^2, 0, 0)$ equals `Combinatorics.ogf` of `ConvexCarlitz` by `polyominoPerimeter`. -/
theorem expand_two_diagEval_zero_zero_G_series :
    PowerSeries.expand 2 (by norm_num) (diagEval 0 0 G_series) =
      Combinatorics.ogf ℚ (fun ν : ConvexCarlitz ↦ polyominoPerimeter ν.1) := by
  rw [diagEval_zero_zero_G_series]
  exact expand_two_ogf_double _ _ fun ν ↦ polyominoPerimeter_eq_two_mul_rowSemiPerim ν.toCP

/-- Dual-number homomorphism evaluating $p \mapsto 1 + \varepsilon, q \mapsto 1 + \varepsilon$ in
`DualNumber ℚ` to extract total level moments $B(\nu) + U(\nu)$. -/
noncomputable def evalPQDual : CoeffPQ →+* DualNumber ℚ :=
  MvPolynomial.eval₂Hom (algebraMap ℚ (DualNumber ℚ)) fun _ ↦ 1 + DualNumber.eps

lemma evalPQDual_def : evalPQDual =
    MvPolynomial.eval₂Hom (algebraMap ℚ (DualNumber ℚ)) fun _ ↦ 1 + DualNumber.eps := rfl

@[simp] lemma evalPQDual_pVar : evalPQDual pVar = 1 + DualNumber.eps := by
  rw [evalPQDual_def, pVar_def]; simp

@[simp] lemma evalPQDual_qVar : evalPQDual qVar = 1 + DualNumber.eps := by
  rw [evalPQDual_def, qVar_def]; simp

/-- Diagonal dual-number evaluation $S(X, X; 1 + \varepsilon, 1 + \varepsilon) \in
(\mathrm{DualNumber}\;\mathbb{Q})\llbracket X \rrbracket$. -/
noncomputable def diagEvalDual : BivSeries →+* PowerSeries (DualNumber ℚ) := diagMap evalPQDual

lemma diagEvalDual_def (S : BivSeries) : diagEvalDual S = diagMap evalPQDual S := rfl

@[simp] lemma coeff_diagEvalDual (S : BivSeries) (n : ℕ) :
    PowerSeries.coeff n (diagEvalDual S) =
      ∑ m ∈ Finset.range (n + 1), evalPQDual (bivCoeff m (n - m) S) :=
  coeff_diagMap evalPQDual S n

private lemma fst_snd_one_add_eps_pow :
    ∀ k : ℕ, TrivSqZeroExt.fst ((1 + DualNumber.eps : DualNumber ℚ) ^ k) = 1 ∧
      TrivSqZeroExt.snd ((1 + DualNumber.eps : DualNumber ℚ) ^ k) = (k : ℚ)
  | 0 => by simp
  | k + 1 => by
    obtain ⟨hf, hs⟩ := fst_snd_one_add_eps_pow k
    rw [pow_succ]
    refine ⟨by simp [hf], ?_⟩
    simp only [DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one,
      DualNumber.fst_eps, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one,
      DualNumber.snd_eps, zero_add, hf, hs, Nat.cast_add, Nat.cast_one]
    ring

private lemma coeff_snd_diagEvalDual_genSeriesOf {α : Type} (f : α → CCP)
    (hf : Function.Injective f) (w : α → ℕ) [Combinatorics.IsLocallyFiniteSize w]
    (hw : ∀ ν, w ν = semiPerim (f ν).1) (n : ℕ) :
    TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual (genSeriesOf f hf fun _ ↦ True))) =
      ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite (w := w) n).toFinset,
        ((botLevels (f ν).1 + topLevels (f ν).1 : ℕ) : ℚ) := by
  rw [coeff_diagEvalDual, TrivSqZeroExt.snd_sum]
  simp only [bivCoeff_genSeriesOf, map_sum, TrivSqZeroExt.snd_sum]
  have hwt : ∀ P : Finset (ℤ × ℤ),
      TrivSqZeroExt.snd (evalPQDual (polyWeight P)) = ((botLevels P + topLevels P : ℕ) : ℚ) := by
    intro P
    have hev : evalPQDual (polyWeight P) =
        (1 + DualNumber.eps : DualNumber ℚ) ^ (botLevels P + topLevels P) := by
      rw [polyWeight_def, map_mul, map_pow, map_pow, evalPQDual_pVar, evalPQDual_qVar, pow_add]
    rw [hev, (fst_snd_one_add_eps_pow _).2]
  simp only [hwt]
  let Sn := (Combinatorics.IsLocallyFiniteSize.finite (w := w) n).toFinset
  change _ = ∑ ν ∈ Sn, ((botLevels (f ν).1 + topLevels (f ν).1 : ℕ) : ℚ)
  rw [sum_partition_by Sn (Finset.range (n + 1)) (fun ν ↦ colCount (f ν).1)
    (fun ν hν ↦ by
      have hsp := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hν)
      rw [hw, semiPerim_def] at hsp; exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : m ≤ n := by have := Finset.mem_range.mp hm; omega
  refine Finset.sum_bij (fun ν _ ↦ ν) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
  · intro ν hν
    obtain ⟨_, hcm, hhk⟩ := (Set.Finite.mem_toFinset _).mp hν
    refine Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hcm⟩
    rw [Combinatorics.mem_sizeFiber_iff, hw, semiPerim_def, hcm, hhk]; omega
  · intro ν hν
    obtain ⟨hνS, hcm⟩ := Finset.mem_filter.mp hν
    have hsp := Combinatorics.mem_sizeFiber_iff.mp ((Set.Finite.mem_toFinset _).mp hνS)
    rw [hw, semiPerim_def, hcm] at hsp
    exact ⟨ν, (Set.Finite.mem_toFinset _).mpr ⟨trivial, hcm, by omega⟩, rfl⟩

/-- The $\varepsilon$-component (`TrivSqZeroExt.snd`) of $[X^n] F(1; X, X, 1+\varepsilon,
1+\varepsilon)$ equals $\sum_{\nu : \mathrm{semiPerim}(\nu) = n} (B(\nu) + U(\nu))$ across all
$\nu \in \mathcal{CCP}$ of semi-perimeter $n$. -/
theorem coeff_snd_diagEvalDual_F_series (n : ℕ) :
    TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual F_series)) =
      ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CCP ↦ semiPerim ν.1) n).toFinset,
        ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℚ) := by
  rw [F_series_def]
  exact coeff_snd_diagEvalDual_genSeriesOf id Function.injective_id
    (fun ν : CCP ↦ semiPerim ν.1) (fun _ ↦ rfl) n

/-- The $\varepsilon$-component (`TrivSqZeroExt.snd`) of $[X^n] G(1; X, X, 1+\varepsilon,
1+\varepsilon)$ equals $\sum_{\nu : \mathrm{rowSemiPerim}(\nu) = n} (B(\nu) + U(\nu))$ across all
$\nu \in \mathcal{CP}$ of semi-perimeter $n$. -/
theorem coeff_snd_diagEvalDual_G_series (n : ℕ) :
    TrivSqZeroExt.snd (PowerSeries.coeff n (diagEvalDual G_series)) =
      ∑ ν ∈ (Combinatorics.IsLocallyFiniteSize.finite
        (w := fun ν : CP ↦ rowSemiPerim ν.1) n).toFinset,
        ((botLevels ν.1 + topLevels ν.1 : ℕ) : ℚ) := by
  rw [G_series_def]
  exact coeff_snd_diagEvalDual_genSeriesOf CP.toCCP inj_cp
    (fun ν : CP ↦ rowSemiPerim ν.1) (fun ν ↦ (semiPerim_eq_rowSemiPerim ν).symm) n

/-- Catalytic dual-number evaluation at $u = 1 + \varepsilon$, packaging $(H(1), H'(1))$ via
`TrivSqZeroExt.fst` and `TrivSqZeroExt.snd`. -/
noncomputable def evalUAtOneDual (H : ℕ → BivSeries) : DualNumber BivSeries :=
  TrivSqZeroExt.inl (evalU H 1) + TrivSqZeroExt.inr (derivUAtOne H)

@[simp] lemma fst_evalUAtOneDual (H : ℕ → BivSeries) :
    TrivSqZeroExt.fst (evalUAtOneDual H) = evalU H 1 := by simp [evalUAtOneDual]

@[simp] lemma snd_evalUAtOneDual (H : ℕ → BivSeries) :
    TrivSqZeroExt.snd (evalUAtOneDual H) = derivUAtOne H := by simp [evalUAtOneDual]

end Papers.arxiv_2102_00445
