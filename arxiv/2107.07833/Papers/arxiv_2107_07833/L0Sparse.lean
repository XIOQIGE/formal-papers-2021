module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean functions on $S_n$
   which are nearly linear", arXiv:2107.07833, https://arxiv.org/abs/2107.07833, DOI:
   https://doi.org/10.19086/da.30186. Original paper copyright (c) 2021 Yuval Filmus, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07833.L0Relative

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $L_0$ Sparse Representation on $S_n$ (`lem:L0-sparse`)

Section 3.3 sparse integer-offset $\{-1, 0, 1\}$-representation lemma (`lem_l0_sparse`) for $L_0$
nearly Boolean linear functions on `Equiv.Perm (Fin n)`, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_07833.lem_l0_sparse`: Section 3.3 sparse $\{-1, 0, 1\}$-representation
  lemma for $L_0$ nearly Boolean linear functions on `Equiv.Perm (Fin n)`.

## Source correspondence

- `filmus2021.tex` (`arXiv:2107.07833`):
  - Section 3.3 (`\label{sec:L0-sparse}`, lines 846–934): `lem_l0_sparse`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2107_07833

open BooleanFunction
open scoped BigOperators BooleanFunction

/-! ### Section 3.3 Sparse Representation (`lem:L0-sparse`) -/

section SparseRepresentation

private lemma symProb₂_not_and_eq {n : ℕ}
    (P Q : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Prop) (hQ : symProb₂ Q ≠ 0) :
    symProb₂ (fun a b ↦ ¬ P a b ∧ Q a b) = symProb₂ Q * (1 - symCondProb₂ P Q) := by
  classical
  have hsum : symProb₂ (fun a b ↦ P a b ∧ Q a b) + symProb₂ (fun a b ↦ ¬ P a b ∧ Q a b) =
      symProb₂ Q := by
    rw [symProb₂_def, symProb₂_def, symProb₂_def, ← symExpect₂_add]
    congr 1; ext a b; by_cases hp : P a b <;> by_cases hq : Q a b <;> simp [hp, hq]
  have hmul : symProb₂ Q * symCondProb₂ P Q = symProb₂ (fun a b ↦ P a b ∧ Q a b) := by
    rw [symCondProb₂_def, mul_div_cancel₀ _ hQ]
  linarith

private lemma symExpect₂_card_inter_squareSystem {n : ℕ} (hn : 2 ≤ n)
    {R : Finset (Finset (Fin n) × Finset (Fin n))} (hR : R ⊆ allSquares n) :
    symExpect₂ (fun a b ↦ ((squareSystem a b ∩ R).card : ℝ)) =
      (R.card : ℝ) * (((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by
  classical
  have hpt : ∀ a b : Equiv.Perm (Fin n),
      ((squareSystem a b ∩ R).card : ℝ) =
        ∑ σ ∈ R, if σ ∈ squareSystem a b then (1 : ℝ) else 0 := fun a b ↦ by
    rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by by_cases h : σ ∈ squareSystem a b <;> simp [h]
  simp_rw [hpt, symExpect₂_sum]
  have hterm : ∀ σ ∈ R,
      symExpect₂ (fun a b : Equiv.Perm (Fin n) ↦ if σ ∈ squareSystem a b then (1 : ℝ) else 0) =
        ((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2) := fun σ hσ ↦ by
    rw [← symProb₂_mem_squareSystem hn (hR hσ), symProb₂_def]
    congr 1; ext a b; by_cases h : σ ∈ squareSystem a b <;> simp [h]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma inv_cube_le_single_square_prob {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 3 ≤ ((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hnat : (2 * n.choose 2) ^ 2 ≤ 4 * (n / 2) * n ^ 3 := by
    rw [two_mul_choose_two]
    have h1 : n - 1 ≤ 2 * (n / 2) := by omega
    have h2 : n - 1 ≤ n := Nat.sub_le n 1
    have h3 : (n - 1) * (n - 1) ≤ (2 * (n / 2)) * n := Nat.mul_le_mul h1 h2
    calc (n * (n - 1)) ^ 2 = n ^ 2 * ((n - 1) * (n - 1)) := by ring
      _ ≤ n ^ 2 * ((2 * (n / 2)) * n) := Nat.mul_le_mul_left _ h3
      _ = 2 * (n / 2) * n ^ 3 := by ring
      _ ≤ 4 * (n / 2) * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
  have hr : (2 * (Nat.choose n 2 : ℝ)) ^ 2 ≤ 4 * ((n / 2 : ℕ) : ℝ) * (n : ℝ) ^ 3 := by
    exact_mod_cast hnat
  nlinarith

private lemma inv_pow_six_le_two_square_prob {n : ℕ} (hn : 12 ≤ n) :
    (1 : ℝ) / (n : ℝ) ^ 6 ≤
      (((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1)) /
        (((Nat.choose n 2 : ℝ) ^ 2) * ((Nat.choose (n - 2) 2 : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch1_pos : (0 : ℝ) < (Nat.choose n 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  have hch2_pos : (0 : ℝ) < (Nat.choose (n - 2) 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n - 2)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hch1_le : (Nat.choose n 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h : 2 * n.choose 2 ≤ n * n := by
      rw [two_mul_choose_two]; exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hr : (2 : ℝ) * (Nat.choose n 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h
    nlinarith
  have hch2_le : (Nat.choose (n - 2) 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have h : 2 * (n - 2).choose 2 ≤ n * n := by
      rw [two_mul_choose_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have hr : (2 : ℝ) * (Nat.choose (n - 2) 2 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h
    nlinarith
  have hden_le : (Nat.choose n 2 : ℝ) ^ 2 * (Nat.choose (n - 2) 2 : ℝ) ^ 2 ≤
      (n : ℝ) ^ 8 / 16 := by
    have h1 : (Nat.choose n 2 : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 / 2) ^ 2 := by nlinarith
    have h2 : (Nat.choose (n - 2) 2 : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2 / 2) ^ 2 := by nlinarith
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
    linarith [show ((n : ℝ) ^ 2 / 2) ^ 2 * ((n : ℝ) ^ 2 / 2) ^ 2 = (n : ℝ) ^ 8 / 16 by ring]
  have hhalf_ge : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) - 1 := by
    have hnat : n + 3 ≤ 3 * (n / 2) := by omega
    have hr : (n : ℝ) + 3 ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hnum_ge : (n : ℝ) ^ 2 / 9 ≤ ((n / 2 : ℕ) : ℝ) * (((n / 2 : ℕ) : ℝ) - 1) := by
    nlinarith
  have hpow : (n : ℝ) ^ 8 = (n : ℝ) ^ 2 * (n : ℝ) ^ 6 := by ring
  nlinarith [pow_nonneg hn_pos.le 6]

private lemma card_incompatible_le {n : ℕ} {σ₁ : Finset (Fin n) × Finset (Fin n)}
    (hσ₁ : σ₁ ∈ allSquares n) [DecidablePred fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂] :
    ((allSquares n).filter fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂).card ≤ 4 * n ^ 3 := by
  let hit (S : Finset (Fin n)) : Finset (Finset (Fin n)) :=
    S.biUnion fun x ↦ Finset.univ.image fun y : Fin n ↦ ({x, y} : Finset (Fin n))
  have hhit_card : ∀ S : Finset (Fin n), S.card = 2 → (hit S).card ≤ 2 * n := fun S hS ↦ by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ x ∈ S, (Finset.univ.image fun y : Fin n ↦ ({x, y} : Finset (Fin n))).card
        ≤ ∑ _x ∈ S, n := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le.trans (by simp)
      _ = 2 * n := by rw [Finset.sum_const, hS, smul_eq_mul]
  have hhit_mem : ∀ {S T : Finset (Fin n)}, T.card = 2 → ¬ Disjoint S T → T ∈ hit S := by
    intro S T hT hnd
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨x, hxS, hxT⟩ := hnd
    obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    refine Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_image.mpr ?_⟩
    rcases hxT with rfl | rfl
    · exact ⟨b, Finset.mem_univ _, rfl⟩
    · exact ⟨a, Finset.mem_univ _, (Finset.pair_comm a x).symm⟩
  have hsub : ((allSquares n).filter fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂) ⊆
      (hit σ₁.1 ×ˢ (Finset.univ.powersetCard 2)) ∪
      ((Finset.univ.powersetCard 2) ×ˢ hit σ₁.2) := by
    intro σ₂ hσ₂
    obtain ⟨hmem, hnc⟩ := Finset.mem_filter.mp hσ₂
    rw [squaresCompatible_iff, not_and_or] at hnc
    rw [Finset.mem_union]
    rcases hnc with h1 | h2
    · exact Or.inl (Finset.mem_product.mpr
        ⟨hhit_mem (mem_allSquares_iff.mp hmem).1 h1,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_allSquares_iff.mp hmem).2⟩⟩)
    · exact Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_allSquares_iff.mp hmem).1⟩,
          hhit_mem (mem_allSquares_iff.mp hmem).2 h2⟩)
  have hch_le : n.choose 2 ≤ n ^ 2 := by
    have h := two_mul_choose_two n
    have h2 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    nlinarith
  have h1 := hhit_card σ₁.1 (mem_allSquares_iff.mp hσ₁).1
  have h2 := hhit_card σ₁.2 (mem_allSquares_iff.mp hσ₁).2
  calc ((allSquares n).filter fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂).card
      ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ = (hit σ₁.1).card * n.choose 2 + n.choose 2 * (hit σ₁.2).card := by
        simp [Finset.card_product, Finset.card_powersetCard]
    _ ≤ (2 * n) * n ^ 2 + n ^ 2 * (2 * n) :=
        Nat.add_le_add (Nat.mul_le_mul h1 hch_le) (Nat.mul_le_mul hch_le h2)
    _ = 4 * n ^ 3 := by ring

private lemma sum_pivot_minor_count_le {n : ℕ}
    {R : Finset (Finset (Fin n) × Finset (Fin n))} (hR : R ⊆ allSquares n)
    (P : Fin n → Fin n → Fin n → Fin n → Prop)
    [∀ i₁ i₂ j₁ j₂, Decidable (P i₁ i₂ j₁ j₂)]
    (hP : ∀ i₁ i₂ j₁ j₂, P i₁ i₂ j₁ j₂ → ({i₁, i₂}, {j₁, j₂}) ∈ R) :
    (∑ p : Fin n × Fin n,
        ((Finset.univ.filter fun q : Fin n × Fin n ↦ P p.1 q.1 p.2 q.2).card : ℝ)) ≤
      16 * (R.card : ℝ) := by
  classical
  let T : Finset ((Fin n × Fin n) × (Fin n × Fin n)) :=
    Finset.univ.filter fun pq ↦ P pq.1.1 pq.2.1 pq.1.2 pq.2.2
  have hsum_eq :
      (∑ p : Fin n × Fin n,
          (Finset.univ.filter fun q : Fin n × Fin n ↦ P p.1 q.1 p.2 q.2).card) = T.card := by
    simp only [T, Finset.card_filter, Fintype.sum_prod_type]
  have hsub : T ⊆ R.biUnion fun σ ↦ (σ.1 ×ˢ σ.2) ×ˢ (σ.1 ×ˢ σ.2) := by
    intro pq hpq
    have hmem := hP pq.1.1 pq.2.1 pq.1.2 pq.2.2 (Finset.mem_filter.mp hpq).2
    exact Finset.mem_biUnion.mpr ⟨({pq.1.1, pq.2.1}, {pq.1.2, pq.2.2}), hmem, by simp⟩
  have hcard_le : T.card ≤ 16 * R.card := by
    calc T.card ≤ (R.biUnion fun σ ↦ (σ.1 ×ˢ σ.2) ×ˢ (σ.1 ×ˢ σ.2)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ σ ∈ R, ((σ.1 ×ˢ σ.2) ×ˢ (σ.1 ×ˢ σ.2)).card := Finset.card_biUnion_le
      _ = ∑ σ ∈ R, 16 := Finset.sum_congr rfl fun σ hσ ↦ by
          simp [(mem_allSquares_iff.mp (hR hσ)).1, (mem_allSquares_iff.mp (hR hσ)).2]
      _ = 16 * R.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hr : (T.card : ℝ) ≤ 16 * (R.card : ℝ) := by exact_mod_cast hcard_le
  simpa [← Nat.cast_sum, hsum_eq] using hr

private lemma exists_simultaneous_pigeonhole {α : Type*}
    {s : Finset α} (hs : s.Nonempty) {a b : α → ℝ}
    (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ x ∈ s, 0 ≤ b x) {A B : ℝ}
    (hA : ∑ x ∈ s, a x ≤ A) (hB : ∑ x ∈ s, b x ≤ B) :
    ∃ x ∈ s, (s.card : ℝ) * a x ≤ 3 * A ∧ (s.card : ℝ) * b x ≤ 3 * B := by
  classical
  have hbad_le : ∀ {f : α → ℝ} {M : ℝ}, (∀ x ∈ s, 0 ≤ f x) → ∑ x ∈ s, f x ≤ M →
      3 * (s.filter fun x ↦ 3 * M < (s.card : ℝ) * f x).card ≤ s.card := by
    intro f M hf hM
    let bad := s.filter fun x ↦ 3 * M < (s.card : ℝ) * f x
    change 3 * bad.card ≤ s.card
    rcases bad.eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; simp
    · have hsum_lt : (bad.card : ℝ) * (3 * M) < (s.card : ℝ) * ∑ x ∈ bad, f x := by
        calc (bad.card : ℝ) * (3 * M) = ∑ _x ∈ bad, (3 * M) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ x ∈ bad, ((s.card : ℝ) * f x) :=
              Finset.sum_lt_sum_of_nonempty hne fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = (s.card : ℝ) * ∑ x ∈ bad, f x := by rw [Finset.mul_sum]
      have hsub_le : ∑ x ∈ bad, f x ≤ M :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x hx _ ↦ hf x hx).trans hM
      have hM_nn : 0 ≤ M := (Finset.sum_nonneg hf).trans hM
      have hM_pos : 0 < M := by
        by_contra hM0
        have hMeq : M = 0 := le_antisymm (not_lt.mp hM0) hM_nn
        rw [hMeq] at hsum_lt hsub_le
        have hle0 := hsum_lt.trans_le (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
        linarith
      have hreal : (3 * bad.card : ℝ) < (s.card : ℝ) := by
        have h1 := hsum_lt.trans_le (mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg _))
        nlinarith
      have hnat : 3 * bad.card < s.card := by exact_mod_cast hreal
      omega
  let s₁ := s.filter fun x ↦ 3 * A < (s.card : ℝ) * a x
  let s₂ := s.filter fun x ↦ 3 * B < (s.card : ℝ) * b x
  have h1 : 3 * s₁.card ≤ s.card := hbad_le ha hA
  have h2 : 3 * s₂.card ≤ s.card := hbad_le hb hB
  have hu : (s₁ ∪ s₂).card < s.card := by
    have hpos : 0 < s.card := hs.card_pos
    have hle := Finset.card_union_le s₁ s₂
    omega
  have hsub : s₁ ∪ s₂ ⊆ s :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hne : (s \ (s₁ ∪ s₂)).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]; omega)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxs, hxnot⟩ := Finset.mem_sdiff.mp hx
  rw [Finset.mem_union, not_or] at hxnot
  refine ⟨x, hxs, ?_, ?_⟩
  · by_contra hgt; push Not at hgt; exact hxnot.1 (Finset.mem_filter.mpr ⟨hxs, hgt⟩)
  · by_contra hgt; push Not at hgt; exact hxnot.2 (Finset.mem_filter.mpr ⟨hxs, hgt⟩)

private lemma sparse_card_R1_bound {n : ℕ} (hn : 2 ≤ n) {K ε : ℝ} (hK : 0 < K)
    {R₁ : Finset (Finset (Fin n) × Finset (Fin n))} (hR₁_sub : R₁ ⊆ allSquares n)
    (hδ₁_le : symProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁).card) ≤ 4 * ε)
    (h4Kε : 4 * (K + 1) * ε ≤ 1 / 16)
    (hrel1 : ∀ σ ∈ allSquares n,
      symCondProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁.erase σ).card)
        (fun a b ↦ σ ∈ squareSystem a b) ≤
          symProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁).card) +
            K * ((R₁.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2))) :
    (R₁.card : ℝ) ≤ 8 * ε * (n : ℝ) ^ 3 := by
  classical
  let δ₁ := symProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁).card)
  let ρ₁ := (R₁.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)
  have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hρ₁_le : ρ₁ ≤ 4 * ε := by
    have hE := symExpect₂_card_inter_squareSystem hn hR₁_sub
    have hle : symExpect₂ (fun a b ↦ ((squareSystem a b ∩ R₁).card : ℝ)) ≤
        ((n / 2 : ℕ) : ℝ) * δ₁ := by
      dsimp only [δ₁]; rw [symProb₂_def, ← symExpect₂_smul]
      refine symExpect₂_mono fun a b ↦ ?_
      by_cases h : 0 < (squareSystem a b ∩ R₁).card
      · simp only [h, ↓reduceIte, mul_one]
        exact_mod_cast
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_squareSystem a b)
      · have h0 : (squareSystem a b ∩ R₁).card = 0 := by omega
        simp [h0]
    have hmul : ((n / 2 : ℕ) : ℝ) * ρ₁ =
        (R₁.card : ℝ) * (((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by dsimp [ρ₁]; ring
    rw [← hmul] at hE
    exact (le_of_mul_le_mul_left (hE.symm.trans_le hle) hhalf_pos).trans hδ₁_le
  have hsingle_ge : ∀ σ ∈ R₁,
      (1 : ℝ) / (2 * (n : ℝ) ^ 3) ≤ symProb₂ (fun a b ↦ squareSystem a b ∩ R₁ = {σ}) := by
    intro σ hσ
    have hev_eq : (fun a b ↦ squareSystem a b ∩ R₁ = {σ}) =
        fun a b ↦ ¬ (0 < (squareSystem a b ∩ R₁.erase σ).card) ∧ σ ∈ squareSystem a b := by
      ext a b; refine ⟨fun h ↦ ?_, fun ⟨h0, hmem⟩ ↦ ?_⟩
      · have hmem : σ ∈ squareSystem a b :=
          (Finset.mem_inter.mp (h ▸ Finset.mem_singleton_self σ)).1
        have hemp : squareSystem a b ∩ R₁.erase σ = ∅ := by
          ext τ; simp only [Finset.mem_inter, Finset.mem_erase, Finset.notMem_empty, iff_false]
          rintro ⟨h1, hne, h2⟩
          exact hne (Finset.mem_singleton.mp (h ▸ Finset.mem_inter.mpr ⟨h1, h2⟩))
        exact ⟨by simp [hemp], hmem⟩
      · have h0' : squareSystem a b ∩ R₁.erase σ = ∅ := Finset.card_eq_zero.mp (by omega)
        ext τ; simp only [Finset.mem_inter, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hmem, hσ⟩⟩
        by_contra hne
        exact Finset.notMem_empty τ
          (h0' ▸ Finset.mem_inter.mpr ⟨h1, Finset.mem_erase.mpr ⟨hne, h2⟩⟩)
    have hp_ge : (1 : ℝ) / (n : ℝ) ^ 3 ≤ symProb₂ (fun a b ↦ σ ∈ squareSystem a b) := by
      rw [symProb₂_mem_squareSystem hn (hR₁_sub hσ)]; exact inv_cube_le_single_square_prob hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hp_pos : 0 < symProb₂ (fun a b ↦ σ ∈ squareSystem a b) :=
      lt_of_lt_of_le (by positivity) hp_ge
    rw [hev_eq, symProb₂_not_and_eq _ _ hp_pos.ne']
    have hcond_le : symCondProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁.erase σ).card)
        (fun a b ↦ σ ∈ squareSystem a b) ≤ 1 / 2 := by
      have h1 := hrel1 σ (hR₁_sub hσ)
      have hKρ : K * ρ₁ ≤ K * (4 * ε) := mul_le_mul_of_nonneg_left hρ₁_le hK.le
      linarith
    calc (1 : ℝ) / (2 * (n : ℝ) ^ 3) = ((1 : ℝ) / (n : ℝ) ^ 3) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hp_ge (by linarith) (by norm_num) hp_pos.le
  have hsum_le : ∑ σ ∈ R₁, symProb₂ (fun a b ↦ squareSystem a b ∩ R₁ = {σ}) ≤ δ₁ := by
    dsimp only [δ₁]; simp_rw [symProb₂_def]; rw [← symExpect₂_sum]
    refine symExpect₂_mono fun a b ↦ ?_
    by_cases h : 0 < (squareSystem a b ∩ R₁).card
    · simp only [h, ↓reduceIte]
      by_cases h1 : ∃ σ₀ ∈ R₁, squareSystem a b ∩ R₁ = {σ₀}
      · obtain ⟨σ₀, hσ₀, heq⟩ := h1
        rw [Finset.sum_eq_single σ₀
          (fun σ _ hne ↦ by
            have hneq : squareSystem a b ∩ R₁ ≠ {σ} := fun e ↦
              hne (Finset.singleton_injective (e.symm.trans heq))
            simp [hneq])
          (fun hm ↦ absurd hσ₀ hm)]
        simp [heq]
      · push Not at h1
        rw [Finset.sum_eq_zero fun σ hσ ↦ by simp [h1 σ hσ]]; norm_num
    · simp only [h, ↓reduceIte]
      rw [Finset.sum_eq_zero fun σ _ ↦ by
        have hne : squareSystem a b ∩ R₁ ≠ {σ} := fun e ↦ by
          have := congrArg Finset.card e; simp at this; omega
        simp [hne]]
  have hcard_mul : (R₁.card : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) ^ 3)) ≤ 4 * ε := by
    calc (R₁.card : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) ^ 3))
        = ∑ _σ ∈ R₁, ((1 : ℝ) / (2 * (n : ℝ) ^ 3)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ R₁, symProb₂ (fun a b ↦ squareSystem a b ∩ R₁ = {σ}) :=
          Finset.sum_le_sum hsingle_ge
      _ ≤ δ₁ := hsum_le
      _ ≤ 4 * ε := hδ₁_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 3)] at hcard_mul
  linarith

private lemma sparse_card_R0_bound {n : ℕ} (hn12 : 12 ≤ n) {K ε : ℝ} (hK : 0 < K)
    {R₀ : Finset (Finset (Fin n) × Finset (Fin n))} (hR₀_sub : R₀ ⊆ allSquares n)
    (hδ₀_le : symProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ R₀).card) ≤ 4 * ε)
    (hK_half : 4 * K ≤ ((n / 2 : ℕ) : ℝ)) (h4Kε : 4 * (K + 1) * ε ≤ 1 / 16)
    (hε_2000 : ε ≤ 1 / 2000)
    (hrel2 : ∀ σ₁ ∈ allSquares n, ∀ σ₂ ∈ allSquares n, SquaresCompatible σ₁ σ₂ →
      symCondProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ ((R₀.erase σ₁).erase σ₂)).card)
        (fun a b ↦ σ₁ ∈ squareSystem a b ∧ σ₂ ∈ squareSystem a b) ≤
          symProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ R₀).card) +
            K * ((R₀.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2))) :
    (R₀.card : ℝ) ≤ 8 * (n : ℝ) ^ 3 := by
  classical
  let δ₀ := symProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ R₀).card)
  let ρ₀ := (R₀.card : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)
  have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hρ₀_le : ρ₀ ≤ 4 * ε + 1 / ((n / 2 : ℕ) : ℝ) := by
    have hE := symExpect₂_card_inter_squareSystem (by omega) hR₀_sub
    have hle : symExpect₂ (fun a b ↦ ((squareSystem a b ∩ R₀).card : ℝ)) ≤
        1 + ((n / 2 : ℕ) : ℝ) * δ₀ := by
      dsimp only [δ₀]
      rw [← symExpect₂_const (n := n) (1 : ℝ), symProb₂_def, ← symExpect₂_smul, ← symExpect₂_add]
      refine symExpect₂_mono fun a b ↦ ?_
      by_cases h : 1 < (squareSystem a b ∩ R₀).card
      · simp only [h, ↓reduceIte, mul_one]
        have hc : ((squareSystem a b ∩ R₀).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by
          exact_mod_cast
            (Finset.card_le_card Finset.inter_subset_left).trans_eq (card_squareSystem a b)
        linarith
      · have hc : ((squareSystem a b ∩ R₀).card : ℝ) ≤ 1 := by exact_mod_cast (by omega : _ ≤ 1)
        simp only [h, ↓reduceIte, mul_zero, add_zero]; exact hc
    have hmul : ((n / 2 : ℕ) : ℝ) * ρ₀ =
        (R₀.card : ℝ) * (((n / 2 : ℕ) : ℝ) / ((Nat.choose n 2 : ℝ) ^ 2)) := by dsimp [ρ₀]; ring
    rw [← hmul] at hE
    have h1 : ((n / 2 : ℕ) : ℝ) * ρ₀ ≤ ((n / 2 : ℕ) : ℝ) * (δ₀ + 1 / ((n / 2 : ℕ) : ℝ)) := by
      have hdiv : ((n / 2 : ℕ) : ℝ) * (1 / ((n / 2 : ℕ) : ℝ)) = 1 :=
        mul_one_div_cancel hhalf_pos.ne'
      linarith [hE.symm.trans_le hle]
    linarith [le_of_mul_le_mul_left h1 hhalf_pos]
  let CompatPairs := (R₀ ×ˢ R₀).filter fun p ↦ SquaresCompatible p.1 p.2
  have hpair_ge : ∀ p ∈ CompatPairs,
      (1 : ℝ) / (2 * (n : ℝ) ^ 6) ≤
        symProb₂ (fun a b ↦
          ¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
            (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)) := by
    intro p hp
    obtain ⟨hprod, hcompat⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    have hp_ge : (1 : ℝ) / (n : ℝ) ^ 6 ≤
        symProb₂ (fun a b ↦ p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b) := by
      rw [symProb₂_mem_squareSystem_two (hR₀_sub hp1) (hR₀_sub hp2) hcompat]
      exact inv_pow_six_le_two_square_prob hn12
    have hp_pos : 0 < symProb₂ (fun a b ↦ p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b) :=
      lt_of_lt_of_le (by positivity) hp_ge
    rw [symProb₂_not_and_eq _ _ hp_pos.ne']
    have hcond_le :
        symCondProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card)
          (fun a b ↦ p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b) ≤ 1 / 2 := by
      have h1 := hrel2 p.1 (hR₀_sub hp1) p.2 (hR₀_sub hp2) hcompat
      have hK_inv : K * (1 / ((n / 2 : ℕ) : ℝ)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ hhalf_pos]; linarith
      have hKρ : K * ρ₀ ≤ K * (4 * ε) + 1 / 4 := by
        have := mul_le_mul_of_nonneg_left hρ₀_le hK.le; linarith
      linarith
    calc (1 : ℝ) / (2 * (n : ℝ) ^ 6) = ((1 : ℝ) / (n : ℝ) ^ 6) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul hp_ge (by linarith) (by norm_num) hp_pos.le
  have hsum_le :
      (∑ p ∈ CompatPairs, symProb₂ (fun a b ↦
          ¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
            (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b))) ≤ 9 * δ₀ := by
    dsimp only [δ₀]; simp_rw [symProb₂_def]; rw [← symExpect₂_sum, ← symExpect₂_smul]
    refine symExpect₂_mono fun a b ↦ ?_
    let S := squareSystem a b ∩ R₀
    by_cases hgt : 1 < S.card
    · have hgt' : 1 < (squareSystem a b ∩ R₀).card := hgt
      simp only [hgt', ↓reduceIte, mul_one]
      by_cases hle3 : S.card ≤ 3
      · have hsub : (CompatPairs.filter fun p ↦
            ¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
              (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)) ⊆ S ×ˢ S := by
          intro p hp
          obtain ⟨hcp, _, hm1, hm2⟩ := Finset.mem_filter.mp hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hcp).1
          exact Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hm1, hp1⟩,
            Finset.mem_inter.mpr ⟨hm2, hp2⟩⟩
        have hcard9 : ((CompatPairs.filter fun p ↦
            ¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
              (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)).card : ℝ) ≤ 9 := by
          have hnat : (CompatPairs.filter fun p ↦
              ¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
                (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)).card ≤ 9 :=
            (Finset.card_le_card hsub).trans (by
              rw [Finset.card_product]; exact Nat.mul_le_mul hle3 hle3)
          exact_mod_cast hnat
        rw [Finset.card_filter, Nat.cast_sum] at hcard9
        refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans_le hcard9
        split_ifs <;> simp
      · have hge4 : 4 ≤ S.card := by omega
        rw [Finset.sum_eq_zero fun p _ ↦ ?_]
        · norm_num
        · have hfalse : ¬ (¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
              (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)) := by
            rintro ⟨hle1, _, _⟩
            have hsub_s : S ⊆ (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)) ∪ {p.1, p.2} := by
              intro x hx
              obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
              by_cases h1 : x = p.1
              · simp [h1]
              · by_cases h2 : x = p.2
                · simp [h2]
                · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
                    ⟨hx1, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx2⟩⟩⟩)
            have hc := (Finset.card_le_card hsub_s).trans (Finset.card_union_le _ _)
            have hc2 : ({p.1, p.2} : Finset _).card ≤ 2 := Finset.card_le_two
            omega
          simp only [hfalse, ↓reduceIte]
    · have hngt' : ¬ (1 < (squareSystem a b ∩ R₀).card) := hgt
      simp only [hngt', ↓reduceIte, mul_zero]
      rw [Finset.sum_eq_zero fun p hp ↦ ?_]
      have hfalse : ¬ (¬ (1 < (squareSystem a b ∩ ((R₀.erase p.1).erase p.2)).card) ∧
          (p.1 ∈ squareSystem a b ∧ p.2 ∈ squareSystem a b)) := by
        rintro ⟨_, hm1, hm2⟩
        obtain ⟨hprod, hcompat⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
        have hne : p.1 ≠ p.2 := hcompat.ne_of_mem (hR₀_sub hp1)
        have hsub : ({p.1, p.2} : Finset _) ⊆ S := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hm1, hp1⟩
          · exact Finset.mem_inter.mpr ⟨hm2, hp2⟩
        have hc := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc; omega
      simp only [hfalse, ↓reduceIte]
  have hP_upper : (CompatPairs.card : ℝ) ≤ 72 * ε * (n : ℝ) ^ 6 := by
    have hmul : (CompatPairs.card : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) ^ 6)) ≤ 36 * ε := by
      calc (CompatPairs.card : ℝ) * ((1 : ℝ) / (2 * (n : ℝ) ^ 6))
          = ∑ _p ∈ CompatPairs, ((1 : ℝ) / (2 * (n : ℝ) ^ 6)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hpair_ge
        _ ≤ 9 * δ₀ := hsum_le
        _ ≤ 36 * ε := by linarith
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ) ^ 6)] at hmul
    linarith
  have hP_lower : (R₀.card : ℝ) * ((R₀.card : ℝ) - 4 * (n : ℝ) ^ 3) ≤ (CompatPairs.card : ℝ) := by
    have hsum_P : (CompatPairs.card : ℝ) =
        ∑ σ₁ ∈ R₀, ((R₀.filter fun σ₂ ↦ SquaresCompatible σ₁ σ₂).card : ℝ) := by
      have hnat : CompatPairs.card =
          ∑ σ₁ ∈ R₀, (R₀.filter fun σ₂ ↦ SquaresCompatible σ₁ σ₂).card := by
        simp only [CompatPairs, Finset.card_filter, Finset.sum_product]
      exact_mod_cast hnat
    rw [hsum_P]
    calc (R₀.card : ℝ) * ((R₀.card : ℝ) - 4 * (n : ℝ) ^ 3)
        = ∑ _σ₁ ∈ R₀, ((R₀.card : ℝ) - 4 * (n : ℝ) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ₁ ∈ R₀, ((R₀.filter fun σ₂ ↦ SquaresCompatible σ₁ σ₂).card : ℝ) := by
          refine Finset.sum_le_sum fun σ₁ hσ₁ ↦ ?_
          have hsub_u : R₀ ⊆ (R₀.filter fun σ₂ ↦ SquaresCompatible σ₁ σ₂) ∪
              (R₀.filter fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂) := fun x hx ↦ by
            by_cases hc : SquaresCompatible σ₁ x
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hc⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hc⟩)
          have hpart := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
          have hinc_le : (R₀.filter fun σ₂ ↦ ¬ SquaresCompatible σ₁ σ₂).card ≤ 4 * n ^ 3 :=
            (Finset.card_le_card (Finset.filter_subset_filter _ hR₀_sub)).trans
              (card_incompatible_le (hR₀_sub hσ₁))
          have hr : (R₀.card : ℝ) ≤
              ((R₀.filter fun σ₂ ↦ SquaresCompatible σ₁ σ₂).card : ℝ) + 4 * (n : ℝ) ^ 3 := by
            exact_mod_cast (show R₀.card ≤ _ + 4 * n ^ 3 by omega)
          linarith
  by_contra hgt; push Not at hgt
  have h1 : 32 * (n : ℝ) ^ 6 < (R₀.card : ℝ) * ((R₀.card : ℝ) - 4 * (n : ℝ) ^ 3) := by
    have hpow6 : (n : ℝ) ^ 6 = ((n : ℝ) ^ 3) ^ 2 := by ring
    nlinarith [pow_pos hn_pos 3]
  have h2 : 72 * ε * (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 6 := by nlinarith [pow_pos hn_pos 6]
  have hn6_pos : (0 : ℝ) < (n : ℝ) ^ 6 := pow_pos hn_pos 6
  linarith

private lemma sparse_from_pivot {n : ℕ} [NeZero n] {f : Equiv.Perm (Fin n) → ℝ}
    {c : Fin n → Fin n → ℝ} {ε : ℝ} (hc_eq : ∀ π, f π = ∑ i, ∑ j, c i j * permCoord i j π)
    (hclose : IsCloseToBooleanL0 ε f) (hε_2000 : ε ≤ 1 / 2000)
    (i₁ j₁ : Fin n)
    (hcnt₁ : ((Finset.univ.filter fun q : Fin n × Fin n ↦
        rectMinor c i₁ q.1 j₁ q.2 ≠ -1 ∧ rectMinor c i₁ q.1 j₁ q.2 ≠ 0 ∧
        rectMinor c i₁ q.1 j₁ q.2 ≠ 1).card : ℝ) ≤ 384 * ε * (n : ℝ))
    (hcnt₀ : ((Finset.univ.filter fun q : Fin n × Fin n ↦
        rectMinor c i₁ q.1 j₁ q.2 ≠ 0).card : ℝ) ≤ 384 * (n : ℝ)) :
    ∃ (e : ℤ) (eMat : Fin n → Fin n → ℤ),
      (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) ∧
      ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
        384 * (n : ℝ) ∧
      let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
        (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
      symProb (fun π ↦ f π ≠ g π) ≤ 384 * ε ∧
      symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ 385 * ε := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let eReal : ℝ := -(n : ℝ) * c i₁ j₁ + (∑ j : Fin n, c i₁ j) + (∑ i : Fin n, c i j₁)
  let eMat : Fin n → Fin n → ℤ := fun i j ↦
    if rectMinor c i₁ i j₁ j = -1 then -1
    else if rectMinor c i₁ i j₁ j = 1 then 1
    else 0
  let gReal : Equiv.Perm (Fin n) → ℝ := fun π ↦
    eReal + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
  have heMat_vals : ∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1 := fun i j ↦ by
    dsimp [eMat]; split_ifs <;> simp
  have heMat_card : ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
      384 * (n : ℝ) := by
    have hsub : (Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0) ⊆
        Finset.univ.filter fun q : Fin n × Fin n ↦ rectMinor c i₁ q.1 j₁ q.2 ≠ 0 := by
      intro p hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦ (Finset.mem_filter.mp hp).2 ?_⟩
      dsimp only [eMat]; rw [h0]; norm_num
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans hcnt₀
  let BadPairs : Finset (Fin n × Fin n) := Finset.univ.filter fun q : Fin n × Fin n ↦
    rectMinor c i₁ q.1 j₁ q.2 ≠ -1 ∧ rectMinor c i₁ q.1 j₁ q.2 ≠ 0 ∧
    rectMinor c i₁ q.1 j₁ q.2 ≠ 1
  have hprob_diff : symProb (fun π ↦ f π ≠ gReal π) ≤ 384 * ε := by
    rw [symProb_def]
    refine (symExpect_mono fun π ↦ ?_).trans
      ((symExpect_cosetSum BadPairs).le.trans ((div_le_iff₀ hn_pos).mpr hcnt₁))
    split_ifs with hne
    · have hex : ∃ i : Fin n, (i, π i) ∈ BadPairs := by
        by_contra hall; push Not at hall
        apply hne
        rw [hc_eq π, sum_permCoord_eq_pivot_rectMinor c i₁ j₁ π]
        dsimp only [gReal, eReal]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : π i = j
        · subst hij
          have hnotbad := hall i
          simp only [BadPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
            not_not] at hnotbad
          rcases hnotbad with h | h | h
          · dsimp only [eMat]; rw [h]; norm_num
          · dsimp only [eMat]; rw [h]; norm_num
          · dsimp only [eMat]; rw [h]; norm_num
        · simp [permCoord_of_ne hij]
      obtain ⟨i₀, hi₀⟩ := hex
      rw [cosetSum_apply]
      calc (1 : ℝ) = permCoord i₀ (π i₀) π := (permCoord_apply_self i₀ π).symm
        _ ≤ ∑ p ∈ BadPairs, permCoord p.1 p.2 π :=
            Finset.single_le_sum (f := fun p : Fin n × Fin n ↦ permCoord p.1 p.2 π)
              (fun p _ ↦ by
                rcases isBooleanValued_iff.mp (isBooleanValued_permCoord p.1 p.2) π with h | h <;>
                  linarith) hi₀
    · rw [cosetSum_apply]
      exact Finset.sum_nonneg fun p _ ↦ by
        rcases isBooleanValued_iff.mp (isBooleanValued_permCoord p.1 p.2) π with h | h <;>
          linarith
  have hprob_bad : symProb (fun π ↦ gReal π ≠ 0 ∧ gReal π ≠ 1) ≤ 385 * ε := by
    have h1 : symProb (fun π ↦ gReal π ≠ 0 ∧ gReal π ≠ 1) ≤
        symProb (fun π ↦ (f π ≠ 0 ∧ f π ≠ 1) ∨ f π ≠ gReal π) :=
      symProb_mono fun π ⟨hg0, hg1⟩ ↦ by
        by_cases h : f π = gReal π
        · exact Or.inl ⟨h ▸ hg0, h ▸ hg1⟩
        · exact Or.inr h
    have h2 := symProb_or_le (fun π ↦ f π ≠ 0 ∧ f π ≠ 1) (fun π ↦ f π ≠ gReal π)
    have h3 := isCloseToBooleanL0_iff.mp hclose
    linarith
  have hex_good : ∃ π₀ : Equiv.Perm (Fin n), gReal π₀ = 0 ∨ gReal π₀ = 1 := by
    by_contra hall; push Not at hall
    have hprob1 : symProb (fun π ↦ gReal π ≠ 0 ∧ gReal π ≠ 1) = 1 := by
      rw [symProb_def, ← symExpect_const (α := Fin n) (1 : ℝ)]
      congr 1; ext π; simp [hall π]
    linarith
  obtain ⟨π₀, hπ₀⟩ := hex_good
  let S : ℤ := ∑ i : Fin n, eMat i (π₀ i)
  have hsum_π₀ : (∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π₀) = (S : ℝ) := by
    have hrow : ∀ i : Fin n, (∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π₀) =
        (eMat i (π₀ i) : ℝ) := fun i ↦ by
      rw [Finset.sum_eq_single (π₀ i) (fun j _ hj ↦ by simp [permCoord_of_ne hj.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), permCoord_apply_self, mul_one]
    simp_rw [hrow, S, Int.cast_sum]
  have he_int : ∃ e : ℤ, (e : ℝ) = eReal := by
    dsimp only [gReal] at hπ₀; rw [hsum_π₀] at hπ₀
    rcases hπ₀ with h0 | h1
    · exact ⟨-S, by push_cast; linarith⟩
    · exact ⟨1 - S, by push_cast; linarith⟩
  obtain ⟨e, he_eq⟩ := he_int
  refine ⟨e, eMat, heMat_vals, heMat_card, ?_, ?_⟩
  · dsimp only; simp_rw [he_eq]; exact hprob_diff
  · dsimp only; simp_rw [he_eq]; exact hprob_bad

/-- **Section 3.3 Sparse Representation Lemma (`lem:L0-sparse`)**: every linear function
$f : S_n \to \mathbb{R}$ ($n \ge 1$) satisfying $\Pr[f \notin \{0, 1\}] \le \varepsilon$ is
$O(\varepsilon)$-close in $L_0$ to a sparse integer-offset $\{-1, 0, 1\}$-linear function
$g(\pi) = e + \sum_{i, j} e_{i, j} x_{i, j}(\pi)$ with at most $O(n)$ nonzero coefficients
$e_{i, j}$, which itself satisfies $\Pr[g \notin \{0, 1\}] \le O(\varepsilon)$. -/
theorem lem_l0_sparse :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
        IsPermLinear f → IsCloseToBooleanL0 ε f →
        ∃ (e : ℤ) (eMat : Fin n → Fin n → ℤ),
          (∀ i j : Fin n, eMat i j = -1 ∨ eMat i j = 0 ∨ eMat i j = 1) ∧
          ((Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0).card : ℝ) ≤
            C₁ * (n : ℝ) ∧
          let g : Equiv.Perm (Fin n) → ℝ := fun π ↦
            (e : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π
          symProb (fun π ↦ f π ≠ g π) ≤ C₂ * ε ∧
          symProb (fun π ↦ g π ≠ 0 ∧ g π ≠ 1) ≤ C₂ * ε := by
  classical
  obtain ⟨K, hK, hrel⟩ := lem_l0_relative
  let N : ℕ := max 12 (Nat.ceil (16 * K))
  let ε₀ : ℝ := min (1 / (64 * (K + 1))) (min (1 / ((N.factorial : ℝ) + 1)) (1 / 2000))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  let C₁ : ℝ := 384
  let C₂ : ℝ := max 385 (1 / ε₀)
  refine ⟨C₁, C₂, by norm_num [C₁], lt_of_lt_of_le (by norm_num) (le_max_left 385 _), ?_⟩
  intro n _ f ε hlin hclose
  have hε_nn : 0 ≤ ε := hclose.nonneg
  have hC₂_ge1 : 1 / ε₀ ≤ C₂ := le_max_right _ _
  have hC₂_ge385 : (385 : ℝ) ≤ C₂ := le_max_left _ _
  -- Case 1: large ε ≥ ε₀, take g = 0.
  by_cases hε_large : ε₀ ≤ ε
  · refine ⟨0, fun _ _ ↦ 0, fun _ _ ↦ Or.inr (Or.inl rfl), ?_, ?_, ?_⟩
    · simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hle1 : symProb (fun π ↦ f π ≠ (0 : ℝ)) ≤ 1 := symProb_le_one _
      have h1le : (1 : ℝ) ≤ C₂ * ε := by
        have h1 : (1 : ℝ) = (1 / ε₀) * ε₀ := by field_simp [hε₀_pos.ne']
        nlinarith
      simpa using hle1.trans h1le
    · have h0 : symProb (fun _ : Equiv.Perm (Fin n) ↦ (0 : ℝ) ≠ 0 ∧ (0 : ℝ) ≠ 1) = 0 := by
        rw [symProb_def]; simp
      have hC₂_pos : (0 : ℝ) < C₂ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 385) hC₂_ge385
      simpa [h0] using mul_nonneg hC₂_pos.le hε_nn
  push Not at hε_large
  -- Case 2: small n < N and ε < ε₀ < 1 / N!, so f is Boolean; apply EFP.
  by_cases hn_small : n < N
  · have hbool : IsBooleanValued f := by
      refine isBooleanValued_iff.mpr fun π ↦ ?_
      by_contra hnot; push Not at hnot
      have hcard_pos : 1 ≤ (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
          f σ ≠ 0 ∧ f σ ≠ 1).card :=
        Finset.card_pos.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      have hprob_ge : (1 : ℝ) / (n.factorial : ℝ) ≤ symProb (fun σ ↦ f σ ≠ 0 ∧ f σ ≠ 1) := by
        rw [symProb_eq_card_filter_div, Fintype.card_eq_nat_card, Nat.card_eq_fintype_card,
          Fintype.card_perm, Fintype.card_fin]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have hcard_pos_r :
            (1 : ℝ) ≤ ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
              f σ ≠ 0 ∧ f σ ≠ 1).card : ℝ) := by exact_mod_cast hcard_pos
        convert hcard_pos_r
      have hfac_le : (n.factorial : ℝ) ≤ (N.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hn_small.le
      have hε_lt_fac : ε < 1 / ((N.factorial : ℝ) + 1) :=
        hε_large.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hinv_lt : (1 : ℝ) / ((N.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) := by
        have hpos1 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        rw [div_lt_div_iff₀ (by positivity) hpos1]; linarith
      have := isCloseToBooleanL0_iff.mp hclose
      linarith
    have hdict : IsPermDictator f := thm_efp hbool hlin
    obtain ⟨𝒞, h𝒞_fam, h𝒞_eq⟩ :=
      IsPermDictator.exists_isEpsDisjointCosetFamily hdict (L := 1) le_rfl hε_nn
    let eMat : Fin n → Fin n → ℤ := fun i j ↦ if (i, j) ∈ 𝒞 then 1 else 0
    have hg_eq : ∀ π : Equiv.Perm (Fin n),
        ((0 : ℤ) : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π = f π := by
      intro π
      rw [h𝒞_eq, cosetSum_apply, Int.cast_zero, zero_add, ← Fintype.sum_prod_type']
      have hite : ∀ p : Fin n × Fin n,
          (eMat p.1 p.2 : ℝ) * permCoord p.1 p.2 π =
            if p ∈ 𝒞 then permCoord p.1 p.2 π else 0 := fun p ↦ by
        dsimp [eMat]; split_ifs <;> simp
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter]
    refine ⟨0, eMat, fun i j ↦ by dsimp [eMat]; split_ifs <;> simp, ?_, ?_, ?_⟩
    · have hfilt_eq : (Finset.univ.filter fun p : Fin n × Fin n ↦ eMat p.1 p.2 ≠ 0) = 𝒞 := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, eMat]
        split_ifs with h <;> simp [h]
      rw [hfilt_eq]
      have hcard_le := (isEpsDisjointCosetFamily_iff.mp h𝒞_fam).2.2.1
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      dsimp [C₁]; linarith
    · have h0 : symProb (fun π ↦ f π ≠
          ((0 : ℤ) : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) = 0 := by
        rw [symProb_def, ← symExpect_const (α := Fin n) (0 : ℝ)]
        congr 1; ext π; rw [hg_eq π]; simp
      rw [h0]; exact mul_nonneg (by linarith) hε_nn
    · have h0 : symProb (fun π ↦
          (((0 : ℤ) : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) ≠ 0 ∧
          (((0 : ℤ) : ℝ) + ∑ i : Fin n, ∑ j : Fin n, (eMat i j : ℝ) * permCoord i j π) ≠ 1) =
          0 := by
        rw [symProb_def, ← symExpect_const (α := Fin n) (0 : ℝ)]
        congr 1; ext π; rw [hg_eq π]
        rcases isBooleanValued_iff.mp hbool π with h | h <;> simp [h]
      rw [h0]; exact mul_nonneg (by linarith) hε_nn
  -- Case 3: main regime n ≥ N ≥ 12 and ε < ε₀.
  push Not at hn_small
  have hn12 : 12 ≤ n := le_trans (le_max_left 12 _) hn_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_half : 4 * K ≤ ((n / 2 : ℕ) : ℝ) := by
    have h16K : 16 * K ≤ (n : ℝ) :=
      (Nat.le_ceil (16 * K)).trans (by exact_mod_cast (le_max_right 12 _).trans hn_small)
    have hhalf_ge : ((n : ℝ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n - 1 ≤ 2 * (n / 2) := by omega
      have hr : ((n - 1 : ℕ) : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hr; linarith
    have hn_ge12 : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    nlinarith
  have hε_K : ε ≤ 1 / (64 * (K + 1)) := hε_large.le.trans (min_le_left _ _)
  have hε_2000 : ε ≤ 1 / 2000 :=
    hε_large.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h4Kε : 4 * (K + 1) * ε ≤ 1 / 16 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * (K + 1))).mp hε_K; linarith
  obtain ⟨c, hc_eq⟩ := isPermLinear_iff.mp hlin
  let isNZ (σ : Finset (Fin n) × Finset (Fin n)) : Prop :=
    ∃ a₁ ∈ σ.1, ∃ a₂ ∈ σ.1, ∃ b₁ ∈ σ.2, ∃ b₂ ∈ σ.2,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ rectMinor c a₁ a₂ b₁ b₂ ≠ 0
  let isBadM (σ : Finset (Fin n) × Finset (Fin n)) : Prop :=
    ∃ a₁ ∈ σ.1, ∃ a₂ ∈ σ.1, ∃ b₁ ∈ σ.2, ∃ b₂ ∈ σ.2,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ rectMinor c a₁ a₂ b₁ b₂ ≠ -1 ∧
      rectMinor c a₁ a₂ b₁ b₂ ≠ 0 ∧ rectMinor c a₁ a₂ b₁ b₂ ≠ 1
  have hisNZ_pair : ∀ {a₁ a₂ b₁ b₂ : Fin n}, a₁ ≠ a₂ → b₁ ≠ b₂ →
      (isNZ ({a₁, a₂}, {b₁, b₂}) ↔ rectMinor c a₁ a₂ b₁ b₂ ≠ 0) := by
    intro a₁ a₂ b₁ b₂ ha hb
    refine ⟨?_, fun h ↦ ⟨a₁, by simp, a₂, by simp, b₁, by simp, b₂, by simp, ha, hb, h⟩⟩
    rintro ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu, hv, hne⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂ hv₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    all_goals try exact absurd rfl hu
    all_goals try exact absurd rfl hv
    · exact hne
    · rw [rectMinor_swap_right] at hne; exact fun h ↦ hne (by simp [h])
    · rw [rectMinor_swap_left] at hne; exact fun h ↦ hne (by simp [h])
    · rw [rectMinor_swap_left, rectMinor_swap_right] at hne; exact fun h ↦ hne (by simp [h])
  have hisBadM_pair : ∀ {a₁ a₂ b₁ b₂ : Fin n}, a₁ ≠ a₂ → b₁ ≠ b₂ →
      (isBadM ({a₁, a₂}, {b₁, b₂}) ↔
        rectMinor c a₁ a₂ b₁ b₂ ≠ -1 ∧ rectMinor c a₁ a₂ b₁ b₂ ≠ 0 ∧
        rectMinor c a₁ a₂ b₁ b₂ ≠ 1) := by
    intro a₁ a₂ b₁ b₂ ha hb
    refine ⟨?_, fun h ↦ ⟨a₁, by simp, a₂, by simp, b₁, by simp, b₂, by simp, ha, hb, h⟩⟩
    rintro ⟨u₁, hu₁, u₂, hu₂, v₁, hv₁, v₂, hv₂, hu, hv, hm1, h0, h1⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁ hu₂ hv₁ hv₂
    rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl <;>
      rcases hv₁ with rfl | rfl <;> rcases hv₂ with rfl | rfl
    all_goals try exact absurd rfl hu
    all_goals try exact absurd rfl hv
    · exact ⟨hm1, h0, h1⟩
    · rw [rectMinor_swap_right] at hm1 h0 h1
      exact ⟨fun h ↦ h1 (by linarith), fun h ↦ h0 (by linarith), fun h ↦ hm1 (by linarith)⟩
    · rw [rectMinor_swap_left] at hm1 h0 h1
      exact ⟨fun h ↦ h1 (by linarith), fun h ↦ h0 (by linarith), fun h ↦ hm1 (by linarith)⟩
    · rw [rectMinor_swap_left, rectMinor_swap_right] at hm1 h0 h1
      exact ⟨fun h ↦ hm1 (by linarith), fun h ↦ h0 (by linarith), fun h ↦ h1 (by linarith)⟩
  let R₀ : Finset (Finset (Fin n) × Finset (Fin n)) := (allSquares n).filter isNZ
  let R₁ : Finset (Finset (Fin n) × Finset (Fin n)) := (allSquares n).filter isBadM
  have hR₀_sub : R₀ ⊆ allSquares n := Finset.filter_subset _ _
  have hR₁_sub : R₁ ⊆ allSquares n := Finset.filter_subset _ _
  let εSys (a b : Equiv.Perm (Fin n)) : ℝ :=
    cubeProb (fun x ↦ f (cubeEmbed a b x) ≠ 0 ∧ f (cubeEmbed a b x) ≠ 1)
  have hE_εSys : symExpect₂ εSys ≤ ε := by
    dsimp only [εSys]
    rw [symExpect₂_def, symProb_cubeEmbed (P := fun π ↦ f π ≠ 0 ∧ f π ≠ 1)]
    exact isCloseToBooleanL0_iff.mp hclose
  let BadSys (a b : Equiv.Perm (Fin n)) : Prop := 1 / 4 ≤ εSys a b
  have hBadSys_prob : symProb₂ BadSys ≤ 4 * ε := by
    have hpt : ∀ a b,
        (1 / 4 : ℝ) * (by classical exact if BadSys a b then 1 else 0) ≤ εSys a b :=
      fun a b ↦ by
        by_cases h : BadSys a b
        · simp only [h, ↓reduceIte, mul_one]; exact h
        · simp only [h, ↓reduceIte, mul_zero]; exact cubeProb_nonneg _
    have h1 := symExpect₂_mono hpt
    rw [symExpect₂_smul] at h1
    have h2 : (1 / 4 : ℝ) * symProb₂ BadSys ≤ ε := by rw [symProb₂_def]; exact h1.trans hE_εSys
    linarith
  have hfkn_sys : ∀ a b : Equiv.Perm (Fin n), ¬ BadSys a b →
      (squareSystem a b ∩ R₁).card = 0 ∧ (squareSystem a b ∩ R₀).card ≤ 1 := by
    intro a b hgood
    have hlt : εSys a b < 1 / 4 := not_le.mp hgood
    let slopes : Fin (n / 2) → ℝ := fun t ↦
      rectMinor c (a ⟨2 * t.1, by omega⟩) (a ⟨2 * t.1 + 1, by omega⟩)
        (b ⟨2 * t.1, by omega⟩) (b ⟨2 * t.1 + 1, by omega⟩)
    have hcomp : ∀ x : Fin (n / 2) → Bool,
        f (cubeEmbed a b x) =
          cubeEmbedOffset c a b + ∑ t : Fin (n / 2), slopes t * cubeCoord01 t x :=
      fun x ↦ by rw [hc_eq, linear_comp_cubeEmbed]
    have hprob_lt : cubeProb (fun x ↦
        (cubeEmbedOffset c a b + ∑ t : Fin (n / 2), slopes t * cubeCoord01 t x) ≠ 0 ∧
        (cubeEmbedOffset c a b + ∑ t : Fin (n / 2), slopes t * cubeCoord01 t x) ≠ 1) < 1 / 4 := by
      simpa only [← hcomp] using hlt
    obtain ⟨_, hmem_vals, hcard_nz⟩ := fkn_cube_l0 (cubeEmbedOffset c a b) slopes hprob_lt
    have hslot_ne : ∀ t : Fin (n / 2),
        a ⟨2 * t.1, by omega⟩ ≠ a ⟨2 * t.1 + 1, by omega⟩ ∧
        b ⟨2 * t.1, by omega⟩ ≠ b ⟨2 * t.1 + 1, by omega⟩ := fun t ↦ by
      have hne : (⟨2 * t.1, by omega⟩ : Fin n) ≠ ⟨2 * t.1 + 1, by omega⟩ := fun e ↦ by
        have := Fin.mk.inj e; omega
      exact ⟨a.injective.ne hne, b.injective.ne hne⟩
    constructor
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hsys, hR1⟩ := Finset.mem_inter.mp hσ
      obtain ⟨t, rfl⟩ := mem_squareSystem_iff.mp hsys
      have hbm := (Finset.mem_filter.mp hR1).2
      rw [pairSlot_def, hisBadM_pair (hslot_ne t).1 (hslot_ne t).2] at hbm
      rcases hmem_vals t with h | h | h
      · exact hbm.1 h
      · exact hbm.2.1 h
      · exact hbm.2.2 h
    · have hsub : squareSystem a b ∩ R₀ ⊆
          (Finset.univ.filter fun t : Fin (n / 2) ↦ slopes t ≠ 0).image (pairSlot a b) := by
        intro σ hσ
        obtain ⟨hsys, hR0⟩ := Finset.mem_inter.mp hσ
        obtain ⟨t, rfl⟩ := mem_squareSystem_iff.mp hsys
        have hnz := (Finset.mem_filter.mp hR0).2
        rw [pairSlot_def, hisNZ_pair (hslot_ne t).1 (hslot_ne t).2] at hnz
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hcard_nz)
  have hδ₁_le : symProb₂ (fun a b ↦ 0 < (squareSystem a b ∩ R₁).card) ≤ 4 * ε :=
    (symProb₂_mono fun a b h ↦ by by_contra hg; have := (hfkn_sys a b hg).1; omega).trans
      hBadSys_prob
  have hδ₀_le : symProb₂ (fun a b ↦ 1 < (squareSystem a b ∩ R₀).card) ≤ 4 * ε :=
    (symProb₂_mono fun a b h ↦ by by_contra hg; have := (hfkn_sys a b hg).2; omega).trans
      hBadSys_prob
  have hR₁_card := sparse_card_R1_bound (by omega) hK hR₁_sub hδ₁_le h4Kε
    (hrel n (by omega) R₁ hR₁_sub 0).1
  have hR₀_card := sparse_card_R0_bound hn12 hK hR₀_sub hδ₀_le hK_half h4Kε hε_2000
    (hrel n (by omega) R₀ hR₀_sub 1).2
  let cnt₁ (p : Fin n × Fin n) : ℝ :=
    ((Finset.univ.filter fun q : Fin n × Fin n ↦
      rectMinor c p.1 q.1 p.2 q.2 ≠ -1 ∧ rectMinor c p.1 q.1 p.2 q.2 ≠ 0 ∧
      rectMinor c p.1 q.1 p.2 q.2 ≠ 1).card : ℝ)
  let cnt₀ (p : Fin n × Fin n) : ℝ :=
    ((Finset.univ.filter fun q : Fin n × Fin n ↦ rectMinor c p.1 q.1 p.2 q.2 ≠ 0).card : ℝ)
  have hsum₁ : ∑ p : Fin n × Fin n, cnt₁ p ≤ 128 * ε * (n : ℝ) ^ 3 := by
    have h := sum_pivot_minor_count_le hR₁_sub
      (fun i₁ i₂ j₁ j₂ ↦ rectMinor c i₁ i₂ j₁ j₂ ≠ -1 ∧ rectMinor c i₁ i₂ j₁ j₂ ≠ 0 ∧
        rectMinor c i₁ i₂ j₁ j₂ ≠ 1)
      (fun i₁ i₂ j₁ j₂ h ↦ by
        have hi : i₁ ≠ i₂ := fun e ↦ h.2.1 (e ▸ rectMinor_self_left c i₁ j₁ j₂)
        have hj : j₁ ≠ j₂ := fun e ↦ h.2.1 (e ▸ rectMinor_self_right c i₁ i₂ j₁)
        exact Finset.mem_filter.mpr ⟨mem_allSquares_iff.mpr
          ⟨Finset.card_pair hi, Finset.card_pair hj⟩, (hisBadM_pair hi hj).mpr h⟩)
    linarith
  have hsum₀ : ∑ p : Fin n × Fin n, cnt₀ p ≤ 128 * (n : ℝ) ^ 3 := by
    have h := sum_pivot_minor_count_le hR₀_sub
      (fun i₁ i₂ j₁ j₂ ↦ rectMinor c i₁ i₂ j₁ j₂ ≠ 0)
      (fun i₁ i₂ j₁ j₂ h ↦ by
        have hi : i₁ ≠ i₂ := fun e ↦ h (e ▸ rectMinor_self_left c i₁ j₁ j₂)
        have hj : j₁ ≠ j₂ := fun e ↦ h (e ▸ rectMinor_self_right c i₁ i₂ j₁)
        exact Finset.mem_filter.mpr ⟨mem_allSquares_iff.mpr
          ⟨Finset.card_pair hi, Finset.card_pair hj⟩, (hisNZ_pair hi hj).mpr h⟩)
    linarith
  have huniv_ne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  obtain ⟨⟨i₁, j₁⟩, _, hcnt₁_raw, hcnt₀_raw⟩ := exists_simultaneous_pigeonhole huniv_ne
    (fun p _ ↦ Nat.cast_nonneg _) (fun p _ ↦ Nat.cast_nonneg _) hsum₁ hsum₀
  have hcard_univ : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
    simp [sq]
  rw [hcard_univ] at hcnt₁_raw hcnt₀_raw
  have hcnt₁ : cnt₁ (i₁, j₁) ≤ 384 * ε * (n : ℝ) :=
    le_of_mul_le_mul_left (by linarith [show (n : ℝ) ^ 2 * (384 * ε * (n : ℝ)) =
      3 * (128 * ε * (n : ℝ) ^ 3) by ring]) (sq_pos_of_pos hn_pos)
  have hcnt₀ : cnt₀ (i₁, j₁) ≤ 384 * (n : ℝ) :=
    le_of_mul_le_mul_left (by linarith [show (n : ℝ) ^ 2 * (384 * (n : ℝ)) =
      3 * (128 * (n : ℝ) ^ 3) by ring]) (sq_pos_of_pos hn_pos)
  obtain ⟨e, eMat, hvals, hcard, hdiff, hbad⟩ :=
    sparse_from_pivot hc_eq hclose hε_2000 i₁ j₁ hcnt₁ hcnt₀
  exact ⟨e, eMat, hvals, hcard, hdiff.trans (by nlinarith), hbad.trans (by nlinarith)⟩

end SparseRepresentation

end Papers.arxiv_2107_07833
