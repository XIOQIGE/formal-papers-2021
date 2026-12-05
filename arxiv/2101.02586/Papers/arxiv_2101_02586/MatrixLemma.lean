module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod F. Lev, Janos Nagy, Peter Pal
   Pach, "Sum-full sets are not zero-sum-free", arXiv:2101.02586 (v2),
   https://arxiv.org/abs/2101.02586. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02586.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int

/-!
# Matrix Lemma for Row-Sum-One Matrices

This module proves the integer matrix lemma at the heart of *Sum-full sets are not zero-sum-free*
(`main.tex`). For every `n > 0` and every `n × n` integer matrix
`M` in `ℳ_n` (`IsRowSumOneDiagGeNegOne`, i.e., diagonal entries `≥ -1`, off-diagonal entries `≥ 0`,
and all row sums equal to `1`), there exist nonzero vectors `u, v ∈ {0, 1}^n` such that
`Mᵀ *ᵥ u = v` — equivalently, a nonempty subset `I` of rows of `M` whose column sums all lie in
`{0, 1}` and are not identically zero.

## Main declarations

All declarations live in `namespace Papers.arxiv_2101_02586`:

* `not_exists_zeroOne_mulVec_transpose_fin_zero`: counterexample at `n = 0` showing that the
  unique `0 × 0` integer matrix belongs to `ℳ_0` while admitting no nonzero vectors `u, v`.
* `exists_zeroOne_mulVec_transpose_iff`: equivalence between the `(u, v)` vector formulation
  `Mᵀ *ᵥ u = v` with `u, v ∈ {0, 1}^n \ {0}` and the nonempty row-subset sum formulation.
* `IsRowSumOneDiagGeNegOne.exists_nonempty_finset_sum_zeroOne`: existence of a nonempty row subset
  `I : Finset (Fin n)` with column sums in `{0, 1}` and at least one column sum `1`, assuming
  `0 < n`.
* `IsRowSumOneDiagGeNegOne.exists_zeroOne_mulVec_transpose`: existence of nonzero
  `u, v ∈ {0, 1}^n` with `Mᵀ *ᵥ u = v` for any `M ∈ ℳ_n` with `0 < n`.
* `isRowSumOneDiagGeNegOne_case4_witness`: concrete `4 × 4` Case 4 witness in `ℳ_4` with all
  diagonal entries `-1`, an off-diagonal column sum equal to `1`, and explicit `{0, 1}` vectors
  `u = ![0, 1, 1, 0]`, `v = ![1, 1, 0, 0]` satisfying `Mᵀ *ᵥ u = v`.

## Source correspondence

* `` (`main.tex:123-127`, proved in
  `` at `main.tex:164-244`, `arXiv:2101.02586v2`) — formalized in
  `exists_zeroOne_mulVec_transpose_iff`,
  `IsRowSumOneDiagGeNegOne.exists_nonempty_finset_sum_zeroOne`, and
  `IsRowSumOneDiagGeNegOne.exists_zeroOne_mulVec_transpose` (with `0 < n`), together with the
  `n = 0` counterexample `not_exists_zeroOne_mulVec_transpose_fin_zero`.

## Formalization notes

* `` (`main.tex:119-127`, `arXiv:2101.02586v2`)
  omits the hypothesis `n ≥ 1` (implicitly present throughout `` because the set
  `A` is nonempty, and assumed in ``). For `n = 0`, the empty matrix
  `M : Matrix (Fin 0) (Fin 0) ℤ` vacuously satisfies `IsRowSumOneDiagGeNegOne M`, whereas
  `Fin 0 → ℤ` contains no nonzero vector; see `not_exists_zeroOne_mulVec_transpose_fin_zero`.
-/

public section

namespace Papers.arxiv_2101_02586

open scoped Matrix

/-- At order `n = 0`, the unique `0 × 0` integer matrix satisfies `IsRowSumOneDiagGeNegOne`
vacuously, yet no nonzero vectors `u, v : Fin 0 → ℤ` exist. -/
theorem not_exists_zeroOne_mulVec_transpose_fin_zero (M : Matrix (Fin 0) (Fin 0) ℤ) :
    IsRowSumOneDiagGeNegOne M ∧
      ¬ ∃ u v : Fin 0 → ℤ,
        (∀ i, u i = 0 ∨ u i = 1) ∧ u ≠ 0 ∧
        (∀ i, v i = 0 ∨ v i = 1) ∧ v ≠ 0 ∧
        Mᵀ *ᵥ u = v := by
  refine ⟨?_, ?_⟩
  · rw [isRowSumOneDiagGeNegOne_iff]
    exact ⟨fun i ↦ i.elim0, fun i _ _ ↦ i.elim0, fun i ↦ i.elim0⟩
  · rintro ⟨u, -, -, hu, -⟩
    exact hu (funext fun i ↦ i.elim0)

/-- The `{0, 1}`-vector equation `Mᵀ *ᵥ u = v` with `u, v ≠ 0` is equivalent to the existence
of a nonempty subset `I` of rows whose column sums all lie in `{0, 1}` and are not all `0`. -/
theorem exists_zeroOne_mulVec_transpose_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (∃ u v : Fin n → ℤ,
      (∀ i, u i = 0 ∨ u i = 1) ∧ u ≠ 0 ∧
      (∀ i, v i = 0 ∨ v i = 1) ∧ v ≠ 0 ∧
      Mᵀ *ᵥ u = v) ↔
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  constructor
  · rintro ⟨u, v, hu01, hu_ne, hv01, hv_ne, hMuv⟩
    let I : Finset (Fin n) := Finset.univ.filter fun i ↦ u i = 1
    have hu_ind : u = fun i ↦ if i ∈ I then (1 : ℤ) else 0 := by
      ext i
      rcases hu01 i with hi | hi <;> simp [I, hi]
    have hI_ne : I.Nonempty := by
      by_contra hI_empty
      rw [Finset.not_nonempty_iff_eq_empty] at hI_empty
      apply hu_ne
      ext i
      have hi := congrFun hu_ind i
      simpa [hI_empty] using hi
    have hsum : ∀ j : Fin n, ∑ i ∈ I, M i j = v j := by
      intro j
      rw [← transpose_mulVec_indicator M I j, ← hu_ind, hMuv]
    refine ⟨I, hI_ne, fun j ↦ ?_, ?_⟩
    · rw [hsum j]
      exact hv01 j
    · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, v j ≠ 0 := by
        by_contra hzero
        push Not at hzero
        exact hv_ne (funext hzero)
      refine ⟨j₀, ?_⟩
      rw [hsum j₀]
      rcases hv01 j₀ with h0 | h1
      · exact absurd h0 hj₀
      · exact h1
  · rintro ⟨I, ⟨i₀, hi₀⟩, hsum01, j₀, hj₀⟩
    refine ⟨fun i ↦ if i ∈ I then 1 else 0, fun j ↦ ∑ i ∈ I, M i j, ?_, ?_, hsum01, ?_, ?_⟩
    · intro i
      dsimp only
      split_ifs <;> simp
    · intro hu0
      have hi₀_eq : (if i₀ ∈ I then (1 : ℤ) else 0) = 0 := congrFun hu0 i₀
      simp [hi₀] at hi₀_eq
    · intro hv0
      have hj₀_eq : ∑ i ∈ I, M i j₀ = 0 := congrFun hv0 j₀
      omega
    · ext j
      exact transpose_mulVec_indicator M I j

private lemma exists_unique_one_of_sum_eq_one {α : Type*}
    {s : Finset α} {f : α → ℤ} (hf : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  classical
  obtain ⟨x₀, hx₀, hx₀_ne⟩ : ∃ x ∈ s, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero hall
    omega
  have hx₀_ge : 1 ≤ f x₀ := by
    have hfx₀ := hf x₀ hx₀
    omega
  have hsplit : f x₀ + ∑ x ∈ s.erase x₀, f x = 1 := by
    rw [Finset.add_sum_erase s f hx₀, hsum]
  have herase_nonneg : 0 ≤ ∑ x ∈ s.erase x₀, f x :=
    Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)
  have hx₀_eq : f x₀ = 1 := by omega
  have herase_eq : ∑ x ∈ s.erase x₀, f x = 0 := by omega
  have herase_zero : ∀ x ∈ s.erase x₀, f x = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x hx ↦ hf x (Finset.mem_of_mem_erase hx)).mp herase_eq
  refine ⟨x₀, hx₀, hx₀_eq, fun x hx hne ↦ herase_zero x (Finset.mem_erase.mpr ⟨hne, hx⟩)⟩

private lemma exists_nonempty_finset_of_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) {i : Fin n} (hi : 0 ≤ M i i) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ k ∈ I, M k j) = 0 ∨ (∑ k ∈ I, M k j) = 1) ∧
      ∃ j : Fin n, ∑ k ∈ I, M k j = 1 := by
  have hnonneg : ∀ j : Fin n, 0 ≤ M i j := by
    intro j
    by_cases hij : i = j
    · simpa [hij] using hi
    · exact hM.offDiag_nonneg i j hij
  have hle : ∀ j : Fin n, M i j ≤ 1 := by
    intro j
    have hsingle : M i j ≤ ∑ k : Fin n, M i k :=
      Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ j)
    have hrow := hM.row_sum i
    omega
  have h01 : ∀ j : Fin n, M i j = 0 ∨ M i j = 1 := by
    intro j
    have h1 := hnonneg j
    have h2 := hle j
    omega
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, M i j = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ j : Fin n, M i j = 0 := fun j ↦ (h01 j).resolve_right (hno j)
    have hrow : ∑ j : Fin n, M i j = 0 := Finset.sum_eq_zero fun j _ ↦ hzero j
    have hrow1 := hM.row_sum i
    omega
  refine ⟨{i}, Finset.singleton_nonempty i, fun j ↦ ?_, j₀, ?_⟩
  · simpa using h01 j
  · simpa using hj₀

private lemma exists_nonempty_finset_fin_two {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) :
    ∃ I : Finset (Fin 2), I.Nonempty ∧
      (∀ j : Fin 2, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin 2, ∑ i ∈ I, M i j = 1 := by
  by_cases hpos : ∃ i : Fin 2, 0 ≤ M i i
  · obtain ⟨i, hi⟩ := hpos
    exact exists_nonempty_finset_of_diag_nonneg hM hi
  · push Not at hpos
    have hdiag : ∀ i : Fin 2, M i i = -1 := fun i ↦ by
      have hge := hM.diag_ge i
      have hlt := hpos i
      omega
    have hr0 := hM.row_sum 0
    have hr1 := hM.row_sum 1
    rw [Fin.sum_univ_two] at hr0 hr1
    have hd0 := hdiag 0
    have hd1 := hdiag 1
    refine ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩, fun j ↦ ?_, 0, ?_⟩
    · by_cases hj : j = 0
      · rw [hj]
        simp only [Fin.sum_univ_two]
        omega
      · have hj1 : j = 1 := Fin.ext (by omega)
        rw [hj1]
        simp only [Fin.sum_univ_two]
        omega
    · simp only [Fin.sum_univ_two]
      omega

private lemma sum_col_offDiag_eq_two_mul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) (hdiag : ∀ i : Fin n, M i i = -1) :
    ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, M i j = 2 * (n : ℤ) := by
  have htot : ∑ j : Fin n, ∑ i : Fin n, M i j = (n : ℤ) := by
    rw [Finset.sum_comm]
    simp [hM.row_sum]
  have hcol : ∀ j : Fin n, ∑ i : Fin n, M i j = -1 + ∑ i ∈ Finset.univ.erase j, M i j := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ M i j) (Finset.mem_univ j), hdiag j]
  have hsum : ∑ j : Fin n, (-1 + ∑ i ∈ Finset.univ.erase j, M i j) = (n : ℤ) := by
    calc
      ∑ j : Fin n, (-1 + ∑ i ∈ Finset.univ.erase j, M i j)
          = ∑ j : Fin n, ∑ i : Fin n, M i j := Finset.sum_congr rfl fun j _ ↦ (hcol j).symm
      _ = (n : ℤ) := htot
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg,
    mul_one] at hsum
  omega

private lemma exists_nonempty_finset_of_two_le_col_offDiag {n : ℕ} (hn : 0 < n)
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowSumOneDiagGeNegOne M)
    (hdiag : ∀ i : Fin n, M i i = -1)
    (h2 : ∀ j : Fin n, 2 ≤ ∑ i ∈ Finset.univ.erase j, M i j) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  have htot := sum_col_offDiag_eq_two_mul hM hdiag
  have heq2 : ∀ j : Fin n, ∑ i ∈ Finset.univ.erase j, M i j = 2 := by
    intro j
    by_contra hj
    have hgt : 3 ≤ ∑ i ∈ Finset.univ.erase j, M i j := by
      have hge := h2 j
      omega
    have hrest :
        2 * ((n : ℤ) - 1) ≤ ∑ k ∈ Finset.univ.erase j, ∑ i ∈ Finset.univ.erase k, M i k := by
      have hle : ∑ k ∈ Finset.univ.erase j, (2 : ℤ) ≤
          ∑ k ∈ Finset.univ.erase j, ∑ i ∈ Finset.univ.erase k, M i k :=
        Finset.sum_le_sum fun k _ ↦ h2 k
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      have hnat : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hnat] at hle
      omega
    have hsplit :
        ∑ k : Fin n, ∑ i ∈ Finset.univ.erase k, M i k =
          (∑ i ∈ Finset.univ.erase j, M i j) +
            ∑ k ∈ Finset.univ.erase j, ∑ i ∈ Finset.univ.erase k, M i k :=
      (Finset.add_sum_erase Finset.univ (fun k ↦ ∑ i ∈ Finset.univ.erase k, M i k)
        (Finset.mem_univ j)).symm
    omega
  have hcol1 : ∀ j : Fin n, ∑ i : Fin n, M i j = 1 := by
    intro j
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ M i j) (Finset.mem_univ j), hdiag j, heq2 j]
    omega
  refine ⟨Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun j ↦ Or.inr (hcol1 j), ⟨0, hn⟩,
    hcol1 ⟨0, hn⟩⟩

private lemma exists_nonempty_finset_of_col_offDiag_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowSumOneDiagGeNegOne M)
    {j₁ : Fin n} (hzero : ∑ i ∈ Finset.univ.erase j₁, M i j₁ = 0)
    (ih : ∀ M' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ, IsRowSumOneDiagGeNegOne M' →
      ∃ I' : Finset (Fin (n - 1)), I'.Nonempty ∧
        (∀ b : Fin (n - 1), (∑ a ∈ I', M' a b) = 0 ∨ (∑ a ∈ I', M' a b) = 1) ∧
        ∃ b : Fin (n - 1), ∑ a ∈ I', M' a b = 1) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  have hcol0 : ∀ i : Fin n, i ≠ j₁ → M i j₁ = 0 := by
    have hnonneg : ∀ i ∈ Finset.univ.erase j₁, 0 ≤ M i j₁ :=
      fun i hi ↦ hM.offDiag_nonneg i j₁ (Finset.ne_of_mem_erase hi)
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
    intro i hi
    exact hz i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
  have hcard : Fintype.card {i : Fin n // i ≠ j₁} = n - 1 := by
    simp [Fintype.card_subtype_compl]
  let e : Fin (n - 1) ≃ {i : Fin n // i ≠ j₁} := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℤ := Matrix.of fun a b ↦ M (e a).1 (e b).1
  have hinj : Function.Injective fun a : Fin (n - 1) ↦ (e a).1 :=
    Subtype.val_injective.comp e.injective
  have hM' : IsRowSumOneDiagGeNegOne M' := by
    rw [isRowSumOneDiagGeNegOne_iff]
    refine ⟨fun a ↦ hM.diag_ge (e a).1, fun a b hab ↦ hM.offDiag_nonneg _ _ (hinj.ne hab), ?_⟩
    intro a
    have hsum_sub : ∑ b : Fin (n - 1), M' a b = ∑ x : {k : Fin n // k ≠ j₁}, M (e a).1 x.1 :=
      Fintype.sum_equiv e (fun b ↦ M' a b) (fun x ↦ M (e a).1 x.1) (fun _ ↦ rfl)
    have hsum_erase :
        ∑ x : {k : Fin n // k ≠ j₁}, M (e a).1 x.1 =
          ∑ k ∈ Finset.univ.erase j₁, M (e a).1 k :=
      (Finset.sum_subtype (Finset.univ.erase j₁) (fun k ↦ by simp) (fun k ↦ M (e a).1 k)).symm
    have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ M (e a).1 k) (Finset.mem_univ j₁)
    rw [hsum_sub, hsum_erase]
    have hrow := hM.row_sum (e a).1
    have hzero_entry := hcol0 (e a).1 (e a).2
    omega
  obtain ⟨I', hI'_ne, hI'_sum, b₀, hb₀⟩ := ih M' hM'
  let I : Finset (Fin n) := I'.image fun a ↦ (e a).1
  have hsum_I : ∀ b : Fin (n - 1), ∑ i ∈ I, M i (e b).1 = ∑ a ∈ I', M' a b := by
    intro b
    exact Finset.sum_image fun a _ c _ hac ↦ hinj hac
  refine ⟨I, hI'_ne.image _, fun j ↦ ?_, (e b₀).1, ?_⟩
  · by_cases hj : j = j₁
    · rw [hj]
      left
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
      exact hcol0 (e a).1 (e a).2
    · let b : Fin (n - 1) := e.symm ⟨j, hj⟩
      have hb : (e b).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
      rw [← hb, hsum_I b]
      exact hI'_sum b
  · rw [hsum_I b₀]
    exact hb₀

private lemma isRowSumOneDiagGeNegOne_contract {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowSumOneDiagGeNegOne M)
    {j₁ i₂ j₃ : Fin n} (hi₂ : i₂ ≠ j₁) (hj₃₁ : j₃ ≠ j₁) (hj₃₂ : j₃ ≠ i₂)
    (hcol0 : ∀ i : Fin n, i ≠ j₁ → i ≠ i₂ → M i j₁ = 0)
    (e : Fin (n - 2) ≃ {i : Fin n // i ≠ j₁ ∧ i ≠ i₂}) :
    IsRowSumOneDiagGeNegOne (Matrix.of fun a b : Fin (n - 2) ↦
      if (e b).1 = j₃ then M (e a).1 i₂ + M (e a).1 j₃ else M (e a).1 (e b).1) := by
  let M' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ := Matrix.of fun a b ↦
    if (e b).1 = j₃ then M (e a).1 i₂ + M (e a).1 j₃ else M (e a).1 (e b).1
  have hinj : Function.Injective fun a : Fin (n - 2) ↦ (e a).1 :=
    Subtype.val_injective.comp e.injective
  rw [isRowSumOneDiagGeNegOne_iff]
  refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · dsimp [M']
    split_ifs with h
    · have h1 : 0 ≤ M (e a).1 i₂ := hM.offDiag_nonneg (e a).1 i₂ (e a).2.2
      have h2 : -1 ≤ M (e a).1 j₃ := by simpa [h] using hM.diag_ge j₃
      omega
    · exact hM.diag_ge (e a).1
  · dsimp [M']
    have hne : (e a).1 ≠ (e b).1 := hinj.ne hab
    split_ifs with h
    · have h1 : 0 ≤ M (e a).1 i₂ := hM.offDiag_nonneg (e a).1 i₂ (e a).2.2
      have h2 : 0 ≤ M (e a).1 j₃ := hM.offDiag_nonneg (e a).1 j₃ (h ▸ hne)
      omega
    · exact hM.offDiag_nonneg _ _ hne
  · let i : Fin n := (e a).1
    let b₃ : Fin (n - 2) := e.symm ⟨j₃, hj₃₁, hj₃₂⟩
    have hb₃_val : (e b₃).1 = j₃ := congrArg Subtype.val (e.apply_symm_apply ⟨j₃, hj₃₁, hj₃₂⟩)
    have hsplit_b : ∀ b : Fin (n - 2),
        M' a b = M i (e b).1 + if b = b₃ then M i i₂ else 0 := by
      intro b
      dsimp [M', i]
      by_cases hb : b = b₃
      · subst hb
        simp [hb₃_val, add_comm]
      · have hne : (e b).1 ≠ j₃ := by
          intro heq
          apply hb
          apply hinj
          exact heq.trans hb₃_val.symm
        simp [hne, hb]
    have hsum_ite :
        ∑ b : Fin (n - 2), (M i (e b).1 + if b = b₃ then M i i₂ else 0) =
          (∑ b : Fin (n - 2), M i (e b).1) + M i i₂ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    have hsum_sub :
        ∑ b : Fin (n - 2), M i (e b).1 =
          ∑ x : {k : Fin n // k ≠ j₁ ∧ k ≠ i₂}, M i x.1 :=
      Fintype.sum_equiv e (fun b ↦ M i (e b).1) (fun x ↦ M i x.1) (fun _ ↦ rfl)
    have hsum_erase :
        ∑ x : {k : Fin n // k ≠ j₁ ∧ k ≠ i₂}, M i x.1 =
          ∑ k ∈ (Finset.univ.erase j₁).erase i₂, M i k :=
      (Finset.sum_subtype ((Finset.univ.erase j₁).erase i₂) (fun k ↦ by
        simp [Finset.mem_erase, and_comm]) (fun k ↦ M i k)).symm
    have hadd1 := Finset.add_sum_erase Finset.univ (fun k ↦ M i k) (Finset.mem_univ j₁)
    have hadd2 := Finset.add_sum_erase (Finset.univ.erase j₁) (fun k ↦ M i k)
      (Finset.mem_erase.mpr ⟨hi₂, Finset.mem_univ i₂⟩)
    have hrow := hM.row_sum i
    have h0 := hcol0 i (e a).2.1 (e a).2.2
    rw [Finset.sum_congr rfl fun b _ ↦ hsplit_b b, hsum_ite, hsum_sub, hsum_erase]
    omega

private lemma lift_contracted_finset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) (hdiag : ∀ i : Fin n, M i i = -1)
    {j₁ i₂ j₃ : Fin n} (hi₂_one : M i₂ j₁ = 1) (hj₃_one : M i₂ j₃ = 1)
    (hj₃₁ : j₃ ≠ j₁) (hj₃₂ : j₃ ≠ i₂)
    (hcol0 : ∀ i : Fin n, i ≠ j₁ → i ≠ i₂ → M i j₁ = 0)
    (hrow0 : ∀ j : Fin n, j ≠ j₁ → j ≠ i₂ → j ≠ j₃ → M i₂ j = 0)
    (e : Fin (n - 2) ≃ {i : Fin n // i ≠ j₁ ∧ i ≠ i₂})
    {M' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ}
    (hM'_def : ∀ a b, M' a b =
      if (e b).1 = j₃ then M (e a).1 i₂ + M (e a).1 j₃ else M (e a).1 (e b).1)
    {I' : Finset (Fin (n - 2))} (hI'_ne : I'.Nonempty)
    (hI'_sum : ∀ b : Fin (n - 2), (∑ a ∈ I', M' a b) = 0 ∨ (∑ a ∈ I', M' a b) = 1)
    {b₀ : Fin (n - 2)} (hb₀ : ∑ a ∈ I', M' a b₀ = 1) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  let I : Finset (Fin n) := I'.image fun a ↦ (e a).1
  have hinj : Function.Injective fun a : Fin (n - 2) ↦ (e a).1 :=
    Subtype.val_injective.comp e.injective
  have hi₂_notMem : i₂ ∉ I := by
    intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
    exact (e a).2.2 ha
  have hsum_j₁ : ∑ i ∈ I, M i j₁ = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    exact hcol0 (e a).1 (e a).2.1 (e a).2.2
  have hsum_other : ∀ b : Fin (n - 2), (e b).1 ≠ j₃ →
      ∑ i ∈ I, M i (e b).1 = ∑ a ∈ I', M' a b := by
    intro b hb
    rw [Finset.sum_image (fun a _ c _ hac ↦ hinj hac)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hM'_def a b]
    simp [hb]
  let b₃ : Fin (n - 2) := e.symm ⟨j₃, hj₃₁, hj₃₂⟩
  have hb₃_val : (e b₃).1 = j₃ := congrArg Subtype.val (e.apply_symm_apply ⟨j₃, hj₃₁, hj₃₂⟩)
  let σ₂ : ℤ := ∑ i ∈ I, M i i₂
  let σ₃ : ℤ := ∑ i ∈ I, M i j₃
  have hσ₂_nonneg : 0 ≤ σ₂ := Finset.sum_nonneg fun i hi ↦ by
    apply hM.offDiag_nonneg i i₂
    intro heq
    exact hi₂_notMem (heq ▸ hi)
  have hσ_sum : σ₂ + σ₃ = ∑ a ∈ I', M' a b₃ := by
    dsimp [σ₂, σ₃]
    rw [Finset.sum_image (fun a _ c _ hac ↦ hinj hac),
      Finset.sum_image (fun a _ c _ hac ↦ hinj hac), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hM'_def a b₃]
    simp [hb₃_val]
  have hσ_01 : σ₂ + σ₃ = 0 ∨ σ₂ + σ₃ = 1 := hσ_sum ▸ hI'_sum b₃
  by_cases hσ₃_nonneg : 0 ≤ σ₃
  · have hσ₂_01 : σ₂ = 0 ∨ σ₂ = 1 := by omega
    have hσ₃_01 : σ₃ = 0 ∨ σ₃ = 1 := by omega
    refine ⟨I, hI'_ne.image _, fun j ↦ ?_, ?_⟩
    · by_cases hj1 : j = j₁
      · rw [hj1]; exact Or.inl hsum_j₁
      · by_cases hj2 : j = i₂
        · rw [hj2]; exact hσ₂_01
        · by_cases hj3 : j = j₃
          · rw [hj3]; exact hσ₃_01
          · let b : Fin (n - 2) := e.symm ⟨j, hj1, hj2⟩
            have hb : (e b).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj1, hj2⟩)
            rw [← hb, hsum_other b (hb.symm ▸ hj3)]
            exact hI'_sum b
    · by_cases hb0_eq : (e b₀).1 = j₃
      · have hbb : b₀ = b₃ := hinj (hb0_eq.trans hb₃_val.symm)
        have h1 : σ₂ + σ₃ = 1 := by rw [hσ_sum, ← hbb]; exact hb₀
        rcases hσ₂_01 with h20 | h21
        · exact ⟨j₃, by change σ₃ = 1; omega⟩
        · exact ⟨i₂, h21⟩
      · refine ⟨(e b₀).1, ?_⟩
        rw [hsum_other b₀ hb0_eq]
        exact hb₀
  · have hj₃_mem_I : j₃ ∈ I := by
      by_contra hj₃_not
      have hnonneg : 0 ≤ σ₃ := Finset.sum_nonneg fun i hi ↦ by
        apply hM.offDiag_nonneg i j₃
        intro heq
        exact hj₃_not (heq ▸ hi)
      exact hσ₃_nonneg hnonneg
    have hσ₃_ge : -1 ≤ σ₃ := by
      have hsplit : σ₃ = M j₃ j₃ + ∑ i ∈ I.erase j₃, M i j₃ :=
        (Finset.add_sum_erase I (fun i ↦ M i j₃) hj₃_mem_I).symm
      have herase : 0 ≤ ∑ i ∈ I.erase j₃, M i j₃ :=
        Finset.sum_nonneg fun i hi ↦ hM.offDiag_nonneg i j₃ (Finset.ne_of_mem_erase hi)
      have hd3 := hdiag j₃
      omega
    have hσ₃_eq : σ₃ = -1 := by omega
    have hσ₂_12 : σ₂ = 1 ∨ σ₂ = 2 := by omega
    refine ⟨insert i₂ I, Finset.insert_nonempty i₂ I, fun j ↦ ?_, j₁, ?_⟩
    · rw [Finset.sum_insert hi₂_notMem]
      by_cases hj1 : j = j₁
      · rw [hj1]; right; omega
      · by_cases hj2 : j = i₂
        · rw [hj2]
          have hd2 := hdiag i₂
          have hσ₂_eq : ∑ i ∈ I, M i i₂ = σ₂ := rfl
          rw [hσ₂_eq]
          omega
        · by_cases hj3 : j = j₃
          · rw [hj3]
            left
            have hσ₃_eq : ∑ i ∈ I, M i j₃ = σ₃ := rfl
            rw [hσ₃_eq]
            omega
          · let b : Fin (n - 2) := e.symm ⟨j, hj1, hj2⟩
            have hb : (e b).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj1, hj2⟩)
            rw [hrow0 j hj1 hj2 hj3, zero_add, ← hb, hsum_other b (hb.symm ▸ hj3)]
            exact hI'_sum b
    · rw [Finset.sum_insert hi₂_notMem, hi₂_one, hsum_j₁]
      omega

private lemma exists_nonempty_finset_of_col_offDiag_eq_one {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hM : IsRowSumOneDiagGeNegOne M)
    (hdiag : ∀ i : Fin n, M i i = -1)
    {j₁ : Fin n} (hone : ∑ i ∈ Finset.univ.erase j₁, M i j₁ = 1)
    (ih : ∀ M' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ, IsRowSumOneDiagGeNegOne M' →
      ∃ I' : Finset (Fin (n - 2)), I'.Nonempty ∧
        (∀ b : Fin (n - 2), (∑ a ∈ I', M' a b) = 0 ∨ (∑ a ∈ I', M' a b) = 1) ∧
        ∃ b : Fin (n - 2), ∑ a ∈ I', M' a b = 1) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  obtain ⟨i₂, hi₂_mem, hi₂_one, hcol0'⟩ :=
    exists_unique_one_of_sum_eq_one
      (fun i hi ↦ hM.offDiag_nonneg i j₁ (Finset.ne_of_mem_erase hi)) hone
  have hi₂_ne : i₂ ≠ j₁ := Finset.ne_of_mem_erase hi₂_mem
  have hcol0 : ∀ i : Fin n, i ≠ j₁ → i ≠ i₂ → M i j₁ = 0 :=
    fun i h1 h2 ↦ hcol0' i (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ i⟩) h2
  let s₂ : Finset (Fin n) := (Finset.univ.erase j₁).erase i₂
  have hs₂_sum : ∑ j ∈ s₂, M i₂ j = 1 := by
    have hadd1 := Finset.add_sum_erase Finset.univ (fun j ↦ M i₂ j) (Finset.mem_univ j₁)
    have hadd2 := Finset.add_sum_erase (Finset.univ.erase j₁) (fun j ↦ M i₂ j) hi₂_mem
    have hrow := hM.row_sum i₂
    have hdiag2 := hdiag i₂
    dsimp [s₂]
    omega
  obtain ⟨j₃, hj₃_mem, hj₃_one, hrow0'⟩ :=
    exists_unique_one_of_sum_eq_one
      (fun j hj ↦ hM.offDiag_nonneg i₂ j (Finset.ne_of_mem_erase hj).symm) hs₂_sum
  have hj₃₂ : j₃ ≠ i₂ := Finset.ne_of_mem_erase hj₃_mem
  have hj₃₁ : j₃ ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj₃_mem)
  have hrow0 : ∀ j : Fin n, j ≠ j₁ → j ≠ i₂ → j ≠ j₃ → M i₂ j = 0 :=
    fun j h1 h2 h3 ↦
      hrow0' j (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ j⟩⟩) h3
  have hcard : Fintype.card {i : Fin n // i ≠ j₁ ∧ i ≠ i₂} = n - 2 := by
    have heq : Fintype.card {i : Fin n // i ≠ j₁ ∧ i ≠ i₂} = s₂.card := by
      rw [← Fintype.card_coe s₂]
      refine Fintype.card_congr ?_
      exact
        { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr
            ⟨x.2.2, Finset.mem_erase.mpr ⟨x.2.1, Finset.mem_univ x.1⟩⟩⟩
          invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp (Finset.mem_of_mem_erase x.2)).1,
            (Finset.mem_erase.mp x.2).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_erase_of_mem hi₂_mem, Finset.card_erase_of_mem (Finset.mem_univ j₁),
      Finset.card_univ, Fintype.card_fin]
    omega
  let e : Fin (n - 2) ≃ {i : Fin n // i ≠ j₁ ∧ i ≠ i₂} := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin (n - 2)) (Fin (n - 2)) ℤ := Matrix.of fun a b ↦
    if (e b).1 = j₃ then M (e a).1 i₂ + M (e a).1 j₃ else M (e a).1 (e b).1
  have hM' : IsRowSumOneDiagGeNegOne M' :=
    isRowSumOneDiagGeNegOne_contract hM hi₂_ne hj₃₁ hj₃₂ hcol0 e
  obtain ⟨I', hI'_ne, hI'_sum, b₀, hb₀⟩ := ih M' hM'
  exact lift_contracted_finset hM hdiag hi₂_one hj₃_one hj₃₁ hj₃₂ hcol0 hrow0 e
    (fun _ _ ↦ rfl) hI'_ne hI'_sum hb₀

/-- Every `n × n` integer matrix (`n > 0`) in `ℳ_n` (`IsRowSumOneDiagGeNegOne`) admits a
nonempty subset `I` of rows whose column sums all lie in `{0, 1}` and are not identically zero. -/
theorem IsRowSumOneDiagGeNegOne.exists_nonempty_finset_sum_zeroOne
    {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) :
    ∃ I : Finset (Fin n), I.Nonempty ∧
      (∀ j : Fin n, (∑ i ∈ I, M i j) = 0 ∨ (∑ i ∈ I, M i j) = 1) ∧
      ∃ j : Fin n, ∑ i ∈ I, M i j = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | k
    · exact absurd hn (by omega)
    · have h00 : M 0 0 = 1 := by simpa using hM.row_sum 0
      exact exists_nonempty_finset_of_diag_nonneg hM (i := 0) (by omega)
    · exact exists_nonempty_finset_fin_two hM
    · by_cases hpos : ∃ i : Fin (k + 3), 0 ≤ M i i
      · obtain ⟨i, hi⟩ := hpos
        exact exists_nonempty_finset_of_diag_nonneg hM hi
      · push Not at hpos
        have hdiag : ∀ i : Fin (k + 3), M i i = -1 := fun i ↦ by
          have hge := hM.diag_ge i
          have hlt := hpos i
          omega
        by_cases h2 : ∀ j : Fin (k + 3), 2 ≤ ∑ i ∈ Finset.univ.erase j, M i j
        · exact exists_nonempty_finset_of_two_le_col_offDiag (by omega) hM hdiag h2
        · push Not at h2
          obtain ⟨j₁, hj₁⟩ := h2
          have hj₁_nonneg : 0 ≤ ∑ i ∈ Finset.univ.erase j₁, M i j₁ :=
            Finset.sum_nonneg fun i hi ↦ hM.offDiag_nonneg i j₁ (Finset.ne_of_mem_erase hi)
          have h01 : (∑ i ∈ Finset.univ.erase j₁, M i j₁) = 0 ∨
              (∑ i ∈ Finset.univ.erase j₁, M i j₁) = 1 := by omega
          rcases h01 with hzero | hone
          · refine exists_nonempty_finset_of_col_offDiag_eq_zero hM hzero ?_
            intro M' hM'
            exact ih (k + 2) (by omega) (by omega) hM'
          · refine exists_nonempty_finset_of_col_offDiag_eq_one hM hdiag hone ?_
            intro M' hM'
            exact ih (k + 1) (by omega) (by omega) hM'

/-- Every `n × n` integer matrix (`n > 0`) in `ℳ_n` (`IsRowSumOneDiagGeNegOne`) admits nonzero
vectors `u, v ∈ {0, 1}^n` satisfying `Mᵀ *ᵥ u = v`. -/
theorem IsRowSumOneDiagGeNegOne.exists_zeroOne_mulVec_transpose
    {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsRowSumOneDiagGeNegOne M) :
    ∃ u v : Fin n → ℤ,
      (∀ i, u i = 0 ∨ u i = 1) ∧ u ≠ 0 ∧
      (∀ i, v i = 0 ∨ v i = 1) ∧ v ≠ 0 ∧
      Mᵀ *ᵥ u = v :=
  (exists_zeroOne_mulVec_transpose_iff M).mpr (hM.exists_nonempty_finset_sum_zeroOne hn)

/-- Concrete `4 × 4` witness in `ℳ_4` whose diagonal entries all equal `-1` and whose column `0`
off-diagonal sum equals `1`, with explicit nonzero vectors `u = ![0, 1, 1, 0]` and
`v = ![1, 1, 0, 0]` satisfying `Mᵀ *ᵥ u = v`. -/
theorem isRowSumOneDiagGeNegOne_case4_witness :
    ∃ M : Matrix (Fin 4) (Fin 4) ℤ, IsRowSumOneDiagGeNegOne M ∧
      (∀ i : Fin 4, M i i = -1) ∧
      (∑ i ∈ Finset.univ.erase (0 : Fin 4), M i 0 = 1) ∧
      ∃ u v : Fin 4 → ℤ,
        (∀ i, u i = 0 ∨ u i = 1) ∧ u ≠ 0 ∧
        (∀ i, v i = 0 ∨ v i = 1) ∧ v ≠ 0 ∧
        Mᵀ *ᵥ u = v := by
  refine ⟨Matrix.of ![![-1, 0, 1, 1], ![1, -1, 1, 0], ![0, 2, -1, 0], ![0, 1, 1, -1]],
    ?_, by decide, by decide, ![0, 1, 1, 0], ![1, 1, 0, 0], ?_⟩
  · rw [isRowSumOneDiagGeNegOne_iff]
    refine ⟨by decide, ?_, by decide⟩
    simp only [Fin.forall_fin_succ, Fin.isValue, IsEmpty.forall_iff, and_true]
    decide
  · refine ⟨by decide, by decide, by decide, by decide, ?_⟩
    ext j
    revert j
    decide

end Papers.arxiv_2101_02586

end
