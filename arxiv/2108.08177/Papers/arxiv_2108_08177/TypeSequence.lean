module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "A note on
   circular wirelength for hypercubes", arXiv:2108.08177, https://arxiv.org/abs/2108.08177, DOI:
   https://doi.org/10.1007/s10473-023-0223-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_08177.PartitionPath
public import Papers.arxiv_2108_08177.Rearrangement
public import Mathlib.Basic.Real.Basic

/-!
# Half-Plane Uniqueness, Type Comparison, Common Half-Plane, and Type Sequences

This module formalizes half-plane uniqueness, type comparison, common half-plane existence for
adjacent vertices (`\label{common}` for
`3 ≤ n`), circular continuity and window attainment of partition-path type sequences, and sharp
low-dimensional counterexamples (`n = 1, 2`) from Section 2.3 of
Qinghui Liu and Zhiyi Tang, *A note on circular wirelength for hypercubes* (`arXiv:2108.08177v1`).

## Main declarations

* `Papers.arxiv_2108_08177.exists_unique_halfPlane_of_hypercubeType_lt`,
  `Papers.arxiv_2108_08177.exists_unique_halfPlane_of_hypercubeType_lt_nat`:
  half-plane uniqueness `\label{unique H}` when `hypercubeType S < 2 ^ (n - 3)`.
* `Papers.arxiv_2108_08177.hypercubeType_eq_of_card_inter_le`,
  `Papers.arxiv_2108_08177.hypercubeType_eq_of_card_inter_le_nat`:
  type-comparison corollary `\label{typecomp}`.
* `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj`,
  `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj_nat`,
  `Papers.arxiv_2108_08177.exists_unique_halfPlane_common_of_adj_both`,
  `Papers.arxiv_2108_08177.not_exists_common_halfPlane_one`,
  `Papers.arxiv_2108_08177.not_exists_common_halfPlane_two`:
  sharp `3 ≤ n` repair of `\label{common}`, exact 1-to-1 binder form, and explicit
  counterexamples at `n = 1` and `n = 2`.
* `Papers.arxiv_2108_08177.isCircularContinuous_typeSeq`,
  `Papers.arxiv_2108_08177.exists_typeSeq_ge_in_window`,
  `Papers.arxiv_2108_08177.exists_two_typeSeq_ge`,
  `Papers.arxiv_2108_08177.not_exists_two_typeSeq_ge_one`,
  `Papers.arxiv_2108_08177.not_exists_two_typeSeq_ge_two`:
  Proposition `\ref{prop8}` (circular continuity for `1 ≤ n`, window attainment and two large
  entries for `3 ≤ n`) and counterexamples at `n = 1` and `n = 2`.

## Source correspondence

* `cwl-2021.tex` (`arXiv:2108.08177v1`), Section 2.3
  (`\label{unique H}`, lines 358--445):
  `exists_unique_halfPlane_of_hypercubeType_lt`, `hypercubeType_eq_of_card_inter_le`,
  `exists_unique_halfPlane_common_of_adj`, `exists_unique_halfPlane_common_of_adj_both`,
  `isCircularContinuous_typeSeq`, `exists_typeSeq_ge_in_window`, `exists_two_typeSeq_ge`.

## Formalization Notes

* Section 2.3 (`\label{prop8}` part (2), line 414 of `arXiv:2108.08177v1`): Proposition 2.5(2)
  fails for $n = 1$ and $n = 2$ and requires $3 \le n$. At $n = 1$, every partition path has
  length $1$ with single type entry $0 < 2^{1 - 3} = 1/4$ (witnessed by
  `not_exists_two_typeSeq_ge_one`); at $n = 2$, the explicit partition path in
  `not_exists_two_typeSeq_ge_two` has every type entry equal to $0 < 2^{2 - 3} = 1/2$.
* Section 2.3 (`\label{common}`, lines 391--402 of `arXiv:2108.08177v1`): Corollary 2.4 also
  fails for $n = 1$ and $n = 2$ (witnessed by `not_exists_common_halfPlane_one` and
  `not_exists_common_halfPlane_two`) because the step $|U \cap H| < 2^{n - 3} \implies
  |U \cap H| + 1 \le 2^{n - 3}$ requires $3 \le n$.
-/

public section

namespace Papers.arxiv_2108_08177

open Finset SimpleGraph Subcube

private lemma two_pow_eq_two_mul {n : ℕ} (hn : 1 ≤ n) : 2 ^ n = 2 * 2 ^ (n - 1) := by
  rw [← Nat.sub_add_cancel hn, pow_succ']; simp

private lemma card_inter_hypercubeSlice_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) (b c : Bool) :
    (Subcube.hypercubeSlice i b ∩ Subcube.hypercubeSlice j c).card = 2 ^ (n - 2) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hi := i.isLt; have hj := j.isLt
    exact hij (Fin.ext (by omega))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · exact (hij rfl).elim
  · rw [inter_comm, ← univ_inter (Subcube.hypercubeSlice (i.succAbove j') c),
      ← card_coordSlicePreimage_eq_card_inter_hypercubeSlice]
    have hpre :
        coordSlicePreimage i b (Finset.univ ∩ Subcube.hypercubeSlice (i.succAbove j') c) =
          Finset.univ ∩ Subcube.hypercubeSlice j' c := by
      ext x; simp
    rw [hpre, univ_inter, card_hypercubeSlice j' c]
    simp

/-- Lemma `\ref{unique H}` for `1 ≤ n`: if `|S| = 2 ^ (n - 1)` and `(hypercubeType S : ℝ) <
(2 : ℝ) ^ ((n : ℤ) - 3)`, then a unique half-plane `H ∈ halfPlanes n` realizes `hypercubeType S`,
and every other `H' ∈ halfPlanes n` satisfies `|(S ∩ H')| ≥ 2 ^ (n - 2) - Type(S) > 2 ^ (n - 3)`. -/
theorem exists_unique_halfPlane_of_hypercubeType_lt {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S.card = 2 ^ (n - 1))
    (ht : (hypercubeType S : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3)) :
    ∃ H ∈ halfPlanes n, (S ∩ H).card = hypercubeType S ∧
      ∀ H' ∈ halfPlanes n, H' ≠ H →
        (2 : ℝ) ^ ((n : ℤ) - 2) - (hypercubeType S : ℝ) ≤ ((S ∩ H').card : ℝ) ∧
          (2 : ℝ) ^ ((n : ℤ) - 3) < ((S ∩ H').card : ℝ) := by
  obtain ⟨H, hH, hSH⟩ := exists_mem_halfPlanes_card_inter_eq hn S
  refine ⟨H, hH, hSH, fun H' hH' hH'ne ↦ ?_⟩
  have hcompl_card : (S ∩ Hᶜ).card = 2 ^ (n - 1) - hypercubeType S := by
    have hsplit : (S ∩ H).card + (S ∩ Hᶜ).card = S.card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2)]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    omega
  have hle_t : hypercubeType S ≤ 2 ^ (n - 1) := by
    have := two_mul_hypercubeType_le_card hn S; omega
  have hzpow1 : (2 : ℝ) ^ ((n : ℤ) - 1) = 2 * (2 : ℝ) ^ ((n : ℤ) - 2) := by
    have : ((n : ℤ) - 1) = ((n : ℤ) - 2) + 1 := by omega
    rw [this, zpow_add₀ (by norm_num), zpow_one]; ring
  have hzpow2 : (2 : ℝ) ^ ((n : ℤ) - 2) = 2 * (2 : ℝ) ^ ((n : ℤ) - 3) := by
    have : ((n : ℤ) - 2) = ((n : ℤ) - 3) + 1 := by omega
    rw [this, zpow_add₀ (by norm_num), zpow_one]; ring
  have hzpow_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3) := zpow_pos (by norm_num) _
  have hnat1 : ((2 ^ (n - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 1) := by
    have hcast : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]; norm_cast
  by_cases hHc : H' = Hᶜ
  · subst hHc
    rw [hcompl_card, Nat.cast_sub hle_t, hnat1]
    constructor <;> linarith
  · obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
    obtain ⟨j, c, rfl⟩ := mem_halfPlanes_iff.mp hH'
    have hij : i ≠ j := by
      rintro rfl
      cases Bool.eq_or_eq_not c b with
      | inl hcb => exact hH'ne (by subst hcb; rfl)
      | inr hcb => exact hHc (by subst hcb; rw [hypercubeSlice_compl])
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hi := i.isLt; have hj := j.isLt
      exact hij (Fin.ext (by omega))
    have hinter_sub :
        (S ∩ (hypercubeSlice i b)ᶜ ∩ (hypercubeSlice j c)ᶜ).card ≤ 2 ^ (n - 2) := by
      rw [hypercubeSlice_compl, hypercubeSlice_compl,
        ← card_inter_hypercubeSlice_ne hij (!b) (!c)]
      exact Finset.card_le_card fun _ hx ↦
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2, (mem_inter.mp hx).2⟩
    have hsplit2 : (S ∩ (hypercubeSlice i b)ᶜ).card =
        (S ∩ (hypercubeSlice i b)ᶜ ∩ hypercubeSlice j c).card +
          (S ∩ (hypercubeSlice i b)ᶜ ∩ (hypercubeSlice j c)ᶜ).card := by
      rw [← card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (mem_compl.mp (mem_inter.mp h2).2) (mem_inter.mp h1).2)]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_compl]; tauto
    have hle_SH' : (S ∩ (hypercubeSlice i b)ᶜ ∩ hypercubeSlice j c).card ≤
        (S ∩ hypercubeSlice j c).card :=
      Finset.card_le_card fun _ hx ↦
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩
    have hnat2 : ((2 ^ (n - 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 2) := by
      have hcast : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
      rw [hcast, zpow_natCast]; norm_cast
    have hge_real : ((S ∩ hypercubeSlice j c).card : ℝ) ≥
        (2 : ℝ) ^ ((n : ℤ) - 1) - (hypercubeType S : ℝ) - (2 : ℝ) ^ ((n : ℤ) - 2) := by
      have hnat_ineq : 2 ^ (n - 1) - hypercubeType S ≤
          (S ∩ hypercubeSlice j c).card + 2 ^ (n - 2) := by omega
      have hcast_ineq : ((2 ^ (n - 1) - hypercubeType S : ℕ) : ℝ) ≤
          ((S ∩ hypercubeSlice j c).card : ℝ) + ((2 ^ (n - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat_ineq
      rw [Nat.cast_sub hle_t, hnat1, hnat2] at hcast_ineq
      linarith
    constructor <;> linarith

/-- Natural-number version of Lemma `\ref{unique H}` for `3 ≤ n`. -/
theorem exists_unique_halfPlane_of_hypercubeType_lt_nat {n : ℕ} (hn : 3 ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S.card = 2 ^ (n - 1))
    (ht : hypercubeType S < 2 ^ (n - 3)) :
    ∃ H ∈ halfPlanes n, (S ∩ H).card = hypercubeType S ∧
      ∀ H' ∈ halfPlanes n, H' ≠ H →
        2 ^ (n - 2) - hypercubeType S ≤ (S ∩ H').card ∧ 2 ^ (n - 3) < (S ∩ H').card := by
  have hcast3 : ((2 ^ (n - 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 3) := by
    have : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]; norm_cast
  have hcast2 : ((2 ^ (n - 2) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 2) := by
    have : ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]; norm_cast
  have ht_real : (hypercubeType S : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3) := by
    rw [← hcast3]; exact_mod_cast ht
  obtain ⟨H, hH, hSH, huniq⟩ := exists_unique_halfPlane_of_hypercubeType_lt (by omega) hS ht_real
  refine ⟨H, hH, hSH, fun H' hH' hne ↦ ?_⟩
  obtain ⟨h1, h2⟩ := huniq H' hH' hne
  rw [← hcast2] at h1; rw [← hcast3] at h2
  have hle_t : hypercubeType S ≤ 2 ^ (n - 2) :=
    ht.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← Nat.cast_sub hle_t] at h1
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- Corollary `\ref{typecomp}` for `1 ≤ n`: if `|S| = 2 ^ (n - 1)` and `H ∈ halfPlanes n`
satisfies `((S ∩ H).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 3)`, then `hypercubeType S = (S ∩ H).card`. -/
theorem hypercubeType_eq_of_card_inter_le {n : ℕ} (hn : 1 ≤ n)
    {S H : Finset (Fin n → Bool)} (hS : S.card = 2 ^ (n - 1)) (hH : H ∈ halfPlanes n)
    (hle : ((S ∩ H).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℤ) - 3)) :
    hypercubeType S = (S ∩ H).card := by
  have htype_le : hypercubeType S ≤ (S ∩ H).card := hypercubeType_le_card_inter hH
  rcases eq_or_lt_of_le htype_le with heq | hlt
  · exact heq
  · have ht_lt : (hypercubeType S : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3) :=
      lt_of_lt_of_le (by exact_mod_cast hlt) hle
    obtain ⟨H₀, _, hSH₀, huniq⟩ := exists_unique_halfPlane_of_hypercubeType_lt hn hS ht_lt
    have hne : H ≠ H₀ := fun h ↦ by subst h; omega
    have hgt := (huniq H hH hne).2
    linarith

/-- Natural-number version of Corollary `\ref{typecomp}` for `3 ≤ n`. -/
theorem hypercubeType_eq_of_card_inter_le_nat {n : ℕ} (hn : 3 ≤ n)
    {S H : Finset (Fin n → Bool)} (hS : S.card = 2 ^ (n - 1)) (hH : H ∈ halfPlanes n)
    (hle : (S ∩ H).card ≤ 2 ^ (n - 3)) :
    hypercubeType S = (S ∩ H).card := by
  have hcast3 : ((2 ^ (n - 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 3) := by
    have : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]; norm_cast
  refine hypercubeType_eq_of_card_inter_le (by omega) hS hH ?_
  rw [← hcast3]; exact_mod_cast hle

/-- Corollary `\ref{common}` (sharp `3 ≤ n` repair, generalizing the source by dropping the
redundant type bound on `W`): if `3 ≤ n`, `U` and `W` are adjacent in `derivedNetwork n`, and
`U` has type strictly below `2 ^ (n - 3)`, then a unique half-plane `H ∈ halfPlanes n`
simultaneously realizes `hypercubeType U.1` and `hypercubeType W.1`. -/
theorem exists_unique_halfPlane_common_of_adj {n : ℕ} (hn : 3 ≤ n)
    {U W : derivedVertices n} (hadj : (derivedNetwork n).Adj U W)
    (hU : (hypercubeType U.1 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3)) :
    ∃! H, H ∈ halfPlanes n ∧
      (U.1 ∩ H).card = hypercubeType U.1 ∧ (W.1 ∩ H).card = hypercubeType W.1 := by
  have hcast3 : ((2 ^ (n - 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 3) := by
    have : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]; norm_cast
  have hU_nat : hypercubeType U.1 < 2 ^ (n - 3) := by
    rw [← hcast3] at hU; exact_mod_cast hU
  obtain ⟨H, hH, hUH, huniq⟩ := exists_unique_halfPlane_of_hypercubeType_lt_nat hn U.2 hU_nat
  have hsdiff : (W.1 \ U.1).card = 1 := by
    have h1 := derivedDist_eq_two_mul_card_sdiff W U
    have h2 := (derivedNetwork_adj).mp hadj
    rw [derivedDist_comm] at h1; omega
  have hWH_le : (W.1 ∩ H).card ≤ (U.1 ∩ H).card + 1 := by
    have hsub : W.1 ∩ H ⊆ (U.1 ∩ H) ∪ (W.1 \ U.1) := fun x hx ↦ by
      obtain ⟨hxW, hxH⟩ := mem_inter.mp hx
      by_cases hxU : x ∈ U.1
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxU, hxH⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hxW, hxU⟩))
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hWH_eq : hypercubeType W.1 = (W.1 ∩ H).card :=
    hypercubeType_eq_of_card_inter_le_nat hn W.2 hH (by omega)
  refine ⟨H, ⟨hH, hUH, hWH_eq.symm⟩, fun H' ⟨hH', hUH', _⟩ ↦ ?_⟩
  by_contra hne
  have hgt := (huniq H' hH' hne).2
  omega

/-- Natural-number version of Corollary `\ref{common}` for `3 ≤ n` (generalizing the source by
omitting the redundant type bound on `W`). -/
theorem exists_unique_halfPlane_common_of_adj_nat {n : ℕ} (hn : 3 ≤ n)
    {U W : derivedVertices n} (hadj : (derivedNetwork n).Adj U W)
    (hU : hypercubeType U.1 < 2 ^ (n - 3)) :
    ∃! H, H ∈ halfPlanes n ∧
      (U.1 ∩ H).card = hypercubeType U.1 ∧ (W.1 ∩ H).card = hypercubeType W.1 := by
  have hcast3 : ((2 ^ (n - 3) : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℤ) - 3) := by
    have : ((n : ℤ) - 3) = ((n - 3 : ℕ) : ℤ) := by omega
    rw [this, zpow_natCast]; norm_cast
  exact exists_unique_halfPlane_common_of_adj hn hadj (by rw [← hcast3]; exact_mod_cast hU)

/-- Exact 1-to-1 binder version of Corollary `\ref{common}` (`cwl-2021.tex:391-395`) for `3 ≤ n`,
taking explicit type bounds on both `U` and `W`. -/
theorem exists_unique_halfPlane_common_of_adj_both {n : ℕ} (hn : 3 ≤ n)
    {U W : derivedVertices n} (hadj : (derivedNetwork n).Adj U W)
    (hU : (hypercubeType U.1 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3))
    (_hW : (hypercubeType W.1 : ℝ) < (2 : ℝ) ^ ((n : ℤ) - 3)) :
    ∃! H, H ∈ halfPlanes n ∧
      (U.1 ∩ H).card = hypercubeType U.1 ∧ (W.1 ∩ H).card = hypercubeType W.1 :=
  exists_unique_halfPlane_common_of_adj hn hadj hU

/-- Counterexample at `n = 1` showing Corollary `\ref{common}` fails below `n = 3`. -/
theorem not_exists_common_halfPlane_one :
    ∃ U W : derivedVertices 1, (derivedNetwork 1).Adj U W ∧
      (hypercubeType U.1 : ℝ) < (2 : ℝ) ^ ((1 : ℤ) - 3) ∧
      (hypercubeType W.1 : ℝ) < (2 : ℝ) ^ ((1 : ℤ) - 3) ∧
      ¬ ∃ H ∈ halfPlanes 1,
        (U.1 ∩ H).card = hypercubeType U.1 ∧ (W.1 ∩ H).card = hypercubeType W.1 := by
  let U : derivedVertices 1 := ⟨{fun _ ↦ false}, by decide⟩
  let W : derivedVertices 1 := ⟨{fun _ ↦ true}, by decide⟩
  have hU0 : hypercubeType U.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := U.1)
      (mem_halfPlanes_iff.mpr ⟨0, true, rfl⟩)
    have hem : U.1 ∩ Subcube.hypercubeSlice 0 true = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [U, mem_inter, mem_singleton, Subcube.mem_hypercubeSlice_iff] at hx
        have h2 := hx.2
        rw [hx.1] at h2
        cases h2
    rw [hem, card_empty] at h; omega
  have hW0 : hypercubeType W.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := W.1)
      (mem_halfPlanes_iff.mpr ⟨0, false, rfl⟩)
    have hem : W.1 ∩ Subcube.hypercubeSlice 0 false = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [W, mem_inter, mem_singleton, Subcube.mem_hypercubeSlice_iff] at hx
        have h2 := hx.2
        rw [hx.1] at h2
        cases h2
    rw [hem, card_empty] at h; omega
  refine ⟨U, W, by rw [derivedNetwork_adj, derivedDist_def]; decide,
    by rw [hU0]; norm_num, by rw [hW0]; norm_num, ?_⟩
  rintro ⟨H, hH, hUH, hWH⟩
  obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
  obtain rfl : i = 0 := Fin.eq_zero i
  cases b
  · have heq : U.1 ∩ Subcube.hypercubeSlice 0 false = {fun _ ↦ false} := by
      ext x; simp [U, Subcube.mem_hypercubeSlice_iff]
    rw [heq, card_singleton] at hUH; omega
  · have heq : W.1 ∩ Subcube.hypercubeSlice 0 true = {fun _ ↦ true} := by
      ext x; simp [W, Subcube.mem_hypercubeSlice_iff]
    rw [heq, card_singleton] at hWH; omega

/-- Counterexample at `n = 2` showing Corollary `\ref{common}` fails below `n = 3`. -/
theorem not_exists_common_halfPlane_two :
    ∃ U W : derivedVertices 2, (derivedNetwork 2).Adj U W ∧
      (hypercubeType U.1 : ℝ) < (2 : ℝ) ^ ((2 : ℤ) - 3) ∧
      (hypercubeType W.1 : ℝ) < (2 : ℝ) ^ ((2 : ℤ) - 3) ∧
      ¬ ∃ H ∈ halfPlanes 2,
        (U.1 ∩ H).card = hypercubeType U.1 ∧ (W.1 ∩ H).card = hypercubeType W.1 := by
  let U : derivedVertices 2 := ⟨{![false, false], ![false, true]}, by decide⟩
  let W : derivedVertices 2 := ⟨{![false, false], ![true, false]}, by decide⟩
  have hU0 : hypercubeType U.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := U.1)
      (mem_halfPlanes_iff.mpr ⟨0, true, rfl⟩)
    have hem : U.1 ∩ Subcube.hypercubeSlice 0 true = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [U, mem_inter, mem_insert, mem_singleton,
          Subcube.mem_hypercubeSlice_iff] at hx
        rcases hx.1 with rfl | rfl <;> simp at hx
    rw [hem, card_empty] at h; omega
  have hW0 : hypercubeType W.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := W.1)
      (mem_halfPlanes_iff.mpr ⟨1, true, rfl⟩)
    have hem : W.1 ∩ Subcube.hypercubeSlice 1 true = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [W, mem_inter, mem_insert, mem_singleton,
          Subcube.mem_hypercubeSlice_iff] at hx
        rcases hx.1 with rfl | rfl <;> simp at hx
    rw [hem, card_empty] at h; omega
  refine ⟨U, W, by rw [derivedNetwork_adj, derivedDist_def]; decide,
    by rw [hU0]; norm_num, by rw [hW0]; norm_num, ?_⟩
  rintro ⟨H, hH, hUH, hWH⟩
  obtain ⟨i, b, rfl⟩ := mem_halfPlanes_iff.mp hH
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> cases b
  · have hsub : U.1 ⊆ Subcube.hypercubeSlice 0 false := fun x hx ↦ by
      simp only [U, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Subcube.mem_hypercubeSlice_iff]
    rw [inter_eq_left.mpr hsub, U.2] at hUH; omega
  · have heq : W.1 ∩ Subcube.hypercubeSlice 0 true = {![true, false]} := by
      ext x; simp only [W, mem_inter, mem_insert, mem_singleton, Subcube.mem_hypercubeSlice_iff]
      constructor
      · rintro ⟨rfl | rfl, h0⟩ <;> [simp at h0; rfl]
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
    rw [heq, card_singleton] at hWH; omega
  · have heq : U.1 ∩ Subcube.hypercubeSlice 1 false = {![false, false]} := by
      ext x; simp only [U, mem_inter, mem_insert, mem_singleton, Subcube.mem_hypercubeSlice_iff]
      constructor
      · rintro ⟨rfl | rfl, h1⟩ <;> [rfl; simp at h1]
      · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
    rw [heq, card_singleton] at hUH; omega
  · have heq : U.1 ∩ Subcube.hypercubeSlice 1 true = {![false, true]} := by
      ext x; simp only [U, mem_inter, mem_insert, mem_singleton, Subcube.mem_hypercubeSlice_iff]
      constructor
      · rintro ⟨rfl | rfl, h1⟩ <;> [simp at h1; rfl]
      · rintro rfl; exact ⟨Or.inr rfl, rfl⟩
    rw [heq, card_singleton] at hUH; omega

private lemma nat_dist_hypercubeType_le_one_of_adj {n : ℕ} (hn : 1 ≤ n)
    {U W : derivedVertices n} (hadj : (derivedNetwork n).Adj U W) :
    Nat.dist (hypercubeType U.1) (hypercubeType W.1) ≤ 1 := by
  have hstep : ∀ A B : derivedVertices n, (derivedNetwork n).Adj A B →
      hypercubeType B.1 ≤ hypercubeType A.1 + 1 := by
    intro A B hAB
    obtain ⟨H, hH, hAH⟩ := exists_mem_halfPlanes_card_inter_eq hn A.1
    have hB_le : hypercubeType B.1 ≤ (B.1 ∩ H).card := hypercubeType_le_card_inter hH
    have hsdiff : (B.1 \ A.1).card = 1 := by
      have h1 := derivedDist_eq_two_mul_card_sdiff B A
      have h2 := (derivedNetwork_adj).mp hAB
      rw [derivedDist_comm] at h1; omega
    have hsub : B.1 ∩ H ⊆ (A.1 ∩ H) ∪ (B.1 \ A.1) := fun x hx ↦ by
      obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
      by_cases hxA : x ∈ A.1
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxA, hxH⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hxB, hxA⟩))
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h1 := hstep U W hadj
  have h2 := hstep W U hadj.symm
  rw [Nat.dist]; omega

/-- Proposition `\ref{prop8}`(1): for `1 ≤ n`, the type sequence of any partition path is
circular continuous. -/
theorem isCircularContinuous_typeSeq {n : ℕ} (hn : 1 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F) :
    IsCircularContinuous (fun i : Fin (2 ^ (n - 1)) ↦ hypercubeType (F i.castSucc).1) := by
  have hF' := (isPartitionPath_iff hn).mp hF
  rw [isCircularContinuous_iff]
  intro i j hij
  by_cases hwrap : i.val + 1 = 2 ^ (n - 1)
  · have hj0 : j = 0 := Fin.ext (by rw [hij, hwrap, Nat.mod_self]; rfl)
    have hisucc : i.succ = Fin.last (2 ^ (n - 1)) := Fin.ext (by simp [hwrap])
    have hcompl : hypercubeType (F j.castSucc).1 = hypercubeType (F i.succ).1 := by
      rw [hj0, hisucc, hF'.2.1, derivedCompl_val,
        hypercubeType_compl hn (le_of_eq (F 0).2.symm), Fin.castSucc_zero]
      have hcard := (F 0).2
      omega
    rw [hcompl]
    exact nat_dist_hypercubeType_le_one_of_adj hn (hF'.2.2 i)
  · have hj_eq : j.castSucc = i.succ := Fin.ext (by
      rw [Fin.val_castSucc, hij, Nat.mod_eq_of_lt (by have := i.isLt; omega)]; simp)
    rw [hj_eq]
    exact nat_dist_hypercubeType_le_one_of_adj hn (hF'.2.2 i)

private def partitionPathCycle {n : ℕ} (hn : 1 ≤ n)
    (F : Fin (2 ^ (n - 1) + 1) → derivedVertices n) (r : ℕ) : derivedVertices n :=
  let m : Fin (2 ^ (n - 1)) := ⟨r % 2 ^ (n - 1), Nat.mod_lt r (by positivity)⟩
  if (r / 2 ^ (n - 1)) % 2 = 0 then F m.castSucc else derivedCompl hn (F m.castSucc)

private lemma partitionPathCycle_add_half {n : ℕ} (hn : 1 ≤ n)
    (F : Fin (2 ^ (n - 1) + 1) → derivedVertices n) (r : ℕ) :
    partitionPathCycle hn F (r + 2 ^ (n - 1)) =
      derivedCompl hn (partitionPathCycle hn F r) := by
  have hK : 0 < 2 ^ (n - 1) := by positivity
  have hdiv : (r + 2 ^ (n - 1)) / 2 ^ (n - 1) = r / 2 ^ (n - 1) + 1 := Nat.add_div_right r hK
  have hmod : (r + 2 ^ (n - 1)) % 2 ^ (n - 1) = r % 2 ^ (n - 1) := Nat.add_mod_right r _
  dsimp only [partitionPathCycle]
  have hm_eq : (⟨(r + 2 ^ (n - 1)) % 2 ^ (n - 1), Nat.mod_lt _ hK⟩ : Fin (2 ^ (n - 1))) =
      ⟨r % 2 ^ (n - 1), Nat.mod_lt r hK⟩ := Fin.ext hmod
  rw [hdiv, hm_eq]
  split_ifs with h1 h2
  · omega
  · exact (derivedCompl_derivedCompl hn _).symm
  · rfl
  · omega

private lemma partitionPathCycle_adj_succ {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F) (r : ℕ) :
    (derivedNetwork n).Adj (partitionPathCycle hn F r) (partitionPathCycle hn F (r + 1)) := by
  have hF' := (isPartitionPath_iff hn).mp hF
  have hK : 0 < 2 ^ (n - 1) := by positivity
  by_cases hwrap : r % 2 ^ (n - 1) + 1 = 2 ^ (n - 1)
  · have hr1_eq : r + 1 = (r / 2 ^ (n - 1) + 1) * 2 ^ (n - 1) := by
      calc
        r + 1 = 2 ^ (n - 1) * (r / 2 ^ (n - 1)) + r % 2 ^ (n - 1) + 1 := by rw [Nat.div_add_mod]
        _ = 2 ^ (n - 1) * (r / 2 ^ (n - 1)) + 2 ^ (n - 1) := by omega
        _ = (r / 2 ^ (n - 1) + 1) * 2 ^ (n - 1) := by ring
    have hdiv1 : (r + 1) / 2 ^ (n - 1) = r / 2 ^ (n - 1) + 1 := by
      rw [hr1_eq, Nat.mul_div_left _ hK]
    have hmod1 : (r + 1) % 2 ^ (n - 1) = 0 := by
      rw [hr1_eq, Nat.mul_mod_left]
    let m : Fin (2 ^ (n - 1)) := ⟨r % 2 ^ (n - 1), Nat.mod_lt r hK⟩
    have hadj_m := hF'.2.2 m
    have hm_succ : m.succ = Fin.last (2 ^ (n - 1)) := Fin.ext (by simp [m, hwrap])
    rw [hm_succ, hF'.2.1] at hadj_m
    have hm_val : (⟨r % 2 ^ (n - 1), Nat.mod_lt r hK⟩ : Fin (2 ^ (n - 1))).castSucc =
        m.castSucc := rfl
    have h0_val : (⟨(r + 1) % 2 ^ (n - 1), Nat.mod_lt (r + 1) hK⟩ :
        Fin (2 ^ (n - 1))).castSucc = 0 := by
      ext; simp [hmod1]
    dsimp only [partitionPathCycle]
    rw [hdiv1, hm_val, h0_val]
    split_ifs with h1 h2
    · omega
    · exact hadj_m
    · rw [derivedNetwork_adj]
      have h1' : derivedDist (derivedCompl hn (F m.castSucc)) (F 0) =
          derivedDist (F m.castSucc) (derivedCompl hn (F 0)) := by
        simpa [derivedCompl_derivedCompl] using
          derivedDist_compl_compl hn (F m.castSucc) (derivedCompl hn (F 0))
      rw [h1']
      exact (derivedNetwork_adj).mp hadj_m
    · omega
  · have hr_lt : r % 2 ^ (n - 1) + 1 < 2 ^ (n - 1) :=
      Nat.lt_of_le_of_ne (Nat.mod_lt r hK) hwrap
    have h1 : r + 1 = 2 ^ (n - 1) * (r / 2 ^ (n - 1)) + (r % 2 ^ (n - 1) + 1) := by
      calc
        r + 1 = 2 ^ (n - 1) * (r / 2 ^ (n - 1)) + r % 2 ^ (n - 1) + 1 := by rw [Nat.div_add_mod]
        _ = 2 ^ (n - 1) * (r / 2 ^ (n - 1)) + (r % 2 ^ (n - 1) + 1) := by omega
    have hdiv1 : (r + 1) / 2 ^ (n - 1) = r / 2 ^ (n - 1) := by
      rw [h1, Nat.mul_add_div hK, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod1 : (r + 1) % 2 ^ (n - 1) = r % 2 ^ (n - 1) + 1 := by
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    let m : Fin (2 ^ (n - 1)) := ⟨r % 2 ^ (n - 1), Nat.mod_lt r hK⟩
    have hadj_m := hF'.2.2 m
    have hm1 : (⟨(r + 1) % 2 ^ (n - 1), Nat.mod_lt (r + 1) hK⟩ : Fin (2 ^ (n - 1))).castSucc =
        m.succ := Fin.ext (by simp [m, hmod1])
    dsimp only [partitionPathCycle]
    rw [hdiv1, hm1]
    change (derivedNetwork n).Adj
      (if (r / 2 ^ (n - 1)) % 2 = 0 then F m.castSucc else derivedCompl hn (F m.castSucc))
      (if (r / 2 ^ (n - 1)) % 2 = 0 then F m.succ else derivedCompl hn (F m.succ))
    split_ifs
    · exact hadj_m
    · rw [derivedNetwork_adj, derivedDist_compl_compl hn]
      exact (derivedNetwork_adj).mp hadj_m

private lemma derivedDist_partitionPathCycle_eq {n : ℕ} {hn : 1 ≤ n}
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath hn F)
    (i : ℕ) :
    ∀ d ≤ 2 ^ (n - 1),
      derivedDist (partitionPathCycle hn F i) (partitionPathCycle hn F (i + d)) = 2 * d := by
  have hle : ∀ a b : ℕ,
      derivedDist (partitionPathCycle hn F a) (partitionPathCycle hn F (a + b)) ≤ 2 * b := by
    intro a b
    induction b with
    | zero => simp
    | succ b ih =>
      have hadj := (derivedNetwork_adj).mp (partitionPathCycle_adj_succ hF (a + b))
      have htri := derivedDist_triangle (partitionPathCycle hn F a)
        (partitionPathCycle hn F (a + b)) (partitionPathCycle hn F (a + b + 1))
      rw [← add_assoc]; omega
  intro d hd
  have h1 := hle i d
  have h2 := hle (i + d) (2 ^ (n - 1) - d)
  have hsum : i + d + (2 ^ (n - 1) - d) = i + 2 ^ (n - 1) := by omega
  rw [hsum, partitionPathCycle_add_half hn] at h2
  have htot := derivedDist_self_derivedCompl hn (partitionPathCycle hn F i)
  have htri := derivedDist_triangle (partitionPathCycle hn F i)
    (partitionPathCycle hn F (i + d)) (derivedCompl hn (partitionPathCycle hn F i))
  rw [two_pow_eq_two_mul hn] at htot
  omega

private lemma hypercubeType_partitionPathCycle {n : ℕ} (hn : 1 ≤ n)
    (F : Fin (2 ^ (n - 1) + 1) → derivedVertices n) (r : ℕ) :
    hypercubeType (partitionPathCycle hn F r).1 =
      hypercubeType (F (⟨r % 2 ^ (n - 1), Nat.mod_lt r (by positivity)⟩ :
        Fin (2 ^ (n - 1))).castSucc).1 := by
  dsimp only [partitionPathCycle]
  split_ifs with h
  · rfl
  · rw [derivedCompl_val, hypercubeType_compl hn (le_of_eq (F _).2.symm)]
    have hcard :=
      (F (⟨r % 2 ^ (n - 1), Nat.mod_lt r (by positivity)⟩ : Fin (2 ^ (n - 1))).castSucc).2
    omega

/-- Proposition `\ref{prop8}`(2), window form: for `3 ≤ n`, every cyclic window of length
`2 ^ (n - 2)` in the type sequence of a partition path contains an entry `≥ 2 ^ (n - 3)`. -/
theorem exists_typeSeq_ge_in_window {n : ℕ} (hn : 3 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath (by omega) F)
    (i : Fin (2 ^ (n - 1))) :
    ∃ d < 2 ^ (n - 2), 2 ^ (n - 3) ≤ hypercubeType
      (F (⟨(i.val + d) % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩ :
        Fin (2 ^ (n - 1))).castSucc).1 := by
  have hn1 : 1 ≤ n := by omega
  by_contra hnone
  push Not at hnone
  have hsmall : ∀ d < 2 ^ (n - 2),
      hypercubeType (partitionPathCycle hn1 F (i.val + d)).1 < 2 ^ (n - 3) := fun d hd ↦ by
    rw [hypercubeType_partitionPathCycle]
    exact hnone d hd
  have hpos_win : 0 < 2 ^ (n - 2) := by positivity
  have hex : ∀ d < 2 ^ (n - 2), ∃ H ∈ halfPlanes n,
      ((partitionPathCycle hn1 F (i.val + d)).1 ∩ H).card =
        hypercubeType (partitionPathCycle hn1 F (i.val + d)).1 ∧
      ∀ H' ∈ halfPlanes n, H' ≠ H →
        2 ^ (n - 3) < ((partitionPathCycle hn1 F (i.val + d)).1 ∩ H').card := by
    intro d hd
    obtain ⟨H, hH, hcard, huniq⟩ := exists_unique_halfPlane_of_hypercubeType_lt_nat hn
      (partitionPathCycle hn1 F (i.val + d)).2 (hsmall d hd)
    exact ⟨H, hH, hcard, fun H' hH' hne ↦ (huniq H' hH' hne).2⟩
  obtain ⟨H, hH, hcard0, huniq0⟩ := hex 0 hpos_win
  have hcommon : ∀ d < 2 ^ (n - 2),
      ((partitionPathCycle hn1 F (i.val + d)).1 ∩ H).card =
        hypercubeType (partitionPathCycle hn1 F (i.val + d)).1 := by
    intro d
    induction d with
    | zero => intro _; simpa using hcard0
    | succ d ih =>
      intro hd
      have hd' : d < 2 ^ (n - 2) := by omega
      have ih' := ih hd'
      have hle : ((partitionPathCycle hn1 F (i.val + (d + 1))).1 ∩ H).card ≤ 2 ^ (n - 3) := by
        have hstep := (derivedNetwork_adj).mp (partitionPathCycle_adj_succ hF (i.val + d))
        have hsdiff : ((partitionPathCycle hn1 F (i.val + d + 1)).1 \
            (partitionPathCycle hn1 F (i.val + d)).1).card = 1 := by
          have h := derivedDist_eq_two_mul_card_sdiff
            (partitionPathCycle hn1 F (i.val + d + 1)) (partitionPathCycle hn1 F (i.val + d))
          rw [derivedDist_comm] at h; omega
        have hsub : (partitionPathCycle hn1 F (i.val + d + 1)).1 ∩ H ⊆
            ((partitionPathCycle hn1 F (i.val + d)).1 ∩ H) ∪
            ((partitionPathCycle hn1 F (i.val + d + 1)).1 \
              (partitionPathCycle hn1 F (i.val + d)).1) := by
          intro x hx; obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
          by_cases hmem : x ∈ (partitionPathCycle hn1 F (i.val + d)).1
          · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hmem, hx2⟩))
          · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hx1, hmem⟩))
        have hcard_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hlt := hsmall d hd'
        rw [← add_assoc]; omega
      exact (hypercubeType_eq_of_card_inter_le_nat hn
        (partitionPathCycle hn1 F (i.val + (d + 1))).2 hH hle).symm
  let dmax : ℕ := 2 ^ (n - 2) - 1
  have hdmax : dmax < 2 ^ (n - 2) := Nat.sub_lt hpos_win Nat.one_pos
  have h0_eq := hcommon 0 hpos_win
  have hm_eq := hcommon dmax hdmax
  have hlt0 := hsmall 0 hpos_win
  have hltm := hsmall dmax hdmax
  simp only [add_zero] at h0_eq hlt0
  let Hsub : derivedVertices n := ⟨H, by
    rw [mem_halfPlanes_iff] at hH
    obtain ⟨j, b, rfl⟩ := hH
    exact card_hypercubeSlice j b⟩
  have hd0 : derivedDist (partitionPathCycle hn1 F i.val) (derivedCompl hn1 Hsub) =
      2 * hypercubeType (partitionPathCycle hn1 F i.val).1 := by
    rw [derivedDist_derivedCompl, h0_eq]
  have hdm : derivedDist (partitionPathCycle hn1 F (i.val + dmax)) (derivedCompl hn1 Hsub) =
      2 * hypercubeType (partitionPathCycle hn1 F (i.val + dmax)).1 := by
    rw [derivedDist_derivedCompl, hm_eq]
  have hdist_eq := derivedDist_partitionPathCycle_eq hF i.val dmax (by
    have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ']
      simp [show n - 1 - 1 = n - 2 by omega]
    omega)
  have htri := derivedDist_triangle (partitionPathCycle hn1 F i.val)
    (derivedCompl hn1 Hsub) (partitionPathCycle hn1 F (i.val + dmax))
  rw [derivedDist_comm (derivedCompl hn1 Hsub) (partitionPathCycle hn1 F (i.val + dmax))] at htri
  have h2pow3 : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 2), pow_succ']
    simp [show n - 2 - 1 = n - 3 by omega]
  omega

/-- Proposition `\ref{prop8}`(2): for `3 ≤ n`, every partition path has at least two distinct
indices `i ≠ j` with `hypercubeType (F i.castSucc).1 ≥ 2 ^ (n - 3)`. -/
theorem exists_two_typeSeq_ge {n : ℕ} (hn : 3 ≤ n)
    {F : Fin (2 ^ (n - 1) + 1) → derivedVertices n} (hF : IsPartitionPath (by omega) F) :
    ∃ i j : Fin (2 ^ (n - 1)), i ≠ j ∧
      2 ^ (n - 3) ≤ hypercubeType (F i.castSucc).1 ∧
      2 ^ (n - 3) ≤ hypercubeType (F j.castSucc).1 := by
  have h2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 1), pow_succ']
    simp [show n - 1 - 1 = n - 2 by omega]
  have hpos2 : 0 < 2 ^ (n - 2) := by positivity
  obtain ⟨d₁, hd₁, hge₁⟩ := exists_typeSeq_ge_in_window hn hF ⟨0, by omega⟩
  obtain ⟨d₂, hd₂, hge₂⟩ := exists_typeSeq_ge_in_window hn hF ⟨2 ^ (n - 2), by omega⟩
  refine ⟨⟨(0 + d₁) % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩,
    ⟨(2 ^ (n - 2) + d₂) % 2 ^ (n - 1), Nat.mod_lt _ (by positivity)⟩, ?_, hge₁, hge₂⟩
  intro heq
  have hval := congrArg Fin.val heq
  dsimp at hval
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Counterexample at `n = 2` showing Proposition `\ref{prop8}`(2) fails below `n = 3`. -/
theorem not_exists_two_typeSeq_ge_two :
    ∃ F : Fin (2 ^ (2 - 1) + 1) → derivedVertices 2,
      IsPartitionPath (by decide : 1 ≤ 2) F ∧
      ∀ i : Fin (2 ^ (2 - 1)),
        (hypercubeType (F i.castSucc).1 : ℝ) = 0 ∧
        (hypercubeType (F i.castSucc).1 : ℝ) < (2 : ℝ) ^ ((2 : ℤ) - 3) := by
  let S₀ : derivedVertices 2 := ⟨{![false, false], ![false, true]}, by decide⟩
  let S₁ : derivedVertices 2 := ⟨{![false, false], ![true, false]}, by decide⟩
  let S₂ : derivedVertices 2 := ⟨{![true, false], ![true, true]}, by decide⟩
  let F : Fin 3 → derivedVertices 2 := ![S₀, S₁, S₂]
  have h0 : hypercubeType S₀.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := S₀.1)
      (mem_halfPlanes_iff.mpr ⟨0, true, rfl⟩)
    have hem : S₀.1 ∩ Subcube.hypercubeSlice 0 true = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [S₀, mem_inter, mem_insert, mem_singleton,
          Subcube.mem_hypercubeSlice_iff] at hx
        rcases hx.1 with rfl | rfl <;> simp at hx
    rw [hem, card_empty] at h; omega
  have h1 : hypercubeType S₁.1 = 0 := by
    have h := hypercubeType_le_card_inter (S := S₁.1)
      (mem_halfPlanes_iff.mpr ⟨1, true, rfl⟩)
    have hem : S₁.1 ∩ Subcube.hypercubeSlice 1 true = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
        simp only [S₁, mem_inter, mem_insert, mem_singleton,
          Subcube.mem_hypercubeSlice_iff] at hx
        rcases hx.1 with rfl | rfl <;> simp at hx
    rw [hem, card_empty] at h; omega
  refine ⟨F, (isPartitionPath_iff (by decide : 1 ≤ 2)).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab (by decide)
  · exact Subtype.ext (by rw [derivedCompl_val]; decide)
  · intro i; fin_cases i <;> rw [derivedNetwork_adj, derivedDist_def] <;> decide
  · intro i
    have hi : i.val = 0 ∨ i.val = 1 := by
      have hlt : i.val < 2 := by simpa using i.isLt
      omega
    rcases hi with hi0 | hi1
    · have heq : i = 0 := Fin.ext hi0
      subst heq
      have hF0 : F (Fin.castSucc 0) = S₀ := rfl
      rw [hF0, h0]
      norm_num
    · have heq : i = 1 := Fin.ext hi1
      subst heq
      have hF1 : F (Fin.castSucc 1) = S₁ := rfl
      rw [hF1, h1]
      norm_num

/-- Counterexample at `n = 1` showing Proposition `\ref{prop8}`(2) fails below `n = 3`. -/
theorem not_exists_two_typeSeq_ge_one :
    ∃ F : Fin (2 ^ (1 - 1) + 1) → derivedVertices 1,
      IsPartitionPath (by decide : 1 ≤ 1) F ∧
      (∀ i : Fin (2 ^ (1 - 1)),
        (hypercubeType (F i.castSucc).1 : ℝ) = 0 ∧
        (hypercubeType (F i.castSucc).1 : ℝ) < (2 : ℝ) ^ ((1 : ℤ) - 3)) ∧
      ¬ ∃ i j : Fin (2 ^ (1 - 1)), i ≠ j ∧
        (2 : ℝ) ^ ((1 : ℤ) - 3) ≤ (hypercubeType (F i.castSucc).1 : ℝ) ∧
        (2 : ℝ) ^ ((1 : ℤ) - 3) ≤ (hypercubeType (F j.castSucc).1 : ℝ) := by
  let e : (Fin 1 → Bool) ≃ Fin (2 ^ 1) := Fintype.equivFinOfCardEq (by simp)
  let F := equivToPartitionPath (by decide : 1 ≤ 1) e
  refine ⟨F, isPartitionPath_equivToPartitionPath (by decide : 1 ≤ 1) e, fun i ↦ ?_, ?_⟩
  · have hle := two_mul_hypercubeType_le_card (by decide : 1 ≤ 1) (F i.castSucc).1
    have hcard := (F i.castSucc).2
    have ht0 : hypercubeType (F i.castSucc).1 = 0 := by omega
    rw [ht0]
    norm_num
  · rintro ⟨i, j, hij, _⟩
    exact hij (Fin.ext (by have := i.isLt; have := j.isLt; omega))

end Papers.arxiv_2108_08177
