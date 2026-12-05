module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Roche-Newton, Audie Warren,
   "Additive and multiplicative Sidon sets", arXiv:2103.13066 (v1),
   https://arxiv.org/abs/2103.13066. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.LowEnergyThreshold
public import PaperLib.Combinatorics.Additive.SidonSubset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.Combinatorics.Additive.SolymosiEnergy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.NumberTheory.Chebyshev
import Papers.arxiv_2103_13066.PrimeProductConstruction
import Papers.arxiv_2103_13066.ProbabilisticSidonBounds

/-!
# Balog–Wooley Construction, Energy Obstructions, Small-Sumset Bound, and Green–Peluse Set

Formalizes Theorem 3.6, Section 3.3, Section 4.1, and Section 4.2 of
Oliver Roche-Newton and Audie Warren, *"Additive and multiplicative Sidon sets"*
(`arXiv:2103.13066v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `LowEnergySubsetBound`, `RudnevShkredovStevensEnergyConjecture`, `BalogWooleyPartitionBound`,
  `KlurmanPohoataDoublingConjecture`: public abbreviations for the energy and doubling
  conjectures and partition bounds.
* `balogWooleySlice`, `balogWooleySet`, `card_balogWooleySet_two`,
  `max_lowEnergyCardWith_balogWooleySet_le`, `max_lowEnergyCard_balogWooleySet_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCard_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCardWith_le`,
  `not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_lt`,
  `not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt`,
  `not_forall_finset_rpow_le_max_lowEnergyCard_of_five_sixths_lt`,
  `not_forall_finset_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt`: Balog–Wooley dyadic-AP
  construction and `|A|^{5/6}` low-energy subset upper bounds.
* `balogWooleyPartitionBound_zero_witness`, `lowEnergySubsetBound_three_witness`,
  `not_lowEnergySubsetBound_of_lt_seven_thirds`, `not_balogWooleyPartitionBound_of_two_thirds_lt`,
  `exists_const_max_sidon_ge_of_lowEnergySubsetBound`,
  `klurmanPohoataSidonConjecture_of_lowEnergySubsetBound`,
  `exists_const_max_sidon_ge_five_ninths_sub_of_rss`,
  `klurmanPohoataSidonConjecture_of_rudnevShkredovStevensEnergyConjecture`,
  `not_lowEnergySubsetBound_of_not_klurmanPohoataSidonConjecture`,
  `not_rudnevShkredovStevensEnergyConjecture_of_not_klurmanPohoataSidonConjecture`: Balog–Wooley
  obstructions, non-vacuity witnesses, and conditional reductions to
  `Real.KlurmanPohoataSidonConjecture`.
* `mulSidon_lower_bound_of_small_sumset`, `exists_finset_doubling_log_sq_and_maxMulSidonCard_le`,
  `not_forall_eps_maxMulSidonCard_ge_of_doubling_log_sq`,
  `not_forall_eps_maxMulSidonCard_ge_of_doubling_log_rpow`,
  `not_exists_const_rpow_gt_two_thirds_mulSidon_of_doubling_log_sq`: Solymosi small-sumset lower
  bound `\eqref{optimal}` and polylogarithmic doubling refutation of `\eqref{conj3}`.
* `greenPeluseSet`, `four_le_card_greenPeluseSet_three`,
  `primeCounting_cube_le_nine_mul_card_greenPeluseSet`,
  `eventually_maxAddSidonCard_greenPeluseSet_le`, `maxMulSidonCard_greenPeluseSet_le_rpow`,
  `exists_greenPeluse_max_add_mul_sidon_le`, `exists_four_prod_of_card_gt_greenPeluseSet`:
  Green–Peluse triple-prime product construction and explicit quadruple extraction.

## Source correspondence

* Section 3.2, Question 3.3 (`\label{question}`, lines 454–459) and Theorem 3.6
  (`\label{thm:tupper}`, lines 525–561): `balogWooleySlice`, `balogWooleySet`,
  `card_balogWooleySet_two`, `max_lowEnergyCardWith_balogWooleySet_le`,
  `max_lowEnergyCard_balogWooleySet_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCard_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCardWith_le`,
  `not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_lt`,
  `not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt`,
  `not_forall_finset_rpow_le_max_lowEnergyCard_of_five_sixths_lt`,
  `not_forall_finset_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt`.
* Section 3.3, `\eqref{BW}` and `\eqref{BWvariant}` (lines 466–471, 568–577):
  `LowEnergySubsetBound`, `RudnevShkredovStevensEnergyConjecture`, `BalogWooleyPartitionBound`,
  `balogWooleyPartitionBound_zero_witness`, `lowEnergySubsetBound_three_witness`,
  `not_lowEnergySubsetBound_of_lt_seven_thirds`, `not_balogWooleyPartitionBound_of_two_thirds_lt`,
  `exists_const_max_sidon_ge_of_lowEnergySubsetBound`,
  `klurmanPohoataSidonConjecture_of_lowEnergySubsetBound`,
  `exists_const_max_sidon_ge_five_ninths_sub_of_rss`,
  `klurmanPohoataSidonConjecture_of_rudnevShkredovStevensEnergyConjecture`,
  `not_lowEnergySubsetBound_of_not_klurmanPohoataSidonConjecture`,
  `not_rudnevShkredovStevensEnergyConjecture_of_not_klurmanPohoataSidonConjecture`.
* Section 4.1, `\eqref{conj3}` and `\eqref{optimal}` (lines 579–590):
  `KlurmanPohoataDoublingConjecture`, `mulSidon_lower_bound_of_small_sumset`,
  `exists_finset_doubling_log_sq_and_maxMulSidonCard_le`,
  `not_forall_eps_maxMulSidonCard_ge_of_doubling_log_sq`,
  `not_forall_eps_maxMulSidonCard_ge_of_doubling_log_rpow`,
  `not_exists_const_rpow_gt_two_thirds_mulSidon_of_doubling_log_sq`.
* Section 4.2, Green–Peluse construction (lines 591–600): `greenPeluseSet`,
  `four_le_card_greenPeluseSet_three`, `eventually_maxAddSidonCard_greenPeluseSet_le`,
  `maxMulSidonCard_greenPeluseSet_le_rpow`, `exists_greenPeluse_max_add_mul_sidon_le`,
  `exists_four_prod_of_card_gt_greenPeluseSet`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_13066

open Finset Filter
open scoped Pointwise Combinatorics.Additive Nat.Prime

/-! ### 1. Balog–Wooley Construction and Theorem 3.6 -/

/-- The `j`-th dyadic arithmetic progression slice `{(2 * i - 1) * 2 ^ j : 1 ≤ i ≤ N ^ 2}`. -/
noncomputable def balogWooleySlice (N j : ℕ) : Finset ℝ :=
  (Finset.Icc 1 (N ^ 2)).image fun i : ℕ ↦ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j

/-- Definitional unfolding of `balogWooleySlice`. -/
theorem balogWooleySlice_def (N j : ℕ) : balogWooleySlice N j =
    (Finset.Icc 1 (N ^ 2)).image fun i : ℕ ↦ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j := by rfl

/-- Membership characterization for `balogWooleySlice N j`. -/
@[simp] theorem mem_balogWooleySlice {N j : ℕ} {x : ℝ} : x ∈ balogWooleySlice N j ↔
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ N ^ 2 ∧ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j = x := by
  simp only [balogWooleySlice, mem_image, mem_Icc, and_assoc]

/-- The Balog–Wooley set `⋃_{1 ≤ j ≤ N} balogWooleySlice N j` of cardinality `N ^ 3`. -/
noncomputable def balogWooleySet (N : ℕ) : Finset ℝ :=
  (Finset.Icc 1 N).biUnion (balogWooleySlice N)

/-- Definitional unfolding of `balogWooleySet`. -/
theorem balogWooleySet_def (N : ℕ) :
    balogWooleySet N = (Finset.Icc 1 N).biUnion (balogWooleySlice N) := by rfl

/-- Membership characterization for `balogWooleySet N`. -/
theorem mem_balogWooleySet {N : ℕ} {x : ℝ} :
    x ∈ balogWooleySet N ↔ ∃ j ∈ Finset.Icc 1 N, x ∈ balogWooleySlice N j := by
  simp only [balogWooleySet, mem_biUnion]

private lemma odd_mul_two_pow_real_inj {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
    (heq : ((2 * i₁ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j₁ = ((2 * i₂ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hn : (2 * i₁ - 1) * 2 ^ j₁ = (2 * i₂ - 1) * 2 ^ j₂ :=
    Nat.cast_injective (R := ℝ) (by push_cast; exact heq)
  have hle : ∀ {a b x y : ℕ}, 1 ≤ a → x ≤ y →
      (2 * a - 1) * 2 ^ x = (2 * b - 1) * 2 ^ y → x = y := fun {a b x y} _ hxy h ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hxy; rcases k with _ | k; · rfl
    have h1 : (2 * a - 1) * 2 ^ x = ((2 * b - 1) * 2 ^ k * 2) * 2 ^ x := by
      rw [h, pow_add, pow_succ]; ring
    have := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) x) h1; omega
  have hj := (le_total j₁ j₂).elim (hle hi₁ · hn) fun h ↦ (hle hi₂ h hn.symm).symm
  subst hj; have := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) j₁) hn
  exact ⟨by omega, rfl⟩

/-- Exact cardinality `#(balogWooleySlice N j) = N ^ 2`. -/
@[simp] theorem card_balogWooleySlice (N j : ℕ) : #(balogWooleySlice N j) = N ^ 2 := by
  rw [balogWooleySlice, card_image_of_injOn]; · simp
  intro i₁ hi₁ i₂ hi₂ heq; rw [mem_coe, mem_Icc] at hi₁ hi₂
  exact (odd_mul_two_pow_real_inj hi₁.1 hi₂.1 heq).1

/-- Distinct slices `balogWooleySlice N j` are pairwise disjoint. -/
theorem pairwiseDisjoint_balogWooleySlice (N : ℕ) :
    (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint (balogWooleySlice N) := by
  intro j₁ _ j₂ _ hne; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
  rcases mem_balogWooleySlice.mp hx₁ with ⟨i₁, hi₁, _, rfl⟩
  rcases mem_balogWooleySlice.mp hx₂ with ⟨i₂, hi₂, _, heq⟩
  exact hne (odd_mul_two_pow_real_inj hi₁ hi₂ heq.symm).2

/-- Exact cardinality `#(balogWooleySet N) = N ^ 3`. -/
@[simp] theorem card_balogWooleySet (N : ℕ) : #(balogWooleySet N) = N ^ 3 := by
  rw [balogWooleySet, card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦
    pairwiseDisjoint_balogWooleySlice N (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne]
  simp only [card_balogWooleySlice, sum_const, Nat.card_Icc, smul_eq_mul]
  cases N with | zero => simp | succ n => rw [show n + 1 + 1 - 1 = n + 1 by omega]; ring

/-- Concrete non-vacuity witness: `balogWooleySet 2` has cardinality `8`. -/
theorem card_balogWooleySet_two : #(balogWooleySet 2) = 8 := by simp

/-- Upper bound `#(balogWooleySet N * balogWooleySet N) ≤ 4 * N ^ 5`. -/
theorem card_mul_self_balogWooleySet_le (N : ℕ) :
    #(balogWooleySet N * balogWooleySet N) ≤ 4 * N ^ 5 := by
  let T : Finset (ℕ × ℕ) := Finset.Icc 1 (2 * N ^ 4) ×ˢ Finset.Icc 2 (2 * N)
  have hsub : balogWooleySet N * balogWooleySet N ⊆
      T.image fun p ↦ ((2 * p.1 - 1 : ℕ) : ℝ) * (2 : ℝ) ^ p.2 := fun z hz ↦ by
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_balogWooleySet.mp hx with ⟨j₁, hj₁, hxs⟩
    rcases mem_balogWooleySet.mp hy with ⟨j₂, hj₂, hys⟩
    rcases mem_balogWooleySlice.mp hxs with ⟨i₁, hi₁, hi₁N, rfl⟩
    rcases mem_balogWooleySlice.mp hys with ⟨i₂, hi₂, hi₂N, rfl⟩; rw [mem_Icc] at hj₁ hj₂
    have hp1 : 1 ≤ (2 * i₁ - 1) * (2 * i₂ - 1) := Nat.mul_pos (by omega) (by omega)
    have hpo : ((2 * i₁ - 1) * (2 * i₂ - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, show (2 * i₁ - 1) % 2 = 1 by omega, show (2 * i₂ - 1) % 2 = 1 by omega]
    have hpl := (Nat.mul_le_mul (by omega : 2 * i₁ - 1 ≤ 2 * N ^ 2)
      (by omega : 2 * i₂ - 1 ≤ 2 * N ^ 2)).trans_eq (by ring : _ = 4 * N ^ 4)
    let m : ℕ := ((2 * i₁ - 1) * (2 * i₂ - 1) + 1) / 2
    refine mem_image.mpr ⟨(m, j₁ + j₂), mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    have hr : ((2 * m - 1 : ℕ) : ℝ) = ((2 * i₁ - 1 : ℕ) : ℝ) * ((2 * i₂ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * m - 1 = (2 * i₁ - 1) * (2 * i₂ - 1))
    rw [hr, pow_add]; ring
  refine ((card_le_card hsub).trans card_image_le).trans ?_; rw [card_product]
  simp only [Nat.card_Icc]
  exact (Nat.mul_le_mul (by omega : _ ≤ 2 * N ^ 4) (by omega : _ ≤ 2 * N)).trans_eq (by ring)

/-- Multiplicative energy lower bound for any subset `A' ⊆ balogWooleySet N`. -/
theorem mulEnergy_ge_of_subset_balogWooleySet {N : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ balogWooleySet N) : (#A' : ℝ) ^ 4 ≤ 4 * (N : ℝ) ^ 5 * (Eₘ[A'] : ℝ) := by
  have h1 : #A' ^ 4 ≤ Eₘ[A'] * #(A' * A') := (by ring : #A' ^ 4 = #A' ^ 2 * #A' ^ 2) ▸
    (le_card_mul_mul_mulEnergy A' A').trans_eq (mul_comm _ _)
  have h2 : #(A' * A') ≤ 4 * N ^ 5 :=
    (card_le_card (mul_subset_mul hA' hA')).trans (card_mul_self_balogWooleySet_le N)
  exact_mod_cast h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq (mul_comm _ _))

private lemma card_add_self_balogWooleySlice_le (N j : ℕ) :
    #(balogWooleySlice N j + balogWooleySlice N j) ≤ 2 * N ^ 2 := by
  have hsub : balogWooleySlice N j + balogWooleySlice N j ⊆
      (Finset.Icc 1 (2 * N ^ 2)).image fun k : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ (j + 1) := fun z hz ↦ by
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_balogWooleySlice.mp hx with ⟨i₁, hi₁, hi₁N, rfl⟩
    rcases mem_balogWooleySlice.mp hy with ⟨i₂, hi₂, hi₂N, rfl⟩
    refine mem_image.mpr ⟨i₁ + i₂ - 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hk : ((i₁ + i₂ - 1 : ℕ) : ℝ) * 2 = ((2 * i₁ - 1 : ℕ) : ℝ) + ((2 * i₂ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (i₁ + i₂ - 1) * 2 = (2 * i₁ - 1) + (2 * i₂ - 1))
    rw [pow_succ', ← mul_assoc, hk]; ring
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))
private lemma sum_addEnergy_inter_balogWooleySlice_le (N : ℕ) (A' : Finset ℝ) :
    ∑ j ∈ Finset.Icc 1 N, E[A' ∩ balogWooleySlice N j] ≤ E[A'] := by
  let Q : ℕ → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun j ↦
    (((A' ∩ balogWooleySlice N j) ×ˢ (A' ∩ balogWooleySlice N j)) ×ˢ
      ((A' ∩ balogWooleySlice N j) ×ˢ (A' ∩ balogWooleySlice N j))).filter
      fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hdisj : (Finset.Icc 1 N : Set ℕ).PairwiseDisjoint Q := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro q hq₁ hq₂
    exact disjoint_left.mp (pairwiseDisjoint_balogWooleySlice N hj₁ hj₂ hne)
      (mem_inter.mp (mem_product.mp (mem_product.mp (mem_filter.mp hq₁).1).1).1).2
      (mem_inter.mp (mem_product.mp (mem_product.mp (mem_filter.mp hq₂).1).1).1).2
  simp_rw [Finset.addEnergy_eq_card_filter (A' ∩ balogWooleySlice N _)]
  rw [← card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne]
  exact (card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset_filter _
    (product_subset_product (product_subset_product inter_subset_left inter_subset_left)
      (product_subset_product inter_subset_left inter_subset_left)))).trans
    (Finset.addEnergy_eq_card_filter A' A').symm.le
private lemma card_eq_sum_card_inter_balogWooleySlice {N : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ balogWooleySet N) : #A' = ∑ j ∈ Finset.Icc 1 N, #(A' ∩ balogWooleySlice N j) := by
  have heq : (Finset.Icc 1 N).biUnion (fun j ↦ A' ∩ balogWooleySlice N j) = A' := by
    ext x; simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨j, hj, hxj⟩ := mem_balogWooleySet.mp (hA' hx); ⟨j, hj, hx, hxj⟩⟩
  nth_rw 1 [← heq]
  exact card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ (pairwiseDisjoint_balogWooleySlice N
    (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne).mono inter_subset_right inter_subset_right
private lemma slice_card_pow_four_le {N : ℕ} (A' : Finset ℝ) (j : ℕ) :
    (#(A' ∩ balogWooleySlice N j) : ℝ) ^ 4 ≤
      2 * (N : ℝ) ^ 2 * (E[A' ∩ balogWooleySlice N j] : ℝ) := by
  let S := A' ∩ balogWooleySlice N j
  have h1 : #S ^ 4 ≤ E[S] * #(S + S) := (by ring : #S ^ 4 = #S ^ 2 * #S ^ 2) ▸
    (le_card_add_mul_addEnergy S S).trans_eq (mul_comm _ _)
  have h2 : #(S + S) ≤ 2 * N ^ 2 :=
    (card_le_card (add_subset_add inter_subset_right inter_subset_right)).trans
      (card_add_self_balogWooleySlice_le N j)
  exact_mod_cast h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq (mul_comm _ _))

/-- Heavy-slice additive energy lower bound for subsets `A' ⊆ balogWooleySet N`. -/
theorem addEnergy_ge_mul_sq_of_subset_balogWooleySet {N : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ balogWooleySet N) (hN : 1 ≤ N) {K : ℝ} (hK : 0 < K)
    (hbig : Real.sqrt (32 * K) * (N : ℝ) ^ ((5 : ℝ) / 2) ≤ (#A' : ℝ)) :
    K * (#A' : ℝ) ^ 2 ≤ (E[A'] : ℝ) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le (by positivity) hbig
  let τ : ℝ := (4 * K * (#A' : ℝ) * (N : ℝ) ^ 2) ^ ((1 : ℝ) / 3)
  have hτ_nn : 0 ≤ τ := by positivity
  have hτ_cube : τ ^ 3 = 4 * K * (#A' : ℝ) * (N : ℝ) ^ 2 := by
    dsimp only [τ]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  let I : Finset ℕ := (Finset.Icc 1 N).filter fun j ↦ τ ≤ (#(A' ∩ balogWooleySlice N j) : ℝ)
  have hsum : (#A' : ℝ) = ∑ j ∈ I, (#(A' ∩ balogWooleySlice N j) : ℝ) +
      ∑ j ∈ Finset.Icc 1 N \ I, (#(A' ∩ balogWooleySlice N j) : ℝ) := by
    rw [add_comm, sum_sdiff (filter_subset _ _)]
    exact_mod_cast card_eq_sum_card_inter_balogWooleySlice hA'
  have hlight : ∑ j ∈ Finset.Icc 1 N \ I, (#(A' ∩ balogWooleySlice N j) : ℝ) ≤ (N : ℝ) * τ := by
    have hc : #(Finset.Icc 1 N \ I) ≤ N :=
      (card_le_card (sdiff_subset : Finset.Icc 1 N \ I ⊆ _)).trans
        (by simp only [Nat.card_Icc]; omega)
    refine (sum_le_sum fun j hj ↦ not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hlt.le⟩)).trans ?_
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hτ_nn
  have hheavy : (#A' : ℝ) - (N : ℝ) * τ ≤ ∑ j ∈ I, (#(A' ∩ balogWooleySlice N j) : ℝ) :=
    sub_le_iff_le_add.mpr (hsum.trans_le (add_le_add_right hlight _))
  have hslice_lb : ∀ j ∈ I, 2 * K * (#A' : ℝ) * (#(A' ∩ balogWooleySlice N j) : ℝ) ≤
      (E[A' ∩ balogWooleySlice N j] : ℝ) := fun j hj ↦ by
    have hp4 : (4 * K * (#A' : ℝ) * (N : ℝ) ^ 2) * (#(A' ∩ balogWooleySlice N j) : ℝ) ≤
        (#(A' ∩ balogWooleySlice N j) : ℝ) ^ 4 := by
      rw [← hτ_cube, show (#(A' ∩ balogWooleySlice N j) : ℝ) ^ 4 =
        (#(A' ∩ balogWooleySlice N j) : ℝ) ^ 3 * (#(A' ∩ balogWooleySlice N j) : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ_nn (mem_filter.mp hj).2 3)
        (Nat.cast_nonneg _)
    nlinarith [hp4.trans (slice_card_pow_four_le A' j), sq_pos_of_pos hN_pos]
  have h2KA : 0 ≤ 2 * K * (#A' : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hE_lb : 2 * K * (#A' : ℝ) * ((#A' : ℝ) - (N : ℝ) * τ) ≤ (E[A'] : ℝ) := calc
    2 * K * (#A' : ℝ) * ((#A' : ℝ) - (N : ℝ) * τ)
      ≤ ∑ j ∈ I, 2 * K * (#A' : ℝ) * (#(A' ∩ balogWooleySlice N j) : ℝ) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hheavy h2KA
    _ ≤ ∑ j ∈ I, (E[A' ∩ balogWooleySlice N j] : ℝ) := sum_le_sum hslice_lb
    _ ≤ (E[A'] : ℝ) := by
        exact_mod_cast (sum_le_sum_of_subset (filter_subset _ _)).trans
          (sum_addEnergy_inter_balogWooleySlice_le N A')
  have hA'_sq : 32 * K * (N : ℝ) ^ 5 ≤ (#A' : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hbig 2
    rwa [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul hN_pos.le, show (5 : ℝ) / 2 * (2 : ℕ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast] at hsq
  have hNτ_le : 2 * (N : ℝ) * τ ≤ (#A' : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hA'_pos.le ?_
    rw [mul_pow, mul_pow, hτ_cube]; nlinarith [mul_le_mul_of_nonneg_right hA'_sq hA'_pos.le]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (#A' : ℝ) / 2 ≤ (#A' : ℝ) - (N : ℝ) * τ)
    h2KA]

/-- Thresholded low-energy bound on `balogWooleySet N` for every threshold `K > 0`. -/
theorem max_lowEnergyCardWith_balogWooleySet_le {K : ℝ} (hK : 0 < K) (N : ℕ) :
    max ((balogWooleySet N).maxLowAddEnergyCardWith K : ℝ)
        ((balogWooleySet N).maxLowMulEnergyCardWith K : ℝ) ≤
      Real.sqrt (32 * K) * (#(balogWooleySet N) : ℝ) ^ ((5 : ℝ) / 6) := by
  by_cases hN : N = 0; · subst hN; simp [balogWooleySet_def]
  have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN; have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hAne : (balogWooleySet N).Nonempty := card_pos.mp (by rw [card_balogWooleySet]; positivity)
  rw [show (#(balogWooleySet N) : ℝ) ^ ((5 : ℝ) / 6) = (N : ℝ) ^ ((5 : ℝ) / 2) by
    rw [card_balogWooleySet, Nat.cast_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]
    norm_num]
  by_cases hK1 : K ≤ 1
  · rw [Finset.maxLowAddEnergyCardWith_eq_zero_of_le_one hK1,
      Finset.maxLowMulEnergyCardWith_eq_zero_of_le_one hK1, max_self, Nat.cast_zero]; positivity
  · push Not at hK1; refine max_le ?_ ?_
    · obtain ⟨B, hBA, hEB, hBc⟩ := Finset.exists_subset_addEnergy_lt_card_eq_of_one_lt hK1 hAne
      rw [← hBc]; by_contra hgt; push Not at hgt
      linarith [addEnergy_ge_mul_sq_of_subset_balogWooleySet hBA hN1 hK hgt.le]
    · obtain ⟨B, hBA, hEB, hBc⟩ := Finset.exists_subset_mulEnergy_lt_card_eq_of_one_lt hK1 hAne
      rw [← hBc]; by_contra hgt; push Not at hgt
      have hB_sq : 32 * K * (N : ℝ) ^ 5 < (#B : ℝ) ^ 2 := by
        have hlt := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 2 ≠ 0)
        rwa [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hN_pos.le, show (5 : ℝ) / 2 * (2 : ℕ) = (5 : ℕ) by norm_num,
          Real.rpow_natCast] at hlt
      have hB_pos : (0 : ℝ) < (#B : ℝ) := lt_of_lt_of_le (by positivity) hgt.le
      have h1 : 4 * (N : ℝ) ^ 5 * (Eₘ[B] : ℝ) < 4 * (K * (N : ℝ) ^ 5 * (#B : ℝ) ^ 2) := by
        linarith [mul_lt_mul_of_pos_left hEB (by positivity : 0 < 4 * (N : ℝ) ^ 5)]
      have h2 : 32 * (K * (N : ℝ) ^ 5 * (#B : ℝ) ^ 2) < (#B : ℝ) ^ 4 := by
        linarith [(mul_lt_mul_of_pos_right hB_sq (sq_pos_of_pos hB_pos)).trans_eq
          (by ring : (#B : ℝ) ^ 2 * (#B : ℝ) ^ 2 = (#B : ℝ) ^ 4)]
      linarith [mulEnergy_ge_of_subset_balogWooleySet hBA,
        show 0 ≤ K * (N : ℝ) ^ 5 * (#B : ℝ) ^ 2 by positivity]

/-- Low-energy cardinality upper bound `max (t_+(A), t_*(A)) ≤ 8 * |A|^{5/6}` on
`balogWooleySet N` at threshold `K = 2`. -/
theorem max_lowEnergyCard_balogWooleySet_le (N : ℕ) :
    max ((balogWooleySet N).maxLowAddEnergyCard : ℝ)
        ((balogWooleySet N).maxLowMulEnergyCard : ℝ) ≤
      8 * (#(balogWooleySet N) : ℝ) ^ ((5 : ℝ) / 6) := by
  have h := max_lowEnergyCardWith_balogWooleySet_le (K := 2) (by norm_num) N
  rw [Finset.maxLowAddEnergyCardWith_two, Finset.maxLowMulEnergyCardWith_two] at h
  rwa [show Real.sqrt (32 * (2 : ℝ)) = 8 by
    rw [show (32 : ℝ) * 2 = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h

/-- Non-vacuous infinite family of finite sets `A ⊆ ℝ` satisfying
`max (t_+(A), t_*(A)) ≤ C * |A|^{5/6}`. -/
theorem exists_const_forall_exists_finset_max_lowEnergyCard_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ A : Finset ℝ, M ≤ #A ∧
      max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) ≤
        C * (#A : ℝ) ^ ((5 : ℝ) / 6) :=
  ⟨8, by norm_num, fun M ↦ ⟨balogWooleySet M,
    (card_balogWooleySet M).symm ▸ Nat.le_self_pow (by decide : 3 ≠ 0) M,
    max_lowEnergyCard_balogWooleySet_le M⟩⟩

/-- Thresholded infinite family of finite sets `A ⊆ ℝ` satisfying
`max (t_{+, K}(A), t_{*, K}(A)) ≤ C * |A|^{5/6}` for every `K > 0`. -/
theorem exists_const_forall_exists_finset_max_lowEnergyCardWith_le {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ A : Finset ℝ, M ≤ #A ∧
      max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) ≤
        C * (#A : ℝ) ^ ((5 : ℝ) / 6) :=
  ⟨Real.sqrt (32 * K), Real.sqrt_pos.mpr (by positivity), fun M ↦ ⟨balogWooleySet M,
    (card_balogWooleySet M).symm ▸ Nat.le_self_pow (by decide : 3 ≠ 0) M,
    max_lowEnergyCardWith_balogWooleySet_le hK M⟩⟩

/-- At threshold `K = 2`, no universal lower bound `max (t_+(A), t_*(A)) ≫ |A|^κ` can hold for
any exponent `κ > 5 / 6`. -/
theorem not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_lt {κ : ℝ}
    (hκ : (5 : ℝ) / 6 < κ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ κ ≤ max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨C, _, hex⟩ := exists_const_forall_exists_finset_max_lowEnergyCard_le
  set δ : ℝ := κ - 5 / 6
  have hδ : 0 < δ := sub_pos.mpr hκ
  obtain ⟨M, hM⟩ := exists_nat_gt ((C / c) ^ (1 / δ))
  obtain ⟨A, hMA, hAub⟩ := hex (max M 1)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < max M 1) hMA
  have hle : c * (#A : ℝ) ^ κ ≤ C * (#A : ℝ) ^ ((5 : ℝ) / 6) := (hbound A).trans hAub
  have hsplit : (#A : ℝ) ^ κ = (#A : ℝ) ^ δ * (#A : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hA_pos]; congr 1; dsimp [δ]; ring
  have hcA : c * (#A : ℝ) ^ δ ≤ C := by
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hMA_real : (C / c) ^ (1 / δ) < (#A : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast (le_max_left M 1).trans hMA)
  have hAδ : C / c < (#A : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hMA_real hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  have := (div_lt_iff₀' hc).mp hAδ
  linarith

/-- At any threshold `K > 0`, no universal lower bound `max (t_{+, K}(A), t_{*, K}(A)) ≫ |A|^κ`
can hold for any exponent `κ > 5 / 6`. -/
theorem not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt {K κ : ℝ}
    (hK : 0 < K) (hκ : (5 : ℝ) / 6 < κ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ κ ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  rintro ⟨c, hc, hbound⟩
  obtain ⟨C, _, hex⟩ := exists_const_forall_exists_finset_max_lowEnergyCardWith_le hK
  set δ : ℝ := κ - 5 / 6
  have hδ : 0 < δ := sub_pos.mpr hκ
  obtain ⟨M, hM⟩ := exists_nat_gt ((C / c) ^ (1 / δ))
  obtain ⟨A, hMA, hAub⟩ := hex (max M 1)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < max M 1) hMA
  have hle : c * (#A : ℝ) ^ κ ≤ C * (#A : ℝ) ^ ((5 : ℝ) / 6) := (hbound A).trans hAub
  have hsplit : (#A : ℝ) ^ κ = (#A : ℝ) ^ δ * (#A : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [← Real.rpow_add hA_pos]; congr 1; dsimp [δ]; ring
  have hcA : c * (#A : ℝ) ^ δ ≤ C := by
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hMA_real : (C / c) ^ (1 / δ) < (#A : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast (le_max_left M 1).trans hMA)
  have hAδ : C / c < (#A : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hMA_real hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  have := (div_lt_iff₀' hc).mp hAδ
  linarith

/-- Literal constant-`1` obstruction at threshold `K = 2`: no exponent `κ > 5 / 6` satisfies
`|A|^κ ≤ max (t_+(A), t_*(A))` for all finite `A ⊆ ℝ`. -/
theorem not_forall_finset_rpow_le_max_lowEnergyCard_of_five_sixths_lt {κ : ℝ}
    (hκ : (5 : ℝ) / 6 < κ) :
    ¬ ∀ A : Finset ℝ,
      (#A : ℝ) ^ κ ≤ max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) :=
  fun h ↦ not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_lt hκ
    ⟨1, zero_lt_one, fun A ↦ by simpa using h A⟩

/-- Literal constant-`1` obstruction at any threshold `K > 0`: no exponent `κ > 5 / 6` satisfies
`|A|^κ ≤ max (t_{+, K}(A), t_{*, K}(A))` for all finite `A ⊆ ℝ`. -/
theorem not_forall_finset_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt {K κ : ℝ}
    (hK : 0 < K) (hκ : (5 : ℝ) / 6 < κ) :
    ¬ ∀ A : Finset ℝ,
      (#A : ℝ) ^ κ ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) :=
  fun h ↦ not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_lt hK hκ
    ⟨1, zero_lt_one, fun A ↦ by simpa using h A⟩

/-! ### 2. Section 3.3: Balog–Wooley Obstruction and Conditional Reduction -/

/-- Public abbreviation for `Real.LowEnergySubsetBound`. -/
public abbrev LowEnergySubsetBound : ℝ → Prop := Real.LowEnergySubsetBound

/-- Public abbreviation for `Real.RudnevShkredovStevensEnergyConjecture`. -/
public abbrev RudnevShkredovStevensEnergyConjecture : Prop :=
  Real.RudnevShkredovStevensEnergyConjecture

/-- Public abbreviation for `Real.BalogWooleyPartitionBound`. -/
public abbrev BalogWooleyPartitionBound : ℝ → Prop := Real.BalogWooleyPartitionBound

/-- Non-vacuity witness: `Real.BalogWooleyPartitionBound 0` holds unconditionally. -/
theorem balogWooleyPartitionBound_zero_witness : Real.BalogWooleyPartitionBound 0 :=
  Real.balogWooleyPartitionBound_zero

/-- Non-vacuity witness: `Real.LowEnergySubsetBound 3` holds unconditionally. -/
theorem lowEnergySubsetBound_three_witness : Real.LowEnergySubsetBound 3 :=
  Real.lowEnergySubsetBound_three

/-- Iterated Cauchy–Schwarz additive energy lower bound for `A' ⊆ balogWooleySet N`. -/
theorem addEnergy_ge_div_of_subset_balogWooleySet {N : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ balogWooleySet N) : (#A' : ℝ) ^ 4 ≤ 2 * (N : ℝ) ^ 5 * (E[A'] : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ (#(A' ∩ balogWooleySlice N j) : ℝ)
  have hsum : (#A' : ℝ) = ∑ j ∈ Finset.Icc 1 N, f j := by
    dsimp only [f]; exact_mod_cast card_eq_sum_card_inter_balogWooleySlice hA'
  have hcs1 : (#A' : ℝ) ^ 2 ≤ (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, (f j) ^ 2 := by
    rw [hsum]; simpa using sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := f)
  have hcs2 : (∑ j ∈ Finset.Icc 1 N, (f j) ^ 2) ^ 2 ≤
      (N : ℝ) * ∑ j ∈ Finset.Icc 1 N, (f j) ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N) (f := fun j ↦ (f j) ^ 2)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h
    exact h.trans_eq (by congr 1; exact sum_congr rfl fun _ _ ↦ by ring)
  have hsum4 : ∑ j ∈ Finset.Icc 1 N, (f j) ^ 4 ≤ 2 * (N : ℝ) ^ 2 * (E[A'] : ℝ) := by
    refine (sum_le_sum fun j _ ↦ slice_card_pow_four_le A' j).trans ?_; rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast sum_addEnergy_inter_balogWooleySlice_le N A') (by positivity)
  calc (#A' : ℝ) ^ 4 = ((#A' : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (N : ℝ) ^ 2 * ((N : ℝ) * ∑ j ∈ Finset.Icc 1 N, (f j) ^ 4) :=
        (pow_le_pow_left₀ (sq_nonneg _) hcs1 2).trans
          ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)))
    _ ≤ 2 * (N : ℝ) ^ 5 * (E[A'] : ℝ) := by
        rw [← mul_assoc, ← pow_succ]
        exact (mul_le_mul_of_nonneg_left hsum4
          (pow_nonneg (Nat.cast_nonneg N) 3)).trans_eq (by ring)

/-- Balog–Wooley obstruction: `Real.LowEnergySubsetBound β` fails for every `β < 7 / 3`. -/
theorem not_lowEnergySubsetBound_of_lt_seven_thirds {β : ℝ} (hβ : β < (7 : ℝ) / 3) :
    ¬ Real.LowEnergySubsetBound β := by
  intro hLE; rw [Real.lowEnergySubsetBound_iff] at hLE; obtain ⟨C, hC, hsub⟩ := hLE
  let δ : ℝ := 7 - 3 * β; have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((64 * C) ^ (1 / δ))
  let N : ℕ := max N₀ 1; have hN_pos : (0 : ℝ) < N := by exact_mod_cast le_max_right N₀ 1
  have hN_δ : 64 * C < (N : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1 : (N₀ : ℝ) ≤ N)) hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  obtain ⟨A', hA'sub, hcard, hmin⟩ := hsub (balogWooleySet N)
  rw [card_balogWooleySet, Nat.cast_pow] at hcard hmin
  have hA'4 : (N : ℝ) ^ 12 / 16 ≤ (#A' : ℝ) ^ 4 :=
    (pow_le_pow_left₀ (by positivity) hcard 4).trans_eq' (by ring)
  have hN5_pos : 0 < (N : ℝ) ^ 5 := pow_pos hN_pos 5
  have hmin_lb : (1 / 64 : ℝ) * (N : ℝ) ^ 7 ≤ C * ((N : ℝ) ^ 3) ^ β :=
    (le_min (by nlinarith [addEnergy_ge_div_of_subset_balogWooleySet hA'sub])
      (by nlinarith [mulEnergy_ge_of_subset_balogWooleySet hA'sub])).trans hmin
  rw [show ((N : ℝ) ^ 3) ^ β = (N : ℝ) ^ (3 * β) by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]; ring_nf,
    show (N : ℝ) ^ 7 = (N : ℝ) ^ δ * (N : ℝ) ^ (3 * β) by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_natCast _ 7]; congr 1; dsimp [δ]; ring] at hmin_lb
  have hle_mul : (1 / 64 : ℝ) * (N : ℝ) ^ δ * (N : ℝ) ^ (3 * β) ≤ C * (N : ℝ) ^ (3 * β) := by
    linarith
  linarith [le_of_mul_le_mul_right hle_mul (Real.rpow_pos_of_pos hN_pos _)]

/-- Balog–Wooley partition obstruction: `BalogWooleyPartitionBound κ` fails for `κ > 2 / 3`. -/
theorem not_balogWooleyPartitionBound_of_two_thirds_lt {κ : ℝ} (hκ : (2 : ℝ) / 3 < κ) :
    ¬ Real.BalogWooleyPartitionBound κ :=
  fun hBW ↦ not_lowEnergySubsetBound_of_lt_seven_thirds (by linarith : 3 - κ < 7 / 3)
    hBW.lowEnergySubsetBound

/-- Explicit exponent reduction from `Real.LowEnergySubsetBound β` with `β < 5 / 2`. -/
theorem exists_const_max_sidon_ge_of_lowEnergySubsetBound {β : ℝ} (hβ : β < (5 : ℝ) / 2)
    (hLE : Real.LowEnergySubsetBound β) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      C * (#A : ℝ) ^ ((1 : ℝ) / 2 + ((5 : ℝ) / 2 - β) / 3) ≤
        max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  rw [Real.lowEnergySubsetBound_iff] at hLE; obtain ⟨C₀, hC₀, hsub⟩ := hLE
  let C : ℝ := (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) / C₀ ^ ((1 : ℝ) / 3)
  refine ⟨C, by positivity, fun A ↦ ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp only [card_empty, Nat.cast_zero,
      Real.zero_rpow (by linarith : (1 : ℝ) / 2 + ((5 : ℝ) / 2 - β) / 3 ≠ 0), mul_zero,
      Finset.maxAddSidonCard_empty, Finset.maxMulSidonCard_empty, max_self, le_refl]
  · obtain ⟨A', hA'A, hcard, hmin⟩ := hsub A
    have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast hAne.card_pos
    have hA'ne : A'.Nonempty := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < #A'))
    have hhalf : (1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * (#A : ℝ) ^ ((4 : ℝ) / 3) ≤
        (#A' : ℝ) ^ ((4 : ℝ) / 3) := (Real.mul_rpow (by norm_num) hA_pos.le).symm.trans_le
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num))
    have hrpow : (#A : ℝ) ^ ((4 : ℝ) / 3) / (#A : ℝ) ^ (β / 3) =
        (#A : ℝ) ^ ((1 : ℝ) / 2 + ((5 : ℝ) / 2 - β) / 3) := by
      rw [← Real.rpow_sub hA_pos]; congr 1; ring
    have hden : (C₀ * (#A : ℝ) ^ β) ^ ((1 : ℝ) / 3) =
        C₀ ^ ((1 : ℝ) / 3) * (#A : ℝ) ^ (β / 3) := by
      rw [Real.mul_rpow hC₀.le (Real.rpow_nonneg hA_pos.le _), ← Real.rpow_mul hA_pos.le]; ring_nf
    have hcommon : ∀ {E : ℕ}, 1 ≤ E → (E : ℝ) ≤ C₀ * (#A : ℝ) ^ β →
        C * (#A : ℝ) ^ ((1 : ℝ) / 2 + ((5 : ℝ) / 2 - β) / 3) ≤
          (1 / 8 : ℝ) * (#A' : ℝ) ^ ((4 : ℝ) / 3) / (E : ℝ) ^ ((1 : ℝ) / 3) := fun {E} hE1 hE ↦
      (by rw [← hrpow]; dsimp [C]; ring : C * (#A : ℝ) ^ ((1 : ℝ) / 2 + ((5 : ℝ) / 2 - β) / 3) =
          (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ ((4 : ℝ) / 3) * (#A : ℝ) ^ ((4 : ℝ) / 3)) /
            (C₀ ^ ((1 : ℝ) / 3) * (#A : ℝ) ^ (β / 3))).trans_le
        ((by rw [← hden]; gcongr : _ ≤
            (1 / 8 : ℝ) * (#A' : ℝ) ^ ((4 : ℝ) / 3) / (C₀ * (#A : ℝ) ^ β) ^ ((1 : ℝ) / 3)).trans
          (div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (by exact_mod_cast hE1) _)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) hE (by norm_num))))
    rcases le_total (E[A'] : ℝ) (Eₘ[A'] : ℝ) with hle | hle
    · have h1 := hcommon (Finset.addEnergy_self_pos hA'ne) (by rwa [min_eq_left hle] at hmin)
      have h2 : (1 / 8 : ℝ) * (#A' : ℝ) ^ ((4 : ℝ) / 3) / (E[A'] : ℝ) ^ ((1 : ℝ) / 3) ≤
          (3 / 8 : ℝ) * (#A' : ℝ) ^ ((4 : ℝ) / 3) / (E[A'] : ℝ) ^ ((1 : ℝ) / 3) := by
        gcongr; norm_num
      exact (h1.trans (h2.trans (maxAddSidonCard_ge_rpow_four_thirds_div_addEnergy hA'ne))).trans
        ((Nat.cast_le.mpr (Finset.maxAddSidonCard_mono hA'A)).trans (le_max_left _ _))
    · exact ((hcommon (Finset.mulEnergy_self_pos hA'ne) (by rwa [min_eq_right hle] at hmin)).trans
        (maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy hA'ne)).trans
        ((Nat.cast_le.mpr (Finset.maxMulSidonCard_mono hA'A)).trans (le_max_right _ _))

/-- Conditional reduction: `Real.LowEnergySubsetBound β` with `β < 5 / 2` implies
`Real.KlurmanPohoataSidonConjecture`. -/
theorem klurmanPohoataSidonConjecture_of_lowEnergySubsetBound {β : ℝ} (hβ : β < (5 : ℝ) / 2)
    (hLE : Real.LowEnergySubsetBound β) : Real.KlurmanPohoataSidonConjecture := by
  rw [Real.klurmanPohoataSidonConjecture_iff]
  obtain ⟨C, hC, hbound⟩ := exists_const_max_sidon_ge_of_lowEnergySubsetBound hβ hLE
  exact ⟨((5 : ℝ) / 2 - β) / 3, by linarith, C, hC, hbound⟩
/-- Quantitative reduction from `Real.RudnevShkredovStevensEnergyConjecture`. -/
theorem exists_const_max_sidon_ge_five_ninths_sub_of_rss {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε < (1 : ℝ) / 6) (hRSS : Real.RudnevShkredovStevensEnergyConjecture) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Finset ℝ,
      C * (#A : ℝ) ^ ((5 : ℝ) / 9 - ε / 3) ≤
        max (A.maxAddSidonCard : ℝ) (A.maxMulSidonCard : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := exists_const_max_sidon_ge_of_lowEnergySubsetBound
    (by linarith : (7 : ℝ) / 3 + ε < 5 / 2)
    ((Real.rudnevShkredovStevensEnergyConjecture_iff.mp hRSS) ε hε₀)
  refine ⟨C, hC, fun A ↦ ?_⟩
  rw [show (5 : ℝ) / 9 - ε / 3 = (1 : ℝ) / 2 + ((5 : ℝ) / 2 - ((7 : ℝ) / 3 + ε)) / 3 by ring]
  exact hbound A
/-- `Real.RudnevShkredovStevensEnergyConjecture` implies `Real.KlurmanPohoataSidonConjecture`. -/
theorem klurmanPohoataSidonConjecture_of_rudnevShkredovStevensEnergyConjecture
    (hRSS : Real.RudnevShkredovStevensEnergyConjecture) : Real.KlurmanPohoataSidonConjecture :=
  klurmanPohoataSidonConjecture_of_lowEnergySubsetBound
    (by norm_num : (7 : ℝ) / 3 + 1 / 12 < 5 / 2)
    ((Real.rudnevShkredovStevensEnergyConjecture_iff.mp hRSS) (1 / 12) (by norm_num))
/-- Contrapositive: refuting `Real.KlurmanPohoataSidonConjecture` refutes
`Real.LowEnergySubsetBound β` for every `β < 5 / 2`. -/
theorem not_lowEnergySubsetBound_of_not_klurmanPohoataSidonConjecture
    (hnot : ¬ Real.KlurmanPohoataSidonConjecture) {β : ℝ} (hβ : β < (5 : ℝ) / 2) :
    ¬ Real.LowEnergySubsetBound β :=
  fun hLE ↦ hnot (klurmanPohoataSidonConjecture_of_lowEnergySubsetBound hβ hLE)

/-- Contrapositive: refuting `Real.KlurmanPohoataSidonConjecture` refutes
`Real.RudnevShkredovStevensEnergyConjecture`. -/
theorem not_rudnevShkredovStevensEnergyConjecture_of_not_klurmanPohoataSidonConjecture
    (hnot : ¬ Real.KlurmanPohoataSidonConjecture) :
    ¬ Real.RudnevShkredovStevensEnergyConjecture :=
  fun hRSS ↦ hnot (klurmanPohoataSidonConjecture_of_rudnevShkredovStevensEnergyConjecture hRSS)

/-! ### 3. Section 4.1: Small Sumset Implies Large `s_*(A)` (`\eqref{optimal}`) -/

/-- Public abbreviation for `Real.KlurmanPohoataDoublingConjecture`. -/
public abbrev KlurmanPohoataDoublingConjecture : Prop := Real.KlurmanPohoataDoublingConjecture

/-- Unconditional small-sumset lower bound `s_*(A) ≫ |A|^{2/3} / (K^{2/3} (log |A|)^{1/3})`
via Solymosi's energy inequality. -/
theorem mulSidon_lower_bound_of_small_sumset :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Finset ℝ) {K : ℝ}, 2 ≤ #A → 0 < K →
      (#(A + A) : ℝ) ≤ K * (#A : ℝ) →
        c * (#A : ℝ) ^ ((2 : ℝ) / 3) /
          (K ^ ((2 : ℝ) / 3) * (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 3)) ≤
          (A.maxMulSidonCard : ℝ) := by
  let c₀ : ℝ := 168 / Real.log 2
  have hc₀ : 0 < c₀ := by have := Real.log_pos one_lt_two; positivity
  let c : ℝ := (1 / 8 : ℝ) / c₀ ^ ((1 : ℝ) / 3)
  refine ⟨c, by positivity, fun A {K} hA2 hK hsum ↦ ?_⟩
  have hA_ge2 : (2 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA2
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hlogA_pos : 0 < Real.log (#A : ℝ) := Real.log_pos (by linarith)
  have hlog_2A : Real.log (2 * (#A : ℝ)) ≤ 2 * Real.log (#A : ℝ) :=
    (Real.log_le_log (by positivity) (by nlinarith : 2 * (#A : ℝ) ≤ (#A : ℝ) ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hsol : (Eₘ[A] : ℝ) ≤ c₀ * K ^ 2 * (#A : ℝ) ^ 2 * Real.log (#A : ℝ) :=
    (Finset.solymosi_mulEnergy_le_doubling hAne hsum).trans
      ((by have := Real.log_pos one_lt_two; gcongr : _ ≤
          (84 / Real.log 2) * K ^ 2 * (#A : ℝ) ^ 2 * (2 * Real.log (#A : ℝ))).trans_eq
        (by dsimp [c₀]; ring))
  have hE_pos : (0 : ℝ) < (Eₘ[A] : ℝ) := by exact_mod_cast Finset.mulEnergy_self_pos hAne
  have hEr : (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) ≤
      c₀ ^ ((1 : ℝ) / 3) * K ^ ((2 : ℝ) / 3) * (#A : ℝ) ^ ((2 : ℝ) / 3) *
        (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.rpow_le_rpow hE_pos.le hsol (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by positivity) hlogA_pos.le, Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.mul_rpow hc₀.le (sq_nonneg K), ← Real.rpow_natCast K 2, ← Real.rpow_mul hK.le,
      ← Real.rpow_natCast (#A : ℝ) 2, ← Real.rpow_mul hA_pos.le] at h1
    norm_num at h1; exact h1
  have hrpow_div :
      (#A : ℝ) ^ ((4 : ℝ) / 3) / (#A : ℝ) ^ ((2 : ℝ) / 3) = (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_sub hA_pos]; norm_num
  have hstep : c * (#A : ℝ) ^ ((2 : ℝ) / 3) /
      (K ^ ((2 : ℝ) / 3) * (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 3)) ≤
      (1 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) / (Eₘ[A] : ℝ) ^ ((1 : ℝ) / 3) :=
    (by nth_rw 1 [← hrpow_div]; dsimp [c]; ring : _ = (1 / 8 : ℝ) * (#A : ℝ) ^ ((4 : ℝ) / 3) /
        (c₀ ^ ((1 : ℝ) / 3) * K ^ ((2 : ℝ) / 3) *
          (#A : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 3))).trans_le
      (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hE_pos _) hEr)
  exact hstep.trans (maxMulSidonCard_ge_rpow_four_thirds_div_mulEnergy hAne)

private lemma maxMulSidonCard_image_natCast_le (B : Finset ℕ) :
    (B.image (Nat.cast : ℕ → ℝ)).maxMulSidonCard ≤ B.maxMulSidonCard := by
  obtain ⟨S', hS'B, hS'sid, hS'c⟩ :=
    Finset.exists_subset_isMulSidon_card_eq (B.image (Nat.cast : ℕ → ℝ))
  rcases Finset.subset_image_iff.mp hS'B with ⟨S, hSB, rfl⟩
  rw [← hS'c, card_image_of_injective S (Nat.cast_injective (R := ℝ))]
  refine Finset.card_le_maxMulSidonCard hSB fun a ha b hb c hc d hd heq ↦ ?_
  have hm : ∀ {x : ℕ}, x ∈ (S : Set ℕ) →
      (x : ℝ) ∈ ((S.image (Nat.cast : ℕ → ℝ) : Finset ℝ) : Set ℝ) :=
    fun hx ↦ mem_coe.mpr (mem_image_of_mem _ (mem_coe.mp hx))
  exact (hS'sid (hm ha) (hm hb) (hm hc) (hm hd) (by exact_mod_cast heq)).imp
    (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨Nat.cast_injective h1, Nat.cast_injective h2⟩)
/-- Polylogarithmic optimality of the small-sumset multiplicative Sidon bound via
`primeProductSet n`. -/
theorem exists_finset_doubling_log_sq_and_maxMulSidonCard_le :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ M : ℕ, ∃ A : Finset ℝ, M ≤ #A ∧ 2 ≤ #A ∧
      (#(A + A) : ℝ) ≤ C₁ * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2 ∧
      (A.maxMulSidonCard : ℝ) ≤ C₂ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₂, hC₂, hmul⟩ := eventually_maxMulSidonCard_primeProductSet_le
  let C₁ : ℝ := 16 / (Real.log 2) ^ 2
  refine ⟨C₁, C₂, by have := Real.log_pos one_lt_two; positivity, hC₂, fun M ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (eventually_le_card_primeProductSet.and
    (eventually_card_add_self_primeProductSet_le.and hmul))
  obtain ⟨hcard, hsum, hmul_n⟩ :=
    hn₀ (max M (max 2 n₀)) (le_trans (le_max_right 2 n₀) (le_max_right M _))
  let B := primeProductSet (max M (max 2 n₀)); let A : Finset ℝ := B.image (Nat.cast : ℕ → ℝ)
  have hAc : #A = #B := card_image_of_injective B (Nat.cast_injective (R := ℝ))
  have hAAle : #(A + A) ≤ #(B + B) := (card_le_card fun x hx ↦ by
    rcases Finset.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases mem_image.mp hx₁ with ⟨a, ha, rfl⟩; rcases mem_image.mp hx₂ with ⟨b, hb, rfl⟩
    exact mem_image.mpr ⟨a + b, Finset.add_mem_add ha hb, Nat.cast_add a b⟩).trans card_image_le
  refine ⟨A, hAc.symm ▸ le_trans (le_max_left M _) hcard,
    hAc.symm ▸ le_trans (le_trans (le_max_left 2 n₀) (le_max_right M _)) hcard,
    (Nat.cast_le.mpr hAAle).trans (by simpa only [hAc, C₁] using hsum), ?_⟩
  exact (Nat.cast_le.mpr (maxMulSidonCard_image_natCast_le B)).trans
    (by simpa only [hAc] using hmul_n)

/-- Polylogarithmic doubling refutation: there exists an absolute constant `C₁ > 0` such that
`#(A + A) ≤ C₁ |A| (log |A|)^2` does not imply `s_*(A) ≫ |A|^{1 - ε}` for all `ε > 0`. -/
theorem not_forall_eps_maxMulSidonCard_ge_of_doubling_log_sq :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ¬ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 2 ≤ #A →
      (#(A + A) : ℝ) ≤ C₁ * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2 →
      c * (#A : ℝ) ^ (1 - ε) ≤ (A.maxMulSidonCard : ℝ) := by
  obtain ⟨C₁, C₂, hC₁, _, hex⟩ := exists_finset_doubling_log_sq_and_maxMulSidonCard_le
  refine ⟨C₁, hC₁, fun hconj ↦ ?_⟩
  obtain ⟨c, hc, hbound⟩ := hconj (1 / 6) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt ((C₂ / c) ^ (6 : ℝ))
  obtain ⟨A, hMA, hA2, hsum, hmul⟩ := hex M
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hA2
  have hle : c * (#A : ℝ) ^ ((5 : ℝ) / 6) ≤ C₂ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    have := hbound A hA2 hsum
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at this
    exact this.trans hmul
  have hsplit : (#A : ℝ) ^ ((5 : ℝ) / 6) =
      (#A : ℝ) ^ ((1 : ℝ) / 6) * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have hcA : c * (#A : ℝ) ^ ((1 : ℝ) / 6) ≤ C₂ := by
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hMA_real : (C₂ / c) ^ (6 : ℝ) < (#A : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hMA)
  have hA16 : C₂ / c < (#A : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hMA_real (by norm_num : (0 : ℝ) < 1 / 6)
    rwa [← Real.rpow_mul (by positivity), show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at h1
  have := (div_lt_iff₀' hc).mp hA16
  linarith

/-- General polylogarithmic doubling refutation: for every `c₀ ≥ 2`, there exists `C₁ > 0` such
that `#(A + A) ≤ C₁ |A| (log |A|)^{c₀}` does not imply `s_*(A) ≫ |A|^{1 - ε}` for all `ε > 0`. -/
theorem not_forall_eps_maxMulSidonCard_ge_of_doubling_log_rpow {c₀ : ℝ} (hc₀ : 2 ≤ c₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ¬ ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 3 ≤ #A →
      (#(A + A) : ℝ) ≤ C₁ * (#A : ℝ) * (Real.log (#A : ℝ)) ^ c₀ →
      c * (#A : ℝ) ^ (1 - ε) ≤ (A.maxMulSidonCard : ℝ) := by
  obtain ⟨C₁, C₂, hC₁, _, hex⟩ := exists_finset_doubling_log_sq_and_maxMulSidonCard_le
  refine ⟨C₁, hC₁, fun hconj ↦ ?_⟩
  obtain ⟨c, hc, hbound⟩ := hconj (1 / 6) (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt ((C₂ / c) ^ (6 : ℝ))
  obtain ⟨A, hMA, _, hsum, hmul⟩ := hex (max M 3)
  have hA3 : 3 ≤ #A := (le_max_right M 3).trans hMA
  have hA_ge3 : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  have hexp1 : Real.exp 1 < 3 := by
    have h1 : (5 : ℝ) / 6 ≤ Real.exp (-((1 : ℝ) / 6)) := by
      linarith [Real.add_one_le_exp (-((1 : ℝ) / 6))]
    have h2 : Real.exp ((1 : ℝ) / 6) ≤ 6 / 5 := by
      rw [Real.exp_neg] at h1
      exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 6 / 5) (Real.exp_pos ((1 : ℝ) / 6))).mp
        (by norm_num; exact h1)
    have h3 : (Real.exp ((1 : ℝ) / 6)) ^ 6 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith [h3 ▸ pow_le_pow_left₀ (Real.exp_pos _).le h2 6,
      show ((6 : ℝ) / 5) ^ 6 < 3 by norm_num]
  have hlog_gt1 : 1 < Real.log (#A : ℝ) :=
    (Real.lt_log_iff_exp_lt hA_pos).mpr (hexp1.trans_le hA_ge3)
  have hlog_pow : (Real.log (#A : ℝ)) ^ 2 ≤ (Real.log (#A : ℝ)) ^ c₀ := by
    rw [← Real.rpow_natCast (Real.log (#A : ℝ)) 2]
    exact Real.rpow_le_rpow_of_exponent_le hlog_gt1.le hc₀
  have hsum' : (#(A + A) : ℝ) ≤ C₁ * (#A : ℝ) * (Real.log (#A : ℝ)) ^ c₀ :=
    hsum.trans (mul_le_mul_of_nonneg_left hlog_pow (by positivity))
  have hle : c * (#A : ℝ) ^ ((5 : ℝ) / 6) ≤ C₂ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    have := hbound A hA3 hsum'
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at this
    exact this.trans hmul
  have hsplit : (#A : ℝ) ^ ((5 : ℝ) / 6) =
      (#A : ℝ) ^ ((1 : ℝ) / 6) * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hA_pos]; norm_num
  have hcA : c * (#A : ℝ) ^ ((1 : ℝ) / 6) ≤ C₂ := by
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hMA_real : (C₂ / c) ^ (6 : ℝ) < (#A : ℝ) :=
    lt_of_lt_of_le hM (by exact_mod_cast (le_max_left M 3).trans hMA)
  have hA16 : C₂ / c < (#A : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 := Real.rpow_lt_rpow (by positivity) hMA_real (by norm_num : (0 : ℝ) < 1 / 6)
    rwa [← Real.rpow_mul (by positivity), show (6 : ℝ) * (1 / 6) = 1 by norm_num,
      Real.rpow_one] at h1
  have := (div_lt_iff₀' hc).mp hA16
  linarith

/-- Optimality of the `|A|^{2/3}` exponent under `#(A + A) ≤ C₁ |A| (log |A|)^2`: no exponent
`α > 2 / 3` can hold universally. -/
theorem not_exists_const_rpow_gt_two_thirds_mulSidon_of_doubling_log_sq :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ α : ℝ, (2 : ℝ) / 3 < α → ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ, 2 ≤ #A →
      (#(A + A) : ℝ) ≤ C₁ * (#A : ℝ) * (Real.log (#A : ℝ)) ^ 2 →
      c * (#A : ℝ) ^ α ≤ (A.maxMulSidonCard : ℝ) := by
  obtain ⟨C₁, C₂, hC₁, _, hex⟩ := exists_finset_doubling_log_sq_and_maxMulSidonCard_le
  refine ⟨C₁, hC₁, fun α hα ⟨c, hc, hbound⟩ ↦ ?_⟩
  set δ : ℝ := α - 2 / 3
  have hδ : 0 < δ := sub_pos.mpr hα
  obtain ⟨M, hM⟩ := exists_nat_gt ((C₂ / c) ^ (1 / δ))
  obtain ⟨A, hMA, hA2, hsum, hmul⟩ := hex M
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2) hA2
  have hle : c * (#A : ℝ) ^ α ≤ C₂ * (#A : ℝ) ^ ((2 : ℝ) / 3) := (hbound A hA2 hsum).trans hmul
  have hsplit : (#A : ℝ) ^ α = (#A : ℝ) ^ δ * (#A : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_add hA_pos]; congr 1; dsimp [δ]; ring
  have hcA : c * (#A : ℝ) ^ δ ≤ C₂ := by
    rw [hsplit, ← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hA_pos _)
  have hMA_real : (C₂ / c) ^ (1 / δ) < (#A : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast hMA)
  have hAδ : C₂ / c < (#A : ℝ) ^ δ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hMA_real hδ
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
  have := (div_lt_iff₀' hc).mp hAδ
  linarith

/-! ### 4. Section 4.2: Green–Peluse Triple-Prime Product Construction -/

/-- The Green–Peluse triple-prime product set `B = {p₁ * p₂ * p₃ : pᵢ ≤ N, pᵢ prime}`. -/
def greenPeluseSet (N : ℕ) : Finset ℕ := Nat.primesLE N * Nat.primesLE N * Nat.primesLE N
/-- Definitional unfolding of `greenPeluseSet`. -/
theorem greenPeluseSet_def (N : ℕ) :
    greenPeluseSet N = Nat.primesLE N * Nat.primesLE N * Nat.primesLE N := by rfl
/-- Membership characterization for `greenPeluseSet N`. -/
theorem mem_greenPeluseSet {N x : ℕ} : x ∈ greenPeluseSet N ↔
    ∃ p ∈ Nat.primesLE N, ∃ q ∈ Nat.primesLE N, ∃ r ∈ Nat.primesLE N, p * q * r = x := by
  simp only [greenPeluseSet, Finset.mem_mul]
  exact ⟨by rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩; exact ⟨p, hp, q, hq, r, hr, rfl⟩,
    by rintro ⟨p, hp, q, hq, r, hr, rfl⟩; exact ⟨p * q, ⟨p, hp, q, hq, rfl⟩, r, hr, rfl⟩⟩

/-- Concrete non-vacuity witness: `greenPeluseSet 3` contains `{8, 12, 18, 27}`, hence has
cardinality at least `4`. -/
theorem four_le_card_greenPeluseSet_three : 4 ≤ #(greenPeluseSet 3) := by
  have hp2 : 2 ∈ Nat.primesLE 3 := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have hp3 : 3 ∈ Nat.primesLE 3 := Nat.mem_primesLE.mpr ⟨by omega, by decide⟩
  have hsub : ({8, 12, 18, 27} : Finset ℕ) ⊆ greenPeluseSet 3 := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_greenPeluseSet.mpr ⟨2, hp2, 2, hp2, 2, hp2, by norm_num⟩
    · exact mem_greenPeluseSet.mpr ⟨2, hp2, 2, hp2, 3, hp3, by norm_num⟩
    · exact mem_greenPeluseSet.mpr ⟨2, hp2, 3, hp3, 3, hp3, by norm_num⟩
    · exact mem_greenPeluseSet.mpr ⟨3, hp3, 3, hp3, 3, hp3, by norm_num⟩
  exact (by decide : 4 ≤ #({8, 12, 18, 27} : Finset ℕ)).trans (card_le_card hsub)

private lemma log_le_inv_mul_rpow {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ ε⁻¹ * x ^ ε := by
  have h1 : ε * Real.log x ≤ x ^ ε := by
    rw [← Real.log_rpow hx ε]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)]
  have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at h2

/-- Unique prime factorization bounds each fiber of `(p, q, r) ↦ p * q * r` by `9`, yielding
`(π N) ^ 3 ≤ 9 * #(greenPeluseSet N)` for every `N : ℕ`. -/
theorem primeCounting_cube_le_nine_mul_card_greenPeluseSet (N : ℕ) :
    (π N) ^ 3 ≤ 9 * #(greenPeluseSet N) := by
  let P := Nat.primesLE N; let T : Finset ((ℕ × ℕ) × ℕ) := (P ×ˢ P) ×ˢ P
  have hTc : #T = (π N) ^ 3 := by
    simp only [T, P, card_product, Nat.primesLE_card_eq_primeCounting]; ring
  rw [← hTc]
  refine Finset.card_le_mul_card_image_of_maps_to
    (f := fun x : (ℕ × ℕ) × ℕ ↦ x.1.1 * x.1.2 * x.2) (fun x hx ↦ by
      simp only [T, mem_product] at hx
      exact mem_greenPeluseSet.mpr ⟨x.1.1, hx.1.1, x.1.2, hx.1.2, x.2, hx.2, rfl⟩) 9 ?_
  intro y hy; rcases mem_greenPeluseSet.mp hy with ⟨p₀, hp₀, q₀, hq₀, r₀, hr₀, rfl⟩
  let S : Finset ℕ := {p₀, q₀, r₀}
  have hSc : #S ≤ 3 := (card_insert_le p₀ {q₀, r₀}).trans
    (Nat.add_le_add_right ((card_insert_le q₀ {r₀}).trans (by simp)) 1)
  have hdvd_mem : ∀ {u : ℕ}, u ∈ P → u ∣ p₀ * q₀ * r₀ → u ∈ S := fun {u} huP hd ↦ by
    have hu := Nat.prime_of_mem_primesLE huP
    have hp := fun {v : ℕ} (hv : v ∈ P) (h : u ∣ v) ↦
      ((Nat.prime_of_mem_primesLE hv).eq_one_or_self_of_dvd _ h).resolve_left hu.ne_one
    rcases hu.dvd_mul.mp hd with h12 | h3
    · rcases hu.dvd_mul.mp h12 with h1 | h2 <;> simp [S, hp hp₀, hp hq₀, *]
    · simp [S, hp hr₀ h3]
  refine (card_le_card_of_injOn (t := S ×ˢ S) Prod.fst (fun x hx ↦ ?_)
      (fun x₁ hx₁ x₂ hx₂ hf ↦ ?_)).trans (by rw [card_product]; exact Nat.mul_le_mul hSc hSc)
  · simp only [mem_coe, mem_filter, T, mem_product] at hx ⊢
    exact ⟨hdvd_mem hx.1.1.1 ⟨x.1.2 * x.2, by rw [← mul_assoc, hx.2]⟩,
      hdvd_mem hx.1.1.2 ⟨x.1.1 * x.2, by rw [← hx.2]; ring⟩⟩
  · simp only [mem_coe, mem_filter, T, mem_product] at hx₁ hx₂
    exact Prod.ext hf (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos
      (Nat.prime_of_mem_primesLE hx₁.1.1.1).pos (Nat.prime_of_mem_primesLE hx₁.1.1.2).pos)
      (hx₁.2.trans (hx₂.2.symm.trans (by rw [← hf]))))
/-- Chebyshev lower bound `#(greenPeluseSet N) ≥ ((log 2)^3 / 9) * N^3 / (log N)^3` (`4 ≤ N`). -/
theorem card_greenPeluseSet_ge_of_four_le {N : ℕ} (hN : 4 ≤ N) :
    ((Real.log 2) ^ 3 / 9) * (N : ℝ) ^ 3 / (Real.log N) ^ 3 ≤ (#(greenPeluseSet N) : ℝ) := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hcube : ((N : ℝ) * Real.log 2 / Real.log N) ^ 3 ≤ 9 * (#(greenPeluseSet N) : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (Chebyshev.pi_ge_of_four_le hN) 3).trans
      (by exact_mod_cast primeCounting_cube_le_nine_mul_card_greenPeluseSet N)
  nlinarith [show ((N : ℝ) * Real.log 2 / Real.log N) ^ 3 =
    9 * (((Real.log 2) ^ 3 / 9) * (N : ℝ) ^ 3 / (Real.log N) ^ 3) by ring]
/-- Asymptotic Chebyshev lower bound on `#(greenPeluseSet N)`. -/
theorem eventually_card_greenPeluseSet_ge :
    ∀ᶠ N : ℕ in atTop,
      ((Real.log 2) ^ 3 / 9) * (N : ℝ) ^ 3 / (Real.log N) ^ 3 ≤ (#(greenPeluseSet N) : ℝ) :=
  (eventually_ge_atTop 4).mono fun _ ↦ card_greenPeluseSet_ge_of_four_le
private lemma eventually_le_card_greenPeluseSet : ∀ᶠ N : ℕ in atTop, N ≤ #(greenPeluseSet N) := by
  let c₁ : ℝ := (Real.log 2) ^ 3 / 9
  have hc₁ : 0 < c₁ := by have := Real.log_pos one_lt_two; positivity
  filter_upwards [eventually_ge_atTop 2, eventually_card_greenPeluseSet_ge,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (27 / c₁)] with N hN2 hlb hbig
  have hN_pos : (0 : ℝ) < N := by positivity
  have hlog_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hlog_cube : (Real.log N) ^ 3 ≤ 27 * N := by
    have h1 := pow_le_pow_left₀ hlog_pos.le
      (by simpa using log_le_inv_mul_rpow hN_pos (by norm_num : (0 : ℝ) < 1 / 3)) 3
    have h2 : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (N : ℝ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]; norm_num
    nlinarith [h1, h2]
  have hcN : (Real.log N) ^ 3 ≤ c₁ * (N : ℝ) ^ 2 := by nlinarith [(div_le_iff₀ hc₁).mp hbig]
  have hstep : (N : ℝ) ≤ c₁ * (N : ℝ) ^ 3 / (Real.log N) ^ 3 :=
    (le_div_iff₀ (pow_pos hlog_pos 3)).mpr (by nlinarith)
  exact_mod_cast hstep.trans hlb

/-- Upper bound `#(greenPeluseSet N + greenPeluseSet N) ≤ 2 * N ^ 3`. -/
theorem card_add_self_greenPeluseSet_le (N : ℕ) :
    #(greenPeluseSet N + greenPeluseSet N) ≤ 2 * N ^ 3 := by
  refine (card_le_card (t := Finset.Icc 1 (2 * N ^ 3)) fun x hx ↦ ?_).trans (by simp)
  rcases Finset.mem_add.mp hx with ⟨a, ha, b, hb, rfl⟩
  have hmem : ∀ {y : ℕ}, y ∈ greenPeluseSet N → 1 ≤ y ∧ y ≤ N ^ 3 := fun hy ↦ by
    rcases mem_greenPeluseSet.mp hy with ⟨p, hp, q, hq, r, hr, rfl⟩
    have hp1 := Nat.mem_primesLE.mp hp; have hq1 := Nat.mem_primesLE.mp hq
    have hr1 := Nat.mem_primesLE.mp hr
    exact ⟨Nat.mul_pos (Nat.mul_pos hp1.2.pos hq1.2.pos) hr1.2.pos,
      (Nat.mul_le_mul (Nat.mul_le_mul hp1.1 hq1.1) hr1.1).trans_eq (by ring)⟩
  have ha' := hmem ha; have hb' := hmem hb; exact mem_Icc.mpr ⟨by omega, by omega⟩
/-- Additive Sidon upper bound `s_+(greenPeluseSet N) ≤ C₁ (#(greenPeluseSet N))^(2/3)`. -/
theorem eventually_maxAddSidonCard_greenPeluseSet_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᶠ N : ℕ in atTop,
      ((greenPeluseSet N).maxAddSidonCard : ℝ) ≤
        C₁ * (#(greenPeluseSet N) : ℝ) ^ ((2 : ℝ) / 3) := by
  let c₁ : ℝ := (Real.log 2) ^ 3 / 9
  have hc₁ : 0 < c₁ := by have := Real.log_pos one_lt_two; positivity
  let C₁ : ℝ := 54 * (1 / c₁) ^ ((1 : ℝ) / 2); refine ⟨C₁, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_card_greenPeluseSet_ge,
    eventually_le_card_greenPeluseSet] with N hN2 hlb hNle
  set B := greenPeluseSet N; set s := B.maxAddSidonCard
  have hs_sq_nat : s ^ 2 ≤ 2 * #(B + B) := by
    have hchoose := Finset.choose_maxAddSidonCard_le_card_add_self B
    have hmul : s * (s + 1) = 2 * (s + 1).choose 2 := by
      rcases Nat.even_mul_succ_self s with ⟨k, hk⟩
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (s + 1) s, hk]; omega
    nlinarith
  have hs_sq : (s : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 3 := by
    exact_mod_cast hs_sq_nat.trans
      ((Nat.mul_le_mul_left 2 (card_add_self_greenPeluseSet_le N)).trans_eq (by ring))
  have hB_ge2 : (2 : ℝ) ≤ (#B : ℝ) := by exact_mod_cast le_trans hN2 hNle
  have hB_pos : (0 : ℝ) < (#B : ℝ) := by linarith
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hlogB_pos : 0 < Real.log (#B : ℝ) := Real.log_pos (by linarith)
  have hN3_le : (N : ℝ) ^ 3 ≤ (1 / c₁) * (#B : ℝ) * (Real.log (#B : ℝ)) ^ 3 := by
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀' hc₁]
    exact ((div_le_iff₀ (pow_pos hlogN 3)).mp hlb).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogN.le (Real.log_le_log (by positivity) (by exact_mod_cast hNle)) 3)
      (by positivity))
  have hlog3 : (Real.log (#B : ℝ)) ^ 3 ≤ 729 * (#B : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := pow_le_pow_left₀ hlogB_pos.le
      (by simpa using log_le_inv_mul_rpow hB_pos (by norm_num : (0 : ℝ) < 1 / 9)) 3
    have h3 : ((#B : ℝ) ^ ((1 : ℝ) / 9)) ^ 3 = (#B : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hB_pos.le]; congr 1; norm_num
    nlinarith [h1, h3]
  have hc1_sq : ((1 / c₁) ^ ((1 : ℝ) / 2)) ^ 2 = 1 / c₁ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
  have hrp1 : ((#B : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (#B : ℝ) * (#B : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hB_pos.le]
    nth_rw 2 [← Real.rpow_one (#B : ℝ)]; rw [← Real.rpow_add hB_pos]; congr 1; norm_num
  have hsq_final : (s : ℝ) ^ 2 ≤ (C₁ * (#B : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := calc
    (s : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 3 := hs_sq
    _ ≤ 4 * ((1 / c₁) * (#B : ℝ) * (Real.log (#B : ℝ)) ^ 3) := by gcongr
    _ ≤ 4 * ((1 / c₁) * (#B : ℝ) * (729 * (#B : ℝ) ^ ((1 : ℝ) / 3))) := by gcongr
    _ = (C₁ * (#B : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
        dsimp [C₁]; rw [mul_pow, mul_pow, hc1_sq, hrp1]; ring
  by_contra hlt; push Not at hlt; nlinarith [show 0 ≤ C₁ * (#B : ℝ) ^ ((2 : ℝ) / 3) by positivity]

/-- Kővári–Sós–Turán bound for multiplicative Sidon subsets `E ⊆ greenPeluseSet N`. -/
theorem card_sq_le_of_isMulSidon_greenPeluseSet {N : ℕ} {E : Finset ℕ}
    (hEB : E ⊆ greenPeluseSet N) (hEsid : Set.IsMulSidon (E : Set ℕ)) :
    #E ^ 2 ≤ #(Nat.primesLE N * Nat.primesLE N) * (#E + #(Nat.primesLE N) ^ 2) := by
  classical
  set P := Nat.primesLE N; set Q := Nat.primesLE N * Nat.primesLE N
  let rep : ℕ → ℕ × ℕ := fun b ↦ (b.minFac, b / b.minFac)
  have hrep_spec : ∀ {b : ℕ} (hb : b ∈ E),
      (rep b).1 ∈ P ∧ (rep b).2 ∈ Q ∧ (rep b).1 * (rep b).2 = b := fun {b} hb ↦ by
    dsimp only [rep]
    rcases mem_greenPeluseSet.mp (hEB hb) with ⟨p, hp, q, hq, r, hr, hmul⟩
    have hpP := (Nat.mem_primesLE.mp hp).2
    have hqP := (Nat.mem_primesLE.mp hq).2
    have hrP := (Nat.mem_primesLE.mp hr).2
    have hb_ne1 : b ≠ 1 := by
      have h8 : 2 * 2 * 2 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul hpP.two_le hqP.two_le) hrP.two_le
      omega
    have hm_prime : b.minFac.Prime := Nat.minFac_prime hb_ne1
    have hm_dvd : b.minFac ∣ p * q * r := hmul ▸ Nat.minFac_dvd b
    have hmul_eq : b.minFac * (b / b.minFac) = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
    rcases hm_prime.dvd_mul.mp hm_dvd with hpq | hmr
    · rcases hm_prime.dvd_mul.mp hpq with hmp | hmq
      · have heq : b.minFac = p := (hpP.eq_one_or_self_of_dvd _ hmp).resolve_left hm_prime.ne_one
        have hdiv : b / b.minFac = q * r := by
          rw [heq, ← hmul, mul_assoc, Nat.mul_div_right _ hpP.pos]
        exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hq hr, hmul_eq⟩
      · have heq : b.minFac = q := (hqP.eq_one_or_self_of_dvd _ hmq).resolve_left hm_prime.ne_one
        have hdiv : b / b.minFac = p * r := by
          rw [heq, ← hmul, show p * q * r = q * (p * r) by ring, Nat.mul_div_right _ hqP.pos]
        exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hp hr, hmul_eq⟩
    · have heq : b.minFac = r := (hrP.eq_one_or_self_of_dvd _ hmr).resolve_left hm_prime.ne_one
      have hdiv : b / b.minFac = p * q := by
        rw [heq, ← hmul, show p * q * r = r * (p * q) by ring, Nat.mul_div_right _ hrP.pos]
      exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hp hq, hmul_eq⟩
  let G : Finset (ℕ × ℕ) := E.image rep
  have hG_sub : G ⊆ P ×ˢ Q := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩
    exact mem_product.mpr ⟨(hrep_spec hb).1, (hrep_spec hb).2.1⟩
  have hG_card : #G = #E := card_image_of_injOn fun b₁ hb₁ b₂ hb₂ heq ↦
    ((hrep_spec (mem_coe.mp hb₁)).2.2.symm.trans (by rw [heq])).trans
      (hrep_spec (mem_coe.mp hb₂)).2.2
  have hG_mul : ∀ x ∈ G, x.1 * x.2 ∈ E := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩; rwa [(hrep_spec hb).2.2]
  have hC4 : ∀ {p p' : ℕ}, p ∈ P → p ≠ p' →
      #(Q.filter fun u ↦ (p, u) ∈ G ∧ (p', u) ∈ G) ≤ 1 := fun {p p'} hp hne ↦ by
    refine card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_; simp only [mem_filter] at hu₁ hu₂
    rcases hEsid (mem_coe.mpr (hG_mul _ hu₁.2.1)) (mem_coe.mpr (hG_mul _ hu₂.2.2))
        (mem_coe.mpr (hG_mul _ hu₁.2.2)) (mem_coe.mpr (hG_mul _ hu₂.2.1)) (by ring) with
      ⟨h1, _⟩ | ⟨h2, _⟩
    · rcases Finset.mem_mul.mp hu₁.1 with ⟨a, ha, b, hb, rfl⟩
      exact absurd (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos
        (Nat.prime_of_mem_primesLE ha).pos (Nat.prime_of_mem_primesLE hb).pos) h1) hne
    · exact Nat.eq_of_mul_eq_mul_left (Nat.prime_of_mem_primesLE hp).pos h2
  let ind : ℕ × ℕ → ℕ := fun x ↦ if x ∈ G then 1 else 0
  have hcard_sum : #E = ∑ u ∈ Q, ∑ p ∈ P, ind (p, u) :=
    hG_card.symm.trans ((card_eq_sum_ite hG_sub).trans
      ((Finset.sum_product (s := P) (t := Q) (f := ind)).trans sum_comm))
  have hcs : #E ^ 2 ≤ #Q * ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 := by
    rw [hcard_sum]; exact sq_sum_le_card_mul_sum_sq
  have hpair_le : ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 ≤ #E + #P ^ 2 := by
    have hexp : ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 =
        ∑ p ∈ P, ∑ p' ∈ P, ∑ u ∈ Q, ind (p, u) * ind (p', u) :=
      (sum_congr rfl fun _ _ ↦ by rw [sq, sum_mul_sum]).trans
        (sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm))
    have hsplit : ∀ p ∈ P, ∑ p' ∈ P, ∑ u ∈ Q, ind (p, u) * ind (p', u) =
        (∑ u ∈ Q, ind (p, u)) +
          ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u) := fun p hp ↦ by
      rw [← add_sum_erase _ _ hp]; congr 1
      exact sum_congr rfl fun u _ ↦ by simp only [ind]; split_ifs <;> rfl
    rw [hexp, sum_congr rfl hsplit, sum_add_distrib]
    have hdiag : ∑ p ∈ P, ∑ u ∈ Q, ind (p, u) = #E := by rw [hcard_sum, sum_comm]
    have hoff : ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u) ≤ #P ^ 2 := by
      calc ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u)
          ≤ ∑ p ∈ P, ∑ _p' ∈ P.erase p, 1 := sum_le_sum fun p hp ↦ sum_le_sum fun p' hp' ↦ by
            have hq : ∑ u ∈ Q, ind (p, u) * ind (p', u) =
                #(Q.filter fun u ↦ (p, u) ∈ G ∧ (p', u) ∈ G) := by
              rw [card_filter]; exact sum_congr rfl fun u _ ↦ by
                simp only [ind]; split_ifs <;> simp_all
            exact hq ▸ hC4 hp (ne_of_mem_erase hp').symm
        _ ≤ ∑ _p ∈ P, #P := sum_le_sum fun _ _ ↦ by
            simp only [sum_const, smul_eq_mul, mul_one]; exact card_erase_le
        _ = #P ^ 2 := by simp [sq]
    omega
  exact hcs.trans (Nat.mul_le_mul_left #Q hpair_le)
/-- Combinatorial upper bound `s_*(greenPeluseSet N) ≤ 3 * (π N) ^ 2`. -/
theorem maxMulSidonCard_greenPeluseSet_le (N : ℕ) :
    (greenPeluseSet N).maxMulSidonCard ≤ 3 * (π N) ^ 2 := by
  obtain ⟨E, hEB, hEsid, hcard⟩ := Finset.exists_subset_isMulSidon_card_eq (greenPeluseSet N)
  rw [← hcard]; have hsq := card_sq_le_of_isMulSidon_greenPeluseSet hEB hEsid
  have hQ_le : #(Nat.primesLE N * Nat.primesLE N) ≤ (π N) ^ 2 :=
    Finset.card_mul_le.trans_eq (by rw [Nat.primesLE_card_eq_primeCounting, sq])
  rw [Nat.primesLE_card_eq_primeCounting] at hsq; by_cases hle : #E ≤ (π N) ^ 2; · omega
  push Not at hle
  have h1 : #E * #E ≤ (2 * (π N) ^ 2) * #E := ((sq #E).symm.trans_le hsq).trans
    ((Nat.mul_le_mul hQ_le (by omega : #E + (π N) ^ 2 ≤ #E + #E)).trans_eq (by ring))
  have h2 := Nat.le_of_mul_le_mul_right h1 (by omega); omega
/-- Unconditional bound `s_*(B) ≤ 3 * 9^(2/3) * (#B)^(2/3)` for `B = greenPeluseSet N`. -/
theorem maxMulSidonCard_greenPeluseSet_le_rpow (N : ℕ) :
    ((greenPeluseSet N).maxMulSidonCard : ℝ) ≤
      (3 * (9 : ℝ) ^ ((2 : ℝ) / 3)) * (#(greenPeluseSet N) : ℝ) ^ ((2 : ℝ) / 3) := by
  have hcube : (π N : ℝ) ^ 3 ≤ 9 * (#(greenPeluseSet N) : ℝ) := by
    exact_mod_cast primeCounting_cube_le_nine_mul_card_greenPeluseSet N
  have hsq : (π N : ℝ) ^ 2 ≤
      (9 : ℝ) ^ ((2 : ℝ) / 3) * (#(greenPeluseSet N) : ℝ) ^ ((2 : ℝ) / 3) := by
    have heq : ((π N : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (π N : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    exact heq.symm.trans_le ((Real.rpow_le_rpow (by positivity) hcube (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)))
  have hcomb : ((greenPeluseSet N).maxMulSidonCard : ℝ) ≤ 3 * (π N : ℝ) ^ 2 := by
    exact_mod_cast maxMulSidonCard_greenPeluseSet_le N
  nlinarith
/-- Multiplicative Sidon upper bound `s_*(greenPeluseSet N) ≤ C₂ (#(greenPeluseSet N))^(2/3)`. -/
theorem eventually_maxMulSidonCard_greenPeluseSet_le :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ᶠ N : ℕ in atTop,
      ((greenPeluseSet N).maxMulSidonCard : ℝ) ≤
        C₂ * (#(greenPeluseSet N) : ℝ) ^ ((2 : ℝ) / 3) :=
  ⟨3 * (9 : ℝ) ^ ((2 : ℝ) / 3), by positivity,
    Filter.Eventually.of_forall maxMulSidonCard_greenPeluseSet_le_rpow⟩

/-- Green–Peluse triple-prime construction: arbitrarily large sets `B = greenPeluseSet N`
satisfy `max(s_+(B), s_*(B)) ≤ C (#B)^(2/3)`. -/
theorem exists_greenPeluse_max_add_mul_sidon_le :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ #(greenPeluseSet N) ∧
      max ((greenPeluseSet N).maxAddSidonCard : ℝ)
          ((greenPeluseSet N).maxMulSidonCard : ℝ) ≤
        C * (#(greenPeluseSet N) : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C₁, hC₁, hadd⟩ := eventually_maxAddSidonCard_greenPeluseSet_le
  obtain ⟨C₂, hC₂, hmul⟩ := eventually_maxMulSidonCard_greenPeluseSet_le
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_le_card_greenPeluseSet.and (hadd.and hmul))
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun M ↦ ?_⟩
  obtain ⟨hcard, hA, hM⟩ := hN₀ (max M N₀) (le_max_right M N₀)
  exact ⟨max M N₀, le_trans (le_max_left M N₀) hcard, max_le
    (hA.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (by positivity)))
    (hM.trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (by positivity)))⟩

/-- Any subset `E ⊆ greenPeluseSet N` with `#E > 3 (π N)^2` contains a multiplicative quadruple
`p * q * r, p' * q * r, p * q' * r', p' * q' * r'` with `p ≠ p'` and `q * r ≠ q' * r'`. -/
theorem exists_four_prod_of_card_gt_greenPeluseSet {N : ℕ} {E : Finset ℕ}
    (hEB : E ⊆ greenPeluseSet N) (hgt : 3 * (π N) ^ 2 < #E) :
    ∃ p ∈ Nat.primesLE N, ∃ p' ∈ Nat.primesLE N,
      ∃ q ∈ Nat.primesLE N, ∃ r ∈ Nat.primesLE N,
      ∃ q' ∈ Nat.primesLE N, ∃ r' ∈ Nat.primesLE N,
      p ≠ p' ∧ q * r ≠ q' * r' ∧
      p * q * r ∈ E ∧ p' * q * r ∈ E ∧ p * q' * r' ∈ E ∧ p' * q' * r' ∈ E ∧
      (p * q * r) * (p' * q' * r') = (p' * q * r) * (p * q' * r') := by
  classical
  by_contra hno
  set P := Nat.primesLE N; set Q := Nat.primesLE N * Nat.primesLE N
  let rep : ℕ → ℕ × ℕ := fun b ↦ (b.minFac, b / b.minFac)
  have hrep_spec : ∀ {b : ℕ} (hb : b ∈ E),
      (rep b).1 ∈ P ∧ (rep b).2 ∈ Q ∧ (rep b).1 * (rep b).2 = b := fun {b} hb ↦ by
    dsimp only [rep]
    rcases mem_greenPeluseSet.mp (hEB hb) with ⟨p, hp, q, hq, r, hr, hmul⟩
    have hpP := (Nat.mem_primesLE.mp hp).2
    have hqP := (Nat.mem_primesLE.mp hq).2
    have hrP := (Nat.mem_primesLE.mp hr).2
    have hb_ne1 : b ≠ 1 := by
      have h8 : 2 * 2 * 2 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul hpP.two_le hqP.two_le) hrP.two_le
      omega
    have hm_prime : b.minFac.Prime := Nat.minFac_prime hb_ne1
    have hm_dvd : b.minFac ∣ p * q * r := hmul ▸ Nat.minFac_dvd b
    have hmul_eq : b.minFac * (b / b.minFac) = b := Nat.mul_div_cancel' (Nat.minFac_dvd b)
    rcases hm_prime.dvd_mul.mp hm_dvd with hpq | hmr
    · rcases hm_prime.dvd_mul.mp hpq with hmp | hmq
      · have heq : b.minFac = p := (hpP.eq_one_or_self_of_dvd _ hmp).resolve_left hm_prime.ne_one
        have hdiv : b / b.minFac = q * r := by
          rw [heq, ← hmul, mul_assoc, Nat.mul_div_right _ hpP.pos]
        exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hq hr, hmul_eq⟩
      · have heq : b.minFac = q := (hqP.eq_one_or_self_of_dvd _ hmq).resolve_left hm_prime.ne_one
        have hdiv : b / b.minFac = p * r := by
          rw [heq, ← hmul, show p * q * r = q * (p * r) by ring, Nat.mul_div_right _ hqP.pos]
        exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hp hr, hmul_eq⟩
    · have heq : b.minFac = r := (hrP.eq_one_or_self_of_dvd _ hmr).resolve_left hm_prime.ne_one
      have hdiv : b / b.minFac = p * q := by
        rw [heq, ← hmul, show p * q * r = r * (p * q) by ring, Nat.mul_div_right _ hrP.pos]
      exact ⟨by rwa [heq], by rw [hdiv]; exact Finset.mul_mem_mul hp hq, hmul_eq⟩
  let G : Finset (ℕ × ℕ) := E.image rep
  have hG_sub : G ⊆ P ×ˢ Q := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩
    exact mem_product.mpr ⟨(hrep_spec hb).1, (hrep_spec hb).2.1⟩
  have hG_card : #G = #E := card_image_of_injOn fun b₁ hb₁ b₂ hb₂ heq ↦
    ((hrep_spec (mem_coe.mp hb₁)).2.2.symm.trans (by rw [heq])).trans
      (hrep_spec (mem_coe.mp hb₂)).2.2
  have hG_mul : ∀ x ∈ G, x.1 * x.2 ∈ E := fun x hx ↦ by
    rcases mem_image.mp hx with ⟨b, hb, rfl⟩; rwa [(hrep_spec hb).2.2]
  have hC4 : ∀ {p p' : ℕ}, p ∈ P → p' ∈ P → p ≠ p' →
      #(Q.filter fun u ↦ (p, u) ∈ G ∧ (p', u) ∈ G) ≤ 1 := fun {p p'} hp hp' hne ↦ by
    refine card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    by_contra hune
    simp only [mem_filter] at hu₁ hu₂
    rcases Finset.mem_mul.mp hu₁.1 with ⟨q, hq, r, hr, rfl⟩
    rcases Finset.mem_mul.mp hu₂.1 with ⟨q', hq', r', hr', rfl⟩
    have hm1 : p * q * r ∈ E := mul_assoc p q r ▸ hG_mul (p, q * r) hu₁.2.1
    have hm2 : p' * q * r ∈ E := mul_assoc p' q r ▸ hG_mul (p', q * r) hu₁.2.2
    have hm3 : p * q' * r' ∈ E := mul_assoc p q' r' ▸ hG_mul (p, q' * r') hu₂.2.1
    have hm4 : p' * q' * r' ∈ E := mul_assoc p' q' r' ▸ hG_mul (p', q' * r') hu₂.2.2
    exact hno ⟨p, hp, p', hp', q, hq, r, hr, q', hq', r', hr', hne, hune,
      hm1, hm2, hm3, hm4, by ring⟩
  let ind : ℕ × ℕ → ℕ := fun x ↦ if x ∈ G then 1 else 0
  have hcard_sum : #E = ∑ u ∈ Q, ∑ p ∈ P, ind (p, u) :=
    hG_card.symm.trans ((card_eq_sum_ite hG_sub).trans
      ((Finset.sum_product (s := P) (t := Q) (f := ind)).trans sum_comm))
  have hcs : #E ^ 2 ≤ #Q * ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 := by
    rw [hcard_sum]; exact sq_sum_le_card_mul_sum_sq
  have hpair_le : ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 ≤ #E + #P ^ 2 := by
    have hexp : ∑ u ∈ Q, (∑ p ∈ P, ind (p, u)) ^ 2 =
        ∑ p ∈ P, ∑ p' ∈ P, ∑ u ∈ Q, ind (p, u) * ind (p', u) :=
      (sum_congr rfl fun _ _ ↦ by rw [sq, sum_mul_sum]).trans
        (sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_comm))
    have hsplit : ∀ p ∈ P, ∑ p' ∈ P, ∑ u ∈ Q, ind (p, u) * ind (p', u) =
        (∑ u ∈ Q, ind (p, u)) +
          ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u) := fun p hp ↦ by
      rw [← add_sum_erase _ _ hp]; congr 1
      exact sum_congr rfl fun u _ ↦ by simp only [ind]; split_ifs <;> rfl
    rw [hexp, sum_congr rfl hsplit, sum_add_distrib]
    have hdiag : ∑ p ∈ P, ∑ u ∈ Q, ind (p, u) = #E := by rw [hcard_sum, sum_comm]
    have hoff : ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u) ≤ #P ^ 2 := by
      calc ∑ p ∈ P, ∑ p' ∈ P.erase p, ∑ u ∈ Q, ind (p, u) * ind (p', u)
          ≤ ∑ p ∈ P, ∑ _p' ∈ P.erase p, 1 := sum_le_sum fun p hp ↦ sum_le_sum fun p' hp' ↦ by
            have hq : ∑ u ∈ Q, ind (p, u) * ind (p', u) =
                #(Q.filter fun u ↦ (p, u) ∈ G ∧ (p', u) ∈ G) := by
              rw [card_filter]; exact sum_congr rfl fun u _ ↦ by
                simp only [ind]; split_ifs <;> simp_all
            exact hq ▸ hC4 hp (mem_of_mem_erase hp') (ne_of_mem_erase hp').symm
        _ ≤ ∑ _p ∈ P, #P := sum_le_sum fun _ _ ↦ by
            simp only [sum_const, smul_eq_mul, mul_one]; exact card_erase_le
        _ = #P ^ 2 := by simp [sq]
    omega
  have hsq : #E ^ 2 ≤ #Q * (#E + #P ^ 2) := hcs.trans (Nat.mul_le_mul_left #Q hpair_le)
  have hQ_le : #Q ≤ (π N) ^ 2 :=
    Finset.card_mul_le.trans_eq (by rw [Nat.primesLE_card_eq_primeCounting, sq])
  rw [Nat.primesLE_card_eq_primeCounting] at hsq
  by_cases hle : #E ≤ (π N) ^ 2; · omega
  push Not at hle
  have h1 : #E * #E ≤ (2 * (π N) ^ 2) * #E := ((sq #E).symm.trans_le hsq).trans
    ((Nat.mul_le_mul hQ_le (by omega : #E + (π N) ^ 2 ≤ #E + #E)).trans_eq (by ring))
  have h2 := Nat.le_of_mul_le_mul_right h1 (by omega); omega

end Papers.arxiv_2103_13066
