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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Papers.arxiv_2103_13066.BalogWooleyConstruction
public import Papers.arxiv_2103_13066.MultiplicationTableSaving

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rebalanced Balog–Wooley Construction and Sharp `κ < 2 / 3` Boundary

Formalizes the post-proof logarithmic refinement of Theorem 3.6 (`main.tex`, lines 562–566) and the
resulting sharp boundary obstructions (`κ < 2 / 3` and `β > 7 / 3`, `main.tex`, line 572) in
Oliver Roche-Newton and Audie Warren, *"Additive and multiplicative Sidon sets"*
(`arXiv:2103.13066v1`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `rebalancedBalogWooleySlice`, `rebalancedBalogWooleySet`, `rebalancedLength`,
  `exists_card_mul_self_balogWooleySet_le_div_log_rpow`,
  `exists_max_lowEnergyCardWith_rebalancedBalogWooleySet_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCardWith_le_div_log_rpow`,
  `exists_const_forall_exists_finset_max_lowEnergyCard_le_div_log_rpow`: logarithmic saving in
  `#(balogWooleySet N * balogWooleySet N)` and the rebalanced construction achieving
  `max (t_+(A), t_*(A)) ≤ C * |A|^{5/6} / (log |A|)^c` with `c = 1 / 600 > 0`.
* `not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_le`,
  `not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_le`: endpoint strengthening of the
  Question 3.3 negation to all `κ ≥ 5 / 6` (including `κ = 5 / 6`).
* `not_lowEnergySubsetBound_seven_thirds`, `not_lowEnergySubsetBound_of_le_seven_thirds`,
  `not_balogWooleyPartitionBound_two_thirds`, `not_balogWooleyPartitionBound_of_two_thirds_le`,
  `lt_two_thirds_of_balogWooleyPartitionBound`: sharp boundary refutation at `β = 7 / 3` and
  `κ = 2 / 3`, certifying `Real.BalogWooleyPartitionBound κ → κ < 2 / 3`.

## Source correspondence

* Section 3.2, post-proof remark after Theorem 3.6 (lines 562–566):
  `exists_card_mul_self_balogWooleySet_le_div_log_rpow`, `rebalancedBalogWooleySlice`,
  `rebalancedBalogWooleySet`, `rebalancedLength`,
  `exists_max_lowEnergyCardWith_rebalancedBalogWooleySet_le`,
  `exists_const_forall_exists_finset_max_lowEnergyCardWith_le_div_log_rpow`,
  `exists_const_forall_exists_finset_max_lowEnergyCard_le_div_log_rpow`,
  `not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_le`,
  `not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_le`.
* Section 3.3, sharp `κ < 2 / 3` necessity for Balog–Wooley partitions (line 572):
  `not_lowEnergySubsetBound_seven_thirds`, `not_lowEnergySubsetBound_of_le_seven_thirds`,
  `not_balogWooleyPartitionBound_two_thirds`, `not_balogWooleyPartitionBound_of_two_thirds_le`,
  `lt_two_thirds_of_balogWooleyPartitionBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_13066

open Finset Filter
open scoped Pointwise Combinatorics.Additive

/-! ### 1. Rebalanced Balog–Wooley Construction (`rebalancedBalogWooleySet`) -/

/-- The `j`-th dyadic arithmetic progression slice `{(2 * i - 1) * 2 ^ j : 1 ≤ i ≤ M}` of length
`M`. -/
noncomputable def rebalancedBalogWooleySlice (M j : ℕ) : Finset ℝ :=
  (Finset.Icc 1 M).image fun i : ℕ ↦ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j

/-- Definitional unfolding of `rebalancedBalogWooleySlice`. -/
theorem rebalancedBalogWooleySlice_def (M j : ℕ) : rebalancedBalogWooleySlice M j =
    (Finset.Icc 1 M).image fun i : ℕ ↦ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j := by rfl

/-- Membership characterization for `rebalancedBalogWooleySlice M j`. -/
@[simp] theorem mem_rebalancedBalogWooleySlice {M j : ℕ} {x : ℝ} :
    x ∈ rebalancedBalogWooleySlice M j ↔
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ M ∧ ((2 * i - 1 : ℕ) : ℝ) * (2 : ℝ) ^ j = x := by
  simp only [rebalancedBalogWooleySlice, mem_image, mem_Icc, and_assoc]

/-- The rebalanced Balog–Wooley set `⋃_{1 ≤ j ≤ J} rebalancedBalogWooleySlice M j` of cardinality
`M * J`. -/
noncomputable def rebalancedBalogWooleySet (M J : ℕ) : Finset ℝ :=
  (Finset.Icc 1 J).biUnion (rebalancedBalogWooleySlice M)

/-- Definitional unfolding of `rebalancedBalogWooleySet`. -/
theorem rebalancedBalogWooleySet_def (M J : ℕ) :
    rebalancedBalogWooleySet M J = (Finset.Icc 1 J).biUnion (rebalancedBalogWooleySlice M) := by rfl

/-- Membership characterization for `rebalancedBalogWooleySet M J`. -/
theorem mem_rebalancedBalogWooleySet {M J : ℕ} {x : ℝ} :
    x ∈ rebalancedBalogWooleySet M J ↔
      ∃ j ∈ Finset.Icc 1 J, x ∈ rebalancedBalogWooleySlice M j := by
  simp only [rebalancedBalogWooleySet, mem_biUnion]

/-- Specializing `rebalancedBalogWooleySet (N ^ 2) N` recovers `balogWooleySet N`. -/
theorem rebalancedBalogWooleySet_sq_eq (N : ℕ) :
    rebalancedBalogWooleySet (N ^ 2) N = balogWooleySet N := by
  rw [rebalancedBalogWooleySet_def, balogWooleySet_def]
  congr 1
  funext j
  rw [rebalancedBalogWooleySlice_def, balogWooleySlice_def]

private lemma odd_mul_two_pow_inj_aux {i₁ i₂ j₁ j₂ : ℕ} (hi₁ : 1 ≤ i₁) (hi₂ : 1 ≤ i₂)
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

/-- Exact cardinality `#(rebalancedBalogWooleySlice M j) = M`. -/
@[simp] theorem card_rebalancedBalogWooleySlice (M j : ℕ) :
    #(rebalancedBalogWooleySlice M j) = M := by
  rw [rebalancedBalogWooleySlice, card_image_of_injOn]; · simp
  intro i₁ hi₁ i₂ hi₂ heq; rw [mem_coe, mem_Icc] at hi₁ hi₂
  exact (odd_mul_two_pow_inj_aux hi₁.1 hi₂.1 heq).1

/-- Distinct slices `rebalancedBalogWooleySlice M j` are pairwise disjoint. -/
theorem pairwiseDisjoint_rebalancedBalogWooleySlice (M J : ℕ) :
    (Finset.Icc 1 J : Set ℕ).PairwiseDisjoint (rebalancedBalogWooleySlice M) := by
  intro j₁ _ j₂ _ hne; rw [Function.onFun, disjoint_left]; intro x hx₁ hx₂
  rcases mem_rebalancedBalogWooleySlice.mp hx₁ with ⟨i₁, hi₁, _, rfl⟩
  rcases mem_rebalancedBalogWooleySlice.mp hx₂ with ⟨i₂, hi₂, _, heq⟩
  exact hne (odd_mul_two_pow_inj_aux hi₁ hi₂ heq.symm).2

/-- Exact cardinality `#(rebalancedBalogWooleySet M J) = M * J`. -/
@[simp] theorem card_rebalancedBalogWooleySet (M J : ℕ) :
    #(rebalancedBalogWooleySet M J) = M * J := by
  rw [rebalancedBalogWooleySet, card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦
    pairwiseDisjoint_rebalancedBalogWooleySlice M J (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne]
  simp only [card_rebalancedBalogWooleySlice, sum_const, Nat.card_Icc, smul_eq_mul]
  cases J with | zero => simp | succ n => rw [show n + 1 + 1 - 1 = n + 1 by omega]; ring

/-- Combinatorial product-set bound reducing `#(rebalancedBalogWooleySet M J * ...)` to the
multiplication table `#(Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M))`. -/
theorem card_mul_self_rebalancedBalogWooleySet_le_mul_Icc (M J : ℕ) :
    #(rebalancedBalogWooleySet M J * rebalancedBalogWooleySet M J) ≤
      #(Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M)) * (2 * J) := by
  let T : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M)) ×ˢ Finset.Icc 2 (2 * J)
  have hsub : rebalancedBalogWooleySet M J * rebalancedBalogWooleySet M J ⊆
      T.image fun p ↦ (p.1 : ℝ) * (2 : ℝ) ^ p.2 := fun z hz ↦ by
    rcases Finset.mem_mul.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_rebalancedBalogWooleySet.mp hx with ⟨j₁, hj₁, hxs⟩
    rcases mem_rebalancedBalogWooleySet.mp hy with ⟨j₂, hj₂, hys⟩
    rcases mem_rebalancedBalogWooleySlice.mp hxs with ⟨i₁, hi₁, hi₁M, rfl⟩
    rcases mem_rebalancedBalogWooleySlice.mp hys with ⟨i₂, hi₂, hi₂M, rfl⟩
    rw [mem_Icc] at hj₁ hj₂
    have hm_mem : (2 * i₁ - 1) * (2 * i₂ - 1) ∈ Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M) :=
      Finset.mul_mem_mul (mem_Icc.mpr ⟨by omega, by omega⟩) (mem_Icc.mpr ⟨by omega, by omega⟩)
    refine mem_image.mpr ⟨((2 * i₁ - 1) * (2 * i₂ - 1), j₁ + j₂),
      mem_product.mpr ⟨hm_mem, mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_⟩
    rw [Nat.cast_mul, pow_add]
    ring
  refine ((card_le_card hsub).trans card_image_le).trans ?_
  rw [card_product, Nat.card_Icc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Logarithmic improvement to `#(balogWooleySet N * balogWooleySet N) ≤ 4 * N ^ 5`, establishing
`#(balogWooleySet N * balogWooleySet N) ≤ C * N^5 / (log N)^(1/100)` for `2 ≤ N`. -/
theorem exists_card_mul_self_balogWooleySet_le_div_log_rpow :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (#(balogWooleySet N * balogWooleySet N) : ℝ) ≤
        C * (N : ℝ) ^ 5 / (Real.log N) ^ ((1 : ℝ) / 100) := by
  obtain ⟨C₀, hC₀_pos, hIcc⟩ := exists_card_mul_self_Icc_le_div_log_rpow
  refine ⟨8 * C₀, by positivity, fun N hN2 ↦ ?_⟩
  rw [← rebalancedBalogWooleySet_sq_eq N]
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h2N2 : 2 ≤ 2 * N ^ 2 := by nlinarith
  have hlog_le : Real.log N ≤ Real.log ((2 * N ^ 2 : ℕ) : ℝ) := by
    refine Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) ?_
    exact_mod_cast (by nlinarith : N ≤ 2 * N ^ 2)
  have hrpow_le : (Real.log N) ^ ((1 : ℝ) / 100) ≤
      (Real.log ((2 * N ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) :=
    Real.rpow_le_rpow hlogN_pos.le hlog_le (by norm_num)
  have h1 : (#(rebalancedBalogWooleySet (N ^ 2) N * rebalancedBalogWooleySet (N ^ 2) N) : ℝ) ≤
      (#(Finset.Icc 1 (2 * N ^ 2) * Finset.Icc 1 (2 * N ^ 2)) : ℝ) * (2 * (N : ℝ)) := by
    exact_mod_cast card_mul_self_rebalancedBalogWooleySet_le_mul_Icc (N ^ 2) N
  calc
    (#(rebalancedBalogWooleySet (N ^ 2) N * rebalancedBalogWooleySet (N ^ 2) N) : ℝ)
      ≤ (C₀ * ((2 * N ^ 2 : ℕ) : ℝ) ^ 2 /
          (Real.log ((2 * N ^ 2 : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) :=
        h1.trans (mul_le_mul_of_nonneg_right (hIcc (2 * N ^ 2) h2N2) (by positivity))
    _ ≤ (C₀ * ((2 * N ^ 2 : ℕ) : ℝ) ^ 2 / (Real.log N) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity)
          (Real.rpow_pos_of_pos hlogN_pos _) hrpow_le
    _ = 8 * C₀ * (N : ℝ) ^ 5 / (Real.log N) ^ ((1 : ℝ) / 100) := by push_cast; ring

private lemma card_add_self_rebalancedBalogWooleySlice_le (M j : ℕ) :
    #(rebalancedBalogWooleySlice M j + rebalancedBalogWooleySlice M j) ≤ 2 * M := by
  have hsub : rebalancedBalogWooleySlice M j + rebalancedBalogWooleySlice M j ⊆
      (Finset.Icc 1 (2 * M)).image fun k : ℕ ↦ (k : ℝ) * (2 : ℝ) ^ (j + 1) := fun z hz ↦ by
    rcases Finset.mem_add.mp hz with ⟨x, hx, y, hy, rfl⟩
    rcases mem_rebalancedBalogWooleySlice.mp hx with ⟨i₁, hi₁, hi₁M, rfl⟩
    rcases mem_rebalancedBalogWooleySlice.mp hy with ⟨i₂, hi₂, hi₂M, rfl⟩
    refine mem_image.mpr ⟨i₁ + i₂ - 1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hk : ((i₁ + i₂ - 1 : ℕ) : ℝ) * 2 = ((2 * i₁ - 1 : ℕ) : ℝ) + ((2 * i₂ - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (i₁ + i₂ - 1) * 2 = (2 * i₁ - 1) + (2 * i₂ - 1))
    rw [pow_succ', ← mul_assoc, hk]; ring
  exact (card_le_card hsub).trans (card_image_le.trans (by simp))

private lemma sum_addEnergy_inter_rebalancedSlice_le (M J : ℕ) (A' : Finset ℝ) :
    ∑ j ∈ Finset.Icc 1 J, E[A' ∩ rebalancedBalogWooleySlice M j] ≤ E[A'] := by
  let Q : ℕ → Finset ((ℝ × ℝ) × (ℝ × ℝ)) := fun j ↦
    (((A' ∩ rebalancedBalogWooleySlice M j) ×ˢ (A' ∩ rebalancedBalogWooleySlice M j)) ×ˢ
      ((A' ∩ rebalancedBalogWooleySlice M j) ×ˢ (A' ∩ rebalancedBalogWooleySlice M j))).filter
      fun q ↦ q.1.1 + q.1.2 = q.2.1 + q.2.2
  have hdisj : (Finset.Icc 1 J : Set ℕ).PairwiseDisjoint Q := fun j₁ hj₁ j₂ hj₂ hne ↦ by
    rw [Function.onFun, disjoint_left]; intro q hq₁ hq₂
    exact disjoint_left.mp (pairwiseDisjoint_rebalancedBalogWooleySlice M J hj₁ hj₂ hne)
      (mem_inter.mp (mem_product.mp (mem_product.mp (mem_filter.mp hq₁).1).1).1).2
      (mem_inter.mp (mem_product.mp (mem_product.mp (mem_filter.mp hq₂).1).1).1).2
  simp_rw [Finset.addEnergy_eq_card_filter (A' ∩ rebalancedBalogWooleySlice M _)]
  rw [← card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ hdisj (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne]
  exact (card_le_card (biUnion_subset.mpr fun _ _ ↦ filter_subset_filter _
    (product_subset_product (product_subset_product inter_subset_left inter_subset_left)
      (product_subset_product inter_subset_left inter_subset_left)))).trans
    (Finset.addEnergy_eq_card_filter A' A').symm.le

private lemma card_eq_sum_card_inter_rebalancedSlice {M J : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ rebalancedBalogWooleySet M J) :
    #A' = ∑ j ∈ Finset.Icc 1 J, #(A' ∩ rebalancedBalogWooleySlice M j) := by
  have heq : (Finset.Icc 1 J).biUnion (fun j ↦ A' ∩ rebalancedBalogWooleySlice M j) = A' := by
    ext x; simp only [mem_biUnion, mem_inter]
    exact ⟨fun ⟨_, _, hx, _⟩ ↦ hx, fun hx ↦
      let ⟨j, hj, hxj⟩ := mem_rebalancedBalogWooleySet.mp (hA' hx); ⟨j, hj, hx, hxj⟩⟩
  nth_rw 1 [← heq]
  exact card_biUnion fun j₁ hj₁ j₂ hj₂ hne ↦ (pairwiseDisjoint_rebalancedBalogWooleySlice M J
    (mem_coe.mpr hj₁) (mem_coe.mpr hj₂) hne).mono inter_subset_right inter_subset_right

private lemma rebalancedSlice_card_pow_four_le {M : ℕ} (A' : Finset ℝ) (j : ℕ) :
    (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ^ 4 ≤
      2 * (M : ℝ) * (E[A' ∩ rebalancedBalogWooleySlice M j] : ℝ) := by
  let S := A' ∩ rebalancedBalogWooleySlice M j
  have h1 : #S ^ 4 ≤ E[S] * #(S + S) := (by ring : #S ^ 4 = #S ^ 2 * #S ^ 2) ▸
    (le_card_add_mul_addEnergy S S).trans_eq (mul_comm _ _)
  have h2 : #(S + S) ≤ 2 * M :=
    (card_le_card (add_subset_add inter_subset_right inter_subset_right)).trans
      (card_add_self_rebalancedBalogWooleySlice_le M j)
  exact_mod_cast h1.trans ((Nat.mul_le_mul_left _ h2).trans_eq (mul_comm _ _))

/-- Heavy-slice additive energy lower bound for `A' ⊆ rebalancedBalogWooleySet M J`. -/
theorem addEnergy_ge_mul_sq_of_subset_rebalancedBalogWooleySet {M J : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ rebalancedBalogWooleySet M J) (hM : 1 ≤ M) {K : ℝ} (hK : 0 < K)
    (hbig : 32 * K * (M : ℝ) * (J : ℝ) ^ 3 ≤ (#A' : ℝ) ^ 2) :
    K * (#A' : ℝ) ^ 2 ≤ (E[A'] : ℝ) := by
  by_cases hJ : J = 0
  · subst hJ
    have hemp : A' = ∅ := subset_empty.mp (hA'.trans (by simp [rebalancedBalogWooleySet_def]))
    subst hemp; simp
  have hJ1 : 1 ≤ J := Nat.pos_of_ne_zero hJ
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hA'_sq_pos : 0 < (#A' : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hbig
  have hA'_pos : (0 : ℝ) < (#A' : ℝ) := by
    rcases Nat.eq_zero_or_pos #A' with hz | hp
    · rw [hz] at hA'_sq_pos; norm_num at hA'_sq_pos
    · exact_mod_cast hp
  let τ : ℝ := (4 * K * (#A' : ℝ) * (M : ℝ)) ^ ((1 : ℝ) / 3)
  have hτ_nn : 0 ≤ τ := by positivity
  have hτ_cube : τ ^ 3 = 4 * K * (#A' : ℝ) * (M : ℝ) := by
    dsimp only [τ]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; norm_num
  let I : Finset ℕ :=
    (Finset.Icc 1 J).filter fun j ↦ τ ≤ (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ)
  have hsum : (#A' : ℝ) = ∑ j ∈ I, (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) +
      ∑ j ∈ Finset.Icc 1 J \ I, (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) := by
    rw [add_comm, sum_sdiff (filter_subset _ _)]
    exact_mod_cast card_eq_sum_card_inter_rebalancedSlice hA'
  have hlight : ∑ j ∈ Finset.Icc 1 J \ I, (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ≤
      (J : ℝ) * τ := by
    have hc : #(Finset.Icc 1 J \ I) ≤ J :=
      (card_le_card (sdiff_subset : Finset.Icc 1 J \ I ⊆ _)).trans
        (by simp only [Nat.card_Icc]; omega)
    refine (sum_le_sum fun j hj ↦ not_lt.mp fun hlt ↦ (Finset.mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hlt.le⟩)).trans ?_
    rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hτ_nn
  have hheavy : (#A' : ℝ) - (J : ℝ) * τ ≤
      ∑ j ∈ I, (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) :=
    sub_le_iff_le_add.mpr (hsum.trans_le (add_le_add_right hlight _))
  have hslice_lb : ∀ j ∈ I, 2 * K * (#A' : ℝ) * (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ≤
      (E[A' ∩ rebalancedBalogWooleySlice M j] : ℝ) := fun j hj ↦ by
    have hp4 : (4 * K * (#A' : ℝ) * (M : ℝ)) * (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ≤
        (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ^ 4 := by
      rw [← hτ_cube, show (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ^ 4 =
        (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) ^ 3 *
          (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ_nn (mem_filter.mp hj).2 3)
        (Nat.cast_nonneg _)
    nlinarith [hp4.trans (rebalancedSlice_card_pow_four_le A' j)]
  have h2KA : 0 ≤ 2 * K * (#A' : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hE_lb : 2 * K * (#A' : ℝ) * ((#A' : ℝ) - (J : ℝ) * τ) ≤ (E[A'] : ℝ) := calc
    2 * K * (#A' : ℝ) * ((#A' : ℝ) - (J : ℝ) * τ)
      ≤ ∑ j ∈ I, 2 * K * (#A' : ℝ) * (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hheavy h2KA
    _ ≤ ∑ j ∈ I, (E[A' ∩ rebalancedBalogWooleySlice M j] : ℝ) := sum_le_sum hslice_lb
    _ ≤ (E[A'] : ℝ) := by
        exact_mod_cast (sum_le_sum_of_subset (filter_subset _ _)).trans
          (sum_addEnergy_inter_rebalancedSlice_le M J A')
  have hJτ_le : 2 * (J : ℝ) * τ ≤ (#A' : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hA'_pos.le ?_
    rw [mul_pow, mul_pow, hτ_cube]; nlinarith [mul_le_mul_of_nonneg_right hbig hA'_pos.le]
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : (#A' : ℝ) / 2 ≤ (#A' : ℝ) - (J : ℝ) * τ)
    h2KA]

/-- Iterated Cauchy–Schwarz additive energy lower bound for `A' ⊆ rebalancedBalogWooleySet M J`. -/
theorem addEnergy_ge_div_of_subset_rebalancedBalogWooleySet {M J : ℕ} {A' : Finset ℝ}
    (hA' : A' ⊆ rebalancedBalogWooleySet M J) :
    (#A' : ℝ) ^ 4 ≤ 2 * (M : ℝ) * (J : ℝ) ^ 3 * (E[A'] : ℝ) := by
  let f : ℕ → ℝ := fun j ↦ (#(A' ∩ rebalancedBalogWooleySlice M j) : ℝ)
  have hsum : (#A' : ℝ) = ∑ j ∈ Finset.Icc 1 J, f j := by
    dsimp only [f]; exact_mod_cast card_eq_sum_card_inter_rebalancedSlice hA'
  have hcs1 : (#A' : ℝ) ^ 2 ≤ (J : ℝ) * ∑ j ∈ Finset.Icc 1 J, (f j) ^ 2 := by
    rw [hsum]; simpa using sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 J) (f := f)
  have hcs2 : (∑ j ∈ Finset.Icc 1 J, (f j) ^ 2) ^ 2 ≤
      (J : ℝ) * ∑ j ∈ Finset.Icc 1 J, (f j) ^ 4 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 J) (f := fun j ↦ (f j) ^ 2)
    simp only [Nat.card_Icc, add_tsub_cancel_right] at h
    exact h.trans_eq (by congr 1; exact sum_congr rfl fun _ _ ↦ by ring)
  have hsum4 : ∑ j ∈ Finset.Icc 1 J, (f j) ^ 4 ≤ 2 * (M : ℝ) * (E[A'] : ℝ) := by
    refine (sum_le_sum fun j _ ↦ rebalancedSlice_card_pow_four_le A' j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (by exact_mod_cast sum_addEnergy_inter_rebalancedSlice_le M J A') (by positivity)
  calc
    (#A' : ℝ) ^ 4 = ((#A' : ℝ) ^ 2) ^ 2 := by ring
    _ ≤ (J : ℝ) ^ 2 * ((J : ℝ) * ∑ j ∈ Finset.Icc 1 J, (f j) ^ 4) :=
        (pow_le_pow_left₀ (sq_nonneg _) hcs1 2).trans
          ((mul_pow _ _ 2).trans_le (mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)))
    _ ≤ 2 * (M : ℝ) * (J : ℝ) ^ 3 * (E[A'] : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hsum4 (pow_nonneg (Nat.cast_nonneg J) 3)
        linarith [show (J : ℝ) ^ 2 * ((J : ℝ) * ∑ j ∈ Finset.Icc 1 J, (f j) ^ 4) =
          (J : ℝ) ^ 3 * ∑ j ∈ Finset.Icc 1 J, (f j) ^ 4 by ring,
          show (J : ℝ) ^ 3 * (2 * (M : ℝ) * (E[A'] : ℝ)) =
            2 * (M : ℝ) * (J : ℝ) ^ 3 * (E[A'] : ℝ) by ring]

/-! ### 2. Logarithmic Low-Energy Improvement and Sharp `κ < 2 / 3` Boundary -/

/-- Rebalanced slice length `M(N) = ⌊N^2 * (log N)^(1 / 200)⌋₊`. -/
noncomputable def rebalancedLength (N : ℕ) : ℕ :=
  ⌊(N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)⌋₊

/-- Definitional unfolding of `rebalancedLength`. -/
theorem rebalancedLength_def (N : ℕ) :
    rebalancedLength N = ⌊(N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)⌋₊ := by rfl

private lemma rebalancedLength_bounds {N : ℕ} (hN : 3 ≤ N) :
    1 < Real.log N ∧ N ^ 2 ≤ rebalancedLength N ∧ 2 ≤ rebalancedLength N ∧
      (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) ≤ (rebalancedLength N : ℝ) ∧
      (rebalancedLength N : ℝ) ≤ (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) ∧
      Real.log (#(rebalancedBalogWooleySet (rebalancedLength N) N) : ℝ) ≤ 4 * Real.log N := by
  have hlogN_gt1 : 1 < Real.log N := by
    have hexp1 : Real.exp 1 < (N : ℝ) :=
      lt_of_lt_of_le Real.exp_one_lt_d9
        (by linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN])
    simpa using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hrpow_ge1 : 1 ≤ (Real.log N) ^ ((1 : ℝ) / 200) :=
    Real.one_le_rpow hlogN_gt1.le (by norm_num)
  have hN2_le_real : ((N ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) := by
    rw [Nat.cast_pow]; nlinarith [show (0 : ℝ) ≤ (N : ℝ) ^ 2 by positivity]
  have hM_ge_N2 : N ^ 2 ≤ rebalancedLength N := by
    rw [rebalancedLength_def]; exact Nat.le_floor hN2_le_real
  have hM_ge2 : 2 ≤ rebalancedLength N := le_trans (by nlinarith : 2 ≤ N ^ 2) hM_ge_N2
  have hM_ub : (rebalancedLength N : ℝ) ≤ (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) := by
    rw [rebalancedLength_def]; exact Nat.floor_le (by positivity)
  have hM_lb : (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) ≤
      (rebalancedLength N : ℝ) := by
    rw [rebalancedLength_def]
    have hfl : (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) - 1 ≤
        (⌊(N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)⌋₊ : ℝ) :=
      (Nat.sub_one_lt_floor _).le
    have hge9 : (9 : ℝ) ≤ (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200) := by
      have : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      nlinarith
    linarith
  have hlogA_le : Real.log (#(rebalancedBalogWooleySet (rebalancedLength N) N) : ℝ) ≤
      4 * Real.log N := by
    rw [card_rebalancedBalogWooleySet, Nat.cast_mul]
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog_le_N : (Real.log N) ^ ((1 : ℝ) / 200) ≤ (N : ℝ) := by
      calc
        (Real.log N) ^ ((1 : ℝ) / 200) ≤ Real.log N := by
          nth_rw 2 [← Real.rpow_one (Real.log N)]
          exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by norm_num)
        _ ≤ (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hN_pos]
    have hcard_le : (rebalancedLength N : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc
        (rebalancedLength N : ℝ) * (N : ℝ)
          ≤ ((N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hM_ub hN_pos.le
        _ ≤ ((N : ℝ) ^ 2 * (N : ℝ)) * (N : ℝ) := by gcongr
        _ = (N : ℝ) ^ 4 := by ring
    have hM_pos : (0 : ℝ) < rebalancedLength N := by
      exact_mod_cast (show 0 < rebalancedLength N by omega)
    exact (Real.log_le_log (by positivity) hcard_le).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  exact ⟨hlogN_gt1, hM_ge_N2, hM_ge2, hM_lb, hM_ub, hlogA_le⟩

/-- Explicit rebalanced Balog–Wooley upper bound for thresholded low-energy subsets: for every
`K > 0`, there exists `C > 0` such that `A_N = rebalancedBalogWooleySet (rebalancedLength N) N`
satisfies `max (t_{+, K}(A_N), t_{*, K}(A_N)) ≤ C * |A_N|^{5/6} / (log |A_N|)^{1/600}` for all
`N ≥ 3`. -/
theorem exists_max_lowEnergyCardWith_rebalancedBalogWooleySet_le {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 3 ≤ N →
      max ((rebalancedBalogWooleySet (rebalancedLength N) N).maxLowAddEnergyCardWith K : ℝ)
          ((rebalancedBalogWooleySet (rebalancedLength N) N).maxLowMulEnergyCardWith K : ℝ) ≤
        C * (#(rebalancedBalogWooleySet (rebalancedLength N) N) : ℝ) ^ ((5 : ℝ) / 6) /
          (Real.log (#(rebalancedBalogWooleySet (rebalancedLength N) N) : ℝ)) ^
            ((1 : ℝ) / 600) := by
  obtain ⟨C₀, hC₀_pos, hIcc⟩ := exists_card_mul_self_Icc_le_div_log_rpow
  set C_sq : ℝ := max (64 * K) (8 * C₀ * K)
  set C : ℝ := Real.sqrt C_sq * (4 : ℝ) ^ ((1 : ℝ) / 600)
  refine ⟨C, by positivity, fun N hN3 ↦ ?_⟩
  obtain ⟨hlogN_gt1, _, hM_ge2, hM_lb, hM_ub, hlogA_le⟩ := rebalancedLength_bounds hN3
  set M := rebalancedLength N
  set A := rebalancedBalogWooleySet M N
  have hM1 : 1 ≤ M := by omega
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM1
  have hA_card : #A = M * N := card_rebalancedBalogWooleySet M N
  have hA_ge2 : 2 ≤ #A := by rw [hA_card]; nlinarith
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by exact_mod_cast (show 0 < #A by omega)
  have hAne : A.Nonempty := card_pos.mp (by omega)
  have hlogA_pos : 0 < Real.log (#A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < #A by omega))
  have hlogN_pos : 0 < Real.log N := by linarith
  by_cases hK1 : K ≤ 1
  · rw [Finset.maxLowAddEnergyCardWith_eq_zero_of_le_one hK1,
      Finset.maxLowMulEnergyCardWith_eq_zero_of_le_one hK1, max_self, Nat.cast_zero]
    positivity
  · push Not at hK1
    have hlog_den : (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 600) ≤
        (4 : ℝ) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 600) := by
      rw [← Real.mul_rpow (by norm_num) hlogN_pos.le]
      exact Real.rpow_le_rpow hlogA_pos.le hlogA_le (by norm_num)
    suffices hsq_both :
        ((A.maxLowAddEnergyCardWith K : ℝ) ^ 2 ≤
            C_sq * (#A : ℝ) ^ ((5 : ℝ) / 3) / (Real.log N) ^ ((1 : ℝ) / 300)) ∧
          ((A.maxLowMulEnergyCardWith K : ℝ) ^ 2 ≤
            C_sq * (#A : ℝ) ^ ((5 : ℝ) / 3) / (Real.log N) ^ ((1 : ℝ) / 300)) by
      have htarget_rhs : Real.sqrt (C_sq * (#A : ℝ) ^ ((5 : ℝ) / 3) /
          (Real.log N) ^ ((1 : ℝ) / 300)) ≤
          C * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 600) := by
        have hsqrt_eq : Real.sqrt (C_sq * (#A : ℝ) ^ ((5 : ℝ) / 3) /
            (Real.log N) ^ ((1 : ℝ) / 300)) =
            Real.sqrt C_sq * (#A : ℝ) ^ ((5 : ℝ) / 6) /
              (Real.log N) ^ ((1 : ℝ) / 600) := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
          have h1 : Real.sqrt ((#A : ℝ) ^ ((5 : ℝ) / 3)) = (#A : ℝ) ^ ((5 : ℝ) / 6) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hA_pos.le]; congr 1; norm_num
          have h2 : Real.sqrt ((Real.log N) ^ ((1 : ℝ) / 300)) =
              (Real.log N) ^ ((1 : ℝ) / 600) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlogN_pos.le]; congr 1; norm_num
          rw [h1, h2, mul_div_assoc]
        rw [hsqrt_eq]
        calc
          Real.sqrt C_sq * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log N) ^ ((1 : ℝ) / 600)
            = C * (#A : ℝ) ^ ((5 : ℝ) / 6) /
                ((4 : ℝ) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 600)) := by
              dsimp only [C]
              have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 600) := by positivity
              field_simp
          _ ≤ C * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (#A : ℝ)) ^ ((1 : ℝ) / 600) :=
              div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hlogA_pos _) hlog_den
      refine max_le ?_ ?_
      · exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq_both.1).trans htarget_rhs)
      · exact (Real.sqrt_sq (Nat.cast_nonneg _)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq_both.2).trans htarget_rhs)
    have hA_rpow : (#A : ℝ) ^ ((5 : ℝ) / 3) =
        (M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3) := by
      rw [hA_card, Nat.cast_mul, Real.mul_rpow hM_pos.le hN_pos.le]
    refine ⟨?_, ?_⟩
    · obtain ⟨B, hBA, hEB, hBc⟩ := Finset.exists_subset_addEnergy_lt_card_eq_of_one_lt hK1 hAne
      rw [← hBc]
      have hB_sq : (#B : ℝ) ^ 2 ≤ 32 * K * (M : ℝ) * (N : ℝ) ^ 3 := by
        by_contra hgt; push Not at hgt
        linarith [addEnergy_ge_mul_sq_of_subset_rebalancedBalogWooleySet hBA hM1 hK hgt.le]
      have hratio : (M : ℝ) * (N : ℝ) ^ 3 * (Real.log N) ^ ((1 : ℝ) / 300) ≤
          2 * ((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) := by
        have hM_23 : (1 / 2 : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300) ≤
            (M : ℝ) ^ ((2 : ℝ) / 3) := by
          have h1 := Real.rpow_le_rpow (by positivity) hM_lb (by norm_num : (0 : ℝ) ≤ 2 / 3)
          have h2 : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) := by
            have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by positivity)
              (by norm_num) (show (2 : ℝ) / 3 ≤ 1 by norm_num)
            rwa [Real.rpow_one] at this
          have h3 : ((1 / 2 : ℝ) * (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)) ^
              ((2 : ℝ) / 3) =
              (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((4 : ℝ) / 3) *
                (Real.log N) ^ ((1 : ℝ) / 300) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le,
              ← Real.rpow_mul hlogN_pos.le]
            congr 2 <;> norm_num
          rw [h3] at h1
          have hfac : 0 ≤ (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300) := by
            positivity
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hM_23
          (by positivity : 0 ≤ 2 * (M : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 3))
        have hM_comb : (M : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 3) = (M : ℝ) ^ ((5 : ℝ) / 3) := by
          nth_rw 1 [← Real.rpow_one (M : ℝ)]
          rw [← Real.rpow_add hM_pos]; congr 1; norm_num
        have hN_comb : (N : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((4 : ℝ) / 3) = (N : ℝ) ^ 3 := by
          rw [← Real.rpow_add hN_pos, show (5 : ℝ) / 3 + 4 / 3 = (3 : ℕ) by norm_num,
            Real.rpow_natCast]
        calc
          (M : ℝ) * (N : ℝ) ^ 3 * (Real.log N) ^ ((1 : ℝ) / 300)
            = 2 * (M : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 3) *
                ((1 / 2 : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
              rw [← hN_comb]; ring
          _ ≤ 2 * (M : ℝ) * (N : ℝ) ^ ((5 : ℝ) / 3) * (M : ℝ) ^ ((2 : ℝ) / 3) := hmul
          _ = 2 * ((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) := by
              rw [← hM_comb]; ring
      rw [le_div_iff₀ (by positivity), hA_rpow]
      calc
        (#B : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 300)
          ≤ 32 * K * ((M : ℝ) * (N : ℝ) ^ 3 * (Real.log N) ^ ((1 : ℝ) / 300)) := by
            nlinarith [show 0 ≤ (Real.log N) ^ ((1 : ℝ) / 300) by positivity]
        _ ≤ 64 * K * ((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) := by nlinarith
        _ ≤ C_sq * ((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · obtain ⟨B, hBA, hEB, hBc⟩ := Finset.exists_subset_mulEnergy_lt_card_eq_of_one_lt hK1 hAne
      rw [← hBc]
      by_cases hB0 : #B = 0
      · rw [hB0, Nat.cast_zero, zero_pow (by norm_num)]; positivity
      have hB_pos : (0 : ℝ) < (#B : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hB0
      have hcs_nat : #B ^ 4 ≤ Eₘ[B] * #(A * A) := by
        calc
          #B ^ 4 = #B ^ 2 * #B ^ 2 := by ring
          _ ≤ #(B * B) * Eₘ[B] := le_card_mul_mul_mulEnergy B B
          _ ≤ #(A * A) * Eₘ[B] := Nat.mul_le_mul_right _ (card_le_card (mul_subset_mul hBA hBA))
          _ = Eₘ[B] * #(A * A) := mul_comm _ _
      have hAA_le : (#(A * A) : ℝ) ≤
          8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
        have h1 : (#(A * A) : ℝ) ≤
            (#(Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M)) : ℝ) * (2 * (N : ℝ)) := by
          exact_mod_cast card_mul_self_rebalancedBalogWooleySet_le_mul_Icc M N
        have hM_ge_N2 := (rebalancedLength_bounds hN3).2.1
        have hlog_le : Real.log N ≤ Real.log ((2 * M : ℕ) : ℝ) :=
          Real.log_le_log hN_pos (by exact_mod_cast (show N ≤ 2 * M by nlinarith))
        have hrpow : (Real.log N) ^ ((1 : ℝ) / 100) ≤
            (Real.log ((2 * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) :=
          Real.rpow_le_rpow hlogN_pos.le hlog_le (by norm_num)
        calc
          (#(A * A) : ℝ)
            ≤ (C₀ * ((2 * M : ℕ) : ℝ) ^ 2 /
                (Real.log ((2 * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) :=
              h1.trans (mul_le_mul_of_nonneg_right (hIcc (2 * M) (by omega)) (by positivity))
          _ ≤ (C₀ * ((2 * M : ℕ) : ℝ) ^ 2 /
                (Real.log N) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos hlogN_pos _) hrpow) (by positivity)
          _ = 8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
              push_cast; ring
      have hB_sq : (#B : ℝ) ^ 2 ≤
          8 * C₀ * K * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
        have h4 : (#B : ℝ) ^ 4 ≤
            (K * (#B : ℝ) ^ 2) *
              (8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) :=
          (by exact_mod_cast hcs_nat : (#B : ℝ) ^ 4 ≤ (Eₘ[B] : ℝ) * (#(A * A) : ℝ)).trans
            (mul_le_mul hEB.le hAA_le (Nat.cast_nonneg _) (by positivity))
        have hsq_pos : 0 < (#B : ℝ) ^ 2 := sq_pos_of_pos hB_pos
        refine le_of_mul_le_mul_right ?_ hsq_pos
        calc
          (#B : ℝ) ^ 2 * (#B : ℝ) ^ 2 = (#B : ℝ) ^ 4 := by ring
          _ ≤ (K * (#B : ℝ) ^ 2) *
                (8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) := h4
          _ = (8 * C₀ * K * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) *
                (#B : ℝ) ^ 2 := by ring
      have hM_13 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤
          (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 600) := by
        have h1 := Real.rpow_le_rpow hM_pos.le hM_ub (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hlogN_pos.le,
          show (2 : ℕ) * ((1 : ℝ) / 3) = 2 / 3 by norm_num,
          show ((1 : ℝ) / 200) * ((1 : ℝ) / 3) = 1 / 600 by norm_num] at h1
      have hmul_side : (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) ≤
          ((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) /
            (Real.log N) ^ ((1 : ℝ) / 300) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hM_split : (M : ℝ) ^ 2 = (M : ℝ) ^ ((5 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_add hM_pos, show (5 : ℝ) / 3 + 1 / 3 = (2 : ℕ) by norm_num,
            Real.rpow_natCast]
        have hN_split : (N : ℝ) ^ ((5 : ℝ) / 3) =
            (N : ℝ) * (N : ℝ) ^ ((2 : ℝ) / 3) := by
          nth_rw 2 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]; congr 1; norm_num
        have hlog_le : (Real.log N) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 300) ≤
            (Real.log N) ^ ((1 : ℝ) / 100) := by
          rw [← Real.rpow_add hlogN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by norm_num)
        calc
          (M : ℝ) ^ 2 * (N : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300)
            = (M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) *
                ((M : ℝ) ^ ((1 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
              rw [hM_split]; ring
          _ ≤ (M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) *
                ((N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 600) *
                  (Real.log N) ^ ((1 : ℝ) / 300)) := by gcongr
          _ = (M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3) *
                ((Real.log N) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
              rw [hN_split]; ring
          _ ≤ (M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3) *
                (Real.log N) ^ ((1 : ℝ) / 100) := by gcongr
      calc
        (#B : ℝ) ^ 2
          ≤ 8 * C₀ * K * ((M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) := by
            linarith [show 8 * C₀ * K * (M : ℝ) ^ 2 * (N : ℝ) /
              (Real.log N) ^ ((1 : ℝ) / 100) =
              8 * C₀ * K * ((M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) by ring]
        _ ≤ 8 * C₀ * K * (((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) /
              (Real.log N) ^ ((1 : ℝ) / 300)) :=
            mul_le_mul_of_nonneg_left hmul_side (by positivity)
        _ ≤ C_sq * (((M : ℝ) ^ ((5 : ℝ) / 3) * (N : ℝ) ^ ((5 : ℝ) / 3)) /
              (Real.log N) ^ ((1 : ℝ) / 300)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = C_sq * (#A : ℝ) ^ ((5 : ℝ) / 3) / (Real.log N) ^ ((1 : ℝ) / 300) := by
            rw [hA_rpow]; ring

/-- Arbitrarily large finite sets `A ⊆ ℝ` achieving the logarithmic improvement
`max (t_{+, K}(A), t_{*, K}(A)) ≤ C * |A|^{5/6} / (log |A|)^c` for every threshold `K > 0`. -/
theorem exists_const_forall_exists_finset_max_lowEnergyCardWith_le_div_log_rpow
    {K : ℝ} (hK : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M₀ : ℕ, ∃ A : Finset ℝ, M₀ ≤ #A ∧ 2 ≤ #A ∧
      max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) ≤
        C * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (#A : ℝ)) ^ c := by
  obtain ⟨C, hC_pos, hbound⟩ := exists_max_lowEnergyCardWith_rebalancedBalogWooleySet_le hK
  refine ⟨(1 : ℝ) / 600, C, by norm_num, hC_pos, fun M₀ ↦ ?_⟩
  set N : ℕ := max M₀ 3
  have hN3 : 3 ≤ N := le_max_right M₀ 3
  obtain ⟨_, hM_ge_N2, _, _, _, _⟩ := rebalancedLength_bounds hN3
  set A := rebalancedBalogWooleySet (rebalancedLength N) N
  have hcard : N ^ 3 ≤ #A := by
    rw [card_rebalancedBalogWooleySet]
    calc
      N ^ 3 = N ^ 2 * N := by ring
      _ ≤ rebalancedLength N * N := Nat.mul_le_mul_right N hM_ge_N2
  have hM₀_le : M₀ ≤ #A :=
    (le_max_left M₀ 3).trans ((Nat.le_self_pow (by decide : 3 ≠ 0) N).trans hcard)
  have h2_le : 2 ≤ #A := (by nlinarith : 2 ≤ N ^ 3).trans hcard
  exact ⟨A, hM₀_le, h2_le, hbound N hN3⟩

/-- Arbitrarily large finite sets `A ⊆ ℝ` achieving the logarithmic improvement
`max (t_+(A), t_*(A)) ≤ C * |A|^{5/6} / (log |A|)^c` at threshold `K = 2`. -/
theorem exists_const_forall_exists_finset_max_lowEnergyCard_le_div_log_rpow :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ M₀ : ℕ, ∃ A : Finset ℝ, M₀ ≤ #A ∧ 2 ≤ #A ∧
      max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) ≤
        C * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (#A : ℝ)) ^ c := by
  obtain ⟨c, C, hc, hC, hex⟩ :=
    exists_const_forall_exists_finset_max_lowEnergyCardWith_le_div_log_rpow
      (K := 2) (by norm_num)
  refine ⟨c, C, hc, hC, fun M₀ ↦ ?_⟩
  obtain ⟨A, hM₀, h2, hle⟩ := hex M₀
  rw [Finset.maxLowAddEnergyCardWith_two, Finset.maxLowMulEnergyCardWith_two] at hle
  exact ⟨A, hM₀, h2, hle⟩

/-- Endpoint strengthening of the Question 3.3 negation at any threshold `K > 0`: no universal
lower bound `max (t_{+, K}(A), t_{*, K}(A)) ≫ |A|^κ` can hold for any `κ ≥ 5 / 6` (including
`κ = 5 / 6`). -/
theorem not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_le {K κ : ℝ}
    (hK : 0 < K) (hκ : (5 : ℝ) / 6 ≤ κ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ κ ≤
        max (A.maxLowAddEnergyCardWith K : ℝ) (A.maxLowMulEnergyCardWith K : ℝ) := by
  rintro ⟨c₁, hc₁, hlb⟩
  obtain ⟨c₀, C, hc₀, hC, hex⟩ :=
    exists_const_forall_exists_finset_max_lowEnergyCardWith_le_div_log_rpow hK
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (Real.exp ((C / c₁) ^ (1 / c₀)))
  obtain ⟨A, hMA, h2A, hub⟩ := hex M₀
  have hA_ge1 : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (show 1 ≤ #A by omega)
  have hA_pos : (0 : ℝ) < (#A : ℝ) := by linarith
  have hlogA_pos : 0 < Real.log (#A : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < #A by omega))
  have h56_le : c₁ * (#A : ℝ) ^ ((5 : ℝ) / 6) ≤ C * (#A : ℝ) ^ ((5 : ℝ) / 6) /
      (Real.log (#A : ℝ)) ^ c₀ :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hA_ge1 hκ) hc₁.le).trans
      ((hlb A).trans hub)
  have hlog_gt : (C / c₁) ^ (1 / c₀) < Real.log (#A : ℝ) := by
    have h1 : Real.exp ((C / c₁) ^ (1 / c₀)) < (#A : ℝ) :=
      lt_of_lt_of_le hM₀ (by exact_mod_cast hMA)
    simpa using Real.log_lt_log (Real.exp_pos _) h1
  have hrpow_gt : C / c₁ < (Real.log (#A : ℝ)) ^ c₀ := by
    have h1 := Real.rpow_lt_rpow (by positivity) hlog_gt hc₀
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hc₀.ne', Real.rpow_one] at h1
  have hdiv_lt : C / (Real.log (#A : ℝ)) ^ c₀ < c₁ := by
    rw [div_lt_iff₀ (Real.rpow_pos_of_pos hlogA_pos _)]
    exact (div_lt_iff₀' hc₁).mp hrpow_gt
  have hcontra : C * (#A : ℝ) ^ ((5 : ℝ) / 6) / (Real.log (#A : ℝ)) ^ c₀ <
      c₁ * (#A : ℝ) ^ ((5 : ℝ) / 6) := by
    rw [mul_div_right_comm]
    exact mul_lt_mul_of_pos_right hdiv_lt (Real.rpow_pos_of_pos hA_pos _)
  linarith

/-- Endpoint strengthening of the Question 3.3 negation at `K = 2`: no universal lower bound
`max (t_+(A), t_*(A)) ≫ |A|^κ` can hold for any `κ ≥ 5 / 6` (including `κ = 5 / 6`). -/
theorem not_exists_const_rpow_le_max_lowEnergyCard_of_five_sixths_le {κ : ℝ}
    (hκ : (5 : ℝ) / 6 ≤ κ) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℝ,
      c * (#A : ℝ) ^ κ ≤ max (A.maxLowAddEnergyCard : ℝ) (A.maxLowMulEnergyCard : ℝ) := by
  rintro ⟨c, hc, hlb⟩
  refine not_exists_const_rpow_le_max_lowEnergyCardWith_of_five_sixths_le
    (K := 2) (by norm_num) hκ ⟨c, hc, fun A ↦ ?_⟩
  rw [Finset.maxLowAddEnergyCardWith_two, Finset.maxLowMulEnergyCardWith_two]
  exact hlb A

/-- Sharp boundary refutation at `β = 7 / 3`: `Real.LowEnergySubsetBound (7 / 3)` is false, so an
exponent of `7 / 3` without subpolynomial loss is unattainable. -/
theorem not_lowEnergySubsetBound_seven_thirds : ¬ Real.LowEnergySubsetBound ((7 : ℝ) / 3) := by
  intro hLE
  rw [Real.lowEnergySubsetBound_iff] at hLE
  obtain ⟨C, hC_pos, hsub⟩ := hLE
  obtain ⟨C₀, hC₀_pos, hIcc⟩ := exists_card_mul_self_Icc_le_div_log_rpow
  set K_const : ℝ := max (64 * C) (128 * C₀ * C)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (K_const ^ (300 : ℝ)))
  set N : ℕ := max N₀ 3
  have hN3 : 3 ≤ N := le_max_right N₀ 3
  obtain ⟨hlogN_gt1, _, _, hM_lb, hM_ub, _⟩ := rebalancedLength_bounds hN3
  set M := rebalancedLength N
  set A := rebalancedBalogWooleySet M N
  obtain ⟨A', hA'sub, hcard, hmin⟩ := hsub A
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hM_pos : (0 : ℝ) < M := by
    have hM2 := (rebalancedLength_bounds hN3).2.2.1
    exact_mod_cast (show 0 < M by omega)
  have hlogN_pos : 0 < Real.log N := by linarith
  have hA_card : (#A : ℝ) = (M : ℝ) * (N : ℝ) := by
    rw [card_rebalancedBalogWooleySet, Nat.cast_mul]
  have hA'4 : ((M : ℝ) * (N : ℝ)) ^ 4 / 16 ≤ (#A' : ℝ) ^ 4 := by
    rw [← hA_card]
    exact (pow_le_pow_left₀ (by positivity) hcard 4).trans_eq' (by ring)
  have hA73 : (#A : ℝ) ^ ((7 : ℝ) / 3) =
      (M : ℝ) ^ ((7 : ℝ) / 3) * (N : ℝ) ^ ((7 : ℝ) / 3) := by
    rw [hA_card, Real.mul_rpow hM_pos.le hN_pos.le]
  have hEA'_lb : (1 / 64 : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300) ≤
      (E[A'] : ℝ) := by
    have h1 := addEnergy_ge_div_of_subset_rebalancedBalogWooleySet hA'sub
    have hE1 : (1 / 32 : ℝ) * (M : ℝ) ^ 3 * (N : ℝ) ≤ (E[A'] : ℝ) := by
      have hpos_MN : 0 < 2 * (M : ℝ) * (N : ℝ) ^ 3 := by positivity
      refine le_of_mul_le_mul_left ?_ hpos_MN
      calc
        (2 * (M : ℝ) * (N : ℝ) ^ 3) * ((1 / 32 : ℝ) * (M : ℝ) ^ 3 * (N : ℝ))
          = ((M : ℝ) * (N : ℝ)) ^ 4 / 16 := by ring
        _ ≤ (#A' : ℝ) ^ 4 := hA'4
        _ ≤ (2 * (M : ℝ) * (N : ℝ) ^ 3) * (E[A'] : ℝ) := h1
    have hM_23 : (1 / 2 : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300) ≤
        (M : ℝ) ^ ((2 : ℝ) / 3) := by
      have hp := Real.rpow_le_rpow (by positivity) hM_lb (by norm_num : (0 : ℝ) ≤ 2 / 3)
      have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) := by
        have := Real.rpow_le_rpow_of_exponent_ge (x := (1 / 2 : ℝ)) (by positivity)
          (by norm_num) (show (2 : ℝ) / 3 ≤ 1 by norm_num)
        rwa [Real.rpow_one] at this
      have hrew : ((1 / 2 : ℝ) * (N : ℝ) ^ 2 * (Real.log N) ^ ((1 : ℝ) / 200)) ^ ((2 : ℝ) / 3) =
          (1 / 2 : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((4 : ℝ) / 3) *
            (Real.log N) ^ ((1 : ℝ) / 300) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hlogN_pos.le]
        congr 2 <;> norm_num
      rw [hrew] at hp
      have hfac : 0 ≤ (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300) := by positivity
      nlinarith
    have hM_split : (M : ℝ) ^ 3 = (M : ℝ) ^ ((7 : ℝ) / 3) * (M : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hM_pos, show (7 : ℝ) / 3 + 2 / 3 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hN_split : (N : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) = (N : ℝ) ^ ((7 : ℝ) / 3) := by
      nth_rw 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc
      (1 / 64 : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)
        = (1 / 32 : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3) * (N : ℝ) *
            ((1 / 2 : ℝ) * (N : ℝ) ^ ((4 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
          rw [hA73, ← hN_split]; ring
      _ ≤ (1 / 32 : ℝ) * (M : ℝ) ^ ((7 : ℝ) / 3) * (N : ℝ) * (M : ℝ) ^ ((2 : ℝ) / 3) := by
          gcongr
      _ = (1 / 32 : ℝ) * (M : ℝ) ^ 3 * (N : ℝ) := by rw [hM_split]; ring
      _ ≤ (E[A'] : ℝ) := hE1
  have hEmA'_lb : (1 / (128 * C₀) : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) *
      (Real.log N) ^ ((1 : ℝ) / 300) ≤ (Eₘ[A'] : ℝ) := by
    have hcs_nat : #A' ^ 4 ≤ #(A * A) * Eₘ[A'] := by
      calc
        #A' ^ 4 = #A' ^ 2 * #A' ^ 2 := by ring
        _ ≤ #(A' * A') * Eₘ[A'] := le_card_mul_mul_mulEnergy A' A'
        _ ≤ #(A * A) * Eₘ[A'] :=
          Nat.mul_le_mul_right _ (card_le_card (mul_subset_mul hA'sub hA'sub))
    have hAA_le : (#(A * A) : ℝ) ≤
        8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
      have h1 : (#(A * A) : ℝ) ≤
          (#(Finset.Icc 1 (2 * M) * Finset.Icc 1 (2 * M)) : ℝ) * (2 * (N : ℝ)) := by
        exact_mod_cast card_mul_self_rebalancedBalogWooleySet_le_mul_Icc M N
      have hlog_le : Real.log N ≤ Real.log ((2 * M : ℕ) : ℝ) := by
        have hM_ge_N2 := (rebalancedLength_bounds hN3).2.1
        exact Real.log_le_log hN_pos (by exact_mod_cast (show N ≤ 2 * M by nlinarith))
      have hrpow : (Real.log N) ^ ((1 : ℝ) / 100) ≤
          (Real.log ((2 * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) :=
        Real.rpow_le_rpow hlogN_pos.le hlog_le (by norm_num)
      have hM_ge2 := (rebalancedLength_bounds hN3).2.2.1
      calc
        (#(A * A) : ℝ)
          ≤ (C₀ * ((2 * M : ℕ) : ℝ) ^ 2 /
              (Real.log ((2 * M : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) :=
            h1.trans (mul_le_mul_of_nonneg_right (hIcc (2 * M) (by omega)) (by positivity))
        _ ≤ (C₀ * ((2 * M : ℕ) : ℝ) ^ 2 /
              (Real.log N) ^ ((1 : ℝ) / 100)) * (2 * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity)
              (Real.rpow_pos_of_pos hlogN_pos _) hrpow) (by positivity)
        _ = 8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
            push_cast; ring
    have hE2 : (1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 *
        (Real.log N) ^ ((1 : ℝ) / 100) ≤ (Eₘ[A'] : ℝ) := by
      have hfac_pos : 0 < 8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100) := by
        positivity
      refine le_of_mul_le_mul_left ?_ hfac_pos
      calc
        (8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) *
            ((1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 *
              (Real.log N) ^ ((1 : ℝ) / 100))
          = ((M : ℝ) * (N : ℝ)) ^ 4 / 16 := by
            have hrp_ne : (Real.log N) ^ ((1 : ℝ) / 100) ≠ 0 := by positivity
            have hc0_ne : C₀ ≠ 0 := hC₀_pos.ne'
            field_simp; ring
        _ ≤ (#A' : ℝ) ^ 4 := hA'4
        _ ≤ (#(A * A) : ℝ) * (Eₘ[A'] : ℝ) := by exact_mod_cast hcs_nat
        _ ≤ (8 * C₀ * (M : ℝ) ^ 2 * (N : ℝ) / (Real.log N) ^ ((1 : ℝ) / 100)) * (Eₘ[A'] : ℝ) :=
          mul_le_mul_of_nonneg_right hAA_le (Nat.cast_nonneg _)
    have hM_13 : (M : ℝ) ^ ((1 : ℝ) / 3) ≤
        (N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 600) := by
      have h1 := Real.rpow_le_rpow hM_pos.le hM_ub (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hlogN_pos.le,
        show (2 : ℕ) * ((1 : ℝ) / 3) = 2 / 3 by norm_num,
        show ((1 : ℝ) / 200) * ((1 : ℝ) / 3) = 1 / 600 by norm_num] at h1
    have hM_split : (M : ℝ) ^ ((7 : ℝ) / 3) = (M : ℝ) ^ 2 * (M : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hM_pos]; congr 1; norm_num
    have hN_split : (N : ℝ) ^ ((7 : ℝ) / 3) * (N : ℝ) ^ ((2 : ℝ) / 3) = (N : ℝ) ^ 3 := by
      rw [← Real.rpow_add hN_pos, show (7 : ℝ) / 3 + 2 / 3 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    have hlog_le : (Real.log N) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 300) ≤
        (Real.log N) ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_add hlogN_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogN_gt1.le (by norm_num)
    calc
      (1 / (128 * C₀) : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)
        = (1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 3) *
            ((M : ℝ) ^ ((1 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
          rw [hA73, hM_split]; ring
      _ ≤ (1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ ((7 : ℝ) / 3) *
            ((N : ℝ) ^ ((2 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 600) *
              (Real.log N) ^ ((1 : ℝ) / 300)) := by gcongr
      _ = (1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 *
            ((Real.log N) ^ ((1 : ℝ) / 600) * (Real.log N) ^ ((1 : ℝ) / 300)) := by
          rw [← hN_split]; ring
      _ ≤ (1 / (128 * C₀) : ℝ) * (M : ℝ) ^ 2 * (N : ℝ) ^ 3 *
            (Real.log N) ^ ((1 : ℝ) / 100) := by gcongr
      _ ≤ (Eₘ[A'] : ℝ) := hE2
  have hlogN_gt_K : K_const < (Real.log N) ^ ((1 : ℝ) / 300) := by
    have h1 : Real.exp (K_const ^ (300 : ℝ)) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 3)
    have h2 : K_const ^ (300 : ℝ) < Real.log N := by
      simpa using Real.log_lt_log (Real.exp_pos _) h1
    have h3 := Real.rpow_lt_rpow (by positivity) h2 (by norm_num : (0 : ℝ) < 1 / 300)
    rwa [← Real.rpow_mul (by positivity), show (300 : ℝ) * (1 / 300) = 1 by norm_num,
      Real.rpow_one] at h3
  have hA73_pos : 0 < (#A : ℝ) ^ ((7 : ℝ) / 3) := by
    rw [hA73]; positivity
  rcases le_total (E[A'] : ℝ) (Eₘ[A'] : ℝ) with hle | hle
  · rw [min_eq_left hle] at hmin
    have hle1 : (1 / 64 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300) ≤ C := by
      refine le_of_mul_le_mul_right ?_ hA73_pos
      exact (by ring : ((1 / 64 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300)) * (#A : ℝ) ^ ((7 : ℝ) / 3) =
        (1 / 64 : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) * (Real.log N) ^ ((1 : ℝ) / 300)).trans_le
          (hEA'_lb.trans hmin)
    have hK_le : 64 * C ≤ K_const := le_max_left _ _
    linarith
  · rw [min_eq_right hle] at hmin
    have hle2 : (1 / (128 * C₀) : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300) ≤ C := by
      refine le_of_mul_le_mul_right ?_ hA73_pos
      exact (by ring : ((1 / (128 * C₀) : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300)) *
          (#A : ℝ) ^ ((7 : ℝ) / 3) =
        (1 / (128 * C₀) : ℝ) * (#A : ℝ) ^ ((7 : ℝ) / 3) *
          (Real.log N) ^ ((1 : ℝ) / 300)).trans_le (hEmA'_lb.trans hmin)
    have hK_le : 128 * C₀ * C ≤ K_const := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ 128 * C₀)
    have hsimp : (128 * C₀) * ((1 / (128 * C₀) : ℝ) * (Real.log N) ^ ((1 : ℝ) / 300)) =
        (Real.log N) ^ ((1 : ℝ) / 300) := by
      have hc0_ne : C₀ ≠ 0 := hC₀_pos.ne'
      field_simp
    linarith

/-- Sharp boundary obstruction: `Real.LowEnergySubsetBound β` fails for every `β ≤ 7 / 3`. -/
theorem not_lowEnergySubsetBound_of_le_seven_thirds {β : ℝ} (hβ : β ≤ (7 : ℝ) / 3) :
    ¬ Real.LowEnergySubsetBound β :=
  fun h ↦ not_lowEnergySubsetBound_seven_thirds (h.mono hβ)

/-- Sharp boundary refutation at `κ = 2 / 3`: `Real.BalogWooleyPartitionBound (2 / 3)` is false. -/
theorem not_balogWooleyPartitionBound_two_thirds :
    ¬ Real.BalogWooleyPartitionBound ((2 : ℝ) / 3) := by
  intro h
  have hLE := h.lowEnergySubsetBound
  rw [show (3 : ℝ) - 2 / 3 = 7 / 3 by norm_num] at hLE
  exact not_lowEnergySubsetBound_seven_thirds hLE

/-- Sharp boundary obstruction: `Real.BalogWooleyPartitionBound κ` fails for every `κ ≥ 2 / 3`. -/
theorem not_balogWooleyPartitionBound_of_two_thirds_le {κ : ℝ} (hκ : (2 : ℝ) / 3 ≤ κ) :
    ¬ Real.BalogWooleyPartitionBound κ :=
  fun h ↦ not_lowEnergySubsetBound_of_le_seven_thirds (by linarith) h.lowEnergySubsetBound

/-- Necessity of strict inequality `κ < 2 / 3` for any Balog–Wooley energy-partition bound
`max (E_+(B), E_*(C)) ≪ |A|^{3 - κ}`. -/
theorem lt_two_thirds_of_balogWooleyPartitionBound {κ : ℝ}
    (h : Real.BalogWooleyPartitionBound κ) : κ < (2 : ℝ) / 3 :=
  lt_of_not_ge fun hge ↦ not_balogWooleyPartitionBound_of_two_thirds_le hge h

end Papers.arxiv_2103_13066
