module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10425.Defs
public import Mathlib.Data.Set.Card

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# Symmetric Difference Sets, Cross Sums, and Shifted Sparse Arrays

This module formalizes the higher-order symmetric difference and cross-sum properties together
with the shifted nested and shifted co-prime array lemmas from `arXiv:2108.10425v1` (*On the
Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array Configuration* by Hanshen
Xiao, Beining Zhou, and Guoqiang Xiao).

## Main declarations

- `neg_mem_symDiffSet_iff`, `symDiffSet_mono`, `crossSum_signed_subset_symDiffSet`,
  `crossSum_signed_subset_injSymDiffSet`, `zero_notMem_injSymDiffSet_fourthOrder_example`:
  symmetry, monotonicity, signed subarray cross-sum inclusions, and replacement vs. distinct-index
  separation for $2q$-th symmetric difference sets.
- `shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂`,
  `shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁`,
  `shiftedNestedSubarray₁_add_shiftedNestedSubarray₂`, and `scaleReal` counterparts:
  exact consecutive lag intervals of shifted nested arrays.
- `shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift`,
  `shiftedCoprimeArray_sub_self_shift`, and `scaleReal` counterparts:
  shift invariance of difference sets of shifted co-prime arrays under $(k M_2, k M_1)$ offsets.
- `coprimeProdSubarray_add_counterexample`, `symCrossDiff_coprimeProdSubarray_ne_Icc`,
  `coprimeProdSubarray_interval_subset_symCrossDiff`, `coprime_rect_cover`,
  `coprime_rect_cover_of_even`: counterexamples to literal equality/cross-sum, the sharp
  symmetric cross-difference lag interval for centered co-prime product subarrays, and the
  general Bézout rectangle-covering lemmas used for fourth- and sixth-order shifted arrays.

## Source correspondence

- `Coprime.tex` (`arXiv:2108.10425v1`):
  - Sec. 4.2 (`Coprime.tex:465-476`): $2q$-th symmetric difference set, cross sum, and signed
    subarray combination inclusion.
  - Sec. 5.1 (`Coprime.tex:506-535`, Lemma 7 ``): consecutive difference
    and sum intervals of shifted nested arrays.
  - Sec. 5.2 (`Coprime.tex:552-580`, Lemma 9 ``): shift invariance of shifted
    co-prime array difference sets.
  - Sec. 5.3 (`Coprime.tex:592-611`, Lemma 10 ``, misprinted
    "Lemma 3" at `Coprime.tex:771`): consecutive lags of centered co-prime product subarrays and
    rectangle covering.
-/

public section

namespace Papers.arxiv_2108_10425

open scoped Pointwise

/-! ### Symmetric difference sets and cross sums -/

private theorem neg_mem_symDiffSet {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α}
    (hx : x ∈ symDiffSet q S) : -x ∈ symDiffSet q S := by
  rw [mem_symDiffSet_iff] at hx ⊢
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  exact ⟨b, a, hb, ha, neg_sub _ _⟩

/-- The $2q$-th symmetric difference set is closed under negation. -/
theorem neg_mem_symDiffSet_iff {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α} :
    -x ∈ symDiffSet q S ↔ x ∈ symDiffSet q S :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_symDiffSet h, neg_mem_symDiffSet⟩

/-- Negating the $2q$-th symmetric difference set leaves it invariant. -/
theorem neg_symDiffSet {α : Type*} [AddCommGroup α] (q : ℕ) (S : Set α) :
    -symDiffSet q S = symDiffSet q S := by
  ext x
  exact neg_mem_symDiffSet_iff

private theorem neg_mem_injSymDiffSet {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α}
    (hx : x ∈ injSymDiffSet q S) : -x ∈ injSymDiffSet q S := by
  rw [mem_injSymDiffSet_iff] at hx ⊢
  rcases hx with ⟨f, hfinj, hf, rfl⟩
  let swap : Fin (q + q) ≃ Fin (q + q) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin q) (Fin q)).trans finSumFinEquiv)
  refine ⟨f ∘ swap, hfinj.comp swap.injective, fun i ↦ hf _, ?_⟩
  have hcast : ∀ i : Fin q, swap (Fin.castAdd q i) = Fin.natAdd q i := by
    intro i
    simp [swap, -Fin.natAdd_eq_addNat]
  have hnat : ∀ i : Fin q, swap (Fin.natAdd q i) = Fin.castAdd q i := by
    intro i
    simp [swap, -Fin.natAdd_eq_addNat]
  simp only [Function.comp_apply, hcast, hnat]
  exact neg_sub _ _

/-- The injective $2q$-th symmetric difference set is closed under negation. -/
theorem neg_mem_injSymDiffSet_iff {α : Type*} [AddCommGroup α] {q : ℕ} {S : Set α} {x : α} :
    -x ∈ injSymDiffSet q S ↔ x ∈ injSymDiffSet q S :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_injSymDiffSet h, neg_mem_injSymDiffSet⟩

private theorem neg_mem_symCrossDiff {α : Type*} [AddCommGroup α] {S₁ S₂ : Set α} {x : α}
    (hx : x ∈ symCrossDiff S₁ S₂) : -x ∈ symCrossDiff S₁ S₂ := by
  rw [mem_symCrossDiff_iff] at hx ⊢
  rcases hx with ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, b, hb, rfl⟩
  · exact Or.inr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  · exact Or.inl ⟨b, hb, a, ha, (neg_sub a b).symm⟩

/-- The symmetric cross-difference `(S₁ - S₂) ∪ (S₂ - S₁)` is closed under negation. -/
theorem neg_mem_symCrossDiff_iff {α : Type*} [AddCommGroup α] {S₁ S₂ : Set α} {x : α} :
    -x ∈ symCrossDiff S₁ S₂ ↔ x ∈ symCrossDiff S₁ S₂ :=
  ⟨fun h ↦ neg_neg x ▸ neg_mem_symCrossDiff h, neg_mem_symCrossDiff⟩

/-- Monotonicity of the $2q$-th symmetric difference set in the base array. -/
theorem symDiffSet_mono {α : Type*} [AddCommGroup α] {q : ℕ} {S T : Set α} (hST : S ⊆ T) :
    symDiffSet q S ⊆ symDiffSet q T := by
  rintro x hx
  rw [mem_symDiffSet_iff] at hx ⊢
  rcases hx with ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, fun i ↦ hST (ha i), fun i ↦ hST (hb i), rfl⟩

/-- Monotonicity of the injective $2q$-th symmetric difference set in the base array. -/
theorem injSymDiffSet_mono {α : Type*} [AddCommGroup α] {q : ℕ} {S T : Set α} (hST : S ⊆ T) :
    injSymDiffSet q S ⊆ injSymDiffSet q T := by
  rintro x hx
  rw [mem_injSymDiffSet_iff] at hx ⊢
  rcases hx with ⟨f, hfinj, hf, rfl⟩
  exact ⟨f, hfinj, fun i ↦ hST (hf i), rfl⟩

/-- Monotonicity of the $m$-fold cross sum in each component set. -/
theorem crossSum_mono {α : Type*} [AddCommMonoid α] {m : ℕ} {S T : Fin m → Set α}
    (hST : ∀ i, S i ⊆ T i) : crossSum S ⊆ crossSum T := by
  rintro x hx
  rw [mem_crossSum_iff] at hx ⊢
  rcases hx with ⟨p, hp, rfl⟩
  exact ⟨p, fun i ↦ hST i (hp i), rfl⟩

/-- Monotonicity of the symmetric cross-difference in both sets. -/
theorem symCrossDiff_mono {α : Type*} [AddCommGroup α] {S₁ S₂ T₁ T₂ : Set α}
    (h₁ : S₁ ⊆ T₁) (h₂ : S₂ ⊆ T₂) : symCrossDiff S₁ S₂ ⊆ symCrossDiff T₁ T₂ := by
  rw [symCrossDiff_def, symCrossDiff_def]
  exact Set.union_subset_union (Set.sub_subset_sub h₁ h₂) (Set.sub_subset_sub h₂ h₁)

/-- Any signed cross sum of $2q$ subsets of `T` with $q$ weights equal to `+1` and $q$ weights
equal to `-1` lies in `symDiffSet q T`. -/
theorem crossSum_signed_subset_symDiffSet {α : Type*} [AddCommGroup α] {q : ℕ}
    {S : Fin (q + q) → Set α} {T : Set α} (hST : ∀ i, S i ⊆ T) {b : Fin (q + q) → ℤ}
    (e : Fin q ⊕ Fin q ≃ Fin (q + q))
    (hb_pos : ∀ j : Fin q, b (e (Sum.inl j)) = 1)
    (hb_neg : ∀ j : Fin q, b (e (Sum.inr j)) = -1) :
    crossSum (fun i ↦ (fun y : α ↦ b i • y) '' S i) ⊆ symDiffSet q T := by
  rintro x hx
  rw [mem_crossSum_iff] at hx
  rcases hx with ⟨p, hp, rfl⟩
  choose s hs hps using hp
  rw [mem_symDiffSet_iff]
  refine ⟨fun j ↦ s (e (Sum.inl j)), fun j ↦ s (e (Sum.inr j)),
    fun j ↦ hST _ (hs _), fun j ↦ hST _ (hs _), ?_⟩
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [← hps, hb_pos, hb_neg, one_zsmul, neg_one_zsmul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- When the $2q$ subsets `S i ⊆ T` are pairwise disjoint, any balanced signed cross sum lies in
the injective $2q$-th symmetric difference set `injSymDiffSet q T`. -/
theorem crossSum_signed_subset_injSymDiffSet {α : Type*} [AddCommGroup α] {q : ℕ}
    {S : Fin (q + q) → Set α} {T : Set α} (hST : ∀ i, S i ⊆ T)
    (hdisj : Pairwise (Function.onFun Disjoint S)) {b : Fin (q + q) → ℤ}
    (e : Fin q ⊕ Fin q ≃ Fin (q + q))
    (hb_pos : ∀ j : Fin q, b (e (Sum.inl j)) = 1)
    (hb_neg : ∀ j : Fin q, b (e (Sum.inr j)) = -1) :
    crossSum (fun i ↦ (fun y : α ↦ b i • y) '' S i) ⊆ injSymDiffSet q T := by
  rintro x hx
  rw [mem_crossSum_iff] at hx
  rcases hx with ⟨p, hp, rfl⟩
  choose s hs hps using hp
  rw [mem_injSymDiffSet_iff]
  let f : Fin (q + q) → α := fun k ↦ s (e (finSumFinEquiv.symm k))
  have hfinj : Function.Injective f := by
    intro k₁ k₂ hk
    have hnotdisj : ¬ Disjoint (S (e (finSumFinEquiv.symm k₁)))
        (S (e (finSumFinEquiv.symm k₂))) :=
      Set.not_disjoint_iff.mpr ⟨f k₁, hs _, hk ▸ hs _⟩
    rcases eq_or_ne (e (finSumFinEquiv.symm k₁)) (e (finSumFinEquiv.symm k₂)) with heq_idx | hne
    · exact finSumFinEquiv.symm.injective (e.injective heq_idx)
    · exact absurd (hdisj hne) hnotdisj
  refine ⟨f, hfinj, fun k ↦ hST _ (hs _), ?_⟩
  have hcast : ∀ j : Fin q, f (Fin.castAdd q j) = s (e (Sum.inl j)) := fun j ↦ by simp [f]
  have hnat : ∀ j : Fin q, f (Fin.natAdd q j) = s (e (Sum.inr j)) := fun j ↦ by
    simp [f, -Fin.natAdd_eq_addNat]
  simp only [hcast, hnat]
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  simp only [← hps, hb_pos, hb_neg, one_zsmul, neg_one_zsmul, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- Difference of two $q$-fold cross sums of subsets of `T` lies in `symDiffSet q T`. -/
theorem crossSum_sub_crossSum_subset_symDiffSet {α : Type*} [AddCommGroup α] {q : ℕ}
    {Spos Sneg : Fin q → Set α} {T : Set α}
    (hpos : ∀ i, Spos i ⊆ T) (hneg : ∀ i, Sneg i ⊆ T) :
    crossSum Spos - crossSum Sneg ⊆ symDiffSet q T := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [mem_crossSum_iff] at hy hz
  rcases hy with ⟨a, ha, rfl⟩
  rcases hz with ⟨b, hb, rfl⟩
  rw [mem_symDiffSet_iff]
  exact ⟨a, b, fun i ↦ hpos i (ha i), fun i ↦ hneg i (hb i), rfl⟩

/-- When `2q` subsets indexed by `Fin q ⊕ Fin q` are pairwise disjoint inside `T`, the difference
of the left and right $q$-fold cross sums lies in `injSymDiffSet q T`. -/
theorem crossSum_sub_crossSum_subset_injSymDiffSet {α : Type*} [AddCommGroup α] {q : ℕ}
    {S : Fin q ⊕ Fin q → Set α} {T : Set α}
    (hST : ∀ u, S u ⊆ T) (hdisj : Pairwise (Function.onFun Disjoint S)) :
    crossSum (fun i ↦ S (Sum.inl i)) - crossSum (fun i ↦ S (Sum.inr i)) ⊆ injSymDiffSet q T := by
  rintro x ⟨y, hy, z, hz, rfl⟩
  rw [mem_crossSum_iff] at hy hz
  rcases hy with ⟨a, ha, rfl⟩
  rcases hz with ⟨b, hb, rfl⟩
  rw [mem_injSymDiffSet_iff]
  let g : Fin q ⊕ Fin q → α := Sum.elim a b
  let f : Fin (q + q) → α := fun k ↦ g (finSumFinEquiv.symm k)
  have hg_mem : ∀ u, g u ∈ S u := fun u ↦ by rcases u with i | i <;> [exact ha i; exact hb i]
  have hfinj : Function.Injective f := by
    intro k₁ k₂ hk
    have hnotdisj : ¬ Disjoint (S (finSumFinEquiv.symm k₁)) (S (finSumFinEquiv.symm k₂)) :=
      Set.not_disjoint_iff.mpr ⟨f k₁, hg_mem _, hk ▸ hg_mem _⟩
    rcases eq_or_ne (finSumFinEquiv.symm k₁) (finSumFinEquiv.symm k₂) with heq | hne
    · exact finSumFinEquiv.symm.injective heq
    · exact absurd (hdisj hne) hnotdisj
  refine ⟨f, hfinj, fun k ↦ hST _ (hg_mem _), ?_⟩
  have hcast : ∀ i : Fin q, f (Fin.castAdd q i) = a i := fun i ↦ by simp [f, g]
  have hnat : ∀ i : Fin q, f (Fin.natAdd q i) = b i := fun i ↦ by
    simp [f, g, -Fin.natAdd_eq_addNat]
  simp only [hcast, hnat]

/-- The symmetric cross-difference of subsets of `symDiffSet q₁ T` and `symDiffSet q₂ T` lies in
`symDiffSet (q₁ + q₂) T`. -/
theorem symCrossDiff_symDiffSet_subset {α : Type*} [AddCommGroup α] {q₁ q₂ : ℕ}
    {S₁ S₂ T : Set α} (h₁ : S₁ ⊆ symDiffSet q₁ T) (h₂ : S₂ ⊆ symDiffSet q₂ T) :
    symCrossDiff S₁ S₂ ⊆ symDiffSet (q₁ + q₂) T := by
  have hsub : ∀ {A B : Set α}, A ⊆ symDiffSet q₁ T → B ⊆ symDiffSet q₂ T →
      A - B ⊆ symDiffSet (q₁ + q₂) T := by
    intro A B hA hB x hx
    rw [Set.mem_sub] at hx
    rcases hx with ⟨u, hu, v, hv, rfl⟩
    have hu' := hA hu
    have hv' := neg_mem_symDiffSet (hB hv)
    rw [mem_symDiffSet_iff] at hu' hv' ⊢
    rcases hu' with ⟨a₁, b₁, ha₁, hb₁, rfl⟩
    rcases hv' with ⟨a₂, b₂, ha₂, hb₂, hnegv⟩
    refine ⟨Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_, ?_, ?_⟩
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa using ha₁ i
      · simpa using ha₂ j
    · intro k
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
      · simpa using hb₁ i
      · simpa using hb₂ j
    · rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right]
      rw [sub_eq_add_neg, hnegv]
      abel
  rw [symCrossDiff_def]
  refine Set.union_subset (hsub h₁ h₂) ?_
  intro x hx
  have hx' : -x ∈ S₁ - S₂ := by
    rw [Set.mem_sub] at hx ⊢
    rcases hx with ⟨u, hu, v, hv, rfl⟩
    exact ⟨v, hv, u, hu, (neg_sub u v).symm⟩
  exact neg_mem_symDiffSet_iff.mp (hsub h₁ h₂ hx')

private theorem mem_fourthOrder_ex_iff {x : ℤ} :
    x ∈ fourthOrderShiftedArray 1 1 2 2 1 1 ↔ x ∈ ({0, 1, 2, 4} : Finset ℤ) := by
  rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def,
    fourthOrderSubarray₂₁_def, fourthOrderSubarray₂₂_def]
  simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (((⟨z, ⟨n₁, hn₁, rfl⟩, rfl⟩ | ⟨z, ⟨n₂, hn₂, rfl⟩, rfl⟩) |
        ⟨z, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨z, ⟨n₄, hn₄, rfl⟩, rfl⟩)
    · interval_cases n₁ <;> norm_num
    · interval_cases n₂ <;> norm_num
    · interval_cases n₃ <;> norm_num
    · interval_cases n₄ <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (Or.inl (Or.inr ⟨0, ⟨0, by norm_num, by norm_num⟩, by norm_num⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨1, ⟨0, by norm_num, by norm_num⟩, by norm_num⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨2, ⟨1, by norm_num, by norm_num⟩, by norm_num⟩))
    · exact Or.inl (Or.inr ⟨4, ⟨2, by norm_num, by norm_num⟩, by norm_num⟩)

/-- Zero belongs to `symDiffSet 2` (with replacement) for `fourthOrderShiftedArray 1 1 2 2 1 1`.
-/
theorem zero_mem_symDiffSet_fourthOrder_example :
    (0 : ℤ) ∈ symDiffSet 2 (fourthOrderShiftedArray 1 1 2 2 1 1) := by
  have h0 : (0 : ℤ) ∈ fourthOrderShiftedArray 1 1 2 2 1 1 :=
    mem_fourthOrder_ex_iff.mpr (by decide)
  rw [mem_symDiffSet_iff]
  exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ h0, fun _ ↦ h0, by simp⟩

/-- Zero does not belong to the strict distinct-index `injSymDiffSet 2` of
`fourthOrderShiftedArray 1 1 2 2 1 1`: the array has 4 distinct sensors `{0, 1, 2, 4}` whose sum
`7` is odd, so no partition into two pairs has equal sums. This witnesses why `symDiffSet`
(allowing repeated indices) is required for full consecutive-lag coverage. -/
theorem zero_notMem_injSymDiffSet_fourthOrder_example :
    (0 : ℤ) ∉ injSymDiffSet 2 (fourthOrderShiftedArray 1 1 2 2 1 1) := by
  rw [mem_injSymDiffSet_iff]
  rintro ⟨f, hfinj, hf, hsum⟩
  let S₀ : Finset ℤ := {0, 1, 2, 4}
  have hsub : Finset.univ.image f ⊆ S₀ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact mem_fourthOrder_ex_iff.mp (hf i)
  have hcard : S₀.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hfinj]
    decide
  have himg : Finset.univ.image f = S₀ := Finset.eq_of_subset_of_card_le hsub hcard
  have htot : ∑ i : Fin (2 + 2), f i = 7 := by
    have h1 : ∑ x ∈ Finset.univ.image f, x = ∑ i : Fin (2 + 2), f i :=
      Finset.sum_image (fun a _ b _ hab ↦ hfinj hab)
    rw [← h1, himg]
    decide
  have hsplit : ∑ i : Fin (2 + 2), f i =
      (∑ i : Fin 2, f (Fin.castAdd 2 i)) + ∑ i : Fin 2, f (Fin.natAdd 2 i) :=
    Fin.sum_univ_add f
  omega

private theorem injSymDiffSet_subset_image_powersetCard {α : Type*} [AddCommGroup α]
    (q : ℕ) (S : Finset α) :
    injSymDiffSet q (S : Set α) ⊆
      (fun p : Finset α × Finset α ↦ (∑ a ∈ p.1, a) - ∑ b ∈ p.2, b) ''
        (((S.powersetCard q) ×ˢ (S.powersetCard q) : Finset (Finset α × Finset α)) :
          Set (Finset α × Finset α)) := by
  classical
  intro x hx
  rw [mem_injSymDiffSet_iff] at hx
  rcases hx with ⟨f, hfinj, hf, rfl⟩
  let fPos : Fin q → α := fun i ↦ f (Fin.castAdd q i)
  let fNeg : Fin q → α := fun i ↦ f (Fin.natAdd q i)
  have hfPos_inj : Function.Injective fPos :=
    fun i j hij ↦ Fin.castAdd_injective q q (hfinj hij)
  have hfNeg_inj : Function.Injective fNeg :=
    fun i j hij ↦ Fin.natAdd_injective q q (hfinj hij)
  let A : Finset α := Finset.univ.image fPos
  let B : Finset α := Finset.univ.image fNeg
  have hA_mem : A ∈ S.powersetCard q := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mp (hf (Fin.castAdd q i))
    · rw [Finset.card_image_of_injective _ hfPos_inj, Finset.card_fin]
  have hB_mem : B ∈ S.powersetCard q := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_coe.mp (hf (Fin.natAdd q i))
    · rw [Finset.card_image_of_injective _ hfNeg_inj, Finset.card_fin]
  refine ⟨(A, B), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hA_mem, hB_mem⟩), ?_⟩
  have hsumA : ∑ a ∈ A, a = ∑ i : Fin q, fPos i :=
    Finset.sum_image (fun i _ j _ hij ↦ hfPos_inj hij)
  have hsumB : ∑ b ∈ B, b = ∑ i : Fin q, fNeg i :=
    Finset.sum_image (fun i _ j _ hij ↦ hfNeg_inj hij)
  change (∑ a ∈ A, a) - ∑ b ∈ B, b = _
  rw [hsumA, hsumB]

/-- For any finite sensor set `S : Finset α`, `injSymDiffSet q (S : Set α)` is finite. -/
theorem injSymDiffSet_finite {α : Type*} [AddCommGroup α] (q : ℕ) (S : Finset α) :
    (injSymDiffSet q (S : Set α)).Finite := by
  classical
  let φ : Finset α × Finset α → α := fun p ↦ (∑ a ∈ p.1, a) - ∑ b ∈ p.2, b
  let T : Finset (Finset α × Finset α) := (S.powersetCard q) ×ˢ (S.powersetCard q)
  exact (T.finite_toSet.image φ).subset (injSymDiffSet_subset_image_powersetCard q S)

/-- Combinatorial upper bound on the distinct-index $2q$-th symmetric difference set
(`Coprime.tex:481`): `(injSymDiffSet q (S : Set α)).ncard ≤ (S.card.choose q) ^ 2`. -/
theorem ncard_injSymDiffSet_le_choose_sq {α : Type*} [AddCommGroup α] (q : ℕ) (S : Finset α) :
    (injSymDiffSet q (S : Set α)).ncard ≤ (S.card.choose q) ^ 2 := by
  classical
  let φ : Finset α × Finset α → α := fun p ↦ (∑ a ∈ p.1, a) - ∑ b ∈ p.2, b
  let T : Finset (Finset α × Finset α) := (S.powersetCard q) ×ˢ (S.powersetCard q)
  have hsub : injSymDiffSet q (S : Set α) ⊆ φ '' (T : Set (Finset α × Finset α)) :=
    injSymDiffSet_subset_image_powersetCard q S
  calc (injSymDiffSet q (S : Set α)).ncard
      ≤ (φ '' (T : Set (Finset α × Finset α))).ncard :=
        Set.ncard_le_ncard hsub (T.finite_toSet.image φ)
    _ ≤ (T : Set (Finset α × Finset α)).ncard :=
        Set.ncard_image_le T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = (S.powersetCard q).card * (S.powersetCard q).card := Finset.card_product _ _
    _ = S.card.choose q * S.card.choose q := by rw [Finset.card_powersetCard]
    _ = (S.card.choose q) ^ 2 := (sq (S.card.choose q)).symm

/-- Factorial form of the $2q$-th symmetric difference cardinality upper bound
(`Coprime.tex:481`):
`(injSymDiffSet q (S : Set α)).ncard * (Nat.factorial q) ^ 2 ≤ S.card ^ (2 * q)`. -/
theorem ncard_injSymDiffSet_mul_factorial_sq_le {α : Type*} [AddCommGroup α]
    (q : ℕ) (S : Finset α) :
    (injSymDiffSet q (S : Set α)).ncard * (Nat.factorial q) ^ 2 ≤ S.card ^ (2 * q) := by
  have h1 : S.card.choose q * Nat.factorial q ≤ S.card ^ q := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow S.card q
  calc (injSymDiffSet q (S : Set α)).ncard * (Nat.factorial q) ^ 2
      ≤ (S.card.choose q) ^ 2 * (Nat.factorial q) ^ 2 :=
        Nat.mul_le_mul_right _ (ncard_injSymDiffSet_le_choose_sq q S)
    _ = (S.card.choose q * Nat.factorial q) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ (S.card ^ q) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = S.card ^ (2 * q) := by rw [← pow_mul, Nat.mul_comm q 2]

/-! ### Shifted nested arrays (Lemma 7 ``) -/

private theorem exists_nat_mul_sub_nat_eq {N₁ N₂ : ℕ} {k : ℤ}
    (hlo : -(N₂ : ℤ) ≤ k) (hhi : k ≤ (N₁ : ℤ) * N₂) :
    ∃ n₁ n₂ : ℕ, n₁ ≤ N₁ ∧ n₂ ≤ N₂ ∧ (n₁ : ℤ) * N₂ - n₂ = k := by
  rcases Nat.eq_zero_or_pos N₂ with rfl | hN₂
  · refine ⟨0, 0, Nat.zero_le N₁, le_rfl, ?_⟩
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hlo hhi ⊢
    omega
  · by_cases hkneg : k < 0
    · refine ⟨0, (-k).toNat, Nat.zero_le N₁, ?_, ?_⟩
      · rw [← Int.ofNat_le, Int.toNat_of_nonneg (by omega)]; omega
      · rw [Int.ofNat_zero, zero_mul, zero_sub, Int.toNat_of_nonneg (by omega), neg_neg]
    · by_cases hktop : k = (N₁ : ℤ) * N₂
      · exact ⟨N₁, 0, le_rfl, Nat.zero_le N₂, by simp [hktop]⟩
      · have hk0 : 0 ≤ k := not_lt.mp hkneg
        let m : ℕ := k.toNat
        have hm_cast : (m : ℤ) = k := Int.toNat_of_nonneg hk0
        have hm_lt : m < N₁ * N₂ := by
          have : (m : ℤ) < ((N₁ * N₂ : ℕ) : ℤ) := by
            simpa [hm_cast, Nat.cast_mul] using lt_of_le_of_ne hhi hktop
          exact Nat.cast_lt.mp this
        let q : ℕ := m / N₂
        let r : ℕ := m % N₂
        have hqr : N₂ * q + r = m := Nat.div_add_mod m N₂
        have hr_lt : r < N₂ := Nat.mod_lt m hN₂
        have hq_lt : q < N₁ := by
          have hmul : N₂ * q < N₂ * N₁ := by
            calc N₂ * q ≤ N₂ * q + r := Nat.le_add_right _ _
              _ = m := hqr
              _ < N₁ * N₂ := hm_lt
              _ = N₂ * N₁ := Nat.mul_comm N₁ N₂
          exact Nat.lt_of_mul_lt_mul_left hmul
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · refine ⟨q, 0, le_of_lt hq_lt, Nat.zero_le N₂, ?_⟩
          have hm_eq : m = q * N₂ := by
            rw [Nat.mul_comm N₂ q, hr0, add_zero] at hqr
            exact hqr.symm
          rw [← hm_cast, hm_eq, Nat.cast_mul, Nat.cast_zero, sub_zero]
        · refine ⟨q + 1, N₂ - r, Nat.succ_le_of_lt hq_lt, Nat.sub_le N₂ r, ?_⟩
          rw [Nat.cast_sub (le_of_lt hr_lt), Nat.cast_add, Nat.cast_one, ← hm_cast, ← hqr,
            Nat.cast_add, Nat.cast_mul]
          ring

/-- Exact cross-difference set `S₁ - S₂` of a shifted nested array. -/
theorem shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂ (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    shiftedNestedSubarray₁ N₁ N₂ δ₁ - shiftedNestedSubarray₂ N₂ δ₂ =
      {μ : ℤ | -(N₂ : ℤ) + δ₁ - δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + δ₁ - δ₂} := by
  ext μ
  simp only [Set.mem_sub, mem_shiftedNestedSubarray₁_iff, mem_shiftedNestedSubarray₂_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨n₁, hn₁, rfl⟩, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
    have hmul : (n₁ : ℤ) * N₂ ≤ (N₁ : ℤ) * N₂ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn₁) (Nat.cast_nonneg N₂)
    have hmul0 : 0 ≤ (n₁ : ℤ) * N₂ := mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg N₂)
    have hn₂' : (n₂ : ℤ) ≤ N₂ := Nat.cast_le.mpr hn₂
    constructor <;> omega
  · rintro ⟨hlo, hhi⟩
    rcases exists_nat_mul_sub_nat_eq (N₁ := N₁) (N₂ := N₂) (k := μ - δ₁ + δ₂)
      (by omega) (by omega) with ⟨n₁, n₂, hn₁, hn₂, heq⟩
    exact ⟨(n₁ : ℤ) * N₂ + δ₁, ⟨n₁, hn₁, rfl⟩, (n₂ : ℤ) + δ₂, ⟨n₂, hn₂, rfl⟩,
      by linear_combination heq⟩

/-- Exact cross-difference set `S₂ - S₁` of a shifted nested array. -/
theorem shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁ (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    shiftedNestedSubarray₂ N₂ δ₂ - shiftedNestedSubarray₁ N₁ N₂ δ₁ =
      {μ : ℤ | -(N₁ : ℤ) * N₂ - δ₁ + δ₂ ≤ μ ∧ μ ≤ (N₂ : ℤ) - δ₁ + δ₂} := by
  ext μ
  have hneg : μ ∈ shiftedNestedSubarray₂ N₂ δ₂ - shiftedNestedSubarray₁ N₁ N₂ δ₁ ↔
      -μ ∈ shiftedNestedSubarray₁ N₁ N₂ δ₁ - shiftedNestedSubarray₂ N₂ δ₂ := by
    simp only [Set.mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linear_combination -h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linear_combination -h⟩⟩
  have hnm : -(N₁ : ℤ) * N₂ = -((N₁ : ℤ) * N₂) := neg_mul _ _
  rw [hneg, shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> omega

/-- Exact cross-sum set `S₁ + S₂` of a shifted nested array. -/
theorem shiftedNestedSubarray₁_add_shiftedNestedSubarray₂ (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    shiftedNestedSubarray₁ N₁ N₂ δ₁ + shiftedNestedSubarray₂ N₂ δ₂ =
      {μ : ℤ | δ₁ + δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + N₂ + δ₁ + δ₂} := by
  have heq : shiftedNestedSubarray₁ N₁ N₂ δ₁ + shiftedNestedSubarray₂ N₂ δ₂ =
      shiftedNestedSubarray₁ N₁ N₂ δ₁ - shiftedNestedSubarray₂ N₂ (-δ₂ - N₂) := by
    ext μ
    simp only [Set.mem_add, Set.mem_sub, mem_shiftedNestedSubarray₁_iff,
      mem_shiftedNestedSubarray₂_iff]
    constructor
    · rintro ⟨x, hx, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
      refine ⟨x, hx, ((N₂ - n₂ : ℕ) : ℤ) + (-δ₂ - N₂), ⟨N₂ - n₂, Nat.sub_le N₂ n₂, rfl⟩, ?_⟩
      rw [Nat.cast_sub hn₂]; ring
    · rintro ⟨x, hx, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
      refine ⟨x, hx, ((N₂ - n₂ : ℕ) : ℤ) + δ₂, ⟨N₂ - n₂, Nat.sub_le N₂ n₂, rfl⟩, ?_⟩
      rw [Nat.cast_sub hn₂]; ring
  rw [heq, shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
  ext μ
  simp only [Set.mem_ofPred_eq]
  constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> omega

/-- Subset lag interval `[δ₁ - δ₂, N₁ N₂ + δ₁ - δ₂]` inside `S₁ - S₂`. -/
theorem shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂_supset (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    {μ : ℤ | δ₁ - δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + δ₁ - δ₂} ⊆
      shiftedNestedSubarray₁ N₁ N₂ δ₁ - shiftedNestedSubarray₂ N₂ δ₂ := by
  rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
  exact fun μ ⟨hlo, hhi⟩ ↦ ⟨by omega, hhi⟩

/-- Subset lag interval `[-N₁ N₂ - δ₁ + δ₂, -δ₁ + δ₂]` inside `S₂ - S₁`. -/
theorem shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁_supset (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    {μ : ℤ | -(N₁ : ℤ) * N₂ - δ₁ + δ₂ ≤ μ ∧ μ ≤ -δ₁ + δ₂} ⊆
      shiftedNestedSubarray₂ N₂ δ₂ - shiftedNestedSubarray₁ N₁ N₂ δ₁ := by
  rw [shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁]
  exact fun μ ⟨hlo, hhi⟩ ↦ ⟨hlo, by omega⟩

/-- Subset lag interval `[δ₁ + δ₂, N₁ N₂ + δ₁ + δ₂]` inside `S₁ + S₂`. -/
theorem shiftedNestedSubarray₁_add_shiftedNestedSubarray₂_supset (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    {μ : ℤ | δ₁ + δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + δ₁ + δ₂} ⊆
      shiftedNestedSubarray₁ N₁ N₂ δ₁ + shiftedNestedSubarray₂ N₂ δ₂ := by
  rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
  exact fun μ ⟨hlo, hhi⟩ ↦ ⟨hlo, by omega⟩

/-- Physical-unit (`d : ℝ`) version of `shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂`. -/
theorem scaleReal_shiftedNestedSubarray₁_sub (d : ℝ) (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    scaleReal d (shiftedNestedSubarray₁ N₁ N₂ δ₁) - scaleReal d (shiftedNestedSubarray₂ N₂ δ₂) =
      scaleReal d {μ : ℤ | -(N₂ : ℤ) + δ₁ - δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + δ₁ - δ₂} := by
  rw [← scaleReal_sub, shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]

/-- Physical-unit (`d : ℝ`) version of `shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁`. -/
theorem scaleReal_shiftedNestedSubarray₂_sub (d : ℝ) (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    scaleReal d (shiftedNestedSubarray₂ N₂ δ₂) - scaleReal d (shiftedNestedSubarray₁ N₁ N₂ δ₁) =
      scaleReal d {μ : ℤ | -(N₁ : ℤ) * N₂ - δ₁ + δ₂ ≤ μ ∧ μ ≤ (N₂ : ℤ) - δ₁ + δ₂} := by
  rw [← scaleReal_sub, shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁]

/-- Physical-unit (`d : ℝ`) version of `shiftedNestedSubarray₁_add_shiftedNestedSubarray₂`. -/
theorem scaleReal_shiftedNestedSubarray₁_add (d : ℝ) (N₁ N₂ : ℕ) (δ₁ δ₂ : ℤ) :
    scaleReal d (shiftedNestedSubarray₁ N₁ N₂ δ₁) + scaleReal d (shiftedNestedSubarray₂ N₂ δ₂) =
      scaleReal d {μ : ℤ | δ₁ + δ₂ ≤ μ ∧ μ ≤ (N₁ : ℤ) * N₂ + N₂ + δ₁ + δ₂} := by
  rw [← scaleReal_add, shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]

/-- Minkowski sum of two nonempty integer intervals `[a, b] + [c, d] = [a + c, b + d]`. -/
theorem int_Icc_add_int_Icc {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    {μ : ℤ | a ≤ μ ∧ μ ≤ b} + {ν : ℤ | c ≤ ν ∧ ν ≤ d} =
      {z : ℤ | a + c ≤ z ∧ z ≤ b + d} := by
  ext z
  simp only [Set.mem_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨μ, ⟨hμ₁, hμ₂⟩, ν, ⟨hν₁, hν₂⟩, rfl⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨hz₁, hz₂⟩
    by_cases hmid : z ≤ b + c
    · refine ⟨z - c, ?_, c, ?_, by ring⟩
      · exact ⟨by omega, by omega⟩
      · exact ⟨le_rfl, hcd⟩
    · refine ⟨b, ?_, z - b, ?_, by ring⟩
      · exact ⟨hab, le_rfl⟩
      · exact ⟨by omega, by omega⟩

/-- Adding a coarse grid `{n₁ K + δ₁ | 0 ≤ n₁ ≤ N₁}` to an integer interval `[c, d]` of width
at least `K` yields the full interval `[δ₁ + c, N₁ K + δ₁ + d]`. -/
theorem shiftedNestedSubarray₁_add_int_Icc (N₁ K : ℕ) (δ₁ c d : ℤ) (hK : (K : ℤ) ≤ d - c) :
    shiftedNestedSubarray₁ N₁ K δ₁ + {ν : ℤ | c ≤ ν ∧ ν ≤ d} =
      {z : ℤ | δ₁ + c ≤ z ∧ z ≤ (N₁ : ℤ) * K + δ₁ + d} := by
  ext z
  constructor
  · rintro ⟨x, hx, ν, ⟨hν₁, hν₂⟩, rfl⟩
    rw [mem_shiftedNestedSubarray₁_iff] at hx
    rcases hx with ⟨n₁, hn₁, rfl⟩
    have hn₁' : (n₁ : ℤ) ≤ N₁ := Nat.cast_le.mpr hn₁
    have hmul : (n₁ : ℤ) * K ≤ (N₁ : ℤ) * K :=
      mul_le_mul_of_nonneg_right hn₁' (Nat.cast_nonneg K)
    have hmul0 : 0 ≤ (n₁ : ℤ) * K :=
      mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg K)
    simp only [Set.mem_ofPred_eq]
    exact ⟨by omega, by omega⟩
  · intro hz
    simp only [Set.mem_ofPred_eq] at hz
    by_cases hlow : z ≤ (N₁ : ℤ) * K + K + δ₁ + c
    · have hz' : z ∈ shiftedNestedSubarray₁ N₁ K δ₁ + shiftedNestedSubarray₂ K c := by
        rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
        exact ⟨hz.1, hlow⟩
      rcases hz' with ⟨x, hx, y, hy, rfl⟩
      rw [mem_shiftedNestedSubarray₂_iff] at hy
      rcases hy with ⟨n₂, hn₂, rfl⟩
      have hn₂' : (n₂ : ℤ) ≤ K := Nat.cast_le.mpr hn₂
      exact ⟨x, hx, (n₂ : ℤ) + c, ⟨by omega, by omega⟩, rfl⟩
    · refine ⟨(N₁ : ℤ) * K + δ₁, ?_, z - ((N₁ : ℤ) * K + δ₁), ?_, by ring⟩
      · rw [mem_shiftedNestedSubarray₁_iff]
        exact ⟨N₁, le_rfl, rfl⟩
      · simp only [Set.mem_ofPred_eq]
        exact ⟨by omega, by omega⟩

/-! ### Shifted co-prime arrays (Lemma 9 ``) -/

/-- The cross-difference `S₁ - S₂` of a shifted co-prime array is invariant under shifting
`(δ₁, δ₂)` to `(δ₁ - k M₂, δ₂ - k M₁)`. -/
theorem shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift
    (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    shiftedCoprimeSubarray₁ N₁ M₁ δ₁ - shiftedCoprimeSubarray₂ N₂ M₂ δ₂ =
      shiftedCoprimeSubarray₁ N₁ M₁ (δ₁ - k * M₂) -
        shiftedCoprimeSubarray₂ N₂ M₂ (δ₂ - k * M₁) := by
  ext x
  simp only [Set.mem_sub, mem_shiftedCoprimeSubarray₁_iff, mem_shiftedCoprimeSubarray₂_iff]
  constructor
  · rintro ⟨_, ⟨n₁, hn₁, rfl⟩, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
    refine ⟨((n₁ : ℤ) + (δ₁ - k * M₂)) * M₁, ⟨n₁, hn₁, rfl⟩,
      ((n₂ : ℤ) + (δ₂ - k * M₁)) * M₂, ⟨n₂, hn₂, rfl⟩, ?_⟩
    ring
  · rintro ⟨_, ⟨n₁, hn₁, rfl⟩, _, ⟨n₂, hn₂, rfl⟩, rfl⟩
    refine ⟨((n₁ : ℤ) + δ₁) * M₁, ⟨n₁, hn₁, rfl⟩,
      ((n₂ : ℤ) + δ₂) * M₂, ⟨n₂, hn₂, rfl⟩, ?_⟩
    ring

/-- The reverse cross-difference `S₂ - S₁` of a shifted co-prime array is invariant under
shifting `(δ₁, δ₂)` to `(δ₁ - k M₂, δ₂ - k M₁)`. -/
theorem shiftedCoprimeSubarray₂_sub_shiftedCoprimeSubarray₁_shift
    (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    shiftedCoprimeSubarray₂ N₂ M₂ δ₂ - shiftedCoprimeSubarray₁ N₁ M₁ δ₁ =
      shiftedCoprimeSubarray₂ N₂ M₂ (δ₂ - k * M₁) -
        shiftedCoprimeSubarray₁ N₁ M₁ (δ₁ - k * M₂) := by
  ext x
  have h1 := shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k
  have hneg : ∀ A B : Set ℤ, x ∈ B - A ↔ -x ∈ A - B := fun A B ↦ by
    simp only [Set.mem_sub]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linear_combination -h⟩,
      fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, by linear_combination -h⟩⟩
  rw [hneg, h1, ← hneg]

/-- The symmetric cross-difference of a shifted co-prime array is invariant under shifting
`(δ₁, δ₂)` to `(δ₁ - k M₂, δ₂ - k M₁)`. -/
theorem symCrossDiff_shiftedCoprimeSubarray_shift (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    symCrossDiff (shiftedCoprimeSubarray₁ N₁ M₁ δ₁) (shiftedCoprimeSubarray₂ N₂ M₂ δ₂) =
      symCrossDiff (shiftedCoprimeSubarray₁ N₁ M₁ (δ₁ - k * M₂))
        (shiftedCoprimeSubarray₂ N₂ M₂ (δ₂ - k * M₁)) := by
  rw [symCrossDiff_def, symCrossDiff_def,
    shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k,
    shiftedCoprimeSubarray₂_sub_shiftedCoprimeSubarray₁_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k]

private theorem shiftedCoprimeSubarray₁_sub_self_shift (N₁ : ℕ) (M₁ δ₁ δ₁' : ℤ) :
    shiftedCoprimeSubarray₁ N₁ M₁ δ₁ - shiftedCoprimeSubarray₁ N₁ M₁ δ₁ =
      shiftedCoprimeSubarray₁ N₁ M₁ δ₁' - shiftedCoprimeSubarray₁ N₁ M₁ δ₁' := by
  have h : ∀ d₁ d₂ : ℤ, shiftedCoprimeSubarray₁ N₁ M₁ d₁ - shiftedCoprimeSubarray₁ N₁ M₁ d₁ ⊆
      shiftedCoprimeSubarray₁ N₁ M₁ d₂ - shiftedCoprimeSubarray₁ N₁ M₁ d₂ := by
    rintro d₁ d₂ x ⟨_, h1, _, h2, rfl⟩
    rw [mem_shiftedCoprimeSubarray₁_iff] at h1 h2
    rcases h1 with ⟨n₁, hn₁, rfl⟩
    rcases h2 with ⟨n₁', hn₁', rfl⟩
    exact ⟨_, mem_shiftedCoprimeSubarray₁_iff.mpr ⟨n₁, hn₁, rfl⟩,
      _, mem_shiftedCoprimeSubarray₁_iff.mpr ⟨n₁', hn₁', rfl⟩, by ring⟩
  exact Set.Subset.antisymm (h δ₁ δ₁') (h δ₁' δ₁)

private theorem shiftedCoprimeSubarray₂_sub_self_shift (N₂ : ℕ) (M₂ δ₂ δ₂' : ℤ) :
    shiftedCoprimeSubarray₂ N₂ M₂ δ₂ - shiftedCoprimeSubarray₂ N₂ M₂ δ₂ =
      shiftedCoprimeSubarray₂ N₂ M₂ δ₂' - shiftedCoprimeSubarray₂ N₂ M₂ δ₂' := by
  have h : ∀ d₁ d₂ : ℤ, shiftedCoprimeSubarray₂ N₂ M₂ d₁ - shiftedCoprimeSubarray₂ N₂ M₂ d₁ ⊆
      shiftedCoprimeSubarray₂ N₂ M₂ d₂ - shiftedCoprimeSubarray₂ N₂ M₂ d₂ := by
    rintro d₁ d₂ x ⟨_, h1, _, h2, rfl⟩
    rw [mem_shiftedCoprimeSubarray₂_iff] at h1 h2
    rcases h1 with ⟨n₂, hn₂, rfl⟩
    rcases h2 with ⟨n₂', hn₂', rfl⟩
    exact ⟨_, mem_shiftedCoprimeSubarray₂_iff.mpr ⟨n₂, hn₂, rfl⟩,
      _, mem_shiftedCoprimeSubarray₂_iff.mpr ⟨n₂', hn₂', rfl⟩, by ring⟩
  exact Set.Subset.antisymm (h δ₂ δ₂') (h δ₂' δ₂)

/-- The full second-order difference set `S - S` of a shifted co-prime array `S = S₁ ∪ S₂` is
invariant under shifting `(δ₁, δ₂)` to `(δ₁ - k M₂, δ₂ - k M₁)`. -/
theorem shiftedCoprimeArray_sub_self_shift (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    shiftedCoprimeArray N₁ N₂ M₁ M₂ δ₁ δ₂ - shiftedCoprimeArray N₁ N₂ M₁ M₂ δ₁ δ₂ =
      shiftedCoprimeArray N₁ N₂ M₁ M₂ (δ₁ - k * M₂) (δ₂ - k * M₁) -
        shiftedCoprimeArray N₁ N₂ M₁ M₂ (δ₁ - k * M₂) (δ₂ - k * M₁) := by
  have hunion : ∀ A B : Set ℤ,
      (A ∪ B) - (A ∪ B) = (A - A) ∪ (B - B) ∪ (A - B) ∪ (B - A) := by
    intro A B; ext x; simp only [Set.mem_sub, Set.mem_union]; constructor
    · rintro ⟨u, hu | hu, v, hv | hv, rfl⟩
      · exact Or.inl (Or.inl (Or.inl ⟨u, hu, v, hv, rfl⟩))
      · exact Or.inl (Or.inr ⟨u, hu, v, hv, rfl⟩)
      · exact Or.inr ⟨u, hu, v, hv, rfl⟩
      · exact Or.inl (Or.inl (Or.inr ⟨u, hu, v, hv, rfl⟩))
    · rintro (((⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩) | ⟨u, hu, v, hv, rfl⟩) |
        ⟨u, hu, v, hv, rfl⟩)
      · exact ⟨u, Or.inl hu, v, Or.inl hv, rfl⟩
      · exact ⟨u, Or.inr hu, v, Or.inr hv, rfl⟩
      · exact ⟨u, Or.inl hu, v, Or.inr hv, rfl⟩
      · exact ⟨u, Or.inr hu, v, Or.inl hv, rfl⟩
  rw [shiftedCoprimeArray_def, shiftedCoprimeArray_def, hunion, hunion,
    shiftedCoprimeSubarray₁_sub_self_shift N₁ M₁ δ₁ (δ₁ - k * M₂),
    shiftedCoprimeSubarray₂_sub_self_shift N₂ M₂ δ₂ (δ₂ - k * M₁),
    shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k,
    shiftedCoprimeSubarray₂_sub_shiftedCoprimeSubarray₁_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k]

/-- Physical-unit (`d : ℝ`) version of
`shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift`. -/
theorem scaleReal_shiftedCoprimeSubarray₁_sub_shift (d : ℝ) (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    scaleReal d (shiftedCoprimeSubarray₁ N₁ M₁ δ₁) -
        scaleReal d (shiftedCoprimeSubarray₂ N₂ M₂ δ₂) =
      scaleReal d (shiftedCoprimeSubarray₁ N₁ M₁ (δ₁ - k * M₂)) -
        scaleReal d (shiftedCoprimeSubarray₂ N₂ M₂ (δ₂ - k * M₁)) := by
  rw [← scaleReal_sub,
    shiftedCoprimeSubarray₁_sub_shiftedCoprimeSubarray₂_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k, scaleReal_sub]

/-- Physical-unit (`d : ℝ`) version of `shiftedCoprimeArray_sub_self_shift`. -/
theorem scaleReal_shiftedCoprimeArray_sub_self_shift (d : ℝ) (N₁ N₂ : ℕ) (M₁ M₂ δ₁ δ₂ k : ℤ) :
    scaleReal d (shiftedCoprimeArray N₁ N₂ M₁ M₂ δ₁ δ₂) -
        scaleReal d (shiftedCoprimeArray N₁ N₂ M₁ M₂ δ₁ δ₂) =
      scaleReal d (shiftedCoprimeArray N₁ N₂ M₁ M₂ (δ₁ - k * M₂) (δ₂ - k * M₁)) -
        scaleReal d (shiftedCoprimeArray N₁ N₂ M₁ M₂ (δ₁ - k * M₂) (δ₂ - k * M₁)) := by
  rw [← scaleReal_sub, shiftedCoprimeArray_sub_self_shift N₁ N₂ M₁ M₂ δ₁ δ₂ k, scaleReal_sub]

/-! ### Centered co-prime product subarrays (Lemma 10 ``) -/

/-- Counterexample showing that the literal cross sum `S₁ + S₂` misses lags in
`[-(N₁ + 1) M₁ + ⌊M₁/2⌋ M₂, (N₁ + 1) M₁ - ⌊M₁/2⌋ M₂]`: for `M₁ = 3, M₂ = 1, N₁ = 1`, `-3` lies
in `[-5, 5]` but not in `S₁ + S₂`. -/
theorem coprimeProdSubarray_add_counterexample :
    -((1 : ℤ) + 1) * 3 + ((3 : ℤ) / 2) * 1 ≤ -3 ∧
      (-3 : ℤ) ≤ ((1 : ℤ) + 1) * 3 - ((3 : ℤ) / 2) * 1 ∧
      (-3 : ℤ) ∉ coprimeProdSubarray₁ 1 3 + coprimeProdSubarray₂ 3 1 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [Set.mem_add]
  rintro ⟨_, h1, _, h2, heq⟩
  rw [mem_coprimeProdSubarray₁_iff] at h1
  rw [mem_coprimeProdSubarray₂_iff] at h2
  rcases h1 with ⟨n₁, hn₁, rfl⟩
  rcases h2 with ⟨n₂, hn₂_lo, hn₂_hi, rfl⟩
  omega

/-- Counterexample showing that literal equality `=` fails even for the symmetric
cross-difference: for `M₁ = 1, M₂ = 2, N₁ = 2`, the lag `4` belongs to `symCrossDiff S₁ S₂` while
`(N₁ + 1) M₁ - ⌊M₁/2⌋ M₂ = 3`. -/
theorem symCrossDiff_coprimeProdSubarray_ne_Icc :
    symCrossDiff (coprimeProdSubarray₁ 2 1) (coprimeProdSubarray₂ 1 2) ≠
      {μ : ℤ | -((2 : ℤ) + 1) * 1 + ((1 : ℤ) / 2) * 2 ≤ μ ∧
        μ ≤ ((2 : ℤ) + 1) * 1 - ((1 : ℤ) / 2) * 2} := by
  intro heq
  have h4_mem : (4 : ℤ) ∈ symCrossDiff (coprimeProdSubarray₁ 2 1) (coprimeProdSubarray₂ 1 2) := by
    rw [mem_symCrossDiff_iff]
    refine Or.inl ⟨2, ?_, -2, ?_, by norm_num⟩
    · exact mem_coprimeProdSubarray₁_iff.mpr ⟨2, le_rfl, by norm_num⟩
    · exact mem_coprimeProdSubarray₂_iff.mpr ⟨-1, by norm_num, by norm_num, by norm_num⟩
  rw [heq] at h4_mem
  simp only [Set.mem_ofPred_eq] at h4_mem
  omega

private theorem exists_coprime_bezout_centered {M₁ M₂ : ℕ} (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (μ : ℤ) :
    ∃ x y : ℤ, x * (M₁ : ℤ) + y * (M₂ : ℤ) = μ ∧
      -((M₂ : ℤ) / 2) ≤ x ∧ x ≤ -((M₂ : ℤ) / 2) + (M₂ : ℤ) - 1 := by
  have hbez : (M₁ : ℤ) * Nat.gcdA M₁ M₂ + (M₂ : ℤ) * Nat.gcdB M₁ M₂ = 1 := by
    have h := Nat.gcd_eq_gcd_ab M₁ M₂
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let x₀ : ℤ := μ * Nat.gcdA M₁ M₂
  let y₀ : ℤ := μ * Nat.gcdB M₁ M₂
  have hsol₀ : x₀ * (M₁ : ℤ) + y₀ * (M₂ : ℤ) = μ := by
    calc (μ * Nat.gcdA M₁ M₂) * (M₁ : ℤ) + (μ * Nat.gcdB M₁ M₂) * (M₂ : ℤ)
        = μ * ((M₁ : ℤ) * Nat.gcdA M₁ M₂ + (M₂ : ℤ) * Nat.gcdB M₁ M₂) := by ring
      _ = μ := by rw [hbez, mul_one]
  have hM₂_pos : (0 : ℤ) < M₂ := Nat.cast_pos.mpr hM₂
  let a : ℤ := x₀ + (M₂ : ℤ) / 2
  let k : ℤ := -(a / (M₂ : ℤ))
  have hdiv : (M₂ : ℤ) * (a / (M₂ : ℤ)) + a % (M₂ : ℤ) = a := Int.mul_ediv_add_emod a (M₂ : ℤ)
  have hmod0 : 0 ≤ a % (M₂ : ℤ) := Int.emod_nonneg a (ne_of_gt hM₂_pos)
  have hmodlt : a % (M₂ : ℤ) < (M₂ : ℤ) := Int.emod_lt_of_pos a hM₂_pos
  have hk_mul : k * (M₂ : ℤ) = -((M₂ : ℤ) * (a / (M₂ : ℤ))) := by dsimp [k]; ring
  refine ⟨x₀ + k * (M₂ : ℤ), y₀ - k * (M₁ : ℤ), by linear_combination hsol₀, ?_, ?_⟩
  · rw [hk_mul]; dsimp [a] at hdiv hmod0 ⊢; omega
  · rw [hk_mul]; dsimp [a] at hdiv hmodlt ⊢; omega

/-- Sharp lag interval contained in the symmetric cross-difference of the centered co-prime
product subarrays `coprimeProdSubarray₁ N₁ M₁` and `coprimeProdSubarray₂ M₁ M₂`. -/
theorem coprimeProdSubarray_interval_subset_symCrossDiff {M₁ M₂ N₁ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hcop : Nat.Coprime M₁ M₂) (hN₁ : M₂ ≤ N₁) :
    ∀ μ : ℤ, -(((N₁ : ℤ) + 1) * M₁ - ((M₁ : ℤ) / 2) * M₂) ≤ μ →
      μ ≤ ((N₁ : ℤ) + 1) * M₁ - ((M₁ : ℤ) / 2) * M₂ →
      μ ∈ symCrossDiff (coprimeProdSubarray₁ N₁ M₁) (coprimeProdSubarray₂ M₁ M₂) := by
  have hnonneg : ∀ μ : ℤ, 0 ≤ μ → μ ≤ ((N₁ : ℤ) + 1) * M₁ - ((M₁ : ℤ) / 2) * M₂ →
      μ ∈ symCrossDiff (coprimeProdSubarray₁ N₁ M₁) (coprimeProdSubarray₂ M₁ M₂) := by
    intro μ hμ0 hμhi
    rcases exists_coprime_bezout_centered hM₁ hcop.symm μ with ⟨y₀, x₀, hbez, hy_lo, hy_hi⟩
    let y₁ : ℤ := -y₀
    have hsol : x₀ * (M₁ : ℤ) - y₁ * (M₂ : ℤ) = μ := by dsimp [y₁]; linear_combination hbez
    have hM₁_pos : (0 : ℤ) < M₁ := Nat.cast_pos.mpr hM₁
    have hM₂_pos : (0 : ℤ) < M₂ := Nat.cast_pos.mpr hM₂
    have hy₁_lo : -((M₁ : ℤ) / 2) ≤ y₁ := by dsimp [y₁]; omega
    have hy₁_hi : y₁ ≤ (M₁ : ℤ) / 2 := by dsimp [y₁]; omega
    by_cases hx₀_neg : x₀ < 0
    · have hx_pos : 0 ≤ -x₀ := by omega
      have hmul_hi : (-x₀) * (M₁ : ℤ) ≤ ((M₁ : ℤ) / 2) * (M₂ : ℤ) := by
        have h1 : (-x₀) * (M₁ : ℤ) = -μ + (-y₁) * (M₂ : ℤ) := by linear_combination -hsol
        have h2 : (-y₁) * (M₂ : ℤ) ≤ ((M₁ : ℤ) / 2) * (M₂ : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hM₂_pos)
        linarith
      have hmul_N₁ : (-x₀) * (M₁ : ℤ) ≤ (N₁ : ℤ) * (M₁ : ℤ) := by
        calc (-x₀) * (M₁ : ℤ) ≤ ((M₁ : ℤ) / 2) * (M₂ : ℤ) := hmul_hi
          _ ≤ (M₁ : ℤ) * (N₁ : ℤ) :=
            mul_le_mul (by omega) (Nat.cast_le.mpr hN₁) (le_of_lt hM₂_pos) (le_of_lt hM₁_pos)
          _ = (N₁ : ℤ) * (M₁ : ℤ) := mul_comm _ _
      have hx_le : (-x₀).toNat ≤ N₁ := by
        have hmul' : (((-x₀).toNat : ℕ) : ℤ) * (M₁ : ℤ) ≤ (N₁ : ℤ) * (M₁ : ℤ) := by
          simpa [Int.toNat_of_nonneg hx_pos] using hmul_N₁
        exact Nat.cast_le.mp (le_of_mul_le_mul_right hmul' hM₁_pos)
      rw [mem_symCrossDiff_iff]
      refine Or.inr ⟨(-y₁) * (M₂ : ℤ),
        mem_coprimeProdSubarray₂_iff.mpr ⟨-y₁, by omega, by omega, rfl⟩,
        ((-x₀).toNat : ℤ) * (M₁ : ℤ),
        mem_coprimeProdSubarray₁_iff.mpr ⟨(-x₀).toNat, hx_le, rfl⟩, ?_⟩
      rw [Int.toNat_of_nonneg hx_pos]
      linear_combination hsol
    · have hx₀_nonneg : 0 ≤ x₀ := not_lt.mp hx₀_neg
      have hx_mul_hi : x₀ * (M₁ : ℤ) ≤ ((N₁ : ℤ) + 1) * (M₁ : ℤ) := by
        have h1 : x₀ * (M₁ : ℤ) = μ + y₁ * (M₂ : ℤ) := by linear_combination hsol
        have h2 : y₁ * (M₂ : ℤ) ≤ ((M₁ : ℤ) / 2) * (M₂ : ℤ) :=
          mul_le_mul_of_nonneg_right hy₁_hi (le_of_lt hM₂_pos)
        linarith
      have hx₀_le : x₀ ≤ (N₁ : ℤ) + 1 := le_of_mul_le_mul_right hx_mul_hi hM₁_pos
      by_cases hx₀_top : x₀ = (N₁ : ℤ) + 1
      · have hy₁_eq : y₁ = (M₁ : ℤ) / 2 := by
          have h1 : ((N₁ : ℤ) + 1) * (M₁ : ℤ) = μ + y₁ * (M₂ : ℤ) := by
            rw [← hx₀_top]; linear_combination hsol
          have h2 : ((M₁ : ℤ) / 2) * (M₂ : ℤ) ≤ y₁ * (M₂ : ℤ) := by linarith
          exact le_antisymm hy₁_hi (le_of_mul_le_mul_right h2 hM₂_pos)
        let x' : ℤ := x₀ - (M₂ : ℤ)
        let y' : ℤ := y₁ - (M₁ : ℤ)
        have hM₂_le : (M₂ : ℤ) ≤ (N₁ : ℤ) := Nat.cast_le.mpr hN₁
        have hx'_nonneg : 0 ≤ x' := by dsimp [x']; omega
        have hx'_le : x'.toNat ≤ N₁ := by
          rw [← Int.ofNat_le, Int.toNat_of_nonneg hx'_nonneg]; dsimp [x']; omega
        rw [mem_symCrossDiff_iff]
        refine Or.inl ⟨(x'.toNat : ℤ) * (M₁ : ℤ),
          mem_coprimeProdSubarray₁_iff.mpr ⟨x'.toNat, hx'_le, rfl⟩,
          y' * (M₂ : ℤ),
          mem_coprimeProdSubarray₂_iff.mpr ⟨y', by dsimp [y']; omega, by dsimp [y']; omega, rfl⟩,
          ?_⟩
        rw [Int.toNat_of_nonneg hx'_nonneg]; dsimp [x', y']; linear_combination hsol
      · have hx₀_le_N₁ : x₀ ≤ (N₁ : ℤ) := by omega
        have hx₀_nat : x₀.toNat ≤ N₁ := by
          rw [← Int.ofNat_le, Int.toNat_of_nonneg hx₀_nonneg]; exact hx₀_le_N₁
        rw [mem_symCrossDiff_iff]
        refine Or.inl ⟨(x₀.toNat : ℤ) * (M₁ : ℤ),
          mem_coprimeProdSubarray₁_iff.mpr ⟨x₀.toNat, hx₀_nat, rfl⟩,
          y₁ * (M₂ : ℤ), mem_coprimeProdSubarray₂_iff.mpr ⟨y₁, by omega, hy₁_hi, rfl⟩, ?_⟩
        rw [Int.toNat_of_nonneg hx₀_nonneg]; exact hsol
  intro μ hlo hhi
  by_cases hμ0 : 0 ≤ μ
  · exact hnonneg μ hμ0 hhi
  · exact neg_mem_symCrossDiff_iff.mp (hnonneg (-μ) (by omega) (by omega))

/-- Physical-unit (`d : ℝ`) version of `coprimeProdSubarray_interval_subset_symCrossDiff`. -/
theorem scaleReal_coprimeProdSubarray_interval_subset_symCrossDiff (d : ℝ) {M₁ M₂ N₁ : ℕ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hcop : Nat.Coprime M₁ M₂) (hN₁ : M₂ ≤ N₁) :
    scaleReal d {μ : ℤ | -(((N₁ : ℤ) + 1) * M₁ - ((M₁ : ℤ) / 2) * M₂) ≤ μ ∧
        μ ≤ ((N₁ : ℤ) + 1) * M₁ - ((M₁ : ℤ) / 2) * M₂} ⊆
      symCrossDiff (scaleReal d (coprimeProdSubarray₁ N₁ M₁))
        (scaleReal d (coprimeProdSubarray₂ M₁ M₂)) := by
  rw [← scaleReal_symCrossDiff]
  exact scaleReal_mono (fun μ ⟨hlo, hhi⟩ ↦
    coprimeProdSubarray_interval_subset_symCrossDiff hM₁ hM₂ hcop hN₁ μ hlo hhi)

private theorem half_mul_lt_mul_half_succ {M₁ M₂ : ℕ} (hM₂ : 0 < M₂) :
    ((M₂ : ℤ) / 2) * (M₁ : ℤ) < (((M₁ : ℤ) / 2) + 1) * (M₂ : ℤ) := by
  have hM₂_pos : (0 : ℤ) < M₂ := Nat.cast_pos.mpr hM₂
  have h1 : (M₁ : ℤ) ≤ 2 * ((M₁ : ℤ) / 2) + 1 := by omega
  have h2 : 2 * ((M₂ : ℤ) / 2) ≤ (M₂ : ℤ) := by omega
  have h3 : (M₂ : ℤ) / 2 < (M₂ : ℤ) := by omega
  have h4 : 0 ≤ (M₂ : ℤ) / 2 := by omega
  have h5 : 0 ≤ (M₁ : ℤ) / 2 := by omega
  calc ((M₂ : ℤ) / 2) * (M₁ : ℤ)
      ≤ ((M₂ : ℤ) / 2) * (2 * ((M₁ : ℤ) / 2) + 1) := mul_le_mul_of_nonneg_left h1 h4
    _ = (2 * ((M₂ : ℤ) / 2)) * ((M₁ : ℤ) / 2) + (M₂ : ℤ) / 2 := by ring
    _ ≤ (M₂ : ℤ) * ((M₁ : ℤ) / 2) + (M₂ : ℤ) / 2 := by
      linarith [mul_le_mul_of_nonneg_right h2 h5]
    _ < (M₂ : ℤ) * ((M₁ : ℤ) / 2) + (M₂ : ℤ) := by linarith
    _ = (((M₁ : ℤ) / 2) + 1) * (M₂ : ℤ) := by ring

private theorem coprime_rect_cover_aux {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) {Y : ℕ} (hY : M₁ / 2 ≤ Y)
    (T : Set ℤ) (hsym : ∀ z ∈ T, -z ∈ T)
    (hrect : ∀ x y : ℤ, -((M₂ : ℤ) / 2) ≤ x → x ≤ (M₂ : ℤ) / 2 →
      0 ≤ y → y ≤ (Y : ℤ) → x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈ T)
    (s : ℤ) (hs : s = 1 ∨ (s = 0 ∧ M₂ % 2 = 0 ∧ M₁ ≤ Y + 1)) (μ : ℤ)
    (hμ : |μ| ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) - s) :
    μ ∈ T := by
  have hnonneg : ∀ ν : ℤ, 0 ≤ ν →
      ν ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) - s → ν ∈ T := by
    intro ν hν0 hνhi
    rcases exists_coprime_bezout_centered hM₂ hcop ν with ⟨x, y, hsol, hx_lo, hx_hi⟩
    have hM₁_pos : (0 : ℤ) < M₁ := Nat.cast_pos.mpr hM₁
    have hM₂_pos : (0 : ℤ) < M₂ := Nat.cast_pos.mpr hM₂
    have hx_hi' : x ≤ (M₂ : ℤ) / 2 := by omega
    by_cases hy0 : 0 ≤ y
    · have hy_mul : y * (M₂ : ℤ) ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - s := by
        have h1 : y * (M₂ : ℤ) = ν - x * (M₁ : ℤ) := by linear_combination hsol
        have h2 : (-x) * (M₁ : ℤ) ≤ ((M₂ : ℤ) / 2) * (M₁ : ℤ) :=
          mul_le_mul_of_nonneg_right (by omega) (le_of_lt hM₁_pos)
        linarith
      rcases hs with rfl | ⟨rfl, heven, hY_strong⟩
      · have hy_lt : y < (Y : ℤ) + 1 := lt_of_mul_lt_mul_right (by linarith) (le_of_lt hM₂_pos)
        rw [← hsol]; exact hrect x y hx_lo hx_hi' hy0 (by omega)
      · have hy_le : y ≤ (Y : ℤ) + 1 := le_of_mul_le_mul_right (by linarith) hM₂_pos
        by_cases hy_top : y = (Y : ℤ) + 1
        · have hx_eq : x = -((M₂ : ℤ) / 2) := by
            have h1 : ((Y : ℤ) + 1) * (M₂ : ℤ) = ν - x * (M₁ : ℤ) := by
              rw [← hy_top]; linear_combination hsol
            have h2 : ((M₂ : ℤ) / 2) * (M₁ : ℤ) ≤ (-x) * (M₁ : ℤ) := by linarith
            have h3 : (M₂ : ℤ) / 2 ≤ -x := le_of_mul_le_mul_right h2 hM₁_pos
            omega
          let x' : ℤ := x + (M₂ : ℤ)
          let y' : ℤ := y - (M₁ : ℤ)
          have hY_cast : (M₁ : ℤ) ≤ (Y : ℤ) + 1 := by exact_mod_cast hY_strong
          have hx'_eq : x' = (M₂ : ℤ) / 2 := by dsimp [x']; omega
          have hy'_lo : 0 ≤ y' := by dsimp [y']; omega
          have hy'_hi : y' ≤ (Y : ℤ) := by dsimp [y']; omega
          rw [← (by dsimp [x', y']; linear_combination hsol : x' * (M₁ : ℤ) + y' * (M₂ : ℤ) = ν)]
          exact hrect x' y' (by omega) (by omega) hy'_lo hy'_hi
        · rw [← hsol]; exact hrect x y hx_lo hx_hi' hy0 (by omega)
    · have hneg_y_mul : (-y) * (M₂ : ℤ) < (((M₁ : ℤ) / 2) + 1) * (M₂ : ℤ) := by
        have h1 : (-y) * (M₂ : ℤ) = x * (M₁ : ℤ) - ν := by linear_combination -hsol
        have h2 : x * (M₁ : ℤ) ≤ ((M₂ : ℤ) / 2) * (M₁ : ℤ) :=
          mul_le_mul_of_nonneg_right hx_hi' (le_of_lt hM₁_pos)
        linarith [half_mul_lt_mul_half_succ (M₁ := M₁) hM₂]
      have hneg_y_lt : (-y) < ((M₁ : ℤ) / 2) + 1 :=
        lt_of_mul_lt_mul_right hneg_y_mul (le_of_lt hM₂_pos)
      have hY_cast : (M₁ : ℤ) / 2 ≤ (Y : ℤ) := by exact_mod_cast hY
      have hmem_neg : (-x) * (M₁ : ℤ) + (-y) * (M₂ : ℤ) ∈ T :=
        hrect (-x) (-y) (by omega) (by omega) (by omega) (by omega)
      rw [(by linear_combination -hsol : (-x) * (M₁ : ℤ) + (-y) * (M₂ : ℤ) = -ν)] at hmem_neg
      simpa using hsym (-ν) hmem_neg
  rcases abs_le.mp hμ with ⟨hlo, hhi⟩
  by_cases hμ0 : 0 ≤ μ
  · exact hnonneg μ hμ0 hhi
  · simpa using hsym (-μ) (hnonneg (-μ) (by omega) (by omega))

/-- General Bézout rectangle-covering lemma for symmetric sets `T : Set ℤ` containing
`{x * M₁ + y * M₂ | -⌊M₂/2⌋ ≤ x ≤ ⌊M₂/2⌋, 0 ≤ y ≤ Y}` under `Nat.Coprime M₁ M₂` and
`M₁ / 2 ≤ Y`. -/
theorem coprime_rect_cover {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) {Y : ℕ} (hY : M₁ / 2 ≤ Y)
    (T : Set ℤ) (hsym : ∀ z ∈ T, -z ∈ T)
    (hrect : ∀ x y : ℤ, -((M₂ : ℤ) / 2) ≤ x → x ≤ (M₂ : ℤ) / 2 →
      0 ≤ y → y ≤ (Y : ℤ) → x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈ T)
    (μ : ℤ) (hμ : |μ| ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) - 1) :
    μ ∈ T :=
  coprime_rect_cover_aux hM₁ hM₂ hcop hY T hsym hrect 1 (Or.inl rfl) μ hμ

/-- Sharp even-`M₂` endpoint refinement of `coprime_rect_cover`: when `M₂ % 2 = 0` and
`M₁ ≤ Y + 1`, the full bound `|μ| ≤ (Y + 1) M₂ - (M₂ / 2) M₁` (without `- 1`) is covered. -/
theorem coprime_rect_cover_of_even {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) (heven : M₂ % 2 = 0) {Y : ℕ} (hY : M₁ ≤ Y + 1)
    (T : Set ℤ) (hsym : ∀ z ∈ T, -z ∈ T)
    (hrect : ∀ x y : ℤ, -((M₂ : ℤ) / 2) ≤ x → x ≤ (M₂ : ℤ) / 2 →
      0 ≤ y → y ≤ (Y : ℤ) → x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈ T)
    (μ : ℤ) (hμ : |μ| ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ)) :
    μ ∈ T :=
  coprime_rect_cover_aux hM₁ hM₂ hcop (by omega) T hsym hrect 0
    (Or.inr ⟨rfl, heven, hY⟩) μ (by simpa using hμ)

/-- Unified parity-aware rectangle-covering bound combining `coprime_rect_cover` and
`coprime_rect_cover_of_even`. -/
theorem coprime_rect_cover_sharp {M₁ M₂ : ℕ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hcop : Nat.Coprime M₁ M₂) {Y : ℕ} (hY : M₁ ≤ Y + 1)
    (T : Set ℤ) (hsym : ∀ z ∈ T, -z ∈ T)
    (hrect : ∀ x y : ℤ, -((M₂ : ℤ) / 2) ≤ x → x ≤ (M₂ : ℤ) / 2 →
      0 ≤ y → y ≤ (Y : ℤ) → x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈ T)
    (μ : ℤ)
    (hμ : |μ| ≤ ((Y : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) -
      (if M₂ % 2 = 0 then 0 else 1)) :
    μ ∈ T :=
  coprime_rect_cover_aux hM₁ hM₂ hcop (by omega) T hsym hrect
    (if M₂ % 2 = 0 then 0 else 1)
    (by split_ifs with h <;> [exact Or.inr ⟨rfl, h, hY⟩; exact Or.inl rfl]) μ hμ

end Papers.arxiv_2108_10425
