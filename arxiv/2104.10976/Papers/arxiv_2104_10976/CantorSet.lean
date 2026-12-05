module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Knutsen, "Daubechies' time-frequency
   localization operator on Cantor type sets II", arXiv:2104.10976v1,
   https://arxiv.org/abs/2104.10976v1, DOI: https://doi.org/10.1016/j.jfa.2022.109412. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Data.Finset.Interval
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2104_10976.GammaDensity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.MeasureTheory.Group.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Order.Filter.Finite

/-!
# Generalized Cantor Sets and Weak Subadditivity

This module formalizes generalized Cantor sets and weak subadditivity for Helge Knutsen,
"Daubechies' time-frequency localization operator on Cantor type sets II" (`arXiv:2104.10976`),
entirely under standard Lean axioms:

1. Canonical and reverse-canonical alphabets, nested indexed and fixed generalized Cantor sets
   (discrete, continuous, and radial), and the Cantor function.
2. Weak subadditivity of the Cantor function and cumulative-measure comparison against canonical
   alphabets for both fixed and nested indexed Cantor sets.
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2104_10976

public section

private lemma volume_real_smul {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) :
    volume.real (c • S) = c * volume.real S := by
  have h := Measure.addHaar_smul_of_nonneg (μ := volume) hc S
  simp [Measure.real, h, Module.finrank_self, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-! ### 1. Alphabets, Nested Indexed and Fixed Generalized Cantor Sets -/

/-- The canonical alphabet `{0, 1, ..., k - 1}` of size `k`. -/
def canonicalAlphabet (k : ℕ) : Finset ℕ := Finset.range k

theorem canonicalAlphabet_def : canonicalAlphabet = Finset.range := by rfl

@[simp]
theorem mem_canonicalAlphabet {k a : ℕ} : a ∈ canonicalAlphabet k ↔ a < k := by
  exact Finset.mem_range

@[simp]
theorem card_canonicalAlphabet (k : ℕ) : (canonicalAlphabet k).card = k := by
  exact Finset.card_range k

theorem canonicalAlphabet_subset_range {k M : ℕ} (hk : k ≤ M) :
    canonicalAlphabet k ⊆ Finset.range M := by
  exact Finset.range_mono hk

/-- The reverse canonical alphabet `{M - k, ..., M - 1}` of size `k ≤ M`. -/
def reverseCanonicalAlphabet (M k : ℕ) : Finset ℕ := Finset.Ico (M - k) M

theorem reverseCanonicalAlphabet_def :
    reverseCanonicalAlphabet = fun M k ↦ Finset.Ico (M - k) M := by rfl

@[simp]
theorem mem_reverseCanonicalAlphabet {M k a : ℕ} :
    a ∈ reverseCanonicalAlphabet M k ↔ M - k ≤ a ∧ a < M := by
  exact Finset.mem_Ico

theorem card_reverseCanonicalAlphabet {M k : ℕ} (hk : k ≤ M) :
    (reverseCanonicalAlphabet M k).card = k := by
  rw [reverseCanonicalAlphabet_def, Nat.card_Ico]; omega

theorem reverseCanonicalAlphabet_subset_range (M k : ℕ) :
    reverseCanonicalAlphabet M k ⊆ Finset.range M := fun _ ha ↦
  Finset.mem_range.mpr (mem_reverseCanonicalAlphabet.mp ha).2

/-- The `n`-iterate nested indexed discrete Cantor set with varying bases `M` and alphabets `A`. -/
def indexedDiscreteCantorSet : ℕ → (ℕ → ℕ) → (ℕ → Finset ℕ) → Finset ℕ
  | 0, _, _ => {0}
  | n + 1, M, A =>
      (indexedDiscreteCantorSet n M A).biUnion fun x ↦ (A n).image fun a ↦ M n * x + a

@[simp]
theorem indexedDiscreteCantorSet_zero (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedDiscreteCantorSet 0 M A = {0} := by rfl

theorem indexedDiscreteCantorSet_succ (n : ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedDiscreteCantorSet (n + 1) M A =
      (indexedDiscreteCantorSet n M A).biUnion fun x ↦ (A n).image fun a ↦ M n * x + a := by rfl

private lemma prod_Ioi_castSucc {n : ℕ} (M : ℕ → ℕ) (j : Fin n) :
    ∏ l ∈ Finset.Ioi (j.castSucc), M l = (∏ l ∈ Finset.Ioi j, M l) * M n := by
  have hset : Finset.Ioi (j.castSucc) =
      insert (Fin.last n) ((Finset.Ioi j).map Fin.castSuccEmb) := by
    ext l
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun i ↦ ?_) l
    · simp [Fin.castSucc_lt_last]
    · simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_ne_last, false_or]
      exact ⟨fun h ↦ ⟨i, h, rfl⟩, fun ⟨k, hk, hEq⟩ ↦ Fin.castSucc_injective n hEq ▸ hk⟩
  rw [hset, Finset.prod_insert (by simp), Finset.prod_map]
  simp [mul_comm]

theorem mem_indexedDiscreteCantorSet_iff {n : ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ} {y : ℕ} :
    y ∈ indexedDiscreteCantorSet n M A ↔
      ∃ a : Fin n → ℕ, (∀ j : Fin n, a j ∈ A j) ∧
        y = ∑ j : Fin n, a j * ∏ l ∈ Finset.Ioi j, M l := by
  induction n generalizing y with
  | zero =>
    simp only [indexedDiscreteCantorSet_zero, Finset.mem_singleton, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ⟨fun hy ↦ ⟨Fin.elim0, fun j ↦ j.elim0, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  | succ n ih =>
    rw [indexedDiscreteCantorSet_succ, Finset.mem_biUnion]
    have hlast : Finset.Ioi (Fin.last n) = ∅ := by ext l; simp [Fin.le_last]
    constructor
    · rintro ⟨x, hx, hy⟩
      rcases Finset.mem_image.mp hy with ⟨aₙ, haₙ, rfl⟩
      rcases ih.mp hx with ⟨a, ha, rfl⟩
      refine ⟨Fin.snoc a aₙ,
        fun j ↦ Fin.lastCases (by simpa using haₙ) (fun i ↦ by simpa using ha i) j, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hlast, Finset.prod_empty, mul_one,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [prod_Ioi_castSucc]; ring
    · rintro ⟨a, ha, rfl⟩
      refine ⟨∑ j : Fin n, a j.castSucc * ∏ l ∈ Finset.Ioi j, M l,
        ih.mpr ⟨fun j ↦ a j.castSucc, fun j ↦ ha _, rfl⟩, Finset.mem_image.mpr ⟨a (Fin.last n),
          ha _, ?_⟩⟩
      rw [Fin.sum_univ_castSucc]
      simp only [hlast, Finset.prod_empty, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [prod_Ioi_castSucc]; ring

private lemma sum_biUnion_mul_add {α : Type*} [AddCommMonoid α] {S A : Finset ℕ} {M : ℕ}
    (hA : A ⊆ Finset.range M) (f : ℕ → α) :
    ∑ y ∈ S.biUnion (fun x ↦ A.image fun a ↦ M * x + a), f y =
      ∑ x ∈ S, ∑ a ∈ A, f (M * x + a) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have hAe : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    have hbi : (S.biUnion fun x ↦ A.image fun a ↦ 0 * x + a) = ∅ := by ext; simp [hAe]
    rw [hbi, hAe]; simp
  · rw [Finset.sum_biUnion]
    · exact Finset.sum_congr rfl fun x _ ↦
        Finset.sum_image fun _ _ _ _ h ↦ Nat.add_left_cancel h
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro y hy₁ hy₂
      rcases Finset.mem_image.mp hy₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨a₂, ha₂, hEq⟩
      have hdiv : (M * x₁ + a₁) / M = (M * x₂ + a₂) / M := congrArg (· / M) hEq.symm
      rw [Nat.mul_add_div hM, Nat.mul_add_div hM,
        Nat.div_eq_of_lt (Finset.mem_range.mp (hA ha₁)),
        Nat.div_eq_of_lt (Finset.mem_range.mp (hA ha₂)), add_zero, add_zero] at hdiv
      exact hne hdiv

private lemma card_biUnion_mul_add {S A : Finset ℕ} {M : ℕ} (hA : A ⊆ Finset.range M) :
    (S.biUnion fun x ↦ A.image fun a ↦ M * x + a).card = S.card * A.card := by
  simpa using sum_biUnion_mul_add (S := S) hA (fun _ ↦ (1 : ℕ))

theorem sum_indexedDiscreteCantorSet_succ {α : Type*} [AddCommMonoid α] (n : ℕ)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hA : A n ⊆ Finset.range (M n)) (f : ℕ → α) :
    ∑ y ∈ indexedDiscreteCantorSet (n + 1) M A, f y =
      ∑ x ∈ indexedDiscreteCantorSet n M A, ∑ a ∈ A n, f (M n * x + a) := by
  rw [indexedDiscreteCantorSet_succ, sum_biUnion_mul_add hA]

theorem card_indexedDiscreteCantorSet (n : ℕ) {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    (indexedDiscreteCantorSet n M A).card = ∏ j ∈ Finset.range n, (A j).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [indexedDiscreteCantorSet_succ, card_biUnion_mul_add (hA n (Nat.lt_succ_self n)),
      ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)), Finset.prod_range_succ]

theorem lt_prod_of_mem_indexedDiscreteCantorSet {n : ℕ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hA : ∀ j < n, A j ⊆ Finset.range (M j)) {x : ℕ}
    (hx : x ∈ indexedDiscreteCantorSet n M A) :
    x < ∏ j ∈ Finset.range n, M j := by
  induction n generalizing x with
  | zero => simp only [indexedDiscreteCantorSet_zero, Finset.mem_singleton] at hx; simp [hx]
  | succ n ih =>
    rw [indexedDiscreteCantorSet_succ, Finset.mem_biUnion] at hx
    rcases hx with ⟨x', hx', hy⟩
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hxlt : x' < ∏ j ∈ Finset.range n, M j := ih (fun j hj ↦ hA j (Nat.lt_succ_of_lt hj)) hx'
    have halt : a < M n := Finset.mem_range.mp (hA n (Nat.lt_succ_self n) ha)
    calc M n * x' + a < M n * x' + M n := Nat.add_lt_add_left halt _
      _ = M n * (x' + 1) := by ring
      _ ≤ M n * ∏ j ∈ Finset.range n, M j := Nat.mul_le_mul_left (M n) hxlt
      _ = ∏ j ∈ Finset.range (n + 1), M j := by rw [Finset.prod_range_succ, mul_comm]

/-- The `n`-iterate discrete Cantor set in base `M` with alphabet `A`. -/
def discreteCantorSet (n M : ℕ) (A : Finset ℕ) : Finset ℕ :=
  indexedDiscreteCantorSet n (fun _ ↦ M) (fun _ ↦ A)

theorem indexedDiscreteCantorSet_const (n M₀ : ℕ) (A₀ : Finset ℕ) :
    indexedDiscreteCantorSet n (fun _ ↦ M₀) (fun _ ↦ A₀) = discreteCantorSet n M₀ A₀ := by rfl

@[simp]
theorem discreteCantorSet_zero (M : ℕ) (A : Finset ℕ) : discreteCantorSet 0 M A = {0} := by rfl

theorem discreteCantorSet_succ_fine (n M : ℕ) (A : Finset ℕ) :
    discreteCantorSet (n + 1) M A =
      (discreteCantorSet n M A).biUnion fun x ↦ A.image fun a ↦ M * x + a := by rfl

theorem mem_discreteCantorSet_iff {n M : ℕ} {A : Finset ℕ} {y : ℕ} :
    y ∈ discreteCantorSet n M A ↔
      ∃ a : Fin n → ℕ, (∀ j, a j ∈ A) ∧ y = ∑ j : Fin n, a j * M ^ (j : ℕ) := by
  induction n generalizing y with
  | zero =>
    simp only [discreteCantorSet_zero, Finset.mem_singleton, Finset.univ_eq_empty,
      Finset.sum_empty]
    exact ⟨fun hy ↦ ⟨Fin.elim0, fun j ↦ j.elim0, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
  | succ n ih =>
    rw [discreteCantorSet_succ_fine, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hy⟩
      rcases Finset.mem_image.mp hy with ⟨a₀, ha₀, rfl⟩
      rcases ih.mp hx with ⟨a, ha, rfl⟩
      refine ⟨Fin.cons a₀ a, fun j ↦ Fin.cases ha₀ (fun i ↦ ha i) j, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one,
        Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rintro ⟨a, ha, rfl⟩
      refine ⟨∑ i : Fin n, a i.succ * M ^ (i : ℕ), ih.mpr ⟨fun i ↦ a i.succ, fun i ↦ ha _, rfl⟩,
        Finset.mem_image.mpr ⟨a 0, ha 0, ?_⟩⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem discreteCantorSet_succ_coarse (n M : ℕ) (A : Finset ℕ) :
    discreteCantorSet (n + 1) M A =
      (discreteCantorSet n M A).biUnion fun x ↦ A.image fun a ↦ x + a * M ^ n := by
  ext y
  rw [mem_discreteCantorSet_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨∑ i : Fin n, a i.castSucc * M ^ (i : ℕ),
      mem_discreteCantorSet_iff.mpr ⟨fun i ↦ a i.castSucc, fun i ↦ ha _, rfl⟩,
      Finset.mem_image.mpr ⟨a (Fin.last n), ha _, by rw [Fin.sum_univ_castSucc]; simp⟩⟩
  · rintro ⟨x, hx, hy⟩
    rcases Finset.mem_image.mp hy with ⟨aₙ, haₙ, rfl⟩
    rcases mem_discreteCantorSet_iff.mp hx with ⟨a, ha, rfl⟩
    refine ⟨Fin.snoc a aₙ,
      fun j ↦ Fin.lastCases (by simpa using haₙ) (fun i ↦ by simpa using ha i) j,
      by rw [Fin.sum_univ_castSucc]; simp⟩

theorem card_discreteCantorSet (n M : ℕ) {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    (discreteCantorSet n M A).card = A.card ^ n := by
  rw [← indexedDiscreteCantorSet_const]
  simpa using card_indexedDiscreteCantorSet n (M := fun _ ↦ M) (A := fun _ ↦ A) (fun _ _ ↦ hA)

theorem lt_pow_of_mem_discreteCantorSet {n M : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.range M)
    {x : ℕ} (hx : x ∈ discreteCantorSet n M A) : x < M ^ n := by
  simpa using lt_prod_of_mem_indexedDiscreteCantorSet (M := fun _ ↦ M) (A := fun _ ↦ A)
    (fun _ _ ↦ hA) hx

private lemma pairwiseDisjoint_Ioc_blocks (S : Finset ℕ) {h : ℝ} (hh : 0 < h) :
    Set.PairwiseDisjoint (S : Set ℕ) (fun x ↦ Set.Ioc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) := by
  intro x _ y _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro t htx hty
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((x : ℝ) + 1) * h ≤ (y : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
    linarith [htx.2, hty.1]
  · have hle : ((y : ℝ) + 1) * h ≤ (x : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
    linarith [hty.2, htx.1]

private lemma setIntegral_biUnion_blocks (S : Finset ℕ) {h : ℝ} (hh : 0 ≤ h) {f : ℝ → ℝ}
    (hf : IntegrableOn f (⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) volume) :
    ∫ r in ⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h), f r =
      ∑ x ∈ S, ∫ r in ((x : ℝ) * h)..(((x : ℝ) + 1) * h), f r := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · have hsub : (⋃ x ∈ S, Set.Icc ((x : ℝ) * 0) (((x : ℝ) + 1) * 0)) ⊆ ({0} : Set ℝ) := by simp
    have hvol0 : volume (⋃ x ∈ S, Set.Icc ((x : ℝ) * 0) (((x : ℝ) + 1) * 0)) = 0 :=
      measure_mono_null hsub (by simp)
    rw [Measure.restrict_eq_zero.mpr hvol0]; simp
  · have hae : (⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) =ᵐ[volume]
        (⋃ x ∈ S, Set.Ioc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) :=
      Finset.eventuallyEqSet_iUnion S fun _ _ ↦ Ioc_ae_eq_Icc.symm
    have hf' : IntegrableOn f (⋃ x ∈ S, Set.Ioc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) volume :=
      hf.congr_set_ae hae.symm
    rw [setIntegral_congr_set hae,
      integral_biUnion_finset S (fun _ _ ↦ measurableSet_Ioc)
        (pairwiseDisjoint_Ioc_blocks S hhpos)
        (fun x hx ↦ hf'.mono_set (Set.subset_iUnion₂_of_subset x hx Set.Subset.rfl))]
    exact Finset.sum_congr rfl fun x _ ↦ (intervalIntegral.integral_of_le (by linarith)).symm

private lemma volume_biUnion_blocks (S : Finset ℕ) {h : ℝ} (hh : 0 ≤ h) :
    volume (⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) =
      (S.card : ENNReal) * ENNReal.ofReal h := by
  rcases eq_or_lt_of_le hh with rfl | hhpos
  · have hsub : (⋃ x ∈ S, Set.Icc ((x : ℝ) * 0) (((x : ℝ) + 1) * 0)) ⊆ ({0} : Set ℝ) := by simp
    rw [measure_mono_null hsub (by simp)]; simp
  · have hae : (⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) =ᵐ[volume]
        (⋃ x ∈ S, Set.Ioc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) :=
      Finset.eventuallyEqSet_iUnion S fun _ _ ↦ Ioc_ae_eq_Icc.symm
    rw [measure_congr hae,
      measure_biUnion_finset (pairwiseDisjoint_Ioc_blocks S hhpos) (fun _ _ ↦ measurableSet_Ioc)]
    simp [Real.volume_Ioc, add_mul, one_mul]

private lemma smul_biUnion_blocks (S : Finset ℕ) {c h : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ h) :
    c • (⋃ x ∈ S, Set.Icc ((x : ℝ) * h) (((x : ℝ) + 1) * h)) =
      ⋃ x ∈ S, Set.Icc ((x : ℝ) * (c * h)) (((x : ℝ) + 1) * (c * h)) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_iUnion, Set.mem_Icc, exists_prop, smul_eq_mul]
  constructor
  · rintro ⟨t, ⟨x, hx, h1, h2⟩, rfl⟩; exact ⟨x, hx, by nlinarith, by nlinarith⟩
  · rintro ⟨x, hx, h1, h2⟩
    rcases eq_or_lt_of_le hc with rfl | hcpos
    · have hy0 : y = 0 := le_antisymm (by simpa using h2) (by simpa using h1)
      exact ⟨(x : ℝ) * h, ⟨x, hx, le_rfl, by nlinarith⟩, by simp [hy0]⟩
    · exact ⟨y / c, ⟨x, hx, (le_div_iff₀ hcpos).mpr (by linarith),
        (div_le_iff₀ hcpos).mpr (by linarith)⟩, mul_div_cancel₀ y hcpos.ne'⟩

/-- The `n`-iterate nested indexed continuous Cantor set in `[0, R]`. -/
noncomputable def indexedCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) : Set ℝ :=
  ⋃ x ∈ indexedDiscreteCantorSet n M A,
    Set.Icc ((x : ℝ) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))
      (((x : ℝ) + 1) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))

theorem indexedCantorSet_def (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedCantorSet n R M A =
      ⋃ x ∈ indexedDiscreteCantorSet n M A,
        Set.Icc ((x : ℝ) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))
          (((x : ℝ) + 1) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹)) := by rfl

theorem indexedCantorSet_zero (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedCantorSet 0 R M A = Set.Icc 0 R := by simp [indexedCantorSet_def]

theorem measurableSet_indexedCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    MeasurableSet (indexedCantorSet n R M A) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc

theorem indexedCantorSet_subset_Icc (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {M : ℕ → ℕ}
    {A : ℕ → Finset ℕ} (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    indexedCantorSet n R M A ⊆ Set.Icc 0 R := by
  rintro r hr
  simp only [indexedCantorSet_def, Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
  rcases hr with ⟨x, hx, h1, h2⟩
  have hlt : x < ∏ j ∈ Finset.range n, M j := lt_prod_of_mem_indexedDiscreteCantorSet hA hx
  have hprod : (0 : ℝ) < ∏ j ∈ Finset.range n, (M j : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast (Nat.zero_le x).trans_lt hlt
  have hx1 : ((x : ℝ) + 1) ≤ ∏ j ∈ Finset.range n, (M j : ℝ) := by
    rw [← Nat.cast_prod]; exact_mod_cast hlt
  refine ⟨le_trans (by positivity) h1, h2.trans ?_⟩
  calc ((x : ℝ) + 1) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹)
      ≤ (∏ j ∈ Finset.range n, (M j : ℝ)) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹) := by
        gcongr
    _ = R := by field_simp [hprod.ne']

theorem indexedCantorSet_scale (n : ℕ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R)
    (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    c • indexedCantorSet n R M A = indexedCantorSet n (c * R) M A := by
  simpa [indexedCantorSet_def, mul_assoc] using
    smul_biUnion_blocks (indexedDiscreteCantorSet n M A) hc (by positivity)

theorem setIntegral_indexedCantorSet_eq_sum (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (M : ℕ → ℕ) (A : ℕ → Finset ℕ) {f : ℝ → ℝ}
    (hf : IntegrableOn f (indexedCantorSet n R M A) volume) :
    ∫ r in indexedCantorSet n R M A, f r =
      ∑ x ∈ indexedDiscreteCantorSet n M A,
        ∫ r in ((x : ℝ) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹))..
          (((x : ℝ) + 1) * (R * (∏ j ∈ Finset.range n, (M j : ℝ))⁻¹)), f r :=
  setIntegral_biUnion_blocks (indexedDiscreteCantorSet n M A) (by positivity) hf

theorem volume_real_indexedCantorSet (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ} (hA : ∀ j < n, A j ⊆ Finset.range (M j)) :
    volume.real (indexedCantorSet n R M A) =
      (∏ j ∈ Finset.range n, ((A j).card : ℝ) / (M j : ℝ)) * R := by
  rw [Measure.real, indexedCantorSet_def, volume_biUnion_blocks _ (by positivity),
    card_indexedDiscreteCantorSet n hA, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.toReal_ofReal (by positivity),
    Nat.cast_prod, Finset.prod_div_distrib, div_eq_mul_inv]
  ring

theorem indexedCantorSet_succ_eq_biUnion (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedCantorSet (n + 1) R M A =
      ⋃ x ∈ indexedDiscreteCantorSet n M A, ⋃ a ∈ A n,
        Set.Icc (((M n * x + a : ℕ) : ℝ) * (R * (∏ j ∈ Finset.range (n + 1), (M j : ℝ))⁻¹))
          ((((M n * x + a : ℕ) : ℝ) + 1) *
            (R * (∏ j ∈ Finset.range (n + 1), (M j : ℝ))⁻¹)) := by
  ext r; simp [indexedCantorSet_def, indexedDiscreteCantorSet_succ]

/-- The `n`-iterate continuous Cantor set in `[0, R]` with base `M` and alphabet `A`. -/
noncomputable def cantorSet (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) : Set ℝ :=
  indexedCantorSet n R (fun _ ↦ M) (fun _ ↦ A)

theorem indexedCantorSet_const (n : ℕ) (R : ℝ) (M₀ : ℕ) (A₀ : Finset ℕ) :
    indexedCantorSet n R (fun _ ↦ M₀) (fun _ ↦ A₀) = cantorSet n R M₀ A₀ := by rfl

theorem cantorSet_def (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    cantorSet n R M A =
      ⋃ x ∈ discreteCantorSet n M A,
        Set.Icc ((x : ℝ) * (R * ((M : ℝ) ^ n)⁻¹)) (((x : ℝ) + 1) * (R * ((M : ℝ) ^ n)⁻¹)) := by
  simp [cantorSet, indexedCantorSet_def, indexedDiscreteCantorSet_const]

theorem measurableSet_cantorSet (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    MeasurableSet (cantorSet n R M A) :=
  measurableSet_indexedCantorSet n R (fun _ ↦ M) (fun _ ↦ A)

theorem cantorSet_zero (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    cantorSet 0 R M A = Set.Icc 0 R :=
  indexedCantorSet_zero R (fun _ ↦ M) (fun _ ↦ A)

theorem cantorSet_subset_Icc (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {M : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Finset.range M) : cantorSet n R M A ⊆ Set.Icc 0 R :=
  indexedCantorSet_subset_Icc n hR (fun _ _ ↦ hA)

theorem cantorSet_scale (n : ℕ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (M : ℕ) (A : Finset ℕ) :
    c • cantorSet n R M A = cantorSet n (c * R) M A :=
  indexedCantorSet_scale n hc hR (fun _ ↦ M) (fun _ ↦ A)

theorem setIntegral_cantorSet_eq_sum (n : ℕ) {R : ℝ} (hR : 0 ≤ R) (M : ℕ) (A : Finset ℕ)
    {f : ℝ → ℝ} (hf : IntegrableOn f (cantorSet n R M A) volume) :
    ∫ r in cantorSet n R M A, f r =
      ∑ x ∈ discreteCantorSet n M A,
        ∫ r in ((x : ℝ) * (R * ((M : ℝ) ^ n)⁻¹))..
          (((x : ℝ) + 1) * (R * ((M : ℝ) ^ n)⁻¹)), f r := by
  rw [← indexedCantorSet_const] at hf ⊢
  simpa [indexedDiscreteCantorSet_const] using
    setIntegral_indexedCantorSet_eq_sum n hR (fun _ ↦ M) (fun _ ↦ A) hf

theorem volume_cantorSet (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {M : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    volume (cantorSet n R M A) = ENNReal.ofReal (((A.card : ℝ) / (M : ℝ)) ^ n * R) := by
  rw [cantorSet_def, volume_biUnion_blocks _ (by positivity), card_discreteCantorSet n M hA,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; simp only [Nat.cast_pow, div_eq_mul_inv]; ring

theorem volume_real_cantorSet (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {M : ℕ}
    {A : Finset ℕ} (hA : A ⊆ Finset.range M) :
    volume.real (cantorSet n R M A) = ((A.card : ℝ) / (M : ℝ)) ^ n * R := by
  rw [Measure.real, volume_cantorSet n hR hA, ENNReal.toReal_ofReal (by positivity)]

theorem cantorSet_succ_eq_biUnion (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    cantorSet (n + 1) R M A =
      ⋃ x ∈ discreteCantorSet n M A, ⋃ a ∈ A,
        Set.Icc (((M * x + a : ℕ) : ℝ) * (R * ((M : ℝ) ^ (n + 1))⁻¹))
          ((((M * x + a : ℕ) : ℝ) + 1) * (R * ((M : ℝ) ^ (n + 1))⁻¹)) := by
  ext r; simp [cantorSet_def, discreteCantorSet_succ_fine]

/-- The `n`-iterate spherically symmetric (radial) indexed Cantor set in `ℝ²`. -/
def indexedRadialCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ∈ indexedCantorSet n (R ^ 2) M A}

theorem indexedRadialCantorSet_def (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedRadialCantorSet n R M A =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ∈ indexedCantorSet n (R ^ 2) M A} := by rfl

@[simp]
theorem mem_indexedRadialCantorSet {n : ℕ} {R : ℝ} {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    {p : ℝ × ℝ} :
    p ∈ indexedRadialCantorSet n R M A ↔
      p.1 ^ 2 + p.2 ^ 2 ∈ indexedCantorSet n (R ^ 2) M A := by rfl

theorem measurableSet_indexedRadialCantorSet (n : ℕ) (R : ℝ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    MeasurableSet (indexedRadialCantorSet n R M A) :=
  (measurableSet_indexedCantorSet n (R ^ 2) M A).preimage
    (show Continuous fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2 by fun_prop).measurable

/-- The `n`-iterate spherically symmetric (radial) Cantor set in `ℝ²`. -/
def radialCantorSet (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) : Set (ℝ × ℝ) :=
  indexedRadialCantorSet n R (fun _ ↦ M) (fun _ ↦ A)

theorem radialCantorSet_def (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    radialCantorSet n R M A = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ∈ cantorSet n (R ^ 2) M A} := by rfl

@[simp]
theorem mem_radialCantorSet {n : ℕ} {R : ℝ} {M : ℕ} {A : Finset ℕ} {p : ℝ × ℝ} :
    p ∈ radialCantorSet n R M A ↔ p.1 ^ 2 + p.2 ^ 2 ∈ cantorSet n (R ^ 2) M A := by rfl

theorem measurableSet_radialCantorSet (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) :
    MeasurableSet (radialCantorSet n R M A) :=
  measurableSet_indexedRadialCantorSet n R (fun _ ↦ M) (fun _ ↦ A)

/-- The Cantor function `G_{n, R, M, A}(x)` normalized by the measure of `cantorSet n R M A`. -/
noncomputable def cantorFunction (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (x : ℝ) : ℝ :=
  (volume.real (cantorSet n R M A))⁻¹ *
    if x ≤ 0 then 0 else volume.real (cantorSet n R M A ∩ Set.Icc 0 x)

theorem cantorFunction_def (n : ℕ) (R : ℝ) (M : ℕ) (A : Finset ℕ) (x : ℝ) :
    cantorFunction n R M A x =
      (volume.real (cantorSet n R M A))⁻¹ *
        if x ≤ 0 then 0 else volume.real (cantorSet n R M A ∩ Set.Icc 0 x) := by rfl

/-- The unit-scale Cantor function `G_{n, M, A}(x) = G_{n, 1, M, A}(x)`. -/
noncomputable def cantorFunctionUnit (n M : ℕ) (A : Finset ℕ) (x : ℝ) : ℝ :=
  cantorFunction n 1 M A x

theorem cantorFunctionUnit_def (n M : ℕ) (A : Finset ℕ) (x : ℝ) :
    cantorFunctionUnit n M A x = cantorFunction n 1 M A x := by rfl

private lemma smul_Icc {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    c • Set.Icc a b = Set.Icc (c * a) (c * b) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_Icc, smul_eq_mul]
  exact ⟨by rintro ⟨t, ⟨h1, h2⟩, rfl⟩; exact ⟨by nlinarith, by nlinarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨y / c, ⟨(le_div_iff₀' hc).mpr h1, (div_le_iff₀' hc).mpr h2⟩,
      mul_div_cancel₀ y hc.ne'⟩⟩

theorem cantorFunction_eq_unit (n : ℕ) {R : ℝ} (hR : 0 < R) (M : ℕ) (A : Finset ℕ) (x : ℝ) :
    cantorFunction n R M A x = cantorFunctionUnit n M A (x * R⁻¹) := by
  rw [cantorFunctionUnit_def, cantorFunction_def, cantorFunction_def]
  have hscale : cantorSet n R M A = R • cantorSet n 1 M A := by
    simpa [mul_one] using (cantorSet_scale n hR.le zero_le_one M A).symm
  have hcond : (x ≤ 0) ↔ (x * R⁻¹ ≤ 0) :=
    ⟨fun hx ↦ mul_nonpos_of_nonpos_of_nonneg hx (inv_nonneg.mpr hR.le), fun hx ↦ by
      have := mul_nonpos_of_nonpos_of_nonneg hx hR.le
      rwa [mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at this⟩
  by_cases hx : x ≤ 0
  · simp [hx, hcond.mp hx]
  · have hx' : ¬x * R⁻¹ ≤ 0 := fun h ↦ hx (hcond.mpr h)
    have hIcc : Set.Icc (0 : ℝ) x = R • Set.Icc (0 : ℝ) (x * R⁻¹) := by
      rw [smul_Icc hR, mul_zero, mul_comm R, inv_mul_cancel_right₀ hR.ne']
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx',
      hscale, hIcc, ← Set.smul_set_inter₀ hR.ne',
      volume_real_smul hR.le, volume_real_smul hR.le, mul_inv]
    field_simp [hR.ne']

/-! ### 2. Weak Subadditivity for Fixed and Nested Indexed Cantor Sets -/

private lemma prod_Ioi_zero (n : ℕ) (M : ℕ → ℕ) :
    ∏ l ∈ Finset.Ioi (0 : Fin (n + 1)), M l = ∏ j ∈ Finset.range n, M (j + 1) := by
  have h1 : Finset.Ioi (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
    ext l
    simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and]
    refine Fin.cases (by simp) (fun i ↦ ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ Fin.succ_pos i⟩) l
  rw [h1, Finset.prod_map, ← Fin.prod_univ_eq_prod_range (fun j ↦ M (j + 1)) n]
  rfl

private lemma prod_Ioi_succ {n : ℕ} (M : ℕ → ℕ) (i : Fin n) :
    ∏ l ∈ Finset.Ioi i.succ, M l = ∏ l ∈ Finset.Ioi i, M (l + 1) := by
  have h1 : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb n) := by
    ext l
    simp only [Finset.mem_Ioi, Finset.mem_map]
    refine Fin.cases (by simp) (fun j ↦ ?_) l
    simp only [Fin.succEmb, Function.Embedding.coeFn_mk, Fin.succ_lt_succ_iff]
    exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨k, hk, hEq⟩ ↦ Fin.succ_injective n hEq ▸ hk⟩
  rw [h1, Finset.prod_map]
  rfl

private lemma indexedDiscreteCantorSet_succ_coarse (n : ℕ) (M : ℕ → ℕ) (A : ℕ → Finset ℕ) :
    indexedDiscreteCantorSet (n + 1) M A =
      (A 0).biUnion fun a₀ ↦
        (indexedDiscreteCantorSet n (fun j ↦ M (j + 1)) (fun j ↦ A (j + 1))).image
          fun x ↦ a₀ * (∏ j ∈ Finset.range n, M (j + 1)) + x := by
  ext y
  rw [mem_indexedDiscreteCantorSet_iff, Finset.mem_biUnion]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a 0, ha 0, Finset.mem_image.mpr
      ⟨∑ i : Fin n, a i.succ * ∏ l ∈ Finset.Ioi i, M (l + 1),
        mem_indexedDiscreteCantorSet_iff.mpr ⟨fun i ↦ a i.succ, fun i ↦ ha _, rfl⟩, ?_⟩⟩
    rw [Fin.sum_univ_succ, prod_Ioi_zero]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [prod_Ioi_succ]
  · rintro ⟨a₀, ha₀, hy⟩
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rcases mem_indexedDiscreteCantorSet_iff.mp hx with ⟨a, ha, rfl⟩
    refine ⟨Fin.cons a₀ a, fun j : Fin (n + 1) ↦ Fin.cases ha₀ (fun i ↦ ha i) j, ?_⟩
    rw [Fin.sum_univ_succ, prod_Ioi_zero]
    simp only [Fin.cons_zero, Fin.cons_succ]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [prod_Ioi_succ]

private lemma smul_indexedCantorSet_succ_unit (n : ℕ) {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : ∀ j < n + 1, 0 < M j) :
    ((M 0 : ℝ) • indexedCantorSet (n + 1) 1 M A) =
      ⋃ a ∈ A 0, ((a : ℝ) + ·) ''
        indexedCantorSet n 1 (fun j ↦ M (j + 1)) (fun j ↦ A (j + 1)) := by
  have hM0pos : (0 : ℝ) < (M 0 : ℝ) := Nat.cast_pos.mpr (hM 0 (Nat.zero_lt_succ n))
  set P' : ℝ := ∏ j ∈ Finset.range n, (M (j + 1) : ℝ)
  have hP'pos : 0 < P' := Finset.prod_pos fun j hj ↦
    Nat.cast_pos.mpr (hM (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)))
  have hP : ∏ j ∈ Finset.range (n + 1), (M j : ℝ) = (M 0 : ℝ) * P' := by
    rw [Finset.prod_range_succ']; ring
  rw [indexedCantorSet_scale (n + 1) hM0pos.le zero_le_one, mul_one]
  ext y
  simp only [indexedCantorSet_def, indexedDiscreteCantorSet_succ_coarse, hP, mul_inv,
    Set.mem_iUnion, Set.mem_image, Set.mem_Icc, exists_prop, Finset.mem_biUnion, Finset.mem_image]
  have hcoeff : (M 0 : ℝ) * ((M 0 : ℝ)⁻¹ * P'⁻¹) = P'⁻¹ := by field_simp [hM0pos.ne']
  have hlin : ∀ a x : ℕ, ((a * ∏ j ∈ Finset.range n, M (j + 1) + x : ℕ) : ℝ) * P'⁻¹ =
      (a : ℝ) + (x : ℝ) * P'⁻¹ := fun a x ↦ by
    have hcast : ((a * ∏ j ∈ Finset.range n, M (j + 1) + x : ℕ) : ℝ) = (a : ℝ) * P' + (x : ℝ) := by
      simp [P']
    rw [hcast]; field_simp [hP'pos.ne']
  have hlin1 : ∀ a x : ℕ, (((a * ∏ j ∈ Finset.range n, M (j + 1) + x : ℕ) : ℝ) + 1) * P'⁻¹ =
      (a : ℝ) + ((x : ℝ) + 1) * P'⁻¹ := fun a x ↦ by
    have hcast : ((a * ∏ j ∈ Finset.range n, M (j + 1) + x : ℕ) : ℝ) = (a : ℝ) * P' + (x : ℝ) := by
      simp [P']
    rw [hcast]; field_simp [hP'pos.ne']; ring
  simp only [hcoeff, one_mul]
  constructor
  · rintro ⟨z, ⟨a, ha, x, hx, rfl⟩, h1, h2⟩
    rw [hlin] at h1; rw [hlin1] at h2
    exact ⟨a, ha, y - (a : ℝ), ⟨x, hx, by linarith, by linarith⟩, by ring⟩
  · rintro ⟨a, ha, t, ⟨x, hx, h1, h2⟩, rfl⟩
    refine ⟨a * ∏ j ∈ Finset.range n, M (j + 1) + x, ⟨a, ha, x, hx, rfl⟩, ?_, ?_⟩
    · rw [hlin]; linarith
    · rw [hlin1]; linarith

private lemma volume_image_add_left (c : ℝ) (S : Set ℝ) :
    volume ((c + ·) '' S) = volume S := by
  have hEq : (c + ·) '' S = (-c + ·) ⁻¹' S := by
    ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; simpa using hx, fun hy ↦ ⟨-c + y, hy, by ring⟩⟩
  rw [hEq]; exact measure_preimage_add volume (-c) S

private lemma volume_biUnion_unit_translates (S : Finset ℕ) {C : Set ℝ}
    (hC : MeasurableSet C) (hsub : C ⊆ Set.Icc 0 1) :
    volume (⋃ a ∈ S, ((a : ℝ) + ·) '' C) = (S.card : ENNReal) * volume C := by
  let C₀ := C ∩ Set.Ioo 0 1
  have hC₀eq : volume C₀ = volume C := by
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hcov : C ⊆ C₀ ∪ {0, 1} := fun s hs ↦ by
      by_cases h0 : s = 0
      · exact Or.inr (Or.inl h0)
      · by_cases h1 : s = 1
        · exact Or.inr (Or.inr h1)
        · exact Or.inl ⟨hs, lt_of_le_of_ne (hsub hs).1 (Ne.symm h0),
            lt_of_le_of_ne (hsub hs).2 h1⟩
    calc volume C ≤ volume (C₀ ∪ {0, 1}) := measure_mono hcov
      _ ≤ volume C₀ + volume ({0, 1} : Set ℝ) := measure_union_le _ _
      _ = volume C₀ := by rw [(Set.toFinite ({0, 1} : Set ℝ)).measure_zero, add_zero]
  have hdisj : Set.PairwiseDisjoint (S : Set ℕ) (fun a ↦ ((a : ℝ) + ·) '' C₀) := by
    intro a _ b _ hne
    change Disjoint _ _; rw [Set.disjoint_left]
    rintro y ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      linarith [hs.2.2, ht.2.1]
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      linarith [ht.2.2, hs.2.1]
  have hvol₀ : volume (⋃ a ∈ S, ((a : ℝ) + ·) '' C₀) = (S.card : ENNReal) * volume C := by
    rw [measure_biUnion_finset hdisj (fun a _ ↦
      (MeasurableEquiv.addLeft (a : ℝ)).measurableSet_image.mpr (hC.inter measurableSet_Ioo))]
    simp [hC₀eq]
  rw [← hvol₀]
  apply le_antisymm
  · have hcov : (⋃ a ∈ S, ((a : ℝ) + ·) '' C) ⊆
        (⋃ a ∈ S, ((a : ℝ) + ·) '' C₀) ∪ ⋃ a ∈ S, ({(a : ℝ), (a : ℝ) + 1} : Set ℝ) := by
      rintro y hy
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hy
      rcases hy with ⟨a, ha, s, hs, rfl⟩
      by_cases h0 : s = 0
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, Or.inl (by simp [h0])⟩)
      · by_cases h1 : s = 1
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨a, ha, Or.inr (by simp [h1])⟩)
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ha, s,
            ⟨hs, lt_of_le_of_ne (hsub hs).1 (Ne.symm h0), lt_of_le_of_ne (hsub hs).2 h1⟩, rfl⟩)
    have hnull : volume (⋃ a ∈ S, ({(a : ℝ), (a : ℝ) + 1} : Set ℝ)) = 0 :=
      (S.finite_toSet.biUnion fun a _ ↦
        Set.toFinite ({(a : ℝ), (a : ℝ) + 1} : Set ℝ)).measure_zero volume
    calc volume (⋃ a ∈ S, ((a : ℝ) + ·) '' C)
        ≤ volume ((⋃ a ∈ S, ((a : ℝ) + ·) '' C₀) ∪
            ⋃ a ∈ S, ({(a : ℝ), (a : ℝ) + 1} : Set ℝ)) := measure_mono hcov
      _ ≤ volume (⋃ a ∈ S, ((a : ℝ) + ·) '' C₀) +
            volume (⋃ a ∈ S, ({(a : ℝ), (a : ℝ) + 1} : Set ℝ)) := measure_union_le _ _
      _ = volume (⋃ a ∈ S, ((a : ℝ) + ·) '' C₀) := by rw [hnull, add_zero]
  · exact measure_mono (Set.iUnion₂_mono fun _ _ ↦ Set.image_mono Set.inter_subset_left)

private lemma volume_periodic_Icc {E : Set ℝ} {T : ℝ} (hT : 0 < T)
    (hE : MeasurableSet E) (hsub : E ⊆ Set.Icc 0 T) (z : ℝ) :
    volume ((⋃ m : ℤ, ((m : ℝ) * T + ·) '' E) ∩ Set.Icc z (z + T)) = volume E := by
  let E' := E ∩ Set.Ico 0 T
  let Q := ⋃ m : ℤ, ((m : ℝ) * T + ·) '' E
  let Q' := ⋃ m : ℤ, ((m : ℝ) * T + ·) '' E'
  have hE'eq : volume E' = volume E := by
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hcov : E ⊆ E' ∪ {T} := fun x hx ↦
      (eq_or_lt_of_le (hsub hx).2).elim Or.inr fun hlt ↦ Or.inl ⟨hx, (hsub hx).1, hlt⟩
    calc volume E ≤ volume (E' ∪ {T}) := measure_mono hcov
      _ ≤ volume E' + volume ({T} : Set ℝ) := measure_union_le _ _
      _ = volume E' := by simp
  have hQeq : volume (Q ∩ Set.Icc z (z + T)) = volume (Q' ∩ Set.Ico z (z + T)) := by
    apply le_antisymm
    · have hcov : Q ∩ Set.Icc z (z + T) ⊆
          (Q' ∩ Set.Ico z (z + T)) ∪ ({z + T} ∪ ⋃ m : ℤ, {((m : ℝ) * T + T)}) := by
        rintro y ⟨hyQ, hy1, hy2⟩
        rcases eq_or_lt_of_le hy2 with rfl | hylt
        · exact Or.inr (Or.inl rfl)
        · rcases Set.mem_iUnion.mp hyQ with ⟨m, x, hxE, rfl⟩
          rcases eq_or_lt_of_le (hsub hxE).2 with rfl | hxlt
          · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨m, rfl⟩))
          · exact Or.inl ⟨Set.mem_iUnion.mpr ⟨m, x, ⟨hxE, (hsub hxE).1, hxlt⟩, rfl⟩, hy1, hylt⟩
      have hnull : volume (({z + T} : Set ℝ) ∪ ⋃ m : ℤ, {((m : ℝ) * T + T)}) = 0 :=
        measure_union_null (by simp) (measure_iUnion_null fun _ ↦ by simp)
      calc volume (Q ∩ Set.Icc z (z + T))
          ≤ volume ((Q' ∩ Set.Ico z (z + T)) ∪ ({z + T} ∪ ⋃ m : ℤ, {((m : ℝ) * T + T)})) :=
            measure_mono hcov
        _ ≤ volume (Q' ∩ Set.Ico z (z + T)) +
              volume (({z + T} : Set ℝ) ∪ ⋃ m : ℤ, {((m : ℝ) * T + T)}) := measure_union_le _ _
        _ = volume (Q' ∩ Set.Ico z (z + T)) := by rw [hnull, add_zero]
    · exact measure_mono (Set.inter_subset_inter
        (Set.iUnion_mono fun _ ↦ Set.image_mono Set.inter_subset_left) Set.Ico_subset_Icc_self)
  set m₀ : ℤ := ⌊z / T⌋
  set t : ℝ := z - (m₀ : ℝ) * T
  have ht0 : 0 ≤ t := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (z / T))]
  have htT : t < T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (z / T))]
  have hsplit : Q' ∩ Set.Ico z (z + T) =
      (((m₀ : ℝ) * T + ·) '' (E' ∩ Set.Ico t T)) ∪
        ((((m₀ : ℝ) + 1) * T + ·) '' (E' ∩ Set.Ico 0 t)) := by
    ext y
    simp only [Q', Set.mem_inter_iff, Set.mem_iUnion, Set.mem_image, Set.mem_Ico, Set.mem_union]
    constructor
    · rintro ⟨⟨m, x, hxE', rfl⟩, h1, h2⟩
      have hm1 : (m₀ : ℝ) < (m : ℝ) + 1 := by nlinarith [hxE'.2.2, ht0]
      have hm2 : (m : ℝ) < (m₀ : ℝ) + 2 := by nlinarith [hxE'.2.1, htT]
      have hm_cases : m = m₀ ∨ m = m₀ + 1 := by
        have h1' : m₀ < m + 1 := by exact_mod_cast hm1
        have h2' : m < m₀ + 2 := by exact_mod_cast hm2
        omega
      rcases hm_cases with rfl | rfl
      · exact Or.inl ⟨x, ⟨hxE', by linarith, hxE'.2.2⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hxE', hxE'.2.1, by push_cast at h2; linarith⟩, by push_cast; ring⟩
    · rintro (⟨x, ⟨hxE', hx1, hx2⟩, rfl⟩ | ⟨x, ⟨hxE', hx1, hx2⟩, rfl⟩)
      · exact ⟨⟨m₀, x, hxE', rfl⟩, by linarith, by linarith⟩
      · exact ⟨⟨m₀ + 1, x, hxE', by push_cast; ring⟩, by linarith, by linarith⟩
  have hdisj1 : Disjoint (((m₀ : ℝ) * T + ·) '' (E' ∩ Set.Ico t T))
      ((((m₀ : ℝ) + 1) * T + ·) '' (E' ∩ Set.Ico 0 t)) := by
    rw [Set.disjoint_left]; rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩; linarith [hx₁.2.2, hx₂.2.1]
  have hdisj2 : Disjoint (E' ∩ Set.Ico t T) (E' ∩ Set.Ico 0 t) := by
    rw [Set.disjoint_left]; intro x hx₁ hx₂; linarith [hx₁.2.1, hx₂.2.2]
  have hE'union : (E' ∩ Set.Ico t T) ∪ (E' ∩ Set.Ico 0 t) = E' := by
    ext x; constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; rcases lt_or_ge x t with hlt | hge
      · exact Or.inr ⟨hx, hx.2.1, hlt⟩
      · exact Or.inl ⟨hx, hge, hx.2.2⟩
  rw [hQeq, hsplit, measure_union hdisj1
      ((MeasurableEquiv.addLeft (((m₀ : ℝ) + 1) * T)).measurableSet_image.mpr
        ((hE.inter measurableSet_Ico).inter measurableSet_Ico)),
    volume_image_add_left, volume_image_add_left,
    ← measure_union hdisj2 ((hE.inter measurableSet_Ico).inter measurableSet_Ico),
    hE'union, hE'eq]

private lemma periodic_indexedCantorSet_measure_le (n : ℕ) :
    ∀ {M : ℕ → ℕ} {A : ℕ → Finset ℕ},
      (∀ j < n, 0 < M j) → (∀ j < n, A j ⊆ Finset.range (M j)) →
      ∀ {x y : ℝ}, 0 ≤ y - x → y - x ≤ 1 →
        volume.real ((⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet n 1 M A) ∩ Set.Icc x y) ≤
          volume.real (indexedCantorSet n 1 M (fun j ↦ canonicalAlphabet (A j).card) ∩
            Set.Icc 0 (y - x)) := by
  induction n with
  | zero =>
    intro M A _ _ x y _ hxy1
    have h1 : (⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet 0 1 M A) = Set.univ := by
      ext r; simp only [indexedCantorSet_zero, Set.mem_iUnion, Set.mem_image, Set.mem_Icc,
        Set.mem_univ, iff_true]
      exact ⟨⌊r⌋, r - ⌊r⌋, ⟨sub_nonneg.mpr (Int.floor_le r),
        by linarith [Int.lt_floor_add_one r]⟩, by ring⟩
    have h2 : indexedCantorSet 0 1 M (fun j ↦ canonicalAlphabet (A j).card) ∩ Set.Icc 0 (y - x) =
        Set.Icc 0 (y - x) := by
      rw [indexedCantorSet_zero, Set.inter_eq_right]; exact Set.Icc_subset_Icc_right hxy1
    rw [h1, Set.univ_inter, h2, Measure.real, Measure.real, Real.volume_Icc, Real.volume_Icc,
      sub_zero]
  | succ n ih =>
    intro M A hM hA x y hxy0 hxy1
    have hM0pos : (0 : ℝ) < (M 0 : ℝ) := Nat.cast_pos.mpr (hM 0 (Nat.zero_lt_succ n))
    let M' : ℕ → ℕ := fun j ↦ M (j + 1)
    let A' : ℕ → Finset ℕ := fun j ↦ A (j + 1)
    let B : ℕ → Finset ℕ := fun j ↦ canonicalAlphabet (A j).card
    let B' : ℕ → Finset ℕ := fun j ↦ canonicalAlphabet (A' j).card
    have hM' : ∀ j < n, 0 < M' j := fun j hj ↦ hM (j + 1) (Nat.succ_lt_succ hj)
    have hA' : ∀ j < n, A' j ⊆ Finset.range (M' j) := fun j hj ↦ hA (j + 1) (Nat.succ_lt_succ hj)
    have hA0 : A 0 ⊆ Finset.range (M 0) := hA 0 (Nat.zero_lt_succ n)
    have hB' : ∀ j < n, B' j ⊆ Finset.range (M' j) := fun j hj ↦
      canonicalAlphabet_subset_range (by simpa using Finset.card_le_card (hA' j hj))
    let C' := indexedCantorSet n 1 M' A'
    let D' := indexedCantorSet n 1 M' B'
    have hC'meas : MeasurableSet C' := measurableSet_indexedCantorSet n 1 M' A'
    have hD'meas : MeasurableSet D' := measurableSet_indexedCantorSet n 1 M' B'
    have hC'sub : C' ⊆ Set.Icc 0 1 := indexedCantorSet_subset_Icc n zero_le_one hA'
    have hD'sub : D' ⊆ Set.Icc 0 1 := indexedCantorSet_subset_Icc n zero_le_one hB'
    have hvolC'D' : volume.real C' = volume.real D' := by
      rw [volume_real_indexedCantorSet n zero_le_one hA',
        volume_real_indexedCantorSet n zero_le_one hB']; simp [B']
    set u := (M 0 : ℝ) * x; set v := (M 0 : ℝ) * y
    have huv0 : 0 ≤ v - u := by
      have : v - u = (M 0 : ℝ) * (y - x) := by ring
      rw [this]; positivity
    have huvM : v - u ≤ (M 0 : ℝ) := by
      have : v - u = (M 0 : ℝ) * (y - x) := by ring
      rw [this]; nlinarith
    let E₀ := ⋃ a ∈ A 0, ((a : ℝ) + ·) '' C'
    let F₀ := ⋃ b ∈ B 0, ((b : ℝ) + ·) '' D'
    let Q := ⋃ m : ℤ, ((m : ℝ) * (M 0 : ℝ) + ·) '' E₀
    have hscaleL : (M 0 : ℝ) •
        ((⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet (n + 1) 1 M A) ∩ Set.Icc x y) =
        Q ∩ Set.Icc u v := by
      rw [Set.smul_set_inter₀ hM0pos.ne', smul_Icc hM0pos]
      congr 1; ext r
      simp only [Q, Set.mem_smul_set, Set.mem_iUnion, Set.mem_image, smul_eq_mul]
      constructor
      · rintro ⟨_, ⟨k, s, hs, rfl⟩, rfl⟩
        have hms : (M 0 : ℝ) * s ∈ E₀ := by
          have : (M 0 : ℝ) * s ∈ (M 0 : ℝ) • indexedCantorSet (n + 1) 1 M A := ⟨s, hs, rfl⟩
          rwa [smul_indexedCantorSet_succ_unit n hM] at this
        exact ⟨k, (M 0 : ℝ) * s, hms, by ring⟩
      · rintro ⟨k, t, ht, rfl⟩
        have ht' : t ∈ (M 0 : ℝ) • indexedCantorSet (n + 1) 1 M A := by
          rwa [smul_indexedCantorSet_succ_unit n hM]
        rcases ht' with ⟨s, hs, rfl⟩
        exact ⟨(k : ℝ) + s, ⟨k, s, hs, rfl⟩, by ring⟩
    have hscaleR : (M 0 : ℝ) •
        (indexedCantorSet (n + 1) 1 M B ∩ Set.Icc 0 (y - x)) = F₀ ∩ Set.Icc 0 (v - u) := by
      rw [Set.smul_set_inter₀ hM0pos.ne', smul_indexedCantorSet_succ_unit n hM, smul_Icc hM0pos,
        mul_zero]
      have : (M 0 : ℝ) * (y - x) = v - u := by ring
      rw [this]
    have hLHS_eq : volume.real ((⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet (n + 1) 1 M A) ∩
        Set.Icc x y) = (M 0 : ℝ)⁻¹ * volume.real (Q ∩ Set.Icc u v) := by
      rw [← hscaleL, volume_real_smul hM0pos.le, inv_mul_cancel_left₀ hM0pos.ne']
    have hRHS_eq : volume.real (indexedCantorSet (n + 1) 1 M B ∩ Set.Icc 0 (y - x)) =
        (M 0 : ℝ)⁻¹ * volume.real (F₀ ∩ Set.Icc 0 (v - u)) := by
      rw [← hscaleR, volume_real_smul hM0pos.le, inv_mul_cancel_left₀ hM0pos.ne']
    rw [hLHS_eq, hRHS_eq]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hM0pos.le)
    have hE0meas : MeasurableSet E₀ := Finset.measurableSet_biUnion (A 0) fun a _ ↦
      (MeasurableEquiv.addLeft (a : ℝ)).measurableSet_image.mpr hC'meas
    have hE0sub : E₀ ⊆ Set.Icc 0 (M 0 : ℝ) := by
      rintro r hr; simp only [E₀, Set.mem_iUnion, Set.mem_image, exists_prop] at hr
      rcases hr with ⟨a, ha, s, hs, rfl⟩
      have haM : (a : ℝ) + 1 ≤ (M 0 : ℝ) := by exact_mod_cast Finset.mem_range.mp (hA0 ha)
      exact ⟨add_nonneg (Nat.cast_nonneg a) (hC'sub hs).1, by linarith [(hC'sub hs).2]⟩
    have hvolE0 : volume.real E₀ = ((A 0).card : ℝ) * volume.real C' := by
      rw [Measure.real, Measure.real,
        volume_biUnion_unit_translates (A 0) hC'meas hC'sub,
        ENNReal.toReal_mul, ENNReal.toReal_natCast]
    have hvolF0 : volume.real F₀ = ((A 0).card : ℝ) * volume.real D' := by
      rw [Measure.real, Measure.real,
        volume_biUnion_unit_translates (B 0) hD'meas hD'sub,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, card_canonicalAlphabet]
    set k₀ := (A 0).card
    rcases le_or_gt (k₀ : ℝ) (v - u) with hk_le | hlt_k
    · have hF0sub : F₀ ⊆ Set.Icc 0 (v - u) := by
        rintro r hr; simp only [F₀, Set.mem_iUnion, Set.mem_image, exists_prop] at hr
        rcases hr with ⟨b, hb, s, hs, rfl⟩
        have hb1 : (b : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast (mem_canonicalAlphabet.mp hb)
        exact ⟨add_nonneg (Nat.cast_nonneg b) (hD'sub hs).1, by linarith [(hD'sub hs).2]⟩
      rw [Set.inter_eq_left.mpr hF0sub, hvolF0, ← hvolC'D', ← hvolE0]
      have hfinR : volume (Q ∩ Set.Icc u (u + (M 0 : ℝ))) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
      have hleM : volume.real (Q ∩ Set.Icc u v) ≤
          volume.real (Q ∩ Set.Icc u (u + (M 0 : ℝ))) :=
        ENNReal.toReal_mono hfinR (measure_mono (Set.inter_subset_inter_right Q
          (Set.Icc_subset_Icc_right (by linarith))))
      have hper : volume (Q ∩ Set.Icc u (u + (M 0 : ℝ))) = volume E₀ :=
        volume_periodic_Icc hM0pos hE0meas hE0sub u
      simpa only [Measure.real, hper] using hleM
    · set d : ℕ := ⌊v - u⌋₊
      have hd_lt : d < k₀ := by exact_mod_cast (Nat.floor_le huv0).trans_lt hlt_k
      set r : ℝ := (v - u) - (d : ℝ)
      have hr0 : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le huv0)
      have hr1 : r < 1 := by linarith [Nat.lt_floor_add_one (v - u)]
      let P' := ⋃ k : ℤ, ((k : ℝ) + ·) '' C'
      have hQsubP : Q ⊆ P' := by
        rintro z hz; simp only [Q, E₀, Set.mem_iUnion, Set.mem_image, exists_prop] at hz
        rcases hz with ⟨m, _, ⟨a, _, s, hs, rfl⟩, rfl⟩
        exact Set.mem_iUnion.mpr ⟨m * (M 0 : ℤ) + (a : ℤ), s, hs, by push_cast; ring⟩
      have hLHS_le : volume.real (Q ∩ Set.Icc u v) ≤
          (d : ℝ) * volume.real C' + volume.real (D' ∩ Set.Icc 0 r) := by
        have hcov : Q ∩ Set.Icc u v ⊆
            (⋃ i ∈ Finset.range d, P' ∩ Set.Icc (u + (i : ℝ)) (u + (i : ℝ) + 1)) ∪
              (P' ∩ Set.Icc (u + (d : ℝ)) v) := by
          rintro z ⟨hzQ, hzu, hzv⟩
          rcases le_or_gt (u + (d : ℝ)) z with hzd | hzd
          · exact Or.inr ⟨hQsubP hzQ, hzd, hzv⟩
          · left
            set i := ⌊z - u⌋₊
            have hi_lt : i < d := by
              have h1 : (i : ℝ) ≤ z - u := Nat.floor_le (sub_nonneg.mpr hzu)
              have h2 : (i : ℝ) < (d : ℝ) := by linarith
              exact_mod_cast h2
            refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi_lt, hQsubP hzQ, ?_, ?_⟩
            · linarith [Nat.floor_le (sub_nonneg.mpr hzu)]
            · linarith [Nat.lt_floor_add_one (z - u)]
        have hper1 : ∀ z : ℝ, volume (P' ∩ Set.Icc z (z + 1)) = volume C' := fun z ↦ by
          simpa [P'] using volume_periodic_Icc zero_lt_one hC'meas hC'sub z
        have hvol_le : volume (Q ∩ Set.Icc u v) ≤
            (d : ENNReal) * volume C' + volume (P' ∩ Set.Icc (u + (d : ℝ)) v) := by
          calc volume (Q ∩ Set.Icc u v)
              ≤ volume ((⋃ i ∈ Finset.range d, P' ∩ Set.Icc (u + (i : ℝ)) (u + (i : ℝ) + 1)) ∪
                  (P' ∩ Set.Icc (u + (d : ℝ)) v)) := measure_mono hcov
            _ ≤ volume (⋃ i ∈ Finset.range d, P' ∩ Set.Icc (u + (i : ℝ)) (u + (i : ℝ) + 1)) +
                  volume (P' ∩ Set.Icc (u + (d : ℝ)) v) := measure_union_le _ _
            _ ≤ (∑ i ∈ Finset.range d, volume (P' ∩ Set.Icc (u + (i : ℝ)) (u + (i : ℝ) + 1))) +
                  volume (P' ∩ Set.Icc (u + (d : ℝ)) v) :=
                add_le_add (measure_biUnion_finset_le _ _) le_rfl
            _ = (d : ENNReal) * volume C' + volume (P' ∩ Set.Icc (u + (d : ℝ)) v) := by
                simp [hper1]
        have hfinC' : volume C' ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono hC'sub) measure_Icc_lt_top)
        have hfin1 : (d : ENNReal) * volume C' ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hfinC'
        have hfin2 : volume (P' ∩ Set.Icc (u + (d : ℝ)) v) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
        have hreal_le : volume.real (Q ∩ Set.Icc u v) ≤
            (d : ℝ) * volume.real C' + volume.real (P' ∩ Set.Icc (u + (d : ℝ)) v) := by
          have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hvol_le
          rwa [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
        have hih : volume.real (P' ∩ Set.Icc (u + (d : ℝ)) v) ≤ volume.real (D' ∩ Set.Icc 0 r) := by
          have hdiff : v - (u + (d : ℝ)) = r := by ring
          simpa only [P', D', B', hdiff] using
            ih hM' hA' (x := u + (d : ℝ)) (y := v) (hdiff ▸ hr0) (hdiff ▸ hr1.le)
        linarith
      have hRHS_ge : (d : ℝ) * volume.real D' + volume.real (D' ∩ Set.Icc 0 r) ≤
          volume.real (F₀ ∩ Set.Icc 0 (v - u)) := by
        let U₁ := ⋃ b ∈ Finset.range d, ((b : ℝ) + ·) '' (D' ∩ Set.Ioo 0 1)
        let U₂ := ((d : ℝ) + ·) '' (D' ∩ Set.Ioo 0 r)
        have hU₁sub : U₁ ⊆ F₀ ∩ Set.Icc 0 (v - u) := by
          rintro z hz; simp only [U₁, Set.mem_iUnion, Set.mem_image, exists_prop] at hz
          rcases hz with ⟨b, hb, s, hs, rfl⟩
          have hbd : b < d := Finset.mem_range.mp hb
          have hb1 : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hbd
          exact ⟨Set.mem_iUnion₂.mpr ⟨b, mem_canonicalAlphabet.mpr (hbd.trans hd_lt), s, hs.1, rfl⟩,
            add_nonneg (Nat.cast_nonneg b) hs.2.1.le, by linarith [hs.2.2, hr0]⟩
        have hU₂sub : U₂ ⊆ F₀ ∩ Set.Icc 0 (v - u) := by
          rintro z ⟨s, hs, rfl⟩
          exact ⟨Set.mem_iUnion₂.mpr ⟨d, mem_canonicalAlphabet.mpr hd_lt, s, hs.1, rfl⟩,
            add_nonneg (Nat.cast_nonneg d) hs.2.1.le, by linarith [hs.2.2]⟩
        have hdisjU : Disjoint U₁ U₂ := by
          rw [Set.disjoint_left]; rintro z hz₁ ⟨s₂, hs₂, rfl⟩
          simp only [U₁, Set.mem_iUnion, Set.mem_image, exists_prop] at hz₁
          rcases hz₁ with ⟨b, hb, s₁, hs₁, hEq⟩
          have hb1 : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Finset.mem_range.mp hb
          linarith [hs₁.2.2, hs₂.2.1]
        have hU₁vol : volume U₁ = (d : ENNReal) * volume D' := by
          have hD'o : volume (D' ∩ Set.Ioo 0 1) = volume D' := by
            apply le_antisymm (measure_mono Set.inter_subset_left)
            have hcov : D' ⊆ (D' ∩ Set.Ioo 0 1) ∪ {0, 1} := fun s hs ↦ by
              by_cases h0 : s = 0
              · exact Or.inr (Or.inl h0)
              · by_cases h1 : s = 1
                · exact Or.inr (Or.inr h1)
                · exact Or.inl ⟨hs, lt_of_le_of_ne (hD'sub hs).1 (Ne.symm h0),
                    lt_of_le_of_ne (hD'sub hs).2 h1⟩
            calc volume D' ≤ volume ((D' ∩ Set.Ioo 0 1) ∪ {0, 1}) := measure_mono hcov
              _ ≤ volume (D' ∩ Set.Ioo 0 1) + volume ({0, 1} : Set ℝ) := measure_union_le _ _
              _ = volume (D' ∩ Set.Ioo 0 1) := by
                  rw [(Set.toFinite ({0, 1} : Set ℝ)).measure_zero, add_zero]
          simpa [U₁, hD'o] using volume_biUnion_unit_translates (Finset.range d)
            (hD'meas.inter measurableSet_Ioo) (Set.inter_subset_right.trans Set.Ioo_subset_Icc_self)
        have hU₂vol : volume U₂ = volume (D' ∩ Set.Icc 0 r) := by
          rw [volume_image_add_left]
          apply le_antisymm (measure_mono (Set.inter_subset_inter_right D' Set.Ioo_subset_Icc_self))
          have hcov : D' ∩ Set.Icc 0 r ⊆ (D' ∩ Set.Ioo 0 r) ∪ {0, r} := by
            rintro s ⟨hsD, hs0, hsr⟩
            by_cases h0 : s = 0
            · exact Or.inr (Or.inl h0)
            · by_cases h1 : s = r
              · exact Or.inr (Or.inr h1)
              · exact Or.inl ⟨hsD, lt_of_le_of_ne hs0 (Ne.symm h0), lt_of_le_of_ne hsr h1⟩
          calc volume (D' ∩ Set.Icc 0 r) ≤ volume ((D' ∩ Set.Ioo 0 r) ∪ {0, r}) := measure_mono hcov
            _ ≤ volume (D' ∩ Set.Ioo 0 r) + volume ({0, r} : Set ℝ) := measure_union_le _ _
            _ = volume (D' ∩ Set.Ioo 0 r) := by
                rw [(Set.toFinite ({0, r} : Set ℝ)).measure_zero, add_zero]
        have hU₂meas : MeasurableSet U₂ :=
          (MeasurableEquiv.addLeft (d : ℝ)).measurableSet_image.mpr
            (hD'meas.inter measurableSet_Ioo)
        have hfinF : volume (F₀ ∩ Set.Icc 0 (v - u)) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
        have hfinD' : volume D' ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono hD'sub) measure_Icc_lt_top)
        have hfinU₁ : (d : ENNReal) * volume D' ≠ ⊤ :=
          ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hfinD'
        have hfinU₂ : volume (D' ∩ Set.Icc 0 r) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
        have hle := ENNReal.toReal_mono hfinF (measure_mono (Set.union_subset hU₁sub hU₂sub))
        rw [measure_union hdisjU hU₂meas, hU₁vol, hU₂vol, ENNReal.toReal_add hfinU₁ hfinU₂,
          ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
        exact hle
      rw [hvolC'D'] at hLHS_le
      linarith

theorem indexedCantorSet_measure_Icc_le_canonical (n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    {M : ℕ → ℕ} {A : ℕ → Finset ℕ}
    (hM : ∀ j < n, 0 < M j) (hA : ∀ j < n, A j ⊆ Finset.range (M j))
    {x y : ℝ} (hxy : x ≤ y) :
    volume.real (indexedCantorSet n R M A ∩ Set.Icc x y) ≤
      volume.real (indexedCantorSet n R M (fun j ↦ canonicalAlphabet (A j).card) ∩
        Set.Icc 0 (y - x)) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · have hsub : indexedCantorSet n 0 M A ⊆ {0} := by
      simpa using indexedCantorSet_subset_Icc n le_rfl hA
    have hvol0 : volume (indexedCantorSet n 0 M A ∩ Set.Icc x y) = 0 :=
      measure_mono_null (Set.inter_subset_left.trans hsub) (by simp)
    simp [Measure.real, hvol0]
  · let B : ℕ → Finset ℕ := fun j ↦ canonicalAlphabet (A j).card
    have hB : ∀ j < n, B j ⊆ Finset.range (M j) := fun j hj ↦
      canonicalAlphabet_subset_range (by simpa using Finset.card_le_card (hA j hj))
    have hscaleL : indexedCantorSet n R M A ∩ Set.Icc x y =
        R • (indexedCantorSet n 1 M A ∩ Set.Icc (x / R) (y / R)) := by
      rw [Set.smul_set_inter₀ hRpos.ne', indexedCantorSet_scale n hRpos.le zero_le_one, mul_one,
        smul_Icc hRpos, mul_div_cancel₀ x hRpos.ne', mul_div_cancel₀ y hRpos.ne']
    have hscaleR : indexedCantorSet n R M B ∩ Set.Icc 0 (y - x) =
        R • (indexedCantorSet n 1 M B ∩ Set.Icc 0 (y / R - x / R)) := by
      rw [Set.smul_set_inter₀ hRpos.ne', indexedCantorSet_scale n hRpos.le zero_le_one, mul_one,
        smul_Icc hRpos, mul_zero, ← sub_div, mul_div_cancel₀ (y - x) hRpos.ne']
    rw [hscaleL, hscaleR, volume_real_smul hRpos.le, volume_real_smul hRpos.le]
    refine mul_le_mul_of_nonneg_left ?_ hRpos.le
    rcases le_or_gt (y / R - x / R) 1 with hle1 | hgt1
    · have hsubP : indexedCantorSet n 1 M A ∩ Set.Icc (x / R) (y / R) ⊆
          (⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet n 1 M A) ∩ Set.Icc (x / R) (y / R) :=
        Set.inter_subset_inter_left _ fun s hs ↦ Set.mem_iUnion.mpr ⟨0, s, hs, by simp⟩
      have hfinP : volume ((⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet n 1 M A) ∩
          Set.Icc (x / R) (y / R)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
      calc volume.real (indexedCantorSet n 1 M A ∩ Set.Icc (x / R) (y / R))
          ≤ volume.real ((⋃ k : ℤ, ((k : ℝ) + ·) '' indexedCantorSet n 1 M A) ∩
              Set.Icc (x / R) (y / R)) := ENNReal.toReal_mono hfinP (measure_mono hsubP)
        _ ≤ volume.real (indexedCantorSet n 1 M B ∩ Set.Icc 0 (y / R - x / R)) :=
            periodic_indexedCantorSet_measure_le n hM hA
              (sub_nonneg.mpr (div_le_div_of_nonneg_right hxy hRpos.le)) hle1
    · have hBsub : indexedCantorSet n 1 M B ⊆ Set.Icc 0 (y / R - x / R) :=
        (indexedCantorSet_subset_Icc n zero_le_one hB).trans (Set.Icc_subset_Icc_right hgt1.le)
      rw [Set.inter_eq_left.mpr hBsub]
      have hvolEq : volume.real (indexedCantorSet n 1 M A) =
          volume.real (indexedCantorSet n 1 M B) := by
        rw [volume_real_indexedCantorSet n zero_le_one hA,
          volume_real_indexedCantorSet n zero_le_one hB]; simp [B]
      rw [← hvolEq]
      have hfinA : volume (indexedCantorSet n 1 M A) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono (indexedCantorSet_subset_Icc n zero_le_one hA))
          measure_Icc_lt_top)
      exact ENNReal.toReal_mono hfinA (measure_mono Set.inter_subset_left)

theorem cantorSet_measure_Icc_le_canonical (n : ℕ) {R : ℝ} (hR : 0 ≤ R) {M : ℕ}
    (hM : 0 < M) {A : Finset ℕ} (hA : A ⊆ Finset.range M) {x y : ℝ} (hxy : x ≤ y) :
    volume.real (cantorSet n R M A ∩ Set.Icc x y) ≤
      volume.real (cantorSet n R M (canonicalAlphabet A.card) ∩ Set.Icc 0 (y - x)) := by
  simpa only [indexedCantorSet_const] using
    indexedCantorSet_measure_Icc_le_canonical n hR (M := fun _ ↦ M) (A := fun _ ↦ A)
      (fun _ _ ↦ hM) (fun _ _ ↦ hA) hxy

private lemma cantorFunction_eq_measure (n : ℕ) {R : ℝ} {M : ℕ} {A : Finset ℕ} (x : ℝ) :
    cantorFunction n R M A x =
      (volume.real (cantorSet n R M A))⁻¹ * volume.real (cantorSet n R M A ∩ Set.Icc 0 x) := by
  rw [cantorFunction_def]
  split_ifs with hx
  · have hsub : cantorSet n R M A ∩ Set.Icc 0 x ⊆ {0} := fun t ⟨_, h0, htx⟩ ↦
      le_antisymm (htx.trans hx) h0
    have hvol0 : volume (cantorSet n R M A ∩ Set.Icc 0 x) = 0 :=
      measure_mono_null hsub (by simp)
    simp [Measure.real, hvol0]
  · rfl

/-- Weak subadditivity of the unit-scale Cantor function: for any nonempty alphabet `A ⊆ {0,…,M-1}`
and `x ≤ y`, increments of the Cantor function are bounded above by the canonical-alphabet Cantor
function evaluated at `y - x`. -/
theorem cantorFunction_weak_subadditivity (n : ℕ) {M : ℕ} (hM : 0 < M)
    {A : Finset ℕ} (hAne : A.Nonempty) (hA : A ⊆ Finset.range M) {x y : ℝ} (hxy : x ≤ y) :
    cantorFunctionUnit n M A y - cantorFunctionUnit n M A x ≤
      cantorFunctionUnit n M (canonicalAlphabet A.card) (y - x) := by
  have hB : canonicalAlphabet A.card ⊆ Finset.range M :=
    canonicalAlphabet_subset_range (by simpa using Finset.card_le_card hA)
  simp only [cantorFunctionUnit_def, cantorFunction_eq_measure n]
  have hvol : volume.real (cantorSet n 1 M A) =
      volume.real (cantorSet n 1 M (canonicalAlphabet A.card)) := by
    rw [volume_real_cantorSet n zero_le_one hA,
      volume_real_cantorSet n zero_le_one hB, card_canonicalAlphabet]
  have hpos : 0 < volume.real (cantorSet n 1 M A) := by
    rw [volume_real_cantorSet n zero_le_one hA]
    have hcard : 0 < A.card := hAne.card_pos
    positivity
  rw [← hvol, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
  have hIcc : cantorSet n 1 M A ∩ Set.Icc 0 y ⊆
      (cantorSet n 1 M A ∩ Set.Icc 0 x) ∪ (cantorSet n 1 M A ∩ Set.Icc x y) := by
    rintro t ⟨htC, ht0, hty⟩
    exact (le_total t x).elim (fun htx ↦ Or.inl ⟨htC, ht0, htx⟩) (fun hxt ↦ Or.inr ⟨htC, hxt, hty⟩)
  have hfin1 : volume (cantorSet n 1 M A ∩ Set.Icc 0 x) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
  have hfin2 : volume (cantorSet n 1 M A ∩ Set.Icc x y) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Icc_lt_top)
  have hsubadd : volume.real (cantorSet n 1 M A ∩ Set.Icc 0 y) ≤
      volume.real (cantorSet n 1 M A ∩ Set.Icc 0 x) +
        volume.real (cantorSet n 1 M A ∩ Set.Icc x y) := by
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      ((measure_mono hIcc).trans (measure_union_le _ _))
    rwa [ENNReal.toReal_add hfin1 hfin2] at hle
  linarith [cantorSet_measure_Icc_le_canonical n zero_le_one hM hA hxy]

/-- Subadditivity of the unit-scale Cantor function for the canonical alphabet
`{0, …, k - 1}`. -/
theorem cantorFunction_subadditive_canonical (n : ℕ) {M k : ℕ} (hM : 0 < M)
    (hk0 : 0 < k) (hkM : k ≤ M) {x y : ℝ} (hxy : x ≤ y) :
    cantorFunctionUnit n M (canonicalAlphabet k) y -
      cantorFunctionUnit n M (canonicalAlphabet k) x ≤
        cantorFunctionUnit n M (canonicalAlphabet k) (y - x) := by
  have hne : (canonicalAlphabet k).Nonempty := Finset.card_pos.mp (by simpa using hk0)
  simpa using cantorFunction_weak_subadditivity n hM hne (canonicalAlphabet_subset_range hkM) hxy

end

end Papers.arxiv_2104_10976
