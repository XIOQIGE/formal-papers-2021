module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathleen L. Petersen and
   James A. Sellers, "Partitions Associated to Class Groups of Imaginary Quadratic
   Number Fields", arXiv:2111.12031 (v1), https://arxiv.org/abs/2111.12031.
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2111_12031.TriangularBijection

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Generating Functions for Zero-Cyclicity and Attainable Partitions

Formalization of the formal power series generating functions in Section 1 and Section 5
(`Generating Functions`) of Kathleen L. Petersen and James A. Sellers, *Partitions Associated to
Class Groups of Imaginary Quadratic Number Fields* (`arXiv:2111.12031v1`):
1. Corollary 4 (``):
   `∑_{m=0}^∞ z(m) X^m = ∏_{i=1}^∞ (1 - X^{i(i+1)/2})⁻¹`.
2. Theorem 1 (``):
   `∑_{n=0}^∞ a(n) X^n = (1 - X)⁻¹ ∏_{i=1}^∞ (1 - X^{i(i+1)})⁻¹`.

## Main declarations

* `Papers.arxiv_2111_12031.evenZeroCyclicityGenFun`,
  `Papers.arxiv_2111_12031.hasProd_evenZeroCyclicityGenFun`, and
  `Papers.arxiv_2111_12031.evenZeroCyclicityGenFun_eq_tprod` (Corollary 4).
* `Papers.arxiv_2111_12031.attainableGenFun`,
  `Papers.arxiv_2111_12031.one_sub_X_mul_attainableGenFun_eq_tprod`,
  `Papers.arxiv_2111_12031.hasProd_attainableGenFun`, and
  `Papers.arxiv_2111_12031.attainableGenFun_eq_inv_one_sub_X_mul_tprod` (Theorem 1).

## Source correspondence

* Section 5, ``
  (`Papers.arxiv_2111_12031.evenZeroCyclicityGenFun`,
  `Papers.arxiv_2111_12031.hasProd_evenZeroCyclicityGenFun`,
  `Papers.arxiv_2111_12031.evenZeroCyclicityGenFun_eq_tprod`).
* Section 1 & Section 5, ``
  (`Papers.arxiv_2111_12031.attainableGenFun`,
  `Papers.arxiv_2111_12031.one_sub_X_mul_attainableGenFun_eq_tprod`,
  `Papers.arxiv_2111_12031.hasProd_attainableGenFun`,
  `Papers.arxiv_2111_12031.attainableGenFun_eq_inv_one_sub_X_mul_tprod`).
-/

@[expose] public section

namespace Papers.arxiv_2111_12031

open Nat.Partition Finset PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

/-! ### 1. Generating series definitions -/

/-- Generating function `∑_{m=0}^∞ z(m) X^m` for partitions of `2m` with cyclicity index `0`. -/
noncomputable def evenZeroCyclicityGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun m ↦ (evenZeroCyclicityCount m : R)

/-- Definitional unfolding of `evenZeroCyclicityGenFun`. -/
theorem evenZeroCyclicityGenFun_def (R : Type*) [CommSemiring R] :
    evenZeroCyclicityGenFun R = PowerSeries.mk fun m ↦ (evenZeroCyclicityCount m : R) :=
  rfl

@[simp]
theorem coeff_evenZeroCyclicityGenFun (R : Type*) [CommSemiring R] (m : ℕ) :
    (evenZeroCyclicityGenFun R).coeff m = (evenZeroCyclicityCount m : R) :=
  PowerSeries.coeff_mk m _

/-- Generating function `A(X) = ∑_{n=0}^∞ a(n) X^n` for attainable partitions of `n`. -/
noncomputable def attainableGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (attainableCount n : R)

/-- Definitional unfolding of `attainableGenFun`. -/
theorem attainableGenFun_def (R : Type*) [CommSemiring R] :
    attainableGenFun R = PowerSeries.mk fun n ↦ (attainableCount n : R) :=
  rfl

@[simp]
theorem coeff_attainableGenFun (R : Type*) [CommSemiring R] (n : ℕ) :
    (attainableGenFun R).coeff n = (attainableCount n : R) :=
  PowerSeries.coeff_mk n _

/-! ### 2. Infinite-product reindexing over strictly increasing part sequences -/

private lemma inv_one_sub_X_pow_eq_tsum (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] {k : ℕ} (hk : 1 ≤ k) :
    ((1 - (X : K⟦X⟧) ^ k)⁻¹) = ∑' j : ℕ, (X : K⟦X⟧) ^ (k * j) := by
  have h0 : constantCoeff ((X : K⟦X⟧) ^ k) = 0 := by
    rw [map_pow, constantCoeff_X, zero_pow (by omega)]
  have hc : constantCoeff (1 - (X : K⟦X⟧) ^ k) ≠ 0 := by
    rw [map_sub, map_one, h0, sub_zero]
    exact one_ne_zero
  rw [PowerSeries.inv_eq_iff_mul_eq_one hc]
  simpa [pow_mul, mul_comm] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0

private lemma hasProd_restricted_range_eq_inv_one_sub_X_pow (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] [IsTopologicalRing K] (a : ℕ → ℕ)
    [DecidablePred (· ∈ Set.range a)] (ha_mono : StrictMono a) (ha0 : 1 ≤ a 0) :
    HasProd (fun k : ℕ ↦ ((1 - (X : K⟦X⟧) ^ a k)⁻¹))
      (PowerSeries.mk fun n ↦ ((Nat.Partition.restricted n (· ∈ Set.range a)).card : K)) := by
  have hprod := Nat.Partition.hasProd_powerSeriesMk_card_restricted K (· ∈ Set.range a)
  have hpos : ∀ k : ℕ, 1 ≤ a k := fun k ↦ le_trans ha0 (ha_mono.monotone (Nat.zero_le k))
  let f : ℕ → K⟦X⟧ :=
    fun i ↦ if i + 1 ∈ Set.range a then ∑' j : ℕ, (X : K⟦X⟧) ^ ((i + 1) * j) else 1
  let g : ℕ → K⟦X⟧ := fun k ↦ ((1 - (X : K⟦X⟧) ^ a k)⁻¹)
  let idx : Function.mulSupport g → ℕ := fun k ↦ a k.1 - 1
  have hidx_inj : Function.Injective idx := by
    intro k₁ k₂ h
    dsimp only [idx] at h
    have hk1 := hpos k₁.1
    have hk2 := hpos k₂.1
    exact Subtype.ext (ha_mono.injective (by omega))
  have hsupp : Function.mulSupport f ⊆ Set.range idx := by
    intro b hb
    rw [Function.mem_mulSupport] at hb
    dsimp only [f] at hb
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hb
    obtain ⟨k, hk⟩ := hb.1
    have hk_ne : g k ≠ 1 := by
      intro h1
      dsimp only [g] at h1
      rw [inv_one_sub_X_pow_eq_tsum K (hpos k), hk] at h1
      exact hb.2 h1
    refine ⟨⟨k, hk_ne⟩, ?_⟩
    have := hpos k
    dsimp only [idx]
    omega
  have hfg : ∀ k : Function.mulSupport g, f (idx k) = g k := by
    intro k
    have hk := hpos k.1
    have hsub : a k.1 - 1 + 1 = a k.1 := by omega
    have hmem : a k.1 ∈ Set.range a := ⟨k.1, rfl⟩
    dsimp only [f, g, idx]
    rw [hsub, ite_eq_left hmem, inv_one_sub_X_pow_eq_tsum K hk]
  exact (hasProd_iff_hasProd_of_ne_one_bij idx hidx_inj hsupp hfg).mp hprod

/-! ### 3. Generating function for `z(m)` (Corollary 4) -/

private lemma range_triangularNumber_succ_eq :
    Set.range (fun k : ℕ ↦ triangularNumber (k + 1)) = {x : ℕ | IsTriangularNumber x} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, isTriangularNumber_iff]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨k, rfl⟩

/-- **Corollary 4 (`cor:zgenerating`)**: the generating function for `z(m) = z₀(2m)` is
`∑_{m=0}^∞ z(m) X^m = ∏_{i=1}^∞ (1 - X^{i(i+1)/2})⁻¹`. -/
theorem hasProd_evenZeroCyclicityGenFun (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    HasProd (fun i : ℕ ↦ ((1 - (X : K⟦X⟧) ^ triangularNumber (i + 1))⁻¹))
      (evenZeroCyclicityGenFun K) := by
  classical
  have ha_mono : StrictMono (fun k : ℕ ↦ triangularNumber (k + 1)) := fun i j hij ↦
    triangularNumber_strictMonoOn (by simp) (by simp) (by omega)
  have hp := hasProd_restricted_range_eq_inv_one_sub_X_pow K
    (fun k : ℕ ↦ triangularNumber (k + 1)) ha_mono (by simp)
  convert hp using 2
  ext m
  simp only [coeff_evenZeroCyclicityGenFun, PowerSeries.coeff_mk,
    evenZeroCyclicityCount_eq_card_restricted]
  refine congrArg Nat.cast (congrArg Finset.card ?_)
  ext mu
  simp [Nat.Partition.restricted, range_triangularNumber_succ_eq]

/-- Product-form identity for `evenZeroCyclicityGenFun K`. -/
theorem evenZeroCyclicityGenFun_eq_tprod (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    evenZeroCyclicityGenFun K =
      ∏' i : ℕ, ((1 - (X : K⟦X⟧) ^ triangularNumber (i + 1))⁻¹) :=
  (hasProd_evenZeroCyclicityGenFun K).tprod_eq.symm

/-! ### 4. Generating function for `a(n)` (Theorem 1) -/

private lemma range_oblongNumber_succ_eq :
    Set.range (fun k : ℕ ↦ (k + 1) * (k + 2)) = {x : ℕ | IsOblongNumber x} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, isOblongNumber_iff, oblongNumber_eq_mul_succ]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact ⟨k, rfl⟩

private lemma multiset_sum_map_two_mul (s : Multiset ℕ) :
    (s.map (2 * ·)).sum = 2 * s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih]
    ring

private def evenZeroPartitionToOblong (m : ℕ) :
    {mu : m.Partition // IsTriangularPartition mu} ≃
      {nu : (2 * m).Partition // ∀ x ∈ nu.parts, IsOblongNumber x} where
  toFun mu :=
    ⟨{ parts := mu.1.parts.map (2 * ·)
       parts_pos := by
         intro y hy
         rw [Multiset.mem_map] at hy
         obtain ⟨x, hx, rfl⟩ := hy
         have := mu.1.parts_pos hx
         omega
       parts_sum := by
         rw [multiset_sum_map_two_mul, mu.1.parts_sum] },
     by
       intro y hy
       rw [Multiset.mem_map] at hy
       obtain ⟨x, hx, rfl⟩ := hy
       exact (isOblongNumber_iff_exists_triangular (2 * x)).mpr ⟨x, mu.2 x hx, rfl⟩⟩
  invFun nu :=
    ⟨{ parts := nu.1.parts.map (· / 2)
       parts_pos := by
         intro x hx
         rw [Multiset.mem_map] at hx
         obtain ⟨y, hy, rfl⟩ := hx
         obtain ⟨t, ht, rfl⟩ := (isOblongNumber_iff_exists_triangular y).mp (nu.2 y hy)
         have := pos_of_isTriangularNumber ht
         omega
       parts_sum := by
         have h2 : 2 * (nu.1.parts.map (· / 2)).sum = nu.1.parts.sum := by
           rw [← multiset_sum_map_two_mul, Multiset.map_map]
           congr 1
           conv_rhs => rw [← Multiset.map_id nu.1.parts]
           refine Multiset.map_congr rfl fun y hy ↦ ?_
           obtain ⟨t, _, rfl⟩ := (isOblongNumber_iff_exists_triangular y).mp (nu.2 y hy)
           simp only [Function.comp_apply, id_eq]
           omega
         have hsum := nu.1.parts_sum
         omega },
     by
       intro x hx
       rw [Multiset.mem_map] at hx
       obtain ⟨y, hy, rfl⟩ := hx
       obtain ⟨t, ht, rfl⟩ := (isOblongNumber_iff_exists_triangular y).mp (nu.2 y hy)
       simpa using ht⟩
  left_inv mu := by
    ext1
    apply Nat.Partition.ext
    simp
  right_inv nu := by
    ext1
    apply Nat.Partition.ext
    simp only [Multiset.map_map, Function.comp_apply]
    conv_rhs => rw [← Multiset.map_id nu.1.parts]
    refine Multiset.map_congr rfl fun y hy ↦ ?_
    obtain ⟨t, _, rfl⟩ := (isOblongNumber_iff_exists_triangular y).mp (nu.2 y hy)
    simp only [id_eq]
    omega

private lemma card_restricted_oblong_two_mul (m : ℕ) :
    (Nat.Partition.restricted (2 * m) IsOblongNumber).card = evenZeroCyclicityCount m := by
  rw [evenZeroCyclicityCount_eq_card_restricted, ← Fintype.card_coe, ← Fintype.card_coe]
  have e1 : ↥(Nat.Partition.restricted (2 * m) IsOblongNumber) ≃
      {nu : (2 * m).Partition // ∀ x ∈ nu.parts, IsOblongNumber x} :=
    Equiv.subtypeEquivRight fun nu ↦ by simp [Nat.Partition.restricted]
  have e2 : {mu : m.Partition // IsTriangularPartition mu} ≃
      ↥(Nat.Partition.restricted m IsTriangularNumber) :=
    Equiv.subtypeEquivRight fun mu ↦ (mem_restricted_isTriangularNumber_iff mu).symm
  exact Fintype.card_congr ((e1.trans (evenZeroPartitionToOblong m).symm).trans e2)

private lemma multiset_even_sum (s : Multiset ℕ) (h : ∀ x ∈ s, Even x) : Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.sum_cons]
    exact Even.add (h a (by simp)) (ih fun x hx ↦ h x (by simp [hx]))

private lemma card_restricted_oblong_two_mul_add_one (m : ℕ) :
    (Nat.Partition.restricted (2 * m + 1) IsOblongNumber).card = 0 := by
  rw [Nat.Partition.restricted, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro nu _ hnu
  have heven : Even nu.parts.sum := by
    refine multiset_even_sum nu.parts fun y hy ↦ ?_
    obtain ⟨t, _, rfl⟩ := (isOblongNumber_iff_exists_triangular y).mp (hnu y hy)
    exact even_two_mul t
  rw [nu.parts_sum] at heven
  exact Nat.not_even_two_mul_add_one m heven

/-- Even-indexed generating series for `z₀(2m) = z(m)`. -/
noncomputable def evenPartZeroCyclicityGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (zeroCyclicityCount n : R) else 0

/-- Even-indexed generating series for `a(2m)`. -/
noncomputable def evenPartAttainableGenFun (R : Type*) [CommSemiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ if Even n then (attainableCount n : R) else 0

private lemma coeff_evenPartZeroCyclicityGenFun_two_mul (R : Type*) [CommSemiring R] (m : ℕ) :
    (evenPartZeroCyclicityGenFun R).coeff (2 * m) = (evenZeroCyclicityCount m : R) := by
  simp [evenPartZeroCyclicityGenFun, evenZeroCyclicityCount_def]

private lemma coeff_evenPartZeroCyclicityGenFun_two_mul_add_one (R : Type*) [CommSemiring R]
    (m : ℕ) :
    (evenPartZeroCyclicityGenFun R).coeff (2 * m + 1) = 0 := by
  simp [evenPartZeroCyclicityGenFun]

private lemma coeff_evenPartAttainableGenFun_two_mul (R : Type*) [CommSemiring R] (m : ℕ) :
    (evenPartAttainableGenFun R).coeff (2 * m) = (attainableCount (2 * m) : R) := by
  simp [evenPartAttainableGenFun]

private lemma coeff_evenPartAttainableGenFun_two_mul_add_one (R : Type*) [CommSemiring R] (m : ℕ) :
    (evenPartAttainableGenFun R).coeff (2 * m + 1) = 0 := by
  simp [evenPartAttainableGenFun]

/-- Generating function for `z₀(2m) X^{2m}` as the infinite product over oblong numbers
`i * (i + 1)`. -/
theorem hasProd_evenPartZeroCyclicityGenFun (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    HasProd (fun i : ℕ ↦ ((1 - (X : K⟦X⟧) ^ ((i + 1) * (i + 2)))⁻¹))
      (evenPartZeroCyclicityGenFun K) := by
  classical
  have ha_mono : StrictMono (fun k : ℕ ↦ (k + 1) * (k + 2)) := fun i j hij ↦ by nlinarith
  have hp := hasProd_restricted_range_eq_inv_one_sub_X_pow K
    (fun k : ℕ ↦ (k + 1) * (k + 2)) ha_mono (by decide)
  convert hp using 2
  ext n
  have hset : (Nat.Partition.restricted n (· ∈ Set.range fun k : ℕ ↦ (k + 1) * (k + 2))) =
      Nat.Partition.restricted n IsOblongNumber := by
    ext nu
    simp [Nat.Partition.restricted, range_oblongNumber_succ_eq]
  rw [PowerSeries.coeff_mk, hset]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, coeff_evenPartZeroCyclicityGenFun_two_mul, card_restricted_oblong_two_mul]
  · rw [coeff_evenPartZeroCyclicityGenFun_two_mul_add_one, card_restricted_oblong_two_mul_add_one,
      Nat.cast_zero]

/-- Identity `(1 - X^2) * ∑_{m=0}^∞ a(2m) X^{2m} = ∑_{m=0}^∞ z₀(2m) X^{2m}`. -/
theorem one_sub_X_sq_mul_evenPartAttainableGenFun (R : Type*) [CommRing R] :
    (1 - (X : R⟦X⟧) ^ 2) * evenPartAttainableGenFun R = evenPartZeroCyclicityGenFun R := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, coeff_evenPartZeroCyclicityGenFun_two_mul]
    rcases m with _ | k
    · simp [evenPartAttainableGenFun]
    · have hle : 2 ≤ 2 * (k + 1) := by omega
      have hsub : 2 * (k + 1) - 2 = 2 * k := by omega
      rw [ite_eq_left hle, hsub, coeff_evenPartAttainableGenFun_two_mul,
        coeff_evenPartAttainableGenFun_two_mul, attainableCount_two_mul_succ]
      push_cast
      ring
  · rw [coeff_evenPartZeroCyclicityGenFun_two_mul_add_one,
      coeff_evenPartAttainableGenFun_two_mul_add_one]
    split_ifs with hle
    · have hsub : 2 * m + 1 - 2 = 2 * (m - 1) + 1 := by omega
      rw [hsub, coeff_evenPartAttainableGenFun_two_mul_add_one, sub_self]
    · simp

/-- Identity `A(X) = (1 + X) * ∑_{m=0}^∞ a(2m) X^{2m}` reflecting `a(2m + 1) = a(2m)`. -/
theorem attainableGenFun_eq_one_add_X_mul_evenPartAttainableGenFun (R : Type*) [CommSemiring R] :
    attainableGenFun R = (1 + (X : R⟦X⟧)) * evenPartAttainableGenFun R := by
  ext n
  rw [add_mul, one_mul, map_add, coeff_attainableGenFun]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [← two_mul, coeff_evenPartAttainableGenFun_two_mul]
    rcases m with _ | k
    · simp [PowerSeries.coeff_zero_X_mul]
    · have hsub : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [hsub, PowerSeries.coeff_succ_X_mul, coeff_evenPartAttainableGenFun_two_mul_add_one,
        add_zero]
  · rw [coeff_evenPartAttainableGenFun_two_mul_add_one, PowerSeries.coeff_succ_X_mul,
      coeff_evenPartAttainableGenFun_two_mul, zero_add, attainableCount_two_mul_add_one]

/-- Product-expansion form of **Theorem 1 (`theorem:attainablepartitionfunction`)**:
`(1 - X) * A(X) = ∏_{i=1}^∞ (1 - X^{i(i+1)})⁻¹`. -/
theorem one_sub_X_mul_attainableGenFun_eq_tprod (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    (1 - (X : K⟦X⟧)) * attainableGenFun K =
      ∏' i : ℕ, ((1 - (X : K⟦X⟧) ^ ((i + 1) * (i + 2)))⁻¹) := by
  rw [attainableGenFun_eq_one_add_X_mul_evenPartAttainableGenFun, ← mul_assoc,
    show (1 - (X : K⟦X⟧)) * (1 + (X : K⟦X⟧)) = 1 - (X : K⟦X⟧) ^ 2 by ring,
    one_sub_X_sq_mul_evenPartAttainableGenFun,
    ← (hasProd_evenPartZeroCyclicityGenFun K).tprod_eq]

/-- `HasProd` form of **Theorem 1 (`theorem:attainablepartitionfunction`)**. -/
theorem hasProd_attainableGenFun (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    HasProd (fun i : ℕ ↦ ((1 - (X : K⟦X⟧) ^ ((i + 1) * (i + 2)))⁻¹))
      ((1 - (X : K⟦X⟧)) * attainableGenFun K) := by
  rw [one_sub_X_mul_attainableGenFun_eq_tprod]
  exact (hasProd_evenPartZeroCyclicityGenFun K).multipliable.hasProd

/-- **Theorem 1 (`theorem:attainablepartitionfunction`)**: the generating function for the
number of attainable partitions of `n` is
`A(X) = (1 - X)⁻¹ * ∏_{i=1}^∞ (1 - X^{i(i+1)})⁻¹`. -/
theorem attainableGenFun_eq_inv_one_sub_X_mul_tprod (K : Type*) [Field K] [TopologicalSpace K]
    [T2Space K] [IsTopologicalRing K] :
    attainableGenFun K =
      (1 - (X : K⟦X⟧))⁻¹ * ∏' i : ℕ, ((1 - (X : K⟦X⟧) ^ ((i + 1) * (i + 2)))⁻¹) := by
  rw [← one_sub_X_mul_attainableGenFun_eq_tprod, ← mul_assoc,
    show (1 - (X : K⟦X⟧)) = (1 - (X : K⟦X⟧) ^ 1) by rw [pow_one],
    inv_one_sub_X_pow_eq_tsum K le_rfl, pow_one]
  simp_rw [one_mul]
  have h0 : constantCoeff (X : K⟦X⟧) = 0 := constantCoeff_X
  have hmul : (∑' j : ℕ, (X : K⟦X⟧) ^ j) * (1 - (X : K⟦X⟧)) = 1 :=
    tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
  rw [hmul, one_mul]

end Papers.arxiv_2111_12031

end
