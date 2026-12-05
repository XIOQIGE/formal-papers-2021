module

/- Source paper attribution (adapted work):
Hartosh Singh Bal and Gaurav Bhatnagar, "Stanley--Elder--Fine theorems for colored partitions",
arXiv:2102.03486 (submitted 2021-02-05, updated 2021-03-04), https://arxiv.org/abs/2102.03486.
Copyright © 2021 Hartosh Singh Bal and Gaurav Bhatnagar.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2102_03486.ColoredAtLeast

/-!
# Partitions with $k$ Colors of $k$ and Plane Partitions

Formalization of Section 5 (``) of Hartosh Singh Bal and Gaurav Bhatnagar,
*Stanley--Elder--Fine theorems for colored partitions* (`arXiv:2102.03486`, revised 2021-03-04),
concerning colored partitions where each part size `k` comes in `k` colors (`α = id`), their
generating series and equinumerosity with plane partitions (`PlanePartition`), explicit sum and
difference formulas for `F_k(n)` and `G_k(n)`, the Section 5 Stanley--Elder--Fine theorem
`F_k(n) = k * (G_k(n) - G_k(n - k))`, and concrete evaluation witnesses.

## Main declarations

- Partition counts and plane-partition / generating-series bridges:
  - `Papers.arxiv_2102_03486.kColoredCount`,
    `Papers.arxiv_2102_03486.kColoredCount_eq_card`,
    `Papers.arxiv_2102_03486.kColoredCount_eq_card_planePartition`,
    `Papers.arxiv_2102_03486.powerSeries_kColoredCount_eq_planePartition`,
    `Papers.arxiv_2102_03486.hasProd_powerSeries_kColoredCount`,
    `Papers.arxiv_2102_03486.tprod_powerSeries_kColoredCount`.
- Frequency and at-least-`k` occurrence functions:
  - `Papers.arxiv_2102_03486.kColoredTotalFreq`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast`.
- Explicit sum and difference formulas:
  - `Papers.arxiv_2102_03486.kColoredTotalAtLeast_eq_sum`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_add_sum`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_sub_le`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_sub`,
    `Papers.arxiv_2102_03486.kColoredTotalFreq_eq_mul_sum`.
- Section 5 Stanley--Elder--Fine theorem:
  - `Papers.arxiv_2102_03486.stanleyElderFine_kColored`,
    `Papers.arxiv_2102_03486.stanleyElderFine_kColored_add`,
    `Papers.arxiv_2102_03486.natCast_stanleyElderFine_kColored`.
- Non-vacuity and numerical verification witnesses:
  - `Papers.arxiv_2102_03486.kColoredCount_two`,
    `Papers.arxiv_2102_03486.kColoredCount_three`,
    `Papers.arxiv_2102_03486.exists_kColored_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 5 (``, `lines 568-596`):
  - Generating product $\prod_{k=1}^\infty (1 - q^k)^{-k}$ and plane-partition bridge
    (`lines 352, 570-571`): `Papers.arxiv_2102_03486.kColoredCount`,
    `Papers.arxiv_2102_03486.kColoredCount_eq_card_planePartition`,
    `Papers.arxiv_2102_03486.powerSeries_kColoredCount_eq_planePartition`,
    `Papers.arxiv_2102_03486.hasProd_powerSeries_kColoredCount`,
    `Papers.arxiv_2102_03486.tprod_powerSeries_kColoredCount`.
  - Functions $F_k(n)$ and $G_k(n)$ for `α = id` (`lines 573-577`):
    `Papers.arxiv_2102_03486.kColoredTotalFreq`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast`.
  - Explicit formula for $G_k(n)$ (`line 585`):
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_eq_sum`.
  - Difference identity for $G_k(n) - G_k(n - k)$ (`line 589`):
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_add_sum`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_sub_le`,
    `Papers.arxiv_2102_03486.kColoredTotalAtLeast_sub`.
  - Frequency sum formula for $F_k(n)$ (`line 592`):
    `Papers.arxiv_2102_03486.kColoredTotalFreq_eq_mul_sum`.
  - Main theorem $F_k(n) = k(G_k(n) - G_k(n - k))$ (`lines 575-581`):
    `Papers.arxiv_2102_03486.stanleyElderFine_kColored`,
    `Papers.arxiv_2102_03486.stanleyElderFine_kColored_add`,
    `Papers.arxiv_2102_03486.natCast_stanleyElderFine_kColored`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Counts, Plane-Partition Bridge, and Generating Series -/

/-- Number `h(n)` of colored partitions of `n` in which each part size `k` comes in `k`
colors (`α = id`). -/
noncomputable def kColoredCount (n : ℕ) : ℕ :=
  weightedPartitionCount id n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.kColoredCount`. -/
theorem kColoredCount_def (n : ℕ) :
    kColoredCount n = weightedPartitionCount id n :=
  rfl

/-- Cardinality of `ColoredPartition id n` equals `kColoredCount n`. -/
theorem kColoredCount_eq_card (n : ℕ) :
    kColoredCount n = Fintype.card (ColoredPartition id n) := by
  rw [kColoredCount_def, card_coloredPartition]

/-- **Plane-partition bridge**: the number `kColoredCount n` of partitions of `n` where each part
`k` comes in `k` colors equals the number of plane partitions of volume `n`. -/
theorem kColoredCount_eq_card_planePartition (n : ℕ) :
    kColoredCount n = Nat.card {π : PlanePartition // π.volume = n} := by
  rw [kColoredCount_def, weightedPartitionCount_id]

/-- At `n = 0`, `kColoredCount 0 = 1`. -/
@[simp, grind =] theorem kColoredCount_zero :
    kColoredCount 0 = 1 := by
  rw [kColoredCount_def, weightedPartitionCount_zero]

/-- At `n = 1`, `kColoredCount 1 = 1`. -/
@[simp, grind =] theorem kColoredCount_one :
    kColoredCount 1 = 1 := by
  rw [kColoredCount_def, weightedPartitionCount_one, id_eq]

/-- For every `n : ℕ`, `0 < kColoredCount n`. -/
theorem kColoredCount_pos (n : ℕ) : 0 < kColoredCount n := by
  rw [kColoredCount_def]
  exact weightedPartitionCount_pos (by decide : 1 ≤ id 1) n

/-- `kColoredCount` is monotone in `n`. -/
theorem kColoredCount_mono : Monotone kColoredCount := by
  rw [show kColoredCount = weightedPartitionCount id from funext kColoredCount_def]
  exact monotone_weightedPartitionCount_of_one_le (by decide : 1 ≤ id 1)

private lemma powerSeries_kColoredCount_eq_weightedPartitionSeries (R : Type*) [Semiring R] :
    (PowerSeries.mk fun n ↦ (kColoredCount n : R)) = PowerSeries.weightedPartitionSeries R id := by
  ext n
  rw [PowerSeries.coeff_mk, kColoredCount_def, PowerSeries.coeff_weightedPartitionSeries]

/-- Over any commutative ring `R`, the generating series of `kColoredCount` equals
`PlanePartition.generatingSeries R`. -/
theorem powerSeries_kColoredCount_eq_planePartition (R : Type*) [CommRing R] :
    (PowerSeries.mk fun n ↦ (kColoredCount n : R)) = PlanePartition.generatingSeries R := by
  rw [powerSeries_kColoredCount_eq_weightedPartitionSeries, PowerSeries.weightedPartitionSeries_id]

/-- **Euler infinite product (`HasProd` form)**: over any topological commutative ring `R`,
$\prod_{m \ge 0} ((1 - X^{m+1})^{-1})^{m+1}$ converges to the generating series of `kColoredCount`
in `PowerSeries.WithPiTopology`. -/
theorem hasProd_powerSeries_kColoredCount (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasProd
      (fun m : ℕ ↦
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧))
      (PowerSeries.mk fun n ↦ (kColoredCount n : R)) := by
  rw [powerSeries_kColoredCount_eq_weightedPartitionSeries]
  simpa only [id_eq] using PowerSeries.hasProd_weightedPartitionSeries (R := R) id

/-- **Euler infinite product (`tprod` form)**: over any Hausdorff topological commutative ring
`R`, the generating series of `kColoredCount` equals
$\prod'_{m : \mathbb{N}} ((1 - X^{m+1})^{-1})^{m+1}$. -/
theorem tprod_powerSeries_kColoredCount (R : Type*) [CommRing R] [TopologicalSpace R]
    [T2Space R] :
    (PowerSeries.mk fun n ↦ (kColoredCount n : R)) =
      ∏' m : ℕ,
        (((PowerSeries.oneSubXPowUnit R (m + 1) m.succ_ne_zero)⁻¹ ^ (m + 1) : R⟦X⟧ˣ) : R⟦X⟧) :=
  (hasProd_powerSeries_kColoredCount R).tprod_eq.symm

/-! ### Frequency and At-Least-$k$ Occurrence Functions for `α = id` -/

/-- Total frequency `F_k(n)` of part size `k` (across all `k` colors) summed over all
`k`-colored partitions `ColoredPartition id n`. -/
noncomputable def kColoredTotalFreq (k n : ℕ) : ℕ :=
  coloredTotalFreq id k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.kColoredTotalFreq`. -/
theorem kColoredTotalFreq_def (k n : ℕ) :
    kColoredTotalFreq k n = coloredTotalFreq id k n :=
  rfl

/-- At `n = 0`, `kColoredTotalFreq k 0 = 0`. -/
@[simp, grind =] theorem kColoredTotalFreq_zero_right (k : ℕ) :
    kColoredTotalFreq k 0 = 0 := by
  rw [kColoredTotalFreq_def, coloredTotalFreq_zero_right]

/-- At `k = 0`, `kColoredTotalFreq 0 n = 0`. -/
@[simp, grind =] theorem kColoredTotalFreq_zero_left (n : ℕ) :
    kColoredTotalFreq 0 n = 0 := by
  rw [kColoredTotalFreq_def, coloredTotalFreq_zero_left]

/-- If `n < k`, then `kColoredTotalFreq k n = 0`. -/
theorem kColoredTotalFreq_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    kColoredTotalFreq k n = 0 := by
  rw [kColoredTotalFreq_def]
  exact coloredTotalFreq_eq_zero_of_lt h

/-- Recurrence for `kColoredTotalFreq`: for `1 ≤ k ≤ n`,
`kColoredTotalFreq k n = kColoredTotalFreq k (n - k) + k * kColoredCount (n - k)`. -/
theorem kColoredTotalFreq_rec {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    kColoredTotalFreq k n = kColoredTotalFreq k (n - k) + k * kColoredCount (n - k) := by
  rw [kColoredTotalFreq_def, kColoredTotalFreq_def, kColoredCount_def]
  simpa only [id_eq] using coloredTotalFreq_rec id hk hkn

/-- Total count `G_k(n)` of colored parts appearing at least `k` times, summed over all
`ColoredPartition id n`. -/
noncomputable def kColoredTotalAtLeast (k n : ℕ) : ℕ :=
  coloredTotalAtLeast id k n

/-- Definitional unfolding of `Papers.arxiv_2102_03486.kColoredTotalAtLeast`. -/
theorem kColoredTotalAtLeast_def (k n : ℕ) :
    kColoredTotalAtLeast k n = coloredTotalAtLeast id k n :=
  rfl

/-- At `n = 0`, `kColoredTotalAtLeast k 0 = 0`. -/
@[simp, grind =] theorem kColoredTotalAtLeast_zero_right (k : ℕ) :
    kColoredTotalAtLeast k 0 = 0 := by
  rw [kColoredTotalAtLeast_def, coloredTotalAtLeast_zero_right]

/-- At `k = 0`, `kColoredTotalAtLeast 0 n` counts all distinct colored parts across
`ColoredPartition id n`. -/
theorem kColoredTotalAtLeast_zero_left (n : ℕ) :
    kColoredTotalAtLeast 0 n = ∑ Λ : ColoredPartition id n, Λ.parts.toFinset.card := by
  rw [kColoredTotalAtLeast_def, coloredTotalAtLeast_def]
  exact Finset.sum_congr rfl fun Λ _ ↦ coloredAtLeast_zero_right Λ

/-- If `n < k`, then `kColoredTotalAtLeast k n = 0`. -/
theorem kColoredTotalAtLeast_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    kColoredTotalAtLeast k n = 0 := by
  rw [kColoredTotalAtLeast_def]
  exact coloredTotalAtLeast_eq_zero_of_lt h

/-! ### Explicit Sum and Difference Formulas -/

/-- Explicit sum representation for `kColoredTotalAtLeast`: for `1 ≤ k` and all `n : ℕ`,
`kColoredTotalAtLeast k n = ∑ m ∈ Finset.Icc 1 (n / k), m * kColoredCount (n - m * k)`. -/
theorem kColoredTotalAtLeast_eq_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalAtLeast k n =
      ∑ m ∈ Finset.Icc 1 (n / k), m * kColoredCount (n - m * k) := by
  rw [kColoredTotalAtLeast_def, coloredTotalAtLeast_eq_sum id hk n]
  simp only [id_eq, kColoredCount_def]

/-- `kColoredTotalAtLeast k` is monotone in `n` whenever `1 ≤ k`. -/
theorem kColoredTotalAtLeast_mono {k : ℕ} (hk : 1 ≤ k) :
    Monotone (kColoredTotalAtLeast k) := by
  intro m n hmn
  rw [kColoredTotalAtLeast_eq_sum hk m, kColoredTotalAtLeast_eq_sum hk n]
  calc ∑ j ∈ Finset.Icc 1 (m / k), j * kColoredCount (m - j * k)
      ≤ ∑ j ∈ Finset.Icc 1 (m / k), j * kColoredCount (n - j * k) :=
        Finset.sum_le_sum fun j _ ↦
          Nat.mul_le_mul_left j (kColoredCount_mono (Nat.sub_le_sub_right hmn (j * k)))
    _ ≤ ∑ j ∈ Finset.Icc 1 (n / k), j * kColoredCount (n - j * k) :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (Nat.div_le_div_right hmn))

/-- Additive shift-difference identity for `kColoredTotalAtLeast`: for `1 ≤ k` and all `n : ℕ`,
`kColoredTotalAtLeast k (n - k) + ∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k) =`
`kColoredTotalAtLeast k n`. -/
theorem kColoredTotalAtLeast_add_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalAtLeast k (n - k) + ∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k) =
      kColoredTotalAtLeast k n := by
  rcases lt_or_ge n k with hlt | hle
  · have hsub : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
    have hdiv : n / k = 0 := Nat.div_eq_of_lt hlt
    simp [hsub, hdiv, kColoredTotalAtLeast_eq_zero_of_lt hlt]
  · rw [kColoredTotalAtLeast_eq_sum hk (n - k), kColoredTotalAtLeast_eq_sum hk n]
    have hdiv_pos : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by simpa using hle)
    have hdiv_sub : (n - k) / k + 1 = n / k := by
      rw [← Nat.add_div_right (n - k) hk, Nat.sub_add_cancel hle]
    have hshift :
        (∑ m ∈ Finset.Icc 1 ((n - k) / k), m * kColoredCount (n - k - m * k)) =
          ∑ j ∈ Finset.Icc 2 (n / k), (j - 1) * kColoredCount (n - j * k) := by
      refine Finset.sum_bij (fun m _ ↦ m + 1) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        omega
      · intro _ _ _ _ h
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m _
        rw [Nat.add_sub_cancel, Nat.sub_sub, add_mul, one_mul, add_comm]
    have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hpred :
        (∑ j ∈ Finset.Icc 2 (n / k), (j - 1) * kColoredCount (n - j * k)) =
          ∑ j ∈ Finset.Icc 1 (n / k), (j - 1) * kColoredCount (n - j * k) := by
      rw [hIcc, Finset.sum_insert (by simp), Nat.sub_self, zero_mul, zero_add]
    rw [hshift, hpred, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    calc (j - 1) * kColoredCount (n - j * k) + kColoredCount (n - j * k)
        = (j - 1 + 1) * kColoredCount (n - j * k) := by rw [add_mul, one_mul]
      _ = j * kColoredCount (n - j * k) := by rw [Nat.sub_add_cancel hj.1]

/-- Monotonicity of `kColoredTotalAtLeast` at `n - k ≤ n` for `1 ≤ k`. -/
theorem kColoredTotalAtLeast_sub_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalAtLeast k (n - k) ≤ kColoredTotalAtLeast k n :=
  Nat.le.intro (kColoredTotalAtLeast_add_sum hk n)

/-- Subtraction identity for `kColoredTotalAtLeast`: for `1 ≤ k` and all `n : ℕ`,
`kColoredTotalAtLeast k n - kColoredTotalAtLeast k (n - k) =`
`∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k)`. -/
theorem kColoredTotalAtLeast_sub {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalAtLeast k n - kColoredTotalAtLeast k (n - k) =
      ∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k) :=
  Nat.sub_eq_of_eq_add ((kColoredTotalAtLeast_add_sum hk n).symm.trans (add_comm _ _))

/-- Explicit sum representation for `kColoredTotalFreq`: for `1 ≤ k` and all `n : ℕ`,
`kColoredTotalFreq k n = k * ∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k)`. -/
theorem kColoredTotalFreq_eq_mul_sum {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalFreq k n = k * ∑ j ∈ Finset.Icc 1 (n / k), kColoredCount (n - j * k) := by
  rw [kColoredTotalFreq_def, coloredTotalFreq_eq_mul_sum id hk n]
  simp only [id_eq, kColoredCount_def]

/-! ### Section 5: Stanley--Elder--Fine Theorem for $k$ Colors of $k$ -/

/-- **Stanley--Elder--Fine theorem for partitions with `k` colors of `k`**: for every `1 ≤ k`
and `n : ℕ`, the total frequency `kColoredTotalFreq k n` equals
`k * (kColoredTotalAtLeast k n - kColoredTotalAtLeast k (n - k))`. -/
theorem stanleyElderFine_kColored {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalFreq k n =
      k * (kColoredTotalAtLeast k n - kColoredTotalAtLeast k (n - k)) := by
  rw [kColoredTotalFreq_eq_mul_sum hk n, kColoredTotalAtLeast_sub hk n]

/-- Subtraction-free additive form of `stanleyElderFine_kColored`: for every `1 ≤ k` and `n : ℕ`,
`kColoredTotalFreq k n + k * kColoredTotalAtLeast k (n - k) = k * kColoredTotalAtLeast k n`. -/
theorem stanleyElderFine_kColored_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    kColoredTotalFreq k n + k * kColoredTotalAtLeast k (n - k) =
      k * kColoredTotalAtLeast k n := by
  rw [kColoredTotalFreq_eq_mul_sum hk n, ← mul_add, add_comm,
    kColoredTotalAtLeast_add_sum hk n]

/-- Ring-cast difference form of `stanleyElderFine_kColored` over any ring `R` (in particular
`R = ℤ`): for every `1 ≤ k` and `n : ℕ`,
`(kColoredTotalFreq k n : R) = (k : R) * ((kColoredTotalAtLeast k n : R) -`
`(kColoredTotalAtLeast k (n - k) : R))`. -/
theorem natCast_stanleyElderFine_kColored (R : Type*) [Ring R] {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (kColoredTotalFreq k n : R) =
      (k : R) * ((kColoredTotalAtLeast k n : R) - (kColoredTotalAtLeast k (n - k) : R)) := by
  have h := congrArg (Nat.cast (R := R)) (stanleyElderFine_kColored_add hk n)
  push_cast at h
  rw [mul_sub]
  exact eq_sub_of_add_eq h

/-! ### Non-Vacuity and Numerical Verification Witnesses -/

/-- Exact value `kColoredCount 2 = 3` (matching `Nat.card {π : PlanePartition // π.volume = 2}`).
-/
theorem kColoredCount_two : kColoredCount 2 = 3 := by
  rw [kColoredCount_eq_card_planePartition, PlanePartition.natCard_volume_two]

/-- Exact value `kColoredCount 3 = 6` (matching `Nat.card {π : PlanePartition // π.volume = 3}`).
-/
theorem kColoredCount_three : kColoredCount 3 = 6 := by
  rw [kColoredCount_eq_card_planePartition, PlanePartition.natCard_volume_three]

/-- At `n = 2`, `kColoredTotalFreq 1 2 = 2`. -/
theorem kColoredTotalFreq_one_two : kColoredTotalFreq 1 2 = 2 := by
  rw [kColoredTotalFreq_eq_mul_sum (k := 1) le_rfl 2, show (2 : ℕ) / 1 = 2 by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp

/-- At `n = 2`, `kColoredTotalFreq 2 2 = 2`. -/
theorem kColoredTotalFreq_two_two : kColoredTotalFreq 2 2 = 2 := by
  rw [kColoredTotalFreq_eq_mul_sum (k := 2) (by decide) 2, show (2 : ℕ) / 2 = 1 by decide,
    Finset.Icc_self, Finset.sum_singleton]
  simp

/-- At `n = 1`, `kColoredTotalAtLeast 1 1 = 1`. -/
theorem kColoredTotalAtLeast_one_one : kColoredTotalAtLeast 1 1 = 1 := by
  rw [kColoredTotalAtLeast_eq_sum (k := 1) le_rfl 1, show (1 : ℕ) / 1 = 1 by decide,
    Finset.Icc_self, Finset.sum_singleton]
  simp

/-- At `n = 2`, `kColoredTotalAtLeast 1 2 = 3`. -/
theorem kColoredTotalAtLeast_one_two : kColoredTotalAtLeast 1 2 = 3 := by
  rw [kColoredTotalAtLeast_eq_sum (k := 1) le_rfl 2, show (2 : ℕ) / 1 = 2 by decide,
    show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
  simp

/-- At `n = 2`, `kColoredTotalAtLeast 2 2 = 1`. -/
theorem kColoredTotalAtLeast_two_two : kColoredTotalAtLeast 2 2 = 1 := by
  rw [kColoredTotalAtLeast_eq_sum (k := 2) (by decide) 2, show (2 : ℕ) / 2 = 1 by decide,
    Finset.Icc_self, Finset.sum_singleton]
  simp

/-- At `n = 3`, `kColoredTotalFreq 1 3 = 5`. -/
theorem kColoredTotalFreq_one_three : kColoredTotalFreq 1 3 = 5 := by
  rw [kColoredTotalFreq_eq_mul_sum (k := 1) le_rfl 3, show (3 : ℕ) / 1 = 3 by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [kColoredCount_two]

/-- At `n = 3`, `kColoredTotalAtLeast 1 3 = 8`. -/
theorem kColoredTotalAtLeast_one_three : kColoredTotalAtLeast 1 3 = 8 := by
  rw [kColoredTotalAtLeast_eq_sum (k := 1) le_rfl 3, show (3 : ℕ) / 1 = 3 by decide,
    show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [kColoredCount_two]

/-- Bundled non-vacuity and separation witness for `k`-colored partitions (`α = id`):
- concrete distinct `ColoredPartition id 2` partitions `Λ₁ = {(1, 0), (1, 0)}` and
  `Λ₂ = {(2, 1)}` with `coloredSizeFreq Λ₁ 1 = 2 ≠ 1 = coloredAtLeast Λ₁ 1`;
- plane-partition count agreements at `n = 2` (`3`) and `n = 3` (`6`);
- exact values at `n = 1, 2, 3` checking `stanleyElderFine_kColored` at `(k, n) = (1, 2)`,
  `(2, 2)`, and `(1, 3)` (including the `ℤ`-cast form), together with separation
  `kColoredTotalFreq 1 2 ≠ kColoredTotalAtLeast 1 2` (`2 ≠ 3`). -/
theorem exists_kColored_witness :
    (∃ Λ₁ Λ₂ : ColoredPartition id 2, Λ₁ ≠ Λ₂ ∧
      coloredSizeFreq Λ₁ 1 = 2 ∧ coloredAtLeast Λ₁ 1 = 1 ∧
      coloredSizeFreq Λ₂ 2 = 1 ∧ coloredAtLeast Λ₂ 1 = 1) ∧
    kColoredCount 2 = 3 ∧
    Nat.card {π : PlanePartition // π.volume = 2} = 3 ∧
    kColoredCount 3 = 6 ∧
    Nat.card {π : PlanePartition // π.volume = 3} = 6 ∧
    kColoredTotalFreq 1 2 = 2 ∧
    kColoredTotalFreq 2 2 = 2 ∧
    kColoredTotalAtLeast 1 1 = 1 ∧
    kColoredTotalAtLeast 1 2 = 3 ∧
    kColoredTotalAtLeast 2 2 = 1 ∧
    kColoredTotalFreq 1 2 ≠ kColoredTotalAtLeast 1 2 ∧
    kColoredTotalFreq 1 2 = 1 * (kColoredTotalAtLeast 1 2 - kColoredTotalAtLeast 1 (2 - 1)) ∧
    kColoredTotalFreq 2 2 = 2 * (kColoredTotalAtLeast 2 2 - kColoredTotalAtLeast 2 (2 - 2)) ∧
    (kColoredTotalFreq 1 3 : ℤ) =
      (1 : ℤ) * ((kColoredTotalAtLeast 1 3 : ℤ) - (kColoredTotalAtLeast 1 (3 - 1) : ℤ)) := by
  let Λ₁ : ColoredPartition id 2 :=
    ((ColoredPartition.empty id).insertPart 1 0 zero_lt_one (by decide)).insertPart
      1 0 zero_lt_one (by decide)
  let Λ₂ : ColoredPartition id 2 :=
    ((ColoredPartition.empty id).insertPart 2 1 (by decide) (by decide)).cast (zero_add 2)
  have hne : Λ₁ ≠ Λ₂ := by
    intro h
    have hp := congrArg ColoredPartition.parts h
    have hmem : (2, 1) ∈ Λ₁.parts := by
      rw [hp]
      simp [Λ₂]
    simp [Λ₁] at hmem
  have hf1 : coloredSizeFreq Λ₁ 1 = 2 := by
    rw [coloredSizeFreq_def]
    simp [Λ₁]
  have ha1 : coloredAtLeast Λ₁ 1 = 1 := by
    rw [coloredAtLeast_def]
    have hs : Λ₁.parts.toFinset = {(1, 0)} := by ext p; simp [Λ₁]
    rw [hs, Finset.filter_singleton, ite_eq_left (by simp [Λ₁]), Finset.card_singleton]
  have hf2 : coloredSizeFreq Λ₂ 2 = 1 := by
    rw [coloredSizeFreq_def]
    simp [Λ₂, Finset.sum_range_succ]
  have ha2 : coloredAtLeast Λ₂ 1 = 1 := by
    rw [coloredAtLeast_def]
    have hs : Λ₂.parts.toFinset = {(2, 1)} := by ext p; simp [Λ₂]
    rw [hs, Finset.filter_singleton, ite_eq_left (by simp [Λ₂]), Finset.card_singleton]
  refine ⟨⟨Λ₁, Λ₂, hne, hf1, ha1, hf2, ha2⟩,
    kColoredCount_two, PlanePartition.natCard_volume_two,
    kColoredCount_three, PlanePartition.natCard_volume_three,
    kColoredTotalFreq_one_two, kColoredTotalFreq_two_two,
    kColoredTotalAtLeast_one_one, kColoredTotalAtLeast_one_two,
    kColoredTotalAtLeast_two_two, ?_, ?_, ?_, ?_⟩
  · simp [kColoredTotalFreq_one_two, kColoredTotalAtLeast_one_two]
  · exact stanleyElderFine_kColored (k := 1) le_rfl 2
  · exact stanleyElderFine_kColored (k := 2) (by decide) 2
  · exact natCast_stanleyElderFine_kColored ℤ (k := 1) le_rfl 3

end Papers.arxiv_2102_03486
