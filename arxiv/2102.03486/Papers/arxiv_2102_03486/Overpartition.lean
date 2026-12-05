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

public import Papers.arxiv_2102_03486.OverpartitionEquiv
public import Papers.arxiv_2102_03486.OverpartitionAncillary

/-!
# Mixed Stanley--Elder--Fine Theorems for Colored Overpartitions and Odd-Overlined Partitions

Formalization of the first main theorem of Section 6 (``, lines 662-672)
of Hartosh Singh Bal and Gaurav Bhatnagar, *Stanley--Elder--Fine theorems for colored partitions*
(`arXiv:2102.03486`, revised 2021-03-04), together with `(1, 1)` frequency bridges to
`Nat.Partition.overpartitions` and concrete non-vacuity witnesses.

The underlying `(r, s)`-colored overpartition and odd-overlined partition types
(`ColoredOverpartition` and `ColoredOddOverlined`) live in `OverpartitionDefs`, and their
equinumerosity, `(1, 1)` equivalences, Table 1 decompositions, and formal generating series
product identities live in `OverpartitionEquiv`.

## Main declarations

- Mixed frequency and at-least-`k` counts on `ColoredOverpartition` and `ColoredOddOverlined`:
  - `Papers.arxiv_2102_03486.overpartOrdTotalFreq`,
    `Papers.arxiv_2102_03486.overpartOrdTotalAtLeast`,
    `Papers.arxiv_2102_03486.overpartDistTotalFreq`,
    `Papers.arxiv_2102_03486.oddOverlinedOrdTotalFreq`,
    `Papers.arxiv_2102_03486.oddOverlinedOrdTotalAtLeast`,
    `Papers.arxiv_2102_03486.oddOverlinedOddTotalFreq`,
    `Papers.arxiv_2102_03486.oddOverlinedOddTotalAtLeast`.
- Mixed Stanley--Elder--Fine theorems of Section 6 (`lines 662-672`):
  - `Papers.arxiv_2102_03486.stanleyElderFine_overpart_ord`,
    `Papers.arxiv_2102_03486.stanleyElderFine_oddOverlined_ord`,
    `Papers.arxiv_2102_03486.overpartDistTotalFreq_add_oddOverlinedOddTotalAtLeast`,
    `Papers.arxiv_2102_03486.stanleyElderFine_overpart_dist`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_overpart_dist`,
    `Papers.arxiv_2102_03486.stanleyElderFine_oddOverlined_odd`.
- Frequency bridges at `(r, s) = (1, 1)` to `Nat.Partition.overpartitions`:
  - `Papers.arxiv_2102_03486.overpartOrdTotalFreq_one_one`,
    `Papers.arxiv_2102_03486.overpartDistTotalFreq_one_one`.
- Concrete non-vacuity witnesses and exact evaluations (`n = 4` and `(r, s) = (2, 2)`):
  - `Papers.arxiv_2102_03486.card_coloredOverpartition_and_oddOverlined_four`,
    `Papers.arxiv_2102_03486.coloredOverpartition_two_two_witness`.

## Source correspondence

Source file: `main.tex` (`arXiv:2102.03486`, revised 2021-03-04):
- Section 6 (``, lines 662-672):
  - First theorem (`lines 664-672`):
    `Papers.arxiv_2102_03486.stanleyElderFine_overpart_ord`,
    `Papers.arxiv_2102_03486.stanleyElderFine_oddOverlined_ord`,
    `Papers.arxiv_2102_03486.stanleyElderFine_overpart_dist`,
    `Papers.arxiv_2102_03486.intCast_stanleyElderFine_overpart_dist`,
    `Papers.arxiv_2102_03486.stanleyElderFine_oddOverlined_odd`.

## Formalization notes

None for the statements formalized in this module (`lines 662-672`).
-/

@[expose] public section

namespace Papers.arxiv_2102_03486

open Combinatorics

/-! ### Private Helpers -/

private lemma count_nodup_pair_eq_ite {s : Multiset (ℕ × ℕ)} (hs : s.Nodup) (p : ℕ × ℕ) :
    s.count p = if p ∈ s then 1 else 0 := by
  by_cases hmem : p ∈ s
  · have hle : s.count p ≤ 1 := Multiset.nodup_iff_count_le_one.mp hs p
    have hpos : 0 < s.count p := Multiset.count_pos.mpr hmem
    rw [ite_eq_left hmem]; omega
  · rw [ite_eq_right hmem, Multiset.count_eq_zero.mpr hmem]

private lemma coloredSizeFreq_zero_of_weight_zero {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) (hn : n = 0) (k : ℕ) : coloredSizeFreq Λ k = 0 := by
  subst hn; exact coloredSizeFreq_zero_n Λ k

private lemma coloredAtLeast_zero_of_weight_zero {α : ℕ → ℕ} {n : ℕ}
    (Λ : ColoredPartition α n) (hn : n = 0) (k : ℕ) : coloredAtLeast Λ k = 0 := by
  subst hn; exact coloredAtLeast_zero_n Λ k

private lemma sum_sigma_prod_fst (n : ℕ) (A B : ℕ → Type*)
    [∀ m, Fintype (A m)] [∀ m, Fintype (B m)] (f : ∀ m, A m → ℕ) :
    (∑ y : (m : Fin (n + 1)) × A m.1 × B (n - m.1), f y.1.1 y.2.1) =
      ∑ m ∈ Finset.range (n + 1), (∑ a : A m, f m a) * Fintype.card (B (n - m)) := by
  rw [Fintype.sum_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦
    ∑ p : A m × B (n - m), f m p.1) (n + 1)).trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm], ← Finset.sum_mul]

private lemma sum_sigma_prod_snd (n : ℕ) (A B : ℕ → Type*)
    [∀ m, Fintype (A m)] [∀ m, Fintype (B m)] (g : ∀ m, B m → ℕ) :
    (∑ y : (m : Fin (n + 1)) × A m.1 × B (n - m.1), g (n - y.1.1) y.2.2) =
      ∑ m ∈ Finset.range (n + 1), Fintype.card (A m) * (∑ b : B (n - m), g (n - m) b) := by
  rw [Fintype.sum_sigma]
  refine (Fin.sum_univ_eq_sum_range (fun m ↦
    ∑ p : A m × B (n - m), g (n - m) p.2) (n + 1)).trans ?_
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private lemma sum_range_sum_Icc_left {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (w u v : ℕ → ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.Icc 1 (m / k), w j * u (m - j * k)) * v (n - m)) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        w j * ∑ m ∈ Finset.range (n - j * k + 1), u m * v (n - j * k - m) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma' (s := Finset.range (n + 1)) (t := fun m ↦ Finset.Icc 1 (m / k))
    (f := fun m j ↦ w j * u (m - j * k) * v (n - m))]
  rw [Finset.sum_sigma' (s := Finset.Icc 1 (n / k)) (t := fun j ↦ Finset.range (n - j * k + 1))
    (f := fun j m ↦ w j * (u m * v (n - j * k - m)))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2 * k⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    have hjm : j * k ≤ m := (Nat.le_div_iff_mul_le hk).mp hp.2.2
    have hjn : j * k ≤ n := hjm.trans (Nat.lt_succ_iff.mp hp.1)
    exact ⟨⟨hp.2.1, (Nat.le_div_iff_mul_le hk).mpr hjn⟩, by omega⟩
  · rintro ⟨m₁, j₁⟩ hp₁ ⟨m₂, j₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp₁ hp₂
    dsimp only at hp₁ hp₂ heq
    have hjm₁ : j₁ * k ≤ m₁ := (Nat.le_div_iff_mul_le hk).mp hp₁.2.2
    have hjm₂ : j₂ * k ≤ m₂ := (Nat.le_div_iff_mul_le hk).mp hp₂.2.2
    have hj : j₁ = j₂ := congrArg Sigma.fst heq
    have hm : m₁ - j₁ * k = m₂ - j₂ * k := by simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
    have hmul : j₁ * k = j₂ * k := by rw [hj]
    exact Sigma.ext (show m₁ = m₂ by omega) (heq_of_eq hj)
  · rintro ⟨j, m'⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    have hjn : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hp.1.2
    have hm_le : m' ≤ n - j * k := Nat.lt_succ_iff.mp hp.2
    refine ⟨⟨m' + j * k, j⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
      dsimp only
      exact ⟨by omega, hp.1.1, (Nat.le_div_iff_mul_le hk).mpr (by omega)⟩
    · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · rintro ⟨m, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp
    have hjm : j * k ≤ m := (Nat.le_div_iff_mul_le hk).mp hp.2.2
    have hnm : n - m = n - j * k - (m - j * k) := by omega
    rw [hnm, mul_assoc]

private lemma sum_range_sum_Icc_right {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (w u v : ℕ → ℕ) :
    (∑ m ∈ Finset.range (n + 1),
        u m * ∑ j ∈ Finset.Icc 1 ((n - m) / k), w j * v (n - m - j * k)) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        w j * ∑ m ∈ Finset.range (n - j * k + 1), u m * v (n - j * k - m) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' (s := Finset.range (n + 1)) (t := fun m ↦ Finset.Icc 1 ((n - m) / k))
    (f := fun m j ↦ u m * (w j * v (n - m - j * k)))]
  rw [Finset.sum_sigma' (s := Finset.Icc 1 (n / k)) (t := fun j ↦ Finset.range (n - j * k + 1))
    (f := fun j m ↦ w j * (u m * v (n - j * k - m)))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨m, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    have hjm : j * k ≤ n - m := (Nat.le_div_iff_mul_le hk).mp hp.2.2
    have hm : m ≤ n := Nat.lt_succ_iff.mp hp.1
    exact ⟨⟨hp.2.1, (Nat.le_div_iff_mul_le hk).mpr (by omega)⟩, by omega⟩
  · rintro ⟨m₁, j₁⟩ _ ⟨m₂, j₂⟩ _ heq; dsimp only at heq
    have hj : j₁ = j₂ := congrArg Sigma.fst heq
    have hm : m₁ = m₂ := by simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
    exact Sigma.ext hm (heq_of_eq hj)
  · rintro ⟨j, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hp
    have hjn : j * k ≤ n := (Nat.le_div_iff_mul_le hk).mp hp.1.2
    have hm_le : m ≤ n - j * k := Nat.lt_succ_iff.mp hp.2
    refine ⟨⟨m, j⟩, ?_, rfl⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc]
    dsimp only
    exact ⟨by omega, hp.1.1, (Nat.le_div_iff_mul_le hk).mpr (by omega)⟩
  · rintro ⟨m, j⟩ hp
    rw [show n - m - j * k = n - j * k - m by omega, mul_left_comm]

/-! ### First Theorem of Section 6: Mixed Stanley--Elder--Fine Theorems -/

/-- Total frequency `F_k(n)` of part size `k` in the `r`-colored ordinary component summed over
all `(r, s)`-colored overpartitions of `n`. -/
noncomputable def overpartOrdTotalFreq (r s k n : ℕ) : ℕ :=
  ∑ x : ColoredOverpartition r s n, coloredSizeFreq x.ordParts k

/-- Definitional unfolding of `overpartOrdTotalFreq`. -/
theorem overpartOrdTotalFreq_def (r s k n : ℕ) :
    overpartOrdTotalFreq r s k n =
      ∑ x : ColoredOverpartition r s n, coloredSizeFreq x.ordParts k := rfl

@[simp, grind =] theorem overpartOrdTotalFreq_zero_right (r s k : ℕ) :
    overpartOrdTotalFreq r s k 0 = 0 := by
  rw [overpartOrdTotalFreq_def]
  exact Finset.sum_eq_zero fun x _ ↦
    coloredSizeFreq_zero_of_weight_zero x.ordParts (by have := x.weight_add; omega) k

@[simp, grind =] theorem overpartOrdTotalFreq_zero_left (r s n : ℕ) :
    overpartOrdTotalFreq r s 0 n = 0 := by simp [overpartOrdTotalFreq_def]

/-- Total count `G_k(n)` of `r`-colored parts occurring at least `k` times in the ordinary
component summed over all `(r, s)`-colored overpartitions of `n`. -/
noncomputable def overpartOrdTotalAtLeast (r s k n : ℕ) : ℕ :=
  ∑ x : ColoredOverpartition r s n, coloredAtLeast x.ordParts k

/-- Definitional unfolding of `overpartOrdTotalAtLeast`. -/
theorem overpartOrdTotalAtLeast_def (r s k n : ℕ) :
    overpartOrdTotalAtLeast r s k n =
      ∑ x : ColoredOverpartition r s n, coloredAtLeast x.ordParts k := rfl

@[simp, grind =] theorem overpartOrdTotalAtLeast_zero_right (r s k : ℕ) :
    overpartOrdTotalAtLeast r s k 0 = 0 := by
  rw [overpartOrdTotalAtLeast_def]
  exact Finset.sum_eq_zero fun x _ ↦
    coloredAtLeast_zero_of_weight_zero x.ordParts (by have := x.weight_add; omega) k

/-- Total frequency `F_k^d(n)` of part size `k` in the `s`-colored distinct (overlined)
component summed over all `(r, s)`-colored overpartitions of `n`. -/
noncomputable def overpartDistTotalFreq (r s k n : ℕ) : ℕ :=
  ∑ x : ColoredOverpartition r s n, coloredSizeFreq x.distParts k

/-- Definitional unfolding of `overpartDistTotalFreq`. -/
theorem overpartDistTotalFreq_def (r s k n : ℕ) :
    overpartDistTotalFreq r s k n =
      ∑ x : ColoredOverpartition r s n, coloredSizeFreq x.distParts k := rfl

@[simp, grind =] theorem overpartDistTotalFreq_zero_right (r s k : ℕ) :
    overpartDistTotalFreq r s k 0 = 0 := by
  rw [overpartDistTotalFreq_def]
  exact Finset.sum_eq_zero fun x _ ↦
    coloredSizeFreq_zero_of_weight_zero x.distParts (by have := x.weight_add; omega) k

@[simp, grind =] theorem overpartDistTotalFreq_zero_left (r s n : ℕ) :
    overpartDistTotalFreq r s 0 n = 0 := by simp [overpartDistTotalFreq_def]

theorem overpartDistTotalFreq_eq_zero_of_lt {r s k n : ℕ} (h : n < k) :
    overpartDistTotalFreq r s k n = 0 := by
  rw [overpartDistTotalFreq_def]
  exact Finset.sum_eq_zero fun x _ ↦ by
    have hle : x.distWeight ≤ n := by have := x.weight_add; omega
    exact coloredSizeFreq_eq_zero_of_lt x.distParts (by omega)

/-- Total frequency `F_k(n)` of part size `k` in the `r`-colored ordinary component summed over
all `(r, s)`-colored odd-overlined partitions of `n`. -/
noncomputable def oddOverlinedOrdTotalFreq (r s k n : ℕ) : ℕ :=
  ∑ y : ColoredOddOverlined r s n, coloredSizeFreq y.ordParts k

/-- Definitional unfolding of `oddOverlinedOrdTotalFreq`. -/
theorem oddOverlinedOrdTotalFreq_def (r s k n : ℕ) :
    oddOverlinedOrdTotalFreq r s k n =
      ∑ y : ColoredOddOverlined r s n, coloredSizeFreq y.ordParts k := rfl

@[simp, grind =] theorem oddOverlinedOrdTotalFreq_zero_right (r s k : ℕ) :
    oddOverlinedOrdTotalFreq r s k 0 = 0 := by
  rw [oddOverlinedOrdTotalFreq_def]
  exact Finset.sum_eq_zero fun y _ ↦
    coloredSizeFreq_zero_of_weight_zero y.ordParts (by have := y.weight_add; omega) k

@[simp, grind =] theorem oddOverlinedOrdTotalFreq_zero_left (r s n : ℕ) :
    oddOverlinedOrdTotalFreq r s 0 n = 0 := by simp [oddOverlinedOrdTotalFreq_def]

/-- Total count `G_k(n)` of `r`-colored parts occurring at least `k` times in the ordinary
component summed over all `(r, s)`-colored odd-overlined partitions of `n`. -/
noncomputable def oddOverlinedOrdTotalAtLeast (r s k n : ℕ) : ℕ :=
  ∑ y : ColoredOddOverlined r s n, coloredAtLeast y.ordParts k

/-- Definitional unfolding of `oddOverlinedOrdTotalAtLeast`. -/
theorem oddOverlinedOrdTotalAtLeast_def (r s k n : ℕ) :
    oddOverlinedOrdTotalAtLeast r s k n =
      ∑ y : ColoredOddOverlined r s n, coloredAtLeast y.ordParts k := rfl

@[simp, grind =] theorem oddOverlinedOrdTotalAtLeast_zero_right (r s k : ℕ) :
    oddOverlinedOrdTotalAtLeast r s k 0 = 0 := by
  rw [oddOverlinedOrdTotalAtLeast_def]
  exact Finset.sum_eq_zero fun y _ ↦
    coloredAtLeast_zero_of_weight_zero y.ordParts (by have := y.weight_add; omega) k

/-- Total frequency `F_k^o(n)` of part size `k` in the `s`-colored odd-part component summed
over all `(r, s)`-colored odd-overlined partitions of `n`. -/
noncomputable def oddOverlinedOddTotalFreq (r s k n : ℕ) : ℕ :=
  ∑ y : ColoredOddOverlined r s n, coloredSizeFreq y.oddParts k

/-- Definitional unfolding of `oddOverlinedOddTotalFreq`. -/
theorem oddOverlinedOddTotalFreq_def (r s k n : ℕ) :
    oddOverlinedOddTotalFreq r s k n =
      ∑ y : ColoredOddOverlined r s n, coloredSizeFreq y.oddParts k := rfl

@[simp, grind =] theorem oddOverlinedOddTotalFreq_zero_right (r s k : ℕ) :
    oddOverlinedOddTotalFreq r s k 0 = 0 := by
  rw [oddOverlinedOddTotalFreq_def]
  exact Finset.sum_eq_zero fun y _ ↦
    coloredSizeFreq_zero_of_weight_zero y.oddParts (by have := y.weight_add; omega) k

@[simp, grind =] theorem oddOverlinedOddTotalFreq_zero_left (r s n : ℕ) :
    oddOverlinedOddTotalFreq r s 0 n = 0 := by simp [oddOverlinedOddTotalFreq_def]

/-- Total count `G_k^o(n)` of `s`-colored odd parts occurring at least `k` times in the odd-part
component summed over all `(r, s)`-colored odd-overlined partitions of `n`. -/
noncomputable def oddOverlinedOddTotalAtLeast (r s k n : ℕ) : ℕ :=
  ∑ y : ColoredOddOverlined r s n, coloredAtLeast y.oddParts k

/-- Definitional unfolding of `oddOverlinedOddTotalAtLeast`. -/
theorem oddOverlinedOddTotalAtLeast_def (r s k n : ℕ) :
    oddOverlinedOddTotalAtLeast r s k n =
      ∑ y : ColoredOddOverlined r s n, coloredAtLeast y.oddParts k := rfl

@[simp, grind =] theorem oddOverlinedOddTotalAtLeast_zero_right (r s k : ℕ) :
    oddOverlinedOddTotalAtLeast r s k 0 = 0 := by
  rw [oddOverlinedOddTotalAtLeast_def]
  exact Finset.sum_eq_zero fun y _ ↦
    coloredAtLeast_zero_of_weight_zero y.oddParts (by have := y.weight_add; omega) k

theorem oddOverlinedOddTotalAtLeast_eq_zero_of_lt {r s k n : ℕ} (h : n < k) :
    oddOverlinedOddTotalAtLeast r s k n = 0 := by
  rw [oddOverlinedOddTotalAtLeast_def]
  exact Finset.sum_eq_zero fun y _ ↦ by
    have hle : y.oddWeight ≤ n := by have := y.weight_add; omega
    exact coloredAtLeast_eq_zero_of_lt y.oddParts (by omega)

private lemma sum_ord_conv_left {r k n : ℕ} (hk : 1 ≤ k) (B : ℕ → Type*)
    [∀ m, Fintype (B m)] (stat : ∀ m, ColoredPartition (fun _ ↦ r) m → ℕ)
    (hstat : ∀ m, (∑ Λ : ColoredPartition (fun _ ↦ r) m, stat m Λ) =
      r * ∑ j ∈ Finset.Icc 1 (m / k), weightedPartitionCount (fun _ ↦ r) (m - j * k)) :
    (∑ y : (m : Fin (n + 1)) × ColoredPartition (fun _ ↦ r) m.1 × B (n - m.1),
        stat y.1.1 y.2.1) =
      r * ∑ j ∈ Finset.Icc 1 (n / k),
        ∑ m ∈ Finset.range (n - j * k + 1),
          weightedPartitionCount (fun _ ↦ r) m * Fintype.card (B (n - j * k - m)) := by
  have hsig := sum_sigma_prod_fst n (fun m ↦ ColoredPartition (fun _ ↦ r) m) B stat
  have hstat' : ∀ m, (∑ Λ : ColoredPartition (fun _ ↦ r) m, stat m Λ) =
      ∑ j ∈ Finset.Icc 1 (m / k), r * weightedPartitionCount (fun _ ↦ r) (m - j * k) :=
    fun m ↦ (hstat m).trans (Finset.mul_sum _ _ _)
  rw [hsig]
  simp_rw [hstat']
  rw [sum_range_sum_Icc_left hk n (fun _ ↦ r) (fun m ↦ weightedPartitionCount (fun _ ↦ r) m)
    (fun m ↦ Fintype.card (B m)), ← Finset.mul_sum]

/-- Sum formula for `overpartOrdTotalFreq`: for `1 ≤ k`, `overpartOrdTotalFreq r s k n` equals
`r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOverpartition r s (n - j * k))`. -/
theorem overpartOrdTotalFreq_eq_mul_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    overpartOrdTotalFreq r s k n =
      r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOverpartition r s (n - j * k)) := by
  rw [overpartOrdTotalFreq_def, Fintype.sum_equiv (ColoredOverpartition.equivSigma r s n)
    (fun x ↦ coloredSizeFreq x.ordParts k) (fun y ↦ coloredSizeFreq y.2.1 k)
    (fun x ↦ coloredSizeFreq_congr
      (ColoredOverpartition.equivSigma_apply_snd_fst_parts r s n x).symm k)]
  rw [sum_ord_conv_left hk (fun m ↦ {Λ : ColoredPartition (fun _ ↦ s) m // Λ.parts.Nodup})
    (fun _ Λ ↦ coloredSizeFreq Λ k) fun m ↦ by
      rw [← coloredTotalFreq_def, coloredTotalFreq_eq_mul_sum (fun _ ↦ r) hk m]]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [card_coloredOverpartition_eq_sum]

/-- Sum formula for `overpartOrdTotalAtLeast`: for `1 ≤ k`, `overpartOrdTotalAtLeast r s k n`
equals `r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOverpartition r s (n - j * k))`. -/
theorem overpartOrdTotalAtLeast_eq_mul_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    overpartOrdTotalAtLeast r s k n =
      r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOverpartition r s (n - j * k)) := by
  rw [overpartOrdTotalAtLeast_def, Fintype.sum_equiv (ColoredOverpartition.equivSigma r s n)
    (fun x ↦ coloredAtLeast x.ordParts k) (fun y ↦ coloredAtLeast y.2.1 k)
    (fun x ↦ coloredAtLeast_congr
      (ColoredOverpartition.equivSigma_apply_snd_fst_parts r s n x).symm k)]
  rw [sum_ord_conv_left hk (fun m ↦ {Λ : ColoredPartition (fun _ ↦ s) m // Λ.parts.Nodup})
    (fun _ Λ ↦ coloredAtLeast Λ k) fun m ↦ by
      rw [← coloredTotalAtLeast_def, coloredTotalAtLeast_eq_sum (fun _ ↦ r) hk m, Finset.mul_sum]]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [card_coloredOverpartition_eq_sum]

/-- Sum formula for `oddOverlinedOrdTotalFreq`: for `1 ≤ k`, `oddOverlinedOrdTotalFreq r s k n`
equals `r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k))`. -/
theorem oddOverlinedOrdTotalFreq_eq_mul_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    oddOverlinedOrdTotalFreq r s k n =
      r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k)) := by
  rw [oddOverlinedOrdTotalFreq_def, Fintype.sum_equiv (ColoredOddOverlined.equivSigma r s n)
    (fun y ↦ coloredSizeFreq y.ordParts k) (fun y ↦ coloredSizeFreq y.2.1 k)
    (fun y ↦ coloredSizeFreq_congr
      (ColoredOddOverlined.equivSigma_apply_snd_fst_parts r s n y).symm k)]
  rw [sum_ord_conv_left hk _ (fun _ Λ ↦ coloredSizeFreq Λ k) fun m ↦ by
    rw [← coloredTotalFreq_def, coloredTotalFreq_eq_mul_sum (fun _ ↦ r) hk m]]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [card_coloredOddOverlined_eq_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [card_coloredPartition]

/-- Sum formula for `oddOverlinedOrdTotalAtLeast`: for `1 ≤ k`,
`oddOverlinedOrdTotalAtLeast r s k n` equals
`r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k))`. -/
theorem oddOverlinedOrdTotalAtLeast_eq_mul_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    oddOverlinedOrdTotalAtLeast r s k n =
      r * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k)) := by
  rw [oddOverlinedOrdTotalAtLeast_def, Fintype.sum_equiv (ColoredOddOverlined.equivSigma r s n)
    (fun y ↦ coloredAtLeast y.ordParts k) (fun y ↦ coloredAtLeast y.2.1 k)
    (fun y ↦ coloredAtLeast_congr
      (ColoredOddOverlined.equivSigma_apply_snd_fst_parts r s n y).symm k)]
  rw [sum_ord_conv_left hk _ (fun _ Λ ↦ coloredAtLeast Λ k) fun m ↦ by
    rw [← coloredTotalAtLeast_def, coloredTotalAtLeast_eq_sum (fun _ ↦ r) hk m, Finset.mul_sum]]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [card_coloredOddOverlined_eq_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [card_coloredPartition]

/-- Equality of `F_k(n)` across `(r, s)`-colored overpartitions and `(r, s)`-colored odd-overlined
partitions. -/
theorem overpartOrdTotalFreq_eq_oddOverlinedOrdTotalFreq (r s : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    overpartOrdTotalFreq r s k n = oddOverlinedOrdTotalFreq r s k n := by
  rw [overpartOrdTotalFreq_eq_mul_sum r s hk, oddOverlinedOrdTotalFreq_eq_mul_sum r s hk]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact card_coloredOverpartition_eq_coloredOddOverlined r s (n - j * k)

/-- Equality of `G_k(n)` across `(r, s)`-colored overpartitions and `(r, s)`-colored odd-overlined
partitions. -/
theorem overpartOrdTotalAtLeast_eq_oddOverlinedOrdTotalAtLeast (r s : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    overpartOrdTotalAtLeast r s k n = oddOverlinedOrdTotalAtLeast r s k n := by
  rw [overpartOrdTotalAtLeast_eq_mul_sum r s hk, oddOverlinedOrdTotalAtLeast_eq_mul_sum r s hk]
  refine congrArg (r * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact card_coloredOverpartition_eq_coloredOddOverlined r s (n - j * k)

/-- **First Stanley--Elder--Fine theorem for colored overpartitions (ordinary parts)**: for all
`r s : ℕ`, `1 ≤ k`, and `n : ℕ`, `F_k(n) = G_k(n)` on `ColoredOverpartition r s n`. -/
theorem stanleyElderFine_overpart_ord (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    overpartOrdTotalFreq r s k n = overpartOrdTotalAtLeast r s k n := by
  rw [overpartOrdTotalFreq_eq_mul_sum r s hk, overpartOrdTotalAtLeast_eq_mul_sum r s hk]

/-- **First Stanley--Elder--Fine theorem for colored odd-overlined partitions (ordinary parts)**:
for all `r s : ℕ`, `1 ≤ k`, and `n : ℕ`, `F_k(n) = G_k(n)` on `ColoredOddOverlined r s n`. -/
theorem stanleyElderFine_oddOverlined_ord (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    oddOverlinedOrdTotalFreq r s k n = oddOverlinedOrdTotalAtLeast r s k n := by
  rw [oddOverlinedOrdTotalFreq_eq_mul_sum r s hk, oddOverlinedOrdTotalAtLeast_eq_mul_sum r s hk]

private def overpartDistInsertEquiv (r s : ℕ) {n k c : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hc : c < s) :
    {x : ColoredOverpartition r s n // (k, c) ∈ x.distParts.parts} ≃
      {x' : ColoredOverpartition r s (n - k) // (k, c) ∉ x'.distParts.parts} where
  toFun x :=
    ⟨{ ordWeight := x.1.ordWeight
       distWeight := x.1.distWeight - k
       ordParts := x.1.ordParts
       distParts := x.1.distParts.erasePart k c x.2
       dist_nodup := by rw [ColoredPartition.erasePart_parts]; exact x.1.dist_nodup.erase (k, c)
       weight_add := by
         have hle := x.1.distParts.le_of_mem_parts x.2; have hadd := x.1.weight_add; omega },
     by
       change (k, c) ∉ (x.1.distParts.erasePart k c x.2).parts
       rw [ColoredPartition.erasePart_parts]; exact x.1.dist_nodup.notMem_erase⟩
  invFun x' :=
    ⟨{ ordWeight := x'.1.ordWeight
       distWeight := x'.1.distWeight + k
       ordParts := x'.1.ordParts
       distParts := x'.1.distParts.insertPart k c hk hc
       dist_nodup := by
         rw [ColoredPartition.insertPart_parts]
         exact Multiset.nodup_cons.mpr ⟨x'.2, x'.1.dist_nodup⟩
       weight_add := by have hadd := x'.1.weight_add; omega },
     by
       change (k, c) ∈ (x'.1.distParts.insertPart k c hk hc).parts
       rw [ColoredPartition.insertPart_parts]; exact Multiset.mem_cons_self (k, c) _⟩
  left_inv x := by
    apply Subtype.ext; ext1; · rfl
    · dsimp only; rw [ColoredPartition.insertPart_parts, ColoredPartition.erasePart_parts]
      exact Multiset.cons_erase x.2
  right_inv x' := by
    apply Subtype.ext; ext1; · rfl
    · dsimp only; rw [ColoredPartition.erasePart_parts, ColoredPartition.insertPart_parts]
      exact Multiset.erase_cons_head (k, c) x'.1.distParts.parts

private lemma sum_count_nodup_eq_card_subtype {r s n k c : ℕ} :
    (∑ x : ColoredOverpartition r s n, x.distParts.parts.count (k, c)) =
      Fintype.card {x : ColoredOverpartition r s n // (k, c) ∈ x.distParts.parts} := by
  rw [Fintype.card_subtype, Finset.card_filter]
  exact Finset.sum_congr rfl fun x _ ↦ count_nodup_pair_eq_ite x.dist_nodup (k, c)

/-- Recurrence for `overpartDistTotalFreq`: for `1 ≤ k ≤ n`,
`overpartDistTotalFreq r s k n + overpartDistTotalFreq r s k (n - k)` equals
`s * Fintype.card (ColoredOverpartition r s (n - k))`. -/
theorem overpartDistTotalFreq_add_rec (r s : ℕ) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    overpartDistTotalFreq r s k n + overpartDistTotalFreq r s k (n - k) =
      s * Fintype.card (ColoredOverpartition r s (n - k)) := by
  rw [overpartDistTotalFreq_def, overpartDistTotalFreq_def]
  simp_rw [coloredSizeFreq_def]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ), ← Finset.sum_add_distrib]
  have hterm : ∀ c ∈ Finset.range s,
      (∑ x : ColoredOverpartition r s n, x.distParts.parts.count (k, c)) +
        (∑ x' : ColoredOverpartition r s (n - k), x'.distParts.parts.count (k, c)) =
        Fintype.card (ColoredOverpartition r s (n - k)) := by
    intro c hc; rw [Finset.mem_range] at hc
    rw [sum_count_nodup_eq_card_subtype, sum_count_nodup_eq_card_subtype,
      Fintype.card_congr (overpartDistInsertEquiv r s hk hkn hc), add_comm,
      Fintype.card_subtype_compl]
    exact Nat.add_sub_cancel' (Fintype.card_subtype_le _)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Alternating sum formula for `overpartDistTotalFreq` in `ℤ`. -/
theorem int_overpartDistTotalFreq_eq_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (overpartDistTotalFreq r s k n : ℤ) =
      ∑ j ∈ Finset.Icc 1 (n / k),
        (-1 : ℤ) ^ (j - 1) * ((s * Fintype.card (ColoredOverpartition r s (n - j * k))) : ℤ) :=
  sum_rec_alt_eq_sum_Icc hk (overpartDistTotalFreq r s k)
    (fun m ↦ s * Fintype.card (ColoredOverpartition r s m))
    (fun _ hm ↦ overpartDistTotalFreq_eq_zero_of_lt hm)
    (fun _ hm ↦ overpartDistTotalFreq_add_rec r s hk hm) n

/-- Sum formula for `oddOverlinedOddTotalAtLeast`: for `1 ≤ k`,
`oddOverlinedOddTotalAtLeast r s k n` equals `s * ∑ j ∈ Finset.Icc 1 (n / k),`
`if Odd j then Fintype.card (ColoredOddOverlined r s (n - j * k)) else 0`. -/
theorem oddOverlinedOddTotalAtLeast_eq_sum (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    oddOverlinedOddTotalAtLeast r s k n =
      s * ∑ j ∈ Finset.Icc 1 (n / k),
        if Odd j then Fintype.card (ColoredOddOverlined r s (n - j * k)) else 0 := by
  rw [oddOverlinedOddTotalAtLeast_def, Fintype.sum_equiv (ColoredOddOverlined.equivSigma r s n)
    (fun y ↦ coloredAtLeast y.oddParts k) (fun y ↦ coloredAtLeast y.2.2 k)
    (fun y ↦ coloredAtLeast_congr
      (ColoredOddOverlined.equivSigma_apply_snd_snd_parts r s n y).symm k)]
  have hsig := sum_sigma_prod_snd n
    (fun m ↦ ColoredPartition (fun _ ↦ r) m)
    (fun m ↦ ColoredPartition (fun a ↦ if Odd a then s else 0) m)
    (fun m Λ ↦ coloredAtLeast (n := m) Λ k)
  rw [hsig]
  simp_rw [← coloredTotalAtLeast_def (fun a ↦ if Odd a then s else 0) k,
    coloredTotalAtLeast_eq_sum (fun a ↦ if Odd a then s else 0) hk, card_coloredPartition]
  rw [sum_range_sum_Icc_right hk n (fun j ↦ if Odd j then s else 0)
    (fun m ↦ weightedPartitionCount (fun _ ↦ r) m)
    (fun m ↦ weightedPartitionCount (fun a ↦ if Odd a then s else 0) m)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : Odd j
  · simp only [hj, ↓reduceIte]; rw [card_coloredOddOverlined_eq_sum]
  · simp [hj]

/-- Step-`2k` recurrence for `oddOverlinedOddTotalAtLeast`: for `1 ≤ k` and `2 * k ≤ n`,
`oddOverlinedOddTotalAtLeast r s k n` equals
`s * Fintype.card (ColoredOddOverlined r s (n - k)) +`
`oddOverlinedOddTotalAtLeast r s k (n - 2 * k)`. -/
theorem oddOverlinedOddTotalAtLeast_rec (r s : ℕ) {k n : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    oddOverlinedOddTotalAtLeast r s k n =
      s * Fintype.card (ColoredOddOverlined r s (n - k)) +
        oddOverlinedOddTotalAtLeast r s k (n - 2 * k) := by
  rw [oddOverlinedOddTotalAtLeast_eq_sum r s hk n,
    oddOverlinedOddTotalAtLeast_eq_sum r s hk (n - 2 * k)]
  have h2 : 2 ≤ n / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hIcc1 : Finset.Icc 1 (n / k) = insert 1 (insert 2 (Finset.Icc 3 (n / k))) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hdiv2 : (n - 2 * k) / k + 2 = n / k := by
    have h := Nat.add_mul_div_right (n - 2 * k) 2 hk
    rw [Nat.sub_add_cancel h2k] at h; exact h.symm
  have hshift :
      (∑ j ∈ Finset.Icc 3 (n / k),
          if Odd j then Fintype.card (ColoredOddOverlined r s (n - j * k)) else 0) =
        ∑ j ∈ Finset.Icc 1 ((n - 2 * k) / k),
          if Odd j then Fintype.card (ColoredOddOverlined r s (n - 2 * k - j * k)) else 0 := by
    refine Finset.sum_bij (fun j _ ↦ j - 2) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; rw [← hdiv2] at hj; omega
    · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by rw [← hdiv2]; omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj
      have hodd : Odd (j - 2) ↔ Odd j := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ j); rw [hm]; simp [Nat.odd_add]
      have hsub : n - j * k = n - 2 * k - (j - 2) * k := by
        rw [Nat.sub_sub, ← add_mul, Nat.add_sub_of_le (by omega : 2 ≤ j)]
      simp only [hodd, hsub]
  rw [hIcc1, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    ite_eq_left odd_one, ite_eq_right (by decide : ¬ Odd 2), one_mul, zero_add, hshift, mul_add]

/-- Subtraction-free form of `F_k^d(n) = G_k^o(n) - G_k^o(n - k)`: for all `r s : ℕ`, `1 ≤ k`,
and `n : ℕ`, `overpartDistTotalFreq r s k n + oddOverlinedOddTotalAtLeast r s k (n - k)` equals
`oddOverlinedOddTotalAtLeast r s k n`. -/
theorem overpartDistTotalFreq_add_oddOverlinedOddTotalAtLeast (r s : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    overpartDistTotalFreq r s k n + oddOverlinedOddTotalAtLeast r s k (n - k) =
      oddOverlinedOddTotalAtLeast r s k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases lt_or_ge n k with hlt | hle
    · have hsub0 : n - k = 0 := Nat.sub_eq_zero_of_le hlt.le
      rw [overpartDistTotalFreq_eq_zero_of_lt hlt, oddOverlinedOddTotalAtLeast_eq_zero_of_lt hlt,
        hsub0, oddOverlinedOddTotalAtLeast_zero_right]
    · rcases lt_or_ge n (2 * k) with h2lt | h2le
      · have hsub_lt : n - k < k := by omega
        have hsub0 : overpartDistTotalFreq r s k (n - k) = 0 :=
          overpartDistTotalFreq_eq_zero_of_lt hsub_lt
        have hg0 : oddOverlinedOddTotalAtLeast r s k (n - k) = 0 :=
          oddOverlinedOddTotalAtLeast_eq_zero_of_lt hsub_lt
        have hrec := overpartDistTotalFreq_add_rec r s hk hle
        rw [hsub0, add_zero, card_coloredOverpartition_eq_coloredOddOverlined] at hrec
        have hdiv : n / k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hg0, add_zero, hrec, oddOverlinedOddTotalAtLeast_eq_sum r s hk n, hdiv]
        simp [odd_one]
      · have hsub_lt : n - k < n := Nat.sub_lt (lt_of_lt_of_le hk hle) hk
        have ih' := ih (n - k) hsub_lt
        rw [Nat.sub_sub, show k + k = 2 * k by omega] at ih'
        have hrec := overpartDistTotalFreq_add_rec r s hk hle
        rw [card_coloredOverpartition_eq_coloredOddOverlined] at hrec
        have hG := oddOverlinedOddTotalAtLeast_rec r s hk h2le
        omega

/-- **First Stanley--Elder--Fine theorem for colored overpartitions (distinct parts)**: for all
`r s : ℕ`, `1 ≤ k`, and `n : ℕ`, `F_k^d(n) = G_k^o(n) - G_k^o(n - k)`. -/
theorem stanleyElderFine_overpart_dist (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    overpartDistTotalFreq r s k n =
      oddOverlinedOddTotalAtLeast r s k n - oddOverlinedOddTotalAtLeast r s k (n - k) := by
  have h := overpartDistTotalFreq_add_oddOverlinedOddTotalAtLeast r s hk n; omega

/-- Signed `ℤ` form of the first Stanley--Elder--Fine theorem for colored overpartitions
(distinct parts): for all `r s : ℕ`, `1 ≤ k`, and `n : ℕ`,
`(F_k^d(n) : ℤ) = (G_k^o(n) : ℤ) - (G_k^o(n - k) : ℤ)`. -/
theorem intCast_stanleyElderFine_overpart_dist (r s : ℕ) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (overpartDistTotalFreq r s k n : ℤ) =
      (oddOverlinedOddTotalAtLeast r s k n : ℤ) -
        (oddOverlinedOddTotalAtLeast r s k (n - k) : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ))
    (overpartDistTotalFreq_add_oddOverlinedOddTotalAtLeast r s hk n)
  rw [Nat.cast_add] at h
  omega

/-- For even `k`, `oddOverlinedOddTotalFreq r s k n = 0`. -/
theorem oddOverlinedOddTotalFreq_eq_zero_of_even (r s : ℕ) {k : ℕ} (hk : Even k) (n : ℕ) :
    oddOverlinedOddTotalFreq r s k n = 0 := by
  rw [oddOverlinedOddTotalFreq_def]
  refine Finset.sum_eq_zero fun y _ ↦ ?_; rw [coloredSizeFreq_def]
  refine Finset.sum_eq_zero fun c _ ↦ ?_; rw [Multiset.count_eq_zero]; intro hmem
  have hc := y.oddParts.parts_color hmem
  have hnot : ¬ Odd k := Nat.not_odd_iff_even.mpr hk; simp [hnot] at hc

/-- Sum formula for `oddOverlinedOddTotalFreq` when `k` is odd:
`oddOverlinedOddTotalFreq r s k n` equals
`s * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k))`. -/
theorem oddOverlinedOddTotalFreq_eq_mul_sum (r s : ℕ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    oddOverlinedOddTotalFreq r s k n =
      s * ∑ j ∈ Finset.Icc 1 (n / k), Fintype.card (ColoredOddOverlined r s (n - j * k)) := by
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk.pos
  rw [oddOverlinedOddTotalFreq_def, Fintype.sum_equiv (ColoredOddOverlined.equivSigma r s n)
    (fun y ↦ coloredSizeFreq y.oddParts k) (fun y ↦ coloredSizeFreq y.2.2 k)
    (fun y ↦ coloredSizeFreq_congr
      (ColoredOddOverlined.equivSigma_apply_snd_snd_parts r s n y).symm k)]
  have hsig := sum_sigma_prod_snd n
    (fun m ↦ ColoredPartition (fun _ ↦ r) m)
    (fun m ↦ ColoredPartition (fun a ↦ if Odd a then s else 0) m)
    (fun m Λ ↦ coloredSizeFreq (n := m) Λ k)
  rw [hsig]
  simp_rw [← coloredTotalFreq_def (fun a ↦ if Odd a then s else 0) k,
    coloredTotalFreq_eq_mul_sum (fun a ↦ if Odd a then s else 0) hk1, ite_eq_left hk,
    card_coloredPartition]
  conv_lhs =>
    arg 2; ext m
    rw [Finset.mul_sum (s := Finset.Icc 1 ((n - m) / k)) (a := s)]
  rw [sum_range_sum_Icc_right hk1 n (fun _ ↦ s)
    (fun m ↦ weightedPartitionCount (fun _ ↦ r) m)
    (fun m ↦ weightedPartitionCount (fun a ↦ if Odd a then s else 0) m)]
  rw [← Finset.mul_sum]
  refine congrArg (s * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [card_coloredOddOverlined_eq_sum]

/-- **First Stanley--Elder--Fine theorem for colored odd-overlined partitions (odd parts)**:
for all `r s : ℕ`, odd `k`, and `n : ℕ`, `F_k^o(n) = G_k^o(n) + G_k^o(n - k)`. -/
theorem stanleyElderFine_oddOverlined_odd (r s : ℕ) {k : ℕ} (hk : Odd k) (n : ℕ) :
    oddOverlinedOddTotalFreq r s k n =
      oddOverlinedOddTotalAtLeast r s k n + oddOverlinedOddTotalAtLeast r s k (n - k) := by
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt hk.pos
  rw [oddOverlinedOddTotalFreq_eq_mul_sum r s hk n,
    oddOverlinedOddTotalAtLeast_eq_sum r s hk1 n,
    oddOverlinedOddTotalAtLeast_eq_sum r s hk1 (n - k), ← mul_add]
  refine congrArg (s * ·) ?_
  rcases lt_or_ge n k with hlt | hle
  · simp [Nat.div_eq_of_lt hlt, Nat.sub_eq_zero_of_le hlt.le]
  · have hdiv_sub : (n - k) / k + 1 = n / k := by
      rw [← Nat.add_div_right (n - k) hk1, Nat.sub_add_cancel hle]
    have hshift :
        (∑ j ∈ Finset.Icc 1 ((n - k) / k),
            if Odd j then Fintype.card (ColoredOddOverlined r s (n - k - j * k)) else 0) =
          ∑ j ∈ Finset.Icc 1 (n / k),
            if Even j then Fintype.card (ColoredOddOverlined r s (n - j * k)) else 0 := by
      have h1 : 1 ≤ n / k := (Nat.le_div_iff_mul_le hk1).mpr (by simpa using hle)
      have hIcc : Finset.Icc 1 (n / k) = insert 1 (Finset.Icc 2 (n / k)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ite_eq_right (by decide), zero_add]
      refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j _
        have hsub : n - k - j * k = n - (j + 1) * k := by
          rw [Nat.sub_sub, add_mul, one_mul, add_comm k (j * k)]
        simp only [Nat.even_add_one, Nat.not_even_iff_odd, hsub]
    rw [hshift, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : Odd j
    · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hj; simp [hj, hne]
    · have hev : Even j := Nat.not_odd_iff_even.mp hj; simp [hj, hev]

/-! ### Bridges at `(1, 1)` to `Nat.Partition.overpartitions` Frequencies -/

/-- Bridge at `(r, s) = (1, 1)`: the ordinary-component total frequency `overpartOrdTotalFreq 1 1`
equals `overlineTotalOrdFreq` on `Nat.Partition.overpartitions`. -/
theorem overpartOrdTotalFreq_one_one (k n : ℕ) :
    overpartOrdTotalFreq 1 1 k n = overlineTotalOrdFreq k n := by
  rw [overpartOrdTotalFreq_def, overlineTotalOrdFreq_def,
    ← Finset.sum_coe_sort (Nat.Partition.overpartitions n)]
  refine Fintype.sum_equiv (coloredOverpartitionOneOneEquiv n) _ _ fun x ↦ ?_
  have hzero_dist : ∀ p ∈ x.distParts.parts, p.2 = 0 := fun p hp ↦
    Nat.lt_one_iff.mp (x.distParts.parts_color hp)
  have hd_nodup : (x.distParts.parts.map Prod.fst).Nodup :=
    x.dist_nodup.map_on fun a ha b hb hfst ↦
      Prod.ext hfst ((hzero_dist a ha).trans (hzero_dist b hb).symm)
  have hdedup : (x.distParts.parts.map Prod.fst).dedup = x.distParts.parts.map Prod.fst :=
    Multiset.dedup_eq_self.mpr hd_nodup
  rw [overlineOrdFreq_def, coloredOverpartitionOneOneEquiv_apply_parts,
    coloredOverpartitionOneOneEquiv_apply_overlined]
  change coloredSizeFreq x.ordParts k =
    ((x.distParts.parts.map Prod.fst + x.ordParts.parts.map Prod.fst) -
      (x.distParts.parts.map Prod.fst).dedup).count k
  rw [hdedup, add_tsub_cancel_left, coloredSizeFreq_eq_card_filter, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- Bridge at `(r, s) = (1, 1)`: the distinct-component total frequency `overpartDistTotalFreq 1 1`
equals `overlineTotalDistFreq` on `Nat.Partition.overpartitions`. -/
theorem overpartDistTotalFreq_one_one (k n : ℕ) :
    overpartDistTotalFreq 1 1 k n = overlineTotalDistFreq k n := by
  rw [overpartDistTotalFreq_def, overlineTotalDistFreq_def,
    ← Finset.sum_coe_sort (Nat.Partition.overpartitions n)]
  refine Fintype.sum_equiv (coloredOverpartitionOneOneEquiv n) _ _ fun x ↦ ?_
  have hzero_dist : ∀ p ∈ x.distParts.parts, p.2 = 0 := fun p hp ↦
    Nat.lt_one_iff.mp (x.distParts.parts_color hp)
  have hd_nodup : (x.distParts.parts.map Prod.fst).Nodup :=
    x.dist_nodup.map_on fun a ha b hb hfst ↦
      Prod.ext hfst ((hzero_dist a ha).trans (hzero_dist b hb).symm)
  have hdedup : (x.distParts.parts.map Prod.fst).dedup = x.distParts.parts.map Prod.fst :=
    Multiset.dedup_eq_self.mpr hd_nodup
  rw [overlineDistFreq_def, coloredOverpartitionOneOneEquiv_apply_overlined]
  change coloredSizeFreq x.distParts k = (x.distParts.parts.map Prod.fst).dedup.count k
  rw [hdedup, coloredSizeFreq_eq_card_filter, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-! ### Concrete Non-Vacuity Witnesses and Exact Evaluations -/

/-- Table 1 witness at `n = 4`: there are `14` overpartitions of `4` and `14` odd-overlined
partitions of `4`. -/
theorem card_coloredOverpartition_and_oddOverlined_four :
    Fintype.card (ColoredOverpartition 1 1 4) = 14 ∧
      Fintype.card (ColoredOddOverlined 1 1 4) = 14 := by
  have h1 : Fintype.card (ColoredOverpartition 1 1 4) = 14 := by
    rw [card_coloredOverpartition_one_one, Nat.Partition.overpartitionCount_eq_sum_two_pow]
    have h4 :
        (Finset.univ : Finset (Nat.Partition 4)).image (fun p ↦ p.parts.sort (· ≥ ·)) =
          {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
      ext w
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl⟩
        have hs := Multiset.pairwise_sort p.parts (· ≥ ·)
        have hp : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := fun _ hx ↦
          p.parts_pos (by simpa using hx)
        have hsum : (p.parts.sort (· ≥ ·)).sum = 4 := Nat.Partition.sum_sort_parts p
        generalize p.parts.sort (· ≥ ·) = l at hs hp hsum ⊢
        rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all <;> omega
      · rintro (rfl | rfl | rfl | rfl | rfl) <;>
          refine ⟨⟨_, fun {x} hx ↦ by simp at hx; omega, by decide⟩,
            List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ by omega) (Multiset.pairwise_sort _ _)
              (by decide) (Multiset.coe_eq_coe.mp (Multiset.sort_eq (_ : Multiset ℕ) _))⟩
    have hcongr : ∑ p : Nat.Partition 4, 2 ^ p.parts.toFinset.card =
        ∑ p : Nat.Partition 4, 2 ^ (p.parts.sort (· ≥ ·)).toFinset.card :=
      Finset.sum_congr rfl fun p _ ↦ by
        have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
          ext a; simp [Multiset.mem_sort]
        rw [hfin]
    rw [hcongr, ← Finset.sum_image (f := fun w : List ℕ ↦ 2 ^ w.toFinset.card)
      (g := fun p : Nat.Partition 4 ↦ p.parts.sort (· ≥ ·))
      (fun a _ b _ h ↦ Nat.Partition.sort_parts_injective h), h4]
    decide
  exact ⟨h1, by rw [← card_coloredOverpartition_eq_coloredOddOverlined 1 1 4, h1]⟩

/-- Non-vacuity witness for `(r, s) = (2, 2)` colored overpartitions and odd-overlined partitions
at `n = 2`: `F_1(2) = G_1(2) = 10`, `F_1^d(2) = 6`, and `F_1^o(2) = 10`. -/
theorem coloredOverpartition_two_two_witness :
    overpartOrdTotalFreq 2 2 1 2 = 10 ∧
      overpartOrdTotalAtLeast 2 2 1 2 = 10 ∧
      overpartDistTotalFreq 2 2 1 2 = 6 ∧
      oddOverlinedOddTotalFreq 2 2 1 2 = 10 := by
  have hc0 : Fintype.card (ColoredOverpartition 2 2 0) = 1 := by
    rw [card_coloredOverpartition_eq_sum]
    have hnd0 : Fintype.card {Λ : ColoredPartition (fun _ ↦ 2) 0 // Λ.parts.Nodup} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨ColoredPartition.empty _, by simp⟩,
        fun ⟨Λ, _⟩ ↦ Subtype.ext (ColoredPartition.eq_empty Λ)⟩
    simp [hnd0]
  have hc1 : Fintype.card (ColoredOverpartition 2 2 1) = 4 := by
    rw [card_coloredOverpartition_eq_sum]
    have hp1 : weightedPartitionCount (fun _ ↦ 2) 1 = 2 := weightedPartitionCount_one _
    have hnd0 : Fintype.card {Λ : ColoredPartition (fun _ ↦ 2) 0 // Λ.parts.Nodup} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨ColoredPartition.empty _, by simp⟩,
        fun ⟨Λ, _⟩ ↦ Subtype.ext (ColoredPartition.eq_empty Λ)⟩
    have hnd1 : Fintype.card {Λ : ColoredPartition (fun _ ↦ 2) 1 // Λ.parts.Nodup} = 2 := by
      rw [card_coloredPartition_nodup_eq_odd 2 1, card_coloredPartition]
      have hcon : weightedPartitionCount (fun a ↦ if Odd a then 2 else 0) 1 =
          weightedPartitionCount (fun _ ↦ 2) 1 :=
        weightedPartitionCount_congr fun m hm1 hmle ↦ by
          have : m = 1 := by omega
          subst this; simp
      rw [hcon, hp1]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.sub_zero, weightedPartitionCount_zero, hp1, hnd0, hnd1]
  have hF : overpartOrdTotalFreq 2 2 1 2 = 10 := by
    rw [overpartOrdTotalFreq_eq_mul_sum 2 2 (le_refl 1) 2, Nat.div_one]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), one_mul, two_mul,
      show 2 - 1 = 1 by decide, show 2 - (1 + 1) = 0 by decide, hc0, hc1]
    norm_num
  have hG : overpartOrdTotalAtLeast 2 2 1 2 = 10 := by
    rw [← stanleyElderFine_overpart_ord 2 2 (le_refl 1) 2, hF]
  have hFd : overpartDistTotalFreq 2 2 1 2 = 6 := by
    have h1 : overpartDistTotalFreq 2 2 1 1 = 2 := by
      have hrec := overpartDistTotalFreq_add_rec 2 2 (le_refl 1) (le_refl 1)
      rw [Nat.sub_self, overpartDistTotalFreq_zero_right, add_zero, hc0] at hrec
      exact hrec
    have h2 := overpartDistTotalFreq_add_rec 2 2 (le_refl 1) (by decide : 1 ≤ 2)
    rw [show 2 - 1 = 1 by decide, h1, hc1] at h2; omega
  have hFo : oddOverlinedOddTotalFreq 2 2 1 2 = 10 := by
    rw [oddOverlinedOddTotalFreq_eq_mul_sum 2 2 odd_one 2, Nat.div_one]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_pair (by decide), one_mul, two_mul,
      show 2 - 1 = 1 by decide, show 2 - 2 * 1 = 0 by decide,
      ← card_coloredOverpartition_eq_coloredOddOverlined 2 2 1,
      ← card_coloredOverpartition_eq_coloredOddOverlined 2 2 0, hc0, hc1]
    norm_num
  exact ⟨hF, hG, hFd, hFo⟩

end Papers.arxiv_2102_03486
