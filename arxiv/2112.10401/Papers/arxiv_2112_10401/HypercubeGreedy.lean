module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Pronzato, Anatoly Zhigljavsky,
   "Quasi-uniform designs with optimal and near-optimal uniformity constant", arXiv:2112.10401v1,
   https://arxiv.org/abs/2112.10401v1, DOI: https://doi.org/10.1016/j.jat.2023.105931. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10401.GreedyPacking
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exact Greedy Packing Performance and $D_4$ Lattice Cycle on $[0, 1]^4$

This module formalizes the self-replicating cycle decomposition and exact packing, covering, and
mesh-ratio performance of Euclidean greedy packing (the coffee-house algorithm) initialized at
the center $(1/2, 1/2, 1/2, 1/2)$ of the four-dimensional unit hypercube $[0, 1]^4 \subset
\mathbb{R}^4$, including the alternation between rescaled integer grids $\mathbb{Z}^4$ and the
checkerboard lattice $D_4$.

## Main declarations

* **Domain, cycle counts, step sizes, and cycle index**:
  `Papers.arxiv_2112_10401.unitHypercube4`,
  `Papers.arxiv_2112_10401.hypercube4Center`,
  `Papers.arxiv_2112_10401.hypercube4CycleStart`,
  `Papers.arxiv_2112_10401.hypercube4MidLen`,
  `Papers.arxiv_2112_10401.hypercube4StepSize`,
  `Papers.arxiv_2112_10401.hypercube4CycleIndex`,
  `Papers.arxiv_2112_10401.hypercube4CycleStart_lt_add_midLen`,
  `Papers.arxiv_2112_10401.hypercube4Add_midLen_lt_succ`,
  `Papers.arxiv_2112_10401.existsUnique_hypercube4CycleIndex`,
  `Papers.arxiv_2112_10401.hypercube4CycleIndex_spec`.
* **Self-replicating 4D grids, centers, and truncated $D_4$ lattices**:
  `Papers.arxiv_2112_10401.grid4D`,
  `Papers.arxiv_2112_10401.centers4D`,
  `Papers.arxiv_2112_10401.d4Lattice4D`,
  `Papers.arxiv_2112_10401.fillDistance_eq_of_grid4D_union_centers4D`,
  `Papers.arxiv_2112_10401.fillDistance_eq_of_d4Lattice4D`,
  `Papers.arxiv_2112_10401.designPrefix_seventeen_eq`,
  `Papers.arxiv_2112_10401.designPrefix_hypercube4CycleStart_eq`,
  `Papers.arxiv_2112_10401.designPrefix_hypercube4CycleMid_eq`.
* **Exact 4D hypercube greedy packing performance**:
  `Papers.arxiv_2112_10401.exists_greedyPackingSeq_unitHypercube4`,
  `Papers.arxiv_2112_10401.greedyPacking_unitHypercube4_exact`,
  `Papers.arxiv_2112_10401.greedyPacking_unitHypercube4_exact_of_mem`,
  `Papers.arxiv_2112_10401.meshRatio_greedyPacking_unitHypercube4_mem`.

## Source correspondence

`mcom_PZ_hal.tex` (`arXiv:2112.10401`):
* Section 3.1, Theorem 3.5 (`\label{Th:CH-in-the-cube-d4}`, `mcom_PZ_hal.tex:391–415`):
  `unitHypercube4`, `hypercube4Center`, `hypercube4CycleStart`, `hypercube4MidLen`,
  `hypercube4StepSize`, `hypercube4CycleIndex`, `grid4D`, `centers4D`, `d4Lattice4D`,
  `greedyPacking_unitHypercube4_exact`, `meshRatio_greedyPacking_unitHypercube4_mem`.
-/

public section

namespace Papers.arxiv_2112_10401

open Set Function Metric

/-! ### 1. Unit hypercube $[0, 1]^4$, cycle counts, step sizes, and cycle index -/

section Hypercube4CycleIndex

/-- The four-dimensional unit hypercube $[0, 1]^4 \subset \mathbb{R}^4$. -/
def unitHypercube4 : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1}

theorem unitHypercube4_def :
    unitHypercube4 = {x : EuclideanSpace ℝ (Fin 4) | ∀ j, x j ∈ Set.Icc (0 : ℝ) 1} := by rfl

@[simp, grind =]
theorem mem_unitHypercube4_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ unitHypercube4 ↔ ∀ j, x j ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- The center $(1/2, 1/2, 1/2, 1/2)$ of the unit hypercube $[0, 1]^4$. -/
noncomputable def hypercube4Center : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ)

theorem hypercube4Center_def :
    hypercube4Center = WithLp.toLp 2 (fun _ : Fin 4 ↦ (1 / 2 : ℝ)) := by rfl

@[simp, grind =]
theorem hypercube4Center_apply (j : Fin 4) : hypercube4Center j = 1 / 2 := by rfl

/-- The center $(1/2, 1/2, 1/2, 1/2)$ belongs to `unitHypercube4`. -/
theorem hypercube4Center_mem_unitHypercube4 : hypercube4Center ∈ unitHypercube4 :=
  mem_unitHypercube4_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `unitHypercube4` is nonempty. -/
theorem unitHypercube4_nonempty : unitHypercube4.Nonempty :=
  ⟨hypercube4Center, hypercube4Center_mem_unitHypercube4⟩

/-- `unitHypercube4` is compact in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCompact_unitHypercube4 : IsCompact unitHypercube4 := by
  have heq : unitHypercube4 =
      (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm ''
        Set.univ.pi (fun _ : Fin 4 ↦ Set.Icc 0 1) := by
    ext x
    simp only [mem_unitHypercube4_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩ j; exact hy j⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv.continuous

/-- `unitHypercube4` is bounded in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isBounded_unitHypercube4 : Bornology.IsBounded unitHypercube4 :=
  isCompact_unitHypercube4.isBounded

/-- `unitHypercube4` is infinite. -/
theorem unitHypercube4_infinite : unitHypercube4.Infinite := by
  have hinj : Function.Injective (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 4 ↦ t)) := fun a b h ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h
  refine ((Set.Icc_infinite (zero_lt_one (α := ℝ))).image hinj.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩; exact mem_unitHypercube4_iff.mpr fun _ ↦ ht

/-- Cycle start index $n_m = (2^m + 1)^4 + 2^{4m}$ for greedy packing in $[0, 1]^4$. -/
def hypercube4CycleStart (m : ℕ) : ℕ :=
  (2 ^ m + 1) ^ 4 + 2 ^ (4 * m)

/-- Stage-(i) increment length $\ell_m = 6 \cdot 2^{2m} (2^m + 1)^2$ for greedy packing in
$[0, 1]^4$. -/
def hypercube4MidLen (m : ℕ) : ℕ :=
  6 * 2 ^ (2 * m) * (2 ^ m + 1) ^ 2

/-- Dyadic grid width $\gamma_m = 2^{-m}$ at cycle $m$. -/
noncomputable def hypercube4StepSize (m : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(m : ℤ))

@[simp]
theorem hypercube4CycleStart_zero : hypercube4CycleStart 0 = 17 := by
  norm_num [hypercube4CycleStart]

@[simp]
theorem hypercube4MidLen_zero : hypercube4MidLen 0 = 24 := by
  norm_num [hypercube4MidLen]

/-- Every cycle start index $n_m$ is at least $17$. -/
theorem seventeen_le_hypercube4CycleStart (m : ℕ) : 17 ≤ hypercube4CycleStart m := by
  unfold hypercube4CycleStart
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (4 * m) := Nat.one_le_two_pow
  have h3 : 16 ≤ (2 ^ m + 1) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (2 ^ m + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  omega

/-- Strict inequality $n_m < n_m + \ell_m$ between cycle start and stage-(i) completion. -/
theorem hypercube4CycleStart_lt_add_midLen (m : ℕ) :
    hypercube4CycleStart m < hypercube4CycleStart m + hypercube4MidLen m := by
  have hpos : 0 < hypercube4MidLen m := by unfold hypercube4MidLen; positivity
  omega

private lemma hypercube4CycleStart_succ_eq (m : ℕ) :
    hypercube4CycleStart (m + 1) =
      hypercube4CycleStart m + hypercube4MidLen m +
        (24 * (2 ^ m) ^ 4 + 16 * (2 ^ m) ^ 3 + 12 * (2 ^ m) ^ 2 + 4 * 2 ^ m) := by
  unfold hypercube4CycleStart hypercube4MidLen
  have h1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have h2 : 2 ^ (4 * (m + 1)) = 16 * (2 ^ m) ^ 4 := by
    rw [show 4 * (m + 1) = 4 + m * 4 by omega, pow_add, pow_mul]; norm_num
  have h3 : 2 ^ (4 * m) = (2 ^ m) ^ 4 := by rw [Nat.mul_comm 4 m, pow_mul]
  have h4 : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [Nat.mul_comm 2 m, pow_mul]
  rw [h1, h2, h3, h4]; ring

/-- Strict inequality $n_m + \ell_m < n_{m+1}$ between stage-(i) completion and the next cycle
start. -/
theorem hypercube4Add_midLen_lt_succ (m : ℕ) :
    hypercube4CycleStart m + hypercube4MidLen m < hypercube4CycleStart (m + 1) := by
  rw [hypercube4CycleStart_succ_eq]; have hpos : 0 < 2 ^ m := Nat.two_pow_pos m; omega

/-- `hypercube4CycleStart` is strictly increasing. -/
theorem hypercube4CycleStart_strictMono : StrictMono hypercube4CycleStart :=
  strictMono_nat_of_lt_succ fun m ↦
    (hypercube4CycleStart_lt_add_midLen m).trans (hypercube4Add_midLen_lt_succ m)

/-- For every $n \ge 17$, there is a unique cycle index $m \in \mathbb{N}$ such that
$n_m \le n < n_{m+1}$. -/
theorem existsUnique_hypercube4CycleIndex {n : ℕ} (hn : 17 ≤ n) :
    ∃! m : ℕ, hypercube4CycleStart m ≤ n ∧ n < hypercube4CycleStart (m + 1) := by
  have hex : ∀ {k : ℕ}, 17 ≤ k →
      ∃ m : ℕ, hypercube4CycleStart m ≤ k ∧ k < hypercube4CycleStart (m + 1) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨0, by rw [hypercube4CycleStart_zero],
        (hypercube4CycleStart_lt_add_midLen 0).trans (hypercube4Add_midLen_lt_succ 0)⟩
    | succ k _ ih =>
      obtain ⟨m, hlo, hhi⟩ := ih
      by_cases hlt : k + 1 < hypercube4CycleStart (m + 1)
      · exact ⟨m, by omega, hlt⟩
      · have heq : k + 1 = hypercube4CycleStart (m + 1) := by omega
        exact ⟨m + 1, heq.ge, heq ▸ (hypercube4CycleStart_lt_add_midLen (m + 1)).trans
          (hypercube4Add_midLen_lt_succ (m + 1))⟩
  obtain ⟨m, hm⟩ := hex hn
  refine ⟨m, hm, fun y hy ↦ ?_⟩
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hypercube4CycleStart_strictMono.monotone (show y + 1 ≤ m by omega); omega
  · have := hypercube4CycleStart_strictMono.monotone (show m + 1 ≤ y by omega); omega

/-- The unique cycle index $m = m(n)$ satisfying $n_m \le n < n_{m+1}$ for $n \ge 17$. -/
noncomputable def hypercube4CycleIndex (n : ℕ) : ℕ := by
  classical
  exact if hn : 17 ≤ n then (existsUnique_hypercube4CycleIndex hn).choose else 0

/-- Cycle-bracket property $n_{m(n)} \le n < n_{m(n)+1}$ for $n \ge 17$. -/
theorem hypercube4CycleIndex_spec {n : ℕ} (hn : 17 ≤ n) :
    hypercube4CycleStart (hypercube4CycleIndex n) ≤ n ∧
      n < hypercube4CycleStart (hypercube4CycleIndex n + 1) := by
  classical
  unfold hypercube4CycleIndex
  split_ifs
  exact (existsUnique_hypercube4CycleIndex hn).choose_spec.1

/-- Uniqueness characterization of `hypercube4CycleIndex`. -/
theorem hypercube4CycleIndex_eq_of_mem {n m : ℕ}
    (hlo : hypercube4CycleStart m ≤ n) (hhi : n < hypercube4CycleStart (m + 1)) :
    hypercube4CycleIndex n = m := by
  have hn : 17 ≤ n := (seventeen_le_hypercube4CycleStart m).trans hlo
  exact (existsUnique_hypercube4CycleIndex hn).unique (hypercube4CycleIndex_spec hn) ⟨hlo, hhi⟩

@[simp]
theorem hypercube4StepSize_zero : hypercube4StepSize 0 = 1 := by simp [hypercube4StepSize]

theorem hypercube4StepSize_pos (m : ℕ) : 0 < hypercube4StepSize m := by
  unfold hypercube4StepSize; positivity

theorem hypercube4StepSize_succ (m : ℕ) :
    hypercube4StepSize (m + 1) = hypercube4StepSize m / 2 := by
  unfold hypercube4StepSize
  have heq : (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) - 1 := by omega
  rw [heq, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

theorem two_pow_mul_hypercube4StepSize (m : ℕ) : (2 ^ m : ℝ) * hypercube4StepSize m = 1 := by
  unfold hypercube4StepSize
  rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]

end Hypercube4CycleIndex

/-! ### 2. Self-replicating 4D grid, centers, and truncated $D_4$ lattice -/

section Hypercube4Decomposition

private noncomputable def pt4 (f : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 f

@[simp]
private lemma pt4_apply (f : Fin 4 → ℝ) (j : Fin 4) : pt4 f j = f j := by rfl

private lemma pt4_eq_of_coords {x y : EuclideanSpace ℝ (Fin 4)} (h : ∀ j, x j = y j) : x = y := by
  ext j; exact h j

private lemma dist_sq_eq4 (x y : EuclideanSpace ℝ (Fin 4)) :
    dist x y ^ 2 = ∑ j : Fin 4, (x j - y j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Real.dist_eq, sq_abs]

private lemma abs_coord_le_dist (x y : EuclideanSpace ℝ (Fin 4)) (j : Fin 4) :
    |x j - y j| ≤ dist x y := by
  have hsq : |x j - y j| ^ 2 ≤ dist x y ^ 2 := by
    rw [sq_abs, dist_sq_eq4]
    exact Finset.single_le_sum (f := fun j : Fin 4 ↦ (x j - y j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have ha0 : 0 ≤ |x j - y j| := abs_nonneg _
  have hd0 : 0 ≤ dist x y := dist_nonneg
  nlinarith

private lemma eq_of_le_of_four_mul_le_sum {f : Fin 4 → ℝ} {c : ℝ}
    (hle : ∀ j, f j ≤ c) (hsum : 4 * c ≤ ∑ j : Fin 4, f j) (j : Fin 4) : f j = c := by
  rw [Fin.sum_univ_four] at hsum
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  fin_cases j <;> dsimp <;> linarith

private lemma eq_zero_of_nonneg_of_sum_le_zero {f : Fin 4 → ℝ}
    (hnn : ∀ j, 0 ≤ f j) (hsum : ∑ j : Fin 4, f j ≤ 0) (j : Fin 4) : f j = 0 := by
  rw [Fin.sum_univ_four] at hsum
  have h0 := hnn 0; have h1 := hnn 1; have h2 := hnn 2; have h3 := hnn 3
  fin_cases j <;> dsimp <;> linarith

private lemma fillDistance_and_argmax_of_pt {X S : Set (EuclideanSpace ℝ (Fin 4))} {r : ℝ}
    (hS : S ⊆ unitHypercube4) (hne : (S \ X).Nonempty)
    (hpt : ∀ z ∈ unitHypercube4, Metric.infDist z X ≤ r ∧ (Metric.infDist z X = r ↔ z ∈ S \ X)) :
    Metric.fillDistance X unitHypercube4 = r ∧
      {z ∈ unitHypercube4 | Metric.infDist z X = r} = S \ X := by
  obtain ⟨z₀, hz₀⟩ := hne
  have hfd : Metric.fillDistance X unitHypercube4 = r := by
    refine le_antisymm ((Metric.fillDistance_le_iff unitHypercube4_nonempty
      isBounded_unitHypercube4).mpr fun z hz ↦ (hpt z hz).1) ?_
    rw [← ((hpt z₀ (hS hz₀.1)).2.mpr hz₀)]
    exact Metric.le_fillDistance_of_mem isBounded_unitHypercube4 (hS hz₀.1)
  refine ⟨hfd, ?_⟩
  ext z; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hz, heq⟩ ↦ (hpt z hz).2.mp heq, fun hd ↦ ⟨hS hd.1, (hpt z (hS hd.1)).2.mpr hd⟩⟩

/-- Regular grid of width $\gamma_m = 2^{-m}$ on $[0, 1]^4$ with $(2^m + 1)^4$ points. -/
def grid4D (m : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ i : Fin 4 → ℕ, (∀ j, i j ≤ 2 ^ m) ∧ ∀ j, x j = (i j : ℝ) * hypercube4StepSize m}

/-- Subcube centers of the regular partition of $[0, 1]^4$ at level $m$, with $2^{4m}$ points. -/
def centers4D (m : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ i : Fin 4 → ℕ, (∀ j, i j < 2 ^ m) ∧
    ∀ j, x j = ((i j : ℝ) + 1 / 2) * hypercube4StepSize m}

/-- Truncated $D_4$ checkerboard lattice at level $m$: points of `grid4D (m + 1)` whose integer
coordinates have even sum. -/
def d4Lattice4D (m : ℕ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ i : Fin 4 → ℕ, (∀ j, i j ≤ 2 ^ (m + 1)) ∧ Even (∑ j, i j) ∧
    ∀ j, x j = (i j : ℝ) * hypercube4StepSize (m + 1)}

/-- Every grid point lies in `unitHypercube4`. -/
theorem grid4D_subset_unitHypercube4 (m : ℕ) : grid4D m ⊆ unitHypercube4 := by
  rintro x ⟨i, hi, hx⟩ j
  rw [hx j]; refine ⟨mul_nonneg (Nat.cast_nonneg _) (hypercube4StepSize_pos m).le, ?_⟩
  calc (i j : ℝ) * hypercube4StepSize m
      ≤ (2 ^ m : ℝ) * hypercube4StepSize m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi j) (hypercube4StepSize_pos m).le
    _ = 1 := two_pow_mul_hypercube4StepSize m

/-- Every subcube center lies in `unitHypercube4`. -/
theorem centers4D_subset_unitHypercube4 (m : ℕ) : centers4D m ⊆ unitHypercube4 := by
  rintro x ⟨i, hi, hx⟩ j
  rw [hx j]
  refine ⟨mul_nonneg (by have : (0 : ℝ) ≤ (i j : ℝ) := Nat.cast_nonneg _; linarith)
    (hypercube4StepSize_pos m).le, ?_⟩
  have hle : (i j : ℝ) + 1 / 2 ≤ (2 ^ m : ℝ) := by
    have : (i j : ℝ) + 1 ≤ (2 ^ m : ℝ) := by exact_mod_cast hi j
    linarith
  calc ((i j : ℝ) + 1 / 2) * hypercube4StepSize m
      ≤ (2 ^ m : ℝ) * hypercube4StepSize m :=
        mul_le_mul_of_nonneg_right hle (hypercube4StepSize_pos m).le
    _ = 1 := two_pow_mul_hypercube4StepSize m

/-- `grid4D m` embeds into `d4Lattice4D m` via doubling coordinates. -/
theorem grid4D_subset_d4Lattice4D (m : ℕ) : grid4D m ⊆ d4Lattice4D m := by
  rintro x ⟨i, hi, hx⟩
  refine ⟨fun j ↦ 2 * i j, fun j ↦ ?_, ⟨∑ j, i j, ?_⟩, fun j ↦ ?_⟩
  · have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hij := hi j; dsimp; omega
  · rw [← Finset.mul_sum]; ring
  · rw [hx j, hypercube4StepSize_succ]; push_cast; ring

/-- `centers4D m` embeds into `d4Lattice4D m` via $i_j \mapsto 2 i_j + 1$. -/
theorem centers4D_subset_d4Lattice4D (m : ℕ) : centers4D m ⊆ d4Lattice4D m := by
  rintro x ⟨i, hi, hx⟩
  refine ⟨fun j ↦ 2 * i j + 1, fun j ↦ ?_, ⟨∑ j, i j + 2, ?_⟩, fun j ↦ ?_⟩
  · have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hij := hi j; dsimp; omega
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]; ring
  · rw [hx j, hypercube4StepSize_succ]; push_cast; ring

/-- `grid4D m ∪ centers4D m ⊆ d4Lattice4D m`. -/
theorem grid4D_union_centers4D_subset_d4Lattice4D (m : ℕ) :
    grid4D m ∪ centers4D m ⊆ d4Lattice4D m :=
  Set.union_subset (grid4D_subset_d4Lattice4D m) (centers4D_subset_d4Lattice4D m)

/-- `d4Lattice4D m ⊆ grid4D (m + 1)`. -/
theorem d4Lattice4D_subset_grid4D_succ (m : ℕ) : d4Lattice4D m ⊆ grid4D (m + 1) := by
  rintro x ⟨i, hi, _, hx⟩; exact ⟨i, hi, hx⟩

private noncomputable def grid4DMap (m : ℕ) (f : Fin 4 → Fin (2 ^ m + 1)) :
    EuclideanSpace ℝ (Fin 4) := pt4 fun j ↦ (f j : ℝ) * hypercube4StepSize m

private lemma grid4DMap_injective (m : ℕ) : Function.Injective (grid4DMap m) := fun f₁ f₂ h ↦ by
  ext j; have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) h
  dsimp [grid4DMap] at hc
  exact Nat.cast_injective (mul_right_cancel₀ (hypercube4StepSize_pos m).ne' hc)

private lemma range_grid4DMap (m : ℕ) : Set.range (grid4DMap m) = grid4D m := by
  ext x; simp only [Set.mem_range, grid4D]
  exact ⟨by rintro ⟨f, rfl⟩; exact ⟨fun j ↦ (f j).1, fun j ↦ Nat.lt_succ_iff.mp (f j).2,
    fun _ ↦ rfl⟩, by rintro ⟨i, hi, hx⟩; exact ⟨fun j ↦ ⟨i j, Nat.lt_succ_of_le (hi j)⟩,
    pt4_eq_of_coords fun j ↦ (hx j).symm⟩⟩

private noncomputable def centers4DMap (m : ℕ) (f : Fin 4 → Fin (2 ^ m)) :
    EuclideanSpace ℝ (Fin 4) := pt4 fun j ↦ ((f j : ℝ) + 1 / 2) * hypercube4StepSize m

private lemma centers4DMap_injective (m : ℕ) :
    Function.Injective (centers4DMap m) := fun f₁ f₂ h ↦ by
  ext j; have hc := congrArg (fun x : EuclideanSpace ℝ (Fin 4) ↦ x j) h
  dsimp [centers4DMap] at hc
  exact Nat.cast_injective (add_right_cancel (mul_right_cancel₀ (hypercube4StepSize_pos m).ne' hc))

private lemma range_centers4DMap (m : ℕ) : Set.range (centers4DMap m) = centers4D m := by
  ext x; simp only [Set.mem_range, centers4D]
  exact ⟨by rintro ⟨f, rfl⟩; exact ⟨fun j ↦ (f j).1, fun j ↦ (f j).2, fun _ ↦ rfl⟩,
    by rintro ⟨i, hi, hx⟩; exact ⟨fun j ↦ ⟨i j, hi j⟩, pt4_eq_of_coords fun j ↦ (hx j).symm⟩⟩

/-- `grid4D m` is finite. -/
theorem finite_grid4D (m : ℕ) : (grid4D m).Finite := by
  rw [← range_grid4DMap]; exact Set.finite_range _

/-- `grid4D m` has cardinality $(2^m + 1)^4$. -/
theorem ncard_grid4D (m : ℕ) : (grid4D m).ncard = (2 ^ m + 1) ^ 4 := by
  rw [← range_grid4DMap, Set.ncard_range_of_injective (grid4DMap_injective m),
    Nat.card_fun]; simp

/-- `centers4D m` is finite. -/
theorem finite_centers4D (m : ℕ) : (centers4D m).Finite := by
  rw [← range_centers4DMap]; exact Set.finite_range _

/-- `centers4D m` has cardinality $2^{4m}$. -/
theorem ncard_centers4D (m : ℕ) : (centers4D m).ncard = 2 ^ (4 * m) := by
  rw [← range_centers4DMap, Set.ncard_range_of_injective (centers4DMap_injective m),
    Nat.card_fun]; simp [← pow_mul, mul_comm]

/-- `grid4D m` and `centers4D m` are disjoint. -/
theorem disjoint_grid4D_centers4D (m : ℕ) : Disjoint (grid4D m) (centers4D m) := by
  rw [Set.disjoint_left]; rintro x ⟨i₀, _, hx₀⟩ ⟨i₁, _, hx₁⟩
  have hreal : (i₀ 0 : ℝ) = (i₁ 0 : ℝ) + 1 / 2 :=
    mul_right_cancel₀ (hypercube4StepSize_pos m).ne' ((hx₀ 0).symm.trans (hx₁ 0))
  have hint : 2 * i₀ 0 = 2 * i₁ 0 + 1 := by
    exact_mod_cast show (2 : ℝ) * i₀ 0 = 2 * i₁ 0 + 1 by linarith
  omega

/-- `grid4D m ∪ centers4D m` is finite. -/
theorem finite_grid4D_union_centers4D (m : ℕ) : (grid4D m ∪ centers4D m).Finite :=
  (finite_grid4D m).union (finite_centers4D m)

/-- `grid4D m ∪ centers4D m` has cardinality $n_m = (2^m + 1)^4 + 2^{4m}$. -/
theorem ncard_grid4D_union_centers4D (m : ℕ) :
    (grid4D m ∪ centers4D m).ncard = hypercube4CycleStart m := by
  rw [Set.ncard_union_eq (disjoint_grid4D_centers4D m) (finite_grid4D m) (finite_centers4D m),
    ncard_grid4D, ncard_centers4D, hypercube4CycleStart]

/-- `d4Lattice4D m` is finite. -/
theorem finite_d4Lattice4D (m : ℕ) : (d4Lattice4D m).Finite :=
  (finite_grid4D (m + 1)).subset (d4Lattice4D_subset_grid4D_succ m)

private def evenCoordCard (d N : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin d → Fin (N + 1) ↦ Even (∑ j, (f j).1)).card

private lemma evenCoordCard_succ (d M : ℕ) :
    evenCoordCard (d + 1) (2 * M) = M * (2 * M + 1) ^ d + evenCoordCard d (2 * M) := by
  let S := Finset.univ.filter fun f : Fin (d + 1) → Fin (2 * M + 1) ↦ Even (∑ j, (f j).1)
  have hsplit : S.card = (S.filter fun f ↦ (f 0).1 < 2 * M).card +
      (S.filter fun f ↦ ¬ (f 0).1 < 2 * M).card := by
    rw [Finset.card_filter (fun f ↦ (f 0).1 < 2 * M) S,
      Finset.card_filter (fun f ↦ ¬ (f 0).1 < 2 * M) S,
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs <;> ring
  have htop : (S.filter fun f ↦ ¬ (f 0).1 < 2 * M).card = evenCoordCard d (2 * M) := by
    refine Finset.card_bij (fun f _ j ↦ f j.succ) (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
      (fun g hg ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff,
        Fin.sum_univ_succ] at hf ⊢
      have h0 : (f 0).1 = 2 * M := by have := (f 0).2; omega
      omega
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
      ext j; refine Fin.cases ?_ (fun k ↦ congrArg Fin.val (congrFun heq k)) j
      have h1 := (f₁ 0).2; have h2 := (f₂ 0).2; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff] at hg
      refine ⟨Fin.cons ⟨2 * M, by omega⟩ g, ?_, by ext j; simp⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff,
        Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      omega
  have hbot : (S.filter fun f ↦ (f 0).1 < 2 * M).card = M * (2 * M + 1) ^ d := by
    have hcard_prod : Fintype.card (Fin M × (Fin d → Fin (2 * M + 1))) = M * (2 * M + 1) ^ d := by
      simp
    rw [← hcard_prod]
    refine Finset.card_bij (fun f _ ↦ (⟨(f 0).1 / 2, by
        have := (Finset.mem_filter.mp ‹_›).2; omega⟩, fun j ↦ f j.succ))
      (fun _ _ ↦ Finset.mem_univ _) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) (fun p _ ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff,
        Fin.sum_univ_succ, Prod.mk.injEq, Fin.ext_iff] at hf₁ hf₂ heq
      ext j; refine Fin.cases ?_ (fun k ↦ congrArg Fin.val (congrFun heq.2 k)) j
      have hs : ∑ k : Fin d, (f₁ k.succ).1 = ∑ k : Fin d, (f₂ k.succ).1 := by
        congr 1; ext k; exact congrArg Fin.val (congrFun heq.2 k)
      omega
    · let r := (∑ k : Fin d, (p.2 k).1) % 2
      refine ⟨Fin.cons ⟨2 * p.1.1 + r, by have := p.1.2; omega⟩ p.2, ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.even_iff,
          Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        dsimp [r]; omega
      · ext <;> simp [r]; omega
  change S.card = _; rw [hsplit, hbot, htop]

/-- `d4Lattice4D m` has cardinality $n_m + \ell_m$. -/
theorem ncard_d4Lattice4D (m : ℕ) :
    (d4Lattice4D m).ncard = hypercube4CycleStart m + hypercube4MidLen m := by
  let S := Finset.univ.filter fun f : Fin 4 → Fin (2 ^ (m + 1) + 1) ↦ Even (∑ j, (f j).1)
  have himg : d4Lattice4D m = (grid4DMap (m + 1)) '' (S : Set _) := by
    ext x; simp only [d4Lattice4D, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, S,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, heven, hx⟩
      exact ⟨fun j ↦ ⟨i j, Nat.lt_succ_of_le (hi j)⟩, heven, pt4_eq_of_coords fun j ↦ (hx j).symm⟩
    · rintro ⟨f, heven, rfl⟩
      exact ⟨fun j ↦ (f j).1, fun j ↦ Nat.lt_succ_iff.mp (f j).2, heven, fun _ ↦ rfl⟩
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hcardS : S.card = evenCoordCard 4 (2 ^ (m + 1)) := rfl
  rw [himg, Set.ncard_image_of_injective _ (grid4DMap_injective (m + 1)), Set.ncard_coe_finset,
    hcardS, h2, evenCoordCard_succ, evenCoordCard_succ, evenCoordCard_succ, evenCoordCard_succ]
  have he0 : evenCoordCard 0 (2 * 2 ^ m) = 1 := by
    unfold evenCoordCard
    rw [Finset.filter_true_of_mem fun _ _ ↦ by simp]; simp
  rw [he0]; unfold hypercube4CycleStart hypercube4MidLen
  have h4m : 2 ^ (4 * m) = (2 ^ m) ^ 4 := by rw [Nat.mul_comm 4 m, pow_mul]
  have h2m : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [Nat.mul_comm 2 m, pow_mul]
  rw [h4m, h2m]; ring

/-- `d4Lattice4D m \ (grid4D m ∪ centers4D m)` has cardinality
$\ell_m = 6 \cdot 2^{2m}(2^m+1)^2$. -/
theorem ncard_d4Lattice4D_sdiff (m : ℕ) :
    (d4Lattice4D m \ (grid4D m ∪ centers4D m)).ncard = hypercube4MidLen m := by
  have h := Set.ncard_sdiff_add_ncard_of_subset
    (grid4D_union_centers4D_subset_d4Lattice4D m) (finite_d4Lattice4D m)
  rw [ncard_d4Lattice4D, ncard_grid4D_union_centers4D] at h; omega

/-- `(grid4D (m + 1) ∪ centers4D (m + 1)) \ d4Lattice4D m` has cardinality
$n_{m+1} - (n_m + \ell_m)$. -/
theorem ncard_grid4D_union_centers4D_succ_sdiff_d4Lattice4D (m : ℕ) :
    ((grid4D (m + 1) ∪ centers4D (m + 1)) \ d4Lattice4D m).ncard =
      hypercube4CycleStart (m + 1) - (hypercube4CycleStart m + hypercube4MidLen m) := by
  have hsub : d4Lattice4D m ⊆ grid4D (m + 1) ∪ centers4D (m + 1) :=
    (d4Lattice4D_subset_grid4D_succ m).trans Set.subset_union_left
  have h := Set.ncard_sdiff_add_ncard_of_subset hsub (finite_grid4D_union_centers4D (m + 1))
  rw [ncard_d4Lattice4D, ncard_grid4D_union_centers4D] at h; omega

private lemma exists_cell_coord4 {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ (i : ℕ) (_ : i < 2 ^ m) (i' : ℕ) (_ : i' ≤ 2 ^ m),
      let γ := hypercube4StepSize m
      let a := γ / 2
      let u := |t - ((i : ℝ) + 1 / 2) * γ|
      u ≤ a ∧ (i' = i ∨ i' = i + 1) ∧ |t - (i' : ℝ) * γ| = a - u := by
  set γ := hypercube4StepSize m
  have hγ : 0 < γ := hypercube4StepSize_pos m
  set i := min (Nat.floor (t / γ)) (2 ^ m - 1)
  have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hi_lt : i < 2 ^ m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpow_pos zero_lt_one)
  have hi_le_t : (i : ℝ) * γ ≤ t := (le_div_iff₀ hγ).mp
    ((Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (div_nonneg ht0 hγ.le)))
  have ht_le_succ : t ≤ ((i : ℝ) + 1) * γ := by
    rcases le_total (Nat.floor (t / γ)) (2 ^ m - 1) with hle | hge
    · have hi_eq : i = Nat.floor (t / γ) := min_eq_left hle
      exact ((div_lt_iff₀ hγ).mp (by rw [hi_eq]; exact Nat.lt_floor_add_one (t / γ))).le
    · have hi_eq : i = 2 ^ m - 1 := min_eq_right hge
      have hi1 : (i : ℝ) + 1 = (2 ^ m : ℝ) := by
        rw [hi_eq, Nat.cast_sub hpow_pos]; push_cast; ring
      rw [hi1, two_pow_mul_hypercube4StepSize m]; exact ht1
  set a := γ / 2
  set u := |t - ((i : ℝ) + 1 / 2) * γ|
  have hu_le : u ≤ a := by rw [abs_le]; constructor <;> dsimp [a] <;> linarith
  rcases le_or_gt t (((i : ℝ) + 1 / 2) * γ) with hleft | hright
  · refine ⟨i, hi_lt, i, hi_lt.le, hu_le, Or.inl rfl, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hi_le_t), abs_of_nonpos (sub_nonpos.mpr hleft)]; ring
  · refine ⟨i, hi_lt, i + 1, Nat.succ_le_of_lt hi_lt, hu_le, Or.inr rfl, ?_⟩
    have hcast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
    rw [hcast, abs_of_nonpos (sub_nonpos.mpr ht_le_succ),
      abs_of_nonneg (sub_nonneg.mpr hright.le)]; ring

private lemma dist_ge_of_mem_d4Lattice4D {m : ℕ} {z w : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ d4Lattice4D m) (hw : w ∈ d4Lattice4D m) (hzw : z ≠ w) :
    hypercube4StepSize m * Real.sqrt 2 / 2 ≤ dist z w := by
  obtain ⟨iz, _, hez, hxz⟩ := hz; obtain ⟨iw, _, hew, hxw⟩ := hw
  set a := hypercube4StepSize (m + 1); have ha : 0 < a := hypercube4StepSize_pos (m + 1)
  let d : Fin 4 → ℤ := fun j ↦ (iz j : ℤ) - (iw j : ℤ)
  have hd_even : Even (∑ j : Fin 4, d j) := by
    simp only [d, Finset.sum_sub_distrib]; obtain ⟨kz, hkz⟩ := hez; obtain ⟨kw, hkw⟩ := hew
    refine ⟨(kz : ℤ) - (kw : ℤ), ?_⟩
    have hsz : (∑ j : Fin 4, (iz j : ℤ)) = (kz : ℤ) + (kz : ℤ) := by exact_mod_cast hkz
    have hsw : (∑ j : Fin 4, (iw j : ℤ)) = (kw : ℤ) + (kw : ℤ) := by exact_mod_cast hkw
    omega
  have hd_ne : ∃ j : Fin 4, d j ≠ 0 := by
    by_contra hall; push Not at hall; apply hzw; ext j; rw [hxz j, hxw j]
    have hj := hall j; dsimp [d] at hj; rw [show iz j = iw j by omega]
  have hsum_ge : (2 : ℝ) ≤ ∑ j : Fin 4, (d j : ℝ) ^ 2 := by
    simp only [Fin.sum_univ_four] at hd_even ⊢; obtain ⟨kz, hkz⟩ := hd_even
    have hc : ∀ n : ℤ, n = 0 ∨ n = 1 ∨ n = -1 ∨ (2 : ℝ) ≤ (n : ℝ) ^ 2 := fun n ↦ by
      by_cases h0 : n = 0; · exact Or.inl h0
      by_cases h1 : n = 1; · exact Or.inr (Or.inl h1)
      by_cases hm1 : n = -1; · exact Or.inr (Or.inr (Or.inl hm1))
      refine Or.inr (Or.inr (Or.inr ?_))
      rcases le_or_gt 2 n with hge | hlt
      · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
        nlinarith
      · have : (n : ℝ) ≤ -2 := by exact_mod_cast (show n ≤ -2 by omega)
        nlinarith
    rcases hc (d 0) with h0 | h0 | h0 | h0 <;> rcases hc (d 1) with h1 | h1 | h1 | h1 <;>
    rcases hc (d 2) with h2 | h2 | h2 | h2 <;> rcases hc (d 3) with h3 | h3 | h3 | h3 <;>
    try {
      have hs0 := sq_nonneg (d 0 : ℝ); have hs1 := sq_nonneg (d 1 : ℝ)
      have hs2 := sq_nonneg (d 2 : ℝ); have hs3 := sq_nonneg (d 3 : ℝ)
      try simp only [h0, h1, h2, h3, Int.cast_zero, Int.cast_one, Int.cast_neg] at hkz ⊢
      try omega
      try norm_num at hkz ⊢
      try linarith
    }
    · obtain ⟨j, hj⟩ := hd_ne; fin_cases j <;> simp [h0, h1, h2, h3] at hj
  have hdist_sq : dist z w ^ 2 = a ^ 2 * ∑ j : Fin 4, (d j : ℝ) ^ 2 := by
    rw [dist_sq_eq4, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hxz j, hxw j]; dsimp [d]; push_cast; ring
  have hr_eq : hypercube4StepSize m * Real.sqrt 2 / 2 = a * Real.sqrt 2 := by
    dsimp [a]; rw [hypercube4StepSize_succ]; ring
  rw [hr_eq]
  have hsq : (a * Real.sqrt 2) ^ 2 ≤ dist z w ^ 2 := by
    rw [hdist_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith
  nlinarith [dist_nonneg (x := z) (y := w), Real.sqrt_nonneg 2]

private lemma one_le_abs_nat_sub {a b : ℕ} (hne : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

private lemma half_le_abs_nat_sub_half (a b : ℕ) : (1 / 2 : ℝ) ≤ |(a : ℝ) - ((b : ℝ) + 1 / 2)| := by
  rcases le_or_gt a b with hle | hgt
  · have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

private lemma dist_ge_of_mem_grid4D_union_centers4D {m : ℕ} {z w : EuclideanSpace ℝ (Fin 4)}
    (hz : z ∈ grid4D m ∪ centers4D m) (hw : w ∈ grid4D m ∪ centers4D m) (hzw : z ≠ w) :
    hypercube4StepSize m ≤ dist z w := by
  set γ := hypercube4StepSize m; have hγ : 0 < γ := hypercube4StepSize_pos m
  have hgc : ∀ {u v : EuclideanSpace ℝ (Fin 4)}, u ∈ grid4D m → v ∈ centers4D m → γ ≤ dist u v := by
    rintro u v ⟨iu, _, hxu⟩ ⟨iv, _, hxv⟩
    have hcoord : ∀ j : Fin 4, (γ / 2) ^ 2 ≤ (u j - v j) ^ 2 := fun j ↦ by
      have habs : γ / 2 ≤ |u j - v j| := by
        rw [hxu j, hxv j, ← sub_mul, abs_mul, abs_of_pos hγ]
        calc γ / 2 = (1 / 2) * γ := by ring
          _ ≤ |(iu j : ℝ) - ((iv j : ℝ) + 1 / 2)| * γ :=
              mul_le_mul_of_nonneg_right (half_le_abs_nat_sub_half (iu j) (iv j)) hγ.le
      rw [← sq_abs (u j - v j)]; nlinarith [abs_nonneg (u j - v j)]
    have hsq : γ ^ 2 ≤ dist u v ^ 2 := by
      rw [dist_sq_eq4, Fin.sum_univ_four]
      have h0 := hcoord 0; have h1 := hcoord 1; have h2 := hcoord 2; have h3 := hcoord 3
      dsimp only at h0 h1 h2 h3 ⊢; linarith
    nlinarith [dist_nonneg (x := u) (y := v)]
  rcases hz with hzg | hzc <;> rcases hw with hwg | hwc
  · obtain ⟨iz, _, hxz⟩ := hzg; obtain ⟨iw, _, hxw⟩ := hwg
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, iz j ≠ iw j := by
      by_contra hall; push Not at hall; apply hzw; ext j; rw [hxz j, hxw j, hall j]
    have hcoord : γ ≤ |z j - w j| := by
      rw [hxz j, hxw j, ← sub_mul, abs_mul, abs_of_pos hγ]; nlinarith [one_le_abs_nat_sub hj]
    linarith [abs_coord_le_dist z w j]
  · exact hgc hzg hwc
  · rw [dist_comm]; exact hgc hwg hzc
  · obtain ⟨iz, _, hxz⟩ := hzc; obtain ⟨iw, _, hxw⟩ := hwc
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, iz j ≠ iw j := by
      by_contra hall; push Not at hall; apply hzw; ext j; rw [hxz j, hxw j, hall j]
    have hcoord : γ ≤ |z j - w j| := by
      rw [hxz j, hxw j, show ((iz j : ℝ) + 1 / 2) * γ - ((iw j : ℝ) + 1 / 2) * γ =
        ((iz j : ℝ) - (iw j : ℝ)) * γ by ring, abs_mul, abs_of_pos hγ]
      nlinarith [one_le_abs_nat_sub hj]
    linarith [abs_coord_le_dist z w j]

/-- Fill distance and exact argmax locus during stage (i) of cycle $m$, when $X$ lies strictly
between `grid4D m ∪ centers4D m` and `d4Lattice4D m`. -/
theorem fillDistance_eq_of_grid4D_union_centers4D {m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin 4))}
    (hlo : grid4D m ∪ centers4D m ⊆ X) (hhi : X ⊆ d4Lattice4D m) (hne : X ≠ d4Lattice4D m) :
    Metric.fillDistance X unitHypercube4 = hypercube4StepSize m * Real.sqrt 2 / 2 ∧
      {z ∈ unitHypercube4 | Metric.infDist z X = hypercube4StepSize m * Real.sqrt 2 / 2} =
        d4Lattice4D m \ X := by
  set γ := hypercube4StepSize m; set a := γ / 2; set r := γ * Real.sqrt 2 / 2
  have ha_pos : 0 < a := by dsimp [a, γ]; have := hypercube4StepSize_pos m; positivity
  have hr_pos : 0 < r := by dsimp [r, γ]; have := hypercube4StepSize_pos m; positivity
  have hr_sq : r ^ 2 = 2 * a ^ 2 := by
    dsimp [r, a]; rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hX_ne : X.Nonempty := ⟨pt4 fun _ ↦ 0, hlo (Or.inl ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _,
    fun _ ↦ by simp⟩)⟩
  refine fillDistance_and_argmax_of_pt
    ((d4Lattice4D_subset_grid4D_succ m).trans (grid4D_subset_unitHypercube4 (m + 1)))
    (Set.sdiff_nonempty.mpr fun hsub ↦ hne (Set.Subset.antisymm hhi hsub)) fun z hz ↦ ?_
  have hcell : ∀ j : Fin 4, ∃ (i : ℕ) (_ : i < 2 ^ m) (i' : ℕ) (_ : i' ≤ 2 ^ m),
      |z j - ((i : ℝ) + 1 / 2) * γ| ≤ a ∧
        |z j - (i' : ℝ) * γ| = a - |z j - ((i : ℝ) + 1 / 2) * γ| := fun j ↦ by
    obtain ⟨i, hi, i', hi', hu, _, hgu⟩ := exists_cell_coord4 (m := m)
      (mem_unitHypercube4_iff.mp hz j).1 (mem_unitHypercube4_iff.mp hz j).2
    exact ⟨i, hi, i', hi', hu, hgu⟩
  let i : Fin 4 → ℕ := fun j ↦ (hcell j).choose
  have hi : ∀ j, i j < 2 ^ m := fun j ↦ (hcell j).choose_spec.choose
  let i' : Fin 4 → ℕ := fun j ↦ (hcell j).choose_spec.choose_spec.choose
  have hi' : ∀ j, i' j ≤ 2 ^ m := fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose
  have hu_le : ∀ j, |z j - ((i j : ℝ) + 1 / 2) * γ| ≤ a :=
    fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hgu : ∀ j, |z j - (i' j : ℝ) * γ| = a - |z j - ((i j : ℝ) + 1 / 2) * γ| :=
    fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose_spec.2
  let c := pt4 fun j ↦ ((i j : ℝ) + 1 / 2) * γ
  let g := pt4 fun j ↦ (i' j : ℝ) * γ
  have hcX : c ∈ X := hlo (Or.inr ⟨i, hi, fun _ ↦ rfl⟩)
  have hgX : g ∈ X := hlo (Or.inl ⟨i', hi', fun _ ↦ rfl⟩)
  let u : Fin 4 → ℝ := fun j ↦ |z j - ((i j : ℝ) + 1 / 2) * γ|
  have hdc_sq : dist z c ^ 2 = ∑ j : Fin 4, (u j) ^ 2 := by
    rw [dist_sq_eq4]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← sq_abs]; rfl
  have hdg_sq : dist z g ^ 2 = ∑ j : Fin 4, (a - u j) ^ 2 := by
    rw [dist_sq_eq4]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq_abs]; dsimp [g]; rw [pt4_apply, hgu j]
  have hsum_id : dist z c ^ 2 + dist z g ^ 2 = 4 * a ^ 2 - 2 * ∑ j : Fin 4, u j * (a - u j) := by
    rw [hdc_sq, hdg_sq, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four]; ring
  have hprod_nn : ∀ j : Fin 4, 0 ≤ u j * (a - u j) := fun j ↦
    mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (hu_le j))
  have hsum_le : dist z c ^ 2 + dist z g ^ 2 ≤ 4 * a ^ 2 := by
    rw [hsum_id, Fin.sum_univ_four]
    have := hprod_nn 0; have := hprod_nn 1; have := hprod_nn 2; have := hprod_nn 3; linarith
  have hmin_le : Metric.infDist z X ≤ r := by
    have hle_c := Metric.infDist_le_dist_of_mem hcX (x := z)
    have hle_g := Metric.infDist_le_dist_of_mem hgX (x := z)
    have hinf0 : 0 ≤ Metric.infDist z X := Metric.infDist_nonneg
    rcases le_or_gt (dist z c) (dist z g) with hcg | hcg
    · have h1 : dist z c ^ 2 ≤ dist z g ^ 2 := pow_le_pow_left₀ dist_nonneg hcg 2
      have h2 : dist z c ^ 2 ≤ r ^ 2 := by linarith
      nlinarith
    · have h1 : dist z g ^ 2 ≤ dist z c ^ 2 := pow_le_pow_left₀ dist_nonneg hcg.le 2
      have h2 : dist z g ^ 2 ≤ r ^ 2 := by linarith
      nlinarith
  refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · have ha_csq : 2 * a ^ 2 ≤ dist z c ^ 2 := by
      rw [← hr_sq]; exact pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hcX) 2
    have ha_gsq : 2 * a ^ 2 ≤ dist z g ^ 2 := by
      rw [← hr_sq]; exact pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hgX) 2
    have hprod0 : ∀ j : Fin 4, u j * (a - u j) = 0 :=
      eq_zero_of_nonneg_of_sum_le_zero hprod_nn (by linarith [hsum_id])
    have hu_or : ∀ j : Fin 4, u j = 0 ∨ u j = a := fun j ↦ by
      rcases mul_eq_zero.mp (hprod0 j) with h0 | ha0
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp ha0).symm
    classical
    let k : Fin 4 → ℕ := fun j ↦ if u j = 0 then 2 * i j + 1 else 2 * i' j
    have hk_le : ∀ j : Fin 4, k j ≤ 2 ^ (m + 1) := fun j ↦ by
      have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      dsimp [k]; split_ifs
      · have := hi j; omega
      · have := hi' j; omega
    have hzk : ∀ j : Fin 4, z j = (k j : ℝ) * hypercube4StepSize (m + 1) := fun j ↦ by
      rw [hypercube4StepSize_succ]; dsimp [k]; split_ifs with h0
      · have htc : z j = ((i j : ℝ) + 1 / 2) * γ := sub_eq_zero.mp (abs_eq_zero.mp h0)
        rw [htc]; push_cast; ring
      · have hua : u j = a := (hu_or j).resolve_left h0
        have hguj := hgu j
        change |z j - (i' j : ℝ) * γ| = a - u j at hguj
        rw [hua, sub_self] at hguj
        have htg : z j = (i' j : ℝ) * γ := sub_eq_zero.mp (abs_eq_zero.mp hguj)
        rw [htg]; push_cast; ring
    have hc_eq : dist z c ^ 2 = 2 * a ^ 2 := by linarith
    rw [hdc_sq] at hc_eq
    have hu_sq : ∀ j : Fin 4, (u j) ^ 2 = (if u j = 0 then 0 else 1) * a ^ 2 := fun j ↦ by
      rcases hu_or j with h0 | ha0
      · simp [h0]
      · simp [ha0, ha_pos.ne']
    simp_rw [hu_sq, ← Finset.sum_mul] at hc_eq
    have hones : (∑ j : Fin 4, (if u j = 0 then (0 : ℕ) else 1)) = 2 := by
      have hreal : (∑ j : Fin 4, (if u j = 0 then (0 : ℝ) else 1)) = 2 :=
        mul_right_cancel₀ (sq_pos_of_pos ha_pos).ne' (hc_eq.trans (by ring))
      exact_mod_cast hreal
    have heven_k : Even (∑ j : Fin 4, k j) := by
      refine Nat.even_iff.mpr ?_; simp only [Fin.sum_univ_four, k] at hones ⊢
      split_ifs at hones ⊢ <;> omega
    refine ⟨⟨k, hk_le, heven_k, hzk⟩, fun hzX ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
  · refine le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦ ?_)
    exact dist_ge_of_mem_d4Lattice4D hdiff.1 (hhi hw) fun h ↦ hdiff.2 (h ▸ hw)

/-- Fill distance and exact argmax locus during stage (ii) of cycle $m$, when $X$ lies strictly
between `d4Lattice4D m` and `grid4D (m + 1) ∪ centers4D (m + 1)`. -/
theorem fillDistance_eq_of_d4Lattice4D {m : ℕ} {X : Set (EuclideanSpace ℝ (Fin 4))}
    (hlo : d4Lattice4D m ⊆ X) (hhi : X ⊆ grid4D (m + 1) ∪ centers4D (m + 1))
    (hne : X ≠ grid4D (m + 1) ∪ centers4D (m + 1)) :
    Metric.fillDistance X unitHypercube4 = hypercube4StepSize m / 2 ∧
      {z ∈ unitHypercube4 | Metric.infDist z X = hypercube4StepSize m / 2} =
        (grid4D (m + 1) ∪ centers4D (m + 1)) \ X := by
  set γ := hypercube4StepSize m; set a := hypercube4StepSize (m + 1)
  set b := a / 2; set r := γ / 2
  have ha_eq : a = r := hypercube4StepSize_succ m
  have hb_pos : 0 < b := by dsimp [b, a]; have := hypercube4StepSize_pos (m + 1); positivity
  have hr_pos : 0 < r := by dsimp [r, γ]; have := hypercube4StepSize_pos m; positivity
  have hr_sq : r ^ 2 = 4 * b ^ 2 := by rw [← ha_eq]; dsimp [b]; ring
  have hX_ne : X.Nonempty := ⟨pt4 fun _ ↦ 0, hlo ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, Even.zero,
    fun _ ↦ by simp⟩⟩
  refine fillDistance_and_argmax_of_pt
    (Set.union_subset (grid4D_subset_unitHypercube4 (m + 1))
      (centers4D_subset_unitHypercube4 (m + 1)))
    (Set.sdiff_nonempty.mpr fun hsub ↦ hne (Set.Subset.antisymm hhi hsub)) fun z hz ↦ ?_
  have hcell : ∀ j : Fin 4, ∃ (i : ℕ) (_ : i < 2 ^ (m + 1)) (i' : ℕ) (_ : i' ≤ 2 ^ (m + 1)),
      |z j - ((i : ℝ) + 1 / 2) * a| ≤ b ∧ (i' = i ∨ i' = i + 1) ∧
        |z j - (i' : ℝ) * a| = b - |z j - ((i : ℝ) + 1 / 2) * a| := fun j ↦
    exists_cell_coord4 (m := m + 1)
      (mem_unitHypercube4_iff.mp hz j).1 (mem_unitHypercube4_iff.mp hz j).2
  let i : Fin 4 → ℕ := fun j ↦ (hcell j).choose
  have hi : ∀ j, i j < 2 ^ (m + 1) := fun j ↦ (hcell j).choose_spec.choose
  let i' : Fin 4 → ℕ := fun j ↦ (hcell j).choose_spec.choose_spec.choose
  have hi' : ∀ j, i' j ≤ 2 ^ (m + 1) := fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose
  have hu_le : ∀ j, |z j - ((i j : ℝ) + 1 / 2) * a| ≤ b :=
    fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose_spec.1
  have hi'_or : ∀ j, i' j = i j ∨ i' j = i j + 1 :=
    fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hgu : ∀ j, |z j - (i' j : ℝ) * a| = b - |z j - ((i j : ℝ) + 1 / 2) * a| :=
    fun j ↦ (hcell j).choose_spec.choose_spec.choose_spec.choose_spec.2.2
  let y : Fin 4 → ℝ := fun j ↦ b - |z j - ((i j : ℝ) + 1 / 2) * a|
  have hy_nn : ∀ j, 0 ≤ y j := fun j ↦ sub_nonneg.mpr (hu_le j)
  have hy_le : ∀ j, y j ≤ b := fun j ↦ sub_le_self b (abs_nonneg _)
  have hy_sq_le : ∀ j, (y j) ^ 2 ≤ b ^ 2 := fun j ↦ by nlinarith [hy_nn j, hy_le j]
  let g := pt4 fun j ↦ (i' j : ℝ) * a
  have hdg_sq : dist z g ^ 2 = ∑ j : Fin 4, (y j) ^ 2 := by
    rw [dist_sq_eq4]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← sq_abs]; dsimp [g]; rw [pt4_apply, hgu j]
  by_cases heven : Even (∑ j : Fin 4, i' j)
  · have hgX : g ∈ X := hlo ⟨i', hi', heven, fun _ ↦ rfl⟩
    have hdg_le_sq : dist z g ^ 2 ≤ r ^ 2 := by
      rw [hdg_sq, hr_sq, Fin.sum_univ_four]
      have := hy_sq_le 0; have := hy_sq_le 1; have := hy_sq_le 2; have := hy_sq_le 3; linarith
    have hmin_le : Metric.infDist z X ≤ r := by
      have hle_g := Metric.infDist_le_dist_of_mem hgX (x := z)
      have hinf0 : 0 ≤ Metric.infDist z X := Metric.infDist_nonneg
      nlinarith [dist_nonneg (x := z) (y := g)]
    refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
    · have hr_gsq : 4 * b ^ 2 ≤ ∑ j : Fin 4, (y j) ^ 2 := by
        rw [← hdg_sq, ← hr_sq]
        exact pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem hgX) 2
      have hy_eq_b : ∀ j : Fin 4, y j = b := fun j ↦ by
        have := eq_of_le_of_four_mul_le_sum hy_sq_le hr_gsq j; nlinarith [hy_nn j]
      refine ⟨Or.inr ⟨i, hi, fun j ↦ ?_⟩, fun hzX ↦ ?_⟩
      · have hu0 : |z j - ((i j : ℝ) + 1 / 2) * a| = 0 := by
          have := hy_eq_b j; dsimp [y] at this; linarith
        exact sub_eq_zero.mp (abs_eq_zero.mp hu0)
      · rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
    · refine le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦ ?_)
      rw [← ha_eq]
      exact dist_ge_of_mem_grid4D_union_centers4D (m := m + 1) hdiff.1 (hhi hw)
        fun h ↦ hdiff.2 (h ▸ hw)
  · classical
    let ik : Fin 4 → Fin 4 → ℕ := fun k ↦ Function.update i' k (2 * i k + 1 - i' k)
    let gk : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun k ↦ pt4 fun j ↦ (ik k j : ℝ) * a
    have hgk_mem : ∀ k : Fin 4, gk k ∈ d4Lattice4D m := fun k ↦ by
      refine ⟨ik k, fun j ↦ ?_, ?_, fun _ ↦ rfl⟩
      · dsimp [ik]; rw [Function.update_apply]; split_ifs with hjk
        · rcases hi'_or k with h0 | h1 <;> have := hi k <;> omega
        · exact hi' j
      · have hodd_sum : (∑ j : Fin 4, i' j) % 2 = 1 := Nat.not_even_iff.mp heven
        have ho0 := hi'_or 0; have ho1 := hi'_or 1; have ho2 := hi'_or 2; have ho3 := hi'_or 3
        refine Nat.even_iff.mpr ?_
        simp only [Fin.sum_univ_four, ik, Function.update_apply] at hodd_sum ⊢
        fin_cases k <;> simp <;> omega
    have hgk_sq : ∀ k : Fin 4,
        dist z (gk k) ^ 2 = (2 * b - y k) ^ 2 + ∑ j : Fin 4, (y j) ^ 2 - (y k) ^ 2 := by
      intro k
      have hkk : (z k - gk k k) ^ 2 = (2 * b - y k) ^ 2 := by
        dsimp [gk, ik]; rw [pt4_apply, Function.update_self, ← sq_abs]
        have hmid_a : ((i k : ℝ) + 1 / 2) * a = (i k : ℝ) * a + b := by dsimp [b]; ring
        have hlen : ((i k + 1 : ℕ) : ℝ) * a = (i k : ℝ) * a + 2 * b := by push_cast; dsimp [b]; ring
        have hbounds := abs_le.mp (hu_le k)
        have hle_k : (i k : ℝ) * a ≤ z k := by linarith [hbounds.1, hmid_a]
        have hge_k : z k ≤ ((i k + 1 : ℕ) : ℝ) * a := by linarith [hbounds.2, hmid_a, hlen]
        rcases hi'_or k with h0 | h1
        · have h1' : 2 * i k + 1 - i' k = i k + 1 := by omega
          have hgu0 := hgu k
          rw [h0, abs_of_nonneg (sub_nonneg.mpr hle_k)] at hgu0
          rw [h1', abs_of_nonpos (sub_nonpos.mpr hge_k)]
          have hyk : z k - (i k : ℝ) * a = y k := hgu0
          rw [show -((z k - ((i k + 1 : ℕ) : ℝ) * a)) = 2 * b - y k by linarith [hlen, hyk]]
        · have h1' : 2 * i k + 1 - i' k = i k := by omega
          have hgu1 := hgu k
          rw [h1, abs_of_nonpos (sub_nonpos.mpr hge_k)] at hgu1
          rw [h1', abs_of_nonneg (sub_nonneg.mpr hle_k)]
          have hyk : -((z k - ((i k + 1 : ℕ) : ℝ) * a)) = y k := hgu1
          rw [show z k - (i k : ℝ) * a = 2 * b - y k by linarith [hlen, hyk]]
      have hjk : ∀ j : Fin 4, j ≠ k → (z j - gk k j) ^ 2 = (y j) ^ 2 := fun j hne_jk ↦ by
        dsimp [gk, ik]; rw [pt4_apply, Function.update_of_ne hne_jk, ← sq_abs, hgu j]
      rw [dist_sq_eq4, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases k
      · simp only [Fin.zero_eta] at hkk hjk ⊢
        rw [hkk, hjk 1 (by decide), hjk 2 (by decide), hjk 3 (by decide)]; ring
      · simp only [Fin.mk_one] at hkk hjk ⊢
        rw [hkk, hjk 0 (by decide), hjk 2 (by decide), hjk 3 (by decide)]; ring
      · simp only [Fin.reduceFinMk] at hkk hjk ⊢
        rw [hkk, hjk 0 (by decide), hjk 1 (by decide), hjk 3 (by decide)]; ring
      · simp only [Fin.reduceFinMk] at hkk hjk ⊢
        rw [hkk, hjk 0 (by decide), hjk 1 (by decide), hjk 2 (by decide)]; ring
    have havg_id : ∑ k : Fin 4, dist z (gk k) ^ 2 =
        16 * b ^ 2 - 4 * ∑ k : Fin 4, y k * (b - y k) := by
      simp only [Fin.sum_univ_four, hgk_sq 0, hgk_sq 1, hgk_sq 2, hgk_sq 3, Fin.sum_univ_four]; ring
    have hp_nn : ∀ k : Fin 4, 0 ≤ y k * (b - y k) := fun k ↦
      mul_nonneg (hy_nn k) (sub_nonneg.mpr (hy_le k))
    have hsum_gk_le : ∑ k : Fin 4, dist z (gk k) ^ 2 ≤ 16 * b ^ 2 := by
      rw [havg_id, Fin.sum_univ_four]
      have := hp_nn 0; have := hp_nn 1; have := hp_nn 2; have := hp_nn 3; linarith
    have hex_le : ∃ k : Fin 4, dist z (gk k) ^ 2 ≤ r ^ 2 := by
      rw [hr_sq]; simp only [Fin.sum_univ_four] at hsum_gk_le; by_contra hall; push Not at hall
      have := hall 0; have := hall 1; have := hall 2; have := hall 3; linarith
    have hmin_le : Metric.infDist z X ≤ r := by
      obtain ⟨k, hk_le⟩ := hex_le
      have hle_gk := Metric.infDist_le_dist_of_mem (hlo (hgk_mem k)) (x := z)
      have hinf0 : 0 ≤ Metric.infDist z X := Metric.infDist_nonneg
      nlinarith [dist_nonneg (x := z) (y := gk k)]
    refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
    · have hall_ge : ∀ k : Fin 4, 4 * b ^ 2 ≤ dist z (gk k) ^ 2 := fun k ↦ by
        rw [← hr_sq]
        exact pow_le_pow_left₀ hr_pos.le (heq ▸ Metric.infDist_le_dist_of_mem (hlo (hgk_mem k))) 2
      have h16 : 16 * b ^ 2 ≤ ∑ k : Fin 4, dist z (gk k) ^ 2 := by
        rw [Fin.sum_univ_four]
        have := hall_ge 0; have := hall_ge 1; have := hall_ge 2; have := hall_ge 3; linarith
      have hp0 : ∀ k : Fin 4, y k * (b - y k) = 0 :=
        eq_zero_of_nonneg_of_sum_le_zero hp_nn (by linarith [havg_id])
      have hy_or : ∀ k : Fin 4, y k = 0 ∨ y k = b := fun k ↦ by
        rcases mul_eq_zero.mp (hp0 k) with h0 | hb0
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp hb0).symm
      by_cases hall0 : ∀ k : Fin 4, y k = 0
      · refine ⟨Or.inl ⟨i', hi', fun j ↦ ?_⟩, fun hzX ↦ ?_⟩
        · have hguj := hgu j; have hyj := hall0 j; dsimp [y] at hyj
          exact sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
        · rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
      · push Not at hall0; obtain ⟨k₀, hk₀_ne⟩ := hall0
        have hk₀_b : y k₀ = b := (hy_or k₀).resolve_left hk₀_ne
        have hall_b : ∀ j : Fin 4, y j = b := by
          have hk₀_ge := hall_ge k₀; rw [hgk_sq k₀, hk₀_b] at hk₀_ge
          intro j; have := eq_of_le_of_four_mul_le_sum hy_sq_le (by linarith) j; nlinarith [hy_nn j]
        refine ⟨Or.inr ⟨i, hi, fun j ↦ ?_⟩, fun hzX ↦ ?_⟩
        · have hu0 : |z j - ((i j : ℝ) + 1 / 2) * a| = 0 := by
            have := hall_b j; dsimp [y] at this; linarith
          exact sub_eq_zero.mp (abs_eq_zero.mp hu0)
        · rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
    · refine le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦ ?_)
      rw [← ha_eq]
      exact dist_ge_of_mem_grid4D_union_centers4D (m := m + 1) hdiff.1 (hhi hw)
        fun h ↦ hdiff.2 (h ▸ hw)

end Hypercube4Decomposition

/-! ### 3. Initial 17-point cycle start and inductive cycle characterization -/

section Hypercube4CycleEvolution

private lemma fillDistance_eq_of_center_subset_zero4 {X : Set (EuclideanSpace ℝ (Fin 4))}
    (hcenter : hypercube4Center ∈ X) (hsub : X ⊆ grid4D 0 ∪ centers4D 0)
    (hne : X ≠ grid4D 0 ∪ centers4D 0) :
    Metric.fillDistance X unitHypercube4 = 1 ∧
      {z ∈ unitHypercube4 | Metric.infDist z X = 1} = (grid4D 0 ∪ centers4D 0) \ X := by
  have hX_ne : X.Nonempty := ⟨hypercube4Center, hcenter⟩
  refine fillDistance_and_argmax_of_pt
    (Set.union_subset (grid4D_subset_unitHypercube4 0) (centers4D_subset_unitHypercube4 0))
    (Set.sdiff_nonempty.mpr fun hsub' ↦ hne (Set.Subset.antisymm hsub hsub')) fun z hz ↦ ?_
  have hcoord_le : ∀ j : Fin 4, (z j - 1 / 2) ^ 2 ≤ 1 / 4 := fun j ↦ by
    have hzj := mem_unitHypercube4_iff.mp hz j
    have habs : |z j - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hzj.1], by linarith [hzj.2]⟩
    have := abs_le.mp habs; nlinarith
  have hdc_sq : dist z hypercube4Center ^ 2 = ∑ j : Fin 4, (z j - 1 / 2) ^ 2 := by
    rw [dist_sq_eq4]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hypercube4Center_apply]
  have hdc_le_sq : dist z hypercube4Center ^ 2 ≤ 1 := by
    rw [hdc_sq, Fin.sum_univ_four]
    have := hcoord_le 0; have := hcoord_le 1; have := hcoord_le 2; have := hcoord_le 3; linarith
  have hmin_le : Metric.infDist z X ≤ 1 := by
    have hle_c := Metric.infDist_le_dist_of_mem hcenter (x := z)
    have hinf0 : 0 ≤ Metric.infDist z X := Metric.infDist_nonneg
    nlinarith [dist_nonneg (x := z) (y := hypercube4Center)]
  refine ⟨hmin_le, ⟨fun heq ↦ ?_, fun hdiff ↦ ?_⟩⟩
  · have hrc : 1 ≤ dist z hypercube4Center := heq ▸ Metric.infDist_le_dist_of_mem hcenter
    have hr_csq : 4 * (1 / 4 : ℝ) ≤ ∑ j : Fin 4, (z j - 1 / 2) ^ 2 := by rw [← hdc_sq]; nlinarith
    have hcorner : ∀ j : Fin 4,
        ∃ i : ℕ, i ≤ 2 ^ 0 ∧ z j = (i : ℝ) * hypercube4StepSize 0 := fun j ↦ by
      have hsq : (z j - 1 / 2) ^ 2 = 1 / 4 := eq_of_le_of_four_mul_le_sum hcoord_le hr_csq j
      rcases mul_eq_zero.mp (show (z j - 0) * (z j - 1) = 0 by linarith) with hz0 | hz1
      · exact ⟨0, by norm_num, by simp [sub_eq_zero.mp hz0]⟩
      · exact ⟨1, by norm_num, by simp [sub_eq_zero.mp hz1]⟩
    refine ⟨Or.inl ⟨fun j ↦ (hcorner j).choose, fun j ↦ (hcorner j).choose_spec.1,
      fun j ↦ (hcorner j).choose_spec.2⟩, fun hzX ↦ ?_⟩
    rw [Metric.infDist_zero_of_mem hzX] at heq; linarith
  · refine le_antisymm hmin_le ((Metric.le_infDist hX_ne).mpr fun w hw ↦ ?_)
    have hzw : z ≠ w := fun h ↦ hdiff.2 (h ▸ hw)
    have hzg : z ∈ grid4D 0 := by
      rcases hdiff.1 with hzg | ⟨i, hi, hzc⟩
      · exact hzg
      · exfalso; apply hdiff.2
        have heq_c : z = hypercube4Center := pt4_eq_of_coords fun j ↦ by
          have hij : i j = 0 := by have := hi j; omega
          rw [hzc j, hij, hypercube4StepSize_zero, hypercube4Center_apply]; norm_num
        exact heq_c ▸ hcenter
    by_cases hwc : w = hypercube4Center
    · rw [hwc]; obtain ⟨i, hi, hzg'⟩ := hzg
      have hsq_eq : dist z hypercube4Center ^ 2 = 1 := by
        rw [hdc_sq, Fin.sum_univ_four]
        have hterm : ∀ j : Fin 4, (z j - 1 / 2) ^ 2 = 1 / 4 := fun j ↦ by
          rw [hzg' j, hypercube4StepSize_zero]
          rcases (show i j = 0 ∨ i j = 1 by have := hi j; omega) with h0 | h1
          · rw [h0]; norm_num
          · rw [h1]; norm_num
        rw [hterm 0, hterm 1, hterm 2, hterm 3]; norm_num
      nlinarith [dist_nonneg (x := z) (y := hypercube4Center)]
    · have hwg : w ∈ grid4D 0 := by
        rcases hsub hw with hwg | ⟨i, hi, hwc'⟩
        · exact hwg
        · exfalso; apply hwc; exact pt4_eq_of_coords fun j ↦ by
            have hij : i j = 0 := by have := hi j; omega
            rw [hwc' j, hij, hypercube4StepSize_zero, hypercube4Center_apply]; norm_num
      obtain ⟨iz, _, hxz⟩ := hzg; obtain ⟨iw, _, hxw⟩ := hwg
      obtain ⟨j, hj⟩ : ∃ j : Fin 4, iz j ≠ iw j := by
        by_contra hall; push Not at hall; apply hzw; ext j; rw [hxz j, hxw j, hall j]
      have hcoord : 1 ≤ |z j - w j| := by
        rw [hxz j, hxw j, hypercube4StepSize_zero]; simpa using one_le_abs_nat_sub hj
      linarith [abs_coord_le_dist z w j]

/-- For any greedy packing sequence in `unitHypercube4` initialized at `hypercube4Center`, the
17-point prefix equals `grid4D 0 ∪ centers4D 0` (the 16 vertices and center of $[0, 1]^4$). -/
theorem designPrefix_seventeen_eq {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center) :
    designPrefix x 17 = grid4D 0 ∪ centers4D 0 := by
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  have hstep : ∀ k ≤ 16, hypercube4Center ∈ designPrefix x (k + 1) ∧
      designPrefix x (k + 1) ⊆ grid4D 0 ∪ centers4D 0 := by
    intro k hk; induction k with
    | zero =>
      rw [designPrefix_one, hx0]
      exact ⟨Set.mem_singleton _, Set.singleton_subset_iff.mpr
        (Or.inr ⟨fun _ ↦ 0, fun _ ↦ by norm_num, fun _ ↦ by simp⟩)⟩
    | succ l ih =>
      obtain ⟨hcen, hsub⟩ := ih (by omega)
      have hne : designPrefix x (l + 1) ≠ grid4D 0 ∪ centers4D 0 := fun h ↦ by
        have hc := congrArg Set.ncard h
        rw [(hx_des.isPointDesign_designPrefix (l + 1)).ncard_eq, ncard_grid4D_union_centers4D,
          hypercube4CycleStart_zero] at hc; omega
      obtain ⟨hfd, harg⟩ := fillDistance_eq_of_center_subset_zero4 hcen hsub hne
      have hx_mem : x (l + 1) ∈ (grid4D 0 ∪ centers4D 0) \ designPrefix x (l + 1) := by
        rw [← harg]; refine ⟨((isGreedyPackingSeq_iff.mp hx).2 l).1, ?_⟩
        rw [(hx.upTo (l + 2)).infDist_eq_fillDistance isBounded_unitHypercube4 (by omega), hfd]
      rw [designPrefix_succ]
      exact ⟨Set.mem_insert_of_mem _ hcen, Set.insert_subset hx_mem.1 hsub⟩
  refine Set.eq_of_subset_of_ncard_le (hstep 16 le_rfl).2 ?_ (finite_grid4D_union_centers4D 0)
  rw [(hx_des.isPointDesign_designPrefix 17).ncard_eq, ncard_grid4D_union_centers4D,
    hypercube4CycleStart_zero]

private lemma stage1_between4 {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) {m : ℕ}
    (hstart : designPrefix x (hypercube4CycleStart m) = grid4D m ∪ centers4D m)
    {n : ℕ} (hlo : hypercube4CycleStart m ≤ n)
    (hhi : n ≤ hypercube4CycleStart m + hypercube4MidLen m) :
    grid4D m ∪ centers4D m ⊆ designPrefix x n ∧ designPrefix x n ⊆ d4Lattice4D m := by
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlo; clear hlo
  induction r with
  | zero =>
    simp only [Nat.add_zero, hstart]
    exact ⟨Set.Subset.rfl, grid4D_union_centers4D_subset_d4Lattice4D m⟩
  | succ k ih =>
    obtain ⟨hsub_lo, hsub_hi⟩ := ih (by omega)
    set n' := hypercube4CycleStart m + k
    have hn'_pos : 1 ≤ n' := le_trans (by omega : 1 ≤ 17)
      (le_trans (seventeen_le_hypercube4CycleStart m) (Nat.le_add_right _ _))
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hn'_pos
    have hne : designPrefix x n' ≠ d4Lattice4D m := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix n').ncard_eq, ncard_d4Lattice4D] at hc; omega
    obtain ⟨hfd, harg⟩ := fillDistance_eq_of_grid4D_union_centers4D hsub_lo hsub_hi hne
    rw [hl] at harg hsub_lo hsub_hi
    have hx_mem : x (l + 1) ∈ d4Lattice4D m \ designPrefix x (l + 1) := by
      rw [← harg]; refine ⟨((isGreedyPackingSeq_iff.mp hx).2 l).1, ?_⟩
      rw [(hx.upTo (l + 2)).infDist_eq_fillDistance isBounded_unitHypercube4 (by omega), ← hl, hfd]
    rw [show hypercube4CycleStart m + (k + 1) = (l + 1) + 1 by omega, designPrefix_succ]
    exact ⟨hsub_lo.trans (Set.subset_insert _ _), Set.insert_subset hx_mem.1 hsub_hi⟩

private lemma stage2_between4 {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) {m : ℕ}
    (hmid : designPrefix x (hypercube4CycleStart m + hypercube4MidLen m) = d4Lattice4D m)
    {n : ℕ} (hlo : hypercube4CycleStart m + hypercube4MidLen m ≤ n)
    (hhi : n ≤ hypercube4CycleStart (m + 1)) :
    d4Lattice4D m ⊆ designPrefix x n ∧
      designPrefix x n ⊆ grid4D (m + 1) ∪ centers4D (m + 1) := by
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hlo; clear hlo
  induction r with
  | zero =>
    simp only [Nat.add_zero, hmid]
    exact ⟨Set.Subset.rfl, (d4Lattice4D_subset_grid4D_succ m).trans Set.subset_union_left⟩
  | succ k ih =>
    obtain ⟨hsub_lo, hsub_hi⟩ := ih (by omega)
    set n' := hypercube4CycleStart m + hypercube4MidLen m + k
    have hn'_pos : 1 ≤ n' := by have := seventeen_le_hypercube4CycleStart m; omega
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le' hn'_pos
    have hne : designPrefix x n' ≠ grid4D (m + 1) ∪ centers4D (m + 1) := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix n').ncard_eq,
        ncard_grid4D_union_centers4D] at hc; omega
    obtain ⟨hfd, harg⟩ := fillDistance_eq_of_d4Lattice4D hsub_lo hsub_hi hne
    rw [hl] at harg hsub_lo hsub_hi
    have hx_mem : x (l + 1) ∈ (grid4D (m + 1) ∪ centers4D (m + 1)) \ designPrefix x (l + 1) := by
      rw [← harg]; refine ⟨((isGreedyPackingSeq_iff.mp hx).2 l).1, ?_⟩
      rw [(hx.upTo (l + 2)).infDist_eq_fillDistance isBounded_unitHypercube4 (by omega), ← hl, hfd]
    rw [show hypercube4CycleStart m + hypercube4MidLen m + (k + 1) = (l + 1) + 1 by omega,
      designPrefix_succ]
    exact ⟨hsub_lo.trans (Set.subset_insert _ _), Set.insert_subset hx_mem.1 hsub_hi⟩

/-- At the start of cycle $m$, `designPrefix x n_m` equals `grid4D m ∪ centers4D m`. -/
theorem designPrefix_hypercube4CycleStart_eq {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center) (m : ℕ) :
    designPrefix x (hypercube4CycleStart m) = grid4D m ∪ centers4D m := by
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  induction m with
  | zero => rw [hypercube4CycleStart_zero]; exact designPrefix_seventeen_eq hx hx0
  | succ k ih =>
    have hmid_k : designPrefix x (hypercube4CycleStart k + hypercube4MidLen k) = d4Lattice4D k := by
      have hsub := (stage1_between4 hx ih (hypercube4CycleStart_lt_add_midLen k).le le_rfl).2
      refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_d4Lattice4D k)
      rw [(hx_des.isPointDesign_designPrefix
        (hypercube4CycleStart k + hypercube4MidLen k)).ncard_eq, ncard_d4Lattice4D]
    have hsub := (stage2_between4 hx hmid_k (hypercube4Add_midLen_lt_succ k).le le_rfl).2
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_grid4D_union_centers4D (k + 1))
    rw [(hx_des.isPointDesign_designPrefix (hypercube4CycleStart (k + 1))).ncard_eq,
      ncard_grid4D_union_centers4D]

/-- At the end of stage (i) of cycle $m$, `designPrefix x (n_m + \ell_m)` equals the truncated
$D_4$ checkerboard lattice `d4Lattice4D m`. -/
theorem designPrefix_hypercube4CycleMid_eq {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center) (m : ℕ) :
    designPrefix x (hypercube4CycleStart m + hypercube4MidLen m) = d4Lattice4D m := by
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  have hsub := (stage1_between4 hx (designPrefix_hypercube4CycleStart_eq hx hx0 m)
    (hypercube4CycleStart_lt_add_midLen m).le le_rfl).2
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (finite_d4Lattice4D m)
  rw [(hx_des.isPointDesign_designPrefix
    (hypercube4CycleStart m + hypercube4MidLen m)).ncard_eq, ncard_d4Lattice4D]

end Hypercube4CycleEvolution

/-! ### 4. Exact packing, covering, and mesh-ratio performance on $[0, 1]^4$ -/

section MainTheorem4

/-- On the compact unit hypercube $[0, 1]^4 \subset \mathbb{R}^4$, greedy packing initialized at
`hypercube4Center` admits an infinite sequence. -/
theorem exists_greedyPackingSeq_unitHypercube4 :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 4),
      x 0 = hypercube4Center ∧ IsGreedyPackingSeq unitHypercube4 x :=
  exists_isGreedyPackingSeq isCompact_unitHypercube4 hypercube4Center_mem_unitHypercube4

private lemma half_sqrt2_div_two_eq {γ : ℝ} :
    (γ * Real.sqrt 2 / 2) / 2 = γ / (2 * Real.sqrt 2) := by
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  calc (γ * Real.sqrt 2 / 2) / 2
      = γ * Real.sqrt 2 ^ 2 / (4 * Real.sqrt 2) := by field_simp; ring
    _ = γ * 2 / (4 * Real.sqrt 2) := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = γ / (2 * Real.sqrt 2) := by field_simp; norm_num

/-- Exact packing radius, fill distance, mesh ratio, and lattice characterizations for Euclidean
greedy packing initialized at $(1/2, 1/2, 1/2, 1/2)$ on $[0, 1]^4$ for any cycle index $m$ with
$n_m \le n < n_{m+1}$. -/
theorem greedyPacking_unitHypercube4_exact_of_mem {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center)
    {n m : ℕ} (hm : hypercube4CycleStart m ≤ n ∧ n < hypercube4CycleStart (m + 1)) :
    let γ := hypercube4StepSize m
    let nm := hypercube4CycleStart m
    let ℓm := hypercube4MidLen m
    (n = nm →
      Metric.separationRadius (designPrefix x n) = γ / 2 ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ * Real.sqrt 2 / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = Real.sqrt 2) ∧
    (nm + 1 ≤ n ∧ n ≤ nm + ℓm - 1 →
      Metric.separationRadius (designPrefix x n) = γ / (2 * Real.sqrt 2) ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ * Real.sqrt 2 / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = 2) ∧
    (n = nm + ℓm →
      Metric.separationRadius (designPrefix x n) = γ / (2 * Real.sqrt 2) ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = Real.sqrt 2) ∧
    (nm + ℓm + 1 ≤ n ∧ n ≤ hypercube4CycleStart (m + 1) - 1 →
      Metric.separationRadius (designPrefix x n) = γ / 4 ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = 2) ∧
    designPrefix x nm = grid4D m ∪ centers4D m ∧
    designPrefix x (nm + ℓm) = d4Lattice4D m := by
  dsimp only
  set γ := hypercube4StepSize m; set nm := hypercube4CycleStart m; set ℓm := hypercube4MidLen m
  have hγ : 0 < γ := hypercube4StepSize_pos m
  have hsq2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h17 : 17 ≤ nm := seventeen_le_hypercube4CycleStart m
  have hlt1 : nm < nm + ℓm := hypercube4CycleStart_lt_add_midLen m
  have hlt2 : nm + ℓm < hypercube4CycleStart (m + 1) := hypercube4Add_midLen_lt_succ m
  have hstart := designPrefix_hypercube4CycleStart_eq hx hx0 m
  have hmid := designPrefix_hypercube4CycleMid_eq hx hx0 m
  have hsr_eq : ∀ k ≥ 2, Metric.separationRadius (designPrefix x k) =
      Metric.fillDistance (designPrefix x (k - 1)) unitHypercube4 / 2 := fun k hk ↦
    separationRadius_greedyPackingSeq hx isBounded_unitHypercube4 unitHypercube4_infinite hk
  have hx_des : IsDesignSeq unitHypercube4 x :=
    hx.isDesignSeq isBounded_unitHypercube4 unitHypercube4_infinite
  refine ⟨?_, ?_, ?_, ?_, hstart, hmid⟩
  · intro hnm; rw [hnm]
    have hne : designPrefix x nm ≠ d4Lattice4D m := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix nm).ncard_eq, ncard_d4Lattice4D] at hc
      exact hlt1.ne hc
    have hfd_n : Metric.fillDistance (designPrefix x nm) unitHypercube4 = γ * Real.sqrt 2 / 2 :=
      (fillDistance_eq_of_grid4D_union_centers4D hstart.ge
        (hstart.le.trans (grid4D_union_centers4D_subset_d4Lattice4D m)) hne).1
    have hfd_prev : Metric.fillDistance (designPrefix x (nm - 1)) unitHypercube4 = γ := by
      cases hk : m with
      | zero =>
        have hnm0 : nm = 17 := by dsimp [nm]; rw [hk, hypercube4CycleStart_zero]
        have hγ0 : γ = 1 := by dsimp [γ]; rw [hk, hypercube4StepSize_zero]
        rw [hnm0, hγ0]
        have hne16 : designPrefix x 16 ≠ grid4D 0 ∪ centers4D 0 := fun h ↦ by
          have hc := congrArg Set.ncard h
          rw [(hx_des.isPointDesign_designPrefix 16).ncard_eq, ncard_grid4D_union_centers4D,
            hypercube4CycleStart_zero] at hc; omega
        simpa using (fillDistance_eq_of_center_subset_zero4
          (mem_designPrefix_iff.mpr ⟨0, by omega, hx0⟩)
          (by rw [← designPrefix_seventeen_eq hx hx0]; exact designPrefix_mono (by omega)) hne16).1
      | succ m' =>
        have hnm_eq : nm = hypercube4CycleStart (m' + 1) := by dsimp [nm]; rw [hk]
        obtain ⟨hlo', hhi'⟩ := stage2_between4 hx (designPrefix_hypercube4CycleMid_eq hx hx0 m')
          (Nat.le_sub_one_of_lt (hypercube4Add_midLen_lt_succ m')) (Nat.sub_le _ _)
        have hne' : designPrefix x (hypercube4CycleStart (m' + 1) - 1) ≠
            grid4D (m' + 1) ∪ centers4D (m' + 1) := fun h ↦ by
          have hc := congrArg Set.ncard h
          rw [(hx_des.isPointDesign_designPrefix (hypercube4CycleStart (m' + 1) - 1)).ncard_eq,
            ncard_grid4D_union_centers4D] at hc
          have := seventeen_le_hypercube4CycleStart (m' + 1); omega
        have hfd' := (fillDistance_eq_of_d4Lattice4D hlo' hhi' hne').1
        have hstep' : hypercube4StepSize m' = 2 * γ := by
          dsimp [γ]; rw [hk, hypercube4StepSize_succ]; ring
        rw [hnm_eq, hfd', hstep']; ring
    have hsr_n : Metric.separationRadius (designPrefix x nm) = γ / 2 := by
      rw [hsr_eq nm (by omega), hfd_prev]
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hlo_n, hhi_n⟩ := stage1_between4 hx hstart (n := n) (by omega) (by omega)
    obtain ⟨hlo_p, hhi_p⟩ := stage1_between4 hx hstart (n := n - 1) (by omega) (by omega)
    have hne_n : designPrefix x n ≠ d4Lattice4D m := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix n).ncard_eq, ncard_d4Lattice4D] at hc; omega
    have hne_p : designPrefix x (n - 1) ≠ d4Lattice4D m := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix (n - 1)).ncard_eq, ncard_d4Lattice4D] at hc; omega
    have hfd_n : Metric.fillDistance (designPrefix x n) unitHypercube4 = γ * Real.sqrt 2 / 2 :=
      (fillDistance_eq_of_grid4D_union_centers4D hlo_n hhi_n hne_n).1
    have hfd_p : Metric.fillDistance (designPrefix x (n - 1)) unitHypercube4 =
        γ * Real.sqrt 2 / 2 :=
      (fillDistance_eq_of_grid4D_union_centers4D hlo_p hhi_p hne_p).1
    have hsr_n : Metric.separationRadius (designPrefix x n) = γ / (2 * Real.sqrt 2) := by
      rw [hsr_eq n (by omega), hfd_p]; exact half_sqrt2_div_two_eq
    refine ⟨hsr_n, hfd_n, ?_⟩
    rw [Metric.meshRatio_def, hfd_n, hsr_n]
    calc (γ * Real.sqrt 2 / 2) / (γ / (2 * Real.sqrt 2))
        = Real.sqrt 2 ^ 2 := by field_simp
      _ = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · intro hkm; rw [hkm]
    have hne : designPrefix x (nm + ℓm) ≠ grid4D (m + 1) ∪ centers4D (m + 1) := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix (nm + ℓm)).ncard_eq,
        ncard_grid4D_union_centers4D] at hc; exact hlt2.ne hc
    have hfd_n : Metric.fillDistance (designPrefix x (nm + ℓm)) unitHypercube4 = γ / 2 :=
      (fillDistance_eq_of_d4Lattice4D hmid.ge
        (hmid.le.trans ((d4Lattice4D_subset_grid4D_succ m).trans Set.subset_union_left)) hne).1
    obtain ⟨hlo_p, hhi_p⟩ := stage1_between4 hx hstart (n := nm + ℓm - 1) (by omega) (by omega)
    have hne_p : designPrefix x (nm + ℓm - 1) ≠ d4Lattice4D m := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix (nm + ℓm - 1)).ncard_eq, ncard_d4Lattice4D] at hc
      omega
    have hfd_p : Metric.fillDistance (designPrefix x (nm + ℓm - 1)) unitHypercube4 =
        γ * Real.sqrt 2 / 2 :=
      (fillDistance_eq_of_grid4D_union_centers4D hlo_p hhi_p hne_p).1
    have hsr_n : Metric.separationRadius (designPrefix x (nm + ℓm)) = γ / (2 * Real.sqrt 2) := by
      rw [hsr_eq (nm + ℓm) (by omega), hfd_p]; exact half_sqrt2_div_two_eq
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp
  · rintro ⟨hlo, hhi⟩
    obtain ⟨hlo_n, hhi_n⟩ := stage2_between4 hx hmid (n := n) (by omega) (by omega)
    obtain ⟨hlo_p, hhi_p⟩ := stage2_between4 hx hmid (n := n - 1) (by omega) (by omega)
    have hne_n : designPrefix x n ≠ grid4D (m + 1) ∪ centers4D (m + 1) := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix n).ncard_eq, ncard_grid4D_union_centers4D] at hc; omega
    have hne_p : designPrefix x (n - 1) ≠ grid4D (m + 1) ∪ centers4D (m + 1) := fun h ↦ by
      have hc := congrArg Set.ncard h
      rw [(hx_des.isPointDesign_designPrefix (n - 1)).ncard_eq,
        ncard_grid4D_union_centers4D] at hc; omega
    have hfd_n : Metric.fillDistance (designPrefix x n) unitHypercube4 = γ / 2 :=
      (fillDistance_eq_of_d4Lattice4D hlo_n hhi_n hne_n).1
    have hfd_p : Metric.fillDistance (designPrefix x (n - 1)) unitHypercube4 = γ / 2 :=
      (fillDistance_eq_of_d4Lattice4D hlo_p hhi_p hne_p).1
    have hsr_n : Metric.separationRadius (designPrefix x n) = γ / 4 := by
      rw [hsr_eq n (by omega), hfd_p]; ring
    refine ⟨hsr_n, hfd_n, ?_⟩; rw [Metric.meshRatio_def, hfd_n, hsr_n]; field_simp; norm_num

/-- Exact packing radius, fill distance, mesh ratio, and lattice characterizations for Euclidean
greedy packing initialized at $(1/2, 1/2, 1/2, 1/2)$ on $[0, 1]^4$ across all four regimes of
each cycle $m = m(n)$ ($n \ge 17$). -/
theorem greedyPacking_unitHypercube4_exact {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center)
    {n : ℕ} (hn : 17 ≤ n) :
    let m := hypercube4CycleIndex n
    let γ := hypercube4StepSize m
    let nm := hypercube4CycleStart m
    let ℓm := hypercube4MidLen m
    (n = nm →
      Metric.separationRadius (designPrefix x n) = γ / 2 ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ * Real.sqrt 2 / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = Real.sqrt 2) ∧
    (nm + 1 ≤ n ∧ n ≤ nm + ℓm - 1 →
      Metric.separationRadius (designPrefix x n) = γ / (2 * Real.sqrt 2) ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ * Real.sqrt 2 / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = 2) ∧
    (n = nm + ℓm →
      Metric.separationRadius (designPrefix x n) = γ / (2 * Real.sqrt 2) ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = Real.sqrt 2) ∧
    (nm + ℓm + 1 ≤ n ∧ n ≤ hypercube4CycleStart (m + 1) - 1 →
      Metric.separationRadius (designPrefix x n) = γ / 4 ∧
        Metric.fillDistance (designPrefix x n) unitHypercube4 = γ / 2 ∧
        Metric.meshRatio (designPrefix x n) unitHypercube4 = 2) ∧
    designPrefix x nm = grid4D m ∪ centers4D m ∧
    designPrefix x (nm + ℓm) = d4Lattice4D m :=
  greedyPacking_unitHypercube4_exact_of_mem hx hx0 (hypercube4CycleIndex_spec hn)

/-- For every $n \ge 17$, the mesh ratio $\rho(\mathbf{X}_n, [0, 1]^4)$ of Euclidean greedy packing
initialized at $(1/2, 1/2, 1/2, 1/2)$ takes only the two values $\sqrt{2}$ or $2$. -/
theorem meshRatio_greedyPacking_unitHypercube4_mem {x : ℕ → EuclideanSpace ℝ (Fin 4)}
    (hx : IsGreedyPackingSeq unitHypercube4 x) (hx0 : x 0 = hypercube4Center)
    {n : ℕ} (hn : 17 ≤ n) :
    Metric.meshRatio (designPrefix x n) unitHypercube4 = Real.sqrt 2 ∨
      Metric.meshRatio (designPrefix x n) unitHypercube4 = 2 := by
  obtain ⟨h1, h2, h3, h4, _, _⟩ := greedyPacking_unitHypercube4_exact hx hx0 hn
  obtain ⟨hlo, hhi⟩ := hypercube4CycleIndex_spec hn
  set m := hypercube4CycleIndex n; set nm := hypercube4CycleStart m; set ℓm := hypercube4MidLen m
  have hlt1 : nm < nm + ℓm := hypercube4CycleStart_lt_add_midLen m
  have hlt2 : nm + ℓm < hypercube4CycleStart (m + 1) := hypercube4Add_midLen_lt_succ m
  by_cases hn_start : n = nm
  · exact Or.inl (h1 hn_start).2.2
  · by_cases hn_lt_mid : n < nm + ℓm
    · exact Or.inr (h2 ⟨by omega, by omega⟩).2.2
    · by_cases hn_mid : n = nm + ℓm
      · exact Or.inl (h3 hn_mid).2.2
      · exact Or.inr (h4 ⟨by omega, by omega⟩).2.2

end MainTheorem4

end Papers.arxiv_2112_10401
