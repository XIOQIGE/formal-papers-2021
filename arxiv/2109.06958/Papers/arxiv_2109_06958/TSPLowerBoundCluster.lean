module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPGridMean

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06958.NearestNeighborDensities

/-!
# Isolated 3-Cluster Tour Lower Bound

This module proves the deterministic Hamiltonian-cycle lower bound underlying `betaLower < tspBeta`:
every tour on `n ≥ 4` distinct points in `ℝ²` has length at least
`(1 / 2) * ∑ i, nn12Sum x i + ∑ i, pointBonus x i`, where `nn12Sum x i` is the sum of the 1st and
2nd nearest-neighbor distances from `x i`, and `pointBonus x i` is the excess forced by any
isolated mutual 2-nearest-neighbor triple rooted at `i` opposite its longest edge.

## Main definitions

- `minDistExcl`, `nn1Dist`, `nn12Sum`, `nn2Dist`: 1st/2nd nearest-neighbor and exclusion distances.
- `tripleBonus`, `pointBonus`: isolated mutual 2-nearest-neighbor 3-cluster excess.

## Main results

- `nn12_add_bonus_le_tspCostFin`: deterministic tour lower bound for injective `x : Fin n → Plane`.
- `ae_injective_pi_uniform`: `x : Fin n → Plane` is almost surely injective under i.i.d. uniform
  sampling on `[0, 1]²`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section DeterministicTourBound

/-- Minimum distance from `x i` to `{ x m | m ∉ E }`, or `0` if `Finset.univ \ E` is empty. -/
noncomputable def minDistExcl {n : ℕ} (x : Fin n → Plane) (i : Fin n)
    (E : Finset (Fin n)) : ℝ :=
  if h : (Finset.univ \ E).Nonempty then
    ((Finset.univ \ E).image (fun m ↦ dist (x i) (x m))).min' (h.image _)
  else 0

/-- First nearest-neighbor distance from `x i` among `j ≠ i`. -/
noncomputable def nn1Dist {n : ℕ} (x : Fin n → Plane) (i : Fin n) : ℝ :=
  minDistExcl x i {i}

/-- Sum of the 1st and 2nd nearest-neighbor distances from `x i` among distinct `a, b ≠ i`. -/
noncomputable def nn12Sum {n : ℕ} (x : Fin n → Plane) (i : Fin n) : ℝ :=
  if h : ((Finset.univ.erase i).offDiag).Nonempty then
    (((Finset.univ.erase i).offDiag).image
      (fun p ↦ dist (x i) (x p.1) + dist (x i) (x p.2))).min' (h.image _)
  else 0

/-- Second nearest-neighbor distance `d₂(x_i) = nn12Sum x i - nn1Dist x i`. -/
noncomputable def nn2Dist {n : ℕ} (x : Fin n → Plane) (i : Fin n) : ℝ :=
  nn12Sum x i - nn1Dist x i

/-- Isolated 3-cluster excess assigned to the unique vertex `i` opposite the longest side of
`{i, j, k}` when `d(x_i, x_j) < d(x_i, x_k) < d(x_j, x_k)` and
`d(x_i, x_k) + d(x_j, x_k) < minDistExcl x i {i, j, k}`. -/
noncomputable def tripleBonus {n : ℕ} (x : Fin n → Plane) (i j k : Fin n) : ℝ :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
     dist (x i) (x j) < dist (x i) (x k) ∧
     dist (x i) (x k) < dist (x j) (x k) ∧
     dist (x i) (x k) + dist (x j) (x k) < minDistExcl x i {i, j, k}
  then
    minDistExcl x i {i, j, k} - (dist (x i) (x j) + dist (x i) (x k)) / 2 - dist (x j) (x k)
  else 0

/-- Total 3-cluster bonus attributed to vertex `i`. -/
noncomputable def pointBonus {n : ℕ} (x : Fin n → Plane) (i : Fin n) : ℝ :=
  ∑ j : Fin n, ∑ k : Fin n, tripleBonus x i j k

theorem minDistExcl_eq {n : ℕ} (x : Fin n → Plane) (i : Fin n) (E : Finset (Fin n)) :
    minDistExcl x i E =
      if h : (Finset.univ \ E).Nonempty then
        ((Finset.univ \ E).image (fun m ↦ dist (x i) (x m))).min' (h.image _)
      else 0 := by rw [minDistExcl]

theorem nn1Dist_eq {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    nn1Dist x i = minDistExcl x i {i} := by rw [nn1Dist]

theorem nn12Sum_eq {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    nn12Sum x i =
      if h : ((Finset.univ.erase i).offDiag).Nonempty then
        (((Finset.univ.erase i).offDiag).image
          (fun p ↦ dist (x i) (x p.1) + dist (x i) (x p.2))).min' (h.image _)
      else 0 := by rw [nn12Sum]

theorem nn2Dist_eq {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    nn2Dist x i = nn12Sum x i - nn1Dist x i := by rw [nn2Dist]

theorem nn1Dist_add_nn2Dist {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    nn1Dist x i + nn2Dist x i = nn12Sum x i := by rw [nn2Dist_eq]; ring

theorem tripleBonus_eq {n : ℕ} (x : Fin n → Plane) (i j k : Fin n) :
    tripleBonus x i j k =
      if i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
         dist (x i) (x j) < dist (x i) (x k) ∧
         dist (x i) (x k) < dist (x j) (x k) ∧
         dist (x i) (x k) + dist (x j) (x k) < minDistExcl x i {i, j, k}
      then
        minDistExcl x i {i, j, k} - (dist (x i) (x j) + dist (x i) (x k)) / 2 - dist (x j) (x k)
      else 0 := by rw [tripleBonus]

theorem pointBonus_eq {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    pointBonus x i = ∑ j : Fin n, ∑ k : Fin n, tripleBonus x i j k := by rw [pointBonus]

theorem minDistExcl_le {n : ℕ} (x : Fin n → Plane) (i : Fin n) {E : Finset (Fin n)}
    {m : Fin n} (hm : m ∉ E) :
    minDistExcl x i E ≤ dist (x i) (x m) := by
  have hne : (Finset.univ \ E).Nonempty := ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩⟩
  unfold minDistExcl
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩))

theorem le_minDistExcl_iff {n : ℕ} (x : Fin n → Plane) (i : Fin n) {E : Finset (Fin n)}
    (hne : (Finset.univ \ E).Nonempty) (r : ℝ) :
    r ≤ minDistExcl x i E ↔ ∀ m, m ∉ E → r ≤ dist (x i) (x m) := by
  unfold minDistExcl
  simp only [hne, ↓reduceDIte, Finset.le_min'_iff]
  constructor
  · intro h m hm
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩))
  · rintro h _ hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact h m (Finset.mem_sdiff.mp hm).2

theorem lt_minDistExcl_iff {n : ℕ} (x : Fin n → Plane) (i : Fin n) {E : Finset (Fin n)}
    (hne : (Finset.univ \ E).Nonempty) (r : ℝ) :
    r < minDistExcl x i E ↔ ∀ m, m ∉ E → r < dist (x i) (x m) := by
  unfold minDistExcl
  simp only [hne, ↓reduceDIte, Finset.lt_min'_iff]
  constructor
  · intro h m hm
    exact h _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩))
  · rintro h _ hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
    exact h m (Finset.mem_sdiff.mp hm).2

theorem minDistExcl_nonneg {n : ℕ} (x : Fin n → Plane) (i : Fin n) (E : Finset (Fin n)) :
    0 ≤ minDistExcl x i E := by
  unfold minDistExcl
  split_ifs with h
  · rw [Finset.le_min'_iff]
    rintro _ hy; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy; exact dist_nonneg
  · exact le_rfl

private theorem continuous_finset_inf'_real {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have hEq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert ht _
      rw [hEq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

theorem continuous_minDistExcl {n : ℕ} (i : Fin n) (E : Finset (Fin n)) :
    Continuous (fun x : Fin n → Plane ↦ minDistExcl x i E) := by
  unfold minDistExcl
  split_ifs with h
  · have hEq : (fun x : Fin n → Plane ↦
        ((Finset.univ \ E).image (fun m ↦ dist (x i) (x m))).min' (h.image _)) =
        fun x ↦ (Finset.univ \ E).inf' h (fun m ↦ dist (x i) (x m)) := by
      ext x
      apply le_antisymm
      · refine Finset.le_inf' h _ fun m hm ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)
      · rw [Finset.le_min'_iff]
        rintro _ hy; obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.inf'_le _ hm
    rw [hEq]
    refine continuous_finset_inf'_real h fun m _ ↦ ?_
    exact (continuous_apply i).dist (continuous_apply m)
  · exact continuous_const

theorem continuous_nn1Dist {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → Plane ↦ nn1Dist x i) :=
  continuous_minDistExcl i {i}

theorem continuous_nn12Sum {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → Plane ↦ nn12Sum x i) := by
  unfold nn12Sum
  split_ifs with h
  · have hEq : (fun x : Fin n → Plane ↦
        (((Finset.univ.erase i).offDiag).image
          (fun p ↦ dist (x i) (x p.1) + dist (x i) (x p.2))).min' (h.image _)) =
        fun x ↦ ((Finset.univ.erase i).offDiag).inf' h
          (fun p ↦ dist (x i) (x p.1) + dist (x i) (x p.2)) := by
      ext x
      apply le_antisymm
      · refine Finset.le_inf' h _ fun p hp ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
      · rw [Finset.le_min'_iff]
        rintro _ hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.inf'_le _ hp
    rw [hEq]
    refine continuous_finset_inf'_real h fun p _ ↦ ?_
    exact ((continuous_apply i).dist (continuous_apply p.1)).add
      ((continuous_apply i).dist (continuous_apply p.2))
  · exact continuous_const

theorem continuous_nn2Dist {n : ℕ} (i : Fin n) :
    Continuous (fun x : Fin n → Plane ↦ nn2Dist x i) :=
  (continuous_nn12Sum i).sub (continuous_nn1Dist i)

theorem nn12Sum_le {n : ℕ} (x : Fin n → Plane) {i a b : Fin n}
    (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b) :
    nn12Sum x i ≤ dist (x i) (x a) + dist (x i) (x b) := by
  have hp : (a, b) ∈ (Finset.univ.erase i).offDiag := by
    simp [Finset.mem_offDiag, ha, hb, hab]
  have hne : ((Finset.univ.erase i).offDiag).Nonempty := ⟨(a, b), hp⟩
  unfold nn12Sum
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)

private theorem nn12Sum_eq_of_two_nearest {n : ℕ} (x : Fin n → Plane) {i a b : Fin n}
    (ha : a ≠ i) (hb : b ≠ i) (hab : a ≠ b)
    (hmin : ∀ m, m ≠ i → m ≠ a → m ≠ b →
      max (dist (x i) (x a)) (dist (x i) (x b)) ≤ dist (x i) (x m)) :
    nn12Sum x i = dist (x i) (x a) + dist (x i) (x b) := by
  apply le_antisymm (nn12Sum_le x ha hb hab)
  have hp : (a, b) ∈ (Finset.univ.erase i).offDiag := by
    simp [Finset.mem_offDiag, ha, hb, hab]
  have hne : ((Finset.univ.erase i).offDiag).Nonempty := ⟨(a, b), hp⟩
  unfold nn12Sum
  simp only [hne, ↓reduceDIte, Finset.le_min'_iff]
  rintro _ hy
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at huv
  rcases huv with ⟨hu, hv, huv_ne⟩
  by_cases hua : u = a
  · subst hua
    by_cases hvb : v = b
    · subst hvb; exact le_rfl
    · have := hmin v hv huv_ne.symm hvb
      linarith [le_max_right (dist (x i) (x u)) (dist (x i) (x b))]
  · by_cases hub : u = b
    · subst hub
      by_cases hva : v = a
      · subst hva; linarith
      · have := hmin v hv hva huv_ne.symm
        linarith [le_max_left (dist (x i) (x a)) (dist (x i) (x u))]
    · have hu_ge := hmin u hu hua hub
      by_cases hva : v = a
      · subst hva; linarith [le_max_right (dist (x i) (x v)) (dist (x i) (x b))]
      · by_cases hvb : v = b
        · subst hvb; linarith [le_max_left (dist (x i) (x a)) (dist (x i) (x v))]
        · have hv_ge := hmin v hv hva hvb
          linarith [le_max_left (dist (x i) (x a)) (dist (x i) (x b)),
            le_max_right (dist (x i) (x a)) (dist (x i) (x b))]

theorem nn1Dist_nonneg {n : ℕ} (x : Fin n → Plane) (i : Fin n) : 0 ≤ nn1Dist x i :=
  minDistExcl_nonneg x i {i}

theorem nn1Dist_le_nn2Dist {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Plane) (i : Fin n) :
    nn1Dist x i ≤ nn2Dist x i := by
  have hcard : 2 ≤ (Finset.univ.erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase i).card)
  have hne : ((Finset.univ.erase i).offDiag).Nonempty := ⟨(a, b), by simp [ha, hb, hab]⟩
  unfold nn2Dist
  have h2 : 2 * nn1Dist x i ≤ nn12Sum x i := by
    unfold nn12Sum
    simp only [hne, ↓reduceDIte, Finset.le_min'_iff]
    rintro _ hy
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at huv
    have h1 : nn1Dist x i ≤ dist (x i) (x u) := minDistExcl_le x i (by simp [huv.1])
    have h2' : nn1Dist x i ≤ dist (x i) (x v) := minDistExcl_le x i (by simp [huv.2.1])
    linarith
  linarith

theorem nn2Dist_nonneg {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Plane) (i : Fin n) :
    0 ≤ nn2Dist x i :=
  le_trans (nn1Dist_nonneg x i) (nn1Dist_le_nn2Dist hn x i)

theorem le_nn2Dist_of_card_le_one {n : ℕ} (hn : 3 ≤ n) (x : Fin n → Plane) (i : Fin n)
    {r : ℝ} (hcard : ((Finset.univ.erase i).filter (fun j ↦ dist (x i) (x j) < r)).card ≤ 1) :
    r ≤ nn2Dist x i := by
  have hne_e : (Finset.univ \ ({i} : Finset (Fin n))).Nonempty := by
    have hlt : 1 < (Finset.univ : Finset (Fin n)).card := by rw [Finset.card_fin]; omega
    obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hlt
    by_cases hai : a = i
    · exact ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, by simp [hai ▸ hab.symm]⟩⟩
    · exact ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, by simp [hai]⟩⟩
  have hne_od : ((Finset.univ.erase i).offDiag).Nonempty := by
    have hc : 1 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hc
    exact ⟨(a, b), by simp [ha, hb, hab]⟩
  unfold nn2Dist
  suffices h : nn1Dist x i + r ≤ nn12Sum x i by linarith
  unfold nn12Sum
  simp only [hne_od, ↓reduceDIte, Finset.le_min'_iff]
  rintro _ hy
  obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hy
  simp only [Finset.mem_offDiag, Finset.mem_erase, Finset.mem_univ, and_true] at huv
  rcases huv with ⟨hu, hv, huv_ne⟩
  have hu1 : nn1Dist x i ≤ dist (x i) (x u) := minDistExcl_le x i (by simp [hu])
  have hv1 : nn1Dist x i ≤ dist (x i) (x v) := minDistExcl_le x i (by simp [hv])
  by_cases hru : dist (x i) (x u) < r
  · by_cases hrv : dist (x i) (x v) < r
    · exfalso
      have hsub : ({u, v} : Finset (Fin n)) ⊆
          (Finset.univ.erase i).filter (fun j ↦ dist (x i) (x j) < r) := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩, hru⟩
        · rw [Finset.mem_singleton.mp hj']
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, hrv⟩
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair huv_ne] at h2
      omega
    · linarith [not_lt.mp hrv]
  · linarith [not_lt.mp hru]

theorem tripleBonus_nonneg {n : ℕ} (x : Fin n → Plane) (i j k : Fin n) :
    0 ≤ tripleBonus x i j k := by
  unfold tripleBonus
  split_ifs with h
  · linarith [h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2]
  · exact le_rfl

theorem pointBonus_nonneg {n : ℕ} (x : Fin n → Plane) (i : Fin n) :
    0 ≤ pointBonus x i :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ tripleBonus_nonneg x i _ _

theorem measurable_tripleBonus {n : ℕ} (i j k : Fin n) :
    Measurable (fun x : Fin n → Plane ↦ tripleBonus x i j k) := by
  unfold tripleBonus
  have hm1 : Measurable (fun x : Fin n → Plane ↦ dist (x i) (x j)) :=
    ((continuous_apply i).dist (continuous_apply j)).measurable
  have hm2 : Measurable (fun x : Fin n → Plane ↦ dist (x i) (x k)) :=
    ((continuous_apply i).dist (continuous_apply k)).measurable
  have hm12 : Measurable (fun x : Fin n → Plane ↦ dist (x j) (x k)) :=
    ((continuous_apply j).dist (continuous_apply k)).measurable
  have hm3 : Measurable (fun x : Fin n → Plane ↦ minDistExcl x i {i, j, k}) :=
    (continuous_minDistExcl i {i, j, k}).measurable
  have hs : MeasurableSet { x : Fin n → Plane |
      i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      dist (x i) (x j) < dist (x i) (x k) ∧
      dist (x i) (x k) < dist (x j) (x k) ∧
      dist (x i) (x k) + dist (x j) (x k) < minDistExcl x i {i, j, k} } := by
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter ((measurableSet_lt hm1 hm2).inter
      ((measurableSet_lt hm2 hm12).inter (measurableSet_lt (hm2.add hm12) hm3)))))
  refine Measurable.ite hs ?_ measurable_const
  exact (hm3.sub ((hm1.add hm2).div_const 2)).sub hm12

theorem measurable_pointBonus {n : ℕ} (i : Fin n) :
    Measurable (fun x : Fin n → Plane ↦ pointBonus x i) := by
  unfold pointBonus
  exact Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun k _ ↦
    measurable_tripleBonus i j k

/-- Condition defining an isolated 3-cluster rooted at `i` with ordered pair `(j, k)`. -/
private def IsGoodTriple {n : ℕ} (x : Fin n → Plane) (i j k : Fin n) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  dist (x i) (x j) < dist (x i) (x k) ∧
  dist (x i) (x k) < dist (x j) (x k) ∧
  dist (x i) (x k) + dist (x j) (x k) < minDistExcl x i {i, j, k}

private theorem isGoodTriple_outside_dist {n : ℕ} {x : Fin n → Plane} {i j k m : Fin n}
    (hg : IsGoodTriple x i j k) (hm : m ∉ ({i, j, k} : Finset (Fin n))) :
    dist (x i) (x k) + dist (x j) (x k) < dist (x i) (x m) ∧
    dist (x j) (x k) < dist (x j) (x m) ∧
    dist (x j) (x k) < dist (x k) (x m) := by
  have hm3 : minDistExcl x i {i, j, k} ≤ dist (x i) (x m) := minDistExcl_le x i hm
  have h1 := hg.2.2.2.1
  have h2 := hg.2.2.2.2.1
  have h3 := hg.2.2.2.2.2
  have htri_j : dist (x i) (x m) ≤ dist (x i) (x j) + dist (x j) (x m) := dist_triangle _ _ _
  have htri_k : dist (x i) (x m) ≤ dist (x i) (x k) + dist (x k) (x m) := dist_triangle _ _ _
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem isGoodTriple_unique_jk {n : ℕ} {x : Fin n → Plane} {i j₁ k₁ j₂ k₂ : Fin n}
    (h1 : IsGoodTriple x i j₁ k₁) (h2 : IsGoodTriple x i j₂ k₂) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hmem1 : ∀ m, m ∈ ({j₂, k₂} : Finset (Fin n)) → m ∈ ({i, j₁, k₁} : Finset (Fin n)) := by
    intro m hm
    by_contra hnot
    have hgt := (isGoodTriple_outside_dist h1 hnot).1
    have hle : dist (x i) (x m) ≤ dist (x i) (x k₂) := by
      rcases Finset.mem_insert.mp hm with rfl | hm'
      · exact le_of_lt h2.2.2.2.1
      · rw [Finset.mem_singleton.mp hm']
    have hlt2 : dist (x i) (x k₁) < dist (x i) (x m) := by
      have hd := dist_nonneg (x := x j₁) (y := x k₁); linarith
    have hnot2 : j₁ ∈ ({i, j₂, k₂} : Finset (Fin n)) ∧ k₁ ∈ ({i, j₂, k₂} : Finset (Fin n)) := by
      constructor <;> by_contra hnot'
      · have := (isGoodTriple_outside_dist h2 hnot').1
        linarith [h1.2.2.2.1, dist_nonneg (x := x j₂) (y := x k₂)]
      · have := (isGoodTriple_outside_dist h2 hnot').1
        linarith [dist_nonneg (x := x j₂) (y := x k₂)]
    have : j₁ = j₂ ∨ j₁ = k₂ := by
      have := hnot2.1; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact (h1.1 h.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    have : k₁ = j₂ ∨ k₁ = k₂ := by
      have := hnot2.2; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h | h
      · exact (h1.2.1 h.symm).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · rcases ‹j₁ = m ∨ j₁ = k₂› with rfl | hjk
      · exact hnot (by simp)
      · rcases ‹k₁ = m ∨ k₁ = k₂› with rfl | hkk
        · exact hnot (by simp)
        · exact h1.2.2.1 (hjk.trans hkk.symm)
    · rw [Finset.mem_singleton.mp hm'] at hnot
      rcases ‹j₁ = j₂ ∨ j₁ = k₂› with hjj | rfl
      · rcases ‹k₁ = j₂ ∨ k₁ = k₂› with hkj | rfl
        · exact h1.2.2.1 (hjj.trans hkj.symm)
        · exact hnot (by simp)
      · exact hnot (by simp)
  have hj2 : j₂ = j₁ ∨ j₂ = k₁ := by
    have := hmem1 j₂ (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact (h2.1 h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  have hk2 : k₂ = j₁ ∨ k₂ = k₁ := by
    have := hmem1 k₂ (by simp); simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact (h2.2.1 h.symm).elim
    · exact Or.inl h
    · exact Or.inr h
  rcases hj2 with rfl | rfl <;> rcases hk2 with rfl | rfl
  · exact (h2.2.2.1 rfl).elim
  · exact ⟨rfl, rfl⟩
  · linarith [h1.2.2.2.1, h2.2.2.2.1]
  · exact (h2.2.2.1 rfl).elim

private theorem isGoodTriple_nn12Sum {n : ℕ} {x : Fin n → Plane} {i j k : Fin n}
    (hg : IsGoodTriple x i j k) :
    nn12Sum x i = dist (x i) (x j) + dist (x i) (x k) ∧
    nn12Sum x j = dist (x j) (x i) + dist (x j) (x k) ∧
    nn12Sum x k = dist (x k) (x i) + dist (x k) (x j) := by
  have hij := hg.1; have hik := hg.2.1; have hjk := hg.2.2.1
  have h1 := hg.2.2.2.1; have h2 := hg.2.2.2.2.1
  refine ⟨nn12Sum_eq_of_two_nearest x hij.symm hik.symm hjk fun m hmi hmj hmk ↦ ?_,
    nn12Sum_eq_of_two_nearest x hij hjk.symm hik fun m hmj hmi hmk ↦ ?_,
    nn12Sum_eq_of_two_nearest x hik hjk hij fun m hmk hmi hmj ↦ ?_⟩
  · have hm : m ∉ ({i, j, k} : Finset (Fin n)) := by simp [hmi, hmj, hmk]
    have hgt := (isGoodTriple_outside_dist hg hm).1
    rw [max_eq_right (le_of_lt h1)]
    linarith [dist_nonneg (x := x j) (y := x k)]
  · have hm : m ∉ ({i, j, k} : Finset (Fin n)) := by simp [hmi, hmj, hmk]
    have hgt := (isGoodTriple_outside_dist hg hm).2.1
    rw [dist_comm (x j) (x i), max_eq_right (le_of_lt (lt_trans h1 h2))]
    exact le_of_lt hgt
  · have hm : m ∉ ({i, j, k} : Finset (Fin n)) := by simp [hmi, hmj, hmk]
    have hgt := (isGoodTriple_outside_dist hg hm).2.2
    rw [dist_comm (x k) (x i), dist_comm (x k) (x j), max_eq_right (le_of_lt h2)]
    exact le_of_lt hgt

private theorem isGoodTriple_disjoint {n : ℕ} {x : Fin n → Plane}
    {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n} (h1 : IsGoodTriple x i₁ j₁ k₁) (h2 : IsGoodTriple x i₂ j₂ k₂)
    (hne : i₁ ≠ i₂) :
    Disjoint ({i₁, j₁, k₁} : Finset (Fin n)) ({i₂, j₂, k₂} : Finset (Fin n)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  -- Show any element `q ∈ {i₁, j₁, k₁}` satisfies `q ∈ {i₂, j₂, k₂}`, and conversely.
  have hsub : ∀ {a b c a' b' c' : Fin n},
      IsGoodTriple x a b c → IsGoodTriple x a' b' c' →
      p ∈ ({a, b, c} : Finset (Fin n)) → p ∈ ({a', b', c'} : Finset (Fin n)) →
      ({a, b, c} : Finset (Fin n)) = {a', b', c'} := by
    intro a b c a' b' c' ha ha' hpa hpa'
    have hmax_lt : ∀ {u v w : Fin n}, IsGoodTriple x u v w → p ∈ ({u, v, w} : Finset (Fin n)) →
        ∀ q ∈ ({u, v, w} : Finset (Fin n)), ∀ m ∉ ({u, v, w} : Finset (Fin n)),
          dist (x p) (x q) < dist (x p) (x m) := by
      intro u v w hu hpu q hqu m hmu
      have hout := isGoodTriple_outside_dist hu hmu
      have hu1 := hu.2.2.2.1; have hu2 := hu.2.2.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpu hqu
      rcases hpu with hp' | hp' | hp' <;> rcases hqu with hq' | hq' | hq' <;> rw [hp', hq']
      · rw [dist_self]; linarith [hout.1, dist_nonneg (x := x u) (y := x w),
          dist_nonneg (x := x v) (y := x w)]
      · linarith [hout.1, hu1, dist_nonneg (x := x v) (y := x w)]
      · linarith [hout.1, dist_nonneg (x := x v) (y := x w)]
      · rw [dist_comm]; linarith [hout.2.1, hu1, hu2]
      · rw [dist_self]; linarith [hout.2.1, dist_nonneg (x := x v) (y := x w)]
      · exact hout.2.1
      · rw [dist_comm]; linarith [hout.2.2, hu2]
      · rw [dist_comm]; exact hout.2.2
      · rw [dist_self]; linarith [hout.2.2, dist_nonneg (x := x v) (y := x w)]
    ext q
    constructor
    · intro hq
      by_contra hnot
      -- `q ∉ {a', b', c'}` so `dist (x p) (x r) < dist (x p) (x q)` for all `r ∈ {a', b', c'}`.
      -- Hence every `r ∈ {a', b', c'}` must lie in `{a, b, c}` (otherwise `dist p q < dist p r`).
      have hall : ({a', b', c'} : Finset (Fin n)) ⊆ {a, b, c} := by
        intro r hr
        by_contra hrnot
        have hlt1 := hmax_lt ha hpa q hq r hrnot
        have hlt2 := hmax_lt ha' hpa' r hr q hnot
        linarith
      have hcard1 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha.2.2.1]
        simp [ha.1, ha.2.1]
      have hcard2 : ({a', b', c'} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha'.2.2.1]
        simp [ha'.1, ha'.2.1]
      have heq := Finset.eq_of_subset_of_card_le hall (by omega)
      exact hnot (heq ▸ hq)
    · intro hq
      by_contra hnot
      have hall : ({a, b, c} : Finset (Fin n)) ⊆ {a', b', c'} := by
        intro r hr
        by_contra hrnot
        have hlt1 := hmax_lt ha' hpa' q hq r hrnot
        have hlt2 := hmax_lt ha hpa r hr q hnot
        linarith
      have hcard1 : ({a, b, c} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha.2.2.1]
        simp [ha.1, ha.2.1]
      have hcard2 : ({a', b', c'} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair ha'.2.2.1]
        simp [ha'.1, ha'.2.1]
      have heq := Finset.eq_of_subset_of_card_le hall (by omega)
      exact hnot (heq ▸ hq)
  have heq : ({i₁, j₁, k₁} : Finset (Fin n)) = {i₂, j₂, k₂} := hsub h1 h2 hp1 hp2
  have hmem : i₂ ∈ ({i₁, j₁, k₁} : Finset (Fin n)) := by rw [heq]; simp
  have hnn1 := isGoodTriple_nn12Sum h1
  have hnn2 := isGoodTriple_nn12Sum h2
  have hmin1 : ∀ q ∈ ({i₁, j₁, k₁} : Finset (Fin n)), q ≠ i₁ → nn12Sum x i₁ < nn12Sum x q := by
    intro q hq hqi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq' | hq' | hq' <;> rw [hq'] at hqi ⊢
    · exact (hqi rfl).elim
    · rw [hnn1.1, hnn1.2.1, dist_comm (x j₁) (x i₁)]; linarith [h1.2.2.2.2.1]
    · rw [hnn1.1, hnn1.2.2, dist_comm (x k₁) (x i₁), dist_comm (x k₁) (x j₁)]
      linarith [h1.2.2.2.1, h1.2.2.2.2.1]
  have hmin2 : ∀ q ∈ ({i₂, j₂, k₂} : Finset (Fin n)), q ≠ i₂ → nn12Sum x i₂ < nn12Sum x q := by
    intro q hq hqi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with hq' | hq' | hq' <;> rw [hq'] at hqi ⊢
    · exact (hqi rfl).elim
    · rw [hnn2.1, hnn2.2.1, dist_comm (x j₂) (x i₂)]; linarith [h2.2.2.2.2.1]
    · rw [hnn2.1, hnn2.2.2, dist_comm (x k₂) (x i₂), dist_comm (x k₂) (x j₂)]
      linarith [h2.2.2.2.1, h2.2.2.2.2.1]
  have hlt1 := hmin1 i₂ hmem hne.symm
  have hlt2 := hmin2 i₁ (by rw [← heq]; simp) hne
  linarith

/-- Cyclic shift `k ↦ (k + 1) mod n` on `Fin n` for `n ≥ 1`. -/
private def finCycleStep (n : ℕ) (hn : 0 < n) : Equiv.Perm (Fin n) where
  toFun k := ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    ext
    dsimp only
    by_cases h : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt h, show k.val + 1 + n - 1 = k.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    · have hk : k.val + 1 = n := by omega
      rw [hk, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
  right_inv k := by
    ext
    dsimp only
    by_cases h : k.val = 0
    · rw [h, zero_add]
      have hlt : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt, show n - 1 + 1 = n by omega, Nat.mod_self]
    · have hlt : k.val - 1 < n := by omega
      rw [show k.val + n - 1 = (k.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hlt, show k.val - 1 + 1 = k.val by omega,
        Nat.mod_eq_of_lt k.isLt]

private theorem cycleCost_map_finRange {n : ℕ} (hn : 2 ≤ n) (f : Fin n → Plane) :
    cycleCost ((List.finRange n).map f) =
      ∑ k : Fin n, dist (f k) (f (finCycleStep n (by omega) k)) := by
  have hstep : ∀ (m : ℕ) (hm : m < n),
      pathCost (((List.finRange n).drop m).map f ++ [f ⟨0, by omega⟩]) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val),
          dist (f k) (f (finCycleStep n (by omega) k)) := by
    intro m hm
    -- Downward induction on `n - 1 - m`.
    induction hd : n - 1 - m generalizing m with
    | zero =>
      have hm_eq : m = n - 1 := by omega
      have hdrop : (List.finRange n).drop m = [⟨m, hm⟩] := by
        apply List.ext_getElem
        · simp [hm_eq]; omega
        · intro idx h1 h2
          simp only [List.length_singleton] at h2
          have hidx : idx = 0 := by omega
          subst hidx
          simp
      rw [hdrop]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val) = {⟨m, hm⟩} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_singleton]
      simp only [List.map_singleton, List.singleton_append, pathCost_cons_cons, pathCost_singleton,
        add_zero]
      congr 2
      ext
      simp only [finCycleStep, Equiv.coe_fn_mk, hm_eq]
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    | succ d ih =>
      have hm1 : m + 1 < n := by omega
      have hdrop : (List.finRange n).drop m = ⟨m, hm⟩ :: (List.finRange n).drop (m + 1) := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          cases idx with
          | zero => simp
          | succ j => simp; omega
      have hdrop1_ne : (List.finRange n).drop (m + 1) ≠ [] := by
        simp; omega
      have hhead : ((List.finRange n).drop (m + 1)).head hdrop1_ne = ⟨m + 1, hm1⟩ := by
        rw [List.head_eq_getElem_zero]
        simp
      obtain ⟨b, bs, hbs⟩ := List.exists_cons_of_ne_nil hdrop1_ne
      have hb : b = ⟨m + 1, hm1⟩ := by
        rw [← hhead]; simp [hbs]
      subst hb
      rw [hdrop, List.map_cons, List.cons_append]
      conv_lhs => rw [hbs]
      rw [List.map_cons, List.cons_append, pathCost_cons_cons]
      have htail : pathCost (f ⟨m + 1, hm1⟩ :: (bs.map f ++ [f ⟨0, by omega⟩])) =
          pathCost (((List.finRange n).drop (m + 1)).map f ++ [f ⟨0, by omega⟩]) := by
        rw [hbs]; simp
      rw [htail, ih (m + 1) hm1 (by omega)]
      have hfilt : Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val) =
          insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin n ↦ m + 1 ≤ k.val)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n ↦ m + 1 ≤ k.val) := by
        simp
      rw [hfilt, Finset.sum_insert hnot]
      congr 2
      ext; simp [finCycleStep, Nat.mod_eq_of_lt hm1]
  have h0 := hstep 0 (by omega)
  have hfilt0 : Finset.univ.filter (fun k : Fin n ↦ 0 ≤ k.val) = Finset.univ := by
    ext k; simp
  rw [List.drop_zero, hfilt0] at h0
  rw [← h0]
  have hlen : 2 ≤ ((List.finRange n).map f).length := by simp; omega
  obtain ⟨a, b, rest, hab⟩ : ∃ a b rest, (List.finRange n).map f = a :: b :: rest := by
    cases h : (List.finRange n).map f with
    | nil => simp [h] at hlen
    | cons a l =>
      cases l with
      | nil => simp [h] at hlen
      | cons b rest => exact ⟨a, b, rest, rfl⟩
  have ha : a = f ⟨0, by omega⟩ := by
    have hget : ((List.finRange n).map f)[0]'(by omega) = f ⟨0, by omega⟩ := by simp
    rw [← hget]; simp [hab]
  rw [hab, cycleCost_cons_cons, ha]

private theorem exists_cycle_perm_of_injective {n : ℕ} (hn : 2 ≤ n) {x : Fin n → Plane}
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n),
      (∀ i, σ i ≠ i) ∧
      (∀ i, 3 ≤ n → σ (σ i) ≠ i) ∧
      (∀ A : Finset (Fin n), A.Nonempty → A ≠ Finset.univ → ∃ a ∈ A, σ a ∉ A) ∧
      ∑ i : Fin n, dist (x i) (x (σ i)) = tspCostFin n x := by
  obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour (Finset.univ.image x)
  have ht' := isTSPTour_iff.mp ht
  have hlen : t.length = n := by
    have h1 := List.toFinset_card_of_nodup ht'.1
    have h2 : t.toFinset = Finset.univ.image x := by
      ext p; simp [ht'.2]
    rw [h2, Finset.card_image_of_injective _ hx, Finset.card_fin] at h1
    exact h1.symm
  have hget_ex : ∀ k : Fin n, ∃ i : Fin n, x i = t[k.val]'(by omega) := fun k ↦ by
    have hmem : t[k.val]'(by omega) ∈ Finset.univ.image x :=
      (ht'.2 _).1 (List.getElem_mem (by omega))
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, hi⟩
  let g : Fin n → Fin n := fun k ↦ (hget_ex k).choose
  have hg_spec : ∀ k : Fin n, x (g k) = t[k.val]'(by omega) := fun k ↦ (hget_ex k).choose_spec
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h1 : t[k₁.val]'(by omega) = t[k₂.val]'(by omega) := by rw [← hg_spec k₁, ← hg_spec k₂, h]
    exact Fin.ext ((List.Nodup.getElem_inj_iff ht'.1).mp h1)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hmap : (List.finRange n).map (fun k ↦ x (π k)) = t := by
    apply List.ext_getElem
    · simp [hlen]
    · intro idx h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      exact hg_spec ⟨idx, by omega⟩
  let step := finCycleStep n (by omega)
  let σ : Equiv.Perm (Fin n) := π.symm.trans (step.trans π)
  have hstep_ne : ∀ k : Fin n, step k ≠ k := fun k h ↦ by
    have hv : (k.val + 1) % n = k.val := congrArg Fin.val h
    by_cases hlt : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hk : k.val + 1 = n := by omega
      rw [hk, Nat.mod_self] at hv; omega
  have hstep2_ne : ∀ k : Fin n, 3 ≤ n → step (step k) ≠ k := fun k hn3 h ↦ by
    have hv : ((k.val + 1) % n + 1) % n = k.val := congrArg Fin.val h
    have hmod : ((k.val + 1) % n + 1) % n = (k.val + 2) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod] at hv
    by_cases hlt : k.val + 2 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hsub : (k.val + 2) % n = k.val + 2 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hv; omega
  refine ⟨σ, ?_, ?_, ?_, ?_⟩
  · intro i h
    have := hstep_ne (π.symm i)
    apply this
    exact π.injective (by simpa [σ] using h)
  · intro i hn3 h
    have := hstep2_ne (π.symm i) hn3
    apply this
    exact π.injective (by simpa [σ] using h)
  · intro A hAne hAuniv
    by_contra hclosed
    push Not at hclosed
    obtain ⟨a₀, ha₀⟩ := hAne
    let B : Finset (Fin n) := A.image π.symm
    have hBclosed : ∀ b ∈ B, step b ∈ B := fun b hb ↦ by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_image.mpr ⟨σ a, hclosed a ha, by simp [σ]⟩
    have hpow : ∀ m : ℕ, (step ^ m) (π.symm a₀) ∈ B := by
      intro m
      induction m with
      | zero => exact Finset.mem_image_of_mem _ ha₀
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact hBclosed _ ih
    have hpow_val : ∀ (m : ℕ) (k : Fin n), ((step ^ m) k).val = (k.val + m) % n := by
      intro m k
      induction m with
      | zero => simp [Nat.mod_eq_of_lt k.isLt]
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        change (((step ^ m) k).val + 1) % n = (k.val + (m + 1)) % n
        rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    apply hAuniv
    ext a
    simp only [Finset.mem_univ, iff_true]
    set k₀ := π.symm a₀
    set k := π.symm a
    set m := (k.val + n - k₀.val) % n
    have hreach : (step ^ m) k₀ = k := by
      ext
      rw [hpow_val]
      have h1 : (k₀.val + (k.val + n - k₀.val) % n) % n =
          (k₀.val + (k.val + n - k₀.val)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, show k₀.val + (k.val + n - k₀.val) = k.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    have hkB : k ∈ B := hreach ▸ hpow m
    obtain ⟨a', ha', hEq⟩ := Finset.mem_image.mp hkB
    exact (π.symm.injective hEq) ▸ ha'
  · rw [tspCostFin_eq, ← hct, ← hmap, cycleCost_map_finRange hn (fun k ↦ x (π k))]
    refine Fintype.sum_equiv π.symm _ _ fun i ↦ ?_
    simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply, step]

/-- Deterministic tour lower bound: for any `n ≥ 4` and injective `x : Fin n → Plane`,
`(1/2) ∑ nn12Sum x i + ∑ pointBonus x i ≤ tspCostFin n x`. -/
theorem nn12_add_bonus_le_tspCostFin {n : ℕ} (hn : 4 ≤ n) {x : Fin n → Plane}
    (hx : Function.Injective x) :
    (1 / 2 : ℝ) * ∑ i : Fin n, nn12Sum x i + ∑ i : Fin n, pointBonus x i ≤ tspCostFin n x := by
  let _instDec : DecidablePred (fun i ↦ ∃ j k, IsGoodTriple x i j k) := Classical.decPred _
  obtain ⟨σ, hσ_ne, hσ2_ne, hσ_conn, hσ_cost⟩ := exists_cycle_perm_of_injective (by omega) hx
  let ex : Fin n → ℝ := fun i ↦
    dist (x i) (x (σ i)) + dist (x i) (x (σ.symm i)) - nn12Sum x i
  have hex_nn : ∀ i : Fin n, 0 ≤ ex i := fun i ↦ by
    have hne1 : σ i ≠ i := hσ_ne i
    have hne2 : σ.symm i ≠ i := fun h ↦ hσ_ne i (by simpa using congrArg σ h.symm)
    have hne12 : σ i ≠ σ.symm i := fun h ↦ hσ2_ne (σ.symm i) (by omega) (by simpa using h)
    have hle := nn12Sum_le x hne1 hne2 hne12
    dsimp only [ex]; linarith
  have hsum_ex : ∑ i : Fin n, ex i = 2 * tspCostFin n x - ∑ i : Fin n, nn12Sum x i := by
    have hsum_symm : ∑ i : Fin n, dist (x i) (x (σ.symm i)) = tspCostFin n x := by
      rw [← hσ_cost]
      refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
      simp [dist_comm]
    dsimp only [ex]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hσ_cost, hsum_symm]
    ring
  let G : Finset (Fin n) := Finset.univ.filter (fun i ↦ ∃ j k, IsGoodTriple x i j k)
  have hpoint_eq : ∀ i : Fin n, i ∉ G → pointBonus x i = 0 := fun i hi ↦ by
    have hnone : ∀ j k, ¬ IsGoodTriple x i j k := by
      intro j k h; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, k, h⟩⟩)
    unfold pointBonus
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    unfold tripleBonus; split_ifs with h
    · exact (hnone j k h).elim
    · rfl
  let T : Fin n → Finset (Fin n) := fun i ↦
    if h : ∃ j k, IsGoodTriple x i j k then {i, h.choose, h.choose_spec.choose} else ∅
  have hT_disj : Set.PairwiseDisjoint (G : Set (Fin n)) T := by
    intro i₁ hi₁ i₂ hi₂ hne
    have h1 : ∃ j k, IsGoodTriple x i₁ j k := (Finset.mem_filter.mp hi₁).2
    have h2 : ∃ j k, IsGoodTriple x i₂ j k := (Finset.mem_filter.mp hi₂).2
    dsimp only [Function.onFun, T]
    split_ifs
    exact isGoodTriple_disjoint h1.choose_spec.choose_spec h2.choose_spec.choose_spec hne
  have hT_bound : ∀ i ∈ G, 2 * pointBonus x i ≤ ∑ p ∈ T i, ex p := by
    intro i hi
    have hex_i : ∃ j k, IsGoodTriple x i j k := (Finset.mem_filter.mp hi).2
    obtain ⟨j, k, hg⟩ := hex_i
    have hTi : T i = {i, j, k} := by
      dsimp only [T]
      split_ifs with h'
      · have huniq := isGoodTriple_unique_jk h'.choose_spec.choose_spec hg
        have h2 := huniq.2
        have h1 := huniq.1
        rw [h2, h1]
      · exact (h' ⟨j, k, hg⟩).elim
    have hpb : pointBonus x i = minDistExcl x i {i, j, k} -
        (dist (x i) (x j) + dist (x i) (x k)) / 2 - dist (x j) (x k) := by
      unfold pointBonus
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · unfold tripleBonus
          split_ifs with h
          · rfl
          · exact (h hg).elim
        · intro k' _ hk'
          unfold tripleBonus; split_ifs with h
          · exact (hk' (isGoodTriple_unique_jk h hg).2).elim
          · rfl
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        unfold tripleBonus; split_ifs with h
        · exact (hj' (isGoodTriple_unique_jk h hg).1).elim
        · rfl
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    have hA_ne : ({i, j, k} : Finset (Fin n)).Nonempty := ⟨i, by simp⟩
    have hA_card : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hg.2.2.1]; simp [hg.1, hg.2.1]
    have hA_ne_univ : ({i, j, k} : Finset (Fin n)) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h; rw [hA_card, Finset.card_fin] at hc; omega
    -- At least two distinct vertices of `{i, j, k}` have a tour neighbor outside `{i, j, k}`.
    have htwo_out : ∃ p₁ ∈ ({i, j, k} : Finset (Fin n)), ∃ p₂ ∈ ({i, j, k} : Finset (Fin n)),
        p₁ ≠ p₂ ∧
        (σ p₁ ∉ ({i, j, k} : Finset (Fin n)) ∨ σ.symm p₁ ∉ ({i, j, k} : Finset (Fin n))) ∧
        (σ p₂ ∉ ({i, j, k} : Finset (Fin n)) ∨ σ.symm p₂ ∉ ({i, j, k} : Finset (Fin n))) := by
      obtain ⟨p₁, hp₁, hp₁_out⟩ := hσ_conn {i, j, k} hA_ne hA_ne_univ
      by_contra hnone
      push Not at hnone
      have hall_in : ∀ q ∈ ({i, j, k} : Finset (Fin n)), q ≠ p₁ →
          σ q ∈ ({i, j, k} : Finset (Fin n)) ∧ σ.symm q ∈ ({i, j, k} : Finset (Fin n)) := by
        intro q hq hqp
        exact hnone p₁ hp₁ q hq hqp.symm (Or.inl hp₁_out)
      have hcard_er : (({i, j, k} : Finset (Fin n)).erase p₁).card = 2 := by
        rw [Finset.card_erase_of_mem hp₁, hA_card]
      obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard_er
      have hu_mem : u ∈ ({i, j, k} : Finset (Fin n)) ∧ u ≠ p₁ := by
        have : u ∈ ({i, j, k} : Finset (Fin n)).erase p₁ := by rw [huv_eq]; simp
        exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
      have hv_mem : v ∈ ({i, j, k} : Finset (Fin n)) ∧ v ≠ p₁ := by
        have : v ∈ ({i, j, k} : Finset (Fin n)).erase p₁ := by rw [huv_eq]; simp
        exact ⟨Finset.mem_of_mem_erase this, Finset.ne_of_mem_erase this⟩
      have hp1_adj : ∀ q ∈ ({i, j, k} : Finset (Fin n)), q ≠ p₁ →
          q = σ p₁ ∨ q = σ.symm p₁ := by
        intro q hq hqp
        have ⟨hsq, hsiq⟩ := hall_in q hq hqp
        have hpair_sub : ({σ q, σ.symm q} : Finset (Fin n)) ⊆
            ({i, j, k} : Finset (Fin n)).erase q := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Finset.mem_erase.mpr ⟨hσ_ne q, hsq⟩
          · rw [Finset.mem_singleton.mp hw']
            exact Finset.mem_erase.mpr ⟨fun h ↦ hσ_ne q (by simpa using congrArg σ h.symm), hsiq⟩
        have hpair_card : ({σ q, σ.symm q} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (fun h ↦ hσ2_ne (σ.symm q) (by omega) (by simpa using h))
        have her_card : (({i, j, k} : Finset (Fin n)).erase q).card = 2 := by
          rw [Finset.card_erase_of_mem hq, hA_card]
        have hpair_eq := Finset.eq_of_subset_of_card_le hpair_sub (by omega)
        have hp1_in : p₁ ∈ ({σ q, σ.symm q} : Finset (Fin n)) := by
          rw [hpair_eq]; exact Finset.mem_erase.mpr ⟨hqp.symm, hp₁⟩
        rcases Finset.mem_insert.mp hp1_in with h1 | h2
        · exact Or.inr (by rw [h1]; simp)
        · rw [Finset.mem_singleton.mp h2]; exact Or.inl (by simp)
      have hu_adj := hp1_adj u hu_mem.1 hu_mem.2
      have hv_adj := hp1_adj v hv_mem.1 hv_mem.2
      -- Both `u` and `v` are in `{σ p₁, σ.symm p₁}`, so `σ p₁ ∈ {u, v} ⊆ {i, j, k}`!
      rcases hu_adj with h1 | h1 <;> rcases hv_adj with h2 | h2
      · exact huv (h1.trans h2.symm)
      · exact hp₁_out (h1 ▸ hu_mem.1)
      · exact hp₁_out (h2 ▸ hv_mem.1)
      · exact huv (h1.trans h2.symm)
    -- Lower bound `ex p` whenever `p ∈ {i, j, k}` has a neighbor outside `{i, j, k}`.
    have hnn := isGoodTriple_nn12Sum hg
    have h1 := hg.2.2.2.1; have h2 := hg.2.2.2.2.1
    set r₃ := minDistExcl x i {i, j, k}
    have hex_out : ∀ p ∈ ({i, j, k} : Finset (Fin n)),
        (σ p ∉ ({i, j, k} : Finset (Fin n)) ∨ σ.symm p ∉ ({i, j, k} : Finset (Fin n))) →
        (p = i → r₃ - dist (x i) (x k) ≤ ex p) ∧
        (p = j → r₃ - dist (x i) (x j) - dist (x j) (x k) ≤ ex p) ∧
        (p = k → r₃ - dist (x i) (x k) - dist (x j) (x k) ≤ ex p) := by
      intro p hp hout
      -- Pick `w_out ∉ {i, j, k}` and `w_other ≠ p` splitting `ex p`.
      have hex_decomp : ∃ w_out w_other : Fin n,
          w_out ∉ ({i, j, k} : Finset (Fin n)) ∧ w_other ≠ p ∧
          ex p = dist (x p) (x w_out) + dist (x p) (x w_other) - nn12Sum x p := by
        rcases hout with h | h
        · exact ⟨σ p, σ.symm p, h, fun h0 ↦ hσ_ne p (by simpa using congrArg σ h0.symm), rfl⟩
        · exact ⟨σ.symm p, σ p, h, hσ_ne p, by dsimp only [ex]; ring⟩
      obtain ⟨w_out, w_other, hw_out, hw_other, hex_eq⟩ := hex_decomp
      have hwo_r3 : r₃ ≤ dist (x i) (x w_out) := minDistExcl_le x i hw_out
      have hother_ge : ∀ {a b : Fin n},
          dist (x p) (x a) ≤ dist (x p) (x b) →
          (∀ m ∉ ({i, j, k} : Finset (Fin n)), dist (x p) (x b) < dist (x p) (x m)) →
          ({i, j, k} : Finset (Fin n)) = {p, a, b} →
          dist (x p) (x a) ≤ dist (x p) (x w_other) := by
        intro a b hab hm_gt hset
        by_cases hwm : w_other ∈ ({i, j, k} : Finset (Fin n))
        · rw [hset] at hwm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hwm
          rcases hwm with rfl | rfl | rfl
          · exact (hw_other rfl).elim
          · exact le_rfl
          · exact hab
        · exact le_trans hab (le_of_lt (hm_gt w_other hwm))
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        have hoth := hother_ge (a := j) (b := k) (le_of_lt h1)
          (fun m hm ↦ by
            have hd := dist_nonneg (x := x j) (y := x k)
            linarith [(isGoodTriple_outside_dist hg hm).1]) rfl
        rw [hex_eq, hnn.1]; linarith
      · rintro rfl
        have hoth := hother_ge (a := i) (b := k) (by rw [dist_comm (x p) (x i)]; linarith)
          (fun m hm ↦ (isGoodTriple_outside_dist hg hm).2.1) (Finset.insert_comm i p {k})
        have htri : dist (x i) (x w_out) ≤ dist (x i) (x p) + dist (x p) (x w_out) :=
          dist_triangle _ _ _
        rw [hex_eq, hnn.2.1]; linarith
      · rintro rfl
        have hoth := hother_ge (a := i) (b := j)
          (by rw [dist_comm (x p) (x i), dist_comm (x p) (x j)]; exact le_of_lt h2)
          (fun m hm ↦ by rw [dist_comm (x p) (x j)]; exact (isGoodTriple_outside_dist hg hm).2.2)
          (by rw [Finset.pair_comm j p, Finset.insert_comm i p])
        have htri : dist (x i) (x w_out) ≤ dist (x i) (x p) + dist (x p) (x w_out) :=
          dist_triangle _ _ _
        rw [hex_eq, hnn.2.2, dist_comm (x p) (x j)]; linarith
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12, hout1, hout2⟩ := htwo_out
    have hsum_3 : ∑ p ∈ T i, ex p = ex i + ex j + ex k := by
      rw [hTi, Finset.sum_insert (by simp [hg.1, hg.2.1]), Finset.sum_pair hg.2.2.1]; ring
    rw [hsum_3, hpb]
    have hb1 := hex_out p₁ hp₁ hout1
    have hb2 := hex_out p₂ hp₂ hout2
    have hd_ij : 0 ≤ dist (x i) (x j) := dist_nonneg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with rfl | rfl | rfl <;> rcases hp₂ with rfl | rfl | rfl
    · exact (hp12 rfl).elim
    · linarith [hb1.1 rfl, hb2.2.1 rfl, hex_nn k, h1, h2, hd_ij]
    · linarith [hb1.1 rfl, hb2.2.2 rfl, hex_nn j, h1, h2, hd_ij]
    · linarith [hb1.2.1 rfl, hb2.1 rfl, hex_nn k, h1, h2, hd_ij]
    · exact (hp12 rfl).elim
    · linarith [hb1.2.1 rfl, hb2.2.2 rfl, hex_nn i, h1, h2, hd_ij]
    · linarith [hb1.2.2 rfl, hb2.1 rfl, hex_nn j, h1, h2, hd_ij]
    · linarith [hb1.2.2 rfl, hb2.2.1 rfl, hex_nn i, h1, h2, hd_ij]
    · exact (hp12 rfl).elim
  have hsum_bonus : ∑ i : Fin n, pointBonus x i = ∑ i ∈ G, pointBonus x i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ G) fun i _ hi ↦ hpoint_eq i hi
  have hbiUnion_le : ∑ i ∈ G, ∑ p ∈ T i, ex p ≤ ∑ p : Fin n, ex p := by
    rw [← Finset.sum_biUnion hT_disj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ ↦ hex_nn p
  have h2b : 2 * ∑ i : Fin n, pointBonus x i ≤ ∑ p : Fin n, ex p := by
    rw [hsum_bonus, Finset.mul_sum]
    exact (Finset.sum_le_sum hT_bound).trans hbiUnion_le
  linarith [hsum_ex]

/-- `x : Fin n → Plane` is almost surely injective under the i.i.d. uniform product measure. -/
theorem ae_injective_pi_uniform (n : ℕ) :
    ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare),
      Function.Injective x := by
  let ν := uniformMeasure unitSquare
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hpair : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ ν), x i ≠ x j := by
    intro i j hij
    rw [ae_iff]
    have hset : { x : Fin n → Plane | ¬ x i ≠ x j } = { x : Fin n → Plane | x i = x j } := by
      ext x; simp
    rw [hset]
    let πij : (Fin n → Plane) → Plane × Plane := fun x ↦ (x i, x j)
    have hmp : MeasurePreserving πij (Measure.pi (fun _ : Fin n ↦ ν)) (ν.prod ν) := by
      have h1 : Measure.map πij (Measure.pi (fun _ : Fin n ↦ ν)) = ν.prod ν := by
        refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
        rw [Measure.map_apply (by fun_prop) (hs.prod ht)]
        have hpre : πij ⁻¹' (s ×ˢ t) =
            (({i, j} : Finset (Fin n)) : Set (Fin n)).pi (fun k ↦ if k = i then s else t) := by
          ext x
          simp only [Set.mem_preimage, Set.mem_prod, πij, Set.mem_pi, Finset.mem_coe,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxi, hxj⟩ k (rfl | rfl)
            · simpa
            · simpa [hij.symm]
          · intro h
            exact ⟨by simpa using h i (Or.inl rfl), by simpa [hij.symm] using h j (Or.inr rfl)⟩
        rw [hpre, Measure.pi_pi_finset (fun _ ↦ ν)]
        rw [Finset.prod_pair hij]
        simp [hij.symm]
      exact ⟨by fun_prop, h1⟩
    have hdiag_meas : MeasurableSet { p : Plane × Plane | p.1 = p.2 } :=
      isClosed_diagonal.measurableSet
    have hpre_diag : { x : Fin n → Plane | x i = x j } =
        πij ⁻¹' { p : Plane × Plane | p.1 = p.2 } := rfl
    rw [hpre_diag, hmp.measure_preimage hdiag_meas.nullMeasurableSet,
      Measure.prod_apply hdiag_meas]
    have hzero : ∀ p : Plane, ν (Prod.mk p ⁻¹' { q : Plane × Plane | q.1 = q.2 }) = 0 := fun p ↦ by
      have heq : Prod.mk p ⁻¹' { q : Plane × Plane | q.1 = q.2 } = {p} := by
        ext q; simp [eq_comm]
      rw [heq]
      dsimp only [ν]
      rw [uniformMeasure_unitSquare, Measure.restrict_apply (measurableSet_singleton p)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton p)
    simp only [hzero, lintegral_zero]
  have hall : ∀ᵐ x : Fin n → Plane ∂Measure.pi (fun _ : Fin n ↦ ν),
      ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
    · filter_upwards [hpair i j hij] with x hx _ using hx
  filter_upwards [hall] with x hx i j h
  by_contra hij
  exact hx i j hij h

end DeterministicTourBound

end Papers.arxiv_2109_06958
