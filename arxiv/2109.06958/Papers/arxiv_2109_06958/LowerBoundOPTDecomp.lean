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

public import Papers.arxiv_2109_06958.LowerBoundOPTGeom
public import Papers.arxiv_2109_06958.PartitionConcentration

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decomposition Sub-Grids, Asymptotics, and `fact:eventE` (Section 5.1)

This module provides reusable deterministic subdivision/TSP helpers, the Type III sub-grid cells
(`optPBot`, `optPBox`, `rectIIIBotCell`, `rectIIIBoxCell`), parameter asymptotics, and Fact
`fact:eventE` (`decomposition_eventE_aas`, `main.tex` lines 298–309) used in `LowerBoundOPT.lean`
and `LowerBoundITP.lean`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section LowerBoundOPTDecomp

/-! ### 1. Deterministic Cauchy–Schwarz, union-TSP, and 1D subdivision helpers -/

/-- Cauchy–Schwarz inequality for square roots: `∑ √f_i ≤ √|s| * √(∑ f_i)`. -/
theorem sum_sqrt_le_sqrt_mul_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, Real.sqrt (f i) ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, f i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ Real.sqrt (f i))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ i ∈ s, Real.sqrt (f i) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hf i hi)
  rw [hsq] at hcs
  have hsum_nn : 0 ≤ ∑ i ∈ s, Real.sqrt (f i) := Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq hsum_nn, Real.sqrt_mul (Nat.cast_nonneg _)] at h1
  exact h1

/-- Cauchy–Schwarz conversion from a congruent-rectangle `√(area) * ∑ √n_j` sum to
`(1 + ε) * N_tot / √n` when `K * area ≤ N_tot / ((1 - ε₂) * n)` and `ε₂ = ε / 20`, `0 < ε ≤ 1`. -/
theorem sqrt_area_sum_sqrt_card_le {K n : ℕ} {area ε ε₂ Ntot : ℝ}
    (hn : 1 ≤ n) (hNtot : 0 ≤ Ntot)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : ε₂ = ε / 20)
    (f : Fin K → ℝ) (hf : ∀ k, 0 ≤ f k) (hsum : ∑ k : Fin K, f k = Ntot)
    (hM_le : (K : ℝ) * area ≤ Ntot / ((1 - ε₂) * (n : ℝ))) :
    Real.sqrt area * ∑ k : Fin K, Real.sqrt (f k) ≤
      (1 + ε) * Ntot / Real.sqrt (n : ℝ) := by
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h1m_pos : 0 < 1 - ε₂ := by linarith
  have hcs := sum_sqrt_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin K)) f (fun k _ ↦ hf k)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  rw [hsum] at hcs
  have hinv_sqrt : 1 / Real.sqrt (1 - ε₂) ≤ 1 + ε := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr h1m_pos)]
    have hsq1 : (1 : ℝ) ^ 2 ≤ ((1 + ε) * Real.sqrt (1 - ε₂)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1m_pos.le, hε₂]
      have hdiff : (1 + ε) ^ 2 * (1 - ε / 20) - 1 =
          ε * (39 / 20 + 9 / 10 * ε - ε ^ 2 / 20) := by ring
      have hfac : 0 ≤ 39 / 20 + 9 / 10 * ε - ε ^ 2 / 20 := by nlinarith
      nlinarith [mul_nonneg hε0.le hfac]
    have hnn : 0 ≤ (1 + ε) * Real.sqrt (1 - ε₂) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg (1 - ε₂))
    nlinarith [hsq1, hnn]
  calc Real.sqrt area * ∑ k : Fin K, Real.sqrt (f k)
      ≤ Real.sqrt area * (Real.sqrt (K : ℝ) * Real.sqrt Ntot) :=
        mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
    _ = Real.sqrt ((K : ℝ) * area) * Real.sqrt Ntot := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    _ ≤ Real.sqrt (Ntot / ((1 - ε₂) * (n : ℝ))) * Real.sqrt Ntot :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hM_le) (Real.sqrt_nonneg _)
    _ = (1 / Real.sqrt (1 - ε₂)) * Ntot / Real.sqrt (n : ℝ) := by
        rw [Real.sqrt_div hNtot, Real.sqrt_mul h1m_pos.le]
        have hsqV : Real.sqrt Ntot * Real.sqrt Ntot = Ntot := Real.mul_self_sqrt hNtot
        have h1 : Real.sqrt Ntot / (Real.sqrt (1 - ε₂) * Real.sqrt (n : ℝ)) * Real.sqrt Ntot =
            (Real.sqrt Ntot * Real.sqrt Ntot) / (Real.sqrt (1 - ε₂) * Real.sqrt (n : ℝ)) := by ring
        rw [h1, hsqV]; ring
    _ ≤ (1 + ε) * Ntot / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_sqrt hNtot) hsq_pos.le

/-- Any two points in `[0, 1]²` are at distance at most `2`. -/
theorem dist_unitSquare_le_two {p q : Plane}
    (hp : p ∈ unitSquare) (hq : q ∈ unitSquare) : dist p q ≤ 2 := by
  have h1 := dist_plane_le_l1 p q
  rw [mem_unitSquare_iff] at hp hq
  have hx : |p 0 - q 0| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp.1.1, hq.1.2], by linarith [hp.1.2, hq.1.1]⟩
  have hy : |p 1 - q 1| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hp.2.1, hq.2.2], by linarith [hp.2.2, hq.2.1]⟩
  linarith

/-- Any point in `[0, 1]²` is at distance at most `1002` from `depotLower = (1/2, -1000)`. -/
theorem dist_depotLower_unitSquare_le {p : Plane} (hp : p ∈ unitSquare) :
    dist depotLower p ≤ 1002 := by
  have h1 := dist_plane_le_l1 depotLower p
  rw [mem_unitSquare_iff] at hp
  rw [depotLower_coord0, depotLower_coord1] at h1
  have hx : |(1 / 2 : ℝ) - p 0| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩
  have hy : |(-1000 : ℝ) - p 1| ≤ 1001 := abs_le.mpr ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
  linarith

/-- Merging optimal TSP tours on two finite subsets of `[0, 1]²` costs at most `4` extra. -/
theorem tspCost_union_unitSquare_le {S₁ S₂ : Finset Plane}
    (h₁ : ∀ p ∈ S₁, p ∈ unitSquare) (h₂ : ∀ p ∈ S₂, p ∈ unitSquare) :
    tspCost (S₁ ∪ S₂) ≤ tspCost S₁ + tspCost S₂ + 4 := by
  classical
  rcases S₁.eq_empty_or_nonempty with rfl | hne1
  · rw [Finset.empty_union, tspCost_empty, zero_add]; linarith
  rcases S₂.eq_empty_or_nonempty with rfl | hne2
  · rw [Finset.union_empty, tspCost_empty, add_zero]; linarith
  obtain ⟨t₁, ht₁, hct₁⟩ := exists_optimal_tspTour S₁
  obtain ⟨t₂, ht₂, hct₂⟩ := exists_optimal_tspTour S₂
  have ht₁' := isTSPTour_iff.mp ht₁
  have ht₂' := isTSPTour_iff.mp ht₂
  have hne_t1 : t₁ ≠ [] := by
    intro h0; obtain ⟨p, hp⟩ := hne1
    have := (ht₁'.2 p).2 hp; rw [h0] at this; exact List.not_mem_nil this
  have hne_t2 : t₂ ≠ [] := by
    intro h0; obtain ⟨p, hp⟩ := hne2
    have := (ht₂'.2 p).2 hp; rw [h0] at this; exact List.not_mem_nil this
  obtain ⟨a₁, as₁, rfl⟩ := List.exists_cons_of_ne_nil hne_t1
  obtain ⟨a₂, as₂, rfl⟩ := List.exists_cons_of_ne_nil hne_t2
  let w : List Plane := (a₁ :: as₁ ++ [a₁]) ++ (a₂ :: as₂ ++ [a₂])
  have hcov : ∀ x ∈ S₁ ∪ S₂, x ∈ w := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact List.mem_append_left _ (List.mem_append_left _ ((ht₁'.2 x).2 hx1))
    · exact List.mem_append_right _ (List.mem_append_left _ ((ht₂'.2 x).2 hx2))
  have hcyc1 : pathCost (a₁ :: as₁ ++ [a₁]) = cycleCost (a₁ :: as₁) := by
    cases as₁ with
    | nil => simp [dist_self]
    | cons b bs => simp [cycleCost_cons_cons]
  have hcyc2 : pathCost (a₂ :: as₂ ++ [a₂]) = cycleCost (a₂ :: as₂) := by
    cases as₂ with
    | nil => simp [dist_self]
    | cons b bs => simp [cycleCost_cons_cons]
  have hcw : cycleCost w = cycleCost (a₁ :: as₁) + cycleCost (a₂ :: as₂) + 2 * dist a₁ a₂ := by
    have hw_cons : ∃ b ws, w = a₁ :: b :: ws := by
      cases as₁ with
      | nil => exact ⟨a₁, a₂ :: as₂ ++ [a₂], rfl⟩
      | cons b bs => exact ⟨b, bs ++ [a₁] ++ (a₂ :: as₂ ++ [a₂]), by simp [w, List.append_assoc]⟩
    obtain ⟨b, ws, hws⟩ := hw_cons
    have hcw_eq : cycleCost w = pathCost (w ++ [a₁]) := by
      rw [hws, cycleCost_cons_cons]
    rw [hcw_eq]
    have hsplit1 : w ++ [a₁] = (a₁ :: as₁ ++ [a₁]) ++ a₂ :: (as₂ ++ [a₂, a₁]) := by
      simp [w, List.append_assoc]
    rw [hsplit1, pathCost_append_cons]
    have h1 : pathCost ((a₁ :: as₁ ++ [a₁]) ++ [a₂]) =
        pathCost (a₁ :: as₁ ++ [a₁]) + dist a₁ a₂ := by
      have h := pathCost_cons_append_singleton a₁ a₂ (as₁ ++ [a₁])
      have hlast : (a₁ :: (as₁ ++ [a₁])).getLast (List.cons_ne_nil _ _) = a₁ := by simp
      rw [hlast] at h
      simpa only [List.cons_append] using h
    have h2 : pathCost (a₂ :: (as₂ ++ [a₂, a₁])) =
        pathCost (a₂ :: as₂ ++ [a₂]) + dist a₂ a₁ := by
      have hrew : a₂ :: (as₂ ++ [a₂, a₁]) = (a₂ :: as₂ ++ [a₂]) ++ [a₁] := by
        simp [List.append_assoc]
      rw [hrew]
      have h := pathCost_cons_append_singleton a₂ a₁ (as₂ ++ [a₂])
      have hlast : (a₂ :: (as₂ ++ [a₂])).getLast (List.cons_ne_nil _ _) = a₂ := by simp
      rw [hlast] at h
      simpa only [List.cons_append] using h
    rw [h1, h2, hcyc1, hcyc2, dist_comm a₂ a₁]
    ring
  have hd : dist a₁ a₂ ≤ 2 := dist_unitSquare_le_two
    (h₁ a₁ ((ht₁'.2 a₁).1 List.mem_cons_self)) (h₂ a₂ ((ht₂'.2 a₂).1 List.mem_cons_self))
  exact (tspCost_le_cycleCost_of_subset hcov).trans (by rw [hcw, hct₁, hct₂]; linarith)

/-- Any finite subset `S ⊆ [0, 1]²` admits a TSP tour with depot tour cost at most
`tspCost S + 2004` from `depotLower`. -/
theorem exists_depotTour_unitSquare_le {S : Finset Plane}
    (hS : ∀ p ∈ S, p ∈ unitSquare) :
    ∃ c : List Plane, IsTSPTour S c ∧ depotTourCost depotLower c ≤ tspCost S + 2004 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨[], isTSPTour_iff.mpr ⟨List.nodup_nil, by simp⟩, ?_⟩
    simp [depotTourCost_eq, tspCost_empty]
  obtain ⟨t, ht, hct⟩ := exists_optimal_tspTour S
  have ht' := isTSPTour_iff.mp ht
  have ht_ne : t ≠ [] := by
    intro h0; obtain ⟨p, hp⟩ := hne
    have := (ht'.2 p).2 hp; rw [h0] at this; exact List.not_mem_nil this
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil ht_ne
  refine ⟨a :: as, ht, ?_⟩
  rw [depotTourCost_eq]
  have hsub : List.Sublist (depotLower :: (a :: as) ++ [depotLower])
      (depotLower :: (a :: as ++ [a]) ++ [depotLower]) :=
    List.Sublist.cons_cons depotLower
      ((List.sublist_append_left (a :: as) [a]).append_right [depotLower])
  have hpc : pathCost (depotLower :: (a :: as ++ [a]) ++ [depotLower]) =
      dist depotLower a + pathCost (a :: as ++ [a]) + dist a depotLower := by
    have h1 : (a :: as ++ [a]) ++ [depotLower] = a :: ((as ++ [a]) ++ [depotLower]) := by
      simp [List.append_assoc]
    change pathCost (depotLower :: ((a :: as ++ [a]) ++ [depotLower])) = _
    rw [h1, pathCost_cons_cons]
    have h2 := pathCost_cons_append_singleton a depotLower (as ++ [a])
    have hlast : (a :: (as ++ [a])).getLast (List.cons_ne_nil _ _) = a := by simp
    rw [hlast] at h2
    simp only [List.cons_append] at h2 ⊢
    linarith
  have hcyc : pathCost (a :: as ++ [a]) = cycleCost (a :: as) := by
    cases as with
    | nil => simp [dist_self]
    | cons b bs => simp [cycleCost_cons_cons]
  have hd : dist depotLower a ≤ 1002 :=
    dist_depotLower_unitSquare_le (hS a ((ht'.2 a).1 List.mem_cons_self))
  have hle := pathCost_le_of_sublist hsub
  rw [hpc, hcyc, hct, dist_comm a depotLower] at hle
  linarith

/-- Uniform subdivision of `[a, a + L)` into `N ≥ 1` half-open subintervals. -/
theorem halfOpen_subdiv_mem_iff {a L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} :
    t ∈ Set.Ico a (a + L) ↔
      ∃ k : Fin N,
        t ∈ Set.Ico (a + (k.val : ℝ) * (L / (N : ℝ)))
          (a + ((k.val : ℝ) + 1) * (L / (N : ℝ))) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hstep : 0 < L / (N : ℝ) := div_pos hL hNR
  constructor
  · rintro ⟨hlo, hhi⟩
    set u : ℝ := (t - a) / (L / (N : ℝ))
    have hu0 : 0 ≤ u := div_nonneg (by linarith) (le_of_lt hstep)
    have huN : u < (N : ℝ) := by
      dsimp only [u]
      rw [div_lt_iff₀ hstep]
      have hmul : (N : ℝ) * (L / (N : ℝ)) = L := by field_simp [hNR.ne']
      linarith
    have hk_lt : Nat.floor u < N := (Nat.floor_lt hu0).mpr huN
    refine ⟨⟨Nat.floor u, hk_lt⟩, ?_, ?_⟩
    · have h1 : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
      have h2 := (le_div_iff₀ hstep).mp h1
      linarith
    · have h1 : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      have h2 := (div_lt_iff₀ hstep).mp h1
      linarith
  · rintro ⟨k, hlo, hhi⟩
    have hk_ge : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hk_le : (k.val : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hmul : (N : ℝ) * (L / (N : ℝ)) = L := by field_simp [hNR.ne']
    have h1 : (k.val : ℝ) * (L / (N : ℝ)) ≥ 0 := mul_nonneg hk_ge (le_of_lt hstep)
    have h2 : ((k.val : ℝ) + 1) * (L / (N : ℝ)) ≤ L := by
      calc ((k.val : ℝ) + 1) * (L / (N : ℝ))
          ≤ (N : ℝ) * (L / (N : ℝ)) := mul_le_mul_of_nonneg_right hk_le (le_of_lt hstep)
        _ = L := hmul
    exact ⟨by linarith, by linarith⟩

/-- Distinct subintervals of a uniform `N`-subdivision of `[a, a + L)` are disjoint. -/
theorem halfOpen_subdiv_disjoint {a L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {k₁ k₂ : Fin N} (hne : k₁ ≠ k₂) :
    Disjoint
      (Set.Ico (a + (k₁.val : ℝ) * (L / (N : ℝ))) (a + ((k₁.val : ℝ) + 1) * (L / (N : ℝ))))
      (Set.Ico (a + (k₂.val : ℝ) * (L / (N : ℝ))) (a + ((k₂.val : ℝ) + 1) * (L / (N : ℝ)))) := by
  have hstep : 0 < L / (N : ℝ) := div_pos hL (Nat.cast_pos.mpr hN)
  rw [Set.disjoint_left]
  intro t ht1 ht2
  have hval : k₁.val ≠ k₂.val := fun h ↦ hne (Fin.ext h)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · have hle : (k₁.val : ℝ) + 1 ≤ (k₂.val : ℝ) := by exact_mod_cast hlt
    have hmul : ((k₁.val : ℝ) + 1) * (L / (N : ℝ)) ≤ (k₂.val : ℝ) * (L / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hstep)
    linarith [ht1.2, ht2.1]
  · have hle : (k₂.val : ℝ) + 1 ≤ (k₁.val : ℝ) := by exact_mod_cast hgt
    have hmul : ((k₂.val : ℝ) + 1) * (L / (N : ℝ)) ≤ (k₁.val : ℝ) * (L / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hle (le_of_lt hstep)
    linarith [ht2.2, ht1.1]

/-- Pairing a sum over `Fin (2 * m)` into `m` consecutive pairs `(2j, 2j + 1)`. -/
theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (m : ℕ) (f : Fin (2 * m) → α) :
    ∑ j : Fin (2 * m), f j =
      ∑ j : Fin m, (f ⟨2 * j.val, by omega⟩ + f ⟨2 * j.val + 1, by omega⟩) := by
  let e : Fin m × Fin 2 ≃ Fin (2 * m) :=
    { toFun := fun p ↦ ⟨2 * p.1.val + p.2.val, by omega⟩
      invFun := fun k ↦ (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
      left_inv := fun ⟨a, b⟩ ↦ by ext <;> dsimp <;> omega
      right_inv := fun k ↦ by ext; dsimp; omega }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.sum_univ_two]; rfl

/-! ### 2. Type III sub-grid definitions, disjointness, and parameter asymptotics -/

/-- Vertical cell count for the lower Type III rectangle `[0, 1] × [0, (3 + ε₂) / 4]`. -/
noncomputable def optPBot (ε₂ : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.floor (((3 + ε₂) / 4) * (optQ n : ℝ)))

/-- Vertical cell count for the Type III rectangle inside each box. -/
noncomputable def optPBox (ε₂ : ℝ) (n : ℕ) : ℕ :=
  max 1 (Nat.floor (((1 - ε₂) / 8) * (optQ n : ℝ)))

theorem optPBot_pos (ε₂ : ℝ) (n : ℕ) : 1 ≤ optPBot ε₂ n := le_max_left _ _

theorem optPBox_pos (ε₂ : ℝ) (n : ℕ) : 1 ≤ optPBox ε₂ n := le_max_left _ _

theorem optPBot_eq (ε₂ : ℝ) (n : ℕ) :
    optPBot ε₂ n = max 1 (Nat.floor (((3 + ε₂) / 4) * (optQ n : ℝ))) := by unfold optPBot; rfl

theorem optPBox_eq (ε₂ : ℝ) (n : ℕ) :
    optPBox ε₂ n = max 1 (Nat.floor (((1 - ε₂) / 8) * (optQ n : ℝ))) := by unfold optPBox; rfl

/-- Sub-grid cell `(i, j)` of the lower Type III rectangle. -/
noncomputable def rectIIIBotCell (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) : Rect where
  x0 := (i.val : ℝ) * optD n
  w := optD n
  y0 := (j.val : ℝ) * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ))
  h := ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)
  hw := (optD_pos n).le
  hh := div_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Sub-grid cell `(i, j)` of the box Type III rectangle `rectTypeIIIBox ε₂ hε₂1 n i`. -/
noncomputable def rectIIIBoxCell (ε₂ : ℝ) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) : Rect where
  x0 := (i.val : ℝ) * optD n + 2 * (optM n : ℝ) * optW n
  w := optL n
  y0 := (3 + ε₂) / 4 + (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ))
  h := ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)
  hw := by rw [optL_eq]; exact le_max_left 0 _
  hh := div_nonneg (by linarith) (Nat.cast_nonneg _)


@[simp]
theorem rectIIIBotCell_x0 (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) :
    (rectIIIBotCell ε₂ hε₂0 n i j).x0 = (i.val : ℝ) * optD n := by unfold rectIIIBotCell; rfl

@[simp]
theorem rectIIIBotCell_w (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) :
    (rectIIIBotCell ε₂ hε₂0 n i j).w = optD n := by unfold rectIIIBotCell; rfl

@[simp]
theorem rectIIIBotCell_y0 (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) :
    (rectIIIBotCell ε₂ hε₂0 n i j).y0 =
      (j.val : ℝ) * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)) := by unfold rectIIIBotCell; rfl

@[simp]
theorem rectIIIBotCell_h (ε₂ : ℝ) (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) :
    (rectIIIBotCell ε₂ hε₂0 n i j).h =
      ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ) := by unfold rectIIIBotCell; rfl

@[simp]
theorem rectIIIBoxCell_x0 (ε₂ : ℝ) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) :
    (rectIIIBoxCell ε₂ hε₂1 n i j).x0 =
      (i.val : ℝ) * optD n + 2 * (optM n : ℝ) * optW n := by unfold rectIIIBoxCell; rfl

@[simp]
theorem rectIIIBoxCell_w (ε₂ : ℝ) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) :
    (rectIIIBoxCell ε₂ hε₂1 n i j).w = optL n := by unfold rectIIIBoxCell; rfl

@[simp]
theorem rectIIIBoxCell_y0 (ε₂ : ℝ) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) :
    (rectIIIBoxCell ε₂ hε₂1 n i j).y0 =
      (3 + ε₂) / 4 + (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) := by
  unfold rectIIIBoxCell; rfl

@[simp]
theorem rectIIIBoxCell_h (ε₂ : ℝ) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) :
    (rectIIIBoxCell ε₂ hε₂1 n i j).h =
      ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ) := by unfold rectIIIBoxCell; rfl

/-- Distinct Type I rectangles have disjoint half-open interiors. -/
theorem rectTypeI_halfOpen_disjoint {ε₂ : ℝ} (hε₂1 : ε₂ < 1) (n : ℕ)
    {a b : Fin (optQ n) × Fin (optM n)} (hne : a ≠ b) :
    Disjoint (rectTypeI ε₂ hε₂1 n a.1 a.2).halfOpen (rectTypeI ε₂ hε₂1 n b.1 b.2).halfOpen := by
  rw [Set.disjoint_left]; intro p h1 h2
  simp only [Rect.mem_halfOpen_iff, rectTypeI_x0, rectTypeI_w, rectTypeI_y0, rectTypeI_h] at h1 h2
  by_cases hi : a.1 = b.1
  · have hj : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hi h)
    have hd := halfOpen_subdiv_disjoint (a := (7 + ε₂) / 8) (L := (1 - ε₂) / 8)
      (by linarith) (optM_pos n) hj
    have hrew : ((1 - ε₂) / 8) / (optM n : ℝ) = optH ε₂ n := by rw [optH_eq]; ring
    rw [hrew] at hd
    exact Set.disjoint_left.mp hd
      ⟨h1.2.1, by linarith [h1.2.2]⟩ ⟨h2.2.1, by linarith [h2.2.2]⟩
  · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hi
    have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
    rw [hrew] at hd
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩

/-- Distinct Type II rectangles have disjoint half-open interiors when `2 m W < D`. -/
theorem rectTypeII_halfOpen_disjoint {ε₂ : ℝ} (hε₂1 : ε₂ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hmw : 2 * (optM n : ℝ) * optW n < optD n)
    {a b : Fin (optQ n) × Fin (2 * optM n)} (hne : a ≠ b) :
    Disjoint (rectTypeII ε₂ hε₂1 n hn a.1 a.2).halfOpen
      (rectTypeII ε₂ hε₂1 n hn b.1 b.2).halfOpen := by
  have hm_pos : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
  have hW_pos : 0 < optW n := optW_pos hn
  rw [Set.disjoint_left]; intro p h1 h2
  simp only [Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w, rectTypeII_y0,
    rectTypeII_h] at h1 h2
  by_cases hi : a.1 = b.1
  · have hj : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hi h)
    have hd := halfOpen_subdiv_disjoint (a := (a.1.val : ℝ) * optD n)
      (L := 2 * (optM n : ℝ) * optW n) (by positivity)
      (by have := optM_pos n; omega : 1 ≤ 2 * optM n) hj
    have hrew : 2 * (optM n : ℝ) * optW n / ((2 * optM n : ℕ) : ℝ) = optW n := by
      push_cast; field_simp [hm_pos.ne']
    rw [hrew, hi] at hd; rw [hi] at h1
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩
  · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hi
    have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
    rw [hrew] at hd
    have hj1 : ((a.2.val : ℝ) + 1) * optW n ≤ optD n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast a.2.isLt) hW_pos.le).trans hmw.le
    have hj2 : ((b.2.val : ℝ) + 1) * optW n ≤ optD n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast b.2.isLt) hW_pos.le).trans hmw.le
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1, mul_nonneg (Nat.cast_nonneg a.2.val) hW_pos.le],
        by linarith [h1.1.2]⟩)
      ⟨by linarith [h2.1.1, mul_nonneg (Nat.cast_nonneg b.2.val) hW_pos.le], by linarith [h2.1.2]⟩

/-- Distinct lower Type III sub-grid cells have disjoint half-open interiors. -/
theorem rectIIIBotCell_halfOpen_disjoint {ε₂ : ℝ} (hε₂0 : 0 ≤ ε₂) (n : ℕ)
    {a b : Fin (optQ n) × Fin (optPBot ε₂ n)} (hne : a ≠ b) :
    Disjoint (rectIIIBotCell ε₂ hε₂0 n a.1 a.2).halfOpen
      (rectIIIBotCell ε₂ hε₂0 n b.1 b.2).halfOpen := by
  rw [Set.disjoint_left]; intro p h1 h2
  simp only [Rect.mem_halfOpen_iff, rectIIIBotCell_x0, rectIIIBotCell_w, rectIIIBotCell_y0,
    rectIIIBotCell_h] at h1 h2
  by_cases hi : a.1 = b.1
  · have hj : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hi h)
    have hd := halfOpen_subdiv_disjoint (a := 0) (L := (3 + ε₂) / 4)
      (by linarith) (optPBot_pos ε₂ n) hj
    exact Set.disjoint_left.mp hd
      (show p 1 ∈ _ from ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩)
      ⟨by linarith [h2.2.1], by linarith [h2.2.2]⟩
  · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hi
    have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
    rw [hrew] at hd
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2]⟩

/-- Distinct box Type III sub-grid cells have disjoint half-open interiors. -/
theorem rectIIIBoxCell_halfOpen_disjoint {ε₂ : ℝ} (hε₂1 : ε₂ < 1) {n : ℕ} (hn : 1 ≤ n)
    (hL_eq : optL n = optD n - 2 * (optM n : ℝ) * optW n)
    {a b : Fin (optQ n) × Fin (optPBox ε₂ n)} (hne : a ≠ b) :
    Disjoint (rectIIIBoxCell ε₂ hε₂1 n a.1 a.2).halfOpen
      (rectIIIBoxCell ε₂ hε₂1 n b.1 b.2).halfOpen := by
  have hW_pos : 0 < optW n := optW_pos hn
  rw [Set.disjoint_left]; intro p h1 h2
  simp only [Rect.mem_halfOpen_iff, rectIIIBoxCell_x0, rectIIIBoxCell_w, rectIIIBoxCell_y0,
    rectIIIBoxCell_h] at h1 h2
  by_cases hi : a.1 = b.1
  · have hj : a.2 ≠ b.2 := fun h ↦ hne (Prod.ext hi h)
    have hd := halfOpen_subdiv_disjoint (a := (3 + ε₂) / 4) (L := (1 - ε₂) / 8)
      (by linarith) (optPBox_pos ε₂ n) hj
    exact Set.disjoint_left.mp hd
      (show p 1 ∈ _ from ⟨h1.2.1, by linarith [h1.2.2]⟩) ⟨h2.2.1, by linarith [h2.2.2]⟩
  · have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hi
    have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
    rw [hrew] at hd
    have hmw_nn : 0 ≤ 2 * (optM n : ℝ) * optW n := by positivity
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2, hL_eq]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2, hL_eq]⟩

/-- Every Type I rectangle lies in `[0, 1]²`. -/
theorem rectTypeI_halfOpen_subset_unitSquare {ε₂ : ℝ} (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ < 1) (n : ℕ)
    (i : Fin (optQ n)) (j : Fin (optM n)) :
    (rectTypeI ε₂ hε₂1 n i j).halfOpen ⊆ unitSquare := by
  intro p hp
  simp only [Rect.mem_halfOpen_iff, rectTypeI_x0, rectTypeI_w, rectTypeI_y0, rectTypeI_h] at hp
  rw [mem_unitSquare_iff]
  have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hm : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
  have hi1 : ((i.val : ℝ) + 1) * optD n ≤ 1 := by
    rw [optD_eq]
    calc ((i.val : ℝ) + 1) * (1 / (optQ n : ℝ))
        ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)
      _ = 1 := by field_simp [hq.ne']
  have hj1 : (7 + ε₂) / 8 + ((j.val : ℝ) + 1) * optH ε₂ n ≤ 1 := by
    rw [optH_eq]
    have hmul : ((j.val : ℝ) + 1) * ((1 - ε₂) / (8 * (optM n : ℝ))) ≤ (1 - ε₂) / 8 := by
      calc ((j.val : ℝ) + 1) * ((1 - ε₂) / (8 * (optM n : ℝ)))
          ≤ (optM n : ℝ) * ((1 - ε₂) / (8 * (optM n : ℝ))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) (by positivity)
        _ = (1 - ε₂) / 8 := by field_simp [hm.ne']
    linarith
  exact ⟨⟨by linarith [hp.1.1, mul_nonneg (Nat.cast_nonneg i.val) (optD_pos n).le],
    by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1, mul_nonneg (Nat.cast_nonneg j.val) (optH_pos hε₂1 n).le],
    by linarith [hp.2.2]⟩⟩

theorem tendsto_optQ_div_sqrt :
    Tendsto (fun n ↦ (optQ n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n ↦ (optQ n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp optQ_tendsto_atTop
  refine squeeze_zero_norm' ?_ hinv
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hqb := optQ_bounds hn
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hsq_pos, inv_mul_eq_div, le_div_iff₀ hq_pos]
  nlinarith [hqb.2.2.1]

theorem tendsto_optQ_sq_div_sqrt :
    Tendsto (fun n ↦ (optQ n : ℝ) ^ 2 / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
  have hlo : Tendsto (fun n ↦ ((optQ n : ℝ) / ((optQ n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦ (optQ n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp optQ_tendsto_atTop
    have h1 : Tendsto (fun n ↦ 1 / (1 + (optQ n : ℝ)⁻¹)) atTop (𝓝 (1 / (1 + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hinv) (by norm_num)
    rw [add_zero, div_one] at h1
    have h2 : Tendsto (fun n ↦ (1 / (1 + (optQ n : ℝ)⁻¹)) ^ 2) atTop (𝓝 1) := by
      simpa using h1.pow 2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    congr 1; field_simp [hq_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hqb := optQ_bounds hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) hsq_pos (le_of_lt hqb.2.2.2)
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hqb := optQ_bounds hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    exact (div_le_one hsq_pos).mpr hqb.2.2.1

theorem tendsto_optQM_div_sqrt :
    Tendsto (fun n ↦ (optQ n : ℝ) * (optM n : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 (5 / (40 - tspBeta))) := by
  have hhi : Tendsto (fun n ↦ 5 / (40 - tspBeta) + 2 * ((optQ n : ℝ) / Real.sqrt (n : ℝ)))
      atTop (𝓝 (5 / (40 - tspBeta))) := by
    simpa using tendsto_const_nhds.add (tendsto_optQ_div_sqrt.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hqm := optQM_bounds hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ hsq_pos]
    have hrew : 5 / (40 - tspBeta) * Real.sqrt (n : ℝ) =
        5 * Real.sqrt (n : ℝ) / (40 - tspBeta) := by ring
    linarith [hqm.1]
  · filter_upwards [eventually_ge_atTop 16] with n hn
    have hqm := optQM_bounds hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_iff₀ hsq_pos]
    have hrew : (5 / (40 - tspBeta) + 2 * ((optQ n : ℝ) / Real.sqrt (n : ℝ))) * Real.sqrt (n : ℝ) =
        5 * Real.sqrt (n : ℝ) / (40 - tspBeta) + 2 * (optQ n : ℝ) := by
      field_simp [hsq_pos.ne']
    linarith [hqm.2]

theorem tendsto_optQ_mul_optL :
    Tendsto (fun n ↦ (optQ n : ℝ) * optL n) atTop (𝓝 ((40 - 2 * tspBeta) / (40 - tspBeta))) := by
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have h2mW : Tendsto (fun n ↦ 2 * (optQ n : ℝ) * (optM n : ℝ) * optW n)
      atTop (𝓝 (tspBeta / (40 - tspBeta))) := by
    have h1 : Tendsto (fun n ↦ (tspBeta / 5) * ((optQ n : ℝ) * (optM n : ℝ) / Real.sqrt (n : ℝ)))
        atTop (𝓝 ((tspBeta / 5) * (5 / (40 - tspBeta)))) :=
      tendsto_optQM_div_sqrt.const_mul (tspBeta / 5)
    have hlim : (tspBeta / 5) * (5 / (40 - tspBeta)) = tspBeta / (40 - tspBeta) := by
      field_simp [h40.ne']
    rw [hlim] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
    rw [optW_eq]; field_simp [hsq_pos.ne']; ring
  have hsub : Tendsto (fun n ↦ 1 - 2 * (optQ n : ℝ) * (optM n : ℝ) * optW n)
      atTop (𝓝 ((40 - 2 * tspBeta) / (40 - tspBeta))) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h2mW
    have hlim : (1 : ℝ) - tspBeta / (40 - tspBeta) = (40 - 2 * tspBeta) / (40 - tspBeta) := by
      field_simp [h40.ne']; ring
    rwa [hlim] at h
  have hlim_pos : 0 < (40 - 2 * tspBeta) / (40 - tspBeta) := by
    have h1 : tspBeta < 1 := lt_trans tspBeta_lt_betaUpper (by rw [betaUpper_eq]; norm_num)
    exact div_pos (by linarith) h40
  refine hsub.congr' ?_
  filter_upwards [hsub.eventually (lt_mem_nhds hlim_pos)] with n hn
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hpos_L : 0 < optD n - 2 * (optM n : ℝ) * optW n := by
    rw [optD_eq]
    have hrew : (optQ n : ℝ) * (1 / (optQ n : ℝ) - 2 * (optM n : ℝ) * optW n) =
        1 - 2 * (optQ n : ℝ) * (optM n : ℝ) * optW n := by field_simp [hq_pos.ne']
    nlinarith
  rw [optL_eq, optD_eq]
  rw [max_eq_right (le_of_lt (by rw [optD_eq] at hpos_L; exact hpos_L))]
  field_simp [hq_pos.ne']

theorem eventually_two_optM_optW_lt_optD :
    ∀ᶠ n in atTop, 2 * (optM n : ℝ) * optW n < optD n ∧
      (1 / 2 : ℝ) * optD n < optL n ∧ optL n = optD n - 2 * (optM n : ℝ) * optW n := by
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have hlim_gt : (1 / 2 : ℝ) < (40 - 2 * tspBeta) / (40 - tspBeta) := by
    have h1 : tspBeta < 1 := lt_trans tspBeta_lt_betaUpper (by rw [betaUpper_eq]; norm_num)
    rw [lt_div_iff₀ h40]; linarith
  filter_upwards [tendsto_optQ_mul_optL.eventually (lt_mem_nhds hlim_gt)] with n hn
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hL_pos : 0 < optL n := by nlinarith
  have hL_eq : optL n = optD n - 2 * (optM n : ℝ) * optW n := by
    rw [optL_eq] at hL_pos ⊢
    rcases le_or_gt (optD n - 2 * (optM n : ℝ) * optW n) 0 with hle | hgt
    · rw [max_eq_left hle] at hL_pos; linarith
    · exact max_eq_right (le_of_lt hgt)
  have h1 : (1 / 2 : ℝ) * optD n < optL n := by
    rw [optD_eq]
    have hrew : (optQ n : ℝ) * ((1 / 2 : ℝ) * (1 / (optQ n : ℝ))) = 1 / 2 := by
      field_simp [hq_pos.ne']
    nlinarith
  exact ⟨by linarith, h1, hL_eq⟩

theorem tendsto_floor_mul_optQ_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n ↦ (max 1 (Nat.floor (c * (optQ n : ℝ))) : ℝ) / (optQ n : ℝ))
      atTop (𝓝 c) := by
  have hlo : Tendsto (fun n ↦ c - (optQ n : ℝ)⁻¹) atTop (𝓝 c) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp optQ_tendsto_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [optQ_tendsto_atTop.eventually_ge_atTop (2 / c)] with n hn
    have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hcq : 2 ≤ c * (optQ n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn (le_of_lt hc)
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hfl_ge1 : 1 ≤ Nat.floor (c * (optQ n : ℝ)) :=
      Nat.le_floor (by norm_cast; linarith)
    rw [max_eq_right (show (1 : ℝ) ≤ (Nat.floor (c * (optQ n : ℝ)) : ℝ) by exact_mod_cast hfl_ge1)]
    have hlt : c * (optQ n : ℝ) - 1 < (Nat.floor (c * (optQ n : ℝ)) : ℝ) :=
      by linarith [Nat.lt_floor_add_one (c * (optQ n : ℝ))]
    rw [le_div_iff₀ hq_pos]
    have hrew : (c - (optQ n : ℝ)⁻¹) * (optQ n : ℝ) = c * (optQ n : ℝ) - 1 := by
      field_simp [hq_pos.ne']
    linarith
  · filter_upwards [optQ_tendsto_atTop.eventually_ge_atTop (2 / c)] with n hn
    have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
    have hcq : 2 ≤ c * (optQ n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn (le_of_lt hc)
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hfl_ge1 : 1 ≤ Nat.floor (c * (optQ n : ℝ)) :=
      Nat.le_floor (by norm_cast; linarith)
    rw [max_eq_right (show (1 : ℝ) ≤ (Nat.floor (c * (optQ n : ℝ)) : ℝ) by exact_mod_cast hfl_ge1),
      div_le_iff₀ hq_pos]
    exact Nat.floor_le (by positivity)

/-! ### 3. Fact `fact:eventE` (`main.tex:298-309`) -/

/-- **Fact `fact:eventE`** (`main.tex` lines 298–309): for `0 < ε₂ ≤ 1 / 2`, asymptotically almost
surely every rectangle `R` in the three-type decomposition of `[0, 1)²` contains strictly between
`(1 - ε₂) * R.area * n` and `(1 + ε₂) * R.area * n` points of `sampleFinset X n ω`, and this event
sequence is null-measurable. -/
theorem decomposition_eventE_aas {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} (hX : IsUniformIID P X unitSquare)
    {ε₂ : ℝ} (hε₂0 : 0 < ε₂) (hε₂1 : ε₂ ≤ 1 / 2) :
    let E (n : ℕ) : Set Ω := { ω |
      (∀ (i : Fin (optQ n)) (j : Fin (optM n)),
        let R := rectTypeI ε₂ (by linarith) n i j;
        (1 - ε₂) * R.area * (n : ℝ) <
          ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (∀ (hn : 1 ≤ n) (i : Fin (optQ n)) (j : Fin (2 * optM n)),
        let R := rectTypeII ε₂ (by linarith) n hn i j;
        (1 - ε₂) * R.area * (n : ℝ) <
          ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (∀ (i : Fin (optQ n)),
        let R := rectTypeIIIBox ε₂ (by linarith) n i;
        (1 - ε₂) * R.area * (n : ℝ) <
          ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) ∧
      (let R := rectTypeIIIBot ε₂ (le_of_lt hε₂0);
        (1 - ε₂) * R.area * (n : ℝ) <
          ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) ∧
        ((@Finset.filter Plane (· ∈ R.halfOpen)
            (Classical.decPred _) (sampleFinset X n ω)).card : ℝ) <
          (1 + ε₂) * R.area * (n : ℝ)) }
    EventAAS P E ∧ (∀ n, NullMeasurableSet (E n) P) := by
  classical
  have hProb : IsProbabilityMeasure P := (isUniformIID_iff.mp hX).1
  have hε₂_lt1 : ε₂ < 1 := by linarith
  have hε₂_nn : 0 ≤ ε₂ := le_of_lt hε₂0
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have h40 : 0 < 40 - tspBeta := by linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have h5lt1 : 5 / (40 - tspBeta) < 1 := by
    rw [div_lt_one h40]; linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  have h5lt2 : 5 / (40 - tspBeta) < 2 := by
    rw [div_lt_iff₀ h40]; linarith [tspBeta_lt_betaUpper, betaUpper_eq]
  -- Family 1: Type I rectangles
  let R1 (n : ℕ) (k : Fin (optQ n * optM n)) : Rect :=
    let ij := finProdFinEquiv.symm k
    rectTypeI ε₂ hε₂_lt1 n ij.1 ij.2
  have hE1 := rect_family_counts_concentrate_aas hX (fun n ↦ optQ n * optM n) R1
    (C_K := 1) (c_A := (1 - ε₂) / 16) (δ := ε₂)
    zero_lt_one (by linarith) hε₂0 hε₂1
    (by
      filter_upwards [tendsto_optQM_div_sqrt.eventually (gt_mem_nhds h5lt1),
        eventually_ge_atTop 1] with n hn hn1
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [Nat.cast_mul, one_mul]
      linarith [(div_lt_iff₀ hsq).mp hn])
    (Eventually.of_forall fun n k ↦
      rectTypeI_halfOpen_subset_unitSquare hε₂_nn hε₂_lt1 n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (by
      filter_upwards [tendsto_optQM_div_sqrt.eventually (gt_mem_nhds h5lt2),
        eventually_ge_atTop 1] with n hn hn1 k
      simp only [R1, Rect.area_eq, rectTypeI_w, rectTypeI_h, optD_eq, optH_eq]
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have hm : (0 : ℝ) < (optM n : ℝ) := Nat.cast_pos.mpr (optM_pos n)
      have hqm_lt : (optQ n : ℝ) * (optM n : ℝ) < 2 * Real.sqrt (n : ℝ) := (div_lt_iff₀ hsq).mp hn
      have heq : 1 / (optQ n : ℝ) * ((1 - ε₂) / (8 * (optM n : ℝ))) =
          (1 - ε₂) / (8 * ((optQ n : ℝ) * (optM n : ℝ))) := by ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
  -- Family 2: Type II rectangles
  let R2 (n : ℕ) (k : Fin (optQ n * (2 * optM n))) : Rect :=
    if hn : 1 ≤ n then
      let ij := finProdFinEquiv.symm k
      rectTypeII ε₂ hε₂_lt1 n hn ij.1 ij.2
    else rectTypeIIIBot ε₂ (le_of_lt hε₂0)
  have hE2 := rect_family_counts_concentrate_aas hX (fun n ↦ optQ n * (2 * optM n)) R2
    (C_K := 2) (c_A := (1 - ε₂) * tspBeta / 80) (δ := ε₂)
    (by norm_num) (by positivity) hε₂0 hε₂1
    (by
      filter_upwards [tendsto_optQM_div_sqrt.eventually (gt_mem_nhds h5lt1),
        eventually_ge_atTop 1] with n hn hn1
      have hsq : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hlt := (div_lt_iff₀ hsq).mp hn
      push_cast; linarith)
    (by
      filter_upwards [eventually_ge_atTop 1, eventually_two_optM_optW_lt_optD] with n hn hmw k p hp
      simp only [R2, hn, ↓reduceDIte, Rect.mem_halfOpen_iff, rectTypeII_x0, rectTypeII_w,
        rectTypeII_y0, rectTypeII_h] at hp
      rw [mem_unitSquare_iff]
      set i := (finProdFinEquiv.symm k).1
      set j := (finProdFinEquiv.symm k).2
      have hD_pos : 0 < optD n := optD_pos n
      have hW_pos : 0 < optW n := optW_pos hn
      have hj_le : ((j.val : ℝ) + 1) * optW n ≤ optD n := by
        have hle : (j.val : ℝ) + 1 ≤ 2 * (optM n : ℝ) := by exact_mod_cast j.isLt
        exact (mul_le_mul_of_nonneg_right hle hW_pos.le).trans hmw.1.le
      have hi1 : ((i.val : ℝ) + 1) * optD n ≤ 1 := by
        rw [optD_eq]
        have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
        calc ((i.val : ℝ) + 1) * (1 / (optQ n : ℝ))
            ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)
          _ = 1 := by field_simp [hq.ne']
      exact ⟨⟨by linarith [hp.1.1, mul_nonneg (Nat.cast_nonneg i.val) hD_pos.le,
          mul_nonneg (Nat.cast_nonneg j.val) hW_pos.le], by linarith [hp.1.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn k
      simp only [R2, hn, ↓reduceDIte, Rect.area_eq, rectTypeII_w, rectTypeII_h, optW_eq]
      have hrew : (tspBeta / 10) / Real.sqrt (n : ℝ) * ((1 - ε₂) / 8) =
          (1 - ε₂) * tspBeta / 80 / Real.sqrt (n : ℝ) := by ring
      linarith)
  -- Family 3: Type III box rectangles
  let R3 (n : ℕ) (i : Fin (optQ n)) : Rect := rectTypeIIIBox ε₂ (by linarith) n i
  have hE3 := rect_family_counts_concentrate_aas hX optQ R3
    (C_K := 1) (c_A := (1 - ε₂) / 16) (δ := ε₂)
    zero_lt_one (by linarith) hε₂0 hε₂1
    (by
      filter_upwards [eventually_ge_atTop 16] with n hn
      have hqb := optQ_bounds hn
      have hq1 : (1 : ℝ) ≤ (optQ n : ℝ) := by exact_mod_cast optQ_pos n
      rw [one_mul]; nlinarith [hqb.2.2.1])
    (by
      filter_upwards [eventually_ge_atTop 1, eventually_two_optM_optW_lt_optD] with n hn hmw i p hp
      simp only [R3, Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
        rectTypeIIIBox_y0, rectTypeIIIBox_h] at hp
      rw [mem_unitSquare_iff]
      have hD_pos : 0 < optD n := optD_pos n
      have hW_pos : 0 < optW n := optW_pos hn
      have hi1 : ((i.val : ℝ) + 1) * optD n ≤ 1 := by
        rw [optD_eq]
        have hq : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
        calc ((i.val : ℝ) + 1) * (1 / (optQ n : ℝ))
            ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)
          _ = 1 := by field_simp [hq.ne']
      exact ⟨⟨by linarith [hp.1.1, mul_nonneg (Nat.cast_nonneg i.val) hD_pos.le,
          mul_nonneg (Nat.cast_nonneg (optM n)) hW_pos.le], by linarith [hp.1.2, hmw.2.2]⟩,
        ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 16, eventually_two_optM_optW_lt_optD] with n hn hmw i
      simp only [R3, Rect.area_eq, rectTypeIIIBox_w, rectTypeIIIBox_h]
      have hqb := optQ_bounds hn
      have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
      have h1 : 1 / Real.sqrt (n : ℝ) ≤ optD n := by
        rw [optD_eq]
        have hq1 : (1 : ℝ) ≤ (optQ n : ℝ) := by exact_mod_cast optQ_pos n
        exact div_le_div_of_nonneg_left zero_le_one hq_pos (by nlinarith [hqb.2.2.1])
      have h2 : (1 / 2 : ℝ) * (1 / Real.sqrt (n : ℝ)) ≤ optL n := by linarith [hmw.2.1]
      have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (1 - ε₂) / 8 by linarith)
      have hrew : (1 / 2 : ℝ) * (1 / Real.sqrt (n : ℝ)) * ((1 - ε₂) / 8) =
          (1 - ε₂) / 16 / Real.sqrt (n : ℝ) := by ring
      linarith)
  -- Family 4: Type III bottom rectangle
  let R4 (_ : ℕ) (_ : Fin 1) : Rect := rectTypeIIIBot ε₂ (le_of_lt hε₂0)
  have hE4 := rect_family_counts_concentrate_aas hX (fun _ ↦ 1) R4
    (C_K := 1) (c_A := 3 / 4) (δ := ε₂)
    zero_lt_one (by norm_num) hε₂0 hε₂1
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simpa using Real.sqrt_le_sqrt this
      simp [h1])
    (Eventually.of_forall fun _ _ p hp ↦ by
      simp only [R4, Rect.mem_halfOpen_iff, rectTypeIIIBot_x0, rectTypeIIIBot_w,
        rectTypeIIIBot_y0, rectTypeIIIBot_h] at hp
      rw [mem_unitSquare_iff]
      exact ⟨⟨hp.1.1, le_of_lt (by linarith [hp.1.2])⟩, ⟨hp.2.1, le_of_lt (by linarith [hp.2.2])⟩⟩)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn _
      simp only [R4, Rect.area_eq, rectTypeIIIBot_w, rectTypeIIIBot_h]
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        simpa using Real.sqrt_le_sqrt this
      have hdiv : (3 / 4 : ℝ) / Real.sqrt (n : ℝ) ≤ 3 / 4 := div_le_self (by norm_num) h1
      linarith)
  have hE1234 := ((hE1.1.inter₀ hE2.1 hE2.2).inter₀ hE3.1 hE3.2).inter₀ hE4.1 hE4.2
  have hnull1234 : ∀ n, NullMeasurableSet _ P := fun n ↦
    (((hE1.2 n).inter (hE2.2 n)).inter (hE3.2 n)).inter (hE4.2 n)
  have hset_eq : ∀ n,
      { ω |
        (∀ (i : Fin (optQ n)) (j : Fin (optM n)),
          let R := rectTypeI ε₂ hε₂_lt1 n i j;
          (1 - ε₂) * R.area * (n : ℝ) <
            (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
            (1 + ε₂) * R.area * (n : ℝ)) ∧
        (∀ (hn : 1 ≤ n) (i : Fin (optQ n)) (j : Fin (2 * optM n)),
          let R := rectTypeII ε₂ (by linarith) n hn i j;
          (1 - ε₂) * R.area * (n : ℝ) <
            (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
            (1 + ε₂) * R.area * (n : ℝ)) ∧
        (∀ (i : Fin (optQ n)),
          let R := rectTypeIIIBox ε₂ (by linarith) n i;
          (1 - ε₂) * R.area * (n : ℝ) <
            (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
            (1 + ε₂) * R.area * (n : ℝ)) ∧
        (let R := rectTypeIIIBot ε₂ (le_of_lt hε₂0);
          (1 - ε₂) * R.area * (n : ℝ) <
            (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) ∧
          (((sampleFinset X n ω).filter (· ∈ R.halfOpen)).card : ℝ) <
            (1 + ε₂) * R.area * (n : ℝ)) } =
      ((({ ω | ∀ k : Fin (optQ n * optM n),
            (1 - ε₂) * (R1 n k).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (· ∈ (R1 n k).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (· ∈ (R1 n k).halfOpen)).card : ℝ) <
              (1 + ε₂) * (R1 n k).area * (n : ℝ) } ∩
          { ω | ∀ k : Fin (optQ n * (2 * optM n)),
            (1 - ε₂) * (R2 n k).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (· ∈ (R2 n k).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (· ∈ (R2 n k).halfOpen)).card : ℝ) <
              (1 + ε₂) * (R2 n k).area * (n : ℝ) }) ∩
          { ω | ∀ i : Fin (optQ n),
            (1 - ε₂) * (R3 n i).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (· ∈ (R3 n i).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (· ∈ (R3 n i).halfOpen)).card : ℝ) <
              (1 + ε₂) * (R3 n i).area * (n : ℝ) }) ∩
          { ω | ∀ i : Fin 1,
            (1 - ε₂) * (R4 n i).area * (n : ℝ) <
              (((sampleFinset X n ω).filter (· ∈ (R4 n i).halfOpen)).card : ℝ) ∧
            (((sampleFinset X n ω).filter (· ∈ (R4 n i).halfOpen)).card : ℝ) <
              (1 + ε₂) * (R4 n i).area * (n : ℝ) }) := by
    intro n; ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨⟨fun k ↦ h1 _ _, fun k ↦ ?_⟩, h3⟩, fun _ ↦ h4⟩
      dsimp only [R2]; split_ifs with hn
      · exact h2 hn _ _
      · exact h4
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      refine ⟨fun i j ↦ ?_, fun hn i j ↦ ?_, h3, h4 ⟨0, zero_lt_one⟩⟩
      · simpa only [R1, Equiv.symm_apply_apply] using h1 (finProdFinEquiv (i, j))
      · have hk := h2 (finProdFinEquiv (i, j))
        simpa only [R2, hn, ↓reduceDIte, Equiv.symm_apply_apply] using hk
  refine ⟨?_, ?_⟩
  · simpa only [hset_eq] using hE1234
  · intro n; dsimp only; rw [hset_eq n]; exact hnull1234 n


/-- Deterministic TSP cost upper bound for the lower Type III rectangle via sub-grid stitching. -/
theorem opt_typeIII_bot_tsp_le
    {n : ℕ} (hn1 : 1 ≤ n) {ε ε₂ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : ε₂ = ε / 20)
    (V : Finset Plane)
    (hE_Bot :
      (1 - ε₂) * (rectTypeIIIBot ε₂ (by linarith)).area * (n : ℝ) <
        ((@Finset.filter Plane (· ∈ (rectTypeIIIBot ε₂ (by linarith)).halfOpen)
          (Classical.decPred _) V).card : ℝ))
    (hTBot :
      |∑ k : Fin (optQ n * optPBot ε₂ n),
          tspCost (@Finset.filter Plane (· ∈ (rectIIIBotCell ε₂ (by linarith) n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
            (Classical.decPred _) V) -
        tspBeta * Real.sqrt (optD n * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ))) *
          ∑ k : Fin (optQ n * optPBot ε₂ n),
            Real.sqrt ((@Finset.filter Plane (· ∈ (rectIIIBotCell ε₂ (by linarith) n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
              (Classical.decPred _) V).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ)) :
    let hε₂_nn : 0 ≤ ε₂ := by linarith
    let VBot : Finset Plane :=
      @Finset.filter Plane (· ∈ (rectTypeIIIBot ε₂ hε₂_nn).halfOpen) (Classical.decPred _) V
    let hBot : ℝ := ((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)
    tspCost VBot ≤
      (1 + ε) * tspBeta * (VBot.card : ℝ) / Real.sqrt (n : ℝ) + δ * Real.sqrt (n : ℝ) +
      (2 * (optQ n : ℝ) * (optPBot ε₂ n : ℝ) * (optD n + hBot) + 3 * (optQ n : ℝ) + 2) := by
  classical
  intro hε₂_nn VBot hBot
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hp_pos : (0 : ℝ) < (optPBot ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBot_pos ε₂ n)
  have hD_pos : 0 < optD n := optD_pos n
  let SBot (i : Fin (optQ n)) (j : Fin (optPBot ε₂ n)) : Finset Plane :=
    V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n i j).halfOpen)
  have hVBot_eq : VBot = Finset.univ.biUnion fun ij : Fin (optQ n) × Fin (optPBot ε₂ n) ↦
      SBot ij.1 ij.2 := by
    ext p
    simp only [VBot, SBot, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Prod.exists]
    constructor
    · rintro ⟨hpV, hpm⟩
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_x0, rectTypeIIIBot_w,
        rectTypeIIIBot_y0, rectTypeIIIBot_h] at hpm
      obtain ⟨i, hi⟩ := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (optQ_pos n)).mp
        ⟨hpm.1.1, by linarith [hpm.1.2]⟩
      obtain ⟨j, hj⟩ := (halfOpen_subdiv_mem_iff (a := 0) (L := (3 + ε₂) / 4)
        (by linarith) (optPBot_pos ε₂ n)).mp ⟨hpm.2.1, by linarith [hpm.2.2]⟩
      refine ⟨i, j, hpV, ?_⟩
      simp only [Rect.mem_halfOpen_iff, rectIIIBotCell_x0, rectIIIBotCell_w,
        rectIIIBotCell_y0, rectIIIBotCell_h, optD_eq]
      exact ⟨⟨by linarith [hi.1], by linarith [hi.2]⟩, ⟨by linarith [hj.1], by linarith [hj.2]⟩⟩
    · rintro ⟨i, j, hpV, hpm⟩
      simp only [Rect.mem_halfOpen_iff, rectIIIBotCell_x0, rectIIIBotCell_w,
        rectIIIBotCell_y0, rectIIIBotCell_h, optD_eq] at hpm
      have h1 := (halfOpen_subdiv_mem_iff (a := 0) (L := 1) zero_lt_one (optQ_pos n) (t := p 0)).mpr
        ⟨i, ⟨by linarith [hpm.1.1], by linarith [hpm.1.2]⟩⟩
      have h2 := (halfOpen_subdiv_mem_iff (a := 0) (L := (3 + ε₂) / 4)
        (by linarith) (optPBot_pos ε₂ n) (t := p 1)).mpr
        ⟨j, ⟨by linarith [hpm.2.1], by linarith [hpm.2.2]⟩⟩
      refine ⟨hpV, ?_⟩
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBot_x0, rectTypeIIIBot_w,
        rectTypeIIIBot_y0, rectTypeIIIBot_h]
      exact ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨h2.1, by linarith [h2.2]⟩⟩
  have hstitch := tspCost_grid_rects_stitch_le (optQ_pos n) (optPBot_pos ε₂ n)
    (rectIIIBotCell ε₂ hε₂_nn n) (W_max := optD n) (H_max := hBot)
    (fun i j ↦ by
      simp only [rectIIIBotCell_x0, rectIIIBotCell_y0]
      have hi : (i.val : ℝ) * optD n ≤ 1 := by
        rw [optD_eq]
        calc (i.val : ℝ) * (1 / (optQ n : ℝ))
            ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt i.isLt) (by positivity)
          _ = 1 := by field_simp [hq_pos.ne']
      have hj : (j.val : ℝ) * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)) ≤ 1 := by
        calc (j.val : ℝ) * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ))
            ≤ (optPBot ε₂ n : ℝ) * (((3 + ε₂) / 4) / (optPBot ε₂ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt j.isLt) (by positivity)
          _ = (3 + ε₂) / 4 := by field_simp [hp_pos.ne']
          _ ≤ 1 := by linarith
      exact ⟨⟨mul_nonneg (Nat.cast_nonneg _) hD_pos.le, hi⟩,
        ⟨mul_nonneg (Nat.cast_nonneg _) (by positivity), hj⟩⟩)
    (fun _ _ _ ↦ by simp only [rectIIIBotCell_x0])
    (fun _ j₁ j₂ hle ↦ by
      simp only [rectIIIBotCell_y0]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (by positivity))
    (fun _ _ ↦ ⟨by simp only [rectIIIBotCell_w, le_refl],
      by simp only [rectIIIBotCell_h, hBot, le_refl]⟩)
    SBot (fun i j x hx ↦ Rect.halfOpen_subset_toSet _ (Finset.mem_filter.mp hx).2)
  rw [← hVBot_eq] at hstitch
  have hsum_tsp : ∑ i : Fin (optQ n), ∑ j : Fin (optPBot ε₂ n), tspCost (SBot i j) =
      ∑ k : Fin (optQ n * optPBot ε₂ n),
        tspCost (V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) := by
    rw [← Fintype.sum_prod_type
      (f := fun ij : Fin (optQ n) × Fin (optPBot ε₂ n) ↦ tspCost (SBot ij.1 ij.2)),
      ← Fintype.sum_equiv finProdFinEquiv
        (fun ij : Fin (optQ n) × Fin (optPBot ε₂ n) ↦ tspCost (SBot ij.1 ij.2)) _
        (fun _ ↦ by simp [SBot])]
  have hsum_card : ∑ k : Fin (optQ n * optPBot ε₂ n),
      ((V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ) =
      (VBot.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (optQ n * optPBot ε₂ n)))
        (fun k ↦ V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact Set.disjoint_left.mp (rectIIIBotCell_halfOpen_disjoint hε₂_nn n
        (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
        (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have heq : VBot = Finset.univ.biUnion fun k : Fin (optQ n * optPBot ε₂ n) ↦
        V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen) := by
      rw [hVBot_eq]; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ij, h⟩ ↦ ⟨finProdFinEquiv ij, by simpa [SBot] using h⟩,
        fun ⟨k, h⟩ ↦ ⟨finProdFinEquiv.symm k, h⟩⟩
    rw [heq, Finset.card_biUnion hdisj]; push_cast; rfl
  have hM_le : ((optQ n * optPBot ε₂ n : ℕ) : ℝ) * (optD n * hBot) ≤
      (VBot.card : ℝ) / ((1 - ε₂) * (n : ℝ)) := by
    have hM_eq : ((optQ n * optPBot ε₂ n : ℕ) : ℝ) * (optD n * hBot) =
        (rectTypeIIIBot ε₂ hε₂_nn).area := by
      simp only [Rect.area_eq, rectTypeIIIBot_w, rectTypeIIIBot_h, hBot, optD_eq]
      push_cast; field_simp [hq_pos.ne', hp_pos.ne']
    have h1m_pos : 0 < (1 - ε₂) * (n : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hn1)
    rw [hM_eq, le_div_iff₀ h1m_pos]
    linarith [hE_Bot]
  have hcs := sqrt_area_sum_sqrt_card_le hn1
    (Nat.cast_nonneg _) hε0 hε1 hε₂ _ (fun _ ↦ Nat.cast_nonneg _) hsum_card hM_le
  have hTBot_hi := (abs_le.mp hTBot).2
  have hmul := mul_le_mul_of_nonneg_left hcs hbeta_pos.le
  linarith only [hstitch, hsum_tsp, hTBot_hi, hmul,
    show tspBeta * ((1 + ε) * (VBot.card : ℝ) / Real.sqrt (n : ℝ)) =
      (1 + ε) * tspBeta * (VBot.card : ℝ) / Real.sqrt (n : ℝ) by ring,
    show tspBeta * (Real.sqrt (optD n * hBot) *
        ∑ k : Fin (optQ n * optPBot ε₂ n),
          Real.sqrt ((V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ)) =
      tspBeta * Real.sqrt (optD n * hBot) *
        ∑ k : Fin (optQ n * optPBot ε₂ n),
          Real.sqrt ((V.filter (· ∈ (rectIIIBotCell ε₂ hε₂_nn n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ) by ring]

/-- Deterministic TSP cost upper bound for the box Type III union via sub-grid stitching. -/
theorem opt_typeIII_box_tsp_le
    {n : ℕ} (hn1 : 1 ≤ n) {ε ε₂ δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hε₂ : ε₂ = ε / 20)
    (hmw : 2 * (optM n : ℝ) * optW n < optD n)
    (hL_eq : optL n = optD n - 2 * (optM n : ℝ) * optW n)
    (V : Finset Plane)
    (hE_Box : ∀ i : Fin (optQ n),
      (1 - ε₂) * (rectTypeIIIBox ε₂ (by linarith) n i).area * (n : ℝ) <
        ((@Finset.filter Plane (· ∈ (rectTypeIIIBox ε₂ (by linarith) n i).halfOpen)
          (Classical.decPred _) V).card : ℝ))
    (hTBox :
      |∑ k : Fin (optQ n * optPBox ε₂ n),
          tspCost (@Finset.filter Plane (· ∈ (rectIIIBoxCell ε₂ (by linarith) n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
            (Classical.decPred _) V) -
        tspBeta * Real.sqrt (optL n * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ))) *
          ∑ k : Fin (optQ n * optPBox ε₂ n),
            Real.sqrt ((@Finset.filter Plane (· ∈ (rectIIIBoxCell ε₂ (by linarith) n
              (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)
              (Classical.decPred _) V).card : ℝ)| ≤
        δ * Real.sqrt (n : ℝ)) :
    let hε₂_lt1 : ε₂ < 1 := by linarith
    let VBoxAll : Finset Plane := Finset.univ.biUnion fun i : Fin (optQ n) ↦
      @Finset.filter Plane (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)
        (Classical.decPred _) V
    let hBox : ℝ := ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)
    tspCost VBoxAll ≤
      (1 + ε) * tspBeta * (VBoxAll.card : ℝ) / Real.sqrt (n : ℝ) + δ * Real.sqrt (n : ℝ) +
      (2 * (optQ n : ℝ) * (optPBox ε₂ n : ℝ) * (optL n + hBox) + 3 * (optQ n : ℝ) + 2) := by
  classical
  intro hε₂_lt1 VBoxAll hBox
  have hbeta_pos : 0 < tspBeta := lt_trans (by rw [betaLower_eq]; norm_num) betaLower_lt_tspBeta
  have hq_pos : (0 : ℝ) < (optQ n : ℝ) := Nat.cast_pos.mpr (optQ_pos n)
  have hp_pos : (0 : ℝ) < (optPBox ε₂ n : ℝ) := Nat.cast_pos.mpr (optPBox_pos ε₂ n)
  have hD_pos : 0 < optD n := optD_pos n
  have hW_pos : 0 < optW n := optW_pos hn1
  have hL_pos : 0 < optL n := by linarith
  let SBox (i : Fin (optQ n)) (j : Fin (optPBox ε₂ n)) : Finset Plane :=
    V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n i j).halfOpen)
  have hVBox_eq : VBoxAll = Finset.univ.biUnion fun ij : Fin (optQ n) × Fin (optPBox ε₂ n) ↦
      SBox ij.1 ij.2 := by
    ext p
    simp only [VBoxAll, SBox, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_filter, Prod.exists]
    constructor
    · rintro ⟨i, hpV, hpm⟩
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
        rectTypeIIIBox_y0, rectTypeIIIBox_h] at hpm
      obtain ⟨j, hj⟩ := (halfOpen_subdiv_mem_iff (a := (3 + ε₂) / 4) (L := (1 - ε₂) / 8)
        (by linarith) (optPBox_pos ε₂ n)).mp ⟨hpm.2.1, by linarith [hpm.2.2]⟩
      refine ⟨i, j, hpV, ?_⟩
      simp only [Rect.mem_halfOpen_iff, rectIIIBoxCell_x0, rectIIIBoxCell_w,
        rectIIIBoxCell_y0, rectIIIBoxCell_h]
      exact ⟨hpm.1, ⟨hj.1, by linarith [hj.2]⟩⟩
    · rintro ⟨i, j, hpV, hpm⟩
      simp only [Rect.mem_halfOpen_iff, rectIIIBoxCell_x0, rectIIIBoxCell_w,
        rectIIIBoxCell_y0, rectIIIBoxCell_h] at hpm
      have h2 := (halfOpen_subdiv_mem_iff (a := (3 + ε₂) / 4) (L := (1 - ε₂) / 8)
        (by linarith) (optPBox_pos ε₂ n)).mpr ⟨j, ⟨hpm.2.1, by linarith [hpm.2.2]⟩⟩
      refine ⟨i, hpV, ?_⟩
      simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
        rectTypeIIIBox_y0, rectTypeIIIBox_h]
      exact ⟨hpm.1, ⟨h2.1, by linarith [h2.2]⟩⟩
  have hstitch := tspCost_grid_rects_stitch_le (optQ_pos n) (optPBox_pos ε₂ n)
    (rectIIIBoxCell ε₂ hε₂_lt1 n) (W_max := optL n) (H_max := hBox)
    (fun i j ↦ by
      simp only [rectIIIBoxCell_x0, rectIIIBoxCell_y0]
      have hi1 : ((i.val : ℝ) + 1) * optD n ≤ 1 := by
        rw [optD_eq]
        calc ((i.val : ℝ) + 1) * (1 / (optQ n : ℝ))
            ≤ (optQ n : ℝ) * (1 / (optQ n : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) (by positivity)
          _ = 1 := by field_simp [hq_pos.ne']
      have hj : (3 + ε₂) / 4 + (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) ≤ 1 := by
        have hmul : (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) ≤ (1 - ε₂) / 8 := by
          calc (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ))
              ≤ (optPBox ε₂ n : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt j.isLt) (by positivity)
            _ = (1 - ε₂) / 8 := by field_simp [hp_pos.ne']
        linarith
      have hstep_nn : 0 ≤ ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ) :=
        div_nonneg (by linarith) hp_pos.le
      have hj0 : 0 ≤ (j.val : ℝ) * (((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg _) hstep_nn
      exact ⟨⟨by linarith [mul_nonneg (Nat.cast_nonneg i.val) hD_pos.le,
          mul_nonneg (Nat.cast_nonneg (optM n)) hW_pos.le], by linarith [hmw]⟩,
        ⟨by linarith, hj⟩⟩)
    (fun _ _ _ ↦ by simp only [rectIIIBoxCell_x0])
    (fun _ j₁ j₂ hle ↦ by
      simp only [rectIIIBoxCell_y0]
      have hstep_nn : 0 ≤ ((1 - ε₂) / 8) / (optPBox ε₂ n : ℝ) :=
        div_nonneg (by linarith) hp_pos.le
      linarith [mul_le_mul_of_nonneg_right
        (show (j₁.val : ℝ) ≤ (j₂.val : ℝ) by exact_mod_cast hle) hstep_nn])
    (fun _ _ ↦ ⟨by simp only [rectIIIBoxCell_w, le_refl],
      by simp only [rectIIIBoxCell_h, hBox, le_refl]⟩)
    SBox (fun i j x hx ↦ Rect.halfOpen_subset_toSet _ (Finset.mem_filter.mp hx).2)
  rw [← hVBox_eq] at hstitch
  have hsum_tsp : ∑ i : Fin (optQ n), ∑ j : Fin (optPBox ε₂ n), tspCost (SBox i j) =
      ∑ k : Fin (optQ n * optPBox ε₂ n),
        tspCost (V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) := by
    rw [← Fintype.sum_prod_type
      (f := fun ij : Fin (optQ n) × Fin (optPBox ε₂ n) ↦ tspCost (SBox ij.1 ij.2)),
      ← Fintype.sum_equiv finProdFinEquiv
        (fun ij : Fin (optQ n) × Fin (optPBox ε₂ n) ↦ tspCost (SBox ij.1 ij.2)) _
        (fun _ ↦ by simp [SBox])]
  have hVBox_card : VBoxAll.card = ∑ i : Fin (optQ n),
      (V.filter (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)).card := by
    refine Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ ?_
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2; have h2 := (Finset.mem_filter.mp hp2).2
    simp only [Rect.mem_halfOpen_iff, rectTypeIIIBox_x0, rectTypeIIIBox_w,
      rectTypeIIIBox_y0, rectTypeIIIBox_h] at h1 h2
    have hd := halfOpen_subdiv_disjoint (a := 0) (L := 1) zero_lt_one (optQ_pos n) hne
    have hrew : (1 : ℝ) / (optQ n : ℝ) = optD n := by rw [optD_eq]
    rw [hrew] at hd
    have hmw_nn : 0 ≤ 2 * (optM n : ℝ) * optW n := by positivity
    exact Set.disjoint_left.mp hd
      (show p 0 ∈ _ from ⟨by linarith [h1.1.1], by linarith [h1.1.2, hL_eq]⟩)
      ⟨by linarith [h2.1.1], by linarith [h2.1.2, hL_eq]⟩
  have hsum_card : ∑ k : Fin (optQ n * optPBox ε₂ n),
      ((V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
        (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ) =
      (VBoxAll.card : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (optQ n * optPBox ε₂ n)))
        (fun k ↦ V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
      exact Set.disjoint_left.mp (rectIIIBoxCell_halfOpen_disjoint hε₂_lt1 hn1 hL_eq
        (fun h ↦ hne (finProdFinEquiv.symm.injective h)))
        (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
    have heq : VBoxAll = Finset.univ.biUnion fun k : Fin (optQ n * optPBox ε₂ n) ↦
        V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
          (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen) := by
      rw [hVBox_eq]; ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨fun ⟨ij, h⟩ ↦ ⟨finProdFinEquiv ij, by simpa [SBox] using h⟩,
        fun ⟨k, h⟩ ↦ ⟨finProdFinEquiv.symm k, h⟩⟩
    rw [heq, Finset.card_biUnion hdisj]; push_cast; rfl
  have hM_le : ((optQ n * optPBox ε₂ n : ℕ) : ℝ) * (optL n * hBox) ≤
      (VBoxAll.card : ℝ) / ((1 - ε₂) * (n : ℝ)) := by
    have h1 : ∑ i : Fin (optQ n), (1 - ε₂) * (rectTypeIIIBox ε₂ hε₂_lt1 n i).area * (n : ℝ) ≤
        ∑ i : Fin (optQ n),
          ((V.filter (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)).card : ℝ) :=
      Finset.sum_le_sum fun i _ ↦ le_of_lt (hE_Box i)
    have harea : ∀ i : Fin (optQ n), (rectTypeIIIBox ε₂ hε₂_lt1 n i).area =
        optL n * ((1 - ε₂) / 8) := fun _ ↦ by
      simp only [Rect.area_eq, rectTypeIIIBox_w, rectTypeIIIBox_h]
    simp_rw [harea] at h1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hVc : ∑ i : Fin (optQ n),
        ((V.filter (· ∈ (rectTypeIIIBox ε₂ hε₂_lt1 n i).halfOpen)).card : ℝ) =
        (VBoxAll.card : ℝ) := by rw [hVBox_card]; push_cast; rfl
    rw [hVc] at h1
    have hM_eq : ((optQ n * optPBox ε₂ n : ℕ) : ℝ) * (optL n * hBox) =
        (optQ n : ℝ) * (optL n * ((1 - ε₂) / 8)) := by
      dsimp only [hBox]; push_cast; field_simp [hp_pos.ne']
    have h1m_pos : 0 < (1 - ε₂) * (n : ℝ) := mul_pos (by linarith) (Nat.cast_pos.mpr hn1)
    rw [hM_eq, le_div_iff₀ h1m_pos]
    linarith
  have hcs := sqrt_area_sum_sqrt_card_le hn1
    (Nat.cast_nonneg _) hε0 hε1 hε₂ _ (fun _ ↦ Nat.cast_nonneg _) hsum_card hM_le
  have hTBox_hi := (abs_le.mp hTBox).2
  have hmul := mul_le_mul_of_nonneg_left hcs hbeta_pos.le
  linarith only [hstitch, hsum_tsp, hTBox_hi, hmul,
    show tspBeta * ((1 + ε) * (VBoxAll.card : ℝ) / Real.sqrt (n : ℝ)) =
      (1 + ε) * tspBeta * (VBoxAll.card : ℝ) / Real.sqrt (n : ℝ) by ring,
    show tspBeta * (Real.sqrt (optL n * hBox) *
        ∑ k : Fin (optQ n * optPBox ε₂ n),
          Real.sqrt ((V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ)) =
      tspBeta * Real.sqrt (optL n * hBox) *
        ∑ k : Fin (optQ n * optPBox ε₂ n),
          Real.sqrt ((V.filter (· ∈ (rectIIIBoxCell ε₂ hε₂_lt1 n
            (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).halfOpen)).card : ℝ) by ring]

/-- Sum of depot distances over the `(q, m)` paired Type I + twin Type II blocks equals the sum
over `VI ∪ VII`. -/
theorem opt_mix_sum_dist_eq
    {n : ℕ} (hn1 : 1 ≤ n) {ε₂ : ℝ} (hε₂_lt1 : ε₂ < 1)
    (hmw : 2 * (optM n : ℝ) * optW n < optD n) (V : Finset Plane) :
    let VA (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane :=
      @Finset.filter Plane (· ∈ (rectTypeI ε₂ hε₂_lt1 n i j).halfOpen) (Classical.decPred _) V
    let VB (i : Fin (optQ n)) (j : Fin (2 * optM n)) : Finset Plane :=
      @Finset.filter Plane (· ∈ (rectTypeII ε₂ hε₂_lt1 n hn1 i j).halfOpen)
        (Classical.decPred _) V
    let Vmix (i : Fin (optQ n)) (j : Fin (optM n)) : Finset Plane :=
      VA i j ∪ VB i ⟨2 * j.val, by omega⟩ ∪ VB i ⟨2 * j.val + 1, by omega⟩
    let VI : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * optM n) ↦
      VA (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    let VII : Finset Plane := Finset.univ.biUnion fun k : Fin (optQ n * (2 * optM n)) ↦
      VB (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    ∑ i : Fin (optQ n), ∑ j : Fin (optM n), ∑ x ∈ Vmix i j, dist depotLower x =
      ∑ x ∈ VI ∪ VII, dist depotLower x := by
  classical
  intro VA VB Vmix VI VII
  have hH_pos : 0 < optH ε₂ n := optH_pos hε₂_lt1 n
  have hdisj_mix : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (Fin (optQ n) × Fin (optM n))))
      (fun ij : Fin (optQ n) × Fin (optM n) ↦ Vmix ij.1 ij.2) := by
    intro ij1 _ ij2 _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro p hp1 hp2
    have hAB : ∀ (i1 i2 : Fin (optQ n)) (j1 : Fin (optM n)) (j2 : Fin (2 * optM n)),
        p ∈ VA i1 j1 → p ∈ VB i2 j2 → False := fun _ _ j1 _ ha hb ↦ by
      have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
      simp only [Rect.mem_halfOpen_iff, rectTypeI_y0, rectTypeI_h, rectTypeII_y0,
        rectTypeII_h] at ha' hb'
      linarith [ha'.2.1, hb'.2.2, mul_nonneg (Nat.cast_nonneg j1.val) hH_pos.le]
    have hm1 : p ∈ VA ij1.1 ij1.2 ∨ p ∈ VB ij1.1 ⟨2 * ij1.2.val, by omega⟩ ∨
        p ∈ VB ij1.1 ⟨2 * ij1.2.val + 1, by omega⟩ := by
      rcases Finset.mem_union.mp hp1 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    have hm2 : p ∈ VA ij2.1 ij2.2 ∨ p ∈ VB ij2.1 ⟨2 * ij2.2.val, by omega⟩ ∨
        p ∈ VB ij2.1 ⟨2 * ij2.2.val + 1, by omega⟩ := by
      rcases Finset.mem_union.mp hp2 with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
    · exact Set.disjoint_left.mp (rectTypeI_halfOpen_disjoint hε₂_lt1 n hne)
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact hAB _ _ _ _ h1 h2
    · exact hAB _ _ _ _ h1 h2
    · exact hAB _ _ _ _ h2 h1
    · exact Set.disjoint_left.mp (rectTypeII_halfOpen_disjoint hε₂_lt1 hn1 hmw
        (fun h ↦ hne (Prod.ext (Prod.mk.inj h).1 (Fin.ext (by
          have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega)))))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Set.disjoint_left.mp (rectTypeII_halfOpen_disjoint hε₂_lt1 hn1 hmw
        (a := (ij1.1, ⟨2 * ij1.2.val, by omega⟩)) (b := (ij2.1, ⟨2 * ij2.2.val + 1, by omega⟩))
        (fun h ↦ by have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact hAB _ _ _ _ h2 h1
    · exact Set.disjoint_left.mp (rectTypeII_halfOpen_disjoint hε₂_lt1 hn1 hmw
        (a := (ij1.1, ⟨2 * ij1.2.val + 1, by omega⟩)) (b := (ij2.1, ⟨2 * ij2.2.val, by omega⟩))
        (fun h ↦ by have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    · exact Set.disjoint_left.mp (rectTypeII_halfOpen_disjoint hε₂_lt1 hn1 hmw
        (fun h ↦ hne (Prod.ext (Prod.mk.inj h).1 (Fin.ext (by
          have := congrArg Fin.val (Prod.mk.inj h).2; dsimp at this; omega)))))
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion_mix : (Finset.univ.biUnion fun ij : Fin (optQ n) × Fin (optM n) ↦
      Vmix ij.1 ij.2) = VI ∪ VII := by
    ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨⟨i, j⟩, hp⟩
      rcases Finset.mem_union.mp hp with hp12 | hp3
      · rcases Finset.mem_union.mp hp12 with hp1 | hp2
        · left; exact Finset.mem_biUnion.mpr
            ⟨finProdFinEquiv (i, j), Finset.mem_univ _, by simpa [VA] using hp1⟩
        · right; exact Finset.mem_biUnion.mpr
            ⟨finProdFinEquiv (i, ⟨2 * j.val, by omega⟩), Finset.mem_univ _,
              by simpa [VB] using hp2⟩
      · right; exact Finset.mem_biUnion.mpr
          ⟨finProdFinEquiv (i, ⟨2 * j.val + 1, by omega⟩), Finset.mem_univ _,
            by simpa [VB] using hp3⟩
    · rintro (hp1 | hp2)
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp1
        exact ⟨finProdFinEquiv.symm k, Finset.mem_union_left _ (Finset.mem_union_left _ hk)⟩
      · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp2
        set i := (finProdFinEquiv.symm k).1; set j := (finProdFinEquiv.symm k).2
        set j0 : Fin (optM n) := ⟨j.val / 2, by omega⟩
        refine ⟨(i, j0), ?_⟩
        rcases Nat.even_or_odd j.val with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hjeq : (⟨2 * j0.val, by omega⟩ : Fin (2 * optM n)) = j :=
            Fin.ext (by dsimp [j0]; omega)
          refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          rwa [hjeq]
        · have hjeq : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * optM n)) = j :=
            Fin.ext (by dsimp [j0]; omega)
          refine Finset.mem_union_right _ ?_
          rwa [hjeq]
  rw [← hunion_mix, Finset.sum_biUnion hdisj_mix, Fintype.sum_prod_type]


end LowerBoundOPTDecomp

end Papers.arxiv_2109_06958
