module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, "Distance signless
   Laplacian spectral radius and perfect matching in graphs and bipartite graphs",
   arXiv:2104.01288, https://arxiv.org/abs/2104.01288. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01288.ClusterJoinBasic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Cluster-Join Spectral Comparisons and General-Graph Threshold

This module completes Section 3 of Chang Liu and Jianping Li, *Distance signless Laplacian spectral
radius and perfect matching in graphs and bipartite graphs* (`arXiv:2104.01288`), proving the
Rayleigh transfer `ρ_Q(G'') ≤ ρ_Q(G')`, the strict subgraph comparison `ρ_Q(G''') < ρ_Q(G'')`, and
the unified lower bound `matchingThreshold n ≤ ρ_Q(clusterJoin s a)`. It publicly re-exports
`Papers.arxiv_2104_01288.ClusterJoinBasic`.

## Main declarations

- **Rayleigh transfer (`G''` to `G'`)**:
  `distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin`,
  `clusterJoinIsoDoublePrimeGraph`,
  `distSignlessLapSpectralRadius_doublePrimeGraph_eq_clusterJoin`,
  `distSignlessLapSpectralRadius_doublePrimeGraph_le_clusterJoin`.
- **Subgraph reduction (`G'''` to `G''`) and general-graph threshold**:
  `distSignlessLapSpectralRadius_triplePrimeGraph_lt_doublePrimeGraph`,
  `distSignlessLapSpectralRadius_triplePrimeGraph_le_doublePrimeGraph`,
  `matchingThreshold_le_distSignlessLapSpectralRadius_clusterJoin`.

## Source correspondence

Corresponds to the Section 3 spectral comparisons in the proof of `` of
`main.tex`:
- Perron-vector symmetry and Rayleigh transfer `η₁(G'') < η₁(G')` for `n₂ ≥ 3` (with isomorphism
  for `n₂ = 1`): `distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin`,
  `clusterJoinIsoDoublePrimeGraph`,
  `distSignlessLapSpectralRadius_doublePrimeGraph_le_clusterJoin`.
- Strict spanning-subgraph reduction `η₁(G''') < η₁(G'')` when `q > s + 2`:
  `distSignlessLapSpectralRadius_triplePrimeGraph_lt_doublePrimeGraph`,
  `distSignlessLapSpectralRadius_triplePrimeGraph_le_doublePrimeGraph`.
- Final threshold comparison `min{θ(n), κ'(n)} ≤ η₁(G')`:
  `matchingThreshold_le_distSignlessLapSpectralRadius_clusterJoin`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2104_01288

open SimpleGraph

/-! ### 4. Perron Vector Symmetry on `doublePrimeGraph` and Rayleigh Transfer (`G''` to `G'`) -/

section RayleighTransfer

private lemma sigma_doublePrime_ext {n s q : ℕ} {i j : Fin q}
    {x : Fin (doublePrimeSizes n s q i)} {y : Fin (doublePrimeSizes n s q j)}
    (h1 : i.1 = j.1) (h2 : x.1 = y.1) :
    (⟨i, x⟩ : Σ k : Fin q, Fin (doublePrimeSizes n s q k)) = ⟨j, y⟩ := by
  obtain rfl : i = j := Fin.ext h1
  exact Sigma.ext rfl (heq_of_eq (Fin.ext h2))

private lemma areTwins_doublePrimeGraph_block0 {n s q : ℕ} {i j : Fin q}
    (hi : i.1 ≠ 0) (hj : j.1 ≠ 0) (x : Fin (doublePrimeSizes n s q i))
    (y : Fin (doublePrimeSizes n s q j)) :
    AreTwins (doublePrimeGraph n s q) (.inr ⟨i, x⟩) (.inr ⟨j, y⟩) := by
  intro w hwu hwv
  cases w with
  | inl u => rw [doublePrimeGraph_def]; simp
  | inr z =>
      rcases z with ⟨k, z₀⟩
      have hki : k ≠ i := fun h ↦ by
        subst h
        have hz1 := Nat.lt_of_lt_of_eq z₀.2 (doublePrimeSizes_of_ne_zero n s q hi)
        have hx1 := Nat.lt_of_lt_of_eq x.2 (doublePrimeSizes_of_ne_zero n s q hi)
        exact hwu (congrArg Sum.inr (sigma_doublePrime_ext rfl (by omega)))
      have hkj : k ≠ j := fun h ↦ by
        subst h
        have hz1 := Nat.lt_of_lt_of_eq z₀.2 (doublePrimeSizes_of_ne_zero n s q hj)
        have hy1 := Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_of_ne_zero n s q hj)
        exact hwv (congrArg Sum.inr (sigma_doublePrime_ext rfl (by omega)))
      rw [doublePrimeGraph_def]
      simp [hki.symm, hkj.symm]

private lemma areTwins_doublePrimeGraph_block1 {n s q : ℕ} {i j : Fin q}
    (hi : i.1 = 0) (hj : j.1 = 0) (x : Fin (doublePrimeSizes n s q i))
    (y : Fin (doublePrimeSizes n s q j)) :
    AreTwins (doublePrimeGraph n s q) (.inr ⟨i, x⟩) (.inr ⟨j, y⟩) := by
  have hij : i = j := Fin.ext (hi.trans hj.symm)
  intro w hwu hwv
  cases w with
  | inl u => rw [doublePrimeGraph_def]; simp
  | inr z =>
      rcases z with ⟨k, z₀⟩
      by_cases hki : i = k
      · have hzx : (⟨i, x⟩ : Σ m : Fin q, Fin (doublePrimeSizes n s q m)) ≠ ⟨k, z₀⟩ :=
          fun h ↦ hwu (congrArg Sum.inr h.symm)
        have hzy : (⟨j, y⟩ : Σ m : Fin q, Fin (doublePrimeSizes n s q m)) ≠ ⟨k, z₀⟩ :=
          fun h ↦ hwv (congrArg Sum.inr h.symm)
        have hkj : j = k := hij.symm.trans hki
        rw [doublePrimeGraph_def]
        simp [hki, hkj, hzx, hzy]
      · have hkj : j ≠ k := fun h ↦ hki (hij.trans h)
        rw [doublePrimeGraph_def]; simp [hki, hkj]

private lemma areTwins_doublePrimeGraph_block2 {n s q : ℕ} (u v : Fin s) :
    AreTwins (doublePrimeGraph n s q) (.inl u) (.inl v) := by
  intro w hwu hwv
  cases w with
  | inl z =>
      have huz : u ≠ z := fun h ↦ hwu (congrArg Sum.inl h.symm)
      have hvz : v ≠ z := fun h ↦ hwv (congrArg Sum.inl h.symm)
      rw [doublePrimeGraph_def]; simp [huz, hvz]
  | inr z => rw [doublePrimeGraph_def]; simp

private lemma doublePrimeGraph_perronVec_eq_block {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q) :
    let hG := connected_doublePrimeGraph (n := n) (q := q) hs
    let v₀ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
      .inr ⟨⟨1, by omega⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩
    let v₁ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
      .inr ⟨⟨0, by omega⟩, ⟨0, by rw [doublePrimeSizes_zero]; omega⟩⟩
    let v₂ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) := .inl ⟨0, hs⟩
    ∀ w : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i),
      hG.distSignlessLapPerronVec w =
        match doublePrimePartition n s q w with
        | 0 => hG.distSignlessLapPerronVec v₀
        | 1 => hG.distSignlessLapPerronVec v₁
        | 2 => hG.distSignlessLapPerronVec v₂ := by
  intro hG v₀ v₁ v₂ w
  cases w with
  | inl u =>
      rw [doublePrimePartition_def]
      exact Connected.distSignlessLapPerronVec_eq_of_twins hG
        (areTwins_doublePrimeGraph_block2 u ⟨0, hs⟩)
  | inr z =>
      rcases z with ⟨i, x⟩
      by_cases hi : i.1 = 0
      · rw [doublePrimePartition_def]
        dsimp only
        simp only [hi, ↓reduceIte]
        exact Connected.distSignlessLapPerronVec_eq_of_twins hG
          (areTwins_doublePrimeGraph_block1 hi rfl x
            ⟨0, by rw [doublePrimeSizes_zero]; omega⟩)
      · rw [doublePrimePartition_def]
        dsimp only
        simp only [hi, ↓reduceIte]
        exact Connected.distSignlessLapPerronVec_eq_of_twins hG
          (areTwins_doublePrimeGraph_block0 hi (by simp) x
            ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩)

private lemma doublePrimeGraph_perronVec_sum_relation {n s q : ℕ} (hs : 1 ≤ s) (hq : 2 ≤ q)
    (hn : s + q ≤ n) :
    let hG := connected_doublePrimeGraph (n := n) (q := q) hs
    let η := (doublePrimeGraph n s q).distSignlessLapSpectralRadius
    let x₁ := hG.distSignlessLapPerronVec
      (.inr ⟨⟨1, by omega⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩)
    let x₂ := hG.distSignlessLapPerronVec
      (.inr ⟨⟨0, by omega⟩, ⟨0, by rw [doublePrimeSizes_zero]; omega⟩⟩)
    (η + 4 + (s : ℝ) - 2 * n) * (x₁ + x₂) = 2 * (η + 4 - n - q) * x₂ := by
  classical
  intro hG η x₁ x₂
  let v₀ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
    .inr ⟨⟨1, by omega⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩
  let v₁ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
    .inr ⟨⟨0, by omega⟩, ⟨0, by rw [doublePrimeSizes_zero]; omega⟩⟩
  let v₂ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) := .inl ⟨0, hs⟩
  let x₃ := hG.distSignlessLapPerronVec v₂
  let f : Fin 3 → ℝ := ![x₁, x₂, x₃]
  have hconst : hG.distSignlessLapPerronVec = f ∘ doublePrimePartition n s q := by
    ext w
    rw [doublePrimeGraph_perronVec_eq_block hs hq w]
    simp only [Function.comp_apply]
    generalize doublePrimePartition n s q w = b
    fin_cases b <;> rfl
  have heq := isEquitablePartition_doublePrimeGraph hs hq hn
  have heig := hG.distSignlessLapMatrix_mulVec_perronVec
  rw [hconst, heq.mulVec_comp f] at heig
  have hrow0 := congrFun heig v₀
  have hrow1 := congrFun heig v₁
  have hπ0 : doublePrimePartition n s q v₀ = 0 := by rw [doublePrimePartition_def]; rfl
  have hπ1 : doublePrimePartition n s q v₁ = 1 := by rw [doublePrimePartition_def]; rfl
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, hπ0, hπ1,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, doublePrimeQuotient_apply] at hrow0 hrow1
  dsimp [f] at hrow0 hrow1
  change (2 * (n : ℝ) - s + 2 * q - 6) * x₁ + 2 * ((n : ℝ) - s - q + 1) * x₂ + (s : ℝ) * x₃ =
      η * x₁ at hrow0
  change 2 * ((q : ℝ) - 1) * x₁ + (2 * (n : ℝ) - s - 2) * x₂ + (s : ℝ) * x₃ = η * x₂ at hrow1
  linear_combination -hrow0 + hrow1

private lemma doublePrimeGraph_ratio_sq_lt {n s q : ℕ} (hs : 1 ≤ s) (hq : s + 2 ≤ q)
    (hn : s + q + 4 ≤ n) :
    let η := (doublePrimeGraph n s q).distSignlessLapSpectralRadius
    0 < η + 4 + (s : ℝ) - 2 * n ∧
      2 * ((η + 4 - (n : ℝ) - q) / (η + 4 + (s : ℝ) - 2 * n)) ^ 2 <
        (n : ℝ) - s - q + 2 := by
  intro η
  set m : ℕ := n - s - q
  have hm0 : 0 < m := by omega
  have hnsqm : (n : ℝ) = (s : ℝ) + q + m := by exact_mod_cast (by omega : n = s + q + m)
  set t : ℝ := Real.sqrt (((m : ℝ) + 2) / 2)
  have ht_sq : t ^ 2 = ((m : ℝ) + 2) / 2 := Real.sq_sqrt (by positivity)
  have ht_gt : 1 < t := by
    have hmR : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
    have : 1 < t ^ 2 := by linarith
    nlinarith [Real.sqrt_nonneg (((m : ℝ) + 2) / 2)]
  have hr_pos : 0 < rLower m := by rw [rLower_eq hm0]; linarith
  have hη_gt : 2 * (n : ℝ) - s - 4 + rLower m < η :=
    rLower_lt_distSignlessLapSpectralRadius_doublePrimeGraph hs hq hn
  set D : ℝ := η + 4 + (s : ℝ) - 2 * n
  have hD_gt_r : rLower m < D := by dsimp [D]; linarith
  have hD_pos : 0 < D := lt_trans hr_pos hD_gt_r
  refine ⟨hD_pos, ?_⟩
  have hdiv_lt : (m : ℝ) / D < t - 1 := by
    have h1 : (m : ℝ) / D < (m : ℝ) / rLower m :=
      div_lt_div_of_pos_left (Nat.cast_pos.mpr hm0) hr_pos hD_gt_r
    have h2 : (m : ℝ) / rLower m = t - 1 := by
      change (m : ℝ) / ((m : ℝ) / (t - 1)) = t - 1
      rw [div_div_cancel₀ (Nat.cast_pos.mpr hm0).ne']
    linarith
  have hnum : η + 4 - (n : ℝ) - q = D + m := by dsimp [D]; linarith [hnsqm]
  have hratio_eq : (η + 4 - (n : ℝ) - q) / D = 1 + (m : ℝ) / D := by
    rw [hnum, add_div, div_self hD_pos.ne']
  have hratio_pos : 0 < 1 + (m : ℝ) / D := by positivity
  have hratio_lt : 1 + (m : ℝ) / D < t := by linarith
  have hsq_lt : (1 + (m : ℝ) / D) ^ 2 < t ^ 2 := by nlinarith
  rw [hratio_eq, hnsqm]
  calc
    2 * (1 + (m : ℝ) / D) ^ 2 < 2 * t ^ 2 := by linarith
    _ = (m : ℝ) + 2 := by rw [ht_sq]; ring
    _ = ((s : ℝ) + q + m) - s - q + 2 := by ring

private def transferEquivLeft {s q : ℕ} (hq : 1 ≤ q) (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (Fin s ⊕ Fin (a ⟨0, hq⟩) ⊕ Fin (q - 1) ⊕
        Σ k : Fin (q - 1), Fin (a ⟨k.1 + 1, by omega⟩ - 1)) ≃
      (Fin s ⊕ Σ i : Fin q, Fin (a i)) where
  toFun
    | .inl u => .inl u
    | .inr (.inl x) => .inr ⟨⟨0, hq⟩, x⟩
    | .inr (.inr (.inl k)) => .inr ⟨⟨k.1 + 1, by omega⟩, ⟨0, ha ⟨k.1 + 1, by omega⟩⟩⟩
    | .inr (.inr (.inr ⟨k, y⟩)) =>
        .inr ⟨⟨k.1 + 1, by omega⟩,
          ⟨y.1 + 1, by have hk := ha ⟨k.1 + 1, by omega⟩; omega⟩⟩
  invFun
    | .inl u => .inl u
    | .inr ⟨⟨0, _⟩, x⟩ => .inr (.inl x)
    | .inr ⟨⟨i + 1, hi⟩, ⟨0, _⟩⟩ => .inr (.inr (.inl ⟨i, by omega⟩))
    | .inr ⟨⟨i + 1, hi⟩, ⟨y + 1, hy⟩⟩ =>
        .inr (.inr (.inr ⟨⟨i, by omega⟩, ⟨y, by
          have hk := ha ⟨i + 1, hi⟩
          have hy' : y + 1 < a ⟨i + 1, hi⟩ := hy
          change y < a ⟨i + 1, by omega⟩ - 1
          omega⟩⟩))
  left_inv x := by rcases x with u | x | k | ⟨k, y⟩ <;> rfl
  right_inv x := by
    rcases x with u | ⟨⟨i, hi⟩, ⟨y, hy⟩⟩
    · rfl
    · rcases i with _ | i
      · rfl
      · rcases y with _ | y <;> rfl

private lemma card_transferMid {n s q : ℕ} (hq : 1 ≤ q) (a : Fin q → ℕ) (ha : ∀ i, 1 ≤ a i)
    (hsum : s + ∑ i : Fin q, a i = n) :
    Fintype.card (Fin (a ⟨0, hq⟩) ⊕ Σ k : Fin (q - 1), Fin (a ⟨k.1 + 1, by omega⟩ - 1)) =
      n - s - q + 1 := by
  have hsum_split : ∑ i : Fin q, a i =
      a ⟨0, hq⟩ + ∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩ := by
    let eQ : Fin (q - 1 + 1) ≃ Fin q := finCongr (by omega)
    rw [← Fintype.sum_equiv eQ (fun j ↦ a (eQ j)) a (fun _ ↦ rfl), Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ ↦ rfl)
  rw [hsum_split] at hsum
  have hsum_t : ∑ k : Fin (q - 1), (a ⟨k.1 + 1, by omega⟩ - 1) =
      (∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩) - (q - 1) := by
    have hsplit : ∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩ =
        (∑ k : Fin (q - 1), (a ⟨k.1 + 1, by omega⟩ - 1)) + (q - 1) := by
      calc
        ∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩
            = ∑ k : Fin (q - 1), ((a ⟨k.1 + 1, by omega⟩ - 1) + 1) :=
              Finset.sum_congr rfl fun k _ ↦ by have hk := ha ⟨k.1 + 1, by omega⟩; omega
        _ = (∑ k : Fin (q - 1), (a ⟨k.1 + 1, by omega⟩ - 1)) + (q - 1) := by
              rw [Finset.sum_add_distrib]; simp
    omega
  have hq_le' : q - 1 ≤ ∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩ := by
    calc
      q - 1 = ∑ _k : Fin (q - 1), 1 := by simp
      _ ≤ ∑ k : Fin (q - 1), a ⟨k.1 + 1, by omega⟩ :=
            Finset.sum_le_sum fun k _ ↦ ha ⟨k.1 + 1, by omega⟩
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  rw [hsum_t]
  have ha0 : 1 ≤ a ⟨0, hq⟩ := ha ⟨0, hq⟩
  omega

private def transferEquivRight {n s q : ℕ} (hq : 1 ≤ q) (a : Fin q → ℕ)
    (eMid : (Fin (a ⟨0, hq⟩) ⊕ Σ k : Fin (q - 1), Fin (a ⟨k.1 + 1, by omega⟩ - 1)) ≃
      Fin (n - s - q + 1)) :
    (Fin s ⊕ Fin (a ⟨0, hq⟩) ⊕ Fin (q - 1) ⊕
        Σ k : Fin (q - 1), Fin (a ⟨k.1 + 1, by omega⟩ - 1)) ≃
      (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) where
  toFun
    | .inl u => .inl u
    | .inr (.inl x) => .inr ⟨⟨0, hq⟩, ⟨(eMid (.inl x)).1,
        Nat.lt_of_lt_of_eq (eMid (.inl x)).2 (doublePrimeSizes_zero n s hq).symm⟩⟩
    | .inr (.inr (.inl k)) => .inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩
    | .inr (.inr (.inr z)) => .inr ⟨⟨0, hq⟩, ⟨(eMid (.inr z)).1,
        Nat.lt_of_lt_of_eq (eMid (.inr z)).2 (doublePrimeSizes_zero n s hq).symm⟩⟩
  invFun
    | .inl u => .inl u
    | .inr ⟨⟨0, hi⟩, x⟩ =>
        match eMid.symm ⟨x.1, Nat.lt_of_lt_of_eq x.2 (doublePrimeSizes_zero n s hi)⟩ with
        | .inl x₀ => .inr (.inl x₀)
        | .inr z => .inr (.inr (.inr z))
    | .inr ⟨⟨i + 1, hi⟩, _⟩ => .inr (.inr (.inl ⟨i, by omega⟩))
  left_inv x := by
    rcases x with u | x | k | z
    · rfl
    · dsimp; simp only [Equiv.symm_apply_apply]
    · rfl
    · dsimp; simp only [Equiv.symm_apply_apply]
  right_inv x := by
    rcases x with u | ⟨⟨i, hi⟩, y⟩
    · rfl
    · rcases i with _ | i
      · cases h : eMid.symm ⟨y.1, Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_zero n s hi)⟩ with
        | inl x₀ =>
            have h' : (⟨y.1, Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_zero n s hi)⟩ :
                Fin (n - s - q + 1)) = eMid (.inl x₀) := (Equiv.symm_apply_eq eMid).mp h
            dsimp; rw [h]; dsimp; exact congrArg Sum.inr (sigma_doublePrime_ext rfl (by
              have := congrArg Fin.val h'; dsimp at this; exact this.symm))
        | inr z =>
            have h' : (⟨y.1, Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_zero n s hi)⟩ :
                Fin (n - s - q + 1)) = eMid (.inr z) := (Equiv.symm_apply_eq eMid).mp h
            dsimp; rw [h]; dsimp; exact congrArg Sum.inr (sigma_doublePrime_ext rfl (by
              have := congrArg Fin.val h'; dsimp at this; exact this.symm))
      · have hy1 := Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_of_ne_zero n s q (by simp))
        exact congrArg Sum.inr (sigma_doublePrime_ext rfl (by dsimp; omega))

/-- When `1 ≤ s`, `s + 2 ≤ q`, `a` is nonincreasing with `∀ i, 1 ≤ a i`, `3 ≤ a 1`, and
`s + ∑ i, a i = n`, we have `ρ_Q(doublePrimeGraph n s q) < ρ_Q(clusterJoin s a)`. -/
theorem distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 ≤ q) {a : Fin q → ℕ} (hant : Antitone a) (hpos : ∀ i, 1 ≤ a i)
    (ha1 : 3 ≤ a ⟨1, by omega⟩) (hsum : s + ∑ i : Fin q, a i = n) :
    (doublePrimeGraph n s q).distSignlessLapSpectralRadius <
      (clusterJoin s a).distSignlessLapSpectralRadius := by
  classical
  have hq1 : 1 ≤ q := by omega
  have hq2 : 2 ≤ q := by omega
  have hsum_ge : q + 4 ≤ ∑ i : Fin q, a i := by
    let i₀ : Fin q := ⟨0, hq1⟩
    let i₁ : Fin q := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have ha_i0 : 3 ≤ a i₀ := le_trans ha1 (hant (by simp [i₀, Fin.le_def]))
    have ha_i1 : 3 ≤ a i₁ := ha1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩)]
    have hrest : q - 2 ≤ ∑ i ∈ (Finset.univ.erase i₀).erase i₁, a i := by
      calc
        q - 2 = ∑ _i ∈ (Finset.univ.erase i₀).erase i₁, 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i₁⟩),
            Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, mul_one]; omega
        _ ≤ ∑ i ∈ (Finset.univ.erase i₀).erase i₁, a i := Finset.sum_le_sum fun i _ ↦ hpos i
    omega
  have hn4 : s + q + 4 ≤ n := by omega
  have hsn : s + q ≤ n := by omega
  let eMid := Fintype.equivFinOfCardEq (card_transferMid hq1 a hpos hsum)
  let φ := transferEquivLeft (s := s) hq1 a hpos
  let ψ := transferEquivRight (s := s) hq1 a eMid
  let t : Fin (q - 1) → ℕ := fun k ↦ a ⟨k.1 + 1, by omega⟩ - 1
  let W := Fin s ⊕ Fin (a ⟨0, hq1⟩) ⊕ Fin (q - 1) ⊕ Σ k : Fin (q - 1), Fin (t k)
  let H' : SimpleGraph W := (clusterJoin s a).comap φ
  let H'' : SimpleGraph W := (doublePrimeGraph n s q).comap ψ
  let e' : H' ≃g clusterJoin s a := ⟨φ, Iff.rfl⟩
  let e'' : H'' ≃g doublePrimeGraph n s q := ⟨ψ, Iff.rfl⟩
  have hH''_conn : H''.Connected := e''.symm.connected_iff.mp (connected_doublePrimeGraph hs)
  let G'' := doublePrimeGraph n s q
  let hG'' := connected_doublePrimeGraph (n := n) (q := q) hs
  let v₀ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
    .inr ⟨⟨1, by omega⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩
  let v₁ : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i) :=
    .inr ⟨⟨0, hq1⟩, ⟨0, by rw [doublePrimeSizes_zero]; omega⟩⟩
  let x₁ : ℝ := hG''.distSignlessLapPerronVec v₀
  let x₂ : ℝ := hG''.distSignlessLapPerronVec v₁
  let x : W → ℝ := hH''_conn.distSignlessLapPerronVec
  have hx_eq : ∀ w : W, x w = hG''.distSignlessLapPerronVec (ψ w) :=
    fun w ↦ (hH''_conn.distSignlessLapPerronVec_comp_iso hG'' e'' w).symm
  have hx_a0 : ∀ a₀, x (.inr (.inl a₀)) = x₂ := fun a₀ ↦ by
    rw [hx_eq, doublePrimeGraph_perronVec_eq_block hs hq2, doublePrimePartition_def]; rfl
  have hx_k : ∀ k, x (.inr (.inr (.inl k))) = x₁ := fun k ↦ by
    rw [hx_eq, doublePrimeGraph_perronVec_eq_block hs hq2, doublePrimePartition_def]
    dsimp only [ψ, transferEquivRight, Equiv.coe_fn_mk]
    have hk0 : k.1 + 1 ≠ 0 := Nat.succ_ne_zero _
    simp only [hk0, ↓reduceIte]
    rfl
  have hx_sig : ∀ k y, x (.inr (.inr (.inr ⟨k, y⟩))) = x₂ := fun k y ↦ by
    rw [hx_eq, doublePrimeGraph_perronVec_eq_block hs hq2, doublePrimePartition_def]; rfl
  have he' : ∀ w : W, e' w = φ w := fun _ ↦ rfl
  have he'' : ∀ w : W, e'' w = ψ w := fun _ ↦ rfl
  have hφ_inl : ∀ u, φ (.inl u) = .inl u := fun _ ↦ rfl
  have hψ_inl : ∀ u, ψ (.inl u) = .inl u := fun _ ↦ rfl
  have hφ_a0 : ∀ u, φ (.inr (.inl u)) = .inr ⟨⟨0, hq1⟩, u⟩ := fun _ ↦ rfl
  have hψ_a0 : ∀ u, ψ (.inr (.inl u)) = .inr ⟨⟨0, hq1⟩, ⟨(eMid (.inl u)).1,
      Nat.lt_of_lt_of_eq (eMid (.inl u)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ := fun _ ↦ rfl
  have hφ_k : ∀ k, φ (.inr (.inr (.inl k))) =
      .inr ⟨⟨k.1 + 1, by omega⟩, ⟨0, hpos ⟨k.1 + 1, by omega⟩⟩⟩ := fun _ ↦ rfl
  have hψ_k : ∀ k, ψ (.inr (.inr (.inl k))) =
      .inr ⟨⟨k.1 + 1, by omega⟩,
        ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩ := fun _ ↦ rfl
  have hφ_sig : ∀ k y, φ (.inr (.inr (.inr ⟨k, y⟩))) =
      .inr ⟨⟨k.1 + 1, by omega⟩, ⟨y.1 + 1, by
        have hy' : y.1 < t k := y.2; dsimp [t] at hy'
        have := hpos ⟨k.1 + 1, by omega⟩; omega⟩⟩ := fun _ _ ↦ rfl
  have hψ_sig : ∀ k y, ψ (.inr (.inr (.inr ⟨k, y⟩))) = .inr ⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k, y⟩)).1,
      Nat.lt_of_lt_of_eq (eMid (.inr ⟨k, y⟩)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ :=
    fun _ _ ↦ rfl
  let diff : W → W → ℝ := fun u v ↦
    ((H'.dist u v : ℝ) - (H''.dist u v : ℝ)) * (x u + x v) ^ 2
  have hdiff_symm : ∀ u v : W, diff u v = diff v u := fun u v ↦ by
    dsimp [diff]; rw [H'.dist_comm, H''.dist_comm, add_comm]
  have hdiff_inl : ∀ u (v : W), diff (.inl u) v = 0 := fun u v ↦ by
    dsimp [diff]; rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
    rcases v with v₀ | v₀ | k | ⟨k, y⟩
    · rw [hφ_inl, hφ_inl, hψ_inl, hψ_inl, dist_clusterJoin_inl_inl, doublePrimeGraph_def,
        dist_clusterJoin_inl_inl]; simp
    · rw [hφ_inl, hψ_inl, hφ_a0, hψ_a0, dist_clusterJoin_inl_inr, doublePrimeGraph_def,
        dist_clusterJoin_inl_inr]; simp
    · rw [hφ_inl, hψ_inl, hφ_k, hψ_k, dist_clusterJoin_inl_inr, doublePrimeGraph_def,
        dist_clusterJoin_inl_inr]; simp
    · rw [hφ_inl, hψ_inl, hφ_sig, hψ_sig, dist_clusterJoin_inl_inr, doublePrimeGraph_def,
        dist_clusterJoin_inl_inr]; simp
  have hdiff_a0_a0 : ∀ u v, diff (.inr (.inl u)) (.inr (.inl v)) = 0 := fun u v ↦ by
    dsimp [diff]; rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
    rw [hφ_a0, hφ_a0, hψ_a0, hψ_a0]
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.dist_self]
    · have h1 : (⟨⟨0, hq1⟩, u⟩ : Σ i : Fin q, Fin (a i)) ≠ ⟨⟨0, hq1⟩, v⟩ :=
        fun h ↦ huv (eq_of_heq (Sigma.mk.inj h).2)
      have h2 : (⟨⟨0, hq1⟩, ⟨(eMid (.inl u)).1, Nat.lt_of_lt_of_eq (eMid (.inl u)).2
          (doublePrimeSizes_zero n s hq1).symm⟩⟩ : Σ i : Fin q, Fin (doublePrimeSizes n s q i)) ≠
          ⟨⟨0, hq1⟩, ⟨(eMid (.inl v)).1, Nat.lt_of_lt_of_eq (eMid (.inl v)).2
          (doublePrimeSizes_zero n s hq1).symm⟩⟩ := fun h ↦ huv <| by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
        exact Sum.inl.inj (eMid.injective (Fin.ext (by simpa using this)))
      rw [doublePrimeGraph_def, dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) h1,
        dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) h2]; simp
  have hdiff_a0_k : ∀ u k, diff (.inr (.inl u)) (.inr (.inr (.inl k))) = 0 := fun u k ↦ by
    dsimp [diff]; rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
    rw [hφ_a0, hφ_k, hψ_a0, hψ_k]
    rw [doublePrimeGraph_def, dist_clusterJoin_inr_inr_of_ne hs (by simp [Fin.ext_iff]),
      dist_clusterJoin_inr_inr_of_ne hs (by simp [Fin.ext_iff])]; simp
  have hdiff_k_k : ∀ k₁ k₂, diff (.inr (.inr (.inl k₁))) (.inr (.inr (.inl k₂))) = 0 :=
    fun k₁ k₂ ↦ by
      dsimp [diff]; rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
      rw [hφ_k, hφ_k, hψ_k, hψ_k]
      by_cases hk : k₁ = k₂
      · subst hk; simp [SimpleGraph.dist_self]
      · have hne : (⟨k₁.1 + 1, by omega⟩ : Fin q) ≠ ⟨k₂.1 + 1, by omega⟩ := fun h ↦
          hk (Fin.ext (by simpa [Fin.ext_iff] using h))
        rw [doublePrimeGraph_def, dist_clusterJoin_inr_inr_of_ne hs hne,
          dist_clusterJoin_inr_inr_of_ne hs hne]; simp
  have hdiff_a0_sig : ∀ u k y, diff (.inr (.inl u)) (.inr (.inr (.inr ⟨k, y⟩))) = 4 * x₂ ^ 2 :=
    fun u k y ↦ by
      dsimp [diff]
      rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
      rw [hφ_a0, hφ_sig, hψ_a0, hψ_sig, hx_a0, hx_sig]
      have hne : (⟨⟨0, hq1⟩, ⟨(eMid (.inl u)).1, Nat.lt_of_lt_of_eq (eMid (.inl u)).2
          (doublePrimeSizes_zero n s hq1).symm⟩⟩ : Σ i : Fin q, Fin (doublePrimeSizes n s q i)) ≠
          ⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k, y⟩)).1, Nat.lt_of_lt_of_eq (eMid (.inr ⟨k, y⟩)).2
          (doublePrimeSizes_zero n s hq1).symm⟩⟩ := fun h ↦ by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
        cases eMid.injective (Fin.ext (by simpa using this))
      rw [doublePrimeGraph_def, dist_clusterJoin_inr_inr_of_ne hs (by simp [Fin.ext_iff]),
        dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) hne]
      norm_num; ring
  have hdiff_k_sig : ∀ k₁ k₂ y,
      diff (.inr (.inr (.inl k₁))) (.inr (.inr (.inr ⟨k₂, y⟩))) =
        if k₁ = k₂ then -(x₁ + x₂) ^ 2 else 0 := fun k₁ k₂ y ↦ by
    dsimp [diff]
    rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
    rw [hφ_k, hφ_sig, hψ_k, hψ_sig, hx_k, hx_sig, doublePrimeGraph_def]
    by_cases hk : k₁ = k₂
    · subst hk
      have hy' : y.1 < t k₁ := y.2
      dsimp [t] at hy'
      have hne : (⟨⟨k₁.1 + 1, by omega⟩, ⟨0, hpos ⟨k₁.1 + 1, by omega⟩⟩⟩ :
          Σ i : Fin q, Fin (a i)) ≠
          ⟨⟨k₁.1 + 1, by omega⟩, ⟨y.1 + 1, by have := hpos ⟨k₁.1 + 1, by omega⟩; omega⟩⟩ :=
        fun h ↦ by have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2); simp at this
      rw [dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) hne,
        dist_clusterJoin_inr_inr_of_ne hs (by simp [Fin.ext_iff])]; simp; ring
    · have hne : (⟨k₁.1 + 1, by omega⟩ : Fin q) ≠ ⟨k₂.1 + 1, by omega⟩ := fun h ↦
        hk (Fin.ext (by simpa [Fin.ext_iff] using h))
      rw [dist_clusterJoin_inr_inr_of_ne hs hne,
        dist_clusterJoin_inr_inr_of_ne hs (by simp [Fin.ext_iff])]; simp [hk]
  have hdiff_sig_sig : ∀ z₁ z₂ : Σ k : Fin (q - 1), Fin (t k),
      diff (.inr (.inr (.inr z₁))) (.inr (.inr (.inr z₂))) =
        if z₁.1 = z₂.1 then 0 else 4 * x₂ ^ 2 := fun ⟨k₁, y₁⟩ ⟨k₂, y₂⟩ ↦ by
    dsimp [diff]
    rw [← e'.dist_eq, ← e''.dist_eq]; simp_rw [he', he'']
    rw [hφ_sig, hφ_sig, hψ_sig, hψ_sig, hx_sig, hx_sig]
    rw [doublePrimeGraph_def]
    by_cases hk : k₁ = k₂
    · subst hk
      by_cases hy : y₁ = y₂
      · subst hy; simp [SimpleGraph.dist_self]
      · have hy1' : y₁.1 < t k₁ := y₁.2
        have hy2' : y₂.1 < t k₁ := y₂.2
        dsimp [t] at hy1' hy2'
        have hne1 : (⟨⟨k₁.1 + 1, by omega⟩, ⟨y₁.1 + 1, by
            have := hpos ⟨k₁.1 + 1, by omega⟩; omega⟩⟩ : Σ i : Fin q, Fin (a i)) ≠
            ⟨⟨k₁.1 + 1, by omega⟩, ⟨y₂.1 + 1, by
              have := hpos ⟨k₁.1 + 1, by omega⟩; omega⟩⟩ := fun h ↦ hy <|
          Fin.ext (by simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))
        have hne2 : (⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k₁, y₁⟩)).1, Nat.lt_of_lt_of_eq
            (eMid (.inr ⟨k₁, y₁⟩)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ :
            Σ i : Fin q, Fin (doublePrimeSizes n s q i)) ≠
            ⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k₁, y₂⟩)).1, Nat.lt_of_lt_of_eq
            (eMid (.inr ⟨k₁, y₂⟩)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ := fun h ↦ hy <| by
          have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
          exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj
            (eMid.injective (Fin.ext (by simpa using this))))).2
        rw [dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) hne1,
          dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) hne2]; simp
    · have hne1 : (⟨k₁.1 + 1, by omega⟩ : Fin q) ≠ ⟨k₂.1 + 1, by omega⟩ := fun h ↦
        hk (Fin.ext (by simpa [Fin.ext_iff] using h))
      have hne2 : (⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k₁, y₁⟩)).1, Nat.lt_of_lt_of_eq
          (eMid (.inr ⟨k₁, y₁⟩)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ :
          Σ i : Fin q, Fin (doublePrimeSizes n s q i)) ≠
          ⟨⟨0, hq1⟩, ⟨(eMid (.inr ⟨k₂, y₂⟩)).1, Nat.lt_of_lt_of_eq
          (eMid (.inr ⟨k₂, y₂⟩)).2 (doublePrimeSizes_zero n s hq1).symm⟩⟩ := fun h ↦ hk <| by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2)
        exact congrArg Sigma.fst (Sum.inr.inj (eMid.injective (Fin.ext (by simpa using this))))
      rw [dist_clusterJoin_inr_inr_of_ne hs hne1,
        dist_clusterJoin_inr_inr_of_eq_ne hs (by rfl) hne2]
      simp [hk]; ring
  have hsum_t : ∑ k : Fin (q - 1), (t k : ℝ) = (n : ℝ) - s - q + 1 - a ⟨0, hq1⟩ := by
    have hnat : a ⟨0, hq1⟩ + ∑ k : Fin (q - 1), t k = n - s - q + 1 := by
      simpa [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, t] using
        card_transferMid hq1 a hpos hsum
    have hcast : (a ⟨0, hq1⟩ : ℝ) + ∑ k : Fin (q - 1), (t k : ℝ) =
        ((n - s - q + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at hcast
    push_cast at hcast; linarith
  have h2 : ∑ u : Fin (a ⟨0, hq1⟩), ∑ z : Σ k : Fin (q - 1), Fin (t k),
      diff (.inr (.inl u)) (.inr (.inr (.inr z))) =
      (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) := by
    have h1 : ∀ u, ∑ z : Σ k : Fin (q - 1), Fin (t k),
        diff (.inr (.inl u)) (.inr (.inr (.inr z))) =
        (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) := fun u ↦ by
      rw [Fintype.sum_sigma]
      simp_rw [hdiff_a0_sig u, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h3 : ∑ k₁ : Fin (q - 1), ∑ z : Σ k₂ : Fin (q - 1), Fin (t k₂),
      diff (.inr (.inr (.inl k₁))) (.inr (.inr (.inr z))) =
      -(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 := by
    have hinner : ∀ k₁, ∑ z : Σ k₂ : Fin (q - 1), Fin (t k₂),
        diff (.inr (.inr (.inl k₁))) (.inr (.inr (.inr z))) =
        -(t k₁ : ℝ) * (x₁ + x₂) ^ 2 := fun k₁ ↦ by
      rw [Fintype.sum_sigma]; simp_rw [hdiff_k_sig k₁]
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro k₂ _ hk; simp [hk.symm]
      · intro hk; exact absurd (Finset.mem_univ k₁) hk
    simp_rw [hinner, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have h4 : ∑ z₁ : Σ k₁ : Fin (q - 1), Fin (t k₁), ∑ z₂ : Σ k₂ : Fin (q - 1), Fin (t k₂),
      diff (.inr (.inr (.inr z₁))) (.inr (.inr (.inr z₂))) =
      4 * (∑ k : Fin (q - 1), (t k : ℝ) * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ))) *
        x₂ ^ 2 := by
    have hinner : ∀ k₁ y₁, ∑ z₂ : Σ k₂ : Fin (q - 1), Fin (t k₂),
        diff (.inr (.inr (.inr ⟨k₁, y₁⟩))) (.inr (.inr (.inr z₂))) =
        4 * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k₁ : ℝ)) * x₂ ^ 2 := fun k₁ y₁ ↦ by
      rw [Fintype.sum_sigma]
      have hcongr : ∑ k₂ : Fin (q - 1), ∑ y₂ : Fin (t k₂),
          diff (.inr (.inr (.inr ⟨k₁, y₁⟩))) (.inr (.inr (.inr ⟨k₂, y₂⟩))) =
          ∑ k₂ : Fin (q - 1), if k₁ = k₂ then 0 else (t k₂ : ℝ) * (4 * x₂ ^ 2) :=
        Finset.sum_congr rfl fun k₂ _ ↦ by
          simp_rw [hdiff_sig_sig ⟨k₁, y₁⟩]
          by_cases hk : k₁ = k₂ <;> simp [hk]
      rw [hcongr, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₁)]
      simp only [↓reduceIte, zero_add]
      have hcongr2 : ∑ k₂ ∈ Finset.univ.erase k₁,
          (if k₁ = k₂ then 0 else (t k₂ : ℝ) * (4 * x₂ ^ 2)) =
          ∑ k₂ ∈ Finset.univ.erase k₁, (t k₂ : ℝ) * (4 * x₂ ^ 2) :=
        Finset.sum_congr rfl fun k₂ hk₂ ↦ by simp [(Finset.mem_erase.mp hk₂).1.symm]
      have hsum_er : ∑ k₂ ∈ Finset.univ.erase k₁, (t k₂ : ℝ) =
          (∑ j : Fin (q - 1), (t j : ℝ)) - (t k₁ : ℝ) := by
        linarith [Finset.add_sum_erase (Finset.univ : Finset (Fin (q - 1)))
          (fun j ↦ (t j : ℝ)) (Finset.mem_univ k₁)]
      rw [hcongr2, ← Finset.sum_mul, hsum_er]; ring
    rw [Fintype.sum_sigma]
    have hrow : ∑ k₁ : Fin (q - 1), ∑ y₁ : Fin (t k₁),
        ∑ z₂ : Σ k₂ : Fin (q - 1), Fin (t k₂),
          diff (.inr (.inr (.inr ⟨k₁, y₁⟩))) (.inr (.inr (.inr z₂))) =
        ∑ k₁ : Fin (q - 1), (t k₁ : ℝ) *
          (4 * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k₁ : ℝ)) * x₂ ^ 2) :=
      Finset.sum_congr rfl fun k₁ _ ↦ by
        simp_rw [hinner k₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hrow, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k₁ _ ↦ by ring
  have hsum_diff :
      ∑ u : W, ∑ v : W, diff u v =
        2 * ∑ k : Fin (q - 1), (t k : ℝ) *
          (2 * ((n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2) * x₂ ^ 2 -
            (x₁ + x₂) ^ 2) := by
    have hsplit : ∑ u : W, ∑ v : W, diff u v =
        2 * (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) +
        2 * (-(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2) +
        4 * (∑ k : Fin (q - 1), (t k : ℝ) * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ))) *
          x₂ ^ 2 := by
      have hR0 : ∀ u : W, (∑ v : Fin s, diff u (.inl v)) = 0 := fun u ↦
        Finset.sum_eq_zero fun v _ ↦ by rw [hdiff_symm, hdiff_inl]
      have hka0 : ∀ k : Fin (q - 1), ∑ u : Fin (a ⟨0, hq1⟩),
          diff (.inr (.inr (.inl k))) (.inr (.inl u)) = 0 := fun k ↦
        Finset.sum_eq_zero fun u _ ↦ by rw [hdiff_symm, hdiff_a0_k]
      have hsa0 : ∑ z : Σ k : Fin (q - 1), Fin (t k), ∑ u : Fin (a ⟨0, hq1⟩),
          diff (.inr (.inr (.inr z))) (.inr (.inl u)) =
          (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) := by
        rw [Finset.sum_comm]
        calc
          ∑ u : Fin (a ⟨0, hq1⟩), ∑ z : Σ k : Fin (q - 1), Fin (t k),
              diff (.inr (.inr (.inr z))) (.inr (.inl u))
              = ∑ u : Fin (a ⟨0, hq1⟩), ∑ z : Σ k : Fin (q - 1), Fin (t k),
                  diff (.inr (.inl u)) (.inr (.inr (.inr z))) :=
                Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun z _ ↦ hdiff_symm _ _
          _ = (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) := h2
      have hsk : ∑ z : Σ k : Fin (q - 1), Fin (t k), ∑ k₁ : Fin (q - 1),
          diff (.inr (.inr (.inr z))) (.inr (.inr (.inl k₁))) =
          -(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 := by
        rw [Finset.sum_comm]
        calc
          ∑ k₁ : Fin (q - 1), ∑ z : Σ k : Fin (q - 1), Fin (t k),
              diff (.inr (.inr (.inr z))) (.inr (.inr (.inl k₁)))
              = ∑ k₁ : Fin (q - 1), ∑ z : Σ k : Fin (q - 1), Fin (t k),
                  diff (.inr (.inr (.inl k₁))) (.inr (.inr (.inr z))) :=
                Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun z _ ↦ hdiff_symm _ _
          _ = -(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 := h3
      have hcol : ∀ u : W, ∑ v : W, diff u v =
          (∑ v : Fin (a ⟨0, hq1⟩), diff u (.inr (.inl v))) +
          ((∑ k : Fin (q - 1), diff u (.inr (.inr (.inl k)))) +
            (∑ z : Σ k : Fin (q - 1), Fin (t k), diff u (.inr (.inr (.inr z))))) := fun u ↦ by
        dsimp only [W]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, hR0, zero_add]
      have hrow1 : ∑ u : Fin (a ⟨0, hq1⟩), ∑ v : W, diff (.inr (.inl u)) v =
          (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) := by
        simp_rw [hcol, Finset.sum_add_distrib, hdiff_a0_a0, hdiff_a0_k, Finset.sum_const_zero,
          zero_add, h2]
      have hrow2 : ∑ k : Fin (q - 1), ∑ v : W, diff (.inr (.inr (.inl k))) v =
          -(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 := by
        simp_rw [hcol, Finset.sum_add_distrib, hka0, hdiff_k_k, Finset.sum_const_zero, zero_add, h3]
      have hrow3 : ∑ z : Σ k : Fin (q - 1), Fin (t k), ∑ v : W, diff (.inr (.inr (.inr z))) v =
          (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * (4 * x₂ ^ 2) +
          (-(∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 +
          4 * (∑ k : Fin (q - 1), (t k : ℝ) * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ))) *
            x₂ ^ 2) := by
        simp_rw [hcol, Finset.sum_add_distrib, hsa0, hsk, h4]
      have hrow_sum : ∑ u : W, ∑ v : W, diff u v =
          (∑ u : Fin (a ⟨0, hq1⟩), ∑ v : W, diff (.inr (.inl u)) v) +
          ((∑ k : Fin (q - 1), ∑ v : W, diff (.inr (.inr (.inl k))) v) +
            (∑ z : Σ k : Fin (q - 1), Fin (t k), ∑ v : W, diff (.inr (.inr (.inr z))) v)) := by
        dsimp only [W]
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
          Finset.sum_eq_zero (fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ hdiff_inl u v), zero_add]
      rw [hrow_sum, hrow1, hrow2, hrow3]; ring
    have hcoeff : ∀ k : Fin (q - 1),
        (n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2 =
          2 * (a ⟨0, hq1⟩ : ℝ) + ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ)) := fun k ↦ by
      have htk : (t k : ℝ) = (a ⟨k.1 + 1, by omega⟩ : ℝ) - 1 := by
        dsimp [t]; rw [Nat.cast_sub (hpos ⟨k.1 + 1, by omega⟩), Nat.cast_one]
      linarith [hsum_t, htk]
    have hpart1 : ∑ k : Fin (q - 1), (t k : ℝ) *
        (2 * ((n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2) * x₂ ^ 2) =
        4 * (a ⟨0, hq1⟩ : ℝ) * (∑ k : Fin (q - 1), (t k : ℝ)) * x₂ ^ 2 +
          2 * (∑ k : Fin (q - 1), (t k : ℝ) * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ))) *
            x₂ ^ 2 := by
      have hcongr : ∑ k : Fin (q - 1), (t k : ℝ) *
          (2 * ((n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2) * x₂ ^ 2) =
          ∑ k : Fin (q - 1), ((t k : ℝ) * (4 * (a ⟨0, hq1⟩ : ℝ) * x₂ ^ 2) +
            ((t k : ℝ) * ((∑ j : Fin (q - 1), (t j : ℝ)) - (t k : ℝ))) * (2 * x₂ ^ 2)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]; ring
      rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]; ring
    have hpart2 : ∑ k : Fin (q - 1), (t k : ℝ) * (x₁ + x₂) ^ 2 =
        (∑ k : Fin (q - 1), (t k : ℝ)) * (x₁ + x₂) ^ 2 := (Finset.sum_mul _ _ _).symm
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hpart1, hpart2]; ring
  have hpos_ray :
      0 < x ⬝ᵥ ((H'.distSignlessLapMatrix ℝ - H''.distSignlessLapMatrix ℝ) *ᵥ x) := by
    rw [SimpleGraph.dotProduct_sub_distSignlessLapMatrix_mulVec]
    change (0 : ℝ) < (∑ u : W, ∑ v : W, diff u v) / 2
    rw [hsum_diff, mul_div_cancel_left₀ _ two_ne_zero]
    have hrel := doublePrimeGraph_perronVec_sum_relation hs hq2 hsn
    obtain ⟨hD_pos, hratio_lt⟩ := doublePrimeGraph_ratio_sq_lt hs hq hn4
    let η := G''.distSignlessLapSpectralRadius
    set D : ℝ := η + 4 + (s : ℝ) - 2 * n
    set R : ℝ := (η + 4 - (n : ℝ) - q) / D
    have hx_sum : x₁ + x₂ = 2 * R * x₂ := by
      have hrel' : D * (x₁ + x₂) = 2 * (η + 4 - (n : ℝ) - q) * x₂ := hrel
      dsimp [R]; field_simp [hD_pos.ne']; linarith
    have hx₂_pos : 0 < x₂ := hG''.distSignlessLapPerronVec_pos v₁
    have hbr_pos : ∀ k : Fin (q - 1),
        0 < 2 * ((n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2) * x₂ ^ 2 -
          (x₁ + x₂) ^ 2 := fun k ↦ by
      have ha_le : (a ⟨k.1 + 1, by omega⟩ : ℝ) ≤ a ⟨0, hq1⟩ := by
        exact_mod_cast hant (by simp [Fin.le_def])
      rw [hx_sum]
      have hbr : (2 * ((n : ℝ) - s + a ⟨0, hq1⟩ - a ⟨k.1 + 1, by omega⟩ - q + 2) * x₂ ^ 2 -
          (2 * R * x₂) ^ 2) =
          2 * (((n : ℝ) - s - q + 2 - 2 * R ^ 2) +
            ((a ⟨0, hq1⟩ : ℝ) - a ⟨k.1 + 1, by omega⟩)) * x₂ ^ 2 := by ring
      rw [hbr]
      have h1 : 0 < (n : ℝ) - s - q + 2 - 2 * R ^ 2 := by linarith [hratio_lt]
      have h2 : 0 ≤ (a ⟨0, hq1⟩ : ℝ) - a ⟨k.1 + 1, by omega⟩ := sub_nonneg.mpr ha_le
      have hx2sq : 0 < x₂ ^ 2 := sq_pos_of_pos hx₂_pos
      nlinarith
    let k₀ : Fin (q - 1) := ⟨0, by omega⟩
    have hk₀_pos : 0 < (t k₀ : ℝ) := by
      have ht0 : 2 ≤ t k₀ := by dsimp [t, k₀]; omega
      exact_mod_cast (by omega : 0 < t k₀)
    exact lt_of_lt_of_le (mul_pos hk₀_pos (hbr_pos k₀)) <|
      Finset.single_le_sum (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hbr_pos k).le)
        (Finset.mem_univ k₀)
  have hlt := SimpleGraph.distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hH''_conn.distSignlessLapPerronVec_dotProduct_self
    hH''_conn.distSignlessLapMatrix_mulVec_perronVec hpos_ray
  rwa [e''.distSignlessLapSpectralRadius_eq, e'.distSignlessLapSpectralRadius_eq] at hlt

private lemma doublePrimeSizes_eq_zero {n s q : ℕ} {i : Fin q} (hi : i.1 = 0) :
    doublePrimeSizes n s q i = n - s - q + 1 := by
  simp only [doublePrimeSizes_apply, hi, ↓reduceIte]

/-- When `2 ≤ q`, `a` is nonincreasing with `∀ i, 1 ≤ a i`, `a 1 = 1`, and `s + ∑ i, a i = n`,
`clusterJoin s a` is isomorphic to `doublePrimeGraph n s q`. -/
def clusterJoinIsoDoublePrimeGraph {n s q : ℕ} (hq : 2 ≤ q) {a : Fin q → ℕ}
    (hant : Antitone a) (hpos : ∀ i, 1 ≤ a i) (ha1 : a ⟨1, by omega⟩ = 1)
    (hsum : s + ∑ i : Fin q, a i = n) :
    clusterJoin s a ≃g doublePrimeGraph n s q :=
  clusterJoinIsoOfEq <| funext fun i ↦ by
    by_cases hi : i.1 = 0
    · let i₀ : Fin q := ⟨0, by omega⟩
      have hieq : i = i₀ := Fin.ext hi
      have hrest : ∑ j ∈ Finset.univ.erase i₀, a j = q - 1 := by
        have hcongr : ∑ j ∈ Finset.univ.erase i₀, a j = ∑ _j ∈ Finset.univ.erase i₀, 1 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj0 : j.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h0)
          have h1j : (⟨1, by omega⟩ : Fin q) ≤ j := by simp [Fin.le_def]; omega
          have hle1 : a j ≤ 1 := ha1 ▸ hant h1j
          have hge1 : 1 ≤ a j := hpos j
          omega
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have htot : a i₀ + ∑ j ∈ Finset.univ.erase i₀, a j = ∑ j : Fin q, a j :=
        Finset.add_sum_erase Finset.univ a (Finset.mem_univ i₀)
      rw [hrest] at htot
      have hsum' : s + ∑ j : Fin q, a j = n := hsum
      rw [← htot] at hsum'
      have ha0 : 1 ≤ a i₀ := hpos i₀
      rw [doublePrimeSizes_eq_zero hi, hieq]
      omega
    · have h1i : (⟨1, by omega⟩ : Fin q) ≤ i := by simp [Fin.le_def]; omega
      have hle1 : a i ≤ 1 := ha1 ▸ hant h1i
      have hge1 : 1 ≤ a i := hpos i
      rw [doublePrimeSizes_of_ne_zero n s q hi]; omega

/-- Spectral radius equality when `a 1 = 1`. -/
theorem distSignlessLapSpectralRadius_doublePrimeGraph_eq_clusterJoin {n s q : ℕ}
    (hq : 2 ≤ q) {a : Fin q → ℕ} (hant : Antitone a) (hpos : ∀ i, 1 ≤ a i)
    (ha1 : a ⟨1, by omega⟩ = 1) (hsum : s + ∑ i : Fin q, a i = n) :
    (doublePrimeGraph n s q).distSignlessLapSpectralRadius =
      (clusterJoin s a).distSignlessLapSpectralRadius :=
  (clusterJoinIsoDoublePrimeGraph hq hant hpos ha1 hsum).distSignlessLapSpectralRadius_eq.symm

/-- Combined spectral comparison `ρ_Q(doublePrimeGraph n s q) ≤ ρ_Q(clusterJoin s a)` for any
nonincreasing odd component sizes `a`. -/
theorem distSignlessLapSpectralRadius_doublePrimeGraph_le_clusterJoin {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 ≤ q) {a : Fin q → ℕ} (hant : Antitone a)
    (hodd : ∀ i, Odd (a i)) (hsum : s + ∑ i : Fin q, a i = n) :
    (doublePrimeGraph n s q).distSignlessLapSpectralRadius ≤
      (clusterJoin s a).distSignlessLapSpectralRadius := by
  have hpos : ∀ i, 1 ≤ a i := fun i ↦ (hodd i).pos
  rcases Nat.lt_trichotomy (a ⟨1, by omega⟩) 2 with hlt | heq2 | hgt
  · have ha1 : a ⟨1, by omega⟩ = 1 := by have := hpos ⟨1, by omega⟩; omega
    exact (distSignlessLapSpectralRadius_doublePrimeGraph_eq_clusterJoin (by omega) hant hpos ha1
      hsum).le
  · exfalso
    have hodd1 := hodd ⟨1, by omega⟩
    rw [heq2] at hodd1
    exact (by decide : ¬ Odd 2) hodd1
  · exact (distSignlessLapSpectralRadius_doublePrimeGraph_lt_clusterJoin hs hq hant hpos
      hgt hsum).le

end RayleighTransfer

/-! ### 5. Strict Subgraph Comparison (`G'''` to `G''`) and General-Graph Threshold -/

section TripleComparisonAndThreshold

private def doublePrimeToTripleEquiv {n s q : ℕ} (hq : s + 2 < q) (hn : s + q ≤ n) :
    (Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)) ≃
      (Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i)) where
  toFun
    | .inl u => .inl u
    | .inr ⟨i, k⟩ =>
        if hi : i.1 = 0 then
          .inr ⟨⟨0, by omega⟩, ⟨k.1, Nat.lt_of_lt_of_eq
            (by have hk := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_eq_zero hi); omega)
            (doublePrimeSizes_zero n s (by omega)).symm⟩⟩
        else if hi' : i.1 < s + 2 then
          .inr ⟨⟨i.1, hi'⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp [hi])]; omega⟩⟩
        else
          .inr ⟨⟨0, by omega⟩, ⟨(n - s - q + 1) + (i.1 - (s + 2)),
            Nat.lt_of_lt_of_eq (by omega) (doublePrimeSizes_zero n s (by omega)).symm⟩⟩
  invFun
    | .inl u => .inl u
    | .inr ⟨i, k⟩ =>
        if hi : i.1 = 0 then
          if h : k.1 < n - s - q + 1 then
            .inr ⟨⟨0, by omega⟩, ⟨k.1, Nat.lt_of_lt_of_eq h
              (doublePrimeSizes_zero n s (by omega)).symm⟩⟩
          else
            .inr ⟨⟨(s + 2) + (k.1 - (n - s - q + 1)), by
              have hk := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_eq_zero hi)
              omega⟩, ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩
        else
          .inr ⟨⟨i.1, by omega⟩,
            ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp [hi])]; omega⟩⟩
  left_inv x := by
    rcases x with u | ⟨i, k⟩
    · rfl
    · dsimp only
      by_cases hi : i.1 = 0
      · have hk := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_eq_zero hi)
        simp only [hi, ↓reduceDIte, hk]
        exact congrArg Sum.inr (sigma_doublePrime_ext hi.symm rfl)
      · by_cases hi' : i.1 < s + 2
        · have hk1 := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_of_ne_zero n s q hi)
          simp only [hi, hi', ↓reduceDIte]
          exact congrArg Sum.inr (sigma_doublePrime_ext rfl (by dsimp only; omega))
        · have hk1 := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_of_ne_zero n s q hi)
          have hnot : ¬ (n - s - q + 1 + (i.1 - (s + 2))) < n - s - q + 1 := by omega
          simp only [hi, hi', hnot, ↓reduceDIte]
          exact congrArg Sum.inr
            (sigma_doublePrime_ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv x := by
    rcases x with u | ⟨i, k⟩
    · rfl
    · dsimp only
      by_cases hi : i.1 = 0
      · by_cases hk : k.1 < n - s - q + 1
        · simp only [hi, hk, ↓reduceDIte]
          exact congrArg Sum.inr (sigma_doublePrime_ext hi.symm rfl)
        · have hk' := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_eq_zero hi)
          have hne0 : ((s + 2 + (k.1 - (n - s - q + 1)) : ℕ)) ≠ 0 := by omega
          have hnot : ¬ (s + 2 + (k.1 - (n - s - q + 1))) < s + 2 := by omega
          simp only [hi, hk, hne0, hnot, ↓reduceDIte]
          exact congrArg Sum.inr (sigma_doublePrime_ext hi.symm (by dsimp only; omega))
      · have hk1 := Nat.lt_of_lt_of_eq k.2 (doublePrimeSizes_of_ne_zero n s (s + 2) hi)
        have hi2 : i.1 < s + 2 := i.2
        simp only [hi, hi2, ↓reduceDIte]
        exact congrArg Sum.inr (sigma_doublePrime_ext rfl (by dsimp only; omega))

private lemma doublePrimeToTripleEquiv_adj {n s q : ℕ} (hq : s + 2 < q) (hn : s + q ≤ n)
    {u v : Fin s ⊕ Σ i : Fin q, Fin (doublePrimeSizes n s q i)}
    (hab : (doublePrimeGraph n s q).Adj u v) :
    (triplePrimeGraph n s).Adj (doublePrimeToTripleEquiv hq hn u)
      (doublePrimeToTripleEquiv hq hn v) := by
  rcases u with u | ⟨i, x⟩ <;> rcases v with v | ⟨j, y⟩
  · exact hab
  · dsimp only [doublePrimeToTripleEquiv, Equiv.coe_fn_mk]; split_ifs <;> trivial
  · dsimp only [doublePrimeToTripleEquiv, Equiv.coe_fn_mk]; split_ifs <;> trivial
  · rw [doublePrimeGraph_def, clusterJoin_adj_inr] at hab
    obtain rfl : i = j := hab.1
    by_cases hi : i.1 = 0
    · have hxy : x.1 ≠ y.1 := fun hxy ↦ hab.2 (sigma_doublePrime_ext rfl hxy)
      dsimp only [doublePrimeToTripleEquiv, Equiv.coe_fn_mk]
      simp only [hi, ↓reduceDIte]
      rw [triplePrimeGraph_def, doublePrimeGraph_def, clusterJoin_adj_inr]
      exact ⟨rfl, fun h ↦ hxy (by simpa using congrArg Fin.val (eq_of_heq (Sigma.mk.inj h).2))⟩
    · exfalso
      have hx' := Nat.lt_of_lt_of_eq x.2 (doublePrimeSizes_of_ne_zero n s q hi)
      have hy' := Nat.lt_of_lt_of_eq y.2 (doublePrimeSizes_of_ne_zero n s q hi)
      exact hab.2 (sigma_doublePrime_ext rfl (by omega))

/-- When `1 ≤ s`, `s + 2 < q`, and `s + q ≤ n`, we have
`ρ_Q(triplePrimeGraph n s) < ρ_Q(doublePrimeGraph n s q)`. -/
theorem distSignlessLapSpectralRadius_triplePrimeGraph_lt_doublePrimeGraph {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 < q) (hn : s + q ≤ n) :
    (triplePrimeGraph n s).distSignlessLapSpectralRadius <
      (doublePrimeGraph n s q).distSignlessLapSpectralRadius := by
  let e := doublePrimeToTripleEquiv hq hn
  let H : SimpleGraph (Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i)) :=
    (doublePrimeGraph n s q).comap e.symm
  let eIso : H ≃g doublePrimeGraph n s q := ⟨e.symm, Iff.rfl⟩
  have hH_conn : H.Connected := eIso.symm.connected_iff.mp (connected_doublePrimeGraph hs)
  have hH_le : H ≤ triplePrimeGraph n s := fun a b hab ↦ by
    rw [← e.apply_symm_apply a, ← e.apply_symm_apply b]
    exact doublePrimeToTripleEquiv_adj hq hn hab
  have hH_lt : H < triplePrimeGraph n s := by
    refine lt_of_le_of_ne hH_le fun heq ↦ ?_
    let a : Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i) :=
      .inr ⟨⟨0, by omega⟩, ⟨0, Nat.lt_of_lt_of_eq (by omega)
        (doublePrimeSizes_zero n s (by omega)).symm⟩⟩
    let b : Fin s ⊕ Σ i : Fin (s + 2), Fin (doublePrimeSizes n s (s + 2) i) :=
      .inr ⟨⟨0, by omega⟩, ⟨n - s - q + 1, Nat.lt_of_lt_of_eq (by omega)
        (doublePrimeSizes_zero n s (by omega)).symm⟩⟩
    have hT : (triplePrimeGraph n s).Adj a b := by
      have hne : a ≠ b := fun h ↦ by
        have := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
        dsimp [a, b] at this; omega
      rw [triplePrimeGraph_def, doublePrimeGraph_def, clusterJoin_adj_inr]
      exact ⟨rfl, fun h ↦ hne (congrArg Sum.inr h)⟩
    have hnH : ¬ H.Adj a b := by
      change ¬ (doublePrimeGraph n s q).Adj (e.symm a) (e.symm b)
      have ha_eq : e.symm a = .inr ⟨⟨0, by omega⟩, ⟨0, Nat.lt_of_lt_of_eq (by omega)
          (doublePrimeSizes_zero n s (by omega)).symm⟩⟩ := by
        dsimp only [e, Equiv.coe_fn_symm_mk, doublePrimeToTripleEquiv, a]
        have hlt0 : 0 < n - s - q + 1 := by omega
        simp only [hlt0, ↓reduceDIte]
      have hb_eq : e.symm b = .inr ⟨⟨s + 2, hq⟩,
          ⟨0, by rw [doublePrimeSizes_of_ne_zero _ _ _ (by simp)]; omega⟩⟩ := by
        dsimp only [e, Equiv.coe_fn_symm_mk, doublePrimeToTripleEquiv, b]
        have hnot : ¬ n - s - q + 1 < n - s - q + 1 := Nat.lt_irrefl _
        simp only [hnot, ↓reduceDIte]
        exact congrArg Sum.inr (sigma_doublePrime_ext (by dsimp only; omega) rfl)
      rw [ha_eq, hb_eq, doublePrimeGraph_def, clusterJoin_adj_inr]
      intro ⟨h0, _⟩
      have : (0 : ℕ) = s + 2 := congrArg Fin.val h0
      omega
    exact hnH (heq ▸ hT)
  have hlt := distSignlessLapSpectralRadius_strictAnti hH_conn hH_lt
  rwa [eIso.distSignlessLapSpectralRadius_eq] at hlt

/-- When `1 ≤ s`, `s + 2 ≤ q`, and `s + q ≤ n`, we have
`ρ_Q(triplePrimeGraph n s) ≤ ρ_Q(doublePrimeGraph n s q)`. -/
theorem distSignlessLapSpectralRadius_triplePrimeGraph_le_doublePrimeGraph {n s q : ℕ}
    (hs : 1 ≤ s) (hq : s + 2 ≤ q) (hn : s + q ≤ n) :
    (triplePrimeGraph n s).distSignlessLapSpectralRadius ≤
      (doublePrimeGraph n s q).distSignlessLapSpectralRadius := by
  rcases eq_or_lt_of_le hq with rfl | hlt
  · exact le_rfl
  · exact (distSignlessLapSpectralRadius_triplePrimeGraph_lt_doublePrimeGraph hs hlt hn).le

/-- Combined threshold lower bound: for even `n`, `1 ≤ s`, `s + 2 ≤ q`, and nonincreasing odd
component sizes `a : Fin q → ℕ` summing with `s` to `n`, the distance signless Laplacian spectral
radius of `clusterJoin s a` is at least `matchingThreshold n`. -/
theorem matchingThreshold_le_distSignlessLapSpectralRadius_clusterJoin {n s q : ℕ}
    (heven : Even n) (hs : 1 ≤ s) (hq : s + 2 ≤ q) {a : Fin q → ℕ} (hant : Antitone a)
    (hodd : ∀ i, Odd (a i)) (hsum : s + ∑ i : Fin q, a i = n) :
    matchingThreshold n ≤ (clusterJoin s a).distSignlessLapSpectralRadius := by
  have hpos : ∀ i, 1 ≤ a i := fun i ↦ (hodd i).pos
  have hsum_ge_q : q ≤ ∑ i : Fin q, a i := by
    calc
      q = ∑ _i : Fin q, 1 := by simp
      _ ≤ ∑ i : Fin q, a i := Finset.sum_le_sum fun i _ ↦ hpos i
  have hsn : s + q ≤ n := by omega
  have hn_ge : 2 * s + 2 ≤ n := by omega
  have hn4 : 4 ≤ n := by omega
  rw [matchingThreshold_eq_min heven hn4]
  rcases eq_or_lt_of_le hn_ge with hn_eq | hn_lt
  · subst hn_eq
    have hq_eq : q = s + 2 := by omega
    subst hq_eq
    have ha_one : ∀ i : Fin (s + 2), a i = 1 := by
      intro i
      by_contra hne
      have hi2 : 2 ≤ a i := by have := hpos i; omega
      have hsum_gt : s + 2 < ∑ j : Fin (s + 2), a j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        have hrest : s + 1 ≤ ∑ j ∈ Finset.univ.erase i, a j := by
          calc
            s + 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin, smul_eq_mul, mul_one]
              omega
            _ ≤ ∑ j ∈ Finset.univ.erase i, a j := Finset.sum_le_sum fun j _ ↦ hpos j
        omega
      omega
    have hiso : clusterJoin s a ≃g fivePrimeGraph s := clusterJoinIsoOfEq (funext ha_one)
    rw [hiso.distSignlessLapSpectralRadius_eq, distSignlessLapSpectralRadius_fivePrimeGraph hs]
    exact min_le_right _ _
  · have hn24 : 2 * s + 4 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    have h1 := distSignlessLapSpectralRadius_doublePrimeGraph_le_clusterJoin hs hq hant hodd hsum
    have h2 := distSignlessLapSpectralRadius_triplePrimeGraph_le_doublePrimeGraph hs hq hsn
    have h3 : theta n ≤ (triplePrimeGraph n s).distSignlessLapSpectralRadius := by
      rcases eq_or_lt_of_le hs with rfl | hs2
      · change theta n ≤ (fourPrimeGraph n).distSignlessLapSpectralRadius
        rw [distSignlessLapSpectralRadius_fourPrimeGraph hn4]
      · exact (theta_lt_distSignlessLapSpectralRadius_triplePrimeGraph hs2 hn24).le
    exact le_trans (min_le_left _ _) (le_trans h3 (le_trans h2 h1))

end TripleComparisonAndThreshold

end Papers.arxiv_2104_01288
