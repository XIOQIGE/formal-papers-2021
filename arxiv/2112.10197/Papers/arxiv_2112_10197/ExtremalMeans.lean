module

/- Source paper attribution (adapted work):
   Adapted from: Gábor Marcell Molnár and Zsolt Páles,
   "On convex and concave sequences and their applications",
   arXiv:2112.10197 (v1), https://arxiv.org/abs/2112.10197.
   Copyright (c) 2021 Gábor Marcell Molnár and Zsolt Páles, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2112_10197.Chebyshev
public import Papers.arxiv_2112_10197.MinimaxRatio
public import Papers.arxiv_2112_10197.QConvexSeq

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Geometric and Maximum Mean Minimax Constants and Cosine Inequality

This module completes Section 4 of Molnár and Páles (`arXiv:2112.10197v1`), determining the exact
minimax neighbor-ratio constants `C_{G_{m - n - 1}} = (1 + (-1)^{m - n - 1}) / 4` for the
geometric mean (Proposition 4.4) and `C_{H_{∞, m - n - 1}} = cos(π / (m - n))` for the maximum
mean (Proposition 4.5), and deducing the cosine lower bound `(m - 4 + √2) / (m - 2) ≤ cos(π / m)`
for `m ≥ 3` with equality at `m = 4` (Corollary 4.6).

## Main declarations

* Geometric-mean minimax constant (`Proposition 4.4`):
  * `geomMean_neighborAvgRatios_ge`, `isGreatest_minimaxLowerBound_geomMean`,
    `optimalMinimaxConst_geomMean`:
    `C_{G_{m - n - 1}} = (1 + (-1)^{m - n - 1}) / 4`.
* Maximum-mean minimax constant (`Proposition 4.5`):
  * `sineBoundarySeq`, `sineBoundarySeq_def`, `isAdmissibleBoundarySeq_sineBoundarySeq`,
    `neighborAvgRatios_sineBoundarySeq`, `holderMean_top_neighborAvgRatios_sineBoundarySeq`,
    `cos_pi_div_le_holderMean_top_neighborAvgRatios`,
    `isGreatest_minimaxLowerBound_holderMean_top`, `optimalMinimaxConst_holderMean_top`:
    `C_{H_{∞, m - n - 1}} = cos(π / (m - n))` attained at `p_i = sin((i - n)π / (m - n))`.
* Cosine lower bound (`Corollary 4.6`):
  * `sub_four_add_sqrt_two_div_le_cos_pi_div`, `sub_four_add_sqrt_two_div_eq_cos_pi_div_four`:
    `(m - 4 + √2) / (m - 2) ≤ cos(π / m)` for `m ≥ 3`, with equality at `m = 4`.

## Source correspondence

Formalizes lines 829–962 of Section 4 in Molnár and Páles (`arXiv:2112.10197v1`):
* Proposition 4.4 (`\label{PGM}`, lines 829–873):
  `geomMean_neighborAvgRatios_ge`, `isGreatest_minimaxLowerBound_geomMean`,
  `optimalMinimaxConst_geomMean`.
* Proposition 4.5 (`\label{PCh}`, lines 876–927):
  `sineBoundarySeq`, `isAdmissibleBoundarySeq_sineBoundarySeq`,
  `neighborAvgRatios_sineBoundarySeq`, `holderMean_top_neighborAvgRatios_sineBoundarySeq`,
  `cos_pi_div_le_holderMean_top_neighborAvgRatios`,
  `isGreatest_minimaxLowerBound_holderMean_top`, `optimalMinimaxConst_holderMean_top`.
* Corollary 4.6 (`\label{Ccos}`, lines 931–961):
  `sub_four_add_sqrt_two_div_le_cos_pi_div`, `sub_four_add_sqrt_two_div_eq_cos_pi_div_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_10197

/-! ### Geometric Mean Minimax Constant (Proposition 4.4) -/

private lemma isAdmissible_nonneg_of_mem {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsAdmissibleBoundarySeq p) (k : Set.Icc n m) : 0 ≤ p k := by
  by_cases hkn : k.1 = n
  · have hk : k = ⟨n, ⟨le_refl n, k.2.1.trans k.2.2⟩⟩ := Subtype.ext hkn
    rw [hk]; exact hp.1 _
  · by_cases hkm : k.1 = m
    · have hk : k = ⟨m, ⟨k.2.1.trans k.2.2, le_refl m⟩⟩ := Subtype.ext hkm
      rw [hk]; exact hp.2.1 _
    · exact (hp.2.2 k.1 ⟨by have := k.2.1; omega, by have := k.2.2; omega⟩).le

private lemma isAdmissible_pos_of_interior {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsAdmissibleBoundarySeq p) {i : ℤ} (hi1 : n + 1 ≤ i) (hi2 : i ≤ m - 1) :
    0 < p ⟨i, ⟨by omega, by omega⟩⟩ :=
  hp.2.2 i ⟨hi1, hi2⟩

private lemma prod_Icc_two_mul_nat (r : ℤ → ℝ) (d : ℕ) :
    ∏ j ∈ Finset.Icc (1 : ℤ) (2 * (d : ℤ)), r j =
      ∏ t ∈ Finset.range d, (r (2 * (t : ℤ) + 1) * r (2 * (t : ℤ) + 2)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← ih]
    have ha : (2 * ((d + 1 : ℕ) : ℤ)) = 2 * (d : ℤ) + 2 := by push_cast; ring
    have hp1 : Finset.Icc (1 : ℤ) (2 * (d : ℤ) + 2) =
        insert (2 * (d : ℤ) + 2) (Finset.Icc (1 : ℤ) (2 * (d : ℤ) + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hp2 : Finset.Icc (1 : ℤ) (2 * (d : ℤ) + 1) =
        insert (2 * (d : ℤ) + 1) (Finset.Icc (1 : ℤ) (2 * (d : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [ha, hp1, Finset.prod_insert (by simp), hp2, Finset.prod_insert (by simp)]
    ring

private lemma prod_neighborAvgRatios_ge_of_odd {n m : ℤ} (hnm : 2 ≤ m - n) (hodd : Odd (m - n))
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    (1 / 2 : ℝ) ^ (m - n - 1).toNat ≤
      ∏ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, neighborAvgRatios hnm p j := by
  obtain ⟨s, hs⟩ := hodd
  have hs_pos : 1 ≤ s := by omega
  let s' : ℕ := s.toNat
  have hs'_eq : (s' : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hk_eq : (m - n - 1).toNat = 2 * s' := by omega
  let r : ℤ → ℝ := fun j ↦
    if hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat then neighborAvgRatios hnm p ⟨j, hj⟩ else 1
  have hr_eq : ∀ (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat),
      neighborAvgRatios hnm p ⟨j, hj⟩ = r j := fun j hj ↦ by simp only [r, hj, ↓reduceDIte]
  have hprod_eq : ∏ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, neighborAvgRatios hnm p j =
      ∏ t ∈ Finset.range s', (r (2 * (t : ℤ) + 1) * r (2 * (t : ℤ) + 2)) := by
    have hm1 : m - n - 1 = 2 * (s' : ℤ) := by omega
    rw [← prod_Icc_two_mul_nat r s', ← hm1]
    refine Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
    · intro j _; have := j.2.1; have := j.2.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro j hj; have := Finset.mem_Icc.mp hj
      exact ⟨⟨j, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, rfl⟩
    · intro j _; exact hr_eq j.1 j.2
  rw [hprod_eq, hk_eq, pow_mul, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  have hterm : ∀ t : ℕ, t < s' → (1 / 4 : ℝ) ≤ r (2 * (t : ℤ) + 1) * r (2 * (t : ℤ) + 2) := by
    intro t ht
    have hj1 : (2 * (t : ℤ) + 1) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj2 : (2 * (t : ℤ) + 2) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hr_eq _ hj1, ← hr_eq _ hj2]
    simp only [neighborAvgRatios_apply]
    have hp1 : 0 < p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩ :=
      isAdmissible_pos_of_interior hp (by omega) (by omega)
    have hp2 : 0 < p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩ :=
      isAdmissible_pos_of_interior hp (by omega) (by omega)
    have h1 :
        p ⟨n + (2 * (t : ℤ) + 1) + 1, ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩) ≤
        (p ⟨n + (2 * (t : ℤ) + 1) - 1, ⟨by omega, by omega⟩⟩ +
            p ⟨n + (2 * (t : ℤ) + 1) + 1, ⟨by omega, by omega⟩⟩) /
          (2 * p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_left (isAdmissible_nonneg_of_mem hp _))
        (mul_pos two_pos hp1).le
    have h2 :
        p ⟨n + (2 * (t : ℤ) + 2) - 1, ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩) ≤
        (p ⟨n + (2 * (t : ℤ) + 2) - 1, ⟨by omega, by omega⟩⟩ +
            p ⟨n + (2 * (t : ℤ) + 2) + 1, ⟨by omega, by omega⟩⟩) /
          (2 * p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (isAdmissible_nonneg_of_mem hp _))
        (mul_pos two_pos hp2).le
    have hsub1 : (⟨n + (2 * (t : ℤ) + 1) + 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
        ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩ := Subtype.ext (by dsimp; omega)
    have hsub2 : (⟨n + (2 * (t : ℤ) + 2) - 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
        ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩ := Subtype.ext (by dsimp; omega)
    have hprod_id :
        (p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩)) *
        (p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩)) = 1 / 4 := by
      field_simp [hp1.ne', hp2.ne']; norm_num
    have hprod_id' :
        (p ⟨n + (2 * (t : ℤ) + 1) + 1, ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 1), ⟨by omega, by omega⟩⟩)) *
        (p ⟨n + (2 * (t : ℤ) + 2) - 1, ⟨by omega, by omega⟩⟩ /
          (2 * p ⟨n + (2 * (t : ℤ) + 2), ⟨by omega, by omega⟩⟩)) = 1 / 4 := by
      rw [hsub1, hsub2]
      exact hprod_id
    exact hprod_id'.symm.trans_le
      (mul_le_mul h1 h2 (div_nonneg (isAdmissible_nonneg_of_mem hp _) (mul_pos two_pos hp2).le)
        (div_nonneg (add_nonneg (isAdmissible_nonneg_of_mem hp _) (isAdmissible_nonneg_of_mem hp _))
          (mul_pos two_pos hp1).le))
  have hind : ∀ u : ℕ, u ≤ s' →
      ((1 / 4 : ℝ)) ^ u ≤ ∏ t ∈ Finset.range u, r (2 * (t : ℤ) + 1) * r (2 * (t : ℤ) + 2) := by
    intro u hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih (by omega)) (hterm u (by omega)) (by norm_num)
        ((by norm_num : (0 : ℝ) ≤ ((1 / 4 : ℝ)) ^ u).trans (ih (by omega)))
  exact hind s' le_rfl

/-- Proposition 4.4: for `2 ≤ m - n` and every admissible sequence `p` on
`{n, …, m}`, `(1 + (-1)^{m - n - 1}) / 4 ≤ G_{m - n - 1}(ratios(p))`. -/
theorem geomMean_neighborAvgRatios_ge {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    (1 + (-1 : ℝ) ^ (m - n - 1).toNat) / 4 ≤
      geomMean (m - n - 1).toNat (neighborAvgRatios hnm p) := by
  rcases Int.even_or_odd (m - n) with heven | hodd
  · have hk_odd : Odd (m - n - 1).toNat := by
      obtain ⟨t, ht⟩ := heven
      refine ⟨(t - 1).toNat, ?_⟩
      omega
    rw [hk_odd.neg_one_pow]
    norm_num
    exact geomMean_nonneg (neighborAvgRatios_nonneg hnm hp)
  · have hk_even : Even (m - n - 1).toNat := by
      obtain ⟨t, ht⟩ := hodd
      refine ⟨t.toNat, ?_⟩
      omega
    rw [hk_even.neg_one_pow]
    norm_num
    have hk1 : 1 ≤ (m - n - 1).toNat := by omega
    have hk0 : ((m - n - 1).toNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [geomMean_of_one_le hk1]
    have hpow := Real.rpow_le_rpow (by positivity)
      (prod_neighborAvgRatios_ge_of_odd hnm hodd hp)
      (by positivity : (0 : ℝ) ≤ 1 / (m - n - 1).toNat)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hk0,
      Real.rpow_one] at hpow
    exact hpow

private noncomputable def alternatingEpsSeq (n m : ℤ) (ε : ℝ) (i : Set.Icc n m) : ℝ :=
  if Even (i.1 - n) then ε else 1

private lemma isAdmissibleBoundarySeq_alternatingEpsSeq (n m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    IsAdmissibleBoundarySeq (alternatingEpsSeq n m ε) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp only [alternatingEpsSeq]; split_ifs; exacts [hε.le, zero_le_one]
  · simp only [alternatingEpsSeq]; split_ifs; exacts [hε.le, zero_le_one]
  · simp only [alternatingEpsSeq]; split_ifs; exacts [hε, zero_lt_one]

private lemma geomMean_neighborAvgRatios_alternatingEpsSeq_of_even {n m : ℤ} (hnm : 2 ≤ m - n)
    (heven : Even (m - n)) {ε : ℝ} (hε : 0 < ε) :
    geomMean (m - n - 1).toNat (neighborAvgRatios hnm (alternatingEpsSeq n m ε)) =
      ε ^ (1 / ((m - n - 1).toNat : ℝ)) := by
  obtain ⟨s, hs⟩ := heven
  let s' : ℕ := s.toNat
  have hs'_eq : (s' : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hs'_ge1 : 1 ≤ s' := by omega
  have hk1 : 1 ≤ (m - n - 1).toNat := by omega
  rw [geomMean_of_one_le hk1]
  congr 1
  let r : ℤ → ℝ := fun j ↦
    if hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat then
      neighborAvgRatios hnm (alternatingEpsSeq n m ε) ⟨j, hj⟩
    else 1
  have hr_eq : ∀ (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat),
      neighborAvgRatios hnm (alternatingEpsSeq n m ε) ⟨j, hj⟩ = r j := fun j hj ↦ by
    simp only [r, hj, ↓reduceDIte]
  have hr_odd : ∀ t : ℕ, t < s' → r (2 * (t : ℤ) + 1) = ε := fun t ht ↦ by
    have hj : (2 * (t : ℤ) + 1) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hr_eq _ hj]
    simp only [neighborAvgRatios_apply, alternatingEpsSeq]
    have he1 : Even (n + (2 * (t : ℤ) + 1) - 1 - n) := ⟨t, by ring⟩
    have he2 : Even (n + (2 * (t : ℤ) + 1) + 1 - n) := ⟨t + 1, by ring⟩
    have ho : ¬ Even (n + (2 * (t : ℤ) + 1) - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t, by ring⟩
    simp only [he1, he2, ho, ↓reduceIte]
    ring
  have hr_even : ∀ t : ℕ, t < s' - 1 → r (2 * (t : ℤ) + 2) = ε⁻¹ := fun t ht ↦ by
    have hj : (2 * (t : ℤ) + 2) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hr_eq _ hj]
    simp only [neighborAvgRatios_apply, alternatingEpsSeq]
    have ho1 : ¬ Even (n + (2 * (t : ℤ) + 2) - 1 - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t, by ring⟩
    have ho2 : ¬ Even (n + (2 * (t : ℤ) + 2) + 1 - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t + 1, by ring⟩
    have he : Even (n + (2 * (t : ℤ) + 2) - n) := ⟨t + 1, by ring⟩
    simp only [ho1, ho2, he, ↓reduceIte]
    field_simp [hε.ne']; norm_num
  have hprod : ∏ j ∈ Finset.Icc (1 : ℤ) (m - n - 1), r j = ε := by
    have hind : ∀ d : ℕ, 1 ≤ d → d ≤ s' →
        ∏ j ∈ Finset.Icc (1 : ℤ) (2 * (d : ℤ) - 1), r j = ε := by
      intro d hd1 hds
      induction d with
      | zero => omega
      | succ d ih =>
        rcases eq_or_lt_of_le hd1 with h1 | hd2
        · have hd0 : d = 0 := by omega
          subst hd0
          have hIcc : Finset.Icc (1 : ℤ) (2 * ((1 : ℕ) : ℤ) - 1) = {1} := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
          rw [hIcc, Finset.prod_singleton]
          simpa using hr_odd 0 (by omega)
        · have hp1 : Finset.Icc (1 : ℤ) (2 * ((d + 1 : ℕ) : ℤ) - 1) =
              insert (2 * (d : ℤ) + 1) (Finset.Icc (1 : ℤ) (2 * (d : ℤ))) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hp2 : Finset.Icc (1 : ℤ) (2 * (d : ℤ)) =
              insert (2 * ((d - 1 : ℕ) : ℤ) + 2) (Finset.Icc (1 : ℤ) (2 * (d : ℤ) - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot1 : 2 * (d : ℤ) + 1 ∉ Finset.Icc (1 : ℤ) (2 * (d : ℤ)) := by
            simp only [Finset.mem_Icc]; omega
          have hnot2 : 2 * ((d - 1 : ℕ) : ℤ) + 2 ∉ Finset.Icc (1 : ℤ) (2 * (d : ℤ) - 1) := by
            simp only [Finset.mem_Icc]; omega
          rw [hp1, Finset.prod_insert hnot1, hp2, Finset.prod_insert hnot2,
            ih (by omega) (by omega), hr_odd d (by omega), hr_even (d - 1) (by omega)]
          field_simp [hε.ne']
    have hm1 : m - n - 1 = 2 * (s' : ℤ) - 1 := by omega
    rw [hm1]
    exact hind s' hs'_ge1 le_rfl
  calc
    ∏ j : Set.Icc (1 : ℤ) (m - n - 1).toNat,
        neighborAvgRatios hnm (alternatingEpsSeq n m ε) j
      = ∏ j ∈ Finset.Icc (1 : ℤ) (m - n - 1), r j := by
        refine Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
        · intro j _; have := j.2.1; have := j.2.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro j hj; have := Finset.mem_Icc.mp hj
          exact ⟨⟨j, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, rfl⟩
        · intro j _; exact hr_eq j.1 j.2
    _ = ε := hprod

private noncomputable def symmetricEpsSeq (n m : ℤ) (ε : ℝ) (i : Set.Icc n m) : ℝ :=
  if Even (i.1 - n) then ε ^ ((m - i.1 - 1) / 2).toNat else ε ^ ((i.1 - n - 1) / 2).toNat

private lemma isAdmissibleBoundarySeq_symmetricEpsSeq (n m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    IsAdmissibleBoundarySeq (symmetricEpsSeq n m ε) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ _ ↦ ?_⟩
  · simp only [symmetricEpsSeq]; split_ifs; exacts [pow_nonneg hε.le _, pow_nonneg hε.le _]
  · simp only [symmetricEpsSeq]; split_ifs; exacts [pow_nonneg hε.le _, pow_nonneg hε.le _]
  · simp only [symmetricEpsSeq]; split_ifs; exacts [pow_pos hε _, pow_pos hε _]

private lemma geomMean_neighborAvgRatios_symmetricEpsSeq_of_odd {n m : ℤ} (hnm : 2 ≤ m - n)
    (hodd : Odd (m - n)) {ε : ℝ} (hε : 0 < ε) :
    geomMean (m - n - 1).toNat (neighborAvgRatios hnm (symmetricEpsSeq n m ε)) =
      (1 + ε) / 2 := by
  obtain ⟨s, hs⟩ := hodd
  let s' : ℕ := s.toNat
  have hs'_eq : (s' : ℤ) = s := Int.toNat_of_nonneg (by omega)
  have hs'_ge1 : 1 ≤ s' := by omega
  have hk_eq : (m - n - 1).toNat = 2 * s' := by omega
  have hk1 : 1 ≤ (m - n - 1).toNat := by omega
  have hk0 : ((m - n - 1).toNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [geomMean_of_one_le hk1]
  let r : ℤ → ℝ := fun j ↦
    if hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat then
      neighborAvgRatios hnm (symmetricEpsSeq n m ε) ⟨j, hj⟩
    else 1
  have hr_eq : ∀ (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat),
      neighborAvgRatios hnm (symmetricEpsSeq n m ε) ⟨j, hj⟩ = r j := fun j hj ↦ by
    simp only [r, hj, ↓reduceDIte]
  have hpair : ∀ t : ℕ, t < s' →
      r (2 * (t : ℤ) + 1) * r (2 * (t : ℤ) + 2) = ((1 + ε) / 2) ^ 2 := fun t ht ↦ by
    have hj1 : (2 * (t : ℤ) + 1) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj2 : (2 * (t : ℤ) + 2) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← hr_eq _ hj1, ← hr_eq _ hj2]
    simp only [neighborAvgRatios_apply, symmetricEpsSeq]
    have he1 : Even (n + (2 * (t : ℤ) + 1) - 1 - n) := ⟨t, by ring⟩
    have he2 : Even (n + (2 * (t : ℤ) + 1) + 1 - n) := ⟨t + 1, by ring⟩
    have ho1 : ¬ Even (n + (2 * (t : ℤ) + 1) - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t, by ring⟩
    have ho2 : ¬ Even (n + (2 * (t : ℤ) + 2) + 1 - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t + 1, by ring⟩
    have he3 : Even (n + (2 * (t : ℤ) + 2) - n) := ⟨t + 1, by ring⟩
    have ho3 : ¬ Even (n + (2 * (t : ℤ) + 2) - 1 - n) := by
      rw [Int.not_even_iff_odd]; exact ⟨t, by ring⟩
    simp only [he1, he2, ho1, ho2, he3, ho3, ↓reduceIte]
    have ha : ((m - (n + (2 * (t : ℤ) + 1) - 1) - 1) / 2).toNat = (s' - 1 - t) + 1 := by omega
    have hb : ((m - (n + (2 * (t : ℤ) + 1) + 1) - 1) / 2).toNat = s' - 1 - t := by omega
    have hc : ((n + (2 * (t : ℤ) + 1) - n - 1) / 2).toNat = t := by omega
    have hd : ((n + (2 * (t : ℤ) + 2) - 1 - n - 1) / 2).toNat = t := by omega
    have he_exp : ((n + (2 * (t : ℤ) + 2) + 1 - n - 1) / 2).toNat = t + 1 := by omega
    have hf : ((m - (n + (2 * (t : ℤ) + 2)) - 1) / 2).toNat = s' - 1 - t := by omega
    rw [ha, hb, hc, hd, he_exp, hf, pow_succ, pow_succ]
    have hp1 : ε ^ (s' - 1 - t) ≠ 0 := pow_ne_zero _ hε.ne'
    have hp2 : ε ^ t ≠ 0 := pow_ne_zero _ hε.ne'
    field_simp [hp1, hp2]
    ring
  have hprod : ∏ j : Set.Icc (1 : ℤ) (m - n - 1).toNat,
      neighborAvgRatios hnm (symmetricEpsSeq n m ε) j = ((1 + ε) / 2) ^ (m - n - 1).toNat := by
    have h1 : ∏ j : Set.Icc (1 : ℤ) (m - n - 1).toNat,
        neighborAvgRatios hnm (symmetricEpsSeq n m ε) j =
        ∏ j ∈ Finset.Icc (1 : ℤ) (m - n - 1), r j := by
      refine Finset.prod_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j _; have := j.2.1; have := j.2.2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro j hj; have := Finset.mem_Icc.mp hj
        exact ⟨⟨j, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, rfl⟩
      · intro j _; exact hr_eq j.1 j.2
    have hm1 : m - n - 1 = 2 * (s' : ℤ) := by omega
    rw [h1, hm1, prod_Icc_two_mul_nat r s',
      Finset.prod_congr rfl fun t ht ↦ hpair t (Finset.mem_range.mp ht),
      Finset.prod_const, Finset.card_range, show (2 * (s' : ℤ)).toNat = 2 * s' by omega, pow_mul]
  rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel hk0,
    Real.rpow_one]

/-- Proposition 4.4: `(1 + (-1)^{m - n - 1}) / 4` is the greatest minimax lower
bound for the `(m - n - 1)`-variable geometric mean (`2 ≤ m - n`). -/
theorem isGreatest_minimaxLowerBound_geomMean {n m : ℤ} (hnm : 2 ≤ m - n) :
    IsGreatest {c : ℝ | IsMinimaxLowerBound hnm (geomMean (m - n - 1).toNat) c}
      ((1 + (-1 : ℝ) ^ (m - n - 1).toNat) / 4) := by
  refine ⟨⟨?_, fun _ hp ↦ geomMean_neighborAvgRatios_ge hnm hp⟩, fun c hc ↦ ?_⟩
  · rcases Nat.even_or_odd (m - n - 1).toNat with he | ho
    · rw [he.neg_one_pow]; norm_num
    · rw [ho.neg_one_pow]; norm_num
  · rcases Int.even_or_odd (m - n) with heven | hodd
    · have hk_odd : Odd (m - n - 1).toNat := by
        obtain ⟨t, ht⟩ := heven
        refine ⟨(t - 1).toNat, ?_⟩
        omega
      rw [hk_odd.neg_one_pow]
      norm_num
      by_contra! hc_pos
      have hk0 : ((m - n - 1).toNat : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let ε : ℝ := (c / 2) ^ (m - n - 1).toNat
      have hε : 0 < ε := pow_pos (by linarith) _
      have hle := hc.2 (alternatingEpsSeq n m ε) (isAdmissibleBoundarySeq_alternatingEpsSeq n m hε)
      rw [geomMean_neighborAvgRatios_alternatingEpsSeq_of_even hnm heven hε] at hle
      have hε_pow : ε ^ (1 / ((m - n - 1).toNat : ℝ)) = c / 2 := by
        dsimp [ε]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel hk0,
          Real.rpow_one]
      rw [hε_pow] at hle
      linarith
    · have hk_even : Even (m - n - 1).toNat := by
        obtain ⟨t, ht⟩ := hodd
        refine ⟨t.toNat, ?_⟩
        omega
      rw [hk_even.neg_one_pow]
      norm_num
      by_contra! hc_gt
      have hε : 0 < c - 1 / 2 := by linarith
      have hle := hc.2 (symmetricEpsSeq n m (c - 1 / 2))
        (isAdmissibleBoundarySeq_symmetricEpsSeq n m hε)
      rw [geomMean_neighborAvgRatios_symmetricEpsSeq_of_odd hnm hodd hε] at hle
      linarith

/-- Proposition 4.4: `C_{G_{m - n - 1}} = (1 + (-1)^{m - n - 1}) / 4`. -/
theorem optimalMinimaxConst_geomMean {n m : ℤ} (hnm : 2 ≤ m - n) :
    optimalMinimaxConst hnm (geomMean (m - n - 1).toNat) =
      (1 + (-1 : ℝ) ^ (m - n - 1).toNat) / 4 :=
  isGreatest_optimalMinimaxConst_of_isGreatest hnm (isGreatest_minimaxLowerBound_geomMean hnm)

/-! ### Maximum Mean Minimax Constant (Proposition 4.5) and Cosine Inequality (Corollary 4.6) -/

/-- Extremal sine sequence `p_i = sin((i - n) π / (m - n))` on `{n, …, m}` (`2 ≤ m - n`). -/
noncomputable def sineBoundarySeq (n m : ℤ) (i : Set.Icc n m) : ℝ :=
  Real.sin (((i.1 - n : ℝ) / ((m : ℝ) - (n : ℝ))) * Real.pi)

/-- Definitional unfolding of `sineBoundarySeq`. -/
theorem sineBoundarySeq_def (n m : ℤ) (i : Set.Icc n m) :
    sineBoundarySeq n m i = Real.sin (((i.1 - n : ℝ) / ((m : ℝ) - (n : ℝ))) * Real.pi) :=
  rfl

/-- `sineBoundarySeq n m` vanishes at `n` and `m` and is strictly positive on `{n + 1, …, m - 1}`
whenever `2 ≤ m - n`. -/
theorem isAdmissibleBoundarySeq_sineBoundarySeq {n m : ℤ} (hnm : 2 ≤ m - n) :
    IsAdmissibleBoundarySeq (sineBoundarySeq n m) := by
  have hden : (0 : ℝ) < (m : ℝ) - (n : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
  · simp [sineBoundarySeq_def]
  · simp only [sineBoundarySeq_def]
    rw [div_self hden.ne', one_mul, Real.sin_pi]
  · simp only [sineBoundarySeq_def]
    have hi1_r : (n : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hi.1
    have hi2_r : (i : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hi.2
    have h1 : (1 : ℝ) ≤ (i : ℝ) - (n : ℝ) := by linarith
    have h2 : (i : ℝ) - (n : ℝ) < (m : ℝ) - (n : ℝ) := by linarith
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (div_pos (by linarith) hden) Real.pi_pos
    · exact mul_lt_of_lt_one_left Real.pi_pos ((div_lt_one hden).mpr h2)

/-- Every neighbor-average ratio of `sineBoundarySeq n m` equals `cos(π / (m - n))`. -/
theorem neighborAvgRatios_sineBoundarySeq {n m : ℤ} (hnm : 2 ≤ m - n)
    (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) :
    neighborAvgRatios hnm (sineBoundarySeq n m) j =
      Real.cos (Real.pi / ((m : ℝ) - (n : ℝ))) := by
  have hden : (0 : ℝ) < (m : ℝ) - (n : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  have hj1 : 1 ≤ j.1 := j.2.1
  have hj2 : j.1 ≤ m - n - 1 := by have := j.2.2; omega
  have hp_pos : 0 < sineBoundarySeq n m ⟨n + j.1, ⟨by omega, by omega⟩⟩ :=
    isAdmissible_pos_of_interior (isAdmissibleBoundarySeq_sineBoundarySeq hnm) (by omega) (by omega)
  simp only [neighborAvgRatios_apply, sineBoundarySeq_def]
  let α : ℝ := ((j.1 : ℝ) / ((m : ℝ) - (n : ℝ))) * Real.pi
  let β : ℝ := Real.pi / ((m : ℝ) - (n : ℝ))
  have ha1 : (((n + j.1 - 1 : ℤ) : ℝ) - (n : ℝ)) / ((m : ℝ) - (n : ℝ)) * Real.pi = α - β := by
    dsimp [α, β]; push_cast; ring
  have ha2 : (((n + j.1 + 1 : ℤ) : ℝ) - (n : ℝ)) / ((m : ℝ) - (n : ℝ)) * Real.pi = α + β := by
    dsimp [α, β]; push_cast; ring
  have ha0 : (((n + j.1 : ℤ) : ℝ) - (n : ℝ)) / ((m : ℝ) - (n : ℝ)) * Real.pi = α := by
    dsimp [α]; push_cast; ring
  rw [ha1, ha2, ha0, Real.sin_sub, Real.sin_add]
  have hsin_ne : Real.sin α ≠ 0 := by
    have : Real.sin α = sineBoundarySeq n m ⟨n + j.1, ⟨by omega, by omega⟩⟩ := by
      simp only [sineBoundarySeq_def, ha0]
    rw [this]; exact hp_pos.ne'
  dsimp [β]
  field_simp [hsin_ne]
  ring

/-- The maximum of the neighbor-average ratios of `sineBoundarySeq n m` equals
`cos(π / (m - n))`. -/
theorem holderMean_top_neighborAvgRatios_sineBoundarySeq {n m : ℤ} (hnm : 2 ≤ m - n) :
    holderMean ⊤ (m - n - 1).toNat (neighborAvgRatios hnm (sineBoundarySeq n m)) =
      Real.cos (Real.pi / ((m : ℝ) - (n : ℝ))) := by
  have hk1 : 1 ≤ (m - n - 1).toNat := by omega
  rw [holderMean_top hk1]
  simp only [neighborAvgRatios_sineBoundarySeq]
  exact Finset.sup'_const _ _

private lemma cos_pi_div_sub_nonneg {n m : ℤ} (hnm : 2 ≤ m - n) :
    0 ≤ Real.cos (Real.pi / ((m : ℝ) - (n : ℝ))) := by
  have hd_r : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
  apply Real.cos_nonneg_of_mem_Icc
  refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi / ((m : ℝ) - (n : ℝ)) by positivity], ?_⟩
  rw [div_le_div_iff₀ (by positivity) two_pos]
  nlinarith [Real.pi_pos]

/-- Proposition 4.5: for `2 ≤ m - n` and every admissible sequence `p` on
`{n, …, m}`, `cos(π / (m - n)) ≤ H_{∞, m - n - 1}(ratios(p))`. -/
theorem cos_pi_div_le_holderMean_top_neighborAvgRatios {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    Real.cos (Real.pi / ((m : ℝ) - (n : ℝ))) ≤
      holderMean ⊤ (m - n - 1).toNat (neighborAvgRatios hnm p) := by
  have hk1 : 1 ≤ (m - n - 1).toNat := by omega
  let q : ℝ := holderMean ⊤ (m - n - 1).toNat (neighborAvgRatios hnm p)
  have hq_ge : ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      (p ⟨i - 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ +
        p ⟨i + 1, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) /
        (2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩) ≤ q := by
    intro i hi
    have hj : (i - n) ∈ Set.Icc (1 : ℤ) (m - n - 1).toNat :=
      Set.mem_Icc.mpr ⟨by have := hi.1; omega, by have := hi.2; omega⟩
    have hle : neighborAvgRatios hnm p ⟨i - n, hj⟩ ≤ q := by
      change neighborAvgRatios hnm p ⟨i - n, hj⟩ ≤
        holderMean ⊤ (m - n - 1).toNat (neighborAvgRatios hnm p)
      rw [holderMean_top hk1]
      exact Finset.le_sup' (neighborAvgRatios hnm p) (Finset.mem_univ _)
    simpa [neighborAvgRatios_apply] using hle
  have hq_nonneg : 0 ≤ q := by
    have h0 := neighborAvgRatios_nonneg hnm hp ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hk1⟩⟩
    have h1 : neighborAvgRatios hnm p ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by exact_mod_cast hk1⟩⟩ ≤ q := by
      change _ ≤ holderMean ⊤ (m - n - 1).toNat (neighborAvgRatios hnm p)
      rw [holderMean_top hk1]
      exact Finset.le_sup' (neighborAvgRatios hnm p) (Finset.mem_univ _)
    exact h0.trans h1
  have hq_conc : IsQConcave q p := by
    intro i hi
    have hle := hq_ge i hi
    have hpos : 0 < 2 * p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
      mul_pos two_pos (isAdmissible_pos_of_interior hp hi.1 hi.2)
    have hmul := (div_le_iff₀ hpos).mp hle
    linarith
  have hSk : ∀ (d : ℕ) (hd : n + (d : ℤ) ≤ m - 1),
      0 ≤ (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q ∧
        (Polynomial.Chebyshev.U ℝ ((d : ℤ) - 1)).eval q *
          p ⟨n + (d : ℤ) + 1, ⟨by omega, by omega⟩⟩ ≤
        (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q *
          p ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.cast_zero, Polynomial.Chebyshev.U_zero, Polynomial.eval_one, zero_le_one,
        zero_sub, Polynomial.Chebyshev.U_neg_one, Polynomial.eval_zero, zero_mul, one_mul,
        true_and]
      exact isAdmissible_nonneg_of_mem hp _
    | succ d ih =>
      intro hd
      obtain ⟨hU_nonneg, hstep⟩ := ih (by omega)
      have hrec := hq_conc (n + (d : ℤ) + 1) ⟨by omega, by omega⟩
      have ha1 : (⟨n + (d : ℤ) + 1 - 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
          ⟨n + (d : ℤ), ⟨by omega, by omega⟩⟩ :=
        Subtype.ext (by dsimp; omega)
      have ha2 : (⟨n + (d : ℤ) + 1 + 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
          ⟨n + ((d + 1 : ℕ) : ℤ) + 1, ⟨by omega, by omega⟩⟩ :=
        Subtype.ext (by dsimp; omega)
      have ha0 : (⟨n + (d : ℤ) + 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
          ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ :=
        Subtype.ext (by dsimp; omega)
      rw [ha1, ha2, ha0] at hrec
      have hmul1 := mul_le_mul_of_nonneg_left hrec hU_nonneg
      have hU_rec := congr_arg (Polynomial.eval q) (Polynomial.Chebyshev.U_add_one ℝ (d : ℤ))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X] at hU_rec
      have hb1 : ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) := by push_cast; ring
      have hb2 : ((d + 1 : ℕ) : ℤ) = (d : ℤ) + 1 := by push_cast; ring
      have hU_prev_eq : (Polynomial.Chebyshev.U ℝ (((d + 1 : ℕ) : ℤ) - 1)).eval q =
          (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q :=
        congr_arg (fun k : ℤ ↦ (Polynomial.Chebyshev.U ℝ k).eval q) hb1
      have hU_curr_eq : (Polynomial.Chebyshev.U ℝ ((d + 1 : ℕ) : ℤ)).eval q =
          (Polynomial.Chebyshev.U ℝ ((d : ℤ) + 1)).eval q :=
        congr_arg (fun k : ℤ ↦ (Polynomial.Chebyshev.U ℝ k).eval q) hb2
      rw [hU_prev_eq, hU_curr_eq]
      have hineq :
          (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q *
            p ⟨n + ((d + 1 : ℕ) : ℤ) + 1, ⟨by omega, by omega⟩⟩ ≤
          (Polynomial.Chebyshev.U ℝ ((d : ℤ) + 1)).eval q *
            p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ := by
        have hsub_eq : (⟨n + (d : ℤ) + 1, ⟨by omega, by omega⟩⟩ : Set.Icc n m) =
            ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ :=
          Subtype.ext (by dsimp; omega)
        rw [hsub_eq] at hstep
        linear_combination hmul1 + hstep -
          p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ * hU_rec
      have hp_next_pos : 0 < p ⟨n + ((d + 1 : ℕ) : ℤ), ⟨by omega, by omega⟩⟩ :=
        isAdmissible_pos_of_interior hp (by omega) (by omega)
      have hU_next_nonneg : 0 ≤ (Polynomial.Chebyshev.U ℝ ((d : ℤ) + 1)).eval q := by
        have hlhs_nonneg : 0 ≤ (Polynomial.Chebyshev.U ℝ (d : ℤ)).eval q *
            p ⟨n + ((d + 1 : ℕ) : ℤ) + 1, ⟨by omega, by omega⟩⟩ :=
          mul_nonneg hU_nonneg (isAdmissible_nonneg_of_mem hp _)
        nlinarith [hlhs_nonneg.trans hineq]
      exact ⟨hU_next_nonneg, hineq⟩
  have hSk_plus : ∀ (d : ℕ) (hd : n + (d : ℤ) ≤ m - 1),
      Real.cos (Real.pi / (((d : ℤ) + 1 : ℤ) : ℝ)) ≤ q := by
    intro d
    induction d with
    | zero =>
      intro _
      have hcos : Real.cos (Real.pi / (((0 : ℤ) + 1 : ℤ) : ℝ)) = -1 := by simp
      linarith
    | succ d ih =>
      intro hd
      rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd_pos
      · have hU1 := (hSk 1 hd).1
        simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
          Polynomial.eval_ofNat, Polynomial.eval_X] at hU1
        have hcos : Real.cos (Real.pi / (((1 : ℤ) + 1 : ℤ) : ℝ)) = 0 := by
          have : Real.pi / (((1 : ℤ) + 1 : ℤ) : ℝ) = Real.pi / 2 := by push_cast; ring
          rw [this, Real.cos_pi_div_two]
        linarith
      · have hprev := ih (by omega)
        have hU_nonneg := (hSk (d + 1) hd).1
        by_contra! hlt
        have hj_ge2 : (2 : ℤ) ≤ ((d + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
        have hcos_lt :
            Real.cos (2 * Real.pi / ((((d + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ)) <
              Real.cos (Real.pi / (((d : ℤ) + 1 : ℤ) : ℝ)) := by
          have ha_pos : (0 : ℝ) < (((d : ℤ) + 1 : ℤ) : ℝ) := by push_cast; positivity
          have hb_pos : (0 : ℝ) < ((((d + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by push_cast; positivity
          apply Real.strictAntiOn_cos
          · refine ⟨by positivity, ?_⟩
            rw [div_le_iff₀ ha_pos]
            have h1le : (1 : ℝ) ≤ (((d : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
            nlinarith [Real.pi_pos]
          · refine ⟨by positivity, ?_⟩
            rw [div_le_iff₀ hb_pos]
            have h2le : (2 : ℝ) ≤ ((((d + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
            nlinarith [Real.pi_pos]
          · rw [div_lt_div_iff₀ ha_pos hb_pos]
            have hlt_r : ((((d + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) <
                2 * (((d : ℤ) + 1 : ℤ) : ℝ) := by
              push_cast
              have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
              linarith
            nlinarith [Real.pi_pos]
        have hU_neg := eval_U_neg_of_mem_Ioo_cos hj_ge2 (hcos_lt.trans_le hprev) hlt
        have hidx : (((d + 1 : ℕ) : ℤ) + 1) - 1 = ((d + 1 : ℕ) : ℤ) := by ring
        rw [hidx] at hU_neg
        linarith
  let d₀ : ℕ := (m - n - 1).toNat
  have hd₀_eq : (d₀ : ℤ) = m - n - 1 := Int.toNat_of_nonneg (by omega)
  have hfinal := hSk_plus d₀ (by omega)
  have hden_eq : (((d₀ : ℤ) + 1 : ℤ) : ℝ) = (m : ℝ) - (n : ℝ) := by
    have h : (d₀ : ℤ) + 1 = m - n := by omega
    exact_mod_cast h
  rwa [hden_eq] at hfinal

/-- Proposition 4.5: `cos(π / (m - n))` is the greatest minimax lower bound for
the `(m - n - 1)`-variable maximum mean (`2 ≤ m - n`). -/
theorem isGreatest_minimaxLowerBound_holderMean_top {n m : ℤ} (hnm : 2 ≤ m - n) :
    IsGreatest {c : ℝ | IsMinimaxLowerBound hnm (holderMean ⊤ (m - n - 1).toNat) c}
      (Real.cos (Real.pi / ((m : ℝ) - (n : ℝ)))) := by
  refine ⟨⟨cos_pi_div_sub_nonneg hnm,
    fun _ hp ↦ cos_pi_div_le_holderMean_top_neighborAvgRatios hnm hp⟩, fun c hc ↦ ?_⟩
  have hle := hc.2 (sineBoundarySeq n m) (isAdmissibleBoundarySeq_sineBoundarySeq hnm)
  rwa [holderMean_top_neighborAvgRatios_sineBoundarySeq hnm] at hle

/-- Proposition 4.5: `C_{H_{∞, m - n - 1}} = cos(π / (m - n))`. -/
theorem optimalMinimaxConst_holderMean_top {n m : ℤ} (hnm : 2 ≤ m - n) :
    optimalMinimaxConst hnm (holderMean ⊤ (m - n - 1).toNat) =
      Real.cos (Real.pi / ((m : ℝ) - (n : ℝ))) :=
  isGreatest_optimalMinimaxConst_of_isGreatest hnm (isGreatest_minimaxLowerBound_holderMean_top hnm)

/-- Corollary 4.6: for every integer `m ≥ 3`,
`(m - 4 + √2) / (m - 2) ≤ cos(π / m)`. -/
theorem sub_four_add_sqrt_two_div_le_cos_pi_div {m : ℤ} (hm : 3 ≤ m) :
    ((m : ℝ) - 4 + Real.sqrt 2) / ((m : ℝ) - 2) ≤ Real.cos (Real.pi / (m : ℝ)) := by
  rcases eq_or_lt_of_le hm with rfl | hm4
  · push_cast
    rw [Real.cos_pi_div_three]
    have hsqrt : Real.sqrt 2 ≤ 3 / 2 := by
      have hsq : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  · have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
    have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith
    have hcos_pos : 0 < Real.cos (Real.pi / (m : ℝ)) := by
      apply Real.cos_pos_of_mem_Ioo
      refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (m : ℝ) by positivity], ?_⟩
      rw [div_lt_div_iff₀ (by linarith) two_pos]
      nlinarith [Real.pi_pos]
    have hbound : ∀ r : ℝ, 1 ≤ r →
        holderMinimaxLowerBound 0 m r ≤ Real.cos (Real.pi / (m : ℝ)) := by
      intro r hr
      have h0 := holderMean_neighborAvgRatios_ge (n := 0) (m := m) (by omega)
        (zero_lt_one.trans_le hr) (isAdmissibleBoundarySeq_sineBoundarySeq (n := 0) (by omega))
      have hk1 : 1 ≤ (m - 0 - 1).toNat := by omega
      have hconst : holderMean (r : EReal) (m - 0 - 1).toNat
          (neighborAvgRatios (n := 0) (m := m) (by omega) (sineBoundarySeq 0 m)) =
          Real.cos (Real.pi / (m : ℝ)) := by
        have hfun : neighborAvgRatios (n := 0) (m := m) (by omega) (sineBoundarySeq 0 m) =
            fun _ ↦ Real.cos (Real.pi / (m : ℝ)) := by
          ext j
          rw [neighborAvgRatios_sineBoundarySeq]
          simp only [Int.cast_zero, sub_zero]
        rw [hfun]
        exact holderMean_const hk1 (r : EReal) hcos_pos
      rwa [hconst] at h0
    let a : ℝ := ((m : ℝ) - 2) / ((m : ℝ) - 1)
    have ha_pos : 0 < a := div_pos hm2_pos hm1_pos
    have ht1 : Filter.Tendsto (fun r : ℝ ↦ (1 : ℝ) / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have ht_pow1 : Filter.Tendsto (fun r : ℝ ↦ a ^ ((1 : ℝ) / r)) Filter.atTop (nhds 1) := by
      have hrew : (fun r : ℝ ↦ a ^ ((1 : ℝ) / r)) =
          fun r : ℝ ↦ Real.exp (Real.log a * ((1 : ℝ) / r)) := by
        ext r; exact Real.rpow_def_of_pos ha_pos _
      rw [hrew, ← Real.exp_zero]
      exact Real.continuous_exp.tendsto 0 |>.comp (by simpa using ht1.const_mul (Real.log a))
    have ht_exp : Filter.Tendsto (fun r : ℝ ↦ (1 - r) / (2 * r))
        Filter.atTop (nhds (-(1 / 2 : ℝ))) := by
      refine Filter.Tendsto.congr' ?_
        (by simpa using (ht1.const_mul (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ))
      filter_upwards [Filter.eventually_ne_atTop (0 : ℝ)] with r hr0
      field_simp [hr0]
    have ht_pow2 : Filter.Tendsto (fun r : ℝ ↦ (2 : ℝ) ^ ((1 - r) / (2 * r)))
        Filter.atTop (nhds ((2 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      have hrew : (fun r : ℝ ↦ (2 : ℝ) ^ ((1 - r) / (2 * r))) =
          fun r : ℝ ↦ Real.exp (Real.log 2 * ((1 - r) / (2 * r))) := by
        ext r; exact Real.rpow_def_of_pos two_pos _
      rw [hrew, Real.rpow_def_of_pos two_pos]
      exact Real.continuous_exp.tendsto _ |>.comp (ht_exp.const_mul (Real.log 2))
    have hsqrt_id : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
      let y : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) + (2 : ℝ) ^ (-(1 / 2 : ℝ))
      have hy_pos : 0 < y := by dsimp [y]; positivity
      have hysq : y ^ 2 = 2 := by
        calc
          y ^ 2 = 4 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by dsimp [y]; ring
          _ = 4 * (2 : ℝ) ^ (-(1 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
          _ = 2 := by rw [Real.rpow_neg_one]; norm_num
      have hsq_eq : y ^ 2 = Real.sqrt 2 ^ 2 := by rw [hysq, Real.sq_sqrt zero_le_two]
      exact (sq_eq_sq₀ hy_pos.le (Real.sqrt_nonneg 2)).mp hsq_eq
    have ht_rhs : Filter.Tendsto
        (fun r : ℝ ↦ a ^ ((1 : ℝ) / r) *
          (((2 : ℝ) ^ ((1 - r) / (2 * r)) + ((m : ℝ) - 4) +
            (2 : ℝ) ^ ((1 - r) / (2 * r))) / ((m : ℝ) - 2)))
        Filter.atTop (nhds (((m : ℝ) - 4 + Real.sqrt 2) / ((m : ℝ) - 2))) := by
      have hnum := (ht_pow2.add (tendsto_const_nhds (x := ((m : ℝ) - 4)))).add ht_pow2
      have hdiv := hnum.div_const ((m : ℝ) - 2)
      have hmul := ht_pow1.mul hdiv
      have hlim : (1 : ℝ) *
          (((2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((m : ℝ) - 4) + (2 : ℝ) ^ (-(1 / 2 : ℝ))) /
            ((m : ℝ) - 2)) =
          ((m : ℝ) - 4 + Real.sqrt 2) / ((m : ℝ) - 2) := by
        have hsum : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + ((m : ℝ) - 4) + (2 : ℝ) ^ (-(1 / 2 : ℝ)) =
            (m : ℝ) - 4 + Real.sqrt 2 := by linarith [hsqrt_id]
        rw [one_mul, hsum]
      rwa [hlim] at hmul
    refine le_of_tendsto ht_rhs (Filter.eventually_atTop.mpr ⟨1, fun r hr1 ↦ ?_⟩)
    have hb := hbound r hr1
    rw [holderMinimaxLowerBound_of_one_le (n := 0) (by omega) hr1] at hb
    simpa [a] using hb

/-- Corollary 4.6: equality holds at `m = 4`, where both sides equal `√2 / 2`. -/
theorem sub_four_add_sqrt_two_div_eq_cos_pi_div_four :
    ((4 : ℝ) - 4 + Real.sqrt 2) / ((4 : ℝ) - 2) = Real.cos (Real.pi / (4 : ℝ)) := by
  rw [Real.cos_pi_div_four]
  ring

end Papers.arxiv_2112_10197
