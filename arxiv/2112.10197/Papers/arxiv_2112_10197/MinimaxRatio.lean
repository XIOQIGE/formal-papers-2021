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

public import Papers.arxiv_2112_10197.HolderMean

/-!
# Minimax Neighbor-Ratio Constants for Arithmetic and Power Means

This module formalizes the minimax problem for interior neighbor-average ratios of
boundary-nonnegative, interior-positive sequences on `{n, …, m}` (`2 ≤ m - n`) in Section 4 of
Molnár and Páles (`arXiv:2112.10197v1`), establishing the general upper bound `C_M ≤ 1`, the
exact arithmetic-mean minimax constant `C_A = (m - n - 2) / (m - n - 1)` (Proposition 4.1), and
the piecewise and odd-span power-mean lower bounds with sharpness cases (Proposition 4.3).

## Main declarations

* Admissible sequences, neighbor-average ratios & optimal minimax constant `C_M`:
  * `IsAdmissibleBoundarySeq`, `isAdmissibleBoundarySeq_def`:
    nonnegativity at endpoints `n, m` and strict positivity on `{n + 1, …, m - 1}`.
  * `neighborAvgRatios`, `neighborAvgRatios_def`, `neighborAvgRatios_apply`,
    `neighborAvgRatios_nonneg`, `neighborAvgRatios_pos`, `neighborAvgRatios_const_one`:
    the `(m - n - 1)`-tuple of ratios `(p_{i-1} + p_{i+1}) / (2 p_i)`.
  * `IsMinimaxLowerBound`, `optimalMinimaxConst`, `optimalMinimaxConst_le_one`,
    `isGreatest_optimalMinimaxConst_of_isGreatest`:
    optimal nonnegative minimax constant `C_M` and general upper bound `C_M ≤ 1`.
* Arithmetic-mean minimax constant (`Proposition 4.1`):
  * `arithMean_neighborAvgRatios_ge`, `zeroBoundaryOnesSeq`,
    `isAdmissibleBoundarySeq_zeroBoundaryOnesSeq`,
    `arithMean_neighborAvgRatios_zeroBoundaryOnesSeq`,
    `isGreatest_minimaxLowerBound_arithMean`, `optimalMinimaxConst_arithMean`:
    `C_{A_{m - n - 1}} = (m - n - 2) / (m - n - 1)`.
* Power-mean minimax lower bounds (`Proposition 4.3`):
  * `holderMinimaxLowerBound`, `holderMean_neighborAvgRatios_ge`,
    `holderMinimaxLowerBound_le_optimalMinimaxConst`,
    `isGreatest_minimaxLowerBound_holderMean_of_sharp`,
    `optimalMinimaxConst_holderMean_of_sharp`,
    `one_half_le_holderMean_neighborAvgRatios_of_odd`,
    `one_half_le_optimalMinimaxConst_holderMean_of_odd`:
    piecewise lower bounds on `C_{H_{r, m - n - 1}}`, sharpness when `m ∈ {n + 2, n + 3, n + 4}` or
    `r = 1`, and the odd-span lower bound `C_{H_{r, m - n - 1}} ≥ 1 / 2`.

## Source correspondence

Formalizes lines 598–629 and 774–825 of Section 4 in Molnár and Páles (`arXiv:2112.10197v1`):
* Minimax problem setup and `C_M ≤ 1` (lines 600–605):
  `IsAdmissibleBoundarySeq`, `neighborAvgRatios`, `IsMinimaxLowerBound`, `optimalMinimaxConst`,
  `optimalMinimaxConst_le_one`, `isGreatest_optimalMinimaxConst_of_isGreatest`.
* Proposition 4.1 (`\label{PAM}`, lines 609–628):
  `arithMean_neighborAvgRatios_ge`, `zeroBoundaryOnesSeq`,
  `arithMean_neighborAvgRatios_zeroBoundaryOnesSeq`,
  `isGreatest_minimaxLowerBound_arithMean`, `optimalMinimaxConst_arithMean`.
* Proposition 4.3 (`\label{PPM}`, lines 774–825):
  `holderMinimaxLowerBound`, `holderMean_neighborAvgRatios_ge`,
  `holderMinimaxLowerBound_le_optimalMinimaxConst`,
  `isGreatest_minimaxLowerBound_holderMean_of_sharp`,
  `optimalMinimaxConst_holderMean_of_sharp`,
  `one_half_le_holderMean_neighborAvgRatios_of_odd`,
  `one_half_le_optimalMinimaxConst_holderMean_of_odd`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_10197

/-! ### Admissible Boundary Sequences, Neighbor Ratios, and Optimal Constant `C_M` -/

/-- A sequence `p : Set.Icc n m → ℝ` (`n ≤ m`) is admissible for the minimax neighbor-ratio
problem if `p_n ≥ 0`, `p_m ≥ 0`, and `p_i > 0` for all interior indices `i ∈ {n + 1, …, m - 1}`. -/
def IsAdmissibleBoundarySeq {n m : ℤ} (p : Set.Icc n m → ℝ) : Prop :=
  (∀ hn : n ∈ Set.Icc n m, 0 ≤ p ⟨n, hn⟩) ∧
    (∀ hm : m ∈ Set.Icc n m, 0 ≤ p ⟨m, hm⟩) ∧
    ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
      0 < p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩

/-- Definitional unfolding of `IsAdmissibleBoundarySeq`. -/
theorem isAdmissibleBoundarySeq_def {n m : ℤ} (p : Set.Icc n m → ℝ) :
    IsAdmissibleBoundarySeq p ↔
      (∀ hn : n ∈ Set.Icc n m, 0 ≤ p ⟨n, hn⟩) ∧
        (∀ hm : m ∈ Set.Icc n m, 0 ≤ p ⟨m, hm⟩) ∧
        ∀ (i : ℤ) (hi : i ∈ Set.Icc (n + 1) (m - 1)),
          0 < p ⟨i, ⟨by have := hi.1; omega, by have := hi.2; omega⟩⟩ :=
  Iff.rfl

private lemma one_le_toNat_sub_one {n m : ℤ} (hnm : 2 ≤ m - n) :
    1 ≤ (m - n - 1).toNat := by
  omega

private lemma toNat_sub_one_cast {n m : ℤ} (hnm : 2 ≤ m - n) :
    (((m - n - 1).toNat : ℕ) : ℤ) = m - n - 1 :=
  Int.toNat_of_nonneg (by omega)

private lemma toNat_sub_one_real {n m : ℤ} (hnm : 2 ≤ m - n) :
    (((m - n - 1).toNat : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) - 1 := by
  have h : (((m - n - 1).toNat : ℕ) : ℤ) = m - n - 1 := toNat_sub_one_cast hnm
  exact_mod_cast h

/-- The `(m - n - 1)`-tuple of neighbor average ratios
`j ↦ (p_{n + j - 1} + p_{n + j + 1}) / (2 p_{n + j})` for `j ∈ {1, …, m - n - 1}` (`2 ≤ m - n`). -/
noncomputable def neighborAvgRatios {n m : ℤ} (hnm : 2 ≤ m - n)
    (p : Set.Icc n m → ℝ) (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) : ℝ :=
  (p ⟨n + j.1 - 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ +
    p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) /
    (2 * p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩)

/-- Definitional unfolding of `neighborAvgRatios`. -/
theorem neighborAvgRatios_def {n m : ℤ} (hnm : 2 ≤ m - n)
    (p : Set.Icc n m → ℝ) (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) :
    neighborAvgRatios hnm p j =
      (p ⟨n + j.1 - 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ +
        p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) /
        (2 * p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) :=
  rfl

@[simp, grind =]
theorem neighborAvgRatios_apply {n m : ℤ} (hnm : 2 ≤ m - n)
    (p : Set.Icc n m → ℝ) (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) :
    neighborAvgRatios hnm p j =
      (p ⟨n + j.1 - 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ +
        p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) /
        (2 * p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) :=
  rfl

private lemma IsAdmissibleBoundarySeq.nonneg_of_mem {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsAdmissibleBoundarySeq p) (k : Set.Icc n m) : 0 ≤ p k := by
  by_cases hkn : k.1 = n
  · have hk : k = ⟨n, ⟨le_refl n, k.2.1.trans k.2.2⟩⟩ := Subtype.ext hkn
    rw [hk]
    exact hp.1 _
  · by_cases hkm : k.1 = m
    · have hk : k = ⟨m, ⟨k.2.1.trans k.2.2, le_refl m⟩⟩ := Subtype.ext hkm
      rw [hk]
      exact hp.2.1 _
    · exact (hp.2.2 k.1 ⟨by have := k.2.1; omega, by have := k.2.2; omega⟩).le

private lemma IsAdmissibleBoundarySeq.pos_of_interior {n m : ℤ} {p : Set.Icc n m → ℝ}
    (hp : IsAdmissibleBoundarySeq p) {i : ℤ} (hi1 : n + 1 ≤ i) (hi2 : i ≤ m - 1) :
    0 < p ⟨i, ⟨by omega, by omega⟩⟩ :=
  hp.2.2 i ⟨hi1, hi2⟩

/-- For any admissible sequence `p` on `{n, …, m}` (`2 ≤ m - n`), every entry of
`neighborAvgRatios hnm p` is nonnegative. -/
theorem neighborAvgRatios_nonneg {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p)
    (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) :
    0 ≤ neighborAvgRatios hnm p j := by
  have hj1 : 1 ≤ j.1 := j.2.1
  have hj2 : j.1 ≤ m - n - 1 := by have := j.2.2; omega
  rw [neighborAvgRatios_apply]
  exact div_nonneg (add_nonneg (hp.nonneg_of_mem _) (hp.nonneg_of_mem _))
    (mul_pos two_pos (hp.pos_of_interior (by omega) (by omega))).le

/-- For `3 ≤ m - n` and an admissible sequence `p`, every entry of
`neighborAvgRatios (by omega) p` is strictly positive. -/
theorem neighborAvgRatios_pos {n m : ℤ} (hnm : 3 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p)
    (j : Set.Icc (1 : ℤ) (m - n - 1).toNat) :
    0 < neighborAvgRatios (by omega) p j := by
  have hj1 : 1 ≤ j.1 := j.2.1
  have hj2 : j.1 ≤ m - n - 1 := by have := j.2.2; omega
  rw [neighborAvgRatios_apply]
  refine div_pos ?_ (mul_pos two_pos (hp.pos_of_interior (by omega) (by omega)))
  by_cases hj_eq1 : j.1 = 1
  · have hpos : 0 < p ⟨n + j.1 + 1, ⟨by omega, by omega⟩⟩ :=
      hp.pos_of_interior (by omega) (by omega)
    linarith [hp.nonneg_of_mem ⟨n + j.1 - 1, ⟨by omega, by omega⟩⟩]
  · have hpos : 0 < p ⟨n + j.1 - 1, ⟨by omega, by omega⟩⟩ :=
      hp.pos_of_interior (by omega) (by omega)
    linarith [hp.nonneg_of_mem ⟨n + j.1 + 1, ⟨by omega, by omega⟩⟩]

/-- Evaluating `neighborAvgRatios` on the constant sequence `(1, …, 1)` gives `(1, …, 1)`. -/
@[simp, grind =]
theorem neighborAvgRatios_const_one {n m : ℤ} (hnm : 2 ≤ m - n) :
    neighborAvgRatios hnm (fun _ ↦ 1) = fun _ ↦ 1 := by
  ext j
  simp only [neighborAvgRatios_apply]
  norm_num

/-- Predicate stating that `c ≥ 0` is a uniform lower bound for `M (neighborAvgRatios hnm p)`
over all admissible sequences `p` on `{n, …, m}`. -/
def IsMinimaxLowerBound {n m : ℤ} (hnm : 2 ≤ m - n)
    (M : (Set.Icc (1 : ℤ) (m - n - 1).toNat → ℝ) → ℝ) (c : ℝ) : Prop :=
  0 ≤ c ∧ ∀ p : Set.Icc n m → ℝ, IsAdmissibleBoundarySeq p → c ≤ M (neighborAvgRatios hnm p)

/-- The optimal minimax constant `C_M` for an `(m - n - 1)`-variable mean `M`: the supremum of all
`c ≥ 0` such that `c ≤ M (neighborAvgRatios hnm p)` for every admissible sequence `p`. -/
noncomputable def optimalMinimaxConst {n m : ℤ} (hnm : 2 ≤ m - n)
    (M : (Set.Icc (1 : ℤ) (m - n - 1).toNat → ℝ) → ℝ) : ℝ :=
  sSup {c : ℝ | IsMinimaxLowerBound hnm M c}

/-- If `M (1, …, 1) = 1`, then testing `p ≡ 1` shows `optimalMinimaxConst hnm M ≤ 1`. -/
theorem optimalMinimaxConst_le_one {n m : ℤ} (hnm : 2 ≤ m - n)
    {M : (Set.Icc (1 : ℤ) (m - n - 1).toNat → ℝ) → ℝ} (hM1 : M (fun _ ↦ 1) = 1) :
    optimalMinimaxConst hnm M ≤ 1 := by
  by_cases hne : {c : ℝ | IsMinimaxLowerBound hnm M c}.Nonempty
  · refine csSup_le hne fun c hc ↦ ?_
    have hadm : IsAdmissibleBoundarySeq (fun _ : Set.Icc n m ↦ (1 : ℝ)) :=
      ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one⟩
    have hle := hc.2 (fun _ ↦ 1) hadm
    rwa [neighborAvgRatios_const_one, hM1] at hle
  · rw [optimalMinimaxConst, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

/-- When `c₀` is the greatest element of `{c | IsMinimaxLowerBound hnm M c}`,
`optimalMinimaxConst hnm M = c₀`. -/
theorem isGreatest_optimalMinimaxConst_of_isGreatest {n m : ℤ} (hnm : 2 ≤ m - n)
    {M : (Set.Icc (1 : ℤ) (m - n - 1).toNat → ℝ) → ℝ} {c₀ : ℝ}
    (hc₀ : IsGreatest {c : ℝ | IsMinimaxLowerBound hnm M c} c₀) :
    optimalMinimaxConst hnm M = c₀ :=
  hc₀.csSup_eq

/-! ### Arithmetic Mean Minimax Constant (Proposition 4.1) -/

private def extZeroSeq {n m : ℤ} (p : Set.Icc n m → ℝ) (i : ℤ) : ℝ :=
  if hi : i ∈ Set.Icc n m then p ⟨i, hi⟩ else 0

private lemma extZeroSeq_eq {n m : ℤ} (p : Set.Icc n m → ℝ) {i : ℤ} (hi : i ∈ Set.Icc n m) :
    extZeroSeq p i = p ⟨i, hi⟩ := by
  simp only [extZeroSeq, hi, ↓reduceDIte]

private lemma sum_neighborAvgRatios_eq_extZeroSeq {n m : ℤ} (hnm : 2 ≤ m - n)
    (p : Set.Icc n m → ℝ) :
    ∑ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, neighborAvgRatios hnm p j =
      ∑ i ∈ Finset.Icc (n + 1) (m - 1),
        (extZeroSeq p (i - 1) + extZeroSeq p (i + 1)) / (2 * extZeroSeq p i) := by
  refine Finset.sum_bij (fun j _ ↦ n + j.1) ?_ ?_ ?_ ?_
  · intro j _
    have hj1 := j.2.1; have hj2 := j.2.2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro _ _ _ _ h
    exact Subtype.ext (by omega)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    exact ⟨⟨i - n, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _
    have hj1 := j.2.1; have hj2 := j.2.2
    simp only [neighborAvgRatios_apply]
    rw [extZeroSeq_eq p ⟨by omega, by omega⟩, extZeroSeq_eq p ⟨by omega, by omega⟩,
      extZeroSeq_eq p ⟨by omega, by omega⟩]

/-- Proposition 4.1: for `2 ≤ m - n` and every admissible sequence `p` on
`{n, …, m}`, the arithmetic mean of the neighbor-average ratios is at least
`(m - n - 2) / (m - n - 1)`. -/
theorem arithMean_neighborAvgRatios_ge {n m : ℤ} (hnm : 2 ≤ m - n)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    ((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1) ≤
      arithMean (m - n - 1).toNat (neighborAvgRatios hnm p) := by
  rw [arithMean_def, toNat_sub_one_real hnm]
  have hden : (0 : ℝ) < (m : ℝ) - (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  rcases eq_or_lt_of_le hnm with hnm2 | hnm3
  · have hnum : (m : ℝ) - (n : ℝ) - 2 = 0 := by
      have : (m : ℝ) - (n : ℝ) = 2 := by exact_mod_cast hnm2.symm
      linarith
    rw [hnum, zero_div]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ neighborAvgRatios_nonneg hnm hp j) hden.le
  · refine div_le_div_of_nonneg_right ?_ hden.le
    rw [sum_neighborAvgRatios_eq_extZeroSeq]
    have hP_pos : ∀ i ∈ Finset.Icc (n + 1) (m - 1), 0 < extZeroSeq p i := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      rw [extZeroSeq_eq p ⟨by omega, by omega⟩]
      exact hp.pos_of_interior hi.1 hi.2
    have hPn_nonneg : 0 ≤ extZeroSeq p n := by
      rw [extZeroSeq_eq p ⟨le_rfl, by omega⟩]
      exact hp.nonneg_of_mem _
    have hPm_nonneg : 0 ≤ extZeroSeq p m := by
      rw [extZeroSeq_eq p ⟨by omega, le_rfl⟩]
      exact hp.nonneg_of_mem _
    have hrewrite :
        ∑ i ∈ Finset.Icc (n + 1) (m - 1),
          (extZeroSeq p (i - 1) + extZeroSeq p (i + 1)) / (2 * extZeroSeq p i) =
        (∑ i ∈ Finset.Icc (n + 1) (m - 1), extZeroSeq p (i - 1) / (2 * extZeroSeq p i)) +
          (∑ i ∈ Finset.Icc (n + 1) (m - 1), extZeroSeq p (i + 1) / (2 * extZeroSeq p i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ add_div _ _ _
    rw [hrewrite]
    have hpeelL : Finset.Icc (n + 1) (m - 1) =
        insert (n + 1) (Finset.Icc (n + 2) (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpeelR : Finset.Icc (n + 1) (m - 1) =
        insert (m - 1) (Finset.Icc (n + 1) (m - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotL : n + 1 ∉ Finset.Icc (n + 2) (m - 1) := by simp only [Finset.mem_Icc]; omega
    have hnotR : m - 1 ∉ Finset.Icc (n + 1) (m - 2) := by simp only [Finset.mem_Icc]; omega
    have hshift : ∑ i ∈ Finset.Icc (n + 2) (m - 1),
        extZeroSeq p (i - 1) / (2 * extZeroSeq p i) =
        ∑ i ∈ Finset.Icc (n + 1) (m - 2), extZeroSeq p i / (2 * extZeroSeq p (i + 1)) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_Icc] at hi ⊢; omega
      · intro _ _ _ _ h; omega
      · intro i hi; rw [Finset.mem_Icc] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i _; ring_nf
    have hsum1 : ∑ i ∈ Finset.Icc (n + 1) (m - 1),
        extZeroSeq p (i - 1) / (2 * extZeroSeq p i) =
        extZeroSeq p (n + 1 - 1) / (2 * extZeroSeq p (n + 1)) +
          ∑ i ∈ Finset.Icc (n + 1) (m - 2), extZeroSeq p i / (2 * extZeroSeq p (i + 1)) := by
      rw [hpeelL, Finset.sum_insert hnotL, hshift]
    have hsum2 : ∑ i ∈ Finset.Icc (n + 1) (m - 1),
        extZeroSeq p (i + 1) / (2 * extZeroSeq p i) =
        extZeroSeq p (m - 1 + 1) / (2 * extZeroSeq p (m - 1)) +
          ∑ i ∈ Finset.Icc (n + 1) (m - 2), extZeroSeq p (i + 1) / (2 * extZeroSeq p i) := by
      rw [hpeelR, Finset.sum_insert hnotR]
    rw [hsum1, hsum2, add_add_add_comm, ← Finset.sum_add_distrib]
    have hbd1 : 0 ≤ extZeroSeq p (n + 1 - 1) / (2 * extZeroSeq p (n + 1)) :=
      div_nonneg (by ring_nf; exact hPn_nonneg)
        (mul_pos two_pos (hP_pos (n + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))).le
    have hbd2 : 0 ≤ extZeroSeq p (m - 1 + 1) / (2 * extZeroSeq p (m - 1)) :=
      div_nonneg (by ring_nf; exact hPm_nonneg)
        (mul_pos two_pos (hP_pos (m - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).le
    have hpair : ((m : ℝ) - (n : ℝ) - 2) ≤
        ∑ i ∈ Finset.Icc (n + 1) (m - 2),
          (extZeroSeq p i / (2 * extZeroSeq p (i + 1)) +
            extZeroSeq p (i + 1) / (2 * extZeroSeq p i)) := by
      have hsum1s : ∑ _ ∈ Finset.Icc (n + 1) (m - 2), (1 : ℝ) = (m : ℝ) - (n : ℝ) - 2 := by
        simp only [Finset.sum_const, Int.card_Icc, add_sub_add_right_eq_sub, nsmul_eq_mul, mul_one]
        exact_mod_cast (show ((m - 2 - n).toNat : ℤ) = m - n - 2 by omega)
      rw [← hsum1s]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      have hpi : 0 < extZeroSeq p i := hP_pos i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
      have hpi1 : 0 < extZeroSeq p (i + 1) :=
        hP_pos (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      let x : ℝ := extZeroSeq p i / extZeroSeq p (i + 1)
      have hx : 0 < x := div_pos hpi hpi1
      have hamgm : 2 ≤ x + 1 / x := by
        have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
        have hmul : 2 * x ≤ (x + 1 / x) * x := by
          rw [add_mul, one_div_mul_cancel hx.ne']; nlinarith
        exact le_of_mul_le_mul_right hmul hx
      have hid : extZeroSeq p i / (2 * extZeroSeq p (i + 1)) +
          extZeroSeq p (i + 1) / (2 * extZeroSeq p i) = (1 / 2) * (x + 1 / x) := by
        dsimp only [x]; field_simp [hpi.ne', hpi1.ne']
      rw [hid]; linarith
    linarith

/-- Extremal boundary-zero sequence `(0, 1, …, 1, 0)` on `{n, …, m}`. -/
def zeroBoundaryOnesSeq (n m : ℤ) (i : Set.Icc n m) : ℝ :=
  if i.1 = n ∨ i.1 = m then 0 else 1

/-- `zeroBoundaryOnesSeq n m` is admissible on `{n, …, m}`. -/
theorem isAdmissibleBoundarySeq_zeroBoundaryOnesSeq (n m : ℤ) :
    IsAdmissibleBoundarySeq (zeroBoundaryOnesSeq n m) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
  · simp [zeroBoundaryOnesSeq]
  · simp [zeroBoundaryOnesSeq]
  · have h1 := hi.1; have h2 := hi.2
    simp only [zeroBoundaryOnesSeq]
    split_ifs with h
    · omega
    · exact zero_lt_one

/-- For `2 ≤ m - n`, `zeroBoundaryOnesSeq n m` attains `(m - n - 2) / (m - n - 1)` for the
arithmetic mean of neighbor-average ratios. -/
theorem arithMean_neighborAvgRatios_zeroBoundaryOnesSeq {n m : ℤ} (hnm : 2 ≤ m - n) :
    arithMean (m - n - 1).toNat (neighborAvgRatios hnm (zeroBoundaryOnesSeq n m)) =
      ((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1) := by
  rw [arithMean_def, toNat_sub_one_real hnm]
  congr 1
  rw [sum_neighborAvgRatios_eq_extZeroSeq]
  rcases eq_or_lt_of_le hnm with hnm2 | hnm3
  · have hm : m = n + 2 := by omega
    subst hm
    have hIcc : Finset.Icc (n + 1) (n + 2 - 1) = {n + 1} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hIcc, Finset.sum_singleton]
    simp only [extZeroSeq, zeroBoundaryOnesSeq, Set.mem_Icc]
    split_ifs <;> norm_num <;> omega
  · have hpeelL : Finset.Icc (n + 1) (m - 1) =
        insert (n + 1) (Finset.Icc (n + 2) (m - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hpeelR : Finset.Icc (n + 2) (m - 1) =
        insert (m - 1) (Finset.Icc (n + 2) (m - 2)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotL : n + 1 ∉ Finset.Icc (n + 2) (m - 1) := by simp only [Finset.mem_Icc]; omega
    have hnotR : m - 1 ∉ Finset.Icc (n + 2) (m - 2) := by simp only [Finset.mem_Icc]; omega
    rw [hpeelL, Finset.sum_insert hnotL, hpeelR, Finset.sum_insert hnotR]
    have hleft :
        (extZeroSeq (zeroBoundaryOnesSeq n m) (n + 1 - 1) +
          extZeroSeq (zeroBoundaryOnesSeq n m) (n + 1 + 1)) /
          (2 * extZeroSeq (zeroBoundaryOnesSeq n m) (n + 1)) = 1 / 2 := by
      simp only [extZeroSeq, zeroBoundaryOnesSeq, Set.mem_Icc]
      split_ifs <;> norm_num <;> omega
    have hright :
        (extZeroSeq (zeroBoundaryOnesSeq n m) (m - 1 - 1) +
          extZeroSeq (zeroBoundaryOnesSeq n m) (m - 1 + 1)) /
          (2 * extZeroSeq (zeroBoundaryOnesSeq n m) (m - 1)) = 1 / 2 := by
      simp only [extZeroSeq, zeroBoundaryOnesSeq, Set.mem_Icc]
      split_ifs <;> norm_num <;> omega
    have hmid :
        ∑ i ∈ Finset.Icc (n + 2) (m - 2),
          (extZeroSeq (zeroBoundaryOnesSeq n m) (i - 1) +
            extZeroSeq (zeroBoundaryOnesSeq n m) (i + 1)) /
            (2 * extZeroSeq (zeroBoundaryOnesSeq n m) i) = (m : ℝ) - (n : ℝ) - 3 := by
      have hcongr : ∀ i ∈ Finset.Icc (n + 2) (m - 2),
          (extZeroSeq (zeroBoundaryOnesSeq n m) (i - 1) +
            extZeroSeq (zeroBoundaryOnesSeq n m) (i + 1)) /
            (2 * extZeroSeq (zeroBoundaryOnesSeq n m) i) = 1 := by
        intro i hi; rw [Finset.mem_Icc] at hi
        simp only [extZeroSeq, zeroBoundaryOnesSeq, Set.mem_Icc]
        split_ifs <;> norm_num <;> omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
      have h : ((m - 2 + 1 - (n + 2)).toNat : ℤ) = m - n - 3 := by omega
      exact_mod_cast h
    rw [hleft, hright, hmid]
    ring

/-- Proposition 4.1: `(m - n - 2) / (m - n - 1)` is the greatest minimax lower
bound for the `(m - n - 1)`-variable arithmetic mean (`2 ≤ m - n`). -/
theorem isGreatest_minimaxLowerBound_arithMean {n m : ℤ} (hnm : 2 ≤ m - n) :
    IsGreatest {c : ℝ | IsMinimaxLowerBound hnm (arithMean (m - n - 1).toNat) c}
      (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) := by
  refine ⟨⟨div_nonneg ?_ ?_, fun _ hp ↦ arithMean_neighborAvgRatios_ge hnm hp⟩, ?_⟩
  · have : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  · have : (2 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  · intro c hc
    have hle := hc.2 (zeroBoundaryOnesSeq n m) (isAdmissibleBoundarySeq_zeroBoundaryOnesSeq n m)
    rwa [arithMean_neighborAvgRatios_zeroBoundaryOnesSeq hnm] at hle

/-- Proposition 4.1: `C_{A_{m - n - 1}} = (m - n - 2) / (m - n - 1)`. -/
theorem optimalMinimaxConst_arithMean {n m : ℤ} (hnm : 2 ≤ m - n) :
    optimalMinimaxConst hnm (arithMean (m - n - 1).toNat) =
      ((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1) :=
  isGreatest_optimalMinimaxConst_of_isGreatest hnm (isGreatest_minimaxLowerBound_arithMean hnm)

/-! ### Power-Mean Minimax Lower Bounds (Proposition 4.3) -/

/-- Piecewise lower bound for `C_{H_{r, m - n - 1}}` (`2 ≤ m - n`, `0 < r`) in Proposition 4.3:
`0` if `m = n + 2`, `1 / 2` if `m = n + 3`,
`((2^{(1 - r)/2} + (m - n - 4) + 2^{(1 - r)/2}) / (m - n - 1))^{1/r}` if `m ≥ n + 4` and `r ≤ 1`,
and `((m - n - 2) / (m - n - 1))^{1/r} * (2^{(1 - r)/(2r)} + (m - n - 4) + 2^{(1 - r)/(2r)}) /
(m - n - 2)` if `m ≥ n + 4` and `1 < r`. -/
noncomputable def holderMinimaxLowerBound (n m : ℤ) (r : ℝ) : ℝ :=
  if m = n + 2 then 0
  else if m = n + 3 then 1 / 2
  else if r ≤ 1 then
    ((2 ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / 2)) /
      ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r)
  else
    (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r) *
      ((2 ^ ((1 - r) / (2 * r)) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / (2 * r))) /
        ((m : ℝ) - (n : ℝ) - 2))

/-- Definitional unfolding of `holderMinimaxLowerBound`. -/
theorem holderMinimaxLowerBound_def (n m : ℤ) (r : ℝ) :
    holderMinimaxLowerBound n m r =
      if m = n + 2 then 0
      else if m = n + 3 then 1 / 2
      else if r ≤ 1 then
        ((2 ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / 2)) /
          ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r)
      else
        (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r) *
          ((2 ^ ((1 - r) / (2 * r)) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / (2 * r))) /
            ((m : ℝ) - (n : ℝ) - 2)) :=
  rfl

/-- Evaluation of `holderMinimaxLowerBound` when `m = n + 2`. -/
@[simp, grind =]
theorem holderMinimaxLowerBound_add_two (n : ℤ) (r : ℝ) :
    holderMinimaxLowerBound n (n + 2) r = 0 := by
  simp [holderMinimaxLowerBound_def]

/-- Evaluation of `holderMinimaxLowerBound` when `m = n + 3`. -/
@[simp, grind =]
theorem holderMinimaxLowerBound_add_three (n : ℤ) (r : ℝ) :
    holderMinimaxLowerBound n (n + 3) r = 1 / 2 := by
  simp [holderMinimaxLowerBound_def]

/-- Evaluation of `holderMinimaxLowerBound` for `m ≥ n + 4` and `r ≤ 1`. -/
theorem holderMinimaxLowerBound_of_le_one {n m : ℤ} (hm : n + 4 ≤ m) {r : ℝ} (hr : r ≤ 1) :
    holderMinimaxLowerBound n m r =
      ((2 ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / 2)) /
        ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r) := by
  have h2 : m ≠ n + 2 := by omega
  have h3 : m ≠ n + 3 := by omega
  simp only [holderMinimaxLowerBound_def, h2, h3, hr, ↓reduceIte]

/-- Evaluation of `holderMinimaxLowerBound` for `m ≥ n + 4` and `1 ≤ r` (agreeing with the
`r ≤ 1` branch at `r = 1`). -/
theorem holderMinimaxLowerBound_of_one_le {n m : ℤ} (hm : n + 4 ≤ m) {r : ℝ} (hr : 1 ≤ r) :
    holderMinimaxLowerBound n m r =
      (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r) *
        ((2 ^ ((1 - r) / (2 * r)) + ((m : ℝ) - (n : ℝ) - 4) + 2 ^ ((1 - r) / (2 * r))) /
          ((m : ℝ) - (n : ℝ) - 2)) := by
  have h2 : m ≠ n + 2 := by omega
  have h3 : m ≠ n + 3 := by omega
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp only [holderMinimaxLowerBound_def, h2, h3, le_refl, ↓reduceIte]
    norm_num
    have hden : (m : ℝ) - (n : ℝ) - 2 ≠ 0 := by
      have : (n : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    field_simp [hden]
  · simp only [holderMinimaxLowerBound_def, h2, h3, not_le.mpr hgt, ↓reduceIte]

/-- At `r = 1`, `holderMinimaxLowerBound n m 1` equals `(m - n - 2) / (m - n - 1)` for all
`2 ≤ m - n`. -/
theorem holderMinimaxLowerBound_one {n m : ℤ} (hnm : 2 ≤ m - n) :
    holderMinimaxLowerBound n m 1 = ((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1) := by
  rcases eq_or_lt_of_le hnm with h2 | hgt
  · have hm : m = n + 2 := by omega
    subst hm; simp
  · rcases eq_or_lt_of_le (show 3 ≤ m - n by omega) with h3 | h4
    · have hm : m = n + 3 := by omega
      subst hm; simp; norm_num
    · rw [holderMinimaxLowerBound_of_le_one (by omega) le_rfl]
      norm_num; ring

private lemma reciprocalShiftPowerSum_le_two_rpow_mul_sum {n m : ℤ} (hnm : 3 ≤ m - n)
    {r : ℝ} (hr : 0 < r) {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    reciprocalShiftPowerSum r (m - n - 2).toNat
      (fun j ↦ p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ /
        p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩) ≤
      (2 : ℝ) ^ r *
        ∑ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, (neighborAvgRatios (by omega) p j) ^ r := by
  let k : ℕ := (m - n - 2).toNat
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hk_z : (k : ℤ) = m - n - 2 := Int.toNat_of_nonneg (by omega)
  have hP_pos : ∀ i ∈ Finset.Icc (n + 1) (m - 1), 0 < extZeroSeq p i := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [extZeroSeq_eq p ⟨by omega, by omega⟩]
    exact hp.pos_of_interior hi.1 hi.2
  have hPn : 0 ≤ extZeroSeq p n := by
    rw [extZeroSeq_eq p ⟨le_rfl, by omega⟩]
    exact hp.nonneg_of_mem _
  have hPm : 0 ≤ extZeroSeq p m := by
    rw [extZeroSeq_eq p ⟨by omega, le_rfl⟩]
    exact hp.nonneg_of_mem _
  let u : Set.Icc (1 : ℤ) k → ℝ := fun j ↦
    p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ /
      p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩
  let uz : ℤ → ℝ := fun j ↦ extZeroSeq p (n + j + 1) / extZeroSeq p (n + j)
  have huz : ∀ (j : ℤ) (hj : j ∈ Set.Icc (1 : ℤ) k), uz j = u ⟨j, hj⟩ := fun j hj ↦ by
    dsimp [uz, u]
    have hj1 := hj.1; have hj2 := hj.2
    rw [extZeroSeq_eq p ⟨by omega, by omega⟩, extZeroSeq_eq p ⟨by omega, by omega⟩]
  rw [reciprocalShiftPowerSum_of_one_le r hk_pos]
  have hF_int :
      u ⟨1, Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk_pos⟩⟩ ^ r +
        (∑ i ∈ (Finset.Icc (1 : ℤ) ((k : ℤ) - 1)).attach,
          (1 / u ⟨i.1, Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
              by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩ +
            u ⟨i.1 + 1, Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
              by have := (Finset.mem_Icc.mp i.2).2; omega⟩⟩) ^ r) +
        1 / (u ⟨k, Set.mem_Icc.mpr ⟨by exact_mod_cast hk_pos, le_refl _⟩⟩ ^ r) =
      uz 1 ^ r +
        (∑ i ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (1 / uz i + uz (i + 1)) ^ r) +
        1 / (uz k ^ r) := by
    rw [← huz 1 (Set.mem_Icc.mpr ⟨le_refl 1, by exact_mod_cast hk_pos⟩),
      ← huz k (Set.mem_Icc.mpr ⟨by exact_mod_cast hk_pos, le_refl _⟩)]
    congr 1; congr 1
    rw [← Finset.sum_attach (s := Finset.Icc (1 : ℤ) ((k : ℤ) - 1))
      (f := fun i ↦ (1 / uz i + uz (i + 1)) ^ r)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [huz i.1 (Set.mem_Icc.mpr ⟨(Finset.mem_Icc.mp i.2).1,
          by have := (Finset.mem_Icc.mp i.2).2; omega⟩),
      huz (i.1 + 1) (Set.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; omega,
          by have := (Finset.mem_Icc.mp i.2).2; omega⟩)]
  rw [hF_int]
  have hR_sum :
      (2 : ℝ) ^ r *
        ∑ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, (neighborAvgRatios (by omega) p j) ^ r =
      ∑ i ∈ Finset.Icc (n + 1) (m - 1), ((extZeroSeq p (i - 1) + extZeroSeq p (i + 1)) /
        extZeroSeq p i) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ ↦ n + j.1) ?_ ?_ ?_ ?_
    · intro j _; have hj1 := j.2.1; have hj2 := j.2.2; rw [Finset.mem_Icc]; omega
    · intro _ _ _ _ h; exact Subtype.ext (by omega)
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨⟨i - n, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro j _
      have hj1 := j.2.1; have hj2 := j.2.2
      simp only [neighborAvgRatios_apply]
      rw [extZeroSeq_eq p ⟨by omega, by omega⟩, extZeroSeq_eq p ⟨by omega, by omega⟩,
        extZeroSeq_eq p ⟨by omega, by omega⟩]
      have hpos : 0 < p ⟨n + j.1, ⟨by omega, by omega⟩⟩ :=
        hp.pos_of_interior (by omega) (by omega)
      have hnn : 0 ≤ (p ⟨n + j.1 - 1, ⟨by omega, by omega⟩⟩ +
          p ⟨n + j.1 + 1, ⟨by omega, by omega⟩⟩) /
          (2 * p ⟨n + j.1, ⟨by omega, by omega⟩⟩) :=
        div_nonneg (add_nonneg (hp.nonneg_of_mem _) (hp.nonneg_of_mem _))
          (mul_pos two_pos hpos).le
      rw [← Real.mul_rpow two_pos.le hnn]
      congr 1
      field_simp [hpos.ne']
  rw [hR_sum]
  have hpeelL : Finset.Icc (n + 1) (m - 1) =
      insert (n + 1) (Finset.Icc (n + 2) (m - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hpeelR : Finset.Icc (n + 2) (m - 1) =
      insert (m - 1) (Finset.Icc (n + 2) (m - 2)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotL : n + 1 ∉ Finset.Icc (n + 2) (m - 1) := by simp only [Finset.mem_Icc]; omega
  have hnotR : m - 1 ∉ Finset.Icc (n + 2) (m - 2) := by simp only [Finset.mem_Icc]; omega
  rw [hpeelL, Finset.sum_insert hnotL, hpeelR, Finset.sum_insert hnotR]
  have htermL : uz 1 ^ r ≤ ((extZeroSeq p (n + 1 - 1) + extZeroSeq p (n + 1 + 1)) /
      extZeroSeq p (n + 1)) ^ r := by
    have hpos1 : 0 < extZeroSeq p (n + 1) :=
      hP_pos (n + 1) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hpos2 : 0 < extZeroSeq p (n + 2) :=
      hP_pos (n + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have h1 : uz 1 = extZeroSeq p (n + 2) / extZeroSeq p (n + 1) := by dsimp [uz]; ring_nf
    rw [h1]
    refine Real.rpow_le_rpow (div_nonneg hpos2.le hpos1.le) ?_ hr.le
    refine div_le_div_of_nonneg_right ?_ hpos1.le
    have hidx1 : n + 1 - 1 = n := by ring
    have hidx2 : n + 1 + 1 = n + 2 := by ring
    rw [hidx1, hidx2]; linarith
  have htermR : 1 / (uz k ^ r) ≤ ((extZeroSeq p (m - 1 - 1) + extZeroSeq p (m - 1 + 1)) /
      extZeroSeq p (m - 1)) ^ r := by
    have hpos1 : 0 < extZeroSeq p (m - 1) :=
      hP_pos (m - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hpos2 : 0 < extZeroSeq p (m - 2) :=
      hP_pos (m - 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have huzk : uz k = extZeroSeq p (m - 1) / extZeroSeq p (m - 2) := by
      dsimp [uz]
      rw [show n + (k : ℤ) + 1 = m - 1 by omega, show n + (k : ℤ) = m - 2 by omega]
    rw [huzk, one_div, ← Real.inv_rpow (div_nonneg hpos1.le hpos2.le), inv_div]
    refine Real.rpow_le_rpow (div_nonneg hpos2.le hpos1.le) ?_ hr.le
    refine div_le_div_of_nonneg_right ?_ hpos1.le
    have hidx1 : m - 1 - 1 = m - 2 := by ring
    have hidx2 : m - 1 + 1 = m := by ring
    rw [hidx1, hidx2]; linarith
  have hmid :
      ∑ j ∈ Finset.Icc (1 : ℤ) ((k : ℤ) - 1), (1 / uz j + uz (j + 1)) ^ r =
        ∑ i ∈ Finset.Icc (n + 2) (m - 2),
          ((extZeroSeq p (i - 1) + extZeroSeq p (i + 1)) / extZeroSeq p i) ^ r := by
    refine Finset.sum_bij (fun j _ ↦ n + j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
    · intro _ _ _ _ h; omega
    · intro i hi; rw [Finset.mem_Icc] at hi
      exact ⟨i - n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      have hpos : 0 < extZeroSeq p (n + j + 1) :=
        hP_pos (n + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp [uz]
      congr 1
      have ha1 : n + (j + 1) + 1 = n + j + 1 + 1 := by ring
      have ha2 : n + (j + 1) = n + j + 1 := by ring
      have ha3 : n + j + 1 - 1 = n + j := by ring
      rw [ha1, ha2, ha3]
      field_simp [hpos.ne']
  rw [hmid]
  linarith

private lemma holderMean_neighborAvgRatios_ge_of_rpow_le {n m : ℤ} (hnm : 3 ≤ m - n)
    {r : ℝ} (hr : 0 < r) {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p)
    {B : ℝ} (hB : 0 ≤ B)
    (hB_le : B ≤ reciprocalShiftPowerSum r (m - n - 2).toNat
      (fun j ↦ p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ /
        p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩)) :
    (B / ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1))) ^ (1 / r) ≤
      holderMean (r : EReal) (m - n - 1).toNat (neighborAvgRatios (by omega) p) := by
  have hk1 : 1 ≤ (m - n - 1).toNat := one_le_toNat_sub_one (by omega)
  have hmn1_pos : (0 : ℝ) < (m : ℝ) - (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm
    linarith
  have hden_pos : 0 < (2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1) :=
    mul_pos (Real.rpow_pos_of_pos two_pos r) hmn1_pos
  rw [holderMean_coe_of_ne_zero hr.ne' hk1, toNat_sub_one_real (by omega)]
  refine Real.rpow_le_rpow (div_nonneg hB hden_pos.le) ?_ (by positivity)
  have hsum := hB_le.trans (reciprocalShiftPowerSum_le_two_rpow_mul_sum hnm hr hp)
  rw [div_le_div_iff₀ hden_pos hmn1_pos]
  calc
    B * ((m : ℝ) - (n : ℝ) - 1)
      ≤ ((2 : ℝ) ^ r *
          ∑ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, (neighborAvgRatios (by omega) p j) ^ r) *
          ((m : ℝ) - (n : ℝ) - 1) :=
        mul_le_mul_of_nonneg_right hsum hmn1_pos.le
    _ = (∑ j : Set.Icc (1 : ℤ) (m - n - 1).toNat, (neighborAvgRatios (by omega) p j) ^ r) *
          ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1)) := by ring

/-- Proposition 4.3: for `2 ≤ m - n`, `0 < r`, and every admissible sequence `p`
on `{n, …, m}`, `holderMinimaxLowerBound n m r ≤ H_{r, m - n - 1}(ratios(p))`. -/
theorem holderMean_neighborAvgRatios_ge {n m : ℤ} (hnm : 2 ≤ m - n) {r : ℝ} (hr : 0 < r)
    {p : Set.Icc n m → ℝ} (hp : IsAdmissibleBoundarySeq p) :
    holderMinimaxLowerBound n m r ≤
      holderMean (r : EReal) (m - n - 1).toNat (neighborAvgRatios hnm p) := by
  rcases eq_or_lt_of_le hnm with hnm2 | hnm3
  · have hm : m = n + 2 := by omega
    subst hm
    rw [holderMinimaxLowerBound_add_two]
    exact holderMean_nonneg (EReal.coe_nonneg.mpr hr.le) (neighborAvgRatios_nonneg hnm hp)
  · have hk_pos : 1 ≤ (m - n - 2).toNat := by omega
    have hu_pos : ∀ j : Set.Icc (1 : ℤ) (m - n - 2).toNat,
        0 < p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ /
          p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ := fun j ↦ by
      have hj1 := j.2.1; have hj2 := j.2.2
      exact div_pos (hp.pos_of_interior (by omega) (by omega))
        (hp.pos_of_interior (by omega) (by omega))
    have hF_ge := reciprocalShiftLowerBound_le hr hk_pos hu_pos
    have hlb_nn : 0 ≤ reciprocalShiftLowerBound r (m - n - 2).toNat :=
      (mul_two_rpow_le_reciprocalShiftLowerBound hr hk_pos).trans' (by positivity)
    have hbase := holderMean_neighborAvgRatios_ge_of_rpow_le (by omega) hr hp hlb_nn hF_ge
    rcases eq_or_lt_of_le (show 3 ≤ m - n by omega) with hnm3' | hnm4
    · have hm : m = n + 3 := by omega
      subst hm
      rw [holderMinimaxLowerBound_add_three]
      have hk1 : ((n + 3 - n - 2).toNat : ℕ) = 1 := by omega
      have hlb : reciprocalShiftLowerBound r (n + 3 - n - 2).toNat = 2 := by
        rw [hk1, reciprocalShiftLowerBound_one]
      have hden : (2 : ℝ) / ((2 : ℝ) ^ r * (((n + 3 : ℤ) : ℝ) - (n : ℝ) - 1)) =
          ((1 / 2 : ℝ) ^ r) := by
        rw [Real.div_rpow zero_le_one two_pos.le, Real.one_rpow]
        push_cast; ring_nf
      have hbase' : ((2 : ℝ) / ((2 : ℝ) ^ r * (((n + 3 : ℤ) : ℝ) - (n : ℝ) - 1))) ^ (1 / r) ≤
          holderMean (r : EReal) (n + 3 - n - 1).toNat (neighborAvgRatios hnm p) := by
        simpa only [hlb] using hbase
      rwa [hden, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr.ne', Real.rpow_one]
        at hbase'
    · have hm4 : n + 4 ≤ m := by omega
      have hk_ge2 : 2 ≤ (m - n - 2).toNat := by omega
      have hk_r : (((m - n - 2).toNat : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) - 2 := by
        have h : (((m - n - 2).toNat : ℕ) : ℤ) = m - n - 2 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast h
      have hmn_ge4 : (4 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
        have : (n : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith
      rcases le_or_gt r 1 with hr1 | hr1
      · rw [holderMinimaxLowerBound_of_le_one hm4 hr1]
        have hlb : reciprocalShiftLowerBound r (m - n - 2).toNat =
            (2 : ℝ) ^ r * ((2 : ℝ) ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) +
              (2 : ℝ) ^ ((1 - r) / 2)) := by
          rw [reciprocalShiftLowerBound_of_le_one hr1 hk_ge2, hk_r]
          have h2a : (2 : ℝ) ^ ((r + 1) / 2) = (2 : ℝ) ^ r * (2 : ℝ) ^ ((1 - r) / 2) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [h2a]; ring
        have hbase' :
            (((2 : ℝ) ^ r * ((2 : ℝ) ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) +
              (2 : ℝ) ^ ((1 - r) / 2))) /
              ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1))) ^ (1 / r) ≤
            holderMean (r : EReal) (m - n - 1).toNat (neighborAvgRatios hnm p) := by
          simpa only [hlb] using hbase
        have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
        have hsimp :
            ((2 : ℝ) ^ r * ((2 : ℝ) ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) +
              (2 : ℝ) ^ ((1 - r) / 2))) /
              ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1)) =
            ((2 : ℝ) ^ ((1 - r) / 2) + ((m : ℝ) - (n : ℝ) - 4) + (2 : ℝ) ^ ((1 - r) / 2)) /
              ((m : ℝ) - (n : ℝ) - 1) := by
          field_simp [h2r]
        rwa [hsimp] at hbase'
      · rw [holderMinimaxLowerBound_of_one_le hm4 hr1.le]
        let B : ℝ := (2 : ℝ) ^ ((1 - r) / (2 * r)) + ((m : ℝ) - (n : ℝ) - 4) +
          (2 : ℝ) ^ ((1 - r) / (2 * r))
        have hB_pos : 0 < B := by
          have := Real.rpow_pos_of_pos two_pos ((1 - r) / (2 * r))
          dsimp [B]; linarith
        have hlb : reciprocalShiftLowerBound r (m - n - 2).toNat =
            (2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 2) ^ (1 - r) * B ^ r := by
          rw [reciprocalShiftLowerBound_of_one_le hr1.le hk_ge2, hk_r]
          dsimp [B]; ring_nf
        have hbase' :
            (((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 2) ^ (1 - r) * B ^ r) /
              ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1))) ^ (1 / r) ≤
            holderMean (r : EReal) (m - n - 1).toNat (neighborAvgRatios hnm p) := by
          simpa only [hlb] using hbase
        have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
        have hmn2 : (0 : ℝ) < (m : ℝ) - (n : ℝ) - 2 := by linarith
        have hmn1 : (0 : ℝ) < (m : ℝ) - (n : ℝ) - 1 := by linarith
        have hsimp :
            (((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 2) ^ (1 - r) * B ^ r) /
              ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1))) ^ (1 / r) =
            (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) ^ (1 / r) *
              (B / ((m : ℝ) - (n : ℝ) - 2)) := by
          have hfrac :
              ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 2) ^ (1 - r) * B ^ r) /
                ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1)) =
              (((m : ℝ) - (n : ℝ) - 2) / ((m : ℝ) - (n : ℝ) - 1)) *
                (B / ((m : ℝ) - (n : ℝ) - 2)) ^ r := by
            rw [Real.div_rpow hB_pos.le hmn2.le, Real.rpow_sub hmn2, Real.rpow_one]
            field_simp [h2r, hmn1.ne', hmn2.ne', (Real.rpow_pos_of_pos hmn2 r).ne']
          rw [hfrac, Real.mul_rpow (div_nonneg hmn2.le hmn1.le)
            (Real.rpow_nonneg (div_nonneg hB_pos.le hmn2.le) r),
            ← Real.rpow_mul (div_nonneg hB_pos.le hmn2.le), mul_one_div_cancel hr.ne',
            Real.rpow_one]
        rwa [hsimp] at hbase'

private lemma holderMinimaxLowerBound_nonneg {n m : ℤ} (hnm : 2 ≤ m - n) {r : ℝ} :
    0 ≤ holderMinimaxLowerBound n m r := by
  rcases eq_or_lt_of_le hnm with h2 | hgt
  · have hm : m = n + 2 := by omega
    subst hm; simp
  · rcases eq_or_lt_of_le (show 3 ≤ m - n by omega) with h3 | h4
    · have hm : m = n + 3 := by omega
      subst hm; simp
    · have hm4 : n + 4 ≤ m := by omega
      have hmn : (4 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by
        have : (n : ℝ) + 4 ≤ (m : ℝ) := by exact_mod_cast hm4
        linarith
      rcases le_or_gt r 1 with hr1 | hr1
      · rw [holderMinimaxLowerBound_of_le_one hm4 hr1]
        exact Real.rpow_nonneg (div_nonneg (by positivity) (by linarith)) _
      · rw [holderMinimaxLowerBound_of_one_le hm4 hr1.le]
        exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
          (div_nonneg (by positivity) (by linarith))

/-- Proposition 4.3: `holderMinimaxLowerBound n m r ≤ C_{H_{r, m - n - 1}}`
for all `2 ≤ m - n` and `0 < r`. -/
theorem holderMinimaxLowerBound_le_optimalMinimaxConst {n m : ℤ} (hnm : 2 ≤ m - n)
    {r : ℝ} (hr : 0 < r) :
    holderMinimaxLowerBound n m r ≤
      optimalMinimaxConst hnm (holderMean (r : EReal) (m - n - 1).toNat) := by
  refine le_csSup ?_ ⟨holderMinimaxLowerBound_nonneg hnm,
    fun _ hp ↦ holderMean_neighborAvgRatios_ge hnm hr hp⟩
  refine ⟨1, fun c hc ↦ ?_⟩
  have hadm : IsAdmissibleBoundarySeq (fun _ : Set.Icc n m ↦ (1 : ℝ)) :=
    ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one⟩
  have hle := hc.2 (fun _ ↦ 1) hadm
  have hk1 : 1 ≤ (m - n - 1).toNat := one_le_toNat_sub_one hnm
  rwa [neighborAvgRatios_const_one, holderMean_const hk1 (r : EReal) zero_lt_one] at hle

private noncomputable def witnessFourSeq (n : ℤ) (r : ℝ) (i : Set.Icc n (n + 4)) : ℝ :=
  if i.1 = n ∨ i.1 = n + 4 then 0
  else if i.1 = n + 2 then (2 : ℝ) ^ ((r - 1) / (2 * r))
  else 1

private lemma isAdmissibleBoundarySeq_witnessFourSeq (n : ℤ) (r : ℝ) :
    IsAdmissibleBoundarySeq (witnessFourSeq n r) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun i hi ↦ ?_⟩
  · simp [witnessFourSeq]
  · simp [witnessFourSeq]
  · have h1 := hi.1; have h2 := hi.2
    simp only [witnessFourSeq]
    split_ifs with h_end h_mid
    · omega
    · exact Real.rpow_pos_of_pos two_pos _
    · exact zero_lt_one

private lemma holderMean_neighborAvgRatios_witnessFourSeq (n : ℤ) {r : ℝ} (hr : 0 < r) :
    holderMean (r : EReal) ((n + 4) - n - 1).toNat
      (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)) =
      holderMinimaxLowerBound n (n + 4) r := by
  rw [holderMean_coe_of_ne_zero hr.ne' (by omega), toNat_sub_one_real (by omega)]
  have hsum :
      ∑ j : Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat,
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r) j) ^ r =
      (2 : ℝ) ^ ((1 - r) / 2) + 2 ^ ((1 - r) / 2) := by
    have h_noattach :
        ∑ j : Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat,
          (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r) j) ^ r =
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) ^ r +
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨2, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ^ r +
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨3, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ^ r := by
      let j1 : Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat :=
        ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      let j2 : Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat :=
        ⟨2, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      let j3 : Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat :=
        ⟨3, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have huniv : (Finset.univ : Finset (Set.Icc (1 : ℤ) ((n + 4) - n - 1).toNat)) =
          {j1, j2, j3} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          Subtype.ext_iff, true_iff, j1, j2, j3]
        have := x.2.1; have := x.2.2; omega
      rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff, j1, j2, j3]),
        Finset.sum_insert (by simp [Subtype.ext_iff, j2, j3]), Finset.sum_singleton]
      ring
    rw [h_noattach]
    have hr1 :
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩) ^ r = (2 : ℝ) ^ ((-r - 1) / 2) := by
      have hv : neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨1, Set.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ = (2 : ℝ) ^ ((-r - 1) / (2 * r)) := by
        simp only [neighborAvgRatios_apply, witnessFourSeq]
        split_ifs <;> try omega
        rw [zero_add, mul_one, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add two_pos]
        congr 1; field_simp [hr.ne']; ring
      rw [hv, ← Real.rpow_mul two_pos.le]
      congr 1; field_simp [hr.ne']
    have hr2 :
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨2, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ^ r = (2 : ℝ) ^ ((1 - r) / 2) := by
      have hv : neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨2, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩ = (2 : ℝ) ^ ((1 - r) / (2 * r)) := by
        simp only [neighborAvgRatios_apply, witnessFourSeq]
        split_ifs <;> norm_num <;> try omega
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((r - 1) / (2 * r)) := Real.rpow_pos_of_pos two_pos _
        calc
          2 / (2 * (2 : ℝ) ^ ((r - 1) / (2 * r)))
            = ((2 : ℝ) ^ ((r - 1) / (2 * r)))⁻¹ := by field_simp [hpos.ne']
          _ = (2 : ℝ) ^ (-((r - 1) / (2 * r))) := (Real.rpow_neg two_pos.le _).symm
          _ = (2 : ℝ) ^ ((1 - r) / (2 * r)) := by congr 1; ring
      rw [hv, ← Real.rpow_mul two_pos.le]
      congr 1; field_simp [hr.ne']
    have hr3 :
        (neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨3, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩) ^ r = (2 : ℝ) ^ ((-r - 1) / 2) := by
      have hv : neighborAvgRatios (by omega : (2 : ℤ) ≤ (n + 4) - n) (witnessFourSeq n r)
          ⟨3, Set.mem_Icc.mpr ⟨by omega, by omega⟩⟩ = (2 : ℝ) ^ ((-r - 1) / (2 * r)) := by
        simp only [neighborAvgRatios_apply, witnessFourSeq]
        split_ifs <;> try omega
        rw [add_zero, mul_one, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add two_pos]
        congr 1; field_simp [hr.ne']; ring
      rw [hv, ← Real.rpow_mul two_pos.le]
      congr 1; field_simp [hr.ne']
    rw [hr1, hr2, hr3]
    have hcombine : (2 : ℝ) ^ ((-r - 1) / 2) + (2 : ℝ) ^ ((1 - r) / 2) +
        (2 : ℝ) ^ ((-r - 1) / 2) = (2 : ℝ) ^ ((1 - r) / 2) + (2 : ℝ) ^ ((1 - r) / 2) := by
      have hpair : (2 : ℝ) ^ ((-r - 1) / 2) + (2 : ℝ) ^ ((-r - 1) / 2) =
          (2 : ℝ) ^ ((1 - r) / 2) := by
        rw [← two_mul, mul_comm, ← Real.rpow_add_one two_pos.ne']
        congr 1; ring
      linarith
    exact hcombine
  rw [hsum]
  push_cast
  rcases le_or_gt r 1 with hr1 | hr1
  · rw [holderMinimaxLowerBound_of_le_one le_rfl hr1]
    push_cast
    congr 1; ring
  · rw [holderMinimaxLowerBound_of_one_le le_rfl hr1.le]
    push_cast
    have h1 : (((n : ℝ) + 4 - (n : ℝ) - 2) / ((n : ℝ) + 4 - (n : ℝ) - 1)) = 2 / 3 := by ring
    have h2 : (((n : ℝ) + 4 - (n : ℝ) - 4)) = 0 := by ring
    have h3 : (((n : ℝ) + 4 - (n : ℝ) - 2)) = 2 := by ring
    have h4 : (((n : ℝ) + 4 - (n : ℝ) - 1)) = 3 := by ring
    rw [h1, h2, h3, h4, add_zero]
    have h_ident :
        ((2 : ℝ) ^ ((1 - r) / 2) + (2 : ℝ) ^ ((1 - r) / 2)) / 3 =
        (2 / 3 : ℝ) * ((2 ^ ((1 - r) / (2 * r)) + 2 ^ ((1 - r) / (2 * r))) / 2) ^ r := by
      have ha : (2 : ℝ) ^ ((1 - r) / (2 * r)) + (2 : ℝ) ^ ((1 - r) / (2 * r)) =
          (2 : ℝ) ^ (1 + (1 - r) / (2 * r)) := by
        rw [← two_mul, mul_comm, ← Real.rpow_add_one two_pos.ne', add_comm]
      rw [ha, ← two_mul, Real.div_rpow (by positivity) two_pos.le, ← Real.rpow_mul two_pos.le]
      have hexp : (1 + (1 - r) / (2 * r)) * r = r + (1 - r) / 2 := by field_simp [hr.ne']
      rw [hexp, Real.rpow_add two_pos]
      have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
      field_simp [h2r]
    rw [h_ident, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) r),
      ← Real.rpow_mul (by positivity), mul_one_div_cancel hr.ne', Real.rpow_one]

/-- Proposition 4.3: `holderMinimaxLowerBound n m r` is the exact optimal
minimax constant `C_{H_{r, m - n - 1}}` whenever `m ∈ {n + 2, n + 3, n + 4}` or `r = 1`. -/
theorem isGreatest_minimaxLowerBound_holderMean_of_sharp {n m : ℤ} (hnm : 2 ≤ m - n)
    {r : ℝ} (hr : 0 < r) (hsharp : m = n + 2 ∨ m = n + 3 ∨ m = n + 4 ∨ r = 1) :
    IsGreatest {c : ℝ | IsMinimaxLowerBound hnm (holderMean (r : EReal) (m - n - 1).toNat) c}
      (holderMinimaxLowerBound n m r) := by
  refine ⟨⟨holderMinimaxLowerBound_nonneg hnm,
    fun _ hp ↦ holderMean_neighborAvgRatios_ge hnm hr hp⟩, fun c hc ↦ ?_⟩
  rcases hsharp with rfl | rfl | rfl | rfl
  · have hle := hc.2 (zeroBoundaryOnesSeq n (n + 2))
      (isAdmissibleBoundarySeq_zeroBoundaryOnesSeq n (n + 2))
    have hzero : neighborAvgRatios hnm (zeroBoundaryOnesSeq n (n + 2)) = fun _ ↦ 0 := by
      ext j
      have hj1 := j.2.1; have hj2 := j.2.2
      simp only [neighborAvgRatios_apply, zeroBoundaryOnesSeq]
      split_ifs <;> norm_num <;> omega
    rw [hzero, holderMean_const_of_nonneg (one_le_toNat_sub_one hnm)
      (EReal.coe_nonneg.mpr hr.le) le_rfl] at hle
    rwa [holderMinimaxLowerBound_add_two]
  · have hle := hc.2 (zeroBoundaryOnesSeq n (n + 3))
      (isAdmissibleBoundarySeq_zeroBoundaryOnesSeq n (n + 3))
    have hhalf : neighborAvgRatios hnm (zeroBoundaryOnesSeq n (n + 3)) = fun _ ↦ 1 / 2 := by
      ext j
      have hj1 := j.2.1; have hj2 := j.2.2
      simp only [neighborAvgRatios_apply, zeroBoundaryOnesSeq]
      split_ifs <;> norm_num <;> omega
    rw [hhalf, holderMean_const (one_le_toNat_sub_one hnm) (r : EReal) (by norm_num)] at hle
    rwa [holderMinimaxLowerBound_add_three]
  · have hle := hc.2 (witnessFourSeq n r) (isAdmissibleBoundarySeq_witnessFourSeq n r)
    rwa [holderMean_neighborAvgRatios_witnessFourSeq n hr] at hle
  · have hle := hc.2 (zeroBoundaryOnesSeq n m) (isAdmissibleBoundarySeq_zeroBoundaryOnesSeq n m)
    rw [EReal.coe_one, holderMean_one, arithMean_neighborAvgRatios_zeroBoundaryOnesSeq hnm,
      ← holderMinimaxLowerBound_one hnm] at hle
    exact hle

/-- Proposition 4.3: `C_{H_{r, m - n - 1}} = holderMinimaxLowerBound n m r`
whenever `m ∈ {n + 2, n + 3, n + 4}` or `r = 1`. -/
theorem optimalMinimaxConst_holderMean_of_sharp {n m : ℤ} (hnm : 2 ≤ m - n)
    {r : ℝ} (hr : 0 < r) (hsharp : m = n + 2 ∨ m = n + 3 ∨ m = n + 4 ∨ r = 1) :
    optimalMinimaxConst hnm (holderMean (r : EReal) (m - n - 1).toNat) =
      holderMinimaxLowerBound n m r :=
  isGreatest_optimalMinimaxConst_of_isGreatest hnm
    (isGreatest_minimaxLowerBound_holderMean_of_sharp hnm hr hsharp)

/-- Proposition 4.3: when `m - n` is odd (`2 ≤ m - n`, `0 < r`),
`1 / 2 ≤ H_{r, m - n - 1}(ratios(p))` for every admissible sequence `p`. -/
theorem one_half_le_holderMean_neighborAvgRatios_of_odd {n m : ℤ} (hnm : 2 ≤ m - n)
    (hodd : Odd (m - n)) {r : ℝ} (hr : 0 < r) {p : Set.Icc n m → ℝ}
    (hp : IsAdmissibleBoundarySeq p) :
    1 / 2 ≤ holderMean (r : EReal) (m - n - 1).toNat (neighborAvgRatios hnm p) := by
  have hnm3 : 3 ≤ m - n := by
    obtain ⟨t, ht⟩ := hodd
    omega
  have hk_odd : Odd (m - n - 2).toNat := by
    obtain ⟨t, ht⟩ := hodd
    refine ⟨(t - 1).toNat, ?_⟩
    omega
  have hk_r : (((m - n - 2).toNat : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) - 2 := by
    have h : (((m - n - 2).toNat : ℕ) : ℤ) = m - n - 2 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  have hu_pos : ∀ j : Set.Icc (1 : ℤ) (m - n - 2).toNat,
      0 < p ⟨n + j.1 + 1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ /
        p ⟨n + j.1, ⟨by have := j.2.1; omega, by have := j.2.2; omega⟩⟩ := fun j ↦ by
    have hj1 := j.2.1; have hj2 := j.2.2
    exact div_pos (hp.pos_of_interior (by omega) (by omega))
      (hp.pos_of_interior (by omega) (by omega))
  have hF_odd := nat_add_one_le_reciprocalShiftPowerSum_of_odd hr hk_odd hu_pos
  rw [hk_r] at hF_odd
  have hbase := holderMean_neighborAvgRatios_ge_of_rpow_le hnm3 hr hp (by
    have : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm3
    linarith) hF_odd
  have hmn1 : (m : ℝ) - (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ (m : ℝ) - (n : ℝ) := by exact_mod_cast hnm3
    linarith
  have h2r : (2 : ℝ) ^ r ≠ 0 := (Real.rpow_pos_of_pos two_pos r).ne'
  have hfrac : ((m : ℝ) - (n : ℝ) - 2 + 1) / ((2 : ℝ) ^ r * ((m : ℝ) - (n : ℝ) - 1)) =
      (1 / 2 : ℝ) ^ r := by
    rw [Real.div_rpow zero_le_one two_pos.le, Real.one_rpow]
    have hnum : (m : ℝ) - (n : ℝ) - 2 + 1 = (m : ℝ) - (n : ℝ) - 1 := by ring
    rw [hnum]
    field_simp [hmn1, h2r]
  rw [hfrac, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hr.ne', Real.rpow_one] at hbase
  exact hbase

/-- Proposition 4.3: when `m - n` is odd (`2 ≤ m - n`, `0 < r`),
`1 / 2 ≤ C_{H_{r, m - n - 1}}`. -/
theorem one_half_le_optimalMinimaxConst_holderMean_of_odd {n m : ℤ} (hnm : 2 ≤ m - n)
    (hodd : Odd (m - n)) {r : ℝ} (hr : 0 < r) :
    1 / 2 ≤ optimalMinimaxConst hnm (holderMean (r : EReal) (m - n - 1).toNat) := by
  refine le_csSup ?_ ⟨by norm_num,
    fun _ hp ↦ one_half_le_holderMean_neighborAvgRatios_of_odd hnm hodd hr hp⟩
  refine ⟨1, fun c hc ↦ ?_⟩
  have hadm : IsAdmissibleBoundarySeq (fun _ : Set.Icc n m ↦ (1 : ℝ)) :=
    ⟨fun _ ↦ zero_le_one, fun _ ↦ zero_le_one, fun _ _ ↦ zero_lt_one⟩
  have hle := hc.2 (fun _ ↦ 1) hadm
  rwa [neighborAvgRatios_const_one,
    holderMean_const (one_le_toNat_sub_one hnm) (r : EReal) zero_lt_one] at hle

end Papers.arxiv_2112_10197
