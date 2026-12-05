module

/-
Source paper attribution (adapted work):
Authors: Zexin Pan and Art B. Owen.
Title: "The nonzero gain coefficients of Sobol's sequences are always powers of two".
Source: arXiv:2106.10534v1 (https://arxiv.org/abs/2106.10534), June 2021; Journal of Complexity
(2023), https://doi.org/10.1016/j.jco.2022.101700.
Copyright © 2021 Zexin Pan and Art B. Owen. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source paper; no endorsement
by the original authors or licensors is implied.
-/

public import Papers.arxiv_2106_10534.DigitalNet
public import Papers.arxiv_2106_10534.ElementaryIntervals

/-!
# Power-of-Two Dichotomy for Scrambling Gain Coefficients of Base-2 Digital Nets

This module formalizes the infinite-series scrambled variance bound, the generator-submatrix rank
characterization of base-`2` digital `(t, m, s)`-nets, the kernel and powerset representations of
base-`2` digital-net gain coefficients, and the exact power-of-two dichotomy for generalized and
standard gain coefficients from Sections 2.3, 2.5, 3, and 4 of Zexin Pan and Art B. Owen,
*"The nonzero gain coefficients of Sobol's sequences are always powers of two"*
(`arXiv:2106.10534v1`).

## Main declarations

- `gainCoeff_le_natCast`, `bddAbove_gainCoeff_of_two_le`,
  `gainCoeff_le_maxGainCoeff_of_two_le`, `tsum_gainCoeff_mul_le_maxGainCoeff`,
  `gainCoeff_two_eq_sum_bitGainFactor`: boundedness, series variance bound, and base-`2` form.
- `mem_subElementaryInterval_digitalNetPoint_iff`,
  `setOf_mem_subElementaryInterval_digitalNetPoint`,
  `card_subElementaryInterval_digitalNetPoint`, `isTMSNet_digitalNetPoint_iff`,
  `isTMSNet_digitalNetPoint_iff_nonempty`, `IsSobolDirectionMatrix.isTMSNet_proj_one`:
  row-rank characterization of base-`2` digital `(t, m, s)`-nets and Sobol' 1D projections.
- `subsetVec`, `gainCoeff_digitalNetPoint_eq_sum_ker`,
  `gainCoeff_digitalNetPoint_eq_sum_powerset`, `gainCoeff_digitalNetPoint_representation`,
  `gainCoeff_digitalNetPoint_eq_zero_of_rank_succ`,
  `gainCoeff_digitalNetPoint_le_two_pow_sub_rank`: representations and rank bounds.
- `genGainCoeff`, `genGainCoeff_eq_zero_of_rank_sub_eq`,
  `exists_subset_prod_bitGainFactor_eq_one`, `genGainCoeff_eq_zero_or_two_pow`,
  `gainCoeff_digitalNetPoint_eq_zero_or_two_pow`,
  `span_range_eq_range_transpose_mulVecLin`, `gainCoeff_digitalNetPoint_eq_two_pow_iff`,
  `gainCoeff_digitalNetPoint_eq_zero_iff`, `gainCoeff_digitalNetPoint_singleton_m`,
  `exists_gainCoeff_eq_maxGainCoeff_digitalNetPoint`,
  `exists_maxGainCoeff_digitalNetPoint_eq_two_pow`, `sobol_dim2_m2_maxGainCoeff`:
  generalized gain dichotomy, row-space criterion, maximal gain, and `(0, 2, 2)` witness.

## Source correspondence

Corresponds to Zexin Pan and Art B. Owen (`arXiv:2106.10534v1`):
- Sections 2.3 and 2.5: `bddAbove_gainCoeff_of_two_le`, `gainCoeff_le_maxGainCoeff_of_two_le`,
  `tsum_gainCoeff_mul_le_maxGainCoeff`, `mem_subElementaryInterval_digitalNetPoint_iff`,
  `card_subElementaryInterval_digitalNetPoint`, `isTMSNet_digitalNetPoint_iff`,
  `isTMSNet_digitalNetPoint_iff_nonempty`, `IsSobolDirectionMatrix.isTMSNet_proj_one`.
- Section 3 (equation (9), Theorem 1 / equation (10), Corollaries 1–2):
  `gainCoeff_two_eq_sum_bitGainFactor`, `subsetVec`, `gainCoeff_digitalNetPoint_eq_sum_ker`,
  `gainCoeff_digitalNetPoint_eq_sum_powerset`, `gainCoeff_digitalNetPoint_representation`,
  `gainCoeff_digitalNetPoint_eq_zero_of_rank_succ`,
  `gainCoeff_digitalNetPoint_le_two_pow_sub_rank`.
- Section 4 (equation (11), Lemmas 1–2, Theorem 2, Corollary 4):
  `genGainCoeff`, `genGainCoeff_eq_zero_of_rank_sub_eq`,
  `exists_subset_prod_bitGainFactor_eq_one`, `genGainCoeff_eq_zero_or_two_pow`,
  `gainCoeff_digitalNetPoint_eq_zero_or_two_pow`, `span_range_eq_range_transpose_mulVecLin`,
  `gainCoeff_digitalNetPoint_eq_two_pow_iff`, `gainCoeff_digitalNetPoint_eq_zero_iff`,
  `gainCoeff_digitalNetPoint_singleton_m`, `exists_gainCoeff_eq_maxGainCoeff_digitalNetPoint`,
  `exists_maxGainCoeff_digitalNetPoint_eq_two_pow`.
-/

@[expose] public section

namespace Papers.arxiv_2106_10534

open scoped BigOperators Matrix
open QMC

/-! ### 1. General Boundedness, Infinite-Series Variance Bound, and Base-`2` Product Form -/

/-- Every scrambling gain coefficient of an `n`-point configuration in base `2 ≤ b` is at most
`n`. -/
theorem gainCoeff_le_natCast {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) : gainCoeff b x u k ≤ (n : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hprod : ∀ i i' : Fin n, (∏ j : ↥u, (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
      Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0)) ≤ 1 := fun _ _ ↦
    (Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num)
      (fun _ _ ↦ by split_ifs <;> norm_num)).trans_eq Finset.prod_const_one
  have hsum := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) ↦ hprod i i').trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul] : ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℝ) = n * n)
  exact (gainCoeff_le_coarse_matches hb x u k).trans
    ((mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp))

/-- Both the inner resolution-indexed gain family and the outer nonempty-subset supremum family are
bounded above for every base `2 ≤ b` and `n`-point configuration `x`. -/
theorem bddAbove_gainCoeff_of_two_le {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ) :
    (∀ u : {u : Finset (Fin s) // u.Nonempty},
      BddAbove (Set.range fun k : ↥u.1 → ℕ ↦ gainCoeff b x u.1 k)) ∧
    BddAbove (Set.range fun u : {u : Finset (Fin s) // u.Nonempty} ↦
      ⨆ k : ↥u.1 → ℕ, gainCoeff b x u.1 k) :=
  ⟨fun u ↦ ⟨(n : ℝ), by rintro _ ⟨k, rfl⟩; exact gainCoeff_le_natCast hb x u.1 k⟩,
    ⟨(n : ℝ), by rintro _ ⟨u, rfl⟩; exact ciSup_le fun k ↦ gainCoeff_le_natCast hb x u.1 k⟩⟩

/-- Every nonempty-subset scrambling gain coefficient in base `2 ≤ b` is bounded above by
`maxGainCoeff b x`. -/
theorem gainCoeff_le_maxGainCoeff_of_two_le {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ)
    {u : Finset (Fin s)} (hu : u.Nonempty) (k : ↥u → ℕ) :
    gainCoeff b x u k ≤ maxGainCoeff b x := by
  rw [maxGainCoeff_def]
  obtain ⟨hbdd_in, hbdd_out⟩ := bddAbove_gainCoeff_of_two_le hb x
  exact (le_ciSup (hbdd_in ⟨u, hu⟩) k).trans (le_ciSup hbdd_out ⟨u, hu⟩)

/-- Infinite-series scrambled-net variance bound: for `2 ≤ b` and nonnegative summable variance
components `σSq u`, the gain-weighted variance series is at most `maxGainCoeff b x` times the
plain Monte Carlo variance series. -/
theorem tsum_gainCoeff_mul_le_maxGainCoeff {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ)
    (σSq : ∀ u : {u : Finset (Fin s) // u.Nonempty}, (↥u.1 → ℕ) → ℝ)
    (hσ : ∀ u k, 0 ≤ σSq u k) (hsum : ∀ u, Summable (σSq u)) :
    (1 / (n : ℝ)) * ∑ u : {u : Finset (Fin s) // u.Nonempty},
        ∑' k : ↥u.1 → ℕ, gainCoeff b x u.1 k * σSq u k ≤
      maxGainCoeff b x * ((∑ u : {u : Finset (Fin s) // u.Nonempty},
        ∑' k : ↥u.1 → ℕ, σSq u k) / (n : ℝ)) := by
  have hterm : ∀ u : {u : Finset (Fin s) // u.Nonempty},
      (∑' k, gainCoeff b x u.1 k * σSq u k) ≤ maxGainCoeff b x * ∑' k, σSq u k := fun u ↦ by
    have hle := fun k ↦
      mul_le_mul_of_nonneg_right (gainCoeff_le_maxGainCoeff_of_two_le hb x u.2 k) (hσ u k)
    have hnn := fun k ↦ mul_nonneg (gainCoeff_nonneg hb x u.1 k) (hσ u k)
    have hsum_rhs := (hsum u).mul_left (maxGainCoeff b x)
    exact (Summable.tsum_le_tsum hle (.of_nonneg_of_le hnn hle hsum_rhs) hsum_rhs).trans_eq
      tsum_mul_left
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hterm u)
    (by positivity)).trans_eq ?_
  rw [← Finset.mul_sum]; ring

/-- In base `2`, `gainCoeff 2 x u k` equals `(1 / n)` times the double sum over pairs `(i, i')` of
`∏ j : ↥u, bitGainFactor (x i j.1) (x i' j.1) (k j)`. -/
theorem gainCoeff_two_eq_sum_bitGainFactor {n s : ℕ} (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 x u k = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ i' : Fin n,
      ∏ j : ↥u, bitGainFactor (x i j.1) (x i' j.1) (k j) := by
  rw [gainCoeff_def]; simp_rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, bitGainFactor_def]; norm_num

/-! ### 2. Characterization of Base-`2` Digital `(t, m, s)`-Nets by `subMatrix` Row Rank -/

private lemma sum_rev_two_pow {K : ℕ} (d : ℕ → ℕ) :
    ∑ a ∈ Finset.range K, d a * 2 ^ (K - 1 - a) = ∑ b ∈ Finset.range K, d (K - 1 - b) * 2 ^ b := by
  refine Finset.sum_nbij' (fun a ↦ K - 1 - a) (fun b ↦ K - 1 - b)
    (fun a ha ↦ by rw [Finset.mem_range] at ha ⊢; omega)
    (fun b hb ↦ by rw [Finset.mem_range] at hb ⊢; omega)
    (fun a ha ↦ by rw [Finset.mem_range] at ha; omega)
    (fun b hb ↦ by rw [Finset.mem_range] at hb; omega)
    (fun a ha ↦ by rw [Finset.mem_range] at ha; rw [show K - 1 - (K - 1 - a) = a by omega])

/-- A base-`2` digital net point `digitalNetPoint C i` belongs to `subElementaryInterval 2 u k c`
(with `c j < 2 ^ k j`) if and only if `subMatrix C u k *ᵥ bitVec m i` equals the reversed binary
digit vector of `c`. -/
theorem mem_subElementaryInterval_digitalNetPoint_iff {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s))
    {k c : ↥u → ℕ} (hc : ∀ j : ↥u, c j < 2 ^ k j) (i : Fin (2 ^ m)) :
    digitalNetPoint C i ∈ subElementaryInterval 2 u k c ↔
      subMatrix C u k *ᵥ bitVec m i =
        fun jr ↦ (digit 2 (c jr.1) (k jr.1 - 1 - jr.2.1) : ZMod 2) := by
  rw [mem_subElementaryInterval_of_mem_halfOpenUnitCube (digitalNetPoint_mem_halfOpenUnitCube C i),
    funext_iff]
  simp_rw [subMatrix_mulVec_apply]
  have hfloor : ∀ j : ↥u,
      (((c j : ℝ) / ((2 : ℕ) : ℝ) ^ k j ≤ digitalNetPoint C i j.1 ∧
          digitalNetPoint C i j.1 < ((c j + 1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) ^ k j) ↔
        ∑ a ∈ Finset.range (k j), (genRow C j.1 a ⬝ᵥ bitVec m i).val * 2 ^ (k j - 1 - a) =
          c j) := fun j ↦ by
    have hbp : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ k j := by positivity
    rw [div_le_iff₀ hbp, lt_div_iff₀ hbp, mul_comm (digitalNetPoint C i j.1),
      show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, ← Int.cast_natCast (c j),
      show ((c j + 1 : ℕ) : ℝ) = (((c j : ℤ) + 1 : ℤ) : ℝ) by push_cast; ring,
      Int.cast_add, Int.cast_one, ← Int.floor_eq_iff, floor_two_pow_mul_digitalNetPoint,
      Nat.cast_inj]
  simp_rw [hfloor]
  refine ⟨fun hall ⟨j, a, ha⟩ ↦ ?_, fun hmul j ↦ ?_⟩
  · have hsum := hall j
    rw [sum_rev_two_pow (fun r ↦ (genRow C j.1 r ⬝ᵥ bitVec m i).val),
      ← sum_digit_mul_pow (by norm_num : 1 < 2) (hc j)] at hsum
    have hdig := congr_arg (fun n ↦ digit 2 n (k j - 1 - a)) hsum
    rw [digit_sum_mul_pow (by norm_num : 0 < 2) (fun b _ ↦ ZMod.val_lt _) (by omega),
      digit_sum_mul_pow (by norm_num : 0 < 2) (fun b _ ↦ digit_lt (by norm_num) _ _) (by omega),
      show k j - 1 - (k j - 1 - a) = a by omega] at hdig
    rw [← hdig, ZMod.natCast_zmod_val]
  · rw [sum_rev_two_pow (fun r ↦ (genRow C j.1 r ⬝ᵥ bitVec m i).val)]
    conv_rhs => rw [← sum_digit_mul_pow (by norm_num : 1 < 2) (hc j)]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    rw [hmul ⟨j, ⟨k j - 1 - b, by omega⟩⟩, show k j - 1 - (k j - 1 - b) = b by omega,
      ZMod.val_natCast_of_lt (digit_lt (by norm_num) (c j) b)]

/-- Set-equality form of `mem_subElementaryInterval_digitalNetPoint_iff`. -/
theorem setOf_mem_subElementaryInterval_digitalNetPoint {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s))
    {k c : ↥u → ℕ} (hc : ∀ j : ↥u, c j < 2 ^ k j) :
    {i : Fin (2 ^ m) | digitalNetPoint C i ∈ subElementaryInterval 2 u k c} =
      {i : Fin (2 ^ m) | subMatrix C u k *ᵥ bitVec m i =
        fun jr ↦ (digit 2 (c jr.1) (k jr.1 - 1 - jr.2.1) : ZMod 2)} :=
  Set.ext (mem_subElementaryInterval_digitalNetPoint_iff C u hc)

/-- Cardinality of base-`2` digital net points in `subElementaryInterval 2 u k c` as the fiber
cardinality of `subMatrix C u k`. -/
theorem card_subElementaryInterval_digitalNetPoint {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s))
    {k c : ↥u → ℕ} (hc : ∀ j : ↥u, c j < 2 ^ k j) :
    NumberTheory.Discrepancy.pointCount (digitalNetPoint C) (subElementaryInterval 2 u k c) =
      (Finset.univ.filter fun i : Fin (2 ^ m) ↦
        subMatrix C u k *ᵥ bitVec m i =
          fun jr ↦ (digit 2 (c jr.1) (k jr.1 - 1 - jr.2.1) : ZMod 2)).card := by
  classical
  rw [NumberTheory.Discrepancy.pointCount_eq_card_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_subElementaryInterval_digitalNetPoint_iff C u hc i

private lemma isTMSNet_digitalNetPoint_of_univ {t m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (htm : t ≤ m)
    (hrank : ∀ k : ↥(Finset.univ : Finset (Fin s)) → ℕ,
      ∑ j, k j ≤ m - t → (subMatrix C Finset.univ k).rank = ∑ j, k j) :
    IsTMSNet 2 t m s (digitalNetPoint C) := by
  rw [isTMSNet_iff_le (by norm_num)]
  refine ⟨hs, htm, digitalNetPoint_mem_halfOpenUnitCube C, fun k c hc hk ↦ ?_⟩
  let u : Finset (Fin s) := Finset.univ
  let k' : ↥u → ℕ := fun j ↦ k j.1
  let c' : ↥u → ℕ := fun j ↦ c j.1
  have hsum : ∑ j : ↥u, k' j = ∑ j : Fin s, k j := by simp [u, k']
  have hc' : ∀ j : ↥u, c' j < 2 ^ k' j := fun j ↦ hc j.1
  have hrk : (subMatrix C u k').rank = ∑ j : ↥u, k' j := hrank k' (hsum ▸ hk)
  have hdim : Module.finrank (ZMod 2) ((Σ j : ↥u, Fin (k' j)) → ZMod 2) = ∑ j : ↥u, k' j := by
    rw [Module.finrank_pi (ZMod 2)]; simp [Fintype.card_sigma]
  have hy : (fun jr : Σ j : ↥u, Fin (k' j) ↦
      (digit 2 (c' jr.1) (k' jr.1 - 1 - jr.2.1) : ZMod 2)) ∈
      LinearMap.range (subMatrix C u k').mulVecLin :=
    Submodule.eq_top_of_finrank_eq (hrk.trans hdim.symm) ▸ Submodule.mem_top
  have hsub_eq : subElementaryInterval 2 u k' c' = elementaryInterval 2 k c := by
    rw [subElementaryInterval_eq_elementaryInterval]; simp [u, k', c']
  rw [← hsub_eq, card_subElementaryInterval_digitalNetPoint C u hc']
  rcases card_filter_mulVec_bitVec (subMatrix C u k') _ with ⟨_, hnot⟩ | ⟨hcard, _⟩
  · exact absurd hy hnot
  · rw [hcard, hrk, hsum]

/-- A base-`2` digital net generated by `C` in dimension `1 ≤ s` is a `(t, m, s)`-net in base `2`
if and only if `t ≤ m` and `subMatrix C u k` has full row rank `∑ j : ↥u, k j` whenever
`∑ j : ↥u, k j ≤ m - t`. -/
theorem isTMSNet_digitalNetPoint_iff {t m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsTMSNet 2 t m s (digitalNetPoint C) ↔
      t ≤ m ∧ ∀ (u : Finset (Fin s)) (k : ↥u → ℕ),
        ∑ j : ↥u, k j ≤ m - t → (subMatrix C u k).rank = ∑ j : ↥u, k j := by
  refine ⟨fun hnet ↦ ⟨hnet.le, fun u k hk ↦ ?_⟩,
    fun ⟨htm, hrank⟩ ↦ isTMSNet_digitalNetPoint_of_univ hs C htm (hrank Finset.univ)⟩
  have hsurj : LinearMap.range (subMatrix C u k).mulVecLin = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    let g : ↥u → ℕ → ℕ := fun j b ↦
      if hb : b < k j then (y ⟨j, ⟨k j - 1 - b, by omega⟩⟩).val else 0
    let c : ↥u → ℕ := fun j ↦ ∑ b ∈ Finset.range (k j), g j b * 2 ^ b
    have hc : ∀ j : ↥u, c j < 2 ^ k j := fun j ↦ sum_lt_pow_of_digits_lt (by norm_num) fun b hb ↦ by
      simp only [g, hb, ↓reduceDIte]; exact ZMod.val_lt _
    have hy_eq : (fun jr : Σ j : ↥u, Fin (k j) ↦
        (digit 2 (c jr.1) (k jr.1 - 1 - jr.2.1) : ZMod 2)) = y := funext fun ⟨j, a, ha⟩ ↦ by
      have hdig : digit 2 (c j) (k j - 1 - a) = g j (k j - 1 - a) :=
        digit_sum_mul_pow (by norm_num)
          (fun b hb ↦ by simp only [g, hb, ↓reduceDIte]; exact ZMod.val_lt _) (by omega)
      rw [hdig]; simp only [g, show k j - 1 - a < k j by omega, ↓reduceDIte]
      simp_rw [show k j - 1 - (k j - 1 - a) = a by omega]; exact ZMod.natCast_zmod_val _
    have hcard := hnet.pointCount_subElementaryInterval (by norm_num) u hc hk
    rw [card_subElementaryInterval_digitalNetPoint C u hc, hy_eq] at hcard
    have hpos : 0 < (Finset.univ.filter fun i ↦ subMatrix C u k *ᵥ bitVec m i = y).card := by
      rw [hcard]; positivity
    rcases card_filter_mulVec_bitVec (subMatrix C u k) y with ⟨h0, _⟩ | ⟨_, hmem⟩
    · omega
    · exact hmem
  change Module.finrank (ZMod 2) (LinearMap.range (subMatrix C u k).mulVecLin) = ∑ j : ↥u, k j
  rw [hsurj, finrank_top, Module.finrank_pi (ZMod 2)]; simp [Fintype.card_sigma]

/-- Nonempty-subset form of `isTMSNet_digitalNetPoint_iff`. -/
theorem isTMSNet_digitalNetPoint_iff_nonempty {t m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsTMSNet 2 t m s (digitalNetPoint C) ↔
      t ≤ m ∧ ∀ (u : Finset (Fin s)), u.Nonempty → ∀ (k : ↥u → ℕ),
        ∑ j : ↥u, k j ≤ m - t → (subMatrix C u k).rank = ∑ j : ↥u, k j := by
  rw [isTMSNet_digitalNetPoint_iff hs]
  refine and_congr_right fun _ ↦ ⟨fun h u _ k hk ↦ h u k hk, fun h u k hk ↦ ?_⟩
  by_cases hu : u.Nonempty
  · exact h u hu k hk
  · rw [Finset.not_nonempty_iff_eq_empty] at hu; subst hu
    have hle := rank_subMatrix_le_sum C ∅ k; simp at hle ⊢; omega

/-- If coordinate `j` is generated by a Sobol' direction matrix (`IsSobolDirectionMatrix (C j)`),
the 1D projection `fun i _ ↦ digitalNetPoint C i j` is a `(0, m, 1)`-net in base `2`. -/
theorem IsSobolDirectionMatrix.isTMSNet_proj_one {m s : ℕ}
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)} {j : Fin s}
    (hC : IsSobolDirectionMatrix (C j)) :
    IsTMSNet 2 0 m 1 (fun i (_ : Fin 1) ↦ digitalNetPoint C i j) := by
  let C₁ : Fin 1 → Matrix (Fin m) (Fin m) (ZMod 2) := fun _ ↦ C j
  rw [show (fun i (_ : Fin 1) ↦ digitalNetPoint C i j) = digitalNetPoint C₁ by
    funext i r; rw [digitalNetPoint_def, digitalNetPoint_def]]
  refine isTMSNet_digitalNetPoint_of_univ (by norm_num) C₁ (Nat.zero_le m) fun k hk ↦ ?_
  let x₀ : ↥(Finset.univ : Finset (Fin 1)) := ⟨0, Finset.mem_univ 0⟩
  set K : ℕ := k x₀
  have hsum : (∑ x : ↥(Finset.univ : Finset (Fin 1)), k x) = K :=
    Finset.sum_eq_single x₀ (fun x _ hne ↦ absurd (Subtype.ext (Fin.eq_zero x.1)) hne)
      (fun hnot ↦ absurd (Finset.mem_univ x₀) hnot)
  have hKm : K ≤ m := by omega
  let B : Matrix (Fin K) (Fin K) (ZMod 2) :=
    (subMatrix C₁ Finset.univ k).submatrix (fun a ↦ ⟨x₀, a⟩) (Fin.castLE hKm)
  have hB_sobol : IsSobolDirectionMatrix B := by
    obtain ⟨htri, hdiag⟩ := (isSobolDirectionMatrix_def (C j)).1 hC
    have hentry : ∀ a b : Fin K, B a b = C j (Fin.castLE hKm a) (Fin.castLE hKm b) := fun a b ↦ by
      simp only [B, Matrix.submatrix_apply, subMatrix_def, Matrix.of_apply]
      rw [genRow_of_lt C₁ 0 (lt_of_lt_of_le a.2 hKm)]; rfl
    exact (isSobolDirectionMatrix_def B).2
      ⟨fun a b hab ↦ by rw [hentry]; exact htri (by simpa using hab), fun a ↦ by rw [hentry, hdiag]⟩
  have hle1 : K ≤ (subMatrix C₁ Finset.univ k).rank := by
    rw [← hB_sobol.rank_eq]; exact Matrix.rank_submatrix_le _ _ _
  have hle2 := rank_subMatrix_le_sum C₁ Finset.univ k
  rw [hsum] at hle2 ⊢; exact le_antisymm hle2 hle1

/-! ### 3. Subset Indicator Bit-Vectors, Gain Representations, and Rank Upper Bounds -/

/-- Indicator bit-vector in `↥u → ZMod 2` taking value `1` on `v` and `0` on `u \ v`. -/
def subsetVec {s : ℕ} (u v : Finset (Fin s)) : ↥u → ZMod 2 := fun j ↦ if j.1 ∈ v then 1 else 0

/-- Definitional unfolding of `subsetVec`. -/
lemma subsetVec_def {s : ℕ} (u v : Finset (Fin s)) :
    subsetVec u v = fun j ↦ if j.1 ∈ v then 1 else 0 := rfl

@[simp, grind =]
lemma subsetVec_apply {s : ℕ} (u v : Finset (Fin s)) (j : ↥u) :
    subsetVec u v j = if j.1 ∈ v then 1 else 0 := rfl

private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have hlt : z.val < 2 := ZMod.val_lt z
  rcases (by omega : z.val = 0 ∨ z.val = 1) with h | h
  · exact Or.inl (ZMod.val_injective 2 (h.trans ZMod.val_zero.symm))
  · exact Or.inr (ZMod.val_injective 2 (h.trans zmod2_val_one.symm))

private lemma neg_one_pow_zmod2_val (z : ZMod 2) :
    (-1 : ℝ) ^ z.val = if z = 1 then -1 else 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl
  · simp [show (0 : ZMod 2) ≠ 1 by decide]
  · rw [zmod2_val_one, pow_one]; simp

private lemma neg_one_pow_zmod2_val_le_one (z : ZMod 2) : (-1 : ℝ) ^ z.val ≤ 1 := by
  rw [neg_one_pow_zmod2_val]; split_ifs <;> norm_num

private lemma neg_one_pow_val_add_eq_mul (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  have hmod : ∀ n : ℕ, (-1 : ℝ) ^ (n % 2) = (-1 : ℝ) ^ n := fun n ↦ by
    conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
    norm_num
  rw [ZMod.val_add, hmod, pow_add]

private lemma neg_one_pow_val_sum {ι : Type*} (S : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℝ) ^ (∑ x ∈ S, f x).val = ∏ x ∈ S, (-1 : ℝ) ^ (f x).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx, neg_one_pow_val_add_eq_mul, ih]

private lemma bitGainFactor_on_ker {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} {k : ↥u → ℕ} {i : Fin (2 ^ m)}
    (hi : subMatrix C u k *ᵥ bitVec m i = 0) (j : ↥u) :
    bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j) =
      (-1 : ℝ) ^ ((genRow C j.1 (k j) ⬝ᵥ bitVec m i).val) := by
  rw [show digitalNetPoint C 0 j.1 = 0 by simp, bitGainFactor_zero_digitalNetPoint]
  exact ite_eq_left ((subMatrix_mulVec_eq_zero_iff C u k (bitVec m i)).1 hi j)

private lemma sum_ker_neg_one_pow_dotProduct_eq_zero {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ)
    {r x₀ : Fin m → ZMod 2} (hx₀_ker : subMatrix C u k *ᵥ x₀ = 0) (hx₀_dot : r ⬝ᵥ x₀ ≠ 0) :
    (∑ i : Fin (2 ^ m),
      if subMatrix C u k *ᵥ bitVec m i = 0 then (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m i).val) else 0) = 0 := by
  set S : ℝ := ∑ i : Fin (2 ^ m),
    if subMatrix C u k *ᵥ bitVec m i = 0 then (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m i).val) else 0
  let i₀ : Fin (2 ^ m) := (bitVecEquiv m).symm x₀
  have hi₀ : bitVec m i₀ = x₀ := bitVec_bitVecEquiv_symm m x₀
  have hx₀_one : r ⬝ᵥ x₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hx₀_dot
  have hneg : S = -S := by
    calc S
        = ∑ i : Fin (2 ^ m), if subMatrix C u k *ᵥ bitVec m (bitXorEquiv i₀ i) = 0 then
            (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m (bitXorEquiv i₀ i)).val) else 0 :=
          (Equiv.sum_comp (bitXorEquiv i₀) _).symm
      _ = ∑ i : Fin (2 ^ m), -(if subMatrix C u k *ᵥ bitVec m i = 0 then
            (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m i).val) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [bitXorEquiv_apply, bitVec_bitXor, hi₀, Matrix.mulVec_add, hx₀_ker, zero_add,
              dotProduct_add, neg_one_pow_val_add_eq_mul, hx₀_one, zmod2_val_one, pow_one]
            split_ifs <;> ring
      _ = -S := by rw [Finset.sum_neg_distrib]
  linarith

private lemma sum_ker_prod_eq_sum_dotProduct {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (S : Finset ↥u)
    (k : ↥u → ℕ) :
    (∑ i : Fin (2 ^ m), (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
      ∏ j ∈ S, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j)) =
    ∑ i : Fin (2 ^ m), if subMatrix C u k *ᵥ bitVec m i = 0 then
      (-1 : ℝ) ^ (((∑ j ∈ S, genRow C j.1 (k j)) ⬝ᵥ bitVec m i).val) else 0 :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : subMatrix C u k *ᵥ bitVec m i = 0
    · simp only [hi, ↓reduceIte, one_mul, sum_dotProduct, neg_one_pow_val_sum]
      exact Finset.prod_congr rfl fun j _ ↦ bitGainFactor_on_ker C hi j
    · simp [hi]

private lemma sum_ker_prod_eq_zero_of_rank_add {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u w : Finset (Fin s)} (hw : w ⊆ u)
    (hw_ne : w.Nonempty) {k : ↥u → ℕ}
    (hinc : (subMatrix C u (addIndicator w k)).rank = (subMatrix C u k).rank + w.card) :
    (∑ i : Fin (2 ^ m), (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w),
        bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j)) = 0 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hw_ne
  let e₀ : ↥w → ZMod 2 := fun j ↦ if j = ⟨j₀, hj₀⟩ then 1 else 0
  obtain ⟨x₀, hx₀_ker, hx₀_grad⟩ :=
    (rank_subMatrix_addIndicator_eq_add_card_iff C hw k).1 hinc e₀
  rw [sum_ker_prod_eq_sum_dotProduct]
  refine sum_ker_neg_one_pow_dotProduct_eq_zero C u k hx₀_ker ?_
  have hsum_eq : (∑ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w), genRow C j.1 (k j) ⬝ᵥ x₀) =
      1 := Finset.sum_eq_single (⟨j₀, hw hj₀⟩ : ↥u)
    (fun j hj hne ↦ by
      have hjw : j.1 ∈ w := (Finset.mem_filter.1 hj).2
      have hne' : (⟨j.1, hjw⟩ : ↥w) ≠ ⟨j₀, hj₀⟩ := fun h ↦ hne (Subtype.ext (Subtype.mk.inj h))
      simpa [e₀, hne'] using congr_fun hx₀_grad ⟨j.1, hjw⟩)
    (fun hnot ↦ absurd (Finset.mem_filter.2 ⟨Finset.mem_univ (⟨j₀, hw hj₀⟩ : ↥u), hj₀⟩) hnot)
    |>.trans (by simpa [e₀] using congr_fun hx₀_grad ⟨j₀, hj₀⟩)
  rw [sum_dotProduct, hsum_eq]; exact one_ne_zero

/-- Kernel-sum representation of `gainCoeff 2 (digitalNetPoint C) u k`: by bitwise XOR symmetry,
the double sum collapses to indices `i` in `ker (subMatrix C u k)` paired against `0`. -/
theorem gainCoeff_digitalNetPoint_eq_sum_ker {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k =
      ∑ i : Fin (2 ^ m), (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
        ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j) := by
  rw [gainCoeff_two_eq_sum_bitGainFactor]
  have h0_eq : (⟨0, by positivity⟩ : Fin (2 ^ m)) = 0 := Fin.ext (by simp)
  have hrow : ∀ i : Fin (2 ^ m),
      (∑ i', ∏ j : ↥u, bitGainFactor (digitalNetPoint C i j.1) (digitalNetPoint C i' j.1) (k j)) =
      ∑ r, ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C r j.1) (k j) := by
    intro i
    have hxor : ∀ i' : Fin (2 ^ m),
        (∏ j : ↥u, bitGainFactor (digitalNetPoint C i j.1) (digitalNetPoint C i' j.1) (k j)) =
          ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1)
            (digitalNetPoint C (bitXorEquiv i i') j.1) (k j) := fun i' ↦
      Finset.prod_congr rfl fun j _ ↦ by
        rw [bitXorEquiv_apply, bitGainFactor_digitalNetPoint_bitXor, h0_eq]
    simp_rw [hxor]
    exact Equiv.sum_comp (bitXorEquiv i)
      (fun r ↦ ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C r j.1) (k j))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show (1 / ((2 ^ m : ℕ) : ℝ)) * (((2 ^ m : ℕ) : ℝ) * ∑ r : Fin (2 ^ m),
        ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C r j.1) (k j)) =
      ∑ r, ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C r j.1) (k j) by
    field_simp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : subMatrix C u k *ᵥ bitVec m i = 0
  · simp [hi]
  · rw [ite_eq_right hi, zero_mul]; rw [subMatrix_mulVec_eq_zero_iff] at hi; push Not at hi
    obtain ⟨j₀, a₀, ha₀, hne⟩ := hi
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    rw [show digitalNetPoint C 0 j₀.1 = 0 by simp, bitGainFactor_zero_digitalNetPoint]
    exact ite_eq_right fun hall ↦ hne (hall a₀ ha₀)

/-- Signed powerset-fiber representation of `gainCoeff 2 (digitalNetPoint C) u k` via solution
counts of `subMatrix C u k *ᵥ bitVec m i = 0` and
`gradMatrix C u k *ᵥ bitVec m i = subsetVec u v`. -/
theorem gainCoeff_digitalNetPoint_eq_sum_powerset {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k =
      ∑ v ∈ u.powerset,
        ((Finset.univ.filter fun i : Fin (2 ^ m) ↦
          subMatrix C u k *ᵥ bitVec m i = 0 ∧
            gradMatrix C u k *ᵥ bitVec m i = subsetVec u v).card : ℝ) *
          (-1 : ℝ) ^ v.card := by
  classical
  rw [gainCoeff_digitalNetPoint_eq_sum_ker]
  let toSub : (↥u → ZMod 2) → Finset (Fin s) := fun y ↦
    (Finset.univ.filter fun j : ↥u ↦ y j = 1).map ⟨Subtype.val, Subtype.val_injective⟩
  have htoSub_mem : ∀ y : ↥u → ZMod 2, toSub y ∈ u.powerset := fun y ↦
    Finset.mem_powerset.2 fun x hx ↦ by rcases Finset.mem_map.1 hx with ⟨j, _, rfl⟩; exact j.2
  have hsub_toSub : ∀ y : ↥u → ZMod 2, subsetVec u (toSub y) = y := fun y ↦ funext fun j ↦ by
    simp only [subsetVec_apply, toSub, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    have hiff : (∃ j' : ↥u, y j' = 1 ∧ j'.1 = j.1) ↔ y j = 1 :=
      ⟨fun ⟨j', hy, hj⟩ ↦ Subtype.ext hj ▸ hy, fun hy ↦ ⟨j, hy, rfl⟩⟩
    rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
    rcases zmod2_eq_zero_or_one (y j) with h | h <;> rw [h] <;> decide
  have htoSub_sub : ∀ {v : Finset (Fin s)}, v ⊆ u → toSub (subsetVec u v) = v := fun {v} hvu ↦ by
    ext x; simp only [toSub, Finset.mem_map, Function.Embedding.coeFn_mk, subsetVec_apply]
    refine ⟨?_, fun hxv ↦ ⟨⟨x, hvu hxv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [hxv]⟩,
      rfl⟩⟩
    rintro ⟨j, hj, rfl⟩
    have hj' := (Finset.mem_filter.1 hj).2; by_cases hxv : j.1 ∈ v <;> simp_all
  have hpointwise : ∀ i : Fin (2 ^ m),
      (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
          (∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j)) =
        ∑ v ∈ u.powerset,
          (if subMatrix C u k *ᵥ bitVec m i = 0 ∧
              gradMatrix C u k *ᵥ bitVec m i = subsetVec u v then (1 : ℝ) else 0) *
            (-1 : ℝ) ^ v.card := fun i ↦ by
    by_cases hi : subMatrix C u k *ᵥ bitVec m i = 0
    · set y := gradMatrix C u k *ᵥ bitVec m i
      rw [Finset.sum_eq_single (toSub y)]
      · simp only [hi, true_and, hsub_toSub y, ↓reduceIte, one_mul]
        have hfac : ∀ j : ↥u,
            bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j) =
              if y j = 1 then -1 else 1 := fun j ↦ by
          rw [bitGainFactor_on_ker C hi j]; exact neg_one_pow_zmod2_val (y j)
        simp_rw [hfac, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1; simp [toSub]
      · intro v hv hne
        have hneq : y ≠ subsetVec u v := fun heq ↦
          hne ((htoSub_sub (Finset.mem_powerset.1 hv)).symm.trans (congr_arg toSub heq.symm))
        simp [hi, hneq]
      · intro hnot; exact absurd (htoSub_mem y) hnot
    · simp [hi]
  simp_rw [hpointwise]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_mul, Finset.sum_boole]

/-- Combined kernel-sum and signed powerset-count representations of
`gainCoeff 2 (digitalNetPoint C) u k`. -/
theorem gainCoeff_digitalNetPoint_representation {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k =
      (∑ i : Fin (2 ^ m),
        (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
          ∏ j : ↥u, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j)) ∧
    gainCoeff 2 (digitalNetPoint C) u k =
      (∑ v ∈ u.powerset,
        ((Finset.univ.filter fun i : Fin (2 ^ m) ↦
          subMatrix C u k *ᵥ bitVec m i = 0 ∧
            gradMatrix C u k *ᵥ bitVec m i = subsetVec u v).card : ℝ) *
          (-1 : ℝ) ^ v.card) :=
  ⟨gainCoeff_digitalNetPoint_eq_sum_ker C u k, gainCoeff_digitalNetPoint_eq_sum_powerset C u k⟩

/-- If `subMatrix C u (fun j ↦ k j + 1)` has full row rank `|u| + ∑ j : ↥u, k j` for nonempty `u`,
then `gainCoeff 2 (digitalNetPoint C) u k = 0`. -/
theorem gainCoeff_digitalNetPoint_eq_zero_of_rank_succ {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    {k : ↥u → ℕ}
    (hrank : (subMatrix C u (fun j ↦ k j + 1)).rank = u.card + ∑ j : ↥u, k j) :
    gainCoeff 2 (digitalNetPoint C) u k = 0 := by
  have hle_sum := rank_subMatrix_le_sum C u k
  have hle_inc := rank_subMatrix_addIndicator_le C (Finset.Subset.refl u) k
  rw [addIndicator_self] at hle_inc
  have hinc : (subMatrix C u (addIndicator u k)).rank = (subMatrix C u k).rank + u.card := by
    rw [addIndicator_self]; omega
  have hfilt : Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ u) = Finset.univ :=
    Finset.filter_true_of_mem fun j _ ↦ j.2
  rw [gainCoeff_digitalNetPoint_eq_sum_ker, ← hfilt]
  exact sum_ker_prod_eq_zero_of_rank_add C (Finset.Subset.refl u) hu hinc

/-- Nullity upper bound `gainCoeff 2 (digitalNetPoint C) u k ≤ 2 ^ (m - (subMatrix C u k).rank)`. -/
theorem gainCoeff_digitalNetPoint_le_two_pow_sub_rank {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k ≤ (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by
  rw [gainCoeff_digitalNetPoint_eq_sum_ker, sum_ker_prod_eq_sum_dotProduct]
  refine (Finset.sum_le_sum (g := fun i ↦ if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0)
    fun i _ ↦ ?_).trans_eq ?_
  · split_ifs <;> [exact neg_one_pow_zmod2_val_le_one _; rfl]
  · rw [Finset.sum_boole, card_filter_mulVec_bitVec_eq_zero]; push_cast; rfl

/-! ### 4. Generalized Gain Coefficients, Power-of-Two Dichotomy, and Row-Space Criterion -/

/-- Generalized gain coefficient `Γ_{u, k}^w` summing `∏_{j ∈ u ∩ w} N_{0, i, j}` over
`ker (subMatrix C u k)`. -/
noncomputable def genGainCoeff {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u w : Finset (Fin s)) (k : ↥u → ℕ) : ℝ :=
  ∑ i : Fin (2 ^ m), (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
    ∏ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w),
      bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j)

/-- Definitional unfolding of `genGainCoeff`. -/
lemma genGainCoeff_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u w : Finset (Fin s)) (k : ↥u → ℕ) :
    genGainCoeff C u w k =
      ∑ i : Fin (2 ^ m), (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w),
          bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j) := rfl

@[simp, grind =]
theorem genGainCoeff_empty {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    genGainCoeff C u ∅ k = (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by
  rw [genGainCoeff_def]
  simp only [Finset.notMem_empty, Finset.filter_false, Finset.prod_empty, mul_one]
  rw [Finset.sum_boole, card_filter_mulVec_bitVec_eq_zero]; push_cast; rfl

@[simp, grind =]
theorem genGainCoeff_self {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    genGainCoeff C u u k = gainCoeff 2 (digitalNetPoint C) u k := by
  rw [genGainCoeff_def, gainCoeff_digitalNetPoint_eq_sum_ker,
    Finset.filter_true_of_mem fun j _ ↦ j.2]

/-- For `w ⊆ u`, the inner product in `genGainCoeff C u w k` reindexes over `j : ↥w`. -/
theorem genGainCoeff_of_subset {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u w : Finset (Fin s)} (hw : w ⊆ u) (k : ↥u → ℕ) :
    genGainCoeff C u w k =
      ∑ i : Fin (2 ^ m),
        (if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0) *
          ∏ j : ↥w, bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1)
            (k ⟨j.1, hw j.2⟩) := by
  rw [genGainCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ congr_arg _ (Finset.prod_bij
    (fun (j : ↥w) _ ↦ (⟨j.1, hw j.2⟩ : ↥u)) (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm

private lemma sum_ker_neg_one_pow_dotProduct {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ)
    (r : Fin m → ZMod 2)
    (horth : ∀ x : Fin m → ZMod 2, subMatrix C u k *ᵥ x = 0 → r ⬝ᵥ x = 0) :
    (∑ i : Fin (2 ^ m),
      if subMatrix C u k *ᵥ bitVec m i = 0 then (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m i).val) else 0) =
      (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by
  have hcongr :
      (∑ i : Fin (2 ^ m),
        if subMatrix C u k *ᵥ bitVec m i = 0 then (-1 : ℝ) ^ ((r ⬝ᵥ bitVec m i).val) else 0) =
      ∑ i : Fin (2 ^ m), if subMatrix C u k *ᵥ bitVec m i = 0 then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : subMatrix C u k *ᵥ bitVec m i = 0 <;> simp [hi, horth (bitVec m i)]
  rw [hcongr, Finset.sum_boole, card_filter_mulVec_bitVec_eq_zero]; push_cast; rfl

private lemma linearForm_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) (x : ι → ZMod 2) :
    f x = (fun j ↦ f (Pi.single j 1)) ⬝ᵥ x := by
  have hx : x = ∑ j : ι, x j • Pi.single j 1 := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm (x j) _

/-- If `w ⊆ u` is nonempty and incrementing `k` on `w` increases the rank of `subMatrix C u k` by
`w.card`, then `genGainCoeff C u w k = 0`. -/
theorem genGainCoeff_eq_zero_of_rank_sub_eq {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u w : Finset (Fin s)} (hw : w ⊆ u)
    (hw_ne : w.Nonempty) {k : ↥u → ℕ}
    (hrank : (subMatrix C u (addIndicator w k)).rank - (subMatrix C u k).rank = w.card) :
    genGainCoeff C u w k = 0 := by
  have hmono : (subMatrix C u k).rank ≤ (subMatrix C u (addIndicator w k)).rank :=
    rank_subMatrix_mono C u fun j ↦ by rw [addIndicator_apply]; split_ifs <;> omega
  rw [genGainCoeff_def]
  exact sum_ker_prod_eq_zero_of_rank_add C hw hw_ne (by omega)

/-- If `w ⊆ u` is nonempty and incrementing `k` on `w` increases the rank of `subMatrix C u k` by
strictly less than `w.card`, there exists a nonempty `v ⊆ w` whose `bitGainFactor` product is `1`
across `ker (subMatrix C u k)`. -/
theorem exists_subset_prod_bitGainFactor_eq_one {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u w : Finset (Fin s)} (hw : w ⊆ u)
    (hw_ne : w.Nonempty) {k : ↥u → ℕ}
    (hrank : (subMatrix C u (addIndicator w k)).rank - (subMatrix C u k).rank < w.card) :
    ∃ v ⊆ w, v.Nonempty ∧
      ∀ i : Fin (2 ^ m), subMatrix C u k *ᵥ bitVec m i = 0 →
        ∏ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ v),
          bitGainFactor (digitalNetPoint C 0 j.1) (digitalNetPoint C i j.1) (k j) = 1 := by
  classical
  let K := LinearMap.ker (subMatrix C u k).mulVecLin
  let g := (gradSubMatrix C hw k).mulVecLin.domRestrict K
  by_cases hbot : LinearMap.range g = ⊥
  · obtain ⟨j₀, hj₀⟩ := hw_ne
    refine ⟨{j₀}, Finset.singleton_subset_iff.2 hj₀, Finset.singleton_nonempty j₀, fun i hi ↦ ?_⟩
    have hfilt : Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ ({j₀} : Finset (Fin s))) =
        {⟨j₀, hw hj₀⟩} := by ext j; simp [Subtype.ext_iff]
    have hg0 : g ⟨bitVec m i, hi⟩ = 0 :=
      (Submodule.mem_bot (ZMod 2)).1 (hbot ▸ LinearMap.mem_range_self g ⟨bitVec m i, hi⟩)
    have hdot0 : genRow C j₀ (k ⟨j₀, hw hj₀⟩) ⬝ᵥ bitVec m i = 0 := congr_fun hg0 ⟨j₀, hj₀⟩
    rw [hfilt, Finset.prod_singleton, bitGainFactor_on_ker C hi ⟨j₀, hw hj₀⟩, hdot0,
      ZMod.val_zero, pow_zero]
  · have hfin_lt : Module.finrank (ZMod 2) (LinearMap.range g) < w.card := by
      have hr := rank_subMatrix_addIndicator_eq C hw k
      change (subMatrix C u (addIndicator w k)).rank =
        (subMatrix C u k).rank + Module.finrank (ZMod 2) (LinearMap.range g) at hr
      omega
    have hlt_top : LinearMap.range g < ⊤ := lt_top_iff_ne_top.2 fun htop ↦ by
      have hdim : Module.finrank (ZMod 2) (LinearMap.range g) = w.card := by
        rw [htop, finrank_top, Module.finrank_pi (ZMod 2), Fintype.card_coe]
      omega
    obtain ⟨f, hf_ne, hrange_le⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range g) hlt_top
    let a : ↥w → ZMod 2 := fun j ↦ f (Pi.single j 1)
    have ha_ne : a ≠ 0 := fun ha0 ↦ hf_ne (LinearMap.ext fun x ↦ by
      rw [linearForm_eq_dotProduct f x]; change a ⬝ᵥ x = 0; simp [ha0])
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 ha_ne
    have hj₀_one : a j₀ = 1 := (zmod2_eq_zero_or_one (a j₀)).resolve_left hj₀
    let v : Finset (Fin s) :=
      (Finset.univ.filter fun j : ↥w ↦ a j = 1).map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨v, fun x hx ↦ by rcases Finset.mem_map.1 hx with ⟨j, _, rfl⟩; exact j.2,
      ⟨j₀.1, Finset.mem_map.2 ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj₀_one⟩, rfl⟩⟩,
      fun i hi ↦ ?_⟩
    rw [Finset.prod_congr rfl fun j _ ↦ bitGainFactor_on_ker C hi j, ← neg_one_pow_val_sum]
    have hfgx : f (g ⟨bitVec m i, hi⟩) = 0 := hrange_le (LinearMap.mem_range_self g _)
    rw [linearForm_eq_dotProduct f] at hfgx
    change a ⬝ᵥ (gradSubMatrix C hw k *ᵥ bitVec m i) = 0 at hfgx
    have hsum_eq :
        (∑ j ∈ Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ v), genRow C j.1 (k j) ⬝ᵥ bitVec m i) =
          a ⬝ᵥ (gradSubMatrix C hw k *ᵥ bitVec m i) := by
      rw [dotProduct, ← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.filter fun j : ↥w ↦ a j = 1))]
      · symm
        refine Finset.sum_bij (fun (j : ↥w) _ ↦ (⟨j.1, hw j.2⟩ : ↥u))
          (fun j hj ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_map.2 ⟨j, hj, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun j hj ↦ by
            rcases Finset.mem_map.1 (Finset.mem_filter.1 hj).2 with ⟨jw, hjw, hjval⟩
            exact ⟨jw, hjw, Subtype.ext hjval⟩)
          (fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2, one_mul, gradSubMatrix_mulVec_apply])
      · intro j _ hj; rw [Finset.mem_filter] at hj
        rcases zmod2_eq_zero_or_one (a j) with h0 | h1
        · simp [h0]
        · exact absurd ⟨Finset.mem_univ j, h1⟩ hj
    rw [hsum_eq, hfgx, ZMod.val_zero, pow_zero]

/-- Power-of-two dichotomy for generalized gain coefficients: for every `w ⊆ u`,
`genGainCoeff C u w k` is either `0` or `2 ^ (m - (subMatrix C u k).rank)`. -/
theorem genGainCoeff_eq_zero_or_two_pow {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u w : Finset (Fin s)} (hw : w ⊆ u)
    (k : ↥u → ℕ) :
    genGainCoeff C u w k = 0 ∨
      genGainCoeff C u w k = (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by
  classical
  suffices hind : ∀ (r : ℕ) (w' : Finset (Fin s)), w'.card = r → w' ⊆ u →
      genGainCoeff C u w' k = 0 ∨ genGainCoeff C u w' k = (2 : ℝ) ^ (m - (subMatrix C u k).rank)
    from hind w.card w rfl hw
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro w' hcard hw'
    by_cases hw'_ne : w'.Nonempty
    · have hle_inc := rank_subMatrix_addIndicator_le C hw' k
      have hmono : (subMatrix C u k).rank ≤ (subMatrix C u (addIndicator w' k)).rank :=
        rank_subMatrix_mono C u fun j ↦ by rw [addIndicator_apply]; split_ifs <;> omega
      rcases (by omega :
          (subMatrix C u (addIndicator w' k)).rank - (subMatrix C u k).rank ≤ w'.card).lt_or_eq
        with hlt | heq
      · obtain ⟨v, hvw', hv_ne, hv_prod⟩ :=
          exists_subset_prod_bitGainFactor_eq_one C hw' hw'_ne hlt
        have hsdiff_lt : (w' \ v).card < r := by
          rw [← hcard]; obtain ⟨x, hx⟩ := hv_ne
          exact Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun heq_s ↦
              (Finset.mem_sdiff.1 (heq_s.symm ▸ hvw' hx)).2 hx⟩)
        have hpeel : genGainCoeff C u w' k = genGainCoeff C u (w' \ v) k := by
          rw [genGainCoeff_def, genGainCoeff_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : subMatrix C u k *ᵥ bitVec m i = 0
          · simp only [hi, ↓reduceIte, one_mul]
            have hunion : Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w') =
                Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ w' \ v) ∪
                  Finset.univ.filter (fun j : ↥u ↦ j.1 ∈ v) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
                Finset.mem_sdiff]
              exact ⟨fun hjw ↦ by by_cases hjv : j.1 ∈ v <;> tauto,
                fun h ↦ h.elim And.left fun hjv ↦ hvw' hjv⟩
            have hdisj : Disjoint (Finset.univ.filter fun j : ↥u ↦ j.1 ∈ w' \ v)
                (Finset.univ.filter fun j : ↥u ↦ j.1 ∈ v) :=
              Finset.disjoint_left.2 fun j hj1 hj2 ↦
                (Finset.mem_sdiff.1 (Finset.mem_filter.1 hj1).2).2 (Finset.mem_filter.1 hj2).2
            rw [hunion, Finset.prod_union hdisj, hv_prod i hi, mul_one]
          · simp [hi]
        rw [hpeel]; exact ih (w' \ v).card hsdiff_lt (w' \ v) rfl (Finset.sdiff_subset.trans hw')
      · exact Or.inl (genGainCoeff_eq_zero_of_rank_sub_eq C hw' hw'_ne heq)
    · rw [Finset.not_nonempty_iff_eq_empty] at hw'_ne; subst hw'_ne
      exact Or.inr (genGainCoeff_empty C u k)

/-- Power-of-two dichotomy for base-`2` digital-net gain coefficients: every
`gainCoeff 2 (digitalNetPoint C) u k` is either `0` or `2 ^ (m - (subMatrix C u k).rank)`. -/
theorem gainCoeff_digitalNetPoint_eq_zero_or_two_pow {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k = 0 ∨
      gainCoeff 2 (digitalNetPoint C) u k = (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by
  rw [← genGainCoeff_self]; exact genGainCoeff_eq_zero_or_two_pow C (Finset.Subset.refl u) k

/-- The row space `Submodule.span (ZMod 2) (Set.range (subMatrix C u k))` equals
`LinearMap.range (subMatrix C u k)ᵀ.mulVecLin`. -/
theorem span_range_eq_range_transpose_mulVecLin {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    Submodule.span (ZMod 2) (Set.range (subMatrix C u k)) =
      LinearMap.range (subMatrix C u k)ᵀ.mulVecLin := by
  classical
  let e : (Σ j : ↥u, Fin (k j)) → (Σ j : ↥u, Fin (k j)) → ZMod 2 := fun jr ↦ Pi.single jr 1
  apply le_antisymm
  · rw [Submodule.span_le]; rintro _ ⟨jr, rfl⟩
    refine LinearMap.mem_range.2 ⟨e jr, funext fun ℓ ↦ ?_⟩
    change ∑ jr' : Σ j : ↥u, Fin (k j), subMatrix C u k jr' ℓ * e jr jr' = subMatrix C u k jr ℓ
    rw [Finset.sum_eq_single jr]
    · dsimp [e]; rw [Pi.single_eq_same, mul_one]
    · intro jr' _ hne; dsimp [e]; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ jr) hnot
  · rintro _ ⟨c, rfl⟩
    have hsum : (subMatrix C u k)ᵀ.mulVecLin c =
        ∑ jr : Σ j : ↥u, Fin (k j), c jr • subMatrix C u k jr := funext fun ℓ ↦ by
      rw [Finset.sum_apply]
      change ∑ jr : Σ j : ↥u, Fin (k j), subMatrix C u k jr ℓ * c jr = _
      exact Finset.sum_congr rfl fun jr _ ↦ mul_comm _ _
    rw [hsum]; exact Submodule.sum_mem _ fun jr _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨jr, rfl⟩)

private lemma mem_rowSpace_subMatrix_iff {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ)
    (r : Fin m → ZMod 2) :
    r ∈ Submodule.span (ZMod 2) (Set.range (subMatrix C u k)) ↔
      ∀ x : Fin m → ZMod 2, subMatrix C u k *ᵥ x = 0 → r ⬝ᵥ x = 0 := by
  constructor
  · intro hr x hx
    let W : Submodule (ZMod 2) (Fin m → ZMod 2) :=
      { carrier := {v | v ⬝ᵥ x = 0}
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) ⬝ᵥ x = 0; rw [add_dotProduct, ha, hb, add_zero]
        zero_mem' := zero_dotProduct x
        smul_mem' := fun c {a} ha ↦ by
          change (c • a) ⬝ᵥ x = 0; rw [smul_dotProduct, ha, smul_zero] }
    have hle : Submodule.span (ZMod 2) (Set.range (subMatrix C u k)) ≤ W := by
      rw [Submodule.span_le]; rintro _ ⟨jr, rfl⟩; exact congr_fun hx jr
    exact hle hr
  · intro horth; by_contra hnot
    obtain ⟨f, hfr, hspan_le⟩ := Submodule.exists_le_ker_of_notMem hnot
    let x₀ : Fin m → ZMod 2 := fun ℓ ↦ f (Pi.single ℓ 1)
    have hfx : ∀ v : Fin m → ZMod 2, f v = v ⬝ᵥ x₀ := fun v ↦ by
      rw [linearForm_eq_dotProduct f v, dotProduct_comm]
    have hx₀_ker : subMatrix C u k *ᵥ x₀ = 0 := funext fun jr ↦ by
      change subMatrix C u k jr ⬝ᵥ x₀ = 0
      rw [← hfx]; exact hspan_le (Submodule.subset_span ⟨jr, rfl⟩)
    exact hfr ((hfx r).trans (horth x₀ hx₀_ker))

/-- Row-space criterion for nonzero gain: `gainCoeff 2 (digitalNetPoint C) u k` equals
`2 ^ (m - (subMatrix C u k).rank)` if and only if `∑ j : ↥u, genRow C j.1 (k j)` lies in
`Submodule.span (ZMod 2) (Set.range (subMatrix C u k))`. -/
theorem gainCoeff_digitalNetPoint_eq_two_pow_iff {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k = (2 : ℝ) ^ (m - (subMatrix C u k).rank) ↔
      (∑ j : ↥u, genRow C j.1 (k j)) ∈ Submodule.span (ZMod 2) (Set.range (subMatrix C u k)) := by
  have hsum_char := (gainCoeff_digitalNetPoint_eq_sum_ker C u k).trans
    (sum_ker_prod_eq_sum_dotProduct C u Finset.univ k)
  rw [mem_rowSpace_subMatrix_iff]
  refine ⟨fun heq ↦ ?_, fun horth ↦ hsum_char.trans (sum_ker_neg_one_pow_dotProduct C u k _ horth)⟩
  by_contra hnot; push Not at hnot
  obtain ⟨x₀, hx₀_ker, hx₀_dot⟩ := hnot
  have hzero := sum_ker_neg_one_pow_dotProduct_eq_zero C u k hx₀_ker hx₀_dot
  rw [← hsum_char, heq] at hzero
  linarith [show (0 : ℝ) < (2 : ℝ) ^ (m - (subMatrix C u k).rank) by positivity]

/-- Row-space criterion for vanishing gain: `gainCoeff 2 (digitalNetPoint C) u k = 0` if and only
if `∑ j : ↥u, genRow C j.1 (k j)` does not lie in
`Submodule.span (ZMod 2) (Set.range (subMatrix C u k))`. -/
theorem gainCoeff_digitalNetPoint_eq_zero_iff {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k = 0 ↔
      (∑ j : ↥u, genRow C j.1 (k j)) ∉ Submodule.span (ZMod 2) (Set.range (subMatrix C u k)) := by
  rw [← gainCoeff_digitalNetPoint_eq_two_pow_iff]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - (subMatrix C u k).rank) := by positivity
  rcases gainCoeff_digitalNetPoint_eq_zero_or_two_pow C u k with h0 | hpow <;>
    simp [*, hpos.ne, hpos.ne']

/-- At `{j}` and `k = m`, `genRow C j m = 0`, so `gainCoeff 2 (digitalNetPoint C) {j} (fun _ ↦ m)`
equals `2 ^ (m - (subMatrix C {j} (fun _ ↦ m)).rank)`. -/
theorem gainCoeff_digitalNetPoint_singleton_m {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (j : Fin s) :
    gainCoeff 2 (digitalNetPoint C) {j} (fun _ ↦ m) =
      (2 : ℝ) ^ (m - (subMatrix C {j} (fun _ ↦ m)).rank) := by
  rw [gainCoeff_digitalNetPoint_eq_two_pow_iff,
    Finset.sum_eq_zero fun x _ ↦ genRow_of_ge C x.1 (le_refl m)]
  exact Submodule.zero_mem _

private lemma exists_maxGainCoeff_witness_and_pow {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (∃ u : Finset (Fin s), u.Nonempty ∧ ∃ k : ↥u → ℕ,
      gainCoeff 2 (digitalNetPoint C) u k = maxGainCoeff 2 (digitalNetPoint C)) ∧
    (∃ r ≤ m, maxGainCoeff 2 (digitalNetPoint C) = (2 : ℝ) ^ r) := by
  classical
  let R : Finset ℕ := (Finset.range (m + 1)).filter fun r ↦
    ∃ u : Finset (Fin s), u.Nonempty ∧ ∃ k : ↥u → ℕ,
      gainCoeff 2 (digitalNetPoint C) u k = (2 : ℝ) ^ r
  let j₀ : Fin s := ⟨0, hs⟩
  have hr₀ : m - (subMatrix C {j₀} (fun _ ↦ m)).rank ∈ R :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
      ⟨{j₀}, Finset.singleton_nonempty j₀, fun _ ↦ m, gainCoeff_digitalNetPoint_singleton_m C j₀⟩⟩
  set r := R.max' ⟨_, hr₀⟩
  have hr_mem : r ∈ R := Finset.max'_mem R ⟨_, hr₀⟩
  have hr_le : r ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr_mem).1)
  obtain ⟨u, hu, k, huk⟩ := (Finset.mem_filter.1 hr_mem).2
  have hge : (2 : ℝ) ^ r ≤ maxGainCoeff 2 (digitalNetPoint C) :=
    huk ▸ gainCoeff_le_maxGainCoeff_of_two_le (by norm_num) (digitalNetPoint C) hu k
  have hne_sub : Nonempty {v : Finset (Fin s) // v.Nonempty} :=
    ⟨⟨{j₀}, Finset.singleton_nonempty j₀⟩⟩
  have hle : maxGainCoeff 2 (digitalNetPoint C) ≤ (2 : ℝ) ^ r := by
    rw [maxGainCoeff_def]
    refine ciSup_le fun v ↦ ciSup_le fun k' ↦ ?_
    rcases gainCoeff_digitalNetPoint_eq_zero_or_two_pow C v.1 k' with h0 | hpow
    · rw [h0]; positivity
    · rw [hpow]; exact pow_le_pow_right₀ (by norm_num) (Finset.le_max' R _
        (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ⟨v.1, v.2, k', hpow⟩⟩))
  have hmax_eq : maxGainCoeff 2 (digitalNetPoint C) = (2 : ℝ) ^ r := le_antisymm hle hge
  exact ⟨⟨u, hu, k, huk.trans hmax_eq.symm⟩, ⟨r, hr_le, hmax_eq⟩⟩

/-- For dimension `1 ≤ s`, the supremum `maxGainCoeff 2 (digitalNetPoint C)` is attained at some
nonempty coordinate subset `u` and resolution vector `k : ↥u → ℕ`. -/
theorem exists_gainCoeff_eq_maxGainCoeff_digitalNetPoint {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∃ u : Finset (Fin s), u.Nonempty ∧ ∃ k : ↥u → ℕ,
      gainCoeff 2 (digitalNetPoint C) u k = maxGainCoeff 2 (digitalNetPoint C) :=
  (exists_maxGainCoeff_witness_and_pow hs C).1

/-- For dimension `1 ≤ s`, `maxGainCoeff 2 (digitalNetPoint C)` is a power of two `2 ^ r` with
`r ≤ m`. -/
theorem exists_maxGainCoeff_digitalNetPoint_eq_two_pow {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    ∃ r ≤ m, maxGainCoeff 2 (digitalNetPoint C) = (2 : ℝ) ^ r :=
  (exists_maxGainCoeff_witness_and_pow hs C).2

/-- Concrete intended-domain check on the canonical 2D `(0, 2, 2)` Sobol' net (`C 0 = I_2` and
`C 1 = [1, 1; 0, 1]`): both matrices are Sobol' direction matrices, `digitalNetPoint C` is a
`(0, 2, 2)`-net in base `2`, `gainCoeff 2 (digitalNetPoint C) Finset.univ 0 = 0`, and at
`k = (1, 0)` both `gainCoeff` and `maxGainCoeff` equal `2`. -/
theorem sobol_dim2_m2_maxGainCoeff :
    let C : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2) := fun j ↦
      if j = 0 then 1 else Matrix.of fun r c ↦ if r ≤ c then 1 else 0
    (∀ j : Fin 2, IsSobolDirectionMatrix (C j)) ∧ IsTMSNet 2 0 2 2 (digitalNetPoint C) ∧
      gainCoeff 2 (digitalNetPoint C) Finset.univ (fun _ ↦ 0) = 0 ∧
      gainCoeff 2 (digitalNetPoint C) Finset.univ (fun j ↦ if j.1 = 0 then 1 else 0) = 2 ∧
      maxGainCoeff 2 (digitalNetPoint C) = 2 := by
  intro C
  have htri : ∀ j r c : Fin 2, c < r → C j r c = 0 := by
    intro j r c; fin_cases j <;> fin_cases r <;> fin_cases c <;> decide
  have hdiag : ∀ j r : Fin 2, C j r r = 1 := by intro j r; fin_cases j <;> fin_cases r <;> decide
  have hsobol : ∀ j : Fin 2, IsSobolDirectionMatrix (C j) := fun j ↦
    (isSobolDirectionMatrix_def (C j)).2 ⟨fun r c hrc ↦ htri j r c hrc, hdiag j⟩
  have hker_card : ∀ a b : Fin 3, a.1 + b.1 ≤ 2 →
      (Finset.univ.filter fun i : Fin 4 ↦
        subMatrix C Finset.univ (fun j ↦ if j.1 = 0 then a.1 else b.1) *ᵥ bitVec 2 i = 0).card =
      2 ^ (2 - (a.1 + b.1)) := by decide
  have hnet : IsTMSNet 2 0 2 2 (digitalNetPoint C) := by
    refine isTMSNet_digitalNetPoint_of_univ (by norm_num) C (Nat.zero_le 2) fun k hk ↦ ?_
    let h0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 0
    let h1 : (1 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ 1
    let e : ↥(Finset.univ : Finset (Fin 2)) ≃ Fin 2 :=
      ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hsum_val : (∑ j : ↥(Finset.univ : Finset (Fin 2)), k j) = k ⟨0, h0⟩ + k ⟨1, h1⟩ :=
      (Equiv.sum_comp e (fun j ↦ k ⟨j, Finset.mem_univ j⟩)).trans (Fin.sum_univ_two _)
    set a := k ⟨0, h0⟩; set b := k ⟨1, h1⟩
    have hk_eq : ∀ j : ↥(Finset.univ : Finset (Fin 2)), k j = if j.1 = 0 then a else b :=
      fun ⟨j, _⟩ ↦ by fin_cases j <;> rfl
    have hfilt_eq :
        (Finset.univ.filter fun i : Fin 4 ↦ subMatrix C Finset.univ k *ᵥ bitVec 2 i = 0) =
        Finset.univ.filter fun i : Fin 4 ↦
          subMatrix C Finset.univ (fun j ↦ if j.1 = 0 then a else b) *ᵥ bitVec 2 i = 0 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, subMatrix_mulVec_eq_zero_iff]
      exact forall_congr' fun j ↦ by rw [hk_eq j]
    have hcard := card_filter_mulVec_bitVec_eq_zero (subMatrix C Finset.univ k)
    have hdec := hker_card ⟨a, by omega⟩ ⟨b, by omega⟩ (show a + b ≤ 2 by omega)
    dsimp only at hdec; rw [← hfilt_eq] at hdec
    have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (hcard.symm.trans (by convert hdec))
    have hrk_le := rank_subMatrix_le_m C Finset.univ k; omega
  have hgain0 : gainCoeff 2 (digitalNetPoint C) Finset.univ (fun _ ↦ 0) = 0 :=
    hnet.gainCoeff_eq_zero (by norm_num) Finset.univ_nonempty (by simp)
  let k₁₀ : ↥(Finset.univ : Finset (Fin 2)) → ℕ := fun j ↦ if j.1 = 0 then 1 else 0
  have hrk_k₁₀ : (subMatrix C Finset.univ k₁₀).rank = 1 := by
    have h1 :=
      ((isTMSNet_digitalNetPoint_iff (by norm_num) C).1 hnet).2 Finset.univ k₁₀ (by decide)
    have hsum1 : (∑ j : ↥(Finset.univ : Finset (Fin 2)), k₁₀ j) = 1 := by decide
    omega
  have hgain_k₁₀ : gainCoeff 2 (digitalNetPoint C) Finset.univ k₁₀ = 2 := by
    rw [show (2 : ℝ) = (2 : ℝ) ^ (2 - (subMatrix C Finset.univ k₁₀).rank) by rw [hrk_k₁₀]; norm_num,
      gainCoeff_digitalNetPoint_eq_two_pow_iff]
    let jr₀ : Σ j : ↥(Finset.univ : Finset (Fin 2)), Fin (k₁₀ j) :=
      ⟨⟨0, Finset.mem_univ 0⟩, ⟨0, by decide⟩⟩
    have heq_row : (∑ j : ↥(Finset.univ : Finset (Fin 2)), genRow C j.1 (k₁₀ j)) =
        subMatrix C Finset.univ k₁₀ jr₀ := by funext ℓ; fin_cases ℓ <;> decide
    rw [heq_row]; exact Submodule.subset_span ⟨jr₀, rfl⟩
  have hmax_le : maxGainCoeff 2 (digitalNetPoint C) ≤ 2 := by
    simpa using hnet.maxGainCoeff_two_le_two_pow
  have hmax_ge : (2 : ℝ) ≤ maxGainCoeff 2 (digitalNetPoint C) :=
    hgain_k₁₀ ▸ gainCoeff_le_maxGainCoeff_of_two_le (by norm_num) (digitalNetPoint C)
      Finset.univ_nonempty k₁₀
  exact ⟨hsobol, hnet, hgain0, hgain_k₁₀, le_antisymm hmax_le hmax_ge⟩

end Papers.arxiv_2106_10534
