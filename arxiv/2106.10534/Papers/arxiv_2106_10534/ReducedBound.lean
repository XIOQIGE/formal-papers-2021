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

public import Papers.arxiv_2106_10534.GainPowerOfTwo

/-!
# Reduced Upper Bounds and Projected Quality Parameters for Base-2 Digital Nets

This module formalizes the quality parameters `t`, `t_d`, `t_u`, and `t^*_u`, their maximum
identities and connections to `(t, m, s)`-nets, the reduced upper bound on scrambling gain
coefficients in terms of `t^*_u` with subset attainment, the exact formula for the maximal
scrambling gain coefficient `Γ` of any base-`2` digital net, and Schmid's `(1, 4, 4)` shift net
example from Sections 2.1, 2.5, and 5 of Zexin Pan and Art B. Owen, *"The nonzero gain coefficients
of Sobol's sequences are always powers of two"* (`arXiv:2106.10534v1`).

## Main declarations

- `minDepOrder`, `minPosDepOrder`, `minDepOrder_mem`, `minDepOrder_bounds`,
  `minPosDepOrder_mem`, `card_le_minPosDepOrder`, `minPosDepOrder_bounds_of_rank_eq`,
  `minPosDepOrder_eq_card_of_rank_lt`: minimum rank-deficient row counts and `sInf` bounds.
- `tSubParam`, `tDimParam`, `tParam`, `tStarParam`,
  `tStarParam_add_card_sub_one_bounds`: quality parameters `t_u`, `t_d`, `t`, and `t^*_u`.
- `isTMSNet_digitalNetPoint_iff_tParam_le`, `isTMSNet_tParam_digitalNetPoint`,
  `isTMSNet_proj_digitalNetPoint_iff_tSubParam_le`,
  `IsSobolDirectionMatrix.tSubParam_singleton_eq_zero`,
  `gainCoeff_digitalNetPoint_le_two_pow_tSubParam`: net characterizations and `t_u` bound.
- `tStarParam_le_tSubParam`, `tStarParam_subset_le_tSubParam`,
  `tSubParam_eq_sup_tStarParam`, `tDimParam_eq_sup_tSubParam`,
  `tDimParam_eq_sup_tStarParam`, `tParam_eq_sup_tDimParam`,
  `tParam_eq_sup_tSubParam`, `tParam_eq_sup_tStarParam`, `tParam_eq_tSubParam_univ`:
  order and supremum relations among `t`, `t_d`, `t_u`, and `t^*_u`.
- `gainCoeff_digitalNetPoint_le_two_zpow_tStarParam`,
  `sup_gainCoeff_card_le_two_pow_tDimParam`, `tStarParam_subset_add_card_le`,
  `exists_subset_gainCoeff_eq_two_zpow_tStarParam`,
  `sup_gainCoeff_le_and_subset_eq_two_zpow_tStarParam`: reduced `t^*_u` and `t_d` bounds and
  subset attainment when `C_{u, 1_u}` has full row rank.
- `maxGainCoeff_digitalNetPoint_of_exists_rank_lt`,
  `maxGainCoeff_digitalNetPoint_of_forall_rank_eq`, `maxGainCoeff_digitalNetPoint_eq_ite`:
  exact evaluation of `maxGainCoeff 2 (digitalNetPoint C)`.
- `schmidShiftNet`, `tParam_schmidShiftNet`, `isTMSNet_schmidShiftNet`,
  `rank_subMatrix_one_schmidShiftNet`, `tStarParam_schmidShiftNet`,
  `maxGainCoeff_schmidShiftNet`: Schmid's `(1, 4, 4)` shift net (`Γ = 8 < 16`).

## Source correspondence

Corresponds to Zexin Pan and Art B. Owen (`arXiv:2106.10534v1`):
- Sections 2.1 and 2.5: `isTMSNet_digitalNetPoint_iff_tParam_le`,
  `isTMSNet_tParam_digitalNetPoint`, `isTMSNet_proj_digitalNetPoint_iff_tSubParam_le`,
  `IsSobolDirectionMatrix.tSubParam_singleton_eq_zero`.
- Section 5 (quality parameters `t`, `t_d`, `t_u`, `t^*_u`):
  `gainCoeff_digitalNetPoint_le_two_pow_tSubParam`, `minDepOrder`, `minPosDepOrder`, `tSubParam`,
  `tDimParam`, `tParam`, `tStarParam`, `tStarParam_le_tSubParam`,
  `tStarParam_subset_le_tSubParam`, `tSubParam_eq_sup_tStarParam`,
  `tDimParam_eq_sup_tSubParam`, `tDimParam_eq_sup_tStarParam`, `tParam_eq_sup_tDimParam`,
  `tParam_eq_sup_tSubParam`, `tParam_eq_sup_tStarParam`, `tParam_eq_tSubParam_univ`.
- Section 5, Theorem 3 and dimension-`d` bound:
  `gainCoeff_digitalNetPoint_le_two_zpow_tStarParam`,
  `sup_gainCoeff_card_le_two_pow_tDimParam`, `tStarParam_subset_add_card_le`,
  `exists_subset_gainCoeff_eq_two_zpow_tStarParam`,
  `sup_gainCoeff_le_and_subset_eq_two_zpow_tStarParam`.
- Section 5, Corollary 5 and Example 1: `maxGainCoeff_digitalNetPoint_of_exists_rank_lt`,
  `maxGainCoeff_digitalNetPoint_of_forall_rank_eq`, `maxGainCoeff_digitalNetPoint_eq_ite`,
  `schmidShiftNet`, `tParam_schmidShiftNet`, `isTMSNet_schmidShiftNet`,
  `rank_subMatrix_one_schmidShiftNet`, `tStarParam_schmidShiftNet`, `maxGainCoeff_schmidShiftNet`.
-/

@[expose] public section

namespace Papers.arxiv_2106_10534

open scoped BigOperators Matrix
open QMC

/-! ### 1. Quality Parameters `t`, `t_d`, `t_u`, and `t^*_u` -/

/-- Minimum row count `∑ j : ↥u, k j` of a rank-deficient generator submatrix `subMatrix C u k`. -/
noncomputable def minDepOrder {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : ℕ :=
  sInf {K : ℕ | ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}

/-- Definitional unfolding of `minDepOrder`. -/
lemma minDepOrder_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : minDepOrder C u =
      sInf {K : ℕ | ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := rfl

/-- Minimum row count `∑ j : ↥u, k j` of a rank-deficient generator submatrix `subMatrix C u k`
with strictly positive row counts `1 ≤ k j` for all `j ∈ u`. -/
noncomputable def minPosDepOrder {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : ℕ :=
  sInf {K : ℕ | ∃ k : ↥u → ℕ, (∀ j, 1 ≤ k j) ∧ ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}

/-- Definitional unfolding of `minPosDepOrder`. -/
lemma minPosDepOrder_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : minPosDepOrder C u = sInf {K : ℕ | ∃ k : ↥u → ℕ,
      (∀ j, 1 ≤ k j) ∧ ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := rfl

/-- For nonempty `u`, `m + 1` belongs to the defining set of `minDepOrder C u`. -/
theorem mem_depOrder_set_m_add_one {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    m + 1 ∈ {K : ℕ | ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := by
  classical
  obtain ⟨j₀, hj₀⟩ := hu
  let k : ↥u → ℕ := fun j ↦ if j = ⟨j₀, hj₀⟩ then m + 1 else 0
  have hsum : ∑ j : ↥u, k j = m + 1 := by simp [k]
  exact ⟨k, hsum, lt_of_le_of_lt (rank_subMatrix_le_m C u k) (by omega)⟩

/-- For nonempty `u`, `minDepOrder C u` is attained by a rank-deficient `k : ↥u → ℕ`. -/
theorem minDepOrder_mem {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    ∃ k : ↥u → ℕ, ∑ j, k j = minDepOrder C u ∧ (subMatrix C u k).rank < ∑ j, k j :=
  Nat.sInf_mem ⟨m + 1, mem_depOrder_set_m_add_one C hu⟩

private lemma minDepOrder_le_of_rank_lt {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} {k : ↥u → ℕ} (hrk : (subMatrix C u k).rank < ∑ j, k j) :
    minDepOrder C u ≤ ∑ j, k j := Nat.sInf_le ⟨k, rfl, hrk⟩

/-- For nonempty `u`, `1 ≤ minDepOrder C u` and `minDepOrder C u ≤ m + 1`. -/
theorem minDepOrder_bounds {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    1 ≤ minDepOrder C u ∧ minDepOrder C u ≤ m + 1 := by
  obtain ⟨_, hsum, hrk⟩ := minDepOrder_mem C hu
  exact ⟨by omega, Nat.sInf_le (mem_depOrder_set_m_add_one C hu)⟩

/-- For nonempty `u`, `m + u.card` belongs to the defining set of `minPosDepOrder C u`. -/
theorem mem_posDepOrder_set_m_add_card {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    m + u.card ∈ {K : ℕ | ∃ k : ↥u → ℕ,
      (∀ j, 1 ≤ k j) ∧ ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := by
  classical
  obtain ⟨j₀, hj₀⟩ := hu
  let x₀ : ↥u := ⟨j₀, hj₀⟩
  let k : ↥u → ℕ := fun j ↦ if j = x₀ then m + 1 else 1
  have hsum : ∑ j : ↥u, k j = m + u.card := by
    have h1 : (∑ j : ↥u, k j) = ∑ j : ↥u, (1 + if j = x₀ then m else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [k]; split_ifs <;> omega
    rw [h1, Finset.sum_add_distrib]; simp [add_comm]
  have hpos : 0 < u.card := Finset.card_pos.2 ⟨j₀, hj₀⟩
  exact ⟨k, fun j ↦ by dsimp [k]; split_ifs <;> omega, hsum,
    lt_of_le_of_lt (rank_subMatrix_le_m C u k) (by omega)⟩

/-- For nonempty `u`, `minPosDepOrder C u` is attained by a rank-deficient `k ≥ 1`. -/
theorem minPosDepOrder_mem {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    ∃ k : ↥u → ℕ, (∀ j, 1 ≤ k j) ∧ ∑ j, k j = minPosDepOrder C u ∧
      (subMatrix C u k).rank < ∑ j, k j :=
  Nat.sInf_mem ⟨m + u.card, mem_posDepOrder_set_m_add_card C hu⟩

private lemma minPosDepOrder_le_of_rank_lt {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} {k : ↥u → ℕ} (hk1 : ∀ j, 1 ≤ k j)
    (hrk : (subMatrix C u k).rank < ∑ j, k j) : minPosDepOrder C u ≤ ∑ j, k j :=
  Nat.sInf_le ⟨k, hk1, rfl, hrk⟩

private lemma rank_subMatrix_eq_sum_of_lt_minPosDepOrder {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} {k : ↥u → ℕ}
    (hk1 : ∀ j, 1 ≤ k j) (hk : ∑ j, k j < minPosDepOrder C u) :
    (subMatrix C u k).rank = ∑ j, k j := by
  have hle := rank_subMatrix_le_sum C u k
  by_contra hne
  exact not_le_of_gt hk (minPosDepOrder_le_of_rank_lt C hk1 (lt_of_le_of_ne hle hne))

/-- For nonempty `u`, `u.card ≤ minPosDepOrder C u`. -/
theorem card_le_minPosDepOrder {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) : u.card ≤ minPosDepOrder C u := by
  obtain ⟨k, hk1, hsum, _⟩ := minPosDepOrder_mem C hu
  exact hsum ▸ (by simpa using Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hk1 j)

/-- If `(subMatrix C u (fun _ ↦ 1)).rank < u.card` on nonempty `u`, then
`minPosDepOrder C u = u.card`. -/
theorem minPosDepOrder_eq_card_of_rank_lt {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) (hrk : (subMatrix C u (fun _ ↦ 1)).rank < u.card) :
    minPosDepOrder C u = u.card := by
  have hsum : (∑ _ : ↥u, (1 : ℕ)) = u.card := by simp
  have hle := minPosDepOrder_le_of_rank_lt C (k := fun _ ↦ 1) (fun _ ↦ le_rfl) (hsum ▸ hrk)
  exact le_antisymm (hsum ▸ hle) (card_le_minPosDepOrder C hu)

/-- Whenever `m < u.card` (with `u` nonempty), `minPosDepOrder C u = u.card`. -/
theorem minPosDepOrder_eq_card_of_m_lt_card {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (hm : m < u.card) : minPosDepOrder C u = u.card :=
  minPosDepOrder_eq_card_of_rank_lt C hu (lt_of_le_of_lt (rank_subMatrix_le_m C u _) hm)

/-- For nonempty `u` with `u.card ≤ m + 1`, `minPosDepOrder C u ≤ m + 1`. -/
theorem minPosDepOrder_le_m_add_one_of_card_le {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (hcard : u.card ≤ m + 1) : minPosDepOrder C u ≤ m + 1 := by
  classical
  obtain ⟨j₀, hj₀⟩ := hu
  let x₀ : ↥u := ⟨j₀, hj₀⟩
  let k : ↥u → ℕ := fun j ↦ if j = x₀ then m + 2 - u.card else 1
  have hpos : 0 < u.card := Finset.card_pos.2 ⟨j₀, hj₀⟩
  have hsum : ∑ j : ↥u, k j = m + 1 := by
    have h1 : (∑ j : ↥u, k j) = ∑ j : ↥u, (1 + if j = x₀ then m + 1 - u.card else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by dsimp [k]; split_ifs <;> omega
    rw [h1, Finset.sum_add_distrib]; simp; omega
  exact hsum ▸ minPosDepOrder_le_of_rank_lt C (fun j ↦ by dsimp [k]; split_ifs <;> omega)
    (lt_of_le_of_lt (rank_subMatrix_le_m C u k) (by omega))

/-- For nonempty `u` with `u.card ≤ m`, `minPosDepOrder C u ≤ m + 1`. -/
theorem minPosDepOrder_le_m_add_one_of_card_le_m {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (hcard : u.card ≤ m) : minPosDepOrder C u ≤ m + 1 :=
  minPosDepOrder_le_m_add_one_of_card_le C hu (by omega)

/-- If `(subMatrix C u (fun _ ↦ 1)).rank = u.card` on nonempty `u`, then
`u.card + 1 ≤ minPosDepOrder C u` and `minPosDepOrder C u ≤ m + 1`. -/
theorem minPosDepOrder_bounds_of_rank_eq {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) (hrank : (subMatrix C u (fun _ ↦ 1)).rank = u.card) :
    u.card + 1 ≤ minPosDepOrder C u ∧ minPosDepOrder C u ≤ m + 1 := by
  have hcm : u.card ≤ m := hrank ▸ rank_subMatrix_le_m C u (fun _ ↦ 1)
  obtain ⟨k, hk1, hsum, hrk⟩ := minPosDepOrder_mem C hu
  have hlo := card_le_minPosDepOrder C hu
  have hne : minPosDepOrder C u ≠ u.card := fun heq ↦ by
    have hsum1 : ∑ j : ↥u, k j = ∑ _ : ↥u, 1 := by rw [hsum, heq]; simp
    have hkeq : k = fun _ ↦ 1 := funext fun j ↦
      ((Finset.sum_eq_sum_iff_of_le fun x _ ↦ hk1 x).1 hsum1.symm j (Finset.mem_univ j)).symm
    rw [hkeq, hrank] at hrk; simp at hrk
  exact ⟨by omega, minPosDepOrder_le_m_add_one_of_card_le_m C hu hcm⟩

/-- Subset quality parameter `t_u = m + 1 - minDepOrder C u` on coordinate subset `u`. -/
noncomputable def tSubParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : ℕ := m + 1 - minDepOrder C u

/-- Definitional unfolding of `tSubParam`. -/
lemma tSubParam_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : tSubParam C u = m + 1 - minDepOrder C u := rfl

/-- Dimension-`d` projected quality parameter `t_d` over coordinate subsets `u` with `|u| ≤ d`. -/
noncomputable def tDimParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (d : ℕ) : ℕ :=
  m + 1 - sInf {K : ℕ | ∃ u : Finset (Fin s), u.card ≤ d ∧
    ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}

/-- Definitional unfolding of `tDimParam`. -/
lemma tDimParam_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (d : ℕ) :
    tDimParam C d = m + 1 - sInf {K : ℕ | ∃ u : Finset (Fin s), u.card ≤ d ∧
      ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := rfl

/-- Overall quality parameter `t` of the base-`2` digital net generated by `C`. -/
noncomputable def tParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) : ℕ :=
  m + 1 - sInf {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧
    ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}

/-- Definitional unfolding of `tParam`. -/
lemma tParam_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    tParam C = m + 1 - sInf {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧
      ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := rfl

/-- Reduced subset quality parameter `t^*_u = m + 1 - minPosDepOrder C u` (valued in `ℤ`). -/
noncomputable def tStarParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : ℤ := (m : ℤ) + 1 - (minPosDepOrder C u : ℤ)

/-- Definitional unfolding of `tStarParam`. -/
lemma tStarParam_def {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (u : Finset (Fin s)) : tStarParam C u = (m : ℤ) + 1 - (minPosDepOrder C u : ℤ) := rfl

/-- Restricting `u` to nonempty subsets in `tDimParam C d` leaves the defining `sInf` unchanged. -/
theorem tDimParam_eq_nonempty {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (d : ℕ) :
    tDimParam C d = m + 1 - sInf {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧ u.card ≤ d ∧
      ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j} := by
  rw [tDimParam_def]; congr 2; ext K
  refine ⟨fun ⟨u, hd, k, hk, hrk⟩ ↦ ⟨u, ?_, hd, k, hk, hrk⟩,
    fun ⟨u, _, hd, k, hk, hrk⟩ ↦ ⟨u, hd, k, hk, hrk⟩⟩
  by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot; subst hnot; simp at hrk

private lemma sInf_tDimParam_bounds {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {d : ℕ} (hd1 : 1 ≤ d) (hs : 1 ≤ s) :
    let S := {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧ u.card ≤ d ∧
      ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}
    S.Nonempty ∧ 1 ≤ sInf S ∧ sInf S ≤ m + 1 := by
  intro S
  have hm1 : m + 1 ∈ S := ⟨{⟨0, hs⟩}, Finset.singleton_nonempty _, by simp [hd1],
    mem_depOrder_set_m_add_one C (Finset.singleton_nonempty _)⟩
  obtain ⟨_, _, _, _, hk, hrk⟩ := Nat.sInf_mem ⟨m + 1, hm1⟩
  exact ⟨⟨m + 1, hm1⟩, by omega, Nat.sInf_le hm1⟩

private lemma tParam_eq_tDimParam_self {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    tParam C = tDimParam C s := by
  rw [tParam_def, tDimParam_eq_nonempty]; congr 2; ext K
  exact ⟨fun ⟨u, hu, k, hk, hrk⟩ ↦
      ⟨u, hu, (Finset.card_le_univ u).trans_eq (Fintype.card_fin s), k, hk, hrk⟩,
    fun ⟨u, hu, _, k, hk, hrk⟩ ↦ ⟨u, hu, k, hk, hrk⟩⟩

/-- For nonempty `u`, `tSubParam C u ≤ m`. -/
theorem tSubParam_le_m {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) : tSubParam C u ≤ m := by
  have h := (minDepOrder_bounds C hu).1; rw [tSubParam_def]; omega

/-- For `1 ≤ d` and `d ≤ s`, `tDimParam C d ≤ m`. -/
theorem tDimParam_le_m {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) : tDimParam C d ≤ m := by
  have h := (sInf_tDimParam_bounds C hd1 (hd1.trans hds)).2.1; rw [tDimParam_eq_nonempty]; omega

/-- For `1 ≤ s`, `tParam C ≤ m`. -/
theorem tParam_le_m {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) (hs : 1 ≤ s) :
    tParam C ≤ m := by
  rw [tParam_eq_tDimParam_self]; exact tDimParam_le_m C hs le_rfl

/-- For nonempty `u` with `u.card ≤ m + 1`, `0 ≤ tStarParam C u`. -/
theorem tStarParam_nonneg_of_card_le {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) (hcard : u.card ≤ m + 1) : 0 ≤ tStarParam C u := by
  have h := minPosDepOrder_le_m_add_one_of_card_le C hu hcard; rw [tStarParam_def]; omega

/-- For nonempty `u` with `(subMatrix C u (fun _ ↦ 1)).rank = u.card`, `0 ≤ tStarParam C u`. -/
theorem tStarParam_nonneg_of_rank_eq {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) (hrank : (subMatrix C u (fun _ ↦ 1)).rank = u.card) :
    0 ≤ tStarParam C u := by
  have h := (minPosDepOrder_bounds_of_rank_eq C hu hrank).2; rw [tStarParam_def]; omega

/-- For every nonempty `u`, `0 ≤ tStarParam C u + u.card - 1` and
`tStarParam C u + u.card - 1 ≤ m`. -/
theorem tStarParam_add_card_sub_one_bounds {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty) :
    0 ≤ tStarParam C u + (u.card : ℤ) - 1 ∧ tStarParam C u + (u.card : ℤ) - 1 ≤ m := by
  have hlo := card_le_minPosDepOrder C hu
  have hhi : minPosDepOrder C u ≤ m + u.card := Nat.sInf_le (mem_posDepOrder_set_m_add_card C hu)
  rw [tStarParam_def]; omega

/-! ### 2. Subset Helpers and Connections to `(t, m, s)`-Nets -/

private noncomputable def subFinset {s : ℕ} (u : Finset (Fin s)) (P : ↥u → Prop) :
    Finset (Fin s) := by
  classical
  exact (Finset.univ.filter P).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma subFinset_subset {s : ℕ} (u : Finset (Fin s)) (P : ↥u → Prop) :
    subFinset u P ⊆ u := fun _ hx ↦ by
  simp only [subFinset, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
  rcases hx with ⟨j, _, rfl⟩; exact j.2

private lemma mem_subFinset_iff {s : ℕ} {u : Finset (Fin s)} (P : ↥u → Prop) (j : ↥u) :
    j.1 ∈ subFinset u P ↔ P j := by
  simp only [subFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨j', hj', hval⟩ ↦ Subtype.ext hval ▸ hj', fun hj ↦ ⟨j, hj, rfl⟩⟩

private lemma sum_subFinset {M : Type*} [AddCommMonoid M] {s : ℕ} (u : Finset (Fin s))
    (P : ↥u → Prop) (f : ↥u → M) (hzero : ∀ j : ↥u, ¬ P j → f j = 0) :
    (∑ j : ↥(subFinset u P), f ⟨j.1, subFinset_subset u P j.2⟩) = ∑ j : ↥u, f j := by
  classical
  rw [← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.filter fun j : ↥u ↦ j.1 ∈ subFinset u P))]
  · refine Finset.sum_bij (fun (j : ↥(subFinset u P)) _ ↦ ⟨j.1, subFinset_subset u P j.2⟩)
      (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  · intro j _ hj; rw [Finset.mem_filter] at hj
    exact hzero j fun hp ↦ hj ⟨Finset.mem_univ j, (mem_subFinset_iff P j).2 hp⟩

private noncomputable def extendZero {s : ℕ} {v u : Finset (Fin s)} (_ : v ⊆ u) (k : ↥v → ℕ) :
    ↥u → ℕ := fun j ↦ if hj : j.1 ∈ v then k ⟨j.1, hj⟩ else 0

private lemma sum_extendZero {s : ℕ} {v u : Finset (Fin s)} (hvu : v ⊆ u) (k : ↥v → ℕ) :
    ∑ j : ↥u, extendZero hvu k j = ∑ j : ↥v, k j := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : ↥u ↦ j.1 ∈ v))]
  · symm
    refine Finset.sum_bij (fun (j : ↥v) _ ↦ (⟨j.1, hvu j.2⟩ : ↥u))
      (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.1 hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [extendZero, j.2])
  · intro j _ hj; rw [Finset.mem_filter] at hj
    have hjv : j.1 ∉ v := fun hv ↦ hj ⟨Finset.mem_univ j, hv⟩; simp [extendZero, hjv]

private lemma rank_subMatrix_extendZero {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {v u : Finset (Fin s)} (hvu : v ⊆ u) (k : ↥v → ℕ) :
    (subMatrix C u (extendZero hvu k)).rank = (subMatrix C v k).rank := by
  let f : (Σ j : ↥v, Fin (k j)) → (Σ j : ↥u, Fin (extendZero hvu k j)) := fun ⟨j, r⟩ ↦
    ⟨⟨j.1, hvu j.2⟩, ⟨r.1, by simp only [extendZero, j.2, ↓reduceDIte]; exact r.2⟩⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h ↦ by
      have hj : j₁ = j₂ := Subtype.ext (Subtype.mk.inj (Sigma.mk.inj_iff.1 h).1); subst hj
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (Fin.mk.inj (eq_of_heq (Sigma.mk.inj_iff.1 h).2)))),
      by rw [Fintype.card_sigma, Fintype.card_sigma]; simp only [Fintype.card_fin]
         exact (sum_extendZero hvu k).symm⟩
  have hsub : subMatrix C v k =
      (subMatrix C u (extendZero hvu k)).submatrix (Equiv.ofBijective f hf) (Equiv.refl _) := by
    ext ⟨j, r⟩ ℓ; simp [f, subMatrix_def]
  rw [hsub, Matrix.rank_submatrix]

/-- In dimension `1 ≤ s`, `digitalNetPoint C` is a `(t, m, s)`-net in base `2` if and only if
`tParam C ≤ t` and `t ≤ m`. -/
theorem isTMSNet_digitalNetPoint_iff_tParam_le {t m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsTMSNet 2 t m s (digitalNetPoint C) ↔ tParam C ≤ t ∧ t ≤ m := by
  rw [isTMSNet_digitalNetPoint_iff_nonempty hs C, tParam_eq_tDimParam_self, tDimParam_eq_nonempty]
  set S := {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧ u.card ≤ s ∧
    ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}
  obtain ⟨hne, hlo, hhi⟩ := sInf_tDimParam_bounds C hs hs
  constructor
  · rintro ⟨htm, hall⟩
    obtain ⟨u, hu, _, k, hk, hrk⟩ := Nat.sInf_mem hne
    have hgt : m - t < sInf S := by
      by_contra hle; push Not at hle; have := hall u hu k (hk ▸ hle); omega
    exact ⟨by omega, htm⟩
  · rintro ⟨ht, htm⟩
    refine ⟨htm, fun u hu k hk ↦ ?_⟩
    have hlt_sInf : ∑ j : ↥u, k j < sInf S := by omega
    have hle := rank_subMatrix_le_sum C u k
    by_contra hne_rk
    exact not_le_of_gt hlt_sInf (Nat.sInf_le
      ⟨u, hu, (Finset.card_le_univ u).trans_eq (Fintype.card_fin s), k, rfl,
        lt_of_le_of_ne hle hne_rk⟩)

/-- In dimension `1 ≤ s`, `digitalNetPoint C` is a `(tParam C, m, s)`-net in base `2`. -/
theorem isTMSNet_tParam_digitalNetPoint {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    IsTMSNet 2 (tParam C) m s (digitalNetPoint C) :=
  (isTMSNet_digitalNetPoint_iff_tParam_le hs C).2 ⟨le_rfl, tParam_le_m C hs⟩

private noncomputable def projEquivOfMap {s : ℕ} {u : Finset (Fin s)}
    (e : Fin u.card ↪ Fin s) (he : Finset.univ.map e = u) : Fin u.card ≃ ↥u :=
  Equiv.ofBijective
    (fun j ↦ ⟨e j, (Finset.ext_iff.1 he (e j)).1 (Finset.mem_map_of_mem e (Finset.mem_univ j))⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun _ _ h ↦ e.injective (Subtype.mk.inj h), by simp⟩)

@[simp]
private lemma projEquivOfMap_coe {s : ℕ} {u : Finset (Fin s)}
    (e : Fin u.card ↪ Fin s) (he : Finset.univ.map e = u) (j : Fin u.card) :
    (projEquivOfMap e he j).1 = e j := rfl

private lemma sum_and_rank_proj_univ {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (e : Fin u.card ↪ Fin s) (he : Finset.univ.map e = u) (ku : ↥u → ℕ) :
    (∑ j : ↥(Finset.univ : Finset (Fin u.card)), ku (projEquivOfMap e he j.1)) = ∑ j : ↥u, ku j ∧
      (subMatrix (fun j ↦ C (e j)) Finset.univ (fun j ↦ ku (projEquivOfMap e he j.1))).rank =
        (subMatrix C u ku).rank := by
  let φ := projEquivOfMap e he
  let kv : ↥(Finset.univ : Finset (Fin u.card)) → ℕ := fun j ↦ ku (φ j.1)
  have hsum : ∑ j, kv j = ∑ j, ku j :=
    (Finset.sum_bij (fun (j : ↥(Finset.univ : Finset (Fin u.card))) _ ↦ j.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun j _ ↦ ⟨⟨j, Finset.mem_univ j⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).trans
      (Equiv.sum_comp φ ku)
  let f : (Σ j : ↥(Finset.univ : Finset (Fin u.card)), Fin (kv j)) → (Σ j : ↥u, Fin (ku j)) :=
    fun ⟨j, r⟩ ↦ ⟨φ j.1, r⟩
  have hf : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨fun ⟨j₁, r₁⟩ ⟨j₂, r₂⟩ h ↦ by
      have hj : j₁ = j₂ := Subtype.ext (φ.injective (Sigma.mk.inj_iff.1 h).1); subst hj
      exact Sigma.ext rfl (Sigma.mk.inj_iff.1 h).2,
      by rw [Fintype.card_sigma, Fintype.card_sigma]; simp only [Fintype.card_fin]; exact hsum⟩
  have hsub : subMatrix (fun j ↦ C (e j)) Finset.univ kv =
      (subMatrix C u ku).submatrix (Equiv.ofBijective f hf) (Equiv.refl _) := by
    ext ⟨j, r⟩ ℓ; simp [f, φ, subMatrix_def, genRow_def]
  exact ⟨hsum, by rw [hsub, Matrix.rank_submatrix]⟩

private lemma tParam_proj_eq_tSubParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) (e : Fin u.card ↪ Fin s) (he : Finset.univ.map e = u) :
    tParam (fun j ↦ C (e j)) = tSubParam C u := by
  let φ := projEquivOfMap e he
  rw [tParam_def, tSubParam_def, minDepOrder_def]; congr 2; ext K
  constructor
  · rintro ⟨v, _, kv, rfl, hrkv⟩
    let kUniv := extendZero (Finset.subset_univ v) kv
    let ku : ↥u → ℕ := fun j ↦ kUniv ⟨φ.symm j, Finset.mem_univ _⟩
    have hkv' : (fun j : ↥(Finset.univ : Finset (Fin u.card)) ↦ ku (φ j.1)) = kUniv :=
      funext fun j ↦ by simp [ku, φ]
    obtain ⟨hs1, hr1⟩ := sum_and_rank_proj_univ C e he ku
    have hs_eq : (∑ j, (fun j : ↥Finset.univ ↦ ku (φ j.1)) j) = ∑ j, kv j :=
      (congrArg (fun g ↦ ∑ j, g j) hkv').trans (sum_extendZero (Finset.subset_univ v) kv)
    have hr_eq : (subMatrix (fun j ↦ C (e j)) Finset.univ (fun j ↦ ku (φ j.1))).rank =
        (subMatrix (fun j ↦ C (e j)) v kv).rank :=
      (congrArg (fun g ↦ (subMatrix (fun j ↦ C (e j)) Finset.univ g).rank) hkv').trans
        (rank_subMatrix_extendZero _ (Finset.subset_univ v) kv)
    dsimp only [φ] at hs_eq hr_eq
    exact ⟨ku, hs1.symm.trans hs_eq, by omega⟩
  · rintro ⟨ku, rfl, hrku⟩
    obtain ⟨hs1, hr1⟩ := sum_and_rank_proj_univ C e he ku
    exact ⟨Finset.univ, ⟨⟨0, hu.card_pos⟩, Finset.mem_univ _⟩, _, hs1, by omega⟩

/-- For nonempty `u` and any injective enumeration `e : Fin u.card ↪ Fin s` with image `u`, the
projected point set `fun i j ↦ digitalNetPoint C i (e j)` is a `(t, m, u.card)`-net in base `2` if
and only if `tSubParam C u ≤ t` and `t ≤ m`. -/
theorem isTMSNet_proj_digitalNetPoint_iff_tSubParam_le {t m s : ℕ}
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)} {u : Finset (Fin s)} (hu : u.Nonempty)
    (e : Fin u.card ↪ Fin s) (he : Finset.univ.map e = u) :
    IsTMSNet 2 t m u.card (fun i j ↦ digitalNetPoint C i (e j)) ↔
      tSubParam C u ≤ t ∧ t ≤ m := by
  have hpt : (fun i j ↦ digitalNetPoint C i (e j)) = digitalNetPoint (fun j ↦ C (e j)) := by
    funext i j; rw [digitalNetPoint_def, digitalNetPoint_def]
  rw [hpt, isTMSNet_digitalNetPoint_iff_tParam_le hu.card_pos (fun j ↦ C (e j)),
    tParam_proj_eq_tSubParam C hu e he]

/-- If `C j` is a Sobol' direction matrix, then `tSubParam C {j} = 0`. -/
theorem IsSobolDirectionMatrix.tSubParam_singleton_eq_zero {m s : ℕ}
    {C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)} {j : Fin s}
    (hC : IsSobolDirectionMatrix (C j)) : tSubParam C {j} = 0 := by
  let u : Finset (Fin s) := {j}
  have hcard : u.card = 1 := Finset.card_singleton j
  let e₀ : Fin u.card ↪ Fin 1 := ⟨fun x ↦ ⟨x.1, hcard ▸ x.2⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let e : Fin u.card ↪ Fin s :=
    ⟨fun _ ↦ j, fun a b _ ↦ Fin.ext (by have := a.2; have := b.2; omega)⟩
  have he : Finset.univ.map e = u := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, e, u, Finset.mem_singleton]
    exact ⟨fun ⟨_, hx⟩ ↦ hx.symm, fun hx ↦ ⟨⟨0, hcard ▸ Nat.zero_lt_one⟩, hx.symm⟩⟩
  have hiff := (isTMSNet_proj_digitalNetPoint_iff_tSubParam_le (Finset.singleton_nonempty j) e he).1
    ((hC.isTMSNet_proj_one).proj (by norm_num) (Finset.singleton_nonempty j).card_pos e₀)
  omega

/-- Projected `(t_u, m, |u|)`-net gain bound: for every nonempty `u` and `k : ↥u → ℕ`,
`gainCoeff 2 (digitalNetPoint C) u k ≤ 2 ^ (tSubParam C u + u.card - 1)`. -/
theorem gainCoeff_digitalNetPoint_le_two_pow_tSubParam {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k ≤ (2 : ℝ) ^ (tSubParam C u + u.card - 1) := by
  let e : Fin u.card ↪ Fin s := (u.orderEmbOfFin rfl).toEmbedding
  have he : Finset.univ.map e = u := by simp [e]
  let φ := projEquivOfMap e he
  let x' : Fin (2 ^ m) → Fin u.card → ℝ := fun i j ↦ digitalNetPoint C i (e j)
  have hnet : IsTMSNet 2 (tSubParam C u) m u.card x' :=
    (isTMSNet_proj_digitalNetPoint_iff_tSubParam_le hu e he).2 ⟨le_rfl, tSubParam_le_m C hu⟩
  let k' : ↥(Finset.univ : Finset (Fin u.card)) → ℕ := fun j ↦ k (φ j.1)
  have hgain_eq : gainCoeff 2 (digitalNetPoint C) u k = gainCoeff 2 x' Finset.univ k' := by
    rw [gainCoeff_def, gainCoeff_def, Finset.card_univ, Fintype.card_fin]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    symm
    exact Finset.prod_bij (fun (j : ↥(Finset.univ : Finset (Fin u.card))) _ ↦ φ j.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (φ.injective h))
      (fun j _ ↦ ⟨⟨φ.symm j, Finset.mem_univ _⟩, Finset.mem_univ _, Equiv.apply_symm_apply φ j⟩)
      (fun _ _ ↦ rfl)
  rw [hgain_eq]
  simpa using hnet.gainCoeff_two_le_two_pow ⟨⟨0, hu.card_pos⟩, Finset.mem_univ _⟩ k'

/-! ### 3. Comparison and Maximum Identities Among `t`, `t_d`, `t_u`, and `t^*_u` -/

/-- For nonempty `u`, `tStarParam C u ≤ tSubParam C u`. -/
theorem tStarParam_le_tSubParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) : tStarParam C u ≤ (tSubParam C u : ℤ) := by
  obtain ⟨_, _, hsum, hrk⟩ := minPosDepOrder_mem C hu
  have hle : minDepOrder C u ≤ minPosDepOrder C u := hsum ▸ minDepOrder_le_of_rank_lt C hrk
  have hbd := (minDepOrder_bounds C hu).2; rw [tStarParam_def, tSubParam_def]; omega

/-- Monotonicity of `tSubParam` under inclusion of nonempty coordinate subsets `v ⊆ u`. -/
theorem tSubParam_mono_subset {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {v u : Finset (Fin s)} (hv : v.Nonempty) (hvu : v ⊆ u) : tSubParam C v ≤ tSubParam C u := by
  obtain ⟨k, hsum, hrk⟩ := minDepOrder_mem C hv
  have hs := sum_extendZero hvu k; have hr := rank_subMatrix_extendZero C hvu k
  have hle := minDepOrder_le_of_rank_lt C (k := extendZero hvu k) (by omega)
  have hbd := (minDepOrder_bounds C (hv.mono hvu)).2; rw [tSubParam_def, tSubParam_def]; omega

/-- For nonempty `v ⊆ u`, `tStarParam C v ≤ tSubParam C u`. -/
theorem tStarParam_subset_le_tSubParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {v u : Finset (Fin s)} (hv : v.Nonempty) (hvu : v ⊆ u) :
    tStarParam C v ≤ (tSubParam C u : ℤ) :=
  (tStarParam_le_tSubParam C hv).trans (by exact_mod_cast tSubParam_mono_subset C hv hvu)

/-- For nonempty `u`, `tSubParam C u` equals the maximum of `tStarParam C v` over nonempty
subsets `v ⊆ u`. -/
theorem tSubParam_eq_sup_tStarParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {u : Finset (Fin s)} (hu : u.Nonempty) :
    (tSubParam C u : ℤ) =
      (u.powerset.filter Finset.Nonempty).sup'
        ⟨u, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl u), hu⟩⟩
        (tStarParam C) := by
  apply le_antisymm
  · obtain ⟨k, hsum, hrk⟩ := minDepOrder_mem C hu
    obtain ⟨j₀, hj₀⟩ : ∃ j : ↥u, 1 ≤ k j := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ (by have := hall j; omega : k j = 0)
      omega
    let v := subFinset u (fun j ↦ 1 ≤ k j)
    have hvu : v ⊆ u := subFinset_subset u _
    have hv_ne : v.Nonempty := ⟨j₀.1, (mem_subFinset_iff _ j₀).2 hj₀⟩
    let kv : ↥v → ℕ := fun j ↦ k ⟨j.1, hvu j.2⟩
    have hkv1 : ∀ j : ↥v, 1 ≤ kv j := fun j ↦ (mem_subFinset_iff _ ⟨j.1, hvu j.2⟩).1 j.2
    have hext_eq : extendZero hvu kv = k := funext fun j ↦ by
      by_cases hj : j.1 ∈ v
      · simp [extendZero, hj, kv]
      · have hnot := mt (mem_subFinset_iff _ j).2 hj; simp [extendZero, hj]; omega
    have hsum_kv : ∑ j : ↥v, kv j = minDepOrder C u := by
      rw [← sum_extendZero hvu kv, hext_eq, hsum]
    have hrk_kv : (subMatrix C v kv).rank < ∑ j : ↥v, kv j := by
      rw [← rank_subMatrix_extendZero C hvu kv, hext_eq, hsum_kv, ← hsum]; exact hrk
    have hpos_le : minPosDepOrder C v ≤ minDepOrder C u :=
      hsum_kv ▸ minPosDepOrder_le_of_rank_lt C hkv1 hrk_kv
    have hbd := (minDepOrder_bounds C hu).2
    have hle_v : (tSubParam C u : ℤ) ≤ tStarParam C v := by
      rw [tSubParam_def, tStarParam_def]; omega
    exact hle_v.trans (Finset.le_sup' (tStarParam C)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hvu, hv_ne⟩))
  · refine Finset.sup'_le _ _ fun v hv ↦ ?_
    obtain ⟨hvu, hv_ne⟩ := Finset.mem_filter.1 hv
    exact tStarParam_subset_le_tSubParam C hv_ne (Finset.mem_powerset.1 hvu)

/-- For `1 ≤ d` and `d ≤ s`, `tDimParam C d` equals the maximum of `tSubParam C u` over nonempty
subsets `u` with `u.card ≤ d`. -/
theorem tDimParam_eq_sup_tSubParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    tDimParam C d =
      (Finset.univ.filter fun u : Finset (Fin s) ↦ u.Nonempty ∧ u.card ≤ d).sup'
        ⟨{⟨0, lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hds)⟩},
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp [hd1]⟩⟩
        (tSubParam C) := by
  rw [tDimParam_eq_nonempty]
  set S := {K : ℕ | ∃ u : Finset (Fin s), u.Nonempty ∧ u.card ≤ d ∧
    ∃ k : ↥u → ℕ, ∑ j, k j = K ∧ (subMatrix C u k).rank < ∑ j, k j}
  obtain ⟨hne, _, hhi⟩ := sInf_tDimParam_bounds C hd1 (hd1.trans hds)
  apply le_antisymm
  · obtain ⟨u, hu, hcard, k, hk, hrk⟩ := Nat.sInf_mem hne
    have hle : minDepOrder C u ≤ sInf S := hk ▸ minDepOrder_le_of_rank_lt C hrk
    have htu : m + 1 - sInf S ≤ tSubParam C u := by rw [tSubParam_def]; omega
    exact htu.trans
      (Finset.le_sup' (tSubParam C) (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu, hcard⟩))
  · refine Finset.sup'_le _ _ fun u hu_mem ↦ ?_
    obtain ⟨_, hu, hcard⟩ := Finset.mem_filter.1 hu_mem
    obtain ⟨k, hsum, hrk⟩ := minDepOrder_mem C hu
    have hle : sInf S ≤ minDepOrder C u := Nat.sInf_le ⟨u, hu, hcard, k, hsum, hrk⟩
    have hbd := (minDepOrder_bounds C hu).2; rw [tSubParam_def]; omega

/-- For `1 ≤ d` and `d ≤ s`, `tDimParam C d` (in `ℤ`) equals the maximum of `tStarParam C u` over
nonempty subsets `u` with `u.card ≤ d`. -/
theorem tDimParam_eq_sup_tStarParam {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    (tDimParam C d : ℤ) =
      (Finset.univ.filter fun u : Finset (Fin s) ↦ u.Nonempty ∧ u.card ≤ d).sup'
        ⟨{⟨0, lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hds)⟩},
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp [hd1]⟩⟩
        (tStarParam C) := by
  rw [tDimParam_eq_sup_tSubParam C hd1 hds]
  have hne : (Finset.univ.filter fun u : Finset (Fin s) ↦ u.Nonempty ∧ u.card ≤ d).Nonempty :=
    ⟨{⟨0, lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hds)⟩},
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.singleton_nonempty _, by simp [hd1]⟩⟩
  apply le_antisymm
  · obtain ⟨u, hu_mem, hu_eq⟩ := Finset.exists_mem_eq_sup' hne (tSubParam C)
    obtain ⟨_, hu, hcard⟩ := Finset.mem_filter.1 hu_mem
    rw [hu_eq, tSubParam_eq_sup_tStarParam C hu]
    refine Finset.sup'_le _ _ fun v hv_mem ↦ ?_
    obtain ⟨hvu, hv_ne⟩ := Finset.mem_filter.1 hv_mem
    exact Finset.le_sup' (tStarParam C) (Finset.mem_filter.2 ⟨Finset.mem_univ v, hv_ne,
      (Finset.card_le_card (Finset.mem_powerset.1 hvu)).trans hcard⟩)
  · refine Finset.sup'_le _ _ fun u hu_mem ↦ ?_
    exact (tStarParam_le_tSubParam C (Finset.mem_filter.1 hu_mem).2.1).trans
      (by exact_mod_cast Finset.le_sup' (tSubParam C) hu_mem)

/-- For `1 ≤ s`, `tParam C` equals the maximum of `tDimParam C d` over `1 ≤ d ≤ s`. -/
theorem tParam_eq_sup_tDimParam {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    tParam C = (Finset.Icc 1 s).sup' (Finset.nonempty_Icc.2 hs) (tDimParam C) := by
  apply le_antisymm
  · rw [tParam_eq_tDimParam_self]
    exact Finset.le_sup' (tDimParam C) (Finset.mem_Icc.2 ⟨hs, le_rfl⟩)
  · refine Finset.sup'_le _ _ fun d hd ↦ ?_
    obtain ⟨hd1, hds⟩ := Finset.mem_Icc.1 hd
    rw [tParam_eq_tDimParam_self, tDimParam_eq_sup_tSubParam C hd1 hds,
      tDimParam_eq_sup_tSubParam C hs le_rfl]
    exact Finset.sup'_le _ _ fun u hu ↦ Finset.le_sup' (tSubParam C)
      (Finset.mem_filter.2 ⟨Finset.mem_univ u, (Finset.mem_filter.1 hu).2.1,
        (Finset.card_le_univ u).trans_eq (Fintype.card_fin s)⟩)

private lemma filter_nonempty_card_le_self (s : ℕ) :
    (Finset.univ.filter fun u : Finset (Fin s) ↦ u.Nonempty ∧ u.card ≤ s) =
      Finset.univ.filter (Finset.Nonempty (α := Fin s)) := by
  ext u; simp [(Finset.card_le_univ u).trans_eq (Fintype.card_fin s)]

/-- For `1 ≤ s`, `tParam C` equals the maximum of `tSubParam C u` over all nonempty `u`. -/
theorem tParam_eq_sup_tSubParam {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    tParam C = (Finset.univ.filter (Finset.Nonempty (α := Fin s))).sup'
      ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, hs⟩, Finset.mem_univ _⟩⟩⟩
      (tSubParam C) := by
  rw [tParam_eq_tDimParam_self, tDimParam_eq_sup_tSubParam C hs le_rfl]
  have h := filter_nonempty_card_le_self s; congr 1

/-- For `1 ≤ s`, `tParam C` (in `ℤ`) equals the maximum of `tStarParam C v` over nonempty `v`. -/
theorem tParam_eq_sup_tStarParam {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    (tParam C : ℤ) = (Finset.univ.filter (Finset.Nonempty (α := Fin s))).sup'
      ⟨Finset.univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, hs⟩, Finset.mem_univ _⟩⟩⟩
      (tStarParam C) := by
  rw [tParam_eq_tDimParam_self, tDimParam_eq_sup_tStarParam C hs le_rfl]
  have h := filter_nonempty_card_le_self s; congr 1

/-- For `1 ≤ s`, `tParam C` equals `tSubParam C Finset.univ`. -/
theorem tParam_eq_tSubParam_univ {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    tParam C = tSubParam C Finset.univ := by
  rw [tParam_eq_sup_tSubParam hs C]
  exact le_antisymm
    (Finset.sup'_le _ _ fun u hu ↦
      tSubParam_mono_subset C (Finset.mem_filter.1 hu).2 (Finset.subset_univ u))
    (Finset.le_sup' (tSubParam C)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨0, hs⟩, Finset.mem_univ _⟩⟩))

/-! ### 4. Reduced `t^*_u` and `t_d` Gain Bounds and Subset Attainment -/

private lemma exists_le_sum_eq_nat {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∀ S ≤ ∑ j : ι, k j, ∃ k' : ι → ℕ, (∀ j, k' j ≤ k j) ∧ ∑ j : ι, k' j = S
  | 0, _ => ⟨0, fun _ ↦ Nat.zero_le _, by simp⟩
  | S + 1, hS => by
    classical
    obtain ⟨k', hk'le, hk'sum⟩ := exists_le_sum_eq_nat k S (by omega)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, k' j₀ < k j₀ := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hall j; omega
    refine ⟨Function.update k' j₀ (k' j₀ + 1), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [Nat.succ_le_of_lt hj₀]
      · simp [hj, hk'le j]
    · rw [← hk'sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ k' (Finset.mem_univ j₀), Function.update_self]
      have her : ∑ j ∈ Finset.univ.erase j₀, Function.update k' j₀ (k' j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, k' j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [her]; omega

private lemma sum_addIndicator {s : ℕ} {u w : Finset (Fin s)} (hw : w ⊆ u) (k : ↥u → ℕ) :
    ∑ j : ↥u, addIndicator w k j = (∑ j : ↥u, k j) + w.card := by
  classical
  have hsplit : ∀ j : ↥u, addIndicator w k j = k j + if j.1 ∈ w then 1 else 0 := fun j ↦ by
    rw [addIndicator_apply]; split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun j : ↥u ↦ j.1 ∈ w).card = w.card :=
    Finset.card_bij (fun (j : ↥u) _ ↦ j.1) (fun j hj ↦ (Finset.mem_filter.1 hj).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hxw ↦ ⟨⟨x, hw hxw⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxw⟩, rfl⟩)
  exact_mod_cast hcard

/-- Reduced `t^*_u` gain bound: for every nonempty coordinate subset `u` and multi-index
`k : ↥u → ℕ`, `gainCoeff 2 (digitalNetPoint C) u k ≤ 2 ^ (tStarParam C u + u.card - 1)`. -/
theorem gainCoeff_digitalNetPoint_le_two_zpow_tStarParam {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (k : ↥u → ℕ) :
    gainCoeff 2 (digitalNetPoint C) u k ≤ (2 : ℝ) ^ (tStarParam C u + (u.card : ℤ) - 1) := by
  have h1_le : (subMatrix C u (fun _ ↦ 1)).rank ≤ u.card := by
    simpa using rank_subMatrix_le_sum C u (fun _ ↦ 1)
  have hsum_succ : ∑ j : ↥u, (k j + 1) = u.card + ∑ j : ↥u, k j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_one, add_comm]
  rcases h1_le.lt_or_eq with hrk_lt | hrank1
  · have hmin := minPosDepOrder_eq_card_of_rank_lt C hu hrk_lt
    have hexp : ((m - (subMatrix C u k).rank : ℕ) : ℤ) ≤ tStarParam C u + (u.card : ℤ) - 1 := by
      rw [tStarParam_def, hmin]; omega
    exact (gainCoeff_digitalNetPoint_le_two_pow_sub_rank C u k).trans
      ((zpow_natCast (2 : ℝ) _).symm.trans_le (zpow_le_zpow_right₀ (by norm_num) hexp))
  · obtain ⟨hmin_lo, _⟩ := minPosDepOrder_bounds_of_rank_eq C hu hrank1
    have hsucc_le : (subMatrix C u (fun j ↦ k j + 1)).rank ≤ u.card + ∑ j : ↥u, k j :=
      hsum_succ ▸ rank_subMatrix_le_sum C u (fun j ↦ k j + 1)
    rcases hsucc_le.eq_or_lt with hsucc_eq | hsucc_lt
    · rw [gainCoeff_digitalNetPoint_eq_zero_of_rank_succ C hu hsucc_eq]; positivity
    · rcases (rank_subMatrix_le_sum C u k).eq_or_lt with hrk_eq | hrk_lt
      · have hmin_le : minPosDepOrder C u ≤ u.card + ∑ j : ↥u, k j :=
          hsum_succ ▸ minPosDepOrder_le_of_rank_lt C (fun _ ↦ by omega) (hsum_succ.symm ▸ hsucc_lt)
        have hkm : ∑ j : ↥u, k j ≤ m := hrk_eq ▸ rank_subMatrix_le_m C u k
        have hexp : ((m - (subMatrix C u k).rank : ℕ) : ℤ) ≤ tStarParam C u + (u.card : ℤ) - 1 := by
          rw [hrk_eq, tStarParam_def]; omega
        exact (gainCoeff_digitalNetPoint_le_two_pow_sub_rank C u k).trans
          ((zpow_natCast (2 : ℝ) _).symm.trans_le (zpow_le_zpow_right₀ (by norm_num) hexp))
      · obtain ⟨j₁, hj₁⟩ : ∃ j : ↥u, k j ≠ 0 := by
          by_contra hall; push Not at hall
          have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ hall j; omega
        let v := subFinset u (fun j ↦ k j = 0)
        have hvu : v ⊆ u := subFinset_subset u _
        have hj₁_not : j₁.1 ∉ v := mt (mem_subFinset_iff (fun j ↦ k j = 0) j₁).1 hj₁
        have hv_lt : v.card < u.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
          ⟨hvu, fun heq ↦ hj₁_not (heq.symm ▸ j₁.2)⟩)
        have hk₁_pos : ∀ j : ↥u, 1 ≤ addIndicator v k j := fun j ↦ by
          rw [addIndicator_apply]
          by_cases hj : j.1 ∈ v
          · simp [hj]
          · have hne := mt (mem_subFinset_iff (fun j ↦ k j = 0) j).2 hj; simp [hj]; omega
        have hsum_k₁ := sum_addIndicator hvu k
        have hrk_k₁_le := rank_subMatrix_addIndicator_le C hvu k
        have hmin_le_k₁ : minPosDepOrder C u ≤ ∑ j : ↥u, addIndicator v k j :=
          minPosDepOrder_le_of_rank_lt C hk₁_pos (by omega)
        have hsum_sub : ∑ j : ↥u, (addIndicator v k j - 1) =
            (∑ j : ↥u, addIndicator v k j) - u.card := by
          have h1 : (∑ j : ↥u, addIndicator v k j) = ∑ j : ↥u, ((addIndicator v k j - 1) + 1) :=
            Finset.sum_congr rfl fun j _ ↦ by have := hk₁_pos j; omega
          rw [h1, Finset.sum_add_distrib]; simp
        obtain ⟨d', hd'le, hd'sum⟩ := exists_le_sum_eq_nat (fun j : ↥u ↦ addIndicator v k j - 1)
          (minPosDepOrder C u - 1 - u.card) (by omega)
        let k' : ↥u → ℕ := fun j ↦ d' j + 1
        have hk'_le : ∀ j : ↥u, k' j ≤ addIndicator v k j := fun j ↦ by
          have := hd'le j; have := hk₁_pos j; change d' j + 1 ≤ _; omega
        have hk'_sum : ∑ j : ↥u, k' j = minPosDepOrder C u - 1 := by
          change ∑ j : ↥u, (d' j + 1) = _
          rw [Finset.sum_add_distrib, hd'sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            smul_eq_mul, mul_one]; omega
        have hrk_k' : (subMatrix C u k').rank = minPosDepOrder C u - 1 :=
          hk'_sum ▸ rank_subMatrix_eq_sum_of_lt_minPosDepOrder C (fun _ ↦ by dsimp [k']; omega)
            (by omega)
        have hmono := rank_subMatrix_mono C u hk'_le
        have hrk_k_le_m := rank_subMatrix_le_m C u k
        have hexp : ((m - (subMatrix C u k).rank : ℕ) : ℤ) ≤ tStarParam C u + (u.card : ℤ) - 1 := by
          rw [hrk_k'] at hmono; rw [tStarParam_def]; omega
        exact (gainCoeff_digitalNetPoint_le_two_pow_sub_rank C u k).trans
          ((zpow_natCast (2 : ℝ) _).symm.trans_le (zpow_le_zpow_right₀ (by norm_num) hexp))

/-- Dimension-`d` projected gain bound: for `1 ≤ d` and `d ≤ s`, the supremum of
`gainCoeff 2 (digitalNetPoint C) u k` over nonempty `u` of size at most `d` is bounded by the
corresponding supremum of `2 ^ (tStarParam C u + u.card - 1)`, which is at most
`2 ^ (tDimParam C d + d - 1)`. -/
theorem sup_gainCoeff_card_le_two_pow_tDimParam {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ s) :
    (⨆ (u : {u : Finset (Fin s) // u.Nonempty ∧ u.card ≤ d}) (k : ↥u.1 → ℕ),
        gainCoeff 2 (digitalNetPoint C) u.1 k) ≤
      (⨆ (u : {u : Finset (Fin s) // u.Nonempty ∧ u.card ≤ d}),
        (2 : ℝ) ^ (tStarParam C u.1 + (u.1.card : ℤ) - 1)) ∧
    (⨆ (u : {u : Finset (Fin s) // u.Nonempty ∧ u.card ≤ d}),
        (2 : ℝ) ^ (tStarParam C u.1 + (u.1.card : ℤ) - 1)) ≤
      (2 : ℝ) ^ (tDimParam C d + d - 1) := by
  have hne : Nonempty {u : Finset (Fin s) // u.Nonempty ∧ u.card ≤ d} :=
    ⟨⟨{⟨0, lt_of_lt_of_le Nat.zero_lt_one (hd1.trans hds)⟩},
      Finset.singleton_nonempty _, by simp [hd1]⟩⟩
  refine ⟨ciSup_mono (Set.toFinite _).bddAbove fun u ↦ ciSup_le fun k ↦
    gainCoeff_digitalNetPoint_le_two_zpow_tStarParam C u.2.1 k, ciSup_le fun u ↦ ?_⟩
  have ht_le : tStarParam C u.1 ≤ (tDimParam C d : ℤ) := by
    rw [tDimParam_eq_sup_tStarParam C hd1 hds]
    exact Finset.le_sup' (tStarParam C)
      (Finset.mem_filter.2 ⟨Finset.mem_univ u.1, u.2.1, u.2.2⟩)
  have hexp : tStarParam C u.1 + (u.1.card : ℤ) - 1 ≤ ((tDimParam C d + d - 1 : ℕ) : ℤ) := by
    have := u.2.2; omega
  exact (zpow_le_zpow_right₀ (by norm_num) hexp).trans_eq (zpow_natCast (2 : ℝ) _)

/-- Monotonicity of `tStarParam C v + v.card` under inclusion of nonempty subsets `v ⊆ u`. -/
theorem tStarParam_subset_add_card_le {m s : ℕ} (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    {v u : Finset (Fin s)} (hv : v.Nonempty) (hvu : v ⊆ u) :
    tStarParam C v + (v.card : ℤ) ≤ tStarParam C u + (u.card : ℤ) := by
  classical
  obtain ⟨k, hk1, hsum, hrk⟩ := minPosDepOrder_mem C hv
  have hk'1 : ∀ j : ↥u, 1 ≤ addIndicator (u \ v) (extendZero hvu k) j := fun j ↦ by
    rw [addIndicator_apply]
    by_cases hj : j.1 ∈ v
    · have hnot : j.1 ∉ u \ v := fun hm ↦ (Finset.mem_sdiff.1 hm).2 hj
      simp [hj, hnot, extendZero, hk1 ⟨j.1, hj⟩]
    · simp [hj, Finset.mem_sdiff.2 ⟨j.2, hj⟩, extendZero]
  have hsum_k' : ∑ j : ↥u, addIndicator (u \ v) (extendZero hvu k) j =
      minPosDepOrder C v + (u \ v).card := by
    rw [sum_addIndicator Finset.sdiff_subset, sum_extendZero hvu k, hsum]
  have hle := rank_subMatrix_addIndicator_le C (u := u) (w := u \ v) Finset.sdiff_subset
    (extendZero hvu k)
  have hext := rank_subMatrix_extendZero C hvu k
  have hmin_le : minPosDepOrder C u ≤ minPosDepOrder C v + (u \ v).card :=
    hsum_k' ▸ minPosDepOrder_le_of_rank_lt C hk'1 (by omega)
  have hsdiff : (u \ v).card = u.card - v.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hvu]
  have hcard_le : v.card ≤ u.card := Finset.card_le_card hvu
  rw [tStarParam_def, tStarParam_def]; omega

private lemma zmod2_eq_zero_or_one' (z : ZMod 2) : z = 0 ∨ z = 1 := by
  rcases z with ⟨val, hlt⟩
  change val < 2 at hlt
  rcases (by omega : val = 0 ∨ val = 1) with rfl | rfl
  · left; rfl
  · right; rfl

private lemma rank_lt_card_iff_exists_row_comb {ι : Type*} [Fintype ι] {m : ℕ}
    (A : Matrix ι (Fin m) (ZMod 2)) :
    A.rank < Fintype.card ι ↔ ∃ a : ι → ZMod 2, a ≠ 0 ∧ ∑ i : ι, a i • (fun ℓ ↦ A i ℓ) = 0 := by
  let L := Aᵀ.mulVecLin
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [Module.finrank_pi (ZMod 2)] at hrn
  have htr : Module.finrank (ZMod 2) (LinearMap.range L) = A.rank := Matrix.rank_transpose A
  constructor
  · intro hrk
    have hker_ne : LinearMap.ker L ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hrn; omega
    obtain ⟨a, ha_ker, ha_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    refine ⟨a, ha_ne, funext fun ℓ ↦ ?_⟩
    rw [Finset.sum_apply, Pi.zero_apply]
    have h0 : (Aᵀ *ᵥ a) ℓ = 0 := congr_fun ha_ker ℓ
    change (∑ i : ι, A i ℓ * a i) = 0 at h0; rw [← h0]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  · rintro ⟨a, ha_ne, hsum⟩
    have ha_ker : a ∈ LinearMap.ker L := LinearMap.mem_ker.2 <| funext fun ℓ ↦ by
      have h0 := congr_fun hsum ℓ; rw [Finset.sum_apply, Pi.zero_apply] at h0
      change ∑ i : ι, A i ℓ * a i = 0; rw [← h0]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    let g : ZMod 2 →ₗ[ZMod 2] LinearMap.ker L :=
      LinearMap.toSpanSingleton (ZMod 2) (LinearMap.ker L) ⟨a, ha_ker⟩
    have hginj : Function.Injective g := fun c₁ c₂ h ↦ by
      rcases zmod2_eq_zero_or_one' c₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one' c₂ with rfl | rfl
      · rfl
      · exfalso; apply ha_ne
        simpa [g, LinearMap.toSpanSingleton_apply] using (congrArg Subtype.val h).symm
      · exfalso; apply ha_ne
        simpa [g, LinearMap.toSpanSingleton_apply] using congrArg Subtype.val h
      · rfl
    have hpos : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      have hle := LinearMap.finrank_le_finrank_of_injective hginj
      rwa [Module.finrank_self] at hle
    omega

private lemma minPosDepOrder_k_eq_one_of_last_zero {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)}
    {kStar : ↥u → ℕ} (hkStar1 : ∀ j, 1 ≤ kStar j) (hsumStar : ∑ j, kStar j = minPosDepOrder C u)
    {a : (Σ j : ↥u, Fin (kStar j)) → ZMod 2} (ha_ne : a ≠ 0)
    (ha_comb : ∑ i, a i • genRow C i.1.1 i.2.1 = 0) (j₀ : ↥u)
    (ha0 : a ⟨j₀, ⟨kStar j₀ - 1, by have := hkStar1 j₀; omega⟩⟩ = 0) :
    kStar j₀ = 1 := by
  classical
  by_contra hk_ne1
  have hk2 : 2 ≤ kStar j₀ := by have := hkStar1 j₀; omega
  let k' : ↥u → ℕ := Function.update kStar j₀ (kStar j₀ - 1)
  have hk'1 : ∀ j : ↥u, 1 ≤ k' j := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp only [k', Function.update_self]; omega
    · simp [k', hj, hkStar1 j]
  have hk'_le : ∀ j : ↥u, k' j ≤ kStar j := fun j ↦ by
    by_cases hj : j = j₀
    · subst hj; simp only [k', Function.update_self]; omega
    · simp [k', hj]
  have hk'_sum : ∑ j : ↥u, k' j = minPosDepOrder C u - 1 := by
    rw [← hsumStar, ← Finset.add_sum_erase _ k' (Finset.mem_univ j₀),
      ← Finset.add_sum_erase _ kStar (Finset.mem_univ j₀)]
    have hself : k' j₀ = kStar j₀ - 1 := Function.update_self j₀ _ kStar
    have her : ∑ j ∈ Finset.univ.erase j₀, k' j = ∑ j ∈ Finset.univ.erase j₀, kStar j :=
      Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
    rw [hself, her]; omega
  let a' : (Σ j : ↥u, Fin (k' j)) → ZMod 2 :=
    fun jr ↦ a ⟨jr.1, ⟨jr.2.1, lt_of_lt_of_le jr.2.2 (hk'_le jr.1)⟩⟩
  have ha'_ne : a' ≠ 0 := fun ha'0 ↦ ha_ne <| funext fun ⟨j, r⟩ ↦ by
    by_cases hj : j = j₀
    · subst hj
      by_cases hr_lt : r.1 < kStar j - 1
      · exact congr_fun ha'0 ⟨j, ⟨r.1, by simp only [k', Function.update_self]; exact hr_lt⟩⟩
      · have hr_eq : r = ⟨kStar j - 1, by omega⟩ := Fin.ext (by dsimp; have := r.2; omega)
        rw [hr_eq]; exact ha0
    · exact congr_fun ha'0 ⟨j, ⟨r.1, by simp only [k', Function.update_of_ne hj]; exact r.2⟩⟩
  have ha'_comb : ∑ jr : Σ j : ↥u, Fin (k' j), a' jr • (fun ℓ ↦ subMatrix C u k' jr ℓ) = 0 := by
    have hrow : ∀ jr : Σ j : ↥u, Fin (k' j),
        (fun ℓ ↦ subMatrix C u k' jr ℓ) = genRow C jr.1.1 jr.2.1 :=
      fun _ ↦ funext fun _ ↦ by simp [subMatrix_def]
    simp_rw [hrow]; rw [Fintype.sum_sigma]; rw [Fintype.sum_sigma] at ha_comb
    rw [← ha_comb]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      have hk_eq : kStar j = k' j + 1 := by simp only [k', Function.update_self]; omega
      let eFin : Fin (k' j + 1) ≃ Fin (kStar j) := finCongr hk_eq.symm
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      have hlast : eFin (Fin.last (k' j)) = ⟨kStar j - 1, by omega⟩ := by
        ext; simp [eFin, k', Function.update_self]
      rw [hlast, ha0, zero_smul, add_zero]
      exact Finset.sum_congr rfl fun r _ ↦ rfl
    · have hk_eq : kStar j = k' j := by simp [k', Function.update_of_ne hj]
      rw [← Equiv.sum_comp (finCongr hk_eq.symm)]
      exact Finset.sum_congr rfl fun r _ ↦ rfl
  have hrk_lt' := (rank_lt_card_iff_exists_row_comb (subMatrix C u k')).2 ⟨a', ha'_ne, ha'_comb⟩
  rw [show Fintype.card (Σ j : ↥u, Fin (k' j)) = ∑ j, k' j by simp [Fintype.card_sigma]] at hrk_lt'
  have := minPosDepOrder_le_of_rank_lt C hk'1 hrk_lt'
  omega

/-- Attainment of the reduced upper bound: whenever `u` is nonempty and
`subMatrix C u (fun _ ↦ 1)` has full row rank `u.card`, there exist a nonempty subset `v ⊆ u` and
`k : ↥v → ℕ` such that `gainCoeff 2 (digitalNetPoint C) v k = 2 ^ (tStarParam C u + u.card - 1)`. -/
theorem exists_subset_gainCoeff_eq_two_zpow_tStarParam {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (hrank : (subMatrix C u (fun _ ↦ 1)).rank = u.card) :
    ∃ v ⊆ u, v.Nonempty ∧ ∃ k : ↥v → ℕ,
      gainCoeff 2 (digitalNetPoint C) v k = (2 : ℝ) ^ (tStarParam C u + (u.card : ℤ) - 1) := by
  obtain ⟨hmin_lo, hmin_hi⟩ := minPosDepOrder_bounds_of_rank_eq C hu hrank
  obtain ⟨kStar, hkStar1, hsumStar, hrkStar⟩ := minPosDepOrder_mem C hu
  have hcs : Fintype.card (Σ j : ↥u, Fin (kStar j)) = ∑ j, kStar j := by simp [Fintype.card_sigma]
  obtain ⟨a, ha_ne, ha_comb⟩ :=
    (rank_lt_card_iff_exists_row_comb (subMatrix C u kStar)).1 (hcs ▸ hrkStar)
  have hrow : ∀ jr : Σ j : ↥u, Fin (kStar j),
      (fun ℓ ↦ subMatrix C u kStar jr ℓ) = genRow C jr.1.1 jr.2.1 :=
    fun _ ↦ funext fun _ ↦ by simp [subMatrix_def]
  simp_rw [hrow] at ha_comb
  let lastIdx : ∀ j : ↥u, Fin (kStar j) := fun j ↦ ⟨kStar j - 1, by have := hkStar1 j; omega⟩
  let P : ↥u → Prop := fun j ↦ a ⟨j, lastIdx j⟩ = 1
  let v := subFinset u P
  have hvu : v ⊆ u := subFinset_subset u P
  have hk1_out : ∀ j : ↥u, j.1 ∉ v → kStar j = 1 := fun j hj ↦
    minPosDepOrder_k_eq_one_of_last_zero C hkStar1 hsumStar ha_ne ha_comb j
      ((zmod2_eq_zero_or_one' _).resolve_right (mt (mem_subFinset_iff P j).2 hj))
  have ha0_out : ∀ (j : ↥u) (r : Fin (kStar j)), j.1 ∉ v → a ⟨j, r⟩ = 0 := fun j r hj ↦ by
    have hk1 := hk1_out j hj
    have hr_eq : r = lastIdx j := Fin.ext (by dsimp [lastIdx]; have := r.2; omega)
    exact hr_eq ▸ (zmod2_eq_zero_or_one' _).resolve_right (mt (mem_subFinset_iff P j).2 hj)
  have hv_ne : v.Nonempty := by
    by_contra hv_emp; rw [Finset.not_nonempty_iff_eq_empty] at hv_emp
    exact ha_ne (funext fun ⟨j, r⟩ ↦ ha0_out j r (by simp [hv_emp]))
  let k₀ : ↥v → ℕ := fun j ↦ kStar ⟨j.1, hvu j.2⟩ - 1
  have hspan : (∑ j : ↥v, genRow C j.1 (k₀ j)) ∈
      Submodule.span (ZMod 2) (Set.range (subMatrix C v k₀)) := by
    rw [Fintype.sum_sigma] at ha_comb
    have hrest := sum_subFinset u P (fun j ↦ ∑ r : Fin (kStar j), a ⟨j, r⟩ • genRow C j.1 r.1)
      (fun j hj ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [ha0_out j r (mt (mem_subFinset_iff P j).1 hj), zero_smul])
    rw [← hrest] at ha_comb
    have hinner : ∀ j : ↥v,
        (∑ r : Fin (kStar ⟨j.1, hvu j.2⟩), a ⟨⟨j.1, hvu j.2⟩, r⟩ • genRow C j.1 r.1) =
        (∑ r : Fin (k₀ j),
          a ⟨⟨j.1, hvu j.2⟩, ⟨r.1, by have := r.2; dsimp [k₀] at this; omega⟩⟩ •
            subMatrix C v k₀ ⟨j, r⟩) + genRow C j.1 (k₀ j) := fun j ↦ by
      have hk_eq : kStar ⟨j.1, hvu j.2⟩ = k₀ j + 1 := by
        have := hkStar1 ⟨j.1, hvu j.2⟩; dsimp [k₀]; omega
      let eFin : Fin (k₀ j + 1) ≃ Fin (kStar ⟨j.1, hvu j.2⟩) := finCongr hk_eq.symm
      rw [← Equiv.sum_comp eFin, Fin.sum_univ_castSucc]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun r _ ↦ ?_) ?_
      · exact congrArg (a _ • ·) (funext fun _ ↦ by simp [eFin, subMatrix_def])
      · have hlast : eFin (Fin.last (k₀ j)) = lastIdx ⟨j.1, hvu j.2⟩ := by
          ext; simp [eFin, lastIdx, k₀]
        rw [hlast, (mem_subFinset_iff P ⟨j.1, hvu j.2⟩).1 j.2, one_smul]
    simp_rw [hinner, Finset.sum_add_distrib] at ha_comb
    set S₁ := ∑ j : ↥v, ∑ r : Fin (k₀ j),
      a ⟨⟨j.1, hvu j.2⟩, ⟨r.1, by have := r.2; dsimp [k₀] at this; omega⟩⟩ • subMatrix C v k₀ ⟨j, r⟩
    have heq_sum : (∑ j : ↥v, genRow C j.1 (k₀ j)) = S₁ := funext fun ℓ ↦ by
      have h0 := congr_fun ha_comb ℓ; simp only [Pi.add_apply, Pi.zero_apply] at h0
      calc (∑ j : ↥v, genRow C j.1 (k₀ j)) ℓ
          = 0 + (∑ j : ↥v, genRow C j.1 (k₀ j)) ℓ := (zero_add _).symm
        _ = (S₁ ℓ + S₁ ℓ) + (∑ j : ↥v, genRow C j.1 (k₀ j)) ℓ := by rw [CharTwo.add_self_eq_zero]
        _ = S₁ ℓ := by rw [add_assoc, h0, add_zero]
    rw [heq_sum]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun r _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, r⟩, rfl⟩)
  have hsum_k₀ : ∑ j : ↥v, k₀ j = minPosDepOrder C u - u.card := by
    have hrest := sum_subFinset u P (fun j ↦ kStar j - 1)
      (fun j hj ↦ by rw [hk1_out j (mt (mem_subFinset_iff P j).1 hj)]; rfl)
    change ∑ j : ↥v, k₀ j = ∑ j : ↥u, (kStar j - 1) at hrest
    have h1 : (∑ j : ↥u, kStar j) = ∑ j : ↥u, ((kStar j - 1) + 1) :=
      Finset.sum_congr rfl fun j _ ↦ by have := hkStar1 j; omega
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one] at hsumStar
    omega
  have hrk_k₀ : (subMatrix C v k₀).rank = minPosDepOrder C u - u.card := by
    let kExt : ↥u → ℕ := extendZero hvu k₀
    let w := subFinset u (fun j ↦ kExt j = 0)
    have hwu : w ⊆ u := subFinset_subset u _
    have hkT_pos : ∀ j : ↥u, 1 ≤ addIndicator w kExt j := fun j ↦ by
      rw [addIndicator_apply]
      by_cases hj : j.1 ∈ w
      · simp [hj]
      · have hne := mt (mem_subFinset_iff (fun j ↦ kExt j = 0) j).2 hj; simp [hj]; omega
    have hkT_le : ∀ j : ↥u, addIndicator w kExt j ≤ kStar j := fun j ↦ by
      rw [addIndicator_apply]
      by_cases hjw : j.1 ∈ w
      · rw [ite_eq_left hjw, (mem_subFinset_iff (fun j ↦ kExt j = 0) j).1 hjw]; exact hkStar1 j
      · rw [ite_eq_right hjw]; dsimp only [kExt, extendZero, k₀]
        split_ifs with hjv
        · have heq : (⟨j.1, hvu hjv⟩ : ↥u) = j := rfl; rw [heq]; omega
        · omega
    obtain ⟨j₁, hj₁⟩ : ∃ j : ↥v, 1 ≤ k₀ j := by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero fun j (_ : j ∈ Finset.univ) ↦ (by have := hall j; omega : k₀ j = 0)
      omega
    have hj₁_lt : addIndicator w kExt ⟨j₁.1, hvu j₁.2⟩ < kStar ⟨j₁.1, hvu j₁.2⟩ := by
      have hk1_j₁ := hkStar1 ⟨j₁.1, hvu j₁.2⟩
      have hpos : 1 ≤ kExt ⟨j₁.1, hvu j₁.2⟩ := by simp [kExt, extendZero, j₁.2, hj₁]
      have hnot_w : j₁.1 ∉ w := fun hm ↦ by
        have := (mem_subFinset_iff (fun j ↦ kExt j = 0) ⟨j₁.1, hvu j₁.2⟩).1 hm; omega
      rw [addIndicator_apply, ite_eq_right hnot_w]
      simp only [kExt, extendZero, j₁.2, ↓reduceDIte, k₀]; omega
    have hkT_sum_lt : ∑ j : ↥u, addIndicator w kExt j < minPosDepOrder C u :=
      hsumStar ▸ Finset.sum_lt_sum (fun j _ ↦ hkT_le j)
        ⟨⟨j₁.1, hvu j₁.2⟩, Finset.mem_univ _, hj₁_lt⟩
    have hrk_T := rank_subMatrix_eq_sum_of_lt_minPosDepOrder C hkT_pos hkT_sum_lt
    have hsum_T : ∑ j : ↥u, addIndicator w kExt j = (∑ j : ↥v, k₀ j) + w.card := by
      rw [sum_addIndicator hwu, sum_extendZero hvu k₀]
    have hinc := rank_subMatrix_addIndicator_le C hwu kExt
    have hext := rank_subMatrix_extendZero C hvu k₀
    have hle_sum := rank_subMatrix_le_sum C v k₀
    dsimp only [kExt] at hrk_T hsum_T hinc
    omega
  refine ⟨v, hvu, hv_ne, k₀, ?_⟩
  rw [(gainCoeff_digitalNetPoint_eq_two_pow_iff C v k₀).2 hspan, hrk_k₀, ← zpow_natCast]
  congr 1; have : 0 < u.card := hu.card_pos; rw [tStarParam_def]; omega

/-- Reduced `t^*_u` bound and subset attainment: whenever `u` is nonempty and
`subMatrix C u (fun _ ↦ 1)` has full row rank `u.card`, `⨆ k, gainCoeff 2 (digitalNetPoint C) u k`
is at most `2 ^ (tStarParam C u + u.card - 1)` and the supremum over nonempty subsets `v ⊆ u` and
`k : ↥v → ℕ` equals `2 ^ (tStarParam C u + u.card - 1)`. -/
theorem sup_gainCoeff_le_and_subset_eq_two_zpow_tStarParam {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} (hu : u.Nonempty)
    (hrank : (subMatrix C u (fun _ ↦ 1)).rank = u.card) :
    (⨆ k : ↥u → ℕ, gainCoeff 2 (digitalNetPoint C) u k) ≤
        (2 : ℝ) ^ (tStarParam C u + (u.card : ℤ) - 1) ∧
      (⨆ (v : {v : Finset (Fin s) // v.Nonempty ∧ v ⊆ u}) (k : ↥v.1 → ℕ),
        gainCoeff 2 (digitalNetPoint C) v.1 k) =
        (2 : ℝ) ^ (tStarParam C u + (u.card : ℤ) - 1) := by
  refine ⟨ciSup_le fun k ↦ gainCoeff_digitalNetPoint_le_two_zpow_tStarParam C hu k, ?_⟩
  have hne : Nonempty {v : Finset (Fin s) // v.Nonempty ∧ v ⊆ u} :=
    ⟨⟨u, hu, Finset.Subset.refl u⟩⟩
  apply le_antisymm
  · refine ciSup_le fun v ↦ ciSup_le fun k ↦ ?_
    have h := tStarParam_subset_add_card_le C v.2.1 v.2.2
    exact (gainCoeff_digitalNetPoint_le_two_zpow_tStarParam C v.2.1 k).trans
      (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · obtain ⟨v, hvu, hv_ne, k₀, hk₀⟩ := exists_subset_gainCoeff_eq_two_zpow_tStarParam C hu hrank
    obtain ⟨hbdd_in, _⟩ := bddAbove_gainCoeff_of_two_le (by norm_num : 2 ≤ 2) (digitalNetPoint C)
    have hbdd_out : BddAbove (Set.range fun w : {w : Finset (Fin s) // w.Nonempty ∧ w ⊆ u} ↦
        ⨆ k : ↥w.1 → ℕ, gainCoeff 2 (digitalNetPoint C) w.1 k) := (Set.toFinite _).bddAbove
    exact hk₀ ▸ (le_ciSup (hbdd_in ⟨v, hv_ne⟩) k₀).trans (le_ciSup hbdd_out ⟨v, hv_ne, hvu⟩)

/-! ### 5. Exact Formula for the Maximal Gain Coefficient `Γ` -/

/-- If `subMatrix C Finset.univ (fun _ ↦ 1)` has full row rank `s`, then
`(subMatrix C u (fun _ ↦ 1)).rank = u.card` for every `u : Finset (Fin s)`. -/
theorem rank_subMatrix_one_eq_card_of_univ {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (hrank : (subMatrix C Finset.univ (fun _ ↦ 1)).rank = s) (u : Finset (Fin s)) :
    (subMatrix C u (fun _ ↦ 1)).rank = u.card := by
  classical
  let kExt : ↥(Finset.univ : Finset (Fin s)) → ℕ := extendZero (Finset.subset_univ u) (fun _ ↦ 1)
  have h1_eq : (fun _ : ↥(Finset.univ : Finset (Fin s)) ↦ 1) =
      addIndicator (Finset.univ \ u) kExt := funext fun j ↦ by
    rw [addIndicator_apply]
    by_cases hju : j.1 ∈ u
    · have hnot : j.1 ∉ Finset.univ \ u := fun hm ↦ (Finset.mem_sdiff.1 hm).2 hju
      simp [hju, hnot, kExt, extendZero]
    · simp [hju, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hju⟩, kExt, extendZero]
  have hinc := rank_subMatrix_addIndicator_le C (u := Finset.univ) (w := Finset.univ \ u)
    Finset.sdiff_subset kExt
  rw [← h1_eq, hrank, rank_subMatrix_extendZero C (Finset.subset_univ u) (fun _ ↦ 1),
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin] at hinc
  have hle : (subMatrix C u (fun _ ↦ 1)).rank ≤ u.card := by
    simpa using rank_subMatrix_le_sum C u (fun _ ↦ 1)
  have hcard_le : u.card ≤ s := (Finset.card_le_univ u).trans_eq (Fintype.card_fin s)
  omega

/-- If some coordinate subset `u` has `(subMatrix C u (fun _ ↦ 1)).rank < u.card` (`1 ≤ s`), then
`maxGainCoeff 2 (digitalNetPoint C) = 2 ^ m`. -/
theorem maxGainCoeff_digitalNetPoint_of_exists_rank_lt {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (hex : ∃ u : Finset (Fin s), (subMatrix C u (fun _ ↦ 1)).rank < u.card) :
    maxGainCoeff 2 (digitalNetPoint C) = (2 : ℝ) ^ m := by
  apply le_antisymm
  · obtain ⟨r, hrm, hmax⟩ := exists_maxGainCoeff_digitalNetPoint_eq_two_pow hs C
    exact hmax ▸ pow_le_pow_right₀ (by norm_num) hrm
  · obtain ⟨u, hrk⟩ := hex
    have hcs : Fintype.card (Σ _ : ↥u, Fin 1) = u.card := by simp [Fintype.card_sigma]
    obtain ⟨a, ha_ne, ha_comb⟩ :=
      (rank_lt_card_iff_exists_row_comb (subMatrix C u (fun _ ↦ 1))).1 (hcs ▸ hrk)
    let P : ↥u → Prop := fun j ↦ a ⟨j, 0⟩ = 1
    let v := subFinset u P
    have hv_ne : v.Nonempty := by
      obtain ⟨⟨j₀, r₀⟩, hj₀⟩ := Function.ne_iff.1 ha_ne
      rw [Subsingleton.elim r₀ 0] at hj₀
      exact ⟨j₀.1, (mem_subFinset_iff P j₀).2 ((zmod2_eq_zero_or_one' _).resolve_left hj₀)⟩
    have hsum0 : (∑ j : ↥v, genRow C j.1 0) = 0 := by
      have hrow : ∀ jr : Σ _ : ↥u, Fin 1,
          (fun ℓ ↦ subMatrix C u (fun _ ↦ 1) jr ℓ) = genRow C jr.1.1 0 :=
        fun ⟨_, r⟩ ↦ by rw [Subsingleton.elim r 0]; funext ℓ; simp [subMatrix_def]
      simp_rw [hrow] at ha_comb; rw [Fintype.sum_sigma] at ha_comb
      simp only [Fin.sum_univ_one] at ha_comb
      have hrest := sum_subFinset u P (fun j ↦ a ⟨j, 0⟩ • genRow C j.1 0)
        (fun j hj ↦ by rw [(zmod2_eq_zero_or_one' _).resolve_right hj, zero_smul])
      rw [ha_comb] at hrest; rw [← hrest]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [(mem_subFinset_iff P ⟨j.1, subFinset_subset u P j.2⟩).1 j.2, one_smul]
    have hrk0 : (subMatrix C v (fun _ ↦ 0)).rank = 0 :=
      Nat.eq_zero_of_le_zero ((rank_subMatrix_le_sum C v (fun _ ↦ 0)).trans_eq
        Finset.sum_const_zero)
    have hgain : gainCoeff 2 (digitalNetPoint C) v (fun _ ↦ 0) = (2 : ℝ) ^ m := by
      simpa [hrk0] using (gainCoeff_digitalNetPoint_eq_two_pow_iff C v (fun _ ↦ 0)).2
        (hsum0 ▸ Submodule.zero_mem _)
    exact hgain ▸ gainCoeff_le_maxGainCoeff_of_two_le (by norm_num) (digitalNetPoint C) hv_ne _

/-- If `(subMatrix C u (fun _ ↦ 1)).rank = u.card` holds for all `u : Finset (Fin s)` (`1 ≤ s`),
then `maxGainCoeff 2 (digitalNetPoint C) = 2 ^ (tStarParam C Finset.univ + s - 1)`. -/
theorem maxGainCoeff_digitalNetPoint_of_forall_rank_eq {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2))
    (hall : ∀ u : Finset (Fin s), (subMatrix C u (fun _ ↦ 1)).rank = u.card) :
    maxGainCoeff 2 (digitalNetPoint C) =
      (2 : ℝ) ^ (tStarParam C Finset.univ + (s : ℤ) - 1) := by
  have huniv : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, Finset.mem_univ _⟩
  have hthm := (sup_gainCoeff_le_and_subset_eq_two_zpow_tStarParam C huniv (hall Finset.univ)).2
  rw [Finset.card_univ, Fintype.card_fin] at hthm
  let e : {v : Finset (Fin s) // v.Nonempty} ≃
      {v : Finset (Fin s) // v.Nonempty ∧ v ⊆ Finset.univ} :=
    ⟨fun v ↦ ⟨v.1, v.2, Finset.subset_univ v.1⟩, fun v ↦ ⟨v.1, v.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [maxGainCoeff_def, ← hthm]
  exact e.iSup_comp (g := fun v : {v : Finset (Fin s) // v.Nonempty ∧ v ⊆ Finset.univ} ↦
    ⨆ k : ↥v.1 → ℕ, gainCoeff 2 (digitalNetPoint C) v.1 k)

/-- Exact evaluation of `maxGainCoeff 2 (digitalNetPoint C)` for any base-`2` digital net in
dimension `1 ≤ s`: `2 ^ m` if `C_{u, 1_u}` is rank-deficient for some `u`, and
`2 ^ (tStarParam C Finset.univ + s - 1)` otherwise. -/
theorem maxGainCoeff_digitalNetPoint_eq_ite {m s : ℕ} (hs : 1 ≤ s)
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) :
    maxGainCoeff 2 (digitalNetPoint C) =
      if (∃ u : Finset (Fin s), (subMatrix C u (fun _ ↦ 1)).rank < u.card) then
        (2 : ℝ) ^ m
      else
        (2 : ℝ) ^ (tStarParam C Finset.univ + (s : ℤ) - 1) := by
  by_cases hex : ∃ u : Finset (Fin s), (subMatrix C u (fun _ ↦ 1)).rank < u.card
  · rw [ite_eq_left hex]; exact maxGainCoeff_digitalNetPoint_of_exists_rank_lt hs C hex
  · rw [ite_eq_right hex]; push Not at hex
    refine maxGainCoeff_digitalNetPoint_of_forall_rank_eq hs C fun u ↦ le_antisymm ?_ (hex u)
    simpa using rank_subMatrix_le_sum C u (fun _ ↦ 1)

/-! ### 6. Schmid's `(1, 4, 4)` Shift Net -/

/-- Generator matrices of Schmid's `(1, 4, 4)` base-`2` shift net with prescribed top three rows
and arbitrary fourth rows `r : Fin 4 → Fin 4 → ZMod 2`. -/
def schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) (j : Fin 4) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.of fun a c ↦
    if a = 0 then
      if j = 0 then (if c = 3 then 1 else 0) else if j = 1 then (if c = 2 then 1 else 0)
      else if j = 2 then (if c = 1 then 1 else 0) else (if c = 0 then 1 else 0)
    else if a = 1 then
      if j = 0 then (if c = 1 ∨ c = 2 then 1 else 0)
      else if j = 1 then (if c = 0 ∨ c = 1 then 1 else 0)
      else if j = 2 then (if c = 0 ∨ c = 3 then 1 else 0) else (if c = 2 ∨ c = 3 then 1 else 0)
    else if a = 2 then
      if j = 0 then (if c = 2 then 1 else 0) else if j = 1 then (if c = 1 then 1 else 0)
      else if j = 2 then (if c = 0 then 1 else 0) else (if c = 3 then 1 else 0)
    else r j c

/-- Definitional unfolding of `schmidShiftNet`. -/
lemma schmidShiftNet_def (r : Fin 4 → Fin 4 → ZMod 2) (j : Fin 4) :
    schmidShiftNet r j = Matrix.of fun a c ↦
      if a = 0 then
        if j = 0 then (if c = 3 then 1 else 0) else if j = 1 then (if c = 2 then 1 else 0)
        else if j = 2 then (if c = 1 then 1 else 0) else (if c = 0 then 1 else 0)
      else if a = 1 then
        if j = 0 then (if c = 1 ∨ c = 2 then 1 else 0)
        else if j = 1 then (if c = 0 ∨ c = 1 then 1 else 0)
        else if j = 2 then (if c = 0 ∨ c = 3 then 1 else 0) else (if c = 2 ∨ c = 3 then 1 else 0)
      else if a = 2 then
        if j = 0 then (if c = 2 then 1 else 0) else if j = 1 then (if c = 1 then 1 else 0)
        else if j = 2 then (if c = 0 then 1 else 0) else (if c = 3 then 1 else 0)
      else r j c := rfl

private lemma subMatrix_schmidShiftNet_eq_zero (r : Fin 4 → Fin 4 → ZMod 2) (u : Finset (Fin 4))
    {k : ↥u → ℕ} (hk : ∀ j, k j ≤ 3) :
    subMatrix (schmidShiftNet r) u k = subMatrix (schmidShiftNet 0) u k := by
  ext ⟨j, a, ha⟩ c
  have ha3 : a < 3 := lt_of_lt_of_le ha (hk j)
  have ha4 : a < 4 := by omega
  rw [subMatrix_def, subMatrix_def, Matrix.of_apply, Matrix.of_apply,
    genRow_of_lt _ _ ha4, genRow_of_lt _ _ ha4]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
  · simp [schmidShiftNet_def, show (⟨0, ha4⟩ : Fin 4) = 0 from rfl]
  · simp [schmidShiftNet_def, show (⟨1, ha4⟩ : Fin 4) = 1 from rfl]
  · simp [schmidShiftNet_def, show (⟨2, ha4⟩ : Fin 4) = 2 from rfl]

private def schmidTuple (a b c d : ℕ) : ↥(Finset.univ : Finset (Fin 4)) → ℕ :=
  fun j ↦ if j.1 = 0 then a else if j.1 = 1 then b else if j.1 = 2 then c else d

private lemma ker_card_schmid_sum_three :
    ∀ (a : Fin 4) (b : Fin (4 - a.1)) (c : Fin (4 - a.1 - b.1)),
      (Finset.univ.filter fun i : Fin 16 ↦
        (subMatrix (schmidShiftNet 0) Finset.univ
          (schmidTuple a.1 b.1 c.1 (3 - a.1 - b.1 - c.1))).mulVec (bitVec 4 i) = 0).card =
        2 ^ 1 := by decide

private lemma ker_card_schmid_2110 :
    (Finset.univ.filter fun i : Fin 16 ↦
      (subMatrix (schmidShiftNet 0) Finset.univ (schmidTuple 2 1 1 0)).mulVec (bitVec 4 i) =
        0).card = 2 := by decide

private lemma ker_card_schmid_one :
    (Finset.univ.filter fun i : Fin 16 ↦
      (subMatrix (schmidShiftNet 0) Finset.univ (fun _ ↦ 1)).mulVec (bitVec 4 i) = 0).card =
        1 := by decide

private lemma rank_subMatrix_add_const_coord_le {m s : ℕ}
    (C : Fin s → Matrix (Fin m) (Fin m) (ZMod 2)) {u : Finset (Fin s)} [DecidableEq ↥u]
    (j₀ : ↥u) (k : ↥u → ℕ) :
    ∀ n : ℕ, (subMatrix C u (Function.update k j₀ (k j₀ + n))).rank ≤ (subMatrix C u k).rank + n
  | 0 => by
    have h0 : Function.update k j₀ (k j₀ + 0) = k :=
      funext fun j ↦ by by_cases hj : j = j₀ <;> [subst hj; skip] <;> simp [*]
    rw [h0]; exact Nat.le_add_right _ 0
  | n + 1 => by
    let k_n := Function.update k j₀ (k j₀ + n)
    have hstep : Function.update k j₀ (k j₀ + (n + 1)) = addIndicator {j₀.1} k_n :=
      funext fun j ↦ by
        rw [addIndicator_apply]
        by_cases hj : j = j₀
        · subst hj; simp only [Finset.mem_singleton, ↓reduceIte, k_n, Function.update_self]; omega
        · have hjval : j.1 ≠ j₀.1 := fun h ↦ hj (Subtype.ext h)
          simp [Finset.mem_singleton, hj, hjval, k_n]
    have hinc := rank_subMatrix_addIndicator_le C (Finset.singleton_subset_iff.2 j₀.2) k_n
    rw [Finset.card_singleton, ← hstep] at hinc; dsimp only [k_n] at hinc
    have hih := rank_subMatrix_add_const_coord_le C j₀ k n; omega

/-- Schmid's shift net satisfies `IsTMSNet 2 1 4 4` and `¬ IsTMSNet 2 0 4 4`, independently of the
fourth rows `r`. -/
theorem isTMSNet_schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) :
    IsTMSNet 2 1 4 4 (digitalNetPoint (schmidShiftNet r)) ∧
      ¬ IsTMSNet 2 0 4 4 (digitalNetPoint (schmidShiftNet r)) := by
  have h1 : IsTMSNet 2 1 4 4 (digitalNetPoint (schmidShiftNet r)) := by
    rw [isTMSNet_digitalNetPoint_iff (by norm_num)]
    refine ⟨by norm_num, fun u k hk ↦ ?_⟩
    let kU : ↥(Finset.univ : Finset (Fin 4)) → ℕ := extendZero (Finset.subset_univ u) k
    rw [← rank_subMatrix_extendZero (schmidShiftNet r) (Finset.subset_univ u) k,
      ← sum_extendZero (Finset.subset_univ u) k]
    have hkU_le : ∑ j, kU j ≤ 3 := (sum_extendZero (Finset.subset_univ u) k).trans_le hk
    let x₀ : ↥(Finset.univ : Finset (Fin 4)) := ⟨0, Finset.mem_univ 0⟩
    set n := 3 - ∑ j, kU j
    let kTop := Function.update kU x₀ (kU x₀ + n)
    have hsum4 : ∀ f : ↥(Finset.univ : Finset (Fin 4)) → ℕ,
        ∑ j, f j = f ⟨0, Finset.mem_univ 0⟩ + f ⟨1, Finset.mem_univ 1⟩ +
          f ⟨2, Finset.mem_univ 2⟩ + f ⟨3, Finset.mem_univ 3⟩ := fun f ↦ by
      let e : Fin 4 ≃ ↥(Finset.univ : Finset (Fin 4)) :=
        ⟨fun j ↦ ⟨j, Finset.mem_univ j⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Equiv.sum_comp e f, Fin.sum_univ_four]; rfl
    have habcd : kTop ⟨0, Finset.mem_univ 0⟩ + kTop ⟨1, Finset.mem_univ 1⟩ +
        kTop ⟨2, Finset.mem_univ 2⟩ + kTop ⟨3, Finset.mem_univ 3⟩ = 3 := by
      have hU := hsum4 kU
      have hx0 : kTop ⟨0, Finset.mem_univ 0⟩ = kU ⟨0, Finset.mem_univ 0⟩ + n :=
        Function.update_self _ _ _
      have hx1 : kTop ⟨1, Finset.mem_univ 1⟩ = kU ⟨1, Finset.mem_univ 1⟩ :=
        Function.update_of_ne (by decide) _ _
      have hx2 : kTop ⟨2, Finset.mem_univ 2⟩ = kU ⟨2, Finset.mem_univ 2⟩ :=
        Function.update_of_ne (by decide) _ _
      have hx3 : kTop ⟨3, Finset.mem_univ 3⟩ = kU ⟨3, Finset.mem_univ 3⟩ :=
        Function.update_of_ne (by decide) _ _
      omega
    set a := kTop ⟨0, Finset.mem_univ 0⟩; set b := kTop ⟨1, Finset.mem_univ 1⟩
    set c := kTop ⟨2, Finset.mem_univ 2⟩; set d := kTop ⟨3, Finset.mem_univ 3⟩
    have hkTop_eq : kTop = schmidTuple a b c (3 - a - b - c) := funext fun ⟨j, _⟩ ↦ by
      have hd_eq : d = 3 - a - b - c := by omega
      rw [← hd_eq]; fin_cases j <;> rfl
    have hkTop_le3 : ∀ j, kTop j ≤ 3 := fun ⟨j, _⟩ ↦ by
      rw [hkTop_eq]
      fin_cases j <;> simp only [schmidTuple] <;> dsimp <;> omega
    have hcard := card_filter_mulVec_bitVec_eq_zero (subMatrix (schmidShiftNet r) Finset.univ kTop)
    rw [subMatrix_schmidShiftNet_eq_zero r Finset.univ hkTop_le3, hkTop_eq] at hcard
    have ha_lt : a < 4 := by omega
    have hb_lt : b < 4 - a := by omega
    have hc_lt : c < 4 - a - b := by omega
    have hdec := ker_card_schmid_sum_three ⟨a, ha_lt⟩ ⟨b, hb_lt⟩ ⟨c, hc_lt⟩
    dsimp only at hdec
    have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) (hcard.symm.trans hdec)
    have hrk_le4 := rank_subMatrix_le_m (schmidShiftNet 0) Finset.univ
      (schmidTuple a b c (3 - a - b - c))
    have hrk_top : (subMatrix (schmidShiftNet r) Finset.univ kTop).rank = 3 := by
      rw [subMatrix_schmidShiftNet_eq_zero r Finset.univ hkTop_le3, hkTop_eq]; omega
    have hinc := rank_subMatrix_add_const_coord_le (schmidShiftNet r) x₀ kU n
    have hrk_le_sum := rank_subMatrix_le_sum (schmidShiftNet r) Finset.univ kU
    change (subMatrix (schmidShiftNet r) Finset.univ kTop).rank ≤ _ at hinc
    change (subMatrix (schmidShiftNet r) Finset.univ kU).rank = ∑ j, kU j; omega
  refine ⟨h1, fun h0 ↦ ?_⟩
  have hk_sum : ∑ j, schmidTuple 2 1 1 0 j = 4 := by decide
  have hk_le3 : ∀ j, schmidTuple 2 1 1 0 j ≤ 3 := by decide
  have hrk4 :=
    ((isTMSNet_digitalNetPoint_iff (by norm_num) (schmidShiftNet r)).1 h0).2 Finset.univ
      (schmidTuple 2 1 1 0) (by omega)
  rw [hk_sum, subMatrix_schmidShiftNet_eq_zero r Finset.univ hk_le3] at hrk4
  have hcard := card_filter_mulVec_bitVec_eq_zero
    (subMatrix (schmidShiftNet 0) Finset.univ (schmidTuple 2 1 1 0))
  rw [hrk4] at hcard
  have hfalse : (2 : ℕ) = 1 := ker_card_schmid_2110.symm.trans hcard; omega

/-- For all fourth-row choices `r`, `tParam (schmidShiftNet r) = 1`. -/
theorem tParam_schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) :
    tParam (schmidShiftNet r) = 1 := by
  obtain ⟨h1, hnot0⟩ := isTMSNet_schmidShiftNet r
  have hle1 := ((isTMSNet_digitalNetPoint_iff_tParam_le (by norm_num) (schmidShiftNet r)).1 h1).1
  have hne0 : ¬ tParam (schmidShiftNet r) ≤ 0 := fun h0 ↦
    hnot0 ((isTMSNet_digitalNetPoint_iff_tParam_le (by norm_num) _).2 ⟨h0, by norm_num⟩)
  omega

/-- For all fourth-row choices `r`, `(subMatrix (schmidShiftNet r) Finset.univ (fun _ ↦ 1)).rank`
equals `4`. -/
theorem rank_subMatrix_one_schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) :
    (subMatrix (schmidShiftNet r) Finset.univ (fun _ ↦ 1)).rank = 4 := by
  rw [subMatrix_schmidShiftNet_eq_zero r Finset.univ (fun _ ↦ by norm_num)]
  have hcard := card_filter_mulVec_bitVec_eq_zero
    (subMatrix (schmidShiftNet 0) Finset.univ (fun _ ↦ 1))
  have h1 : 2 ^ (4 - (subMatrix (schmidShiftNet 0) Finset.univ (fun _ ↦ 1)).rank) = 2 ^ 0 :=
    hcard.symm.trans ker_card_schmid_one
  have hexp := Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1
  have hle := rank_subMatrix_le_m (schmidShiftNet 0) Finset.univ (fun _ ↦ 1); omega

/-- For all fourth-row choices `r`, `tStarParam (schmidShiftNet r) Finset.univ = 0`. -/
theorem tStarParam_schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) :
    tStarParam (schmidShiftNet r) Finset.univ = 0 := by
  have huniv : (Finset.univ : Finset (Fin 4)).Nonempty := Finset.univ_nonempty
  have hcard : (Finset.univ : Finset (Fin 4)).card = 4 := by simp
  obtain ⟨hlo, hhi⟩ := minPosDepOrder_bounds_of_rank_eq (schmidShiftNet r) huniv
    ((rank_subMatrix_one_schmidShiftNet r).trans hcard.symm)
  rw [hcard] at hlo; rw [tStarParam_def]; omega

/-- For all fourth-row choices `r`, `maxGainCoeff 2 (digitalNetPoint (schmidShiftNet r)) = 8`,
strictly improving the `t`-parameter upper bound `2 ^ (tParam (schmidShiftNet r) + 4 - 1) = 16`. -/
theorem maxGainCoeff_schmidShiftNet (r : Fin 4 → Fin 4 → ZMod 2) :
    maxGainCoeff 2 (digitalNetPoint (schmidShiftNet r)) = 8 := by
  rw [maxGainCoeff_digitalNetPoint_of_forall_rank_eq (by norm_num) (schmidShiftNet r)
      (rank_subMatrix_one_eq_card_of_univ (schmidShiftNet r) (rank_subMatrix_one_schmidShiftNet r)),
    tStarParam_schmidShiftNet r]
  norm_num

end Papers.arxiv_2106_10534
