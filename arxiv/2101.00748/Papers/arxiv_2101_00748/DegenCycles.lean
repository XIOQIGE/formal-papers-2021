module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Iosevich, Gail Jardine, Brian
   McDonald, "Cycles of arbitrary length in distance graphs on $\mathbb{F}_q^d$",
   arXiv:2101.00748, https://arxiv.org/abs/2101.00748. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2101_00748.Defs
public import Papers.arxiv_2101_00748.TreePruning

import PaperLib.Combinatorics.LabeledTree.Cayley
import Papers.arxiv_2101_00748.SphereFourier
import Papers.arxiv_2101_00748.TreeCounting
import Papers.arxiv_2101_00748.TreeLemma

/-!
# Degenerate Cycle Upper Bounds on Degree-Pruned Subsets

Degenerate cycle upper bounds on the $\lambda = 3$ degree-pruned subsets `prunedDistSet E t 3` and
`prunedProdSet E t 3` for `arXiv:2101.00748v1`:

1. **Spanning-tree bound (`3 ≤ d`)**: Factoring any degenerate `n`-cycle onto its vertex image of
   size `r + 1 ≤ n - 1` produces a spanning tree `T` on `Fin (r + 1)` via
   `SimpleGraph.Connected.exists_isTree_le`, bounding `degenDistCycleCount` and
   `degenProdCycleCount` on `E'` via Cayley's formula (`ncard_labeledTree_eq`) and
   `distTreeMapCount_pruned3_le_two_mul` / `prodTreeMapCount_pruned3_le_two_mul`.
2. **Planar common-neighbor & closed-walk bounds (`d = 2`)**: Over any finite field `F` in
   dimension `2`, we prove `(sphereSet F 2 t).ncard ≤ 2 * |F|`, `prodCommonNeighbor_ncard_le_one`,
   and `distCommonNeighbor_ncard_le_two` (in odd characteristic via Lagrange's identity), deduce
   closed-walk bounds at `v ∈ E'`, and control degenerate cycles for `d = 2, n ≥ 5` (while
   `d = 2, n = 4` has empty threshold range `|E| ≤ q^2 < q^(2 + δ/2)`).

All public declarations live in `namespace Papers.arxiv_2101_00748` without `[DecidableEq F]`.

## Main declarations

- **Planar geometry (`d = 2`)**: `ncard_sphereSet_two_le_two_mul`,
  `prodCommonNeighbor_ncard_le_one`, `distCommonNeighbor_ncard_le_two`.
- **Degenerate cycle bounds**: `degenDistCycleCount_pruned3_tree_le`,
  `degenProdCycleCount_pruned3_tree_le`, `degenDistCycleCount_pruned3_two_dim_le`,
  `degenProdCycleCount_pruned3_two_dim_le`, `degenDistCycleCount_pruned3_le`,
  `degenProdCycleCount_pruned3_le`.

## Source correspondence (`main.tex`, `arXiv:2101.00748v1`)

- Section 4 (`main.tex:901-935`): spanning-tree degenerate cycle bound for `3 ≤ d`, supplemented in
  dimension `d = 2` (`n ≥ 5`) by planar common-neighbor closed-walk estimates so Theorem
   holds for all `d ≥ 2`, `n ≥ 4`, `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2101_00748

/-! ### 1. Shared exponent and threshold arithmetic helpers -/

section ExponentHelpers

private lemma exists_nat_rpow_neg_le {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ q : ℕ, Q₀ ≤ q → (q : ℝ) ^ (-r) ≤ c := by
  have hc_pos : 0 < c⁻¹ := inv_pos.mpr hc
  obtain ⟨N, hN⟩ := exists_nat_gt ((c⁻¹) ^ r⁻¹)
  refine ⟨max N 2, le_max_right _ _, fun q hq ↦ ?_⟩
  have hNq : (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left N 2).trans hq
  have hgt : (c⁻¹) ^ r⁻¹ < (q : ℝ) := hN.trans_le hNq
  have hq_pos : 0 < (q : ℝ) := lt_trans (Real.rpow_pos_of_pos hc_pos _) hgt
  have hpow : c⁻¹ ≤ (q : ℝ) ^ r := by
    calc c⁻¹ = ((c⁻¹) ^ r⁻¹) ^ r := by
          rw [← Real.rpow_mul hc_pos.le, inv_mul_cancel₀ hr.ne', Real.rpow_one]
      _ ≤ (q : ℝ) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hc_pos.le _) hgt.le hr.le
  rw [Real.rpow_neg hq_pos.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hq_pos r)]
  calc (1 : ℝ) = c * c⁻¹ := (mul_inv_cancel₀ hc.ne').symm
    _ ≤ c * (q : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow hc.le

private lemma epsExp_gt_two_div {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) :
    2 / ((n : ℝ) - 1) < epsExp n δ := by
  rw [epsExp_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (k + k) / 2 = k by omega, show (k + k : ℕ) = 2 * k by omega]
    have h1 : 1 - ((k : ℝ) - 2) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : 2 / (((2 * k : ℕ) : ℝ) - 1) < 1 / ((k : ℝ) - 1) := by
      push_cast; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (2 * k + 1) / 2 = k by omega]
    have h1 : 1 - (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) = 2 / (2 * (k : ℝ) - 1) := by
      have : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have h2 : 2 / (((2 * k + 1 : ℕ) : ℝ) - 1) < 2 / (2 * (k : ℝ) - 1) := by
      push_cast; rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    linarith

private lemma half_sub_one_mul_delta_lt_epsExp {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ((n : ℝ) / 2 - 1) * δ < epsExp n δ := by
  have hm : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
  have h1 : ((n : ℝ) / 2 - 1) ≤ ((n / 2 : ℕ) : ℝ) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by omega, Nat.mul_div_right k (by decide : 0 < 2)]; push_cast; linarith
    · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; linarith
  have hmul : ((n : ℝ) / 2 - 1) * δ ≤ 1 / (2 * ((n / 2 : ℕ) : ℝ)) := by
    calc ((n : ℝ) / 2 - 1) * δ ≤ ((n / 2 : ℕ) : ℝ) * δ :=
          mul_le_mul_of_nonneg_right h1 hδ0.le
      _ ≤ ((n / 2 : ℕ) : ℝ) * (1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hδ1.le (by positivity)
      _ = 1 / (2 * ((n / 2 : ℕ) : ℝ)) := by
          have : ((n / 2 : ℕ) : ℝ) ≠ 0 := by linarith
          field_simp
  have h2 : 1 / (2 * ((n / 2 : ℕ) : ℝ)) ≤ 2 / ((n : ℝ) - 1) := by
    have hn_r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by omega, Nat.mul_div_right k (by decide : 0 < 2)]
        push_cast; linarith
      · rw [show (2 * k + 1) / 2 = k by omega]; push_cast; linarith
    have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  exact (hmul.trans h2).trans_lt (epsExp_gt_two_div hn hδ0)

private lemma half_sub_one_mul_delta_lt_half_epsExp {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ((n : ℝ) / 2 - 1) * δ < epsExp n δ / 2 := by
  have hm : (2 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n / 2)
  rw [epsExp_def]
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (k + k) / 2 = k by omega, show ((k + k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring]
    have h1 : 1 - ((k : ℝ) - 2) / ((k : ℝ) - 1) = 1 / ((k : ℝ) - 1) := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hδk : δ < 1 / (2 * (k : ℝ) ^ 2) := by
      rw [show (k + k) / 2 = k by omega] at hδ1
      exact hδ1
    have hmul : (2 * (k : ℝ) / 2 - 1) * δ < ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by
      have hpos : 0 < 2 * (k : ℝ) / 2 - 1 := by linarith
      calc (2 * (k : ℝ) / 2 - 1) * δ
          < (2 * (k : ℝ) / 2 - 1) * (1 / (2 * (k : ℝ) ^ 2)) := mul_lt_mul_of_pos_left hδk hpos
        _ = ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) := by ring
    have hcmp : ((k : ℝ) - 1) / (2 * (k : ℝ) ^ 2) ≤ 1 / (2 * ((k : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    rw [h1]
    have hhalf : 1 / (2 * ((k : ℝ) - 1)) = 1 / ((k : ℝ) - 1) / 2 := by
      have : (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hhalf] at hcmp
    linarith [hδ0]
  · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hk2 : 2 ≤ k := by omega
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    rw [show (2 * k + 1) / 2 = k by omega]
    have h1 : 1 - (2 * (k : ℝ) - 3) / (2 * (k : ℝ) - 1) = 2 / (2 * (k : ℝ) - 1) := by
      have : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hδk : δ < 1 / (2 * (k : ℝ) ^ 2) := by
      rw [show (2 * k + 1) / 2 = k by omega] at hδ1
      exact hδ1
    have hmul : (((2 * k + 1 : ℕ) : ℝ) / 2 - 1) * δ <
        ((k : ℝ) - 1 / 2) / (2 * (k : ℝ) ^ 2) := by
      have hpos : 0 < ((2 * k + 1 : ℕ) : ℝ) / 2 - 1 := by push_cast; linarith
      calc (((2 * k + 1 : ℕ) : ℝ) / 2 - 1) * δ
          < (((2 * k + 1 : ℕ) : ℝ) / 2 - 1) * (1 / (2 * (k : ℝ) ^ 2)) :=
            mul_lt_mul_of_pos_left hδk hpos
        _ = ((k : ℝ) - 1 / 2) / (2 * (k : ℝ) ^ 2) := by push_cast; ring
    have hcmp : ((k : ℝ) - 1 / 2) / (2 * (k : ℝ) ^ 2) ≤ 1 / (2 * (k : ℝ) - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    rw [h1]
    have hhalf : 1 / (2 * (k : ℝ) - 1) = 2 / (2 * (k : ℝ) - 1) / 2 := by
      have : 2 * (k : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [hhalf] at hcmp
    linarith [hδ0]

end ExponentHelpers

/-! ### 2. Planar (`d = 2`) sphere and common-neighbor bounds -/

section PlanarCommonNeighbors

/-- Over any finite field `F`, the `2`-dimensional discrete sphere has cardinality at most
`2 * |F|`. -/
theorem ncard_sphereSet_two_le_two_mul {F : Type*} [Field F] [Fintype F] (t : F) :
    (sphereSet F 2 t).ncard ≤ 2 * Fintype.card F := by
  classical
  let S : Finset (Fin 2 → F) := Finset.univ.filter fun x ↦ sqNorm x = t
  have hS : (S : Set (Fin 2 → F)) = sphereSet F 2 t := by
    ext x; simp [S, sphereSet_def]
  rw [← hS, Set.ncard_coe_finset]
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun x : Fin 2 → F ↦ x 0)
    (s := S) (t := (Finset.univ : Finset F)) fun _ _ ↦ Finset.mem_univ _
  rw [hpart]
  refine (Finset.sum_le_sum fun a _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm])
  have hfib : (S.filter fun x ↦ x 0 = a).card ≤ 2 := by
    rcases (S.filter fun x ↦ x 0 = a).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · simp [hemp]
    · rw [Finset.mem_filter] at hx₀
      have hx₀_sq : a ^ 2 + (x₀ 1) ^ 2 = t := by
        have hm := (Finset.mem_filter.mp hx₀.1).2
        rw [sqNorm_def, Fin.sum_univ_two] at hm
        simpa only [hx₀.2] using hm
      have hinj : (S.filter fun x ↦ x 0 = a).card ≤ ({x₀ 1, -x₀ 1} : Finset F).card := by
        refine Finset.card_le_card_of_injOn (fun x ↦ x 1) (fun x hx ↦ ?_) (fun x hx y hy h1 ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hm := (Finset.mem_filter.mp hx.1).2
          rw [sqNorm_def, Fin.sum_univ_two, hx.2] at hm
          have hsub : (x 1 - x₀ 1) * (x 1 + x₀ 1) = 0 := by linear_combination hm - hx₀_sq
          rcases mul_eq_zero.mp hsub with h | h
          · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (.inl (sub_eq_zero.mp h)))
          · exact Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h)))
        · rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          ext i; fin_cases i
          · exact hx.2.trans hy.2.symm
          · exact h1
      exact hinj.trans Finset.card_le_two
  exact hfib

/-- Over any finite field `F` with `t ≠ 0`, two distinct points `u ≠ v : Fin 2 → F` have at most
`1` common dot-product neighbor `z` satisfying `u ⬝ᵥ z = t` and `z ⬝ᵥ v = t`. -/
theorem prodCommonNeighbor_ncard_le_one {F : Type*} [Field F] [Finite F] {t : F} (ht : t ≠ 0)
    {u v : Fin 2 → F} (huv : u ≠ v) :
    {z : Fin 2 → F | u ⬝ᵥ z = t ∧ z ⬝ᵥ v = t}.ncard ≤ 1 := by
  refine (Set.ncard_le_one (Set.toFinite _)).mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
  set Δ : F := u 0 * v 1 - u 1 * v 0
  have hz₁_0 : u 0 * z₁ 0 + u 1 * z₁ 1 = t := by
    simpa [dotProduct, Fin.sum_univ_two] using hz₁.1
  have hz₁_1 : v 0 * z₁ 0 + v 1 * z₁ 1 = t := by
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hz₁.2
  have hz₂_0 : u 0 * z₂ 0 + u 1 * z₂ 1 = t := by
    simpa [dotProduct, Fin.sum_univ_two] using hz₂.1
  have hz₂_1 : v 0 * z₂ 0 + v 1 * z₂ 1 = t := by
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hz₂.2
  have hlin0 : ∀ z : Fin 2 → F, u 0 * z 0 + u 1 * z 1 = t → v 0 * z 0 + v 1 * z 1 = t →
      Δ * z 0 = (v 1 - u 1) * t := fun z h0 h1 ↦ by
    dsimp only [Δ]; linear_combination v 1 * h0 - u 1 * h1
  have hlin1 : ∀ z : Fin 2 → F, u 0 * z 0 + u 1 * z 1 = t → v 0 * z 0 + v 1 * z 1 = t →
      Δ * z 1 = (u 0 - v 0) * t := fun z h0 h1 ↦ by
    dsimp only [Δ]; linear_combination u 0 * h1 - v 0 * h0
  by_cases hΔ : Δ = 0
  · have h0' := hlin0 z₁ hz₁_0 hz₁_1
    have h1' := hlin1 z₁ hz₁_0 hz₁_1
    rw [hΔ, zero_mul] at h0' h1'
    have hvu1 : v 1 - u 1 = 0 := (mul_eq_zero.mp h0'.symm).resolve_right ht
    have huv0 : u 0 - v 0 = 0 := (mul_eq_zero.mp h1'.symm).resolve_right ht
    exfalso; apply huv; ext i; fin_cases i
    · exact sub_eq_zero.mp huv0
    · exact (sub_eq_zero.mp hvu1).symm
  · have hz0 : Δ * z₁ 0 = Δ * z₂ 0 := (hlin0 z₁ hz₁_0 hz₁_1).trans (hlin0 z₂ hz₂_0 hz₂_1).symm
    have hz1 : Δ * z₁ 1 = Δ * z₂ 1 := (hlin1 z₁ hz₁_0 hz₁_1).trans (hlin1 z₂ hz₂_0 hz₂_1).symm
    ext i; fin_cases i
    · exact mul_left_cancel₀ hΔ hz0
    · exact mul_left_cancel₀ hΔ hz1

/-- Over any finite field `F` of odd characteristic with `t ≠ 0`, two distinct points
`u ≠ v : Fin 2 → F` have at most `2` common distance neighbors `z` satisfying
`sqDist u z = t` and `sqDist z v = t`. -/
theorem distCommonNeighbor_ncard_le_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) {t : F} (ht : t ≠ 0) {u v : Fin 2 → F} (huv : u ≠ v) :
    {z : Fin 2 → F | sqDist u z = t ∧ sqDist z v = t}.ncard ≤ 2 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  set a : Fin 2 → F := v - u
  have ha_ne : a ≠ 0 := sub_ne_zero.mpr huv.symm
  let S : Finset (Fin 2 → F) := Finset.univ.filter fun z ↦ sqDist u z = t ∧ sqDist z v = t
  have hS_eq : (S : Set (Fin 2 → F)) = {z : Fin 2 → F | sqDist u z = t ∧ sqDist z v = t} := by
    ext z; simp [S]
  rw [← hS_eq, Set.ncard_coe_finset]
  rcases S.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · simp [hemp]
  · have hlin : ∀ z ∈ S, 2 * ((z - u) 0 * a 0 + (z - u) 1 * a 1) = a 0 ^ 2 + a 1 ^ 2 ∧
        (z - u) 0 ^ 2 + (z - u) 1 ^ 2 = t := by
      intro z hz
      have hmz := (Finset.mem_filter.mp hz).2
      have h1 : (z - u) 0 ^ 2 + (z - u) 1 ^ 2 = t := by
        simpa only [sqDist_comm u z, sqDist_def, sqNorm_def, Fin.sum_univ_two] using hmz.1
      have h2' : ((z - u) 0 - a 0) ^ 2 + ((z - u) 1 - a 1) ^ 2 = t := by
        have hsub : z - v = (z - u) - a := by dsimp only [a]; abel
        simpa only [sqDist_def, hsub, Pi.sub_apply, sqNorm_def, Fin.sum_univ_two] using hmz.2
      refine ⟨by linear_combination h1 - h2', h1⟩
    by_cases ha_iso : a 0 ^ 2 + a 1 ^ 2 = 0
    · exfalso
      obtain ⟨hza, hzw⟩ := hlin z₀ hz₀
      rw [ha_iso] at hza
      have hdot0 : (z₀ - u) 0 * a 0 + (z₀ - u) 1 * a 1 = 0 := (mul_eq_zero.mp hza).resolve_left h2
      have ha_nz : a 0 ≠ 0 ∧ a 1 ≠ 0 := by
        constructor <;> intro h0
        · apply ha_ne; rw [h0, zero_pow two_ne_zero, zero_add, sq_eq_zero_iff] at ha_iso
          ext i; fin_cases i <;> assumption
        · apply ha_ne; rw [h0, zero_pow two_ne_zero, add_zero, sq_eq_zero_iff] at ha_iso
          ext i; fin_cases i <;> assumption
      have hz1_eq : (z₀ - u) 1 = -((z₀ - u) 0 * a 0) / a 1 :=
        eq_div_of_mul_eq ha_nz.2 (by linear_combination hdot0)
      have ht0 : t = 0 := by
        rw [← hzw, hz1_eq]; field_simp [ha_nz.2]
        linear_combination ((z₀ - u) 0 ^ 2) * ha_iso
      exact ht ht0
    · obtain ⟨hza₀, hzw₀⟩ := hlin z₀ hz₀
      let c₀ : F := (z₀ - u) 0 * a 1 - (z₀ - u) 1 * a 0
      have hinj : S.card ≤ ({c₀, -c₀} : Finset F).card := by
        refine Finset.card_le_card_of_injOn (fun z ↦ (z - u) 0 * a 1 - (z - u) 1 * a 0)
          (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ hEq ↦ ?_)
        · obtain ⟨hza, hzw⟩ := hlin z hz
          have hdot_eq : (z - u) 0 * a 0 + (z - u) 1 * a 1 =
              (z₀ - u) 0 * a 0 + (z₀ - u) 1 * a 1 := mul_left_cancel₀ h2 (hza.trans hza₀.symm)
          have hlag1 : ((z - u) 0 * a 1 - (z - u) 1 * a 0) ^ 2 +
              ((z - u) 0 * a 0 + (z - u) 1 * a 1) ^ 2 = (a 0 ^ 2 + a 1 ^ 2) * t := by
            rw [← hzw]; ring
          have hlag0 : c₀ ^ 2 + ((z₀ - u) 0 * a 0 + (z₀ - u) 1 * a 1) ^ 2 =
              (a 0 ^ 2 + a 1 ^ 2) * t := by
            rw [← hzw₀]; dsimp only [c₀]; ring
          have hsq : (((z - u) 0 * a 1 - (z - u) 1 * a 0) - c₀) *
              (((z - u) 0 * a 1 - (z - u) 1 * a 0) + c₀) = 0 := by
            rw [← hdot_eq] at hlag0; linear_combination hlag1 - hlag0
          rcases mul_eq_zero.mp hsq with h | h
          · exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (.inl (sub_eq_zero.mp h)))
          · exact Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h)))
        · obtain ⟨hza₁, _⟩ := hlin z₁ hz₁
          obtain ⟨hza₂, _⟩ := hlin z₂ hz₂
          have hdot12 : (z₁ - u) 0 * a 0 + (z₁ - u) 1 * a 1 =
              (z₂ - u) 0 * a 0 + (z₂ - u) 1 * a 1 := mul_left_cancel₀ h2 (hza₁.trans hza₂.symm)
          have hz0_eq : (a 0 ^ 2 + a 1 ^ 2) * ((z₁ - u) 0 - (z₂ - u) 0) = 0 := by
            linear_combination a 0 * hdot12 + a 1 * hEq
          have hz1_eq : (a 0 ^ 2 + a 1 ^ 2) * ((z₁ - u) 1 - (z₂ - u) 1) = 0 := by
            linear_combination a 1 * hdot12 - a 0 * hEq
          have hd0 : z₁ 0 - u 0 = z₂ 0 - u 0 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hz0_eq).resolve_left ha_iso)
          have hd1 : z₁ 1 - u 1 = z₂ 1 - u 1 :=
            sub_eq_zero.mp ((mul_eq_zero.mp hz1_eq).resolve_left ha_iso)
          have hz0 : z₁ 0 = z₂ 0 := sub_left_inj.mp hd0
          have hz1 : z₁ 1 = z₂ 1 := sub_left_inj.mp hd1
          ext i; fin_cases i
          · exact hz0
          · exact hz1
      exact hinj.trans Finset.card_le_two

end PlanarCommonNeighbors

/-! ### 3. Generic spanning-tree (`3 ≤ d`) and closed-walk (`d = 2`) degenerate cycle bounds -/

section GenericDegenerateBounds

private lemma finite_finset_biUnion {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) : (⋃ i ∈ s, f i).Finite := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s _ ih =>
    have hun : (⋃ j ∈ insert i s, f j) = f i ∪ ⋃ j ∈ s, f j := by ext x; simp
    rw [hun]
    exact (hf i (Finset.mem_insert_self i s)).union
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ncard_finset_biUnion_le {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hf : ∀ i ∈ s, (f i).Finite) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hun : (⋃ j ∈ insert i s, f j) = f i ∪ ⋃ j ∈ s, f j := by ext x; simp
    rw [Finset.sum_insert hi, hun]
    exact (Set.ncard_union_le (f i) _).trans
      (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma ncard_le_of_injOn_set {α β : Type*} [Finite α] [Finite β]
    {S : Set α} {T : Set β} (f : α → β) (hf : ∀ x ∈ S, f x ∈ T)
    (hinj : ∀ x₁ ∈ S, ∀ x₂ ∈ S, f x₁ = f x₂ → x₁ = x₂) : S.ncard ≤ T.ncard := by
  classical
  have hS := Set.toFinite S; have hT := Set.toFinite T
  rw [← hS.coe_toFinset, ← hT.coe_toFinset, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact Finset.card_le_card_of_injOn f
    (fun x hx ↦ hT.mem_toFinset.mpr (hf x (hS.mem_toFinset.mp (Finset.mem_coe.mp hx))))
    (fun x₁ h₁ x₂ h₂ hEq ↦ hinj x₁ (hS.mem_toFinset.mp (Finset.mem_coe.mp h₁))
      x₂ (hS.mem_toFinset.mp (Finset.mem_coe.mp h₂)) hEq)

private lemma ncard_le_mul_of_proj {α β : Type*} [Finite α] [Finite β] {S : Set α}
    (π : α → β) {T : Set β} (hT : ∀ x ∈ S, π x ∈ T) {K : ℝ}
    (hfib : ∀ b ∈ T, ({x ∈ S | π x = b}.ncard : ℝ) ≤ K) :
    (S.ncard : ℝ) ≤ (T.ncard : ℝ) * K := by
  classical
  let Sf : Finset α := (Set.toFinite S).toFinset
  let Tf : Finset β := (Set.toFinite T).toFinset
  have hS : (Sf : Set α) = S := (Set.toFinite S).coe_toFinset
  have hT' : (Tf : Set β) = T := (Set.toFinite T).coe_toFinset
  have hmaps : ∀ x ∈ Sf, π x ∈ Tf := fun x hx ↦
    (Set.toFinite T).mem_toFinset.mpr (hT x ((Set.toFinite S).mem_toFinset.mp hx))
  rw [← hS, ← hT', Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine (Finset.sum_le_sum fun b hb ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hset : ({x ∈ S | π x = b} : Set α) = ((Sf.filter fun x ↦ π x = b : Finset α) : Set α) := by
    ext x; simp [Sf]
  rw [← Set.ncard_coe_finset, ← hset]
  exact hfib b ((Set.toFinite T).mem_toFinset.mp hb)

private def cycShift {n : ℕ} (s : Fin n) (a : ℕ) : Fin n := ⟨(s.1 + a) % n, Nat.mod_lt _ s.pos⟩

private lemma cycShift_zero {n : ℕ} (s : Fin n) : cycShift s 0 = s := by
  ext; simp [cycShift, Nat.mod_eq_of_lt s.2]

private lemma cycShift_succ {n : ℕ} (s : Fin n) (a : ℕ) :
    cycShift s (a + 1) = cycSucc (cycShift s a) := by
  ext; simp only [cycShift, val_cycSucc, ← Nat.add_assoc, Nat.mod_add_mod]

private lemma cycShift_self {n : ℕ} (s : Fin n) : cycShift s n = s := by
  ext; simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt s.2]

private lemma cycShift_mod_sub {n : ℕ} (s j : Fin n) :
    cycShift s ((j.1 + n - s.1) % n) = j := by
  ext; dsimp only [cycShift]
  have hs := s.2; have hj := j.2
  by_cases h : s.1 ≤ j.1
  · have heq : j.1 + n - s.1 = (j.1 - s.1) + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j.1 - s.1 < n),
      show s.1 + (j.1 - s.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
  · rw [Nat.add_mod_mod, show s.1 + (j.1 + n - s.1) = j.1 + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

private lemma exists_cycShift_le_half_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ a ∈ Finset.Icc 1 (n / 2), (cycShift i a = j ∨ cycShift j a = i) := by
  have hi := i.2; have hj := j.2
  have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hhalf : j.1 - i.1 ≤ n / 2
    · refine ⟨j.1 - i.1, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, .inl ?_⟩
      ext; simp [cycShift, show i.1 + (j.1 - i.1) = j.1 by omega, Nat.mod_eq_of_lt hj]
    · refine ⟨n - (j.1 - i.1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, .inr ?_⟩
      ext; simp only [cycShift]
      rw [show j.1 + (n - (j.1 - i.1)) = n + i.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hi]
  · by_cases hhalf : i.1 - j.1 ≤ n / 2
    · refine ⟨i.1 - j.1, Finset.mem_Icc.mpr ⟨by omega, hhalf⟩, .inr ?_⟩
      ext; simp [cycShift, show j.1 + (i.1 - j.1) = i.1 by omega, Nat.mod_eq_of_lt hi]
    · refine ⟨n - (i.1 - j.1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, .inl ?_⟩
      ext; simp only [cycShift]
      rw [show i.1 + (n - (i.1 - j.1)) = n + j.1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt hj]

private lemma degenCycle_tree_bound_generic {α : Type*} [Finite α]
    {R : α → α → Prop} (hR : ∀ x y, R x y → R y x)
    (E' : Finset α) {n : ℕ} (hn : 4 ≤ n) {B_one : ℝ}
    (hloop : ({v : α | v ∈ E' ∧ R v v}.ncard : ℝ) ≤ B_one) (B : ℕ → ℝ)
    (hB : ∀ {r : ℕ}, 1 ≤ r → r ≤ n - 2 →
      ∀ (T : SimpleGraph (Fin (r + 1))), T.IsTree → ((treeMapSet T E' R).ncard : ℝ) ≤ B r) :
    ({x : Fin n → α | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
        ¬Function.Injective x}.ncard : ℝ) ≤
      B_one + ∑ r ∈ Finset.Icc 1 (n - 2),
        ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * B r := by
  classical
  let D : Set (Fin n → α) :=
    {x : Fin n → α | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧ ¬Function.Injective x}
  let D₀ : Set (Fin n → α) := {x ∈ D | (Finset.univ.image x).card = 1}
  let Dr (r : ℕ) : Set (Fin n → α) := {x ∈ D | (Finset.univ.image x).card = r + 1}
  have hD_fin : D.Finite := Set.toFinite D
  have hcov : D ⊆ D₀ ∪ ⋃ r ∈ Finset.Icc 1 (n - 2), Dr r := by
    intro x hx
    have himg_pos : 0 < (Finset.univ.image x).card := by
      rw [Finset.card_pos, Finset.image_nonempty]; exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have himg_lt : (Finset.univ.image x).card < n := by
      by_contra hge
      have heq : (Finset.univ.image x).card = (Finset.univ : Finset (Fin n)).card :=
        le_antisymm Finset.card_image_le (by simpa using hge)
      exact hx.2.2 fun i j hij ↦ Finset.card_image_iff.mp heq (Finset.mem_univ i)
        (Finset.mem_univ j) hij
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt himg_pos) with h1 | h1
    · exact .inl ⟨hx, h1.symm⟩
    · let r : ℕ := (Finset.univ.image x).card - 1
      have hr_mem : r ∈ Finset.Icc 1 (n - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hxr : x ∈ Dr r := ⟨hx, by omega⟩
      exact .inr (Set.mem_biUnion hr_mem hxr)
  have hD₀_le : (D₀.ncard : ℝ) ≤ B_one := by
    refine (Nat.cast_le.mpr (ncard_le_of_injOn_set (fun x ↦ x ⟨0, by omega⟩)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_))).trans hloop
    · have hconst : x ⟨1, by omega⟩ = x ⟨0, by omega⟩ := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hx.2
        have h0 : x ⟨0, by omega⟩ = a := Finset.mem_singleton.mp <| ha ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h1' : x ⟨1, by omega⟩ = a := Finset.mem_singleton.mp <| ha ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact h1'.trans h0.symm
      have hr0 := hx.1.2.1 ⟨0, by omega⟩
      have hc0 : cycSucc (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [val_cycSucc, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rw [hc0, hconst] at hr0
      exact ⟨hx.1.1 _, hr0⟩
    · obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp hx₁.2
      obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp hx₂.2
      have hb₁ : ∀ i, x₁ i = x₁ ⟨0, by omega⟩ := fun i ↦
        (Finset.mem_singleton.mp <| ha₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)).trans
        (Finset.mem_singleton.mp <| ha₁ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)).symm
      have hb₂ : ∀ i, x₂ i = x₂ ⟨0, by omega⟩ := fun i ↦
        (Finset.mem_singleton.mp <| ha₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)).trans
        (Finset.mem_singleton.mp <| ha₂ ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)).symm
      ext i; rw [hb₁ i, hb₂ i]; exact hEq
  have hDr_le : ∀ r ∈ Finset.Icc 1 (n - 2),
      ((Dr r).ncard : ℝ) ≤ ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * B r := by
    intro r hr_mem
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr_mem).1
    let trees : Finset (SimpleGraph (Fin (r + 1))) := Finset.univ.filter SimpleGraph.IsTree
    have htrees_card : trees.card = (r + 1) ^ (r - 1) := by
      have hnc := ncard_labeledTree_eq hr1
      rwa [show {T : SimpleGraph (Fin (r + 1)) | T.IsTree} = (trees : Set _) by ext T; simp [trees],
        Set.ncard_coe_finset] at hnc
    have hcov_r : Dr r ⊆ ⋃ π ∈ (Finset.univ : Finset (Fin n → Fin (r + 1))), ⋃ T ∈ trees,
        (fun σ : Fin (r + 1) → α ↦ σ ∘ π) '' treeMapSet T E' R := by
      intro x hx
      let S := Finset.univ.image x
      have hScard : Fintype.card ↥S = r + 1 := by rw [Fintype.card_coe]; exact hx.2
      let e : ↥S ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hScard
      let π : Fin n → Fin (r + 1) := fun i ↦ e ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      let σ : Fin (r + 1) → α := fun u ↦ (e.symm u).1
      have hcomp : σ ∘ π = x := funext fun i ↦ congrArg Subtype.val (e.symm_apply_apply _)
      have hsurj : Function.Surjective π := fun u ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm u).2
        refine ⟨i, ?_⟩
        have hsub : (⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩ : ↥S) = e.symm u :=
          Subtype.ext hi
        simpa only [π, hsub] using e.apply_symm_apply u
      let H : SimpleGraph (Fin (r + 1)) :=
        { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin n,
            (π i = u ∧ π (cycSucc i) = v) ∨ (π i = v ∧ π (cycSucc i) = u)
          symm := ⟨fun _ _ ⟨hne, i, hi⟩ ↦ ⟨hne.symm, i, hi.symm⟩⟩
          loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
      have hreach0 : ∀ (k : ℕ) (hk : k < n),
          H.Reachable (π ⟨0, by omega⟩) (π ⟨k, hk⟩) := by
        intro k
        induction k with
        | zero => intro _; exact SimpleGraph.Reachable.refl _
        | succ k ih =>
          intro hk1
          have hih := ih (by omega)
          let ik : Fin n := ⟨k, by omega⟩
          have hsucc_eq : cycSucc ik = ⟨k + 1, hk1⟩ := by
            ext; simp only [ik, val_cycSucc, Nat.mod_eq_of_lt hk1]
          by_cases heq : π ik = π ⟨k + 1, hk1⟩
          · exact hih.trans (by rw [heq])
          · refine hih.trans (SimpleGraph.Adj.reachable ⟨heq, ik, .inl ⟨rfl, by rw [hsucc_eq]⟩⟩)
      have hconn : H.Connected := ⟨fun u v ↦ by
        obtain ⟨i, hi⟩ := hsurj u; obtain ⟨j, hj⟩ := hsurj v
        have hi' : H.Reachable (π ⟨0, by omega⟩) u := by
          simpa only [Fin.eta, hi] using hreach0 i.1 i.2
        have hj' : H.Reachable (π ⟨0, by omega⟩) v := by
          simpa only [Fin.eta, hj] using hreach0 j.1 j.2
        exact hi'.symm.trans hj'⟩
      obtain ⟨T, hTH, hT_tree⟩ := hconn.exists_isTree_le
      refine Set.mem_biUnion (Finset.mem_univ π) (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT_tree⟩) ⟨σ, ?_, hcomp⟩)
      rw [treeMapSet_def]
      refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm u).2
        dsimp only [σ]
        rw [← hi]; exact hx.1.1 i
      · obtain ⟨_, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hTH huv
        · simpa [σ, π] using hx.1.2.1 i
        · simpa [σ, π] using hR _ _ (hx.1.2.1 i)
    have hfin_u : ∀ π : Fin n → Fin (r + 1), ∀ T ∈ trees,
        ((fun σ : Fin (r + 1) → α ↦ σ ∘ π) '' treeMapSet T E' R).Finite :=
      fun _ T _ ↦ (treeMapSet_finite T E' R).image _
    have h1 := Set.ncard_le_ncard hcov_r (finite_finset_biUnion Finset.univ _ fun π _ ↦
      finite_finset_biUnion trees _ fun T hT ↦ hfin_u π T hT)
    have h2 : (⋃ π ∈ (Finset.univ : Finset (Fin n → Fin (r + 1))), ⋃ T ∈ trees,
        (fun σ : Fin (r + 1) → α ↦ σ ∘ π) '' treeMapSet T E' R).ncard ≤
        ∑ π : Fin n → Fin (r + 1), ∑ T ∈ trees, (treeMapSet T E' R).ncard := by
      refine (ncard_finset_biUnion_le Finset.univ _ fun π _ ↦
        finite_finset_biUnion trees _ fun T hT ↦ hfin_u π T hT).trans
          (Finset.sum_le_sum fun π _ ↦ ?_)
      exact (ncard_finset_biUnion_le trees _ fun T hT ↦ hfin_u π T hT).trans
        (Finset.sum_le_sum fun T _ ↦ Set.ncard_image_le (treeMapSet_finite T E' R))
    calc ((Dr r).ncard : ℝ)
        ≤ ∑ _π : Fin n → Fin (r + 1), ∑ T ∈ trees, ((treeMapSet T E' R).ncard : ℝ) := by
          exact_mod_cast h1.trans h2
      _ ≤ ∑ _π : Fin n → Fin (r + 1), ∑ _T ∈ trees, B r :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun T hT ↦
            hB hr1 (Finset.mem_Icc.mp hr_mem).2 T (Finset.mem_filter.mp hT).2
      _ = ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * B r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, htrees_card, Nat.cast_pow, Nat.cast_add, Nat.cast_one]; ring
  have hfin_union : (D₀ ∪ ⋃ r ∈ Finset.Icc 1 (n - 2), Dr r).Finite :=
    (hD_fin.subset (Set.sep_subset _ _)).union
      (finite_finset_biUnion _ _ fun _ _ ↦ hD_fin.subset (Set.sep_subset _ _))
  have hnc_cov := Set.ncard_le_ncard hcov hfin_union
  have hnc_un : (D₀ ∪ ⋃ r ∈ Finset.Icc 1 (n - 2), Dr r).ncard ≤
      D₀.ncard + ∑ r ∈ Finset.Icc 1 (n - 2), (Dr r).ncard :=
    (Set.ncard_union_le _ _).trans
      (add_le_add le_rfl (ncard_finset_biUnion_le (Finset.Icc 1 (n - 2)) Dr
        fun _ _ ↦ Set.toFinite _))
  calc (D.ncard : ℝ) ≤ (D₀.ncard : ℝ) + ∑ r ∈ Finset.Icc 1 (n - 2), ((Dr r).ncard : ℝ) := by
        exact_mod_cast hnc_cov.trans hnc_un
    _ ≤ B_one + ∑ r ∈ Finset.Icc 1 (n - 2),
          ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * B r :=
        add_le_add hD₀_le (Finset.sum_le_sum hDr_le)

private def openWalkSet {α : Type*} (E' : Finset α) (R : α → α → Prop) (m : ℕ) (u : α) :
    Set (Fin (m + 1) → α) :=
  {y | (∀ i, y i ∈ E') ∧ y 0 = u ∧ ∀ i : Fin m, R (y i.castSucc) (y i.succ)}

private def walkSet {α : Type*} (E' : Finset α) (R : α → α → Prop) (m : ℕ) (u v : α) :
    Set (Fin (m + 1) → α) :=
  {y | (∀ i, y i ∈ E') ∧ y 0 = u ∧ y (Fin.last m) = v ∧ ∀ i : Fin m, R (y i.castSucc) (y i.succ)}

private lemma ncard_openWalkSet_le {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) {D : ℝ} (hD : 0 ≤ D)
    (hdeg : ∀ x ∈ E', ({z : α | z ∈ E' ∧ R x z}.ncard : ℝ) ≤ D) :
    ∀ (m : ℕ) (u : α), ((openWalkSet E' R m u).ncard : ℝ) ≤ D ^ m
  | 0, u => by
    have hle : (openWalkSet E' R 0 u).ncard ≤ 1 :=
      (Set.ncard_le_one (Set.toFinite _)).mpr fun y₁ hy₁ y₂ hy₂ ↦
        funext fun i ↦ by rw [Fin.eq_zero i, hy₁.2.1, hy₂.2.1]
    exact (Nat.cast_le.mpr hle).trans_eq (by simp)
  | m + 1, u => by
    let π : (Fin (m + 2) → α) → (Fin (m + 1) → α) := fun y i ↦ y i.castSucc
    have hT : ∀ y ∈ openWalkSet E' R (m + 1) u, π y ∈ openWalkSet E' R m u := fun y hy ↦
      ⟨fun i ↦ hy.1 i.castSucc, hy.2.1, fun i ↦ hy.2.2 i.castSucc⟩
    refine (ncard_le_mul_of_proj π hT fun y' hy' ↦ ?_).trans
      ((mul_le_mul_of_nonneg_right (ncard_openWalkSet_le E' R hD hdeg m u) hD).trans_eq
        (pow_succ D m).symm)
    refine (Nat.cast_le.mpr (ncard_le_of_injOn_set (fun y ↦ y (Fin.last (m + 1)))
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_))).trans (hdeg _ (hy'.1 (Fin.last m)))
    · have hr := hy.1.2.2 (Fin.last m)
      have heq_last : y (Fin.last m).castSucc = y' (Fin.last m) := congrFun hy.2 (Fin.last m)
      rw [heq_last, Fin.succ_last] at hr
      exact ⟨hy.1.1 (Fin.last (m + 1)), hr⟩
    · ext i
      refine Fin.lastCases hEq (fun j ↦ (congrFun hy₁.2 j).trans (congrFun hy₂.2 j).symm) i

private lemma ncard_walkSet_one_le {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) (v : α) :
    ((walkSet E' R 1 v v).ncard : ℝ) ≤ 1 := by
  have hle : (walkSet E' R 1 v v).ncard ≤ 1 :=
    (Set.ncard_le_one (Set.toFinite _)).mpr fun y₁ hy₁ y₂ hy₂ ↦ funext fun i ↦ by
      fin_cases i
      · exact hy₁.2.1.trans hy₂.2.1.symm
      · exact hy₁.2.2.1.trans hy₂.2.2.1.symm
  exact_mod_cast hle

private lemma ncard_walkSet_two_le {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) {D : ℝ} (hD : 0 ≤ D)
    (hdeg : ∀ x ∈ E', ({z : α | z ∈ E' ∧ R x z}.ncard : ℝ) ≤ D) (v : α) :
    ((walkSet E' R 2 v v).ncard : ℝ) ≤ D := by
  rcases eq_or_ne (walkSet E' R 2 v v) ∅ with hemp | hne
  · simp [hemp, hD]
  · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hv : v ∈ E' := hy₀.2.1 ▸ hy₀.1 0
    refine (Nat.cast_le.mpr (ncard_le_of_injOn_set (fun y ↦ y 1)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_))).trans (hdeg v hv)
    · have hr := hy.2.2.2 0
      rw [Fin.castSucc_zero, show (0 : Fin 2).succ = 1 from rfl, hy.2.1] at hr
      exact ⟨hy.1 1, hr⟩
    · ext i; fin_cases i
      · exact hy₁.2.1.trans hy₂.2.1.symm
      · exact hEq
      · exact hy₁.2.2.1.trans hy₂.2.2.1.symm

private lemma ncard_walkSet_step_le {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) {D : ℝ} (hD : 0 ≤ D)
    (hdeg : ∀ x ∈ E', ({z : α | z ∈ E' ∧ R x z}.ncard : ℝ) ≤ D)
    (hcom : ∀ u ∈ E', ∀ v ∈ E', u ≠ v → ({z : α | z ∈ E' ∧ R u z ∧ R z v}.ncard : ℝ) ≤ 2)
    (m : ℕ) (v : α) :
    ((walkSet E' R (m + 2) v v).ncard : ℝ) ≤
      D * ((walkSet E' R m v v).ncard : ℝ) + 2 * D ^ m := by
  let S_eq : Set (Fin (m + 3) → α) := {y ∈ walkSet E' R (m + 2) v v | y ⟨m, by omega⟩ = v}
  let S_ne : Set (Fin (m + 3) → α) := {y ∈ walkSet E' R (m + 2) v v | y ⟨m, by omega⟩ ≠ v}
  let π : (Fin (m + 3) → α) → (Fin (m + 1) → α) := fun y i ↦ y ⟨i.1, by omega⟩
  have hS_eq : (S_eq.ncard : ℝ) ≤ ((walkSet E' R m v v).ncard : ℝ) * D := by
    refine ncard_le_mul_of_proj π (S := S_eq) (T := walkSet E' R m v v) (K := D)
      (fun y hy ↦ ⟨fun i ↦ hy.1.1 _, hy.1.2.1, hy.2, fun i ↦ hy.1.2.2.2 ⟨i.1, by omega⟩⟩)
      fun y' hy' ↦ ?_
    have hv : v ∈ E' := hy'.2.2.1 ▸ hy'.1 (Fin.last m)
    refine (Nat.cast_le.mpr (ncard_le_of_injOn_set (fun y ↦ y ⟨m + 1, by omega⟩)
      (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_))).trans (hdeg v hv)
    · have hr := hy.1.1.2.2.2 ⟨m, by omega⟩
      rw [show (⟨m, by omega⟩ : Fin (m + 2)).castSucc = ⟨m, by omega⟩ from rfl,
        show (⟨m, by omega⟩ : Fin (m + 2)).succ = ⟨m + 1, by omega⟩ from rfl, hy.1.2] at hr
      exact ⟨hy.1.1.1 _, hr⟩
    · ext i
      by_cases hi : i.1 ≤ m
      · exact (congrFun hy₁.2 ⟨i.1, by omega⟩).trans (congrFun hy₂.2 ⟨i.1, by omega⟩).symm
      · by_cases hi1 : i.1 = m + 1
        · exact (show i = ⟨m + 1, by omega⟩ from Fin.ext hi1) ▸ hEq
        · have hi_lt : i.1 < m + 3 := i.2
          have hi2 : i = Fin.last (m + 2) := Fin.ext (by simp [Fin.val_last]; omega)
          rw [hi2]; exact hy₁.1.1.2.2.1.trans hy₂.1.1.2.2.1.symm
  have hS_ne : (S_ne.ncard : ℝ) ≤ D ^ m * 2 := by
    let T' : Set (Fin (m + 1) → α) := {y' ∈ openWalkSet E' R m v | y' (Fin.last m) ≠ v}
    have hT'_le : (T'.ncard : ℝ) ≤ D ^ m :=
      (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.sep_subset _ _) (Set.toFinite _))).trans
        (ncard_openWalkSet_le E' R hD hdeg m v)
    have hproj := ncard_le_mul_of_proj π (S := S_ne) (T := T') (K := (2 : ℝ))
      (fun y hy ↦ ⟨⟨fun i ↦ hy.1.1 _, hy.1.2.1, fun i ↦ hy.1.2.2.2 ⟨i.1, by omega⟩⟩, hy.2⟩)
      fun y' hy' ↦ ?_
    · exact hproj.trans (mul_le_mul_of_nonneg_right hT'_le zero_le_two)
    · have hy'_E : y' (Fin.last m) ∈ E' := hy'.1.1 (Fin.last m)
      rcases eq_or_ne {y ∈ S_ne | π y = y'} ∅ with hemp | hne
      · simp [hemp]
      · obtain ⟨y₀, hy₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
        have hv : v ∈ E' := hy₀.1.1.2.2.1 ▸ hy₀.1.1.1 (Fin.last (m + 2))
        refine (Nat.cast_le.mpr (ncard_le_of_injOn_set (fun y ↦ y ⟨m + 1, by omega⟩)
          (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ hEq ↦ ?_))).trans (hcom _ hy'_E v hv hy'.2)
        · have hr1 := hy.1.1.2.2.2 ⟨m, by omega⟩
          have hr2 := hy.1.1.2.2.2 (Fin.last (m + 1))
          have hyl : y ⟨m, by omega⟩ = y' (Fin.last m) := congrFun hy.2 (Fin.last m)
          rw [show (⟨m, by omega⟩ : Fin (m + 2)).castSucc = ⟨m, by omega⟩ from rfl,
            show (⟨m, by omega⟩ : Fin (m + 2)).succ = ⟨m + 1, by omega⟩ from rfl, hyl] at hr1
          rw [show (Fin.last (m + 1)).castSucc = ⟨m + 1, by omega⟩ from rfl,
            Fin.succ_last, hy.1.1.2.2.1] at hr2
          exact ⟨hy.1.1.1 _, hr1, hr2⟩
        · ext i
          by_cases hi : i.1 ≤ m
          · exact (congrFun hy₁.2 ⟨i.1, by omega⟩).trans (congrFun hy₂.2 ⟨i.1, by omega⟩).symm
          · by_cases hi1 : i.1 = m + 1
            · exact (show i = ⟨m + 1, by omega⟩ from Fin.ext hi1) ▸ hEq
            · have hi_lt : i.1 < m + 3 := i.2
              have hi2 : i = Fin.last (m + 2) := Fin.ext (by simp [Fin.val_last]; omega)
              rw [hi2]; exact hy₁.1.1.2.2.1.trans hy₂.1.1.2.2.1.symm
  have hun : walkSet E' R (m + 2) v v ⊆ S_eq ∪ S_ne := fun y hy ↦
    (em (y ⟨m, by omega⟩ = v)).elim (fun h ↦ .inl ⟨hy, h⟩) fun h ↦ .inr ⟨hy, h⟩
  have hnc_le := Set.ncard_le_ncard hun ((Set.toFinite _).union (Set.toFinite _))
  have hsum : (walkSet E' R (m + 2) v v).ncard ≤ S_eq.ncard + S_ne.ncard :=
    hnc_le.trans (Set.ncard_union_le S_eq S_ne)
  calc ((walkSet E' R (m + 2) v v).ncard : ℝ)
      ≤ (S_eq.ncard : ℝ) + (S_ne.ncard : ℝ) := by exact_mod_cast hsum
    _ ≤ ((walkSet E' R m v v).ncard : ℝ) * D + D ^ m * 2 := add_le_add hS_eq hS_ne
    _ = D * ((walkSet E' R m v v).ncard : ℝ) + 2 * D ^ m := by ring

private lemma ncard_walkSet_closed_le {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) {D : ℝ} (hD : 1 ≤ D)
    (hdeg : ∀ x ∈ E', ({z : α | z ∈ E' ∧ R x z}.ncard : ℝ) ≤ D)
    (hcom : ∀ u ∈ E', ∀ v ∈ E', u ≠ v → ({z : α | z ∈ E' ∧ R u z ∧ R z v}.ncard : ℝ) ≤ 2) :
    ∀ (m : ℕ), 3 ≤ m → ∀ (v : α), ((walkSet E' R m v v).ncard : ℝ) ≤ (m : ℝ) * D ^ (m - 2)
  | 0, hm, _ => by omega
  | 1, hm, _ => by omega
  | 2, hm, _ => by omega
  | 3, _, v => by
    have hstep := ncard_walkSet_step_le E' R (zero_le_one.trans hD) hdeg hcom 1 v
    have h1 := ncard_walkSet_one_le E' R v
    calc ((walkSet E' R 3 v v).ncard : ℝ)
        ≤ D * ((walkSet E' R 1 v v).ncard : ℝ) + 2 * D ^ 1 := hstep
      _ ≤ D * 1 + 2 * D := by gcongr; simp
      _ = (3 : ℝ) * D ^ (3 - 2) := by simp; ring
  | 4, _, v => by
    have hstep := ncard_walkSet_step_le E' R (zero_le_one.trans hD) hdeg hcom 2 v
    have h2 := ncard_walkSet_two_le E' R (zero_le_one.trans hD) hdeg v
    calc ((walkSet E' R 4 v v).ncard : ℝ)
        ≤ D * ((walkSet E' R 2 v v).ncard : ℝ) + 2 * D ^ 2 := hstep
      _ ≤ D * D + 2 * D ^ 2 := by gcongr
      _ = 3 * D ^ 2 := by ring
      _ ≤ (4 : ℝ) * D ^ (4 - 2) := by norm_num; gcongr; linarith
  | m + 5, _, v => by
    have hih := ncard_walkSet_closed_le E' R hD hdeg hcom (m + 3) (by omega) v
    have hstep := ncard_walkSet_step_le E' R (zero_le_one.trans hD) hdeg hcom (m + 3) v
    have hpow_le : D ^ (m + 2) ≤ D ^ (m + 3) := by
      rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans hD) (m + 2)) hD
    calc ((walkSet E' R (m + 5) v v).ncard : ℝ)
        ≤ D * ((walkSet E' R (m + 3) v v).ncard : ℝ) + 2 * D ^ (m + 3) := hstep
      _ ≤ D * (((m + 3 : ℕ) : ℝ) * D ^ (m + 3 - 2)) + 2 * D ^ (m + 3) := by gcongr
      _ = ((m + 3 : ℕ) : ℝ) * D ^ (m + 2) + 2 * D ^ (m + 3) := by
          rw [show m + 3 - 2 = m + 1 by omega, mul_left_comm, ← pow_succ']
      _ ≤ ((m + 3 : ℕ) : ℝ) * D ^ (m + 3) + 2 * D ^ (m + 3) := by gcongr
      _ = ((m + 5 : ℕ) : ℝ) * D ^ (m + 5 - 2) := by
          rw [show m + 5 - 2 = m + 3 by omega]; push_cast; ring

private lemma degenCycle_walk_bound_generic {α : Type*} [Finite α]
    (E' : Finset α) (R : α → α → Prop) {n : ℕ} (hn : 5 ≤ n)
    {D L : ℝ} (hD : 1 ≤ D)
    (hdeg : ∀ x ∈ E', ({z : α | z ∈ E' ∧ R x z}.ncard : ℝ) ≤ D)
    (hcom : ∀ u ∈ E', ∀ v ∈ E', u ≠ v → ({z : α | z ∈ E' ∧ R u z ∧ R z v}.ncard : ℝ) ≤ 2)
    (hloop : ({v : α | v ∈ E' ∧ R v v}.ncard : ℝ) ≤ L) :
    ({x : Fin n → α | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
        ¬Function.Injective x}.ncard : ℝ) ≤
      (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
        (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3) := by
  classical
  let Dset : Set (Fin n → α) :=
    {x | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧ ¬Function.Injective x}
  let Slice (a : ℕ) (s : Fin n) : Set (Fin n → α) :=
    {x | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧ x s = x (cycShift s a)}
  have hcov : Dset ⊆
      ⋃ a ∈ Finset.Icc 1 (n / 2), ⋃ s ∈ (Finset.univ : Finset (Fin n)), Slice a s := by
    intro x hx
    obtain ⟨i, j, hij_x, hij⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      by_contra h; push Not at h; exact hx.2.2 fun i j hEq ↦ h i j hEq
    obtain ⟨a, ha, hsh | hsh⟩ := exists_cycShift_le_half_of_ne hij
    · exact Set.mem_biUnion ha
        (Set.mem_biUnion (Finset.mem_univ i) ⟨hx.1, hx.2.1, hsh ▸ hij_x⟩)
    · exact Set.mem_biUnion ha
        (Set.mem_biUnion (Finset.mem_univ j) ⟨hx.1, hx.2.1, hsh ▸ hij_x.symm⟩)
  have hslice_le : ∀ a ∈ Finset.Icc 1 (n / 2), ∀ s : Fin n,
      ((Slice a s).ncard : ℝ) ≤
        if a = 1 then L * (((n - 1 : ℕ) : ℝ) * D ^ (n - 3))
        else (E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3)) := by
    intro a ha s
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have ha_half : a ≤ n / 2 := (Finset.mem_Icc.mp ha).2
    have hna3 : 3 ≤ n - a := by omega
    let Vset : Set α := if a = 1 then {v : α | v ∈ E' ∧ R v v} else (E' : Set α)
    let πs : (Fin n → α) → α := fun x ↦ x s
    have hproj : ∀ x ∈ Slice a s, πs x ∈ Vset := fun x hx ↦ by
      dsimp only [Vset]; by_cases h1 : a = 1
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]; refine ⟨hx.1 s, ?_⟩
        have hr := hx.2.1 s
        have hsh : cycSucc s = cycShift s 1 := by ext; simp [cycShift, val_cycSucc]
        have hxs : x (cycShift s 1) = x s := by simpa [h1] using hx.2.2.symm
        rw [hsh, hxs] at hr; exact hr
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]; exact hx.1 s
    have hfib : ∀ v ∈ Vset, ({x ∈ Slice a s | πs x = v}.ncard : ℝ) ≤
        ((walkSet E' R a v v).ncard : ℝ) * ((walkSet E' R (n - a) v v).ncard : ℝ) := by
      intro v _
      let Φ : (Fin n → α) → (Fin (a + 1) → α) × (Fin (n - a + 1) → α) := fun x ↦
        (fun k ↦ x (cycShift s k.1), fun k ↦ x (cycShift s (a + k.1)))
      have hinj := ncard_le_of_injOn_set Φ (S := {x ∈ Slice a s | πs x = v})
        (T := walkSet E' R a v v ×ˢ walkSet E' R (n - a) v v)
        (fun x hx ↦ by
          refine ⟨⟨fun k ↦ hx.1.1 _, ?_, ?_, fun k ↦ ?_⟩,
            ⟨fun k ↦ hx.1.1 _, ?_, ?_, fun k ↦ ?_⟩⟩
          · dsimp only [Φ]; rw [Fin.val_zero, cycShift_zero]; exact hx.2
          · dsimp only [Φ]; rw [Fin.val_last, ← hx.1.2.2]; exact hx.2
          · dsimp only [Φ]; rw [Fin.val_succ, cycShift_succ]; exact hx.1.2.1 _
          · dsimp only [Φ]; rw [Fin.val_zero, add_zero, ← hx.1.2.2]; exact hx.2
          · dsimp only [Φ]; rw [Fin.val_last, show a + (n - a) = n by omega, cycShift_self]
            exact hx.2
          · dsimp only [Φ]; rw [Fin.val_succ, ← add_assoc, cycShift_succ]; exact hx.1.2.1 _)
        (fun x₁ _ x₂ _ hEq ↦ by
          ext j
          set d : ℕ := (j.1 + n - s.1) % n
          have hd_lt : d < n := Nat.mod_lt _ s.pos
          have hdj : cycShift s d = j := cycShift_mod_sub s j
          by_cases hda : d ≤ a
          · have h1 := congrFun (congrArg Prod.fst hEq) ⟨d, Nat.lt_succ_of_le hda⟩
            simpa only [Φ, hdj] using h1
          · have h2 := congrFun (congrArg Prod.snd hEq) ⟨d - a, by omega⟩
            simpa only [Φ, show a + (d - a) = d by omega, hdj] using h2)
      have hprod_nc : (walkSet E' R a v v ×ˢ walkSet E' R (n - a) v v).ncard =
          (walkSet E' R a v v).ncard * (walkSet E' R (n - a) v v).ncard := by
        have hf1 := Set.toFinite (walkSet E' R a v v)
        have hf2 := Set.toFinite (walkSet E' R (n - a) v v)
        rw [← hf1.coe_toFinset, ← hf2.coe_toFinset, ← Finset.coe_product, Set.ncard_coe_finset,
          Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_product]
      rw [hprod_nc] at hinj
      exact_mod_cast hinj
    have hprod_le : ∀ v ∈ Vset, ((walkSet E' R a v v).ncard : ℝ) *
        ((walkSet E' R (n - a) v v).ncard : ℝ) ≤
        if a = 1 then ((n - 1 : ℕ) : ℝ) * D ^ (n - 3)
        else (n : ℝ) ^ 2 * D ^ (n - 3) := by
      intro v _
      have hb_na := ncard_walkSet_closed_le E' R hD hdeg hcom (n - a) hna3 v
      by_cases h1 : a = 1
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]; subst h1
        have ha_one := ncard_walkSet_one_le E' R v
        rw [show n - 1 - 2 = n - 3 by omega] at hb_na
        calc ((walkSet E' R 1 v v).ncard : ℝ) * ((walkSet E' R (n - 1) v v).ncard : ℝ)
            ≤ 1 * (((n - 1 : ℕ) : ℝ) * D ^ (n - 3)) := by gcongr
          _ = ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) := one_mul _
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1]
        have hna_exp : D ^ (n - a - 2) ≤ D ^ (n - 3) := pow_le_pow_right₀ hD (by omega)
        have hna_n : ((n - a : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n a
        rcases (by omega : a = 2 ∨ 3 ≤ a) with ha2 | ha3
        · subst ha2
          have ha_two := ncard_walkSet_two_le E' R (zero_le_one.trans hD) hdeg v
          rw [show n - 2 - 2 = n - 4 by omega] at hb_na
          have hexp : D * D ^ (n - 4) = D ^ (n - 3) := by
            conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n - 3), pow_succ']
            congr 2
          calc ((walkSet E' R 2 v v).ncard : ℝ) * ((walkSet E' R (n - 2) v v).ncard : ℝ)
              ≤ D * (((n - 2 : ℕ) : ℝ) * D ^ (n - 4)) := by gcongr
            _ = ((n - 2 : ℕ) : ℝ) * (D * D ^ (n - 4)) := by ring
            _ ≤ (n : ℝ) ^ 2 * D ^ (n - 3) := by
                rw [hexp]; gcongr; nlinarith [show (5 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
        · have ha_three := ncard_walkSet_closed_le E' R hD hdeg hcom a ha3 v
          have hsum_exp : D ^ (a - 2) * D ^ (n - a - 2) ≤ D ^ (n - 3) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hD (by omega)
          calc ((walkSet E' R a v v).ncard : ℝ) * ((walkSet E' R (n - a) v v).ncard : ℝ)
              ≤ ((a : ℝ) * D ^ (a - 2)) * (((n - a : ℕ) : ℝ) * D ^ (n - a - 2)) := by gcongr
            _ = ((a : ℝ) * ((n - a : ℕ) : ℝ)) * (D ^ (a - 2) * D ^ (n - a - 2)) := by ring
            _ ≤ ((n : ℝ) * (n : ℝ)) * D ^ (n - 3) := by
                gcongr; exact_mod_cast (by omega : a ≤ n)
            _ = (n : ℝ) ^ 2 * D ^ (n - 3) := by ring
    have hnc_m := ncard_le_mul_of_proj πs hproj fun v hv ↦
      (hfib v hv).trans (hprod_le v hv)
    by_cases h1 : a = 1
    · simp only [h1, ↓reduceIte] at hnc_m ⊢
      have hV : (Vset.ncard : ℝ) ≤ L := by
        dsimp only [Vset]
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc]
        exact hloop
      exact hnc_m.trans (mul_le_mul_of_nonneg_right hV (by positivity))
    · simp only [h1, ↓reduceIte] at hnc_m ⊢
      have hV : (Vset.ncard : ℝ) ≤ (E'.card : ℝ) := by
        dsimp only [Vset]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1, Set.ncard_coe_finset]
      exact hnc_m.trans (mul_le_mul_of_nonneg_right hV (by positivity))
  have hcov_nc := Set.ncard_le_ncard hcov (finite_finset_biUnion _ _ fun _ _ ↦
    finite_finset_biUnion _ _ fun _ _ ↦ Set.toFinite _)
  have hsum_le : (Dset.ncard : ℝ) ≤ ∑ a ∈ Finset.Icc 1 (n / 2), ∑ s : Fin n,
      ((Slice a s).ncard : ℝ) := by
    refine (Nat.cast_le.mpr (hcov_nc.trans (ncard_finset_biUnion_le _ _ fun _ _ ↦
      finite_finset_biUnion _ _ fun _ _ ↦ Set.toFinite _))).trans ?_
    push_cast
    exact Finset.sum_le_sum fun a _ ↦ by
      exact_mod_cast ncard_finset_biUnion_le Finset.univ (Slice a) fun _ _ ↦ Set.toFinite _
  have hsplit : Finset.Icc 1 (n / 2) = insert 1 (Finset.Icc 2 (n / 2)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  calc (Dset.ncard : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 (n / 2), ∑ s : Fin n, ((Slice a s).ncard : ℝ) := hsum_le
    _ ≤ ∑ a ∈ Finset.Icc 1 (n / 2), ∑ _s : Fin n,
          if a = 1 then L * (((n - 1 : ℕ) : ℝ) * D ^ (n - 3))
          else (E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3)) :=
        Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun s _ ↦ hslice_le a ha s
    _ = (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
          (((Finset.Icc 2 (n / 2)).card : ℝ) * (n : ℝ)) * (E'.card : ℝ) *
            ((n : ℝ) ^ 2 * D ^ (n - 3)) := by
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hrest : ∑ a ∈ Finset.Icc 2 (n / 2),
            (n : ℝ) * (if a = 1 then L * (((n - 1 : ℕ) : ℝ) * D ^ (n - 3))
              else (E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3))) =
            ((Finset.Icc 2 (n / 2)).card : ℝ) *
              ((n : ℝ) * ((E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3)))) := by
          have heq : ∑ a ∈ Finset.Icc 2 (n / 2),
              (n : ℝ) * (if a = 1 then L * (((n - 1 : ℕ) : ℝ) * D ^ (n - 3))
                else (E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3))) =
              ∑ _a ∈ Finset.Icc 2 (n / 2),
                (n : ℝ) * ((E'.card : ℝ) * ((n : ℝ) ^ 2 * D ^ (n - 3))) :=
            Finset.sum_congr rfl fun a ha ↦ by
              have ha2 : a ≠ 1 := by have := (Finset.mem_Icc.mp ha).1; omega
              simp [ha2]
          rw [heq, Finset.sum_const, nsmul_eq_mul]
        rw [hrest]; ring
    _ ≤ (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
          (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3) := by
        have hcard_icc : ((Finset.Icc 2 (n / 2)).card : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (by rw [Nat.card_Icc]; omega : (Finset.Icc 2 (n / 2)).card ≤ n)
        have hE'nn : 0 ≤ (E'.card : ℝ) := Nat.cast_nonneg _
        have hDnn : 0 ≤ D ^ (n - 3) := pow_nonneg (zero_le_one.trans hD) (n - 3)
        calc (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
              ((Finset.Icc 2 (n / 2)).card : ℝ) * (n : ℝ) * (E'.card : ℝ) *
                ((n : ℝ) ^ 2 * D ^ (n - 3))
            = (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
              ((Finset.Icc 2 (n / 2)).card : ℝ) * (n : ℝ) ^ 3 * (E'.card : ℝ) * D ^ (n - 3) := by
                ring
          _ ≤ (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
              (n : ℝ) * (n : ℝ) ^ 3 * (E'.card : ℝ) * D ^ (n - 3) := by gcongr
          _ = (n : ℝ) * L * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
              (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3) := by ring

end GenericDegenerateBounds

/-! ### 4. Public degenerate cycle bounds for distance and dot-product graphs -/

section PublicDegenerateBounds

private lemma epsExp_pos_of_four_le {n : ℕ} (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ) :
    0 < epsExp n δ := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < 2 / ((n : ℝ) - 1) := div_pos zero_lt_two (by linarith)
  exact hpos.trans (epsExp_gt_two_div hn hδ0)

private lemma degenCycle_tree_core {F : Type*} [Field F] [Fintype F]
    {d n : ℕ} (hd : 3 ≤ d) (hn : 4 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ))
    {R : (Fin d → F) → (Fin d → F) → Prop} (hR : ∀ x y, R x y → R y x)
    (E E' : Finset (Fin d → F))
    (hE'E : E' ⊆ E) (hE : (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ))
    (hTree : ∀ {r : ℕ}, 1 ≤ r → r ≤ n - 2 →
      ∀ (T : SimpleGraph (Fin (r + 1))), T.IsTree →
        4 * (3 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ (E.card : ℝ) →
        ((treeMapSet T E' R).ncard : ℝ) ≤
          2 * ((E.card : ℝ) ^ (r + 1) / (Fintype.card F : ℝ) ^ r))
    (hq_tree : (Fintype.card F : ℝ) ^ (-(epsExp n δ / 2)) ≤ 1 / (4 * (3 : ℝ) ^ (n - 2))) :
    ({x : Fin n → Fin d → F | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
        ¬Function.Injective x}.ncard : ℝ) ≤
      (1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) *
        ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
        (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
  set q : ℝ := (Fintype.card F : ℝ); set M : ℝ := (E.card : ℝ)
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have heps_pos : 0 < epsExp n δ := epsExp_pos_of_four_le hn hδ0
  have hM_ge_q : q ≤ M := by
    have hexp : 1 ≤ sizeThresholdExp d n δ := by
      rw [sizeThresholdExp_eq_add_half_epsExp]
      have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ sizeThresholdExp d n δ := Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ ≤ M := hE
  have hM_pos : 0 < M := lt_of_lt_of_le hq_pos hM_ge_q
  have hq_thr : ∀ {r : ℕ}, 1 ≤ r → r ≤ n - 2 →
      4 * (3 : ℝ) ^ r * q ^ (((d : ℝ) + 1) / 2) ≤ M := by
    intro r _ hr2
    have h43 : 4 * (3 : ℝ) ^ r ≤ q ^ (epsExp n δ / 2) := by
      have h1 : (4 * (3 : ℝ) ^ r) ≤ 4 * (3 : ℝ) ^ (n - 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hr2) (by norm_num)
      have h2 : 4 * (3 : ℝ) ^ (n - 2) ≤ q ^ (epsExp n δ / 2) := by
        have hpos := Real.rpow_pos_of_pos hq_pos (epsExp n δ / 2)
        have hq' := hq_tree
        rw [Real.rpow_neg hq_pos.le, ← one_div, one_div_le_one_div hpos (by positivity)] at hq'
        exact hq'
      exact h1.trans h2
    calc 4 * (3 : ℝ) ^ r * q ^ (((d : ℝ) + 1) / 2)
        ≤ q ^ (epsExp n δ / 2) * q ^ (((d : ℝ) + 1) / 2) := by gcongr
      _ = q ^ sizeThresholdExp d n δ := by
          rw [← Real.rpow_add hq_pos, sizeThresholdExp_eq_add_half_epsExp]; congr 1; ring
      _ ≤ M := hE
  have hloop : ({v : Fin d → F | v ∈ E' ∧ R v v}.ncard : ℝ) ≤ M := by
    have hsub : {v : Fin d → F | v ∈ E' ∧ R v v} ⊆ (E' : Set (Fin d → F)) := fun _ hv ↦ hv.1
    calc ({v : Fin d → F | v ∈ E' ∧ R v v}.ncard : ℝ)
        ≤ ((E' : Set (Fin d → F)).ncard : ℝ) := by
          exact_mod_cast Set.ncard_le_ncard hsub E'.finite_toSet
      _ = (E'.card : ℝ) := by rw [Set.ncard_coe_finset]
      _ ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_le_card hE'E
  have hgen := degenCycle_tree_bound_generic hR E' hn hloop
    (fun r ↦ 2 * (M ^ (r + 1) / q ^ r))
    fun hr1 hr2 T hT ↦ hTree hr1 hr2 T hT (hq_thr hr1 hr2)
  have hq2M : q ^ 2 / M ≤ q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
    rw [div_le_iff₀ hM_pos]
    calc q ^ 2 = q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) * q ^ sizeThresholdExp d n δ := by
          rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos, sizeThresholdExp_eq_add_half_epsExp]
          congr 1; ring
      _ ≤ q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) * M := by gcongr
  have hterm_le : ∀ {r : ℕ}, 0 ≤ r → r ≤ n - 2 →
      M ^ (r + 1) / q ^ r ≤
        (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
    intro r _ hr2
    have hpow_le : (q / M) ^ (n - 1 - r) ≤ q / M := by
      have hqm1 : q / M ≤ 1 := (div_le_one hM_pos).mpr hM_ge_q
      have h1_le : 1 ≤ n - 1 - r := by omega
      calc (q / M) ^ (n - 1 - r) ≤ (q / M) ^ 1 := pow_le_pow_of_le_one (by positivity) hqm1 h1_le
        _ = q / M := pow_one _
    have hid : M ^ (r + 1) / q ^ r = (M ^ n / q ^ n) * ((q / M) ^ (n - 1 - r) * q) := by
      have hM_eq : M ^ n = M ^ (r + 1) * M ^ (n - 1 - r) := by
        rw [← pow_add, show r + 1 + (n - 1 - r) = n by omega]
      have hq_eq : q ^ n = q ^ r * q ^ (n - 1 - r) * q := by
        rw [← pow_add, ← pow_succ, show r + (n - 1 - r) + 1 = n by omega]
      rw [div_pow, hM_eq, hq_eq]
      field_simp [hM_pos.ne', hq_pos.ne']
    rw [hid]
    calc (M ^ n / q ^ n) * ((q / M) ^ (n - 1 - r) * q)
        ≤ (M ^ n / q ^ n) * ((q / M) * q) := by gcongr
      _ = (M ^ n / q ^ n) * (q ^ 2 / M) := by ring
      _ ≤ (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by gcongr
  have hbase := hterm_le (r := 0) le_rfl (by omega)
  simp only [zero_add, pow_one, pow_zero, div_one] at hbase
  calc ({x : Fin n → Fin d → F | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
          ¬Function.Injective x}.ncard : ℝ)
      ≤ M + ∑ r ∈ Finset.Icc 1 (n - 2),
          ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * (2 * (M ^ (r + 1) / q ^ r)) := hgen
    _ ≤ (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) +
          ∑ r ∈ Finset.Icc 1 (n - 2),
            (2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) *
              ((M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2)) := by
        refine add_le_add hbase (Finset.sum_le_sum fun r hr ↦ ?_)
        have htr := hterm_le (Nat.zero_le r) (Finset.mem_Icc.mp hr).2
        calc ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1)) * (2 * (M ^ (r + 1) / q ^ r))
            = (2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) * (M ^ (r + 1) / q ^ r) := by ring
          _ ≤ _ := by gcongr
    _ = (1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) *
          (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
        rw [← Finset.sum_mul]; ring

/-- Spanning-tree degenerate cycle bound for `prunedDistSet E t 3` in dimension `3 ≤ d`:
controls `degenDistCycleCount (prunedDistSet E t 3) t n` by
`O_n(1) * (|E|^n / |F|^n) * |F|^(-(d-3)/2 - epsExp n δ / 2)` for sufficiently large `|F|`. -/
theorem degenDistCycleCount_pruned3_tree_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ}, 3 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        (degenDistCycleCount (prunedDistSet E t 3) t n : ℝ) ≤
          (1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) *
            ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
  have heps_pos : 0 < epsExp n δ / 2 := div_pos (epsExp_pos_of_four_le hn hδ0) zero_lt_two
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := exists_nat_rpow_neg_le heps_pos
    (show (0 : ℝ) < 1 / (4 * (3 : ℝ) ^ (n - 2)) by positivity)
  refine ⟨Q₀, hQ₀2, fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ₀2.trans hq
  have h := degenCycle_tree_core hd hn hδ0 hq2 (R := fun x y ↦ sqDist x y = t)
    (fun _ _ h ↦ by rwa [sqDist_comm])
    E (prunedDistSet E t 3) (prunedDistSet_subset E t 3) hE
    (fun {r} hr1 _ T hT hEth ↦ by
      rw [treeMapSet_def, ← distTreeMapCount_def]
      exact distTreeMapCount_pruned3_le_two_mul hr1 (Nat.card_fin (r + 1)) hT (by omega) hchar ht
        E hEth)
    (hQ₀ (Fintype.card F) hq)
  rw [degenDistCycleCount_def]
  simp_rw [isDistCycleTuple_def, and_assoc]
  exact h

/-- Spanning-tree degenerate cycle bound for `prunedProdSet E t 3` in dimension `3 ≤ d`:
controls `degenProdCycleCount (prunedProdSet E t 3) t n` by
`O_n(1) * (|E|^n / |F|^n) * |F|^(-(d-3)/2 - epsExp n δ / 2)` for sufficiently large `|F|`. -/
theorem degenProdCycleCount_pruned3_tree_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {d : ℕ}, 3 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        (degenProdCycleCount (prunedProdSet E t 3) t n : ℝ) ≤
          (1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))) *
            ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := by
  have heps_pos : 0 < epsExp n δ / 2 := div_pos (epsExp_pos_of_four_le hn hδ0) zero_lt_two
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := exists_nat_rpow_neg_le heps_pos
    (show (0 : ℝ) < 1 / (4 * (3 : ℝ) ^ (n - 2)) by positivity)
  refine ⟨Q₀, hQ₀2, fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ₀2.trans hq
  have h := degenCycle_tree_core hd hn hδ0 hq2 (R := fun x y ↦ x ⬝ᵥ y = t)
    (fun _ _ h ↦ by rwa [dotProduct_comm])
    E (prunedProdSet E t 3) (prunedProdSet_subset E t 3) hE
    (fun {r} hr1 _ T hT hEth ↦ by
      rw [treeMapSet_def, ← prodTreeMapCount_def]
      exact prodTreeMapCount_pruned3_le_two_mul hr1 (Nat.card_fin (r + 1)) hT ht E hEth)
    (hQ₀ (Fintype.card F) hq)
  rw [degenProdCycleCount_def]
  simp_rw [isProdCycleTuple_def, and_assoc]
  exact h

private lemma degenCycle_two_dim_core {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (hn : 5 ≤ n) {δ : ℝ} (hδ0 : 0 < δ)
    (hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ))
    {R : (Fin 2 → F) → (Fin 2 → F) → Prop} (E E' : Finset (Fin 2 → F))
    (hE'E : E' ⊆ E) (hE : (Fintype.card F : ℝ) ^ sizeThresholdExp 2 n δ ≤ (E.card : ℝ))
    (hdeg : ∀ x ∈ E', ({z : Fin 2 → F | z ∈ E' ∧ R x z}.ncard : ℝ) ≤
      3 * ((E.card : ℝ) / (Fintype.card F : ℝ)))
    (hcom : ∀ u ∈ E', ∀ v ∈ E', u ≠ v →
      ({z : Fin 2 → F | z ∈ E' ∧ R u z ∧ R z v}.ncard : ℝ) ≤ 2)
    (hloop : ({v : Fin 2 → F | v ∈ E' ∧ R v v}.ncard : ℝ) ≤ 2 * (Fintype.card F : ℝ))
    (hq_2d : (Fintype.card F : ℝ) ^ (-(epsExp n δ - (((n : ℝ) / 2 - 1) * δ))) ≤
      1 / ((2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3))) :
    ({x : Fin n → Fin 2 → F | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
        ¬Function.Injective x}.ncard : ℝ) ≤
      ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
        (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  set q : ℝ := (Fintype.card F : ℝ); set M : ℝ := (E.card : ℝ)
  set D : ℝ := 3 * (M / q)
  have hq_pos : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  have heps_pos : 0 < epsExp n δ := epsExp_pos_of_four_le (by omega) hδ0
  have hM_lb : q ^ ((3 + epsExp n δ) / 2) ≤ M := by
    simpa only [sizeThresholdExp_eq_add_half_epsExp, Nat.cast_ofNat, show (2 : ℝ) + 1 = 3 by ring]
      using hE
  have hM_ge_q : q ≤ M := by
    have hexp : (1 : ℝ) ≤ (3 + epsExp n δ) / 2 := by linarith
    calc q = q ^ (1 : ℝ) := (Real.rpow_one q).symm
      _ ≤ q ^ ((3 + epsExp n δ) / 2) := Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ ≤ M := hM_lb
  have hM_pos : 0 < M := lt_of_lt_of_le hq_pos hM_ge_q
  have hD : 1 ≤ D := by
    have h1 : 1 ≤ M / q := (one_le_div hq_pos).mpr hM_ge_q
    dsimp only [D]; linarith
  have hwalk := degenCycle_walk_bound_generic E' R hn hD hdeg hcom hloop
  have hE'M : (E'.card : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast Finset.card_le_card hE'E
  have hq3M2 : q ^ 3 / M ^ 2 ≤ q ^ (-epsExp n δ) := by
    rw [div_le_iff₀ (sq_pos_of_pos hM_pos)]
    have hpow2 : q ^ (3 + epsExp n δ) ≤ M ^ 2 := by
      have h2 := pow_le_pow_left₀ (Real.rpow_nonneg hq_pos.le _) hM_lb 2
      rwa [← Real.rpow_natCast (q ^ _) 2, ← Real.rpow_mul hq_pos.le,
        show ((3 + epsExp n δ) / 2) * ((2 : ℕ) : ℝ) = 3 + epsExp n δ by push_cast; ring] at h2
    calc q ^ 3 = q ^ (-epsExp n δ) * q ^ (3 + epsExp n δ) := by
          rw [← Real.rpow_natCast q 3, ← Real.rpow_add hq_pos]; congr 1; ring
      _ ≤ q ^ (-epsExp n δ) * M ^ 2 := by gcongr
  have hq4M3 : q ^ 4 / M ^ 3 ≤ q ^ (-epsExp n δ) := by
    have h1 : q ^ 4 / M ^ 3 = (q / M) * (q ^ 3 / M ^ 2) := by ring
    have hqm : q / M ≤ 1 := (div_le_one hM_pos).mpr hM_ge_q
    rw [h1]
    calc (q / M) * (q ^ 3 / M ^ 2) ≤ 1 * (q ^ 3 / M ^ 2) := by gcongr
      _ = q ^ 3 / M ^ 2 := one_mul _
      _ ≤ q ^ (-epsExp n δ) := hq3M2
  have hD_pow : D ^ (n - 3) = (3 : ℝ) ^ (n - 3) * (M ^ (n - 3) / q ^ (n - 3)) := by
    dsimp only [D]; rw [mul_pow, div_pow]
  have hM_id1 : q * (M ^ (n - 3) / q ^ (n - 3)) = (M ^ n / q ^ n) * (q ^ 4 / M ^ 3) := by
    have hMn : M ^ n = M ^ (n - 3) * M ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hqn : q ^ n = q ^ (n - 3) * q ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hMn, hqn]; field_simp [hM_pos.ne', hq_pos.ne']
  have hM_id2 : M * (M ^ (n - 3) / q ^ (n - 3)) = (M ^ n / q ^ n) * (q ^ 3 / M ^ 2) := by
    have hMn : M ^ n = M ^ (n - 3) * M ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    have hqn : q ^ n = q ^ (n - 3) * q ^ 3 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hMn, hqn]; field_simp [hM_pos.ne', hq_pos.ne']
  have hterm1 : (n : ℝ) * (2 * q) * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) ≤
      (2 * (n : ℝ) ^ 2 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * q ^ (-epsExp n δ)) := by
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc (n : ℝ) * (2 * q) * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3)
        ≤ (n : ℝ) * (2 * q) * (n : ℝ) * D ^ (n - 3) := by gcongr
      _ = 2 * (n : ℝ) ^ 2 * (3 : ℝ) ^ (n - 3) * (q * (M ^ (n - 3) / q ^ (n - 3))) := by
          rw [hD_pow]; ring
      _ = (2 * (n : ℝ) ^ 2 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * (q ^ 4 / M ^ 3)) := by
          rw [hM_id1]
      _ ≤ _ := by gcongr
  have hterm2 : (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3) ≤
      ((n : ℝ) ^ 4 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * q ^ (-epsExp n δ)) := by
    calc (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3)
        ≤ (n : ℝ) ^ 4 * M * D ^ (n - 3) := by gcongr
      _ = (n : ℝ) ^ 4 * (3 : ℝ) ^ (n - 3) * (M * (M ^ (n - 3) / q ^ (n - 3))) := by
          rw [hD_pow]; ring
      _ = ((n : ℝ) ^ 4 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * (q ^ 3 / M ^ 2)) := by
          rw [hM_id2]
      _ ≤ _ := by gcongr
  have hcoef : ((2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3)) * q ^ (-epsExp n δ) ≤
      q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
    have hsplit : q ^ (-epsExp n δ) =
        q ^ (-(epsExp n δ - (((n : ℝ) / 2 - 1) * δ))) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
      rw [← Real.rpow_add hq_pos]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq_2d (by positivity)) (by positivity)).trans ?_
    have hne : (2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3) ≠ 0 := by positivity
    rw [mul_one_div_cancel hne, one_mul]
  calc ({x : Fin n → Fin 2 → F | (∀ i, x i ∈ E') ∧ (∀ i, R (x i) (x (cycSucc i))) ∧
          ¬Function.Injective x}.ncard : ℝ)
      ≤ (n : ℝ) * (2 * q) * ((n - 1 : ℕ) : ℝ) * D ^ (n - 3) +
          (n : ℝ) ^ 4 * (E'.card : ℝ) * D ^ (n - 3) := hwalk
    _ ≤ (2 * (n : ℝ) ^ 2 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * q ^ (-epsExp n δ)) +
          ((n : ℝ) ^ 4 * (3 : ℝ) ^ (n - 3)) * ((M ^ n / q ^ n) * q ^ (-epsExp n δ)) :=
        add_le_add hterm1 hterm2
    _ = (M ^ n / q ^ n) *
          (((2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3)) * q ^ (-epsExp n δ)) := by ring
    _ ≤ (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by gcongr

/-- Dimension-`2` degenerate distance cycle bound for `prunedDistSet E t 3` (`5 ≤ n`). -/
theorem degenDistCycleCount_pruned3_two_dim_le (n : ℕ) (hn : 5 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin 2 → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp 2 n δ ≤ (E.card : ℝ) →
        (degenDistCycleCount (prunedDistSet E t 3) t n : ℝ) ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  have hgap : 0 < epsExp n δ - (((n : ℝ) / 2 - 1) * δ) :=
    sub_pos.mpr (half_sub_one_mul_delta_lt_epsExp (by omega) hδ0 hδ1)
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := exists_nat_rpow_neg_le hgap
    (show (0 : ℝ) < 1 / ((2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3)) by positivity)
  refine ⟨Q₀, hQ₀2, fun {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ₀2.trans hq
  have hcom : ∀ u ∈ prunedDistSet E t 3, ∀ v ∈ prunedDistSet E t 3, u ≠ v →
      ({z : Fin 2 → F | z ∈ prunedDistSet E t 3 ∧ sqDist u z = t ∧ sqDist z v = t}.ncard : ℝ) ≤
        2 := by
    intro u _ v _ huv
    have hsub :
        ({z : Fin 2 → F | z ∈ prunedDistSet E t 3 ∧ sqDist u z = t ∧ sqDist z v = t} :
            Set (Fin 2 → F)) ⊆
          {z : Fin 2 → F | sqDist u z = t ∧ sqDist z v = t} := fun _ hz ↦ hz.2
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (distCommonNeighbor_ncard_le_two hchar ht huv)
    exact_mod_cast hle
  have hloop : ({v : Fin 2 → F | v ∈ prunedDistSet E t 3 ∧ sqDist v v = t}.ncard : ℝ) ≤
      2 * (Fintype.card F : ℝ) := by
    have hemp : {v : Fin 2 → F | v ∈ prunedDistSet E t 3 ∧ sqDist v v = t} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun v hv ↦ ht (by simpa [sqDist_self] using hv.2.symm)
    rw [hemp, Set.ncard_empty, Nat.cast_zero]; positivity
  have h := degenCycle_two_dim_core hn hδ0 hq2 (R := fun x y ↦ sqDist x y = t)
    E (prunedDistSet E t 3) (prunedDistSet_subset E t 3) hE
    (ncard_prunedDistSet_neighbor_le E t 3) hcom hloop (hQ₀ (Fintype.card F) hq)
  rw [degenDistCycleCount_def]; simp_rw [isDistCycleTuple_def, and_assoc]; exact h

/-- Dimension-`2` degenerate dot-product cycle bound for `prunedProdSet E t 3` (`5 ≤ n`). -/
theorem degenProdCycleCount_pruned3_two_dim_le (n : ℕ) (hn : 5 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, 2 ≤ Q₀ ∧ ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin 2 → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp 2 n δ ≤ (E.card : ℝ) →
        (degenProdCycleCount (prunedProdSet E t 3) t n : ℝ) ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  have hgap : 0 < epsExp n δ - (((n : ℝ) / 2 - 1) * δ) :=
    sub_pos.mpr (half_sub_one_mul_delta_lt_epsExp (by omega) hδ0 hδ1)
  obtain ⟨Q₀, hQ₀2, hQ₀⟩ := exists_nat_rpow_neg_le hgap
    (show (0 : ℝ) < 1 / ((2 * (n : ℝ) ^ 2 + (n : ℝ) ^ 4) * (3 : ℝ) ^ (n - 3)) by positivity)
  refine ⟨Q₀, hQ₀2, fun {F} _ _ hq {t} ht E hE ↦ ?_⟩
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast hQ₀2.trans hq
  have hcom : ∀ u ∈ prunedProdSet E t 3, ∀ v ∈ prunedProdSet E t 3, u ≠ v →
      ({z : Fin 2 → F | z ∈ prunedProdSet E t 3 ∧ u ⬝ᵥ z = t ∧ z ⬝ᵥ v = t}.ncard : ℝ) ≤
        2 := by
    intro u _ v _ huv
    have hsub :
        ({z : Fin 2 → F | z ∈ prunedProdSet E t 3 ∧ u ⬝ᵥ z = t ∧ z ⬝ᵥ v = t} :
            Set (Fin 2 → F)) ⊆
          {z : Fin 2 → F | u ⬝ᵥ z = t ∧ z ⬝ᵥ v = t} := fun _ hz ↦ hz.2
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (prodCommonNeighbor_ncard_le_one ht huv)
    exact (Nat.cast_le.mpr hle).trans (by norm_num)
  have hloop : ({v : Fin 2 → F | v ∈ prunedProdSet E t 3 ∧ v ⬝ᵥ v = t}.ncard : ℝ) ≤
      2 * (Fintype.card F : ℝ) := by
    have hsub : {v : Fin 2 → F | v ∈ prunedProdSet E t 3 ∧ v ⬝ᵥ v = t} ⊆ sphereSet F 2 t :=
      fun _ hv ↦ mem_sphereSet_iff.mpr (by simpa [sqNorm_eq_dotProduct_self] using hv.2)
    have hle := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (ncard_sphereSet_two_le_two_mul t)
    exact_mod_cast hle
  have h := degenCycle_two_dim_core hn hδ0 hq2 (R := fun x y ↦ x ⬝ᵥ y = t)
    E (prunedProdSet E t 3) (prunedProdSet_subset E t 3) hE
    (ncard_prunedProdSet_neighbor_le E t 3) hcom hloop (hQ₀ (Fintype.card F) hq)
  rw [degenProdCycleCount_def]; simp_rw [isProdCycleTuple_def, and_assoc]; exact h

private lemma abs_dim_two_four_cycle_contr {F : Type*} [Field F] [Fintype F]
    {δ : ℝ} (hδ0 : 0 < δ) (E : Finset (Fin 2 → F))
    (hE : (Fintype.card F : ℝ) ^ sizeThresholdExp 2 4 δ ≤ (E.card : ℝ)) : False := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hexp : sizeThresholdExp 2 4 δ = 2 + δ / 2 := by
    rw [sizeThresholdExp_def, ite_eq_left_iff.mpr fun h ↦ absurd (by decide : Even 4) h]
    norm_num; ring
  have hlt : (Fintype.card F : ℝ) ^ (2 : ℝ) < (Fintype.card F : ℝ) ^ sizeThresholdExp 2 4 δ := by
    rw [hexp]; exact Real.rpow_lt_rpow_of_exponent_lt hq1 (by linarith)
  have hle : (E.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    exact_mod_cast (Finset.card_le_univ E).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin])
  linarith

private lemma degenCycle_tree_absorb {d n : ℕ} (hd3 : 3 ≤ d) {q M count δ C_n : ℝ}
    (hq1 : 1 ≤ q) (hM : 0 ≤ M) (hCn_pos : 0 < C_n)
    (htr : count ≤ C_n * (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2))
    (hrpow2 : q ^ (-(epsExp n δ / 2 - (((n : ℝ) / 2 - 1) * δ))) ≤ C_n⁻¹) :
    count ≤ (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  have hq_pos : 0 < q := by linarith
  have hd_exp : -(((d : ℝ) - 3) / 2) - epsExp n δ / 2 ≤ -(epsExp n δ / 2) := by
    have hd3r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hrpow1 : q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) ≤ q ^ (-(epsExp n δ / 2)) :=
    Real.rpow_le_rpow_of_exponent_le hq1 hd_exp
  have hsplit : q ^ (-(epsExp n δ / 2)) =
      q ^ (-(epsExp n δ / 2 - (((n : ℝ) / 2 - 1) * δ))) *
        q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
    rw [← Real.rpow_add hq_pos]; congr 1; ring
  have hC_bd : C_n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) ≤
      q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
    calc C_n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2)
        ≤ C_n * q ^ (-(epsExp n δ / 2)) := by gcongr
      _ = (C_n * q ^ (-(epsExp n δ / 2 - (((n : ℝ) / 2 - 1) * δ)))) *
            q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by rw [hsplit]; ring
      _ ≤ (C_n * C_n⁻¹) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by gcongr
      _ = q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by rw [mul_inv_cancel₀ hCn_pos.ne', one_mul]
  calc count
      ≤ C_n * (M ^ n / q ^ n) * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2) := htr
    _ = (M ^ n / q ^ n) * (C_n * q ^ (-(((d : ℝ) - 3) / 2) - epsExp n δ / 2)) := by ring
    _ ≤ (M ^ n / q ^ n) * q ^ (-(((n : ℝ) / 2 - 1) * δ)) := by gcongr

/-- Unified degenerate distance cycle bound on `prunedDistSet E t 3` for all `2 ≤ d` and
`4 ≤ n` when `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)`:
`degenDistCycleCount (prunedDistSet E t 3) t n ≤ (|E|^n / |F|^n) * |F|^(-((n/2 - 1) * δ))`. -/
theorem degenDistCycleCount_pruned3_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      ringChar F ≠ 2 → Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        (degenDistCycleCount (prunedDistSet E t 3) t n : ℝ) ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  let C_n : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))
  have hCn_pos : 0 < C_n := by positivity
  have hgap3 : 0 < epsExp n δ / 2 - (((n : ℝ) / 2 - 1) * δ) :=
    sub_pos.mpr (half_sub_one_mul_delta_lt_half_epsExp hn hδ0 hδ1)
  obtain ⟨Q₁, _, hQ₁⟩ := degenDistCycleCount_pruned3_tree_le n hn δ hδ0
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le hgap3 (inv_pos.mpr hCn_pos)
  rcases eq_or_lt_of_le hn with rfl | hn5
  · refine ⟨max Q₁ Q₂, fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
    rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
    · exact absurd (abs_dim_two_four_cycle_contr hδ0 E hE) False.elim
    · exact degenCycle_tree_absorb hd3 (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.cast_nonneg _) hCn_pos (hQ₁ hd3 hchar ((le_max_left _ _).trans hq) ht E hE)
        (hQ₂ (Fintype.card F) ((le_max_right _ _).trans hq))
  · obtain ⟨Q₃, _, hQ₃⟩ := degenDistCycleCount_pruned3_two_dim_le n hn5 δ hδ0 hδ1
    refine ⟨max Q₁ (max Q₂ Q₃), fun {d} hd {F} _ _ hchar hq {t} ht E hE ↦ ?_⟩
    rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
    · exact hQ₃ hchar ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) ht E hE
    · exact degenCycle_tree_absorb hd3 (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.cast_nonneg _) hCn_pos (hQ₁ hd3 hchar ((le_max_left _ _).trans hq) ht E hE)
        (hQ₂ (Fintype.card F) ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))

/-- Unified degenerate dot-product cycle bound on `prunedProdSet E t 3` for all `2 ≤ d` and
`4 ≤ n` when `0 < δ < 1 / (2 ⌊n / 2⌋ ^ 2)`:
`degenProdCycleCount (prunedProdSet E t 3) t n ≤ (|E|^n / |F|^n) * |F|^(-((n/2 - 1) * δ))`. -/
theorem degenProdCycleCount_pruned3_le (n : ℕ) (hn : 4 ≤ n) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / (2 * ((n / 2 : ℕ) : ℝ) ^ 2)) :
    ∃ Q₀ : ℕ, ∀ {d : ℕ}, 2 ≤ d → ∀ {F : Type*} [Field F] [Fintype F],
      Q₀ ≤ Fintype.card F → ∀ {t : F}, t ≠ 0 →
      ∀ (E : Finset (Fin d → F)),
        (Fintype.card F : ℝ) ^ sizeThresholdExp d n δ ≤ (E.card : ℝ) →
        (degenProdCycleCount (prunedProdSet E t 3) t n : ℝ) ≤
          ((E.card : ℝ) ^ n / (Fintype.card F : ℝ) ^ n) *
            (Fintype.card F : ℝ) ^ (-(((n : ℝ) / 2 - 1) * δ)) := by
  let C_n : ℝ := 1 + ∑ r ∈ Finset.Icc 1 (n - 2), 2 * ((r + 1 : ℝ) ^ n * (r + 1 : ℝ) ^ (r - 1))
  have hCn_pos : 0 < C_n := by positivity
  have hgap3 : 0 < epsExp n δ / 2 - (((n : ℝ) / 2 - 1) * δ) :=
    sub_pos.mpr (half_sub_one_mul_delta_lt_half_epsExp hn hδ0 hδ1)
  obtain ⟨Q₁, _, hQ₁⟩ := degenProdCycleCount_pruned3_tree_le n hn δ hδ0
  obtain ⟨Q₂, _, hQ₂⟩ := exists_nat_rpow_neg_le hgap3 (inv_pos.mpr hCn_pos)
  rcases eq_or_lt_of_le hn with rfl | hn5
  · refine ⟨max Q₁ Q₂, fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
    rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
    · exact absurd (abs_dim_two_four_cycle_contr hδ0 E hE) False.elim
    · exact degenCycle_tree_absorb hd3 (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.cast_nonneg _) hCn_pos (hQ₁ hd3 ((le_max_left _ _).trans hq) ht E hE)
        (hQ₂ (Fintype.card F) ((le_max_right _ _).trans hq))
  · obtain ⟨Q₃, _, hQ₃⟩ := degenProdCycleCount_pruned3_two_dim_le n hn5 δ hδ0 hδ1
    refine ⟨max Q₁ (max Q₂ Q₃), fun {d} hd {F} _ _ hq {t} ht E hE ↦ ?_⟩
    rcases (by omega : d = 2 ∨ 3 ≤ d) with rfl | hd3
    · exact hQ₃ ((le_max_right _ _).trans ((le_max_right _ _).trans hq)) ht E hE
    · exact degenCycle_tree_absorb hd3 (Nat.one_le_cast.mpr Fintype.card_pos)
        (Nat.cast_nonneg _) hCn_pos (hQ₁ hd3 ((le_max_left _ _).trans hq) ht E hE)
        (hQ₂ (Fintype.card F) ((le_max_left _ _).trans ((le_max_right _ _).trans hq)))

end PublicDegenerateBounds

end Papers.arxiv_2101_00748
