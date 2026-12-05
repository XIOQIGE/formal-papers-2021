module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Shaofeng H. -C. Jiang,
   Robert Krauthgamer, Xuan Wu, "Coresets for Clustering with Missing Values", arXiv:2106.16112,
   https://arxiv.org/abs/2106.16112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_16112.Defs

import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.Statistics.HighDimensional.VapnikChervonenkis.SauerShelahShattering

/-!
# Shattering Dimension of `ℝ_?^d` (Lemma 3.3 of `arXiv:2106.16112`)

This module proves Lemma 3.3 (`\label{lemma:sdim_full}`, `main.tex:497-590`):
`sdim_max(ℝ_?^d) = O(d)`, with the explicit linear upper bound `maxShatteringDim d ≤ 3 * d + 2`
(hence `≤ 5 * d` for `d ≥ 1`).

Following Section 3.1 of the paper, each weighted ball inequality `v(h) · dist(h, c) ≤ r` is
linearized as an inner product in `ℝ^{3d + 1}` separating the data point `h` from `(c, r)`, and
bounded via the linear-sign VC-dimension and Sauer–Shelah–Perles theorems in
`PaperLib.Statistics.HighDimensional.VapnikChervonenkis.SauerShelahShattering`.

## Main results

- `hasShatteringDimBound_three_mul_add_two`: `HasShatteringDimBound v (3 * d + 2)` for every
  nonnegative weight function `v : MissingPoint d → ℝ≥0`.
- `maxShatteringDim_le`: `maxShatteringDim d ≤ (3 * d + 2 : ℕ)` (Lemma 3.3).
- `maxShatteringDim_le_five_mul`: `maxShatteringDim d ≤ (5 * d : ℕ)` for `1 ≤ d`.
-/

public section

open scoped BigOperators NNReal

namespace Papers.arxiv_2106_16112

private abbrev LinearIdx (d : ℕ) : Type := Fin d ⊕ Fin d ⊕ Fin d ⊕ Unit

private lemma card_linearIdx (d : ℕ) : Fintype.card (LinearIdx d) = 3 * d + 1 := by
  simp only [LinearIdx, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- Feature map `f : ℝ_?^d → ℝ^{3d+1}` (negated relative to `main.tex:551-565` so that
`h ∈ B^H_v(c, r) ↔ 0 ≤ ∑ j, f h j * g c r j`). -/
private def ballFeature {d : ℕ} (v : MissingPoint d → ℝ≥0) (h : MissingPoint d) :
    LinearIdx d → ℝ
  | Sum.inl i => if i ∈ presentCoords h then -((v h : ℝ) ^ 2 * coordVal h i ^ 2) else 0
  | Sum.inr (Sum.inl i) => if i ∈ presentCoords h then -((v h : ℝ) ^ 2) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      if i ∈ presentCoords h then 2 * (v h : ℝ) ^ 2 * coordVal h i else 0
  | Sum.inr (Sum.inr (Sum.inr ())) => 1

/-- Query vector `g(c, r) ∈ ℝ^{3d+1}` (`main.tex:566-567`). -/
private def ballQuery {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : LinearIdx d → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => c.ofLp i ^ 2
  | Sum.inr (Sum.inr (Sum.inl i)) => c.ofLp i
  | Sum.inr (Sum.inr (Sum.inr ())) => r ^ 2

private lemma sum_ballFeature_mul_ballQuery {d : ℕ} (v : MissingPoint d → ℝ≥0)
    (h : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∑ j : LinearIdx d, ballFeature v h j * ballQuery c r j =
      r ^ 2 - ((v h : ℝ) * centerDist h c) ^ 2 := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, ballFeature, ballQuery, mul_one, one_mul,
    ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [mul_pow, centerDist_sq, Finset.mul_sum]
  have hsum :
      (∑ i ∈ presentCoords h, -((v h : ℝ) ^ 2 * coordVal h i ^ 2)) +
        ((∑ i ∈ presentCoords h, -((v h : ℝ) ^ 2) * c.ofLp i ^ 2) +
          (∑ i ∈ presentCoords h, 2 * (v h : ℝ) ^ 2 * coordVal h i * c.ofLp i)) =
        -(∑ i ∈ presentCoords h, (v h : ℝ) ^ 2 * (coordVal h i - c.ofLp i) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  linarith

private lemma weightedBall_iff_nonneg_inner {d : ℕ} (v : MissingPoint d → ℝ≥0)
    (h : MissingPoint d) (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) :
    (v h : ℝ) * centerDist h c ≤ r ↔
      0 ≤ ∑ j : LinearIdx d, ballFeature v h j * ballQuery c r j := by
  rw [sum_ballFeature_mul_ballQuery, sub_nonneg]
  have hnonneg : 0 ≤ (v h : ℝ) * centerDist h c :=
    mul_nonneg (NNReal.coe_nonneg (v h)) (centerDist_nonneg h c)
  constructor
  · intro hle
    exact pow_le_pow_left₀ hnonneg hle 2
  · intro hsq
    nlinarith [sq_nonneg ((v h : ℝ) * centerDist h c - r)]

/-- Linear evaluation map sending `t ∈ ℝ^{3d+1}` to the function `h ↦ ∑ j, ballFeature v h j * t j`.
-/
private def featureLinearMap {d : ℕ} (v : MissingPoint d → ℝ≥0) :
    (LinearIdx d → ℝ) →ₗ[ℝ] (MissingPoint d → ℝ) where
  toFun t h := ∑ j : LinearIdx d, ballFeature v h j * t j
  map_add' t₁ t₂ := by
    ext h
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a t := by
    ext h
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Elementary polynomial upper bound on the Sauer–Shelah binomial sum: for all `m ≥ 2` and `D ≥ 1`,
`∑_{i=0}^D C(m, i) ≤ m^(D + 1)`. -/
private lemma sum_choose_le_pow_succ {m D : ℕ} (hm : 2 ≤ m) :
    ∑ i ∈ Finset.range (D + 1), m.choose i ≤ m ^ (D + 1) := by
  by_cases hmD : m ≤ D
  · have hsum : ∑ i ∈ Finset.range (D + 1), m.choose i = 2 ^ m := by
      have hsplit : ∑ i ∈ Finset.range (D + 1), m.choose i =
          ∑ i ∈ Finset.range (m + 1), m.choose i := by
        refine (Finset.sum_subset (Finset.range_mono (by omega)) ?_).symm
        intro i _ hi
        rw [Finset.mem_range] at hi
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [hsplit, Nat.sum_range_choose]
    rw [hsum]
    calc 2 ^ m ≤ m ^ m := Nat.pow_le_pow_left hm m
      _ ≤ m ^ (D + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  · have hle_pow : ∀ i, m.choose i ≤ m ^ i := fun i ↦ by
      calc m.choose i ≤ m.descFactorial i := by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact Nat.div_le_self _ _
        _ ≤ m ^ i := Nat.descFactorial_le_pow m i
    have hgeom : (m - 1) * ∑ i ∈ Finset.range (D + 1), m ^ i = m ^ (D + 1) - 1 := by
      clear hmD hle_pow
      induction D with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        have h1 : 1 ≤ m ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : (m - 1) * m ^ (k + 1) + m ^ (k + 1) = m ^ (k + 1 + 1) := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega), ← pow_succ']
        omega
    calc ∑ i ∈ Finset.range (D + 1), m.choose i
        ≤ ∑ i ∈ Finset.range (D + 1), m ^ i := Finset.sum_le_sum fun i _ ↦ hle_pow i
      _ ≤ (m - 1) * ∑ i ∈ Finset.range (D + 1), m ^ i :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ = m ^ (D + 1) - 1 := hgeom
      _ ≤ m ^ (D + 1) := Nat.sub_le _ _

/-- For every weight function `v : ℝ_?^d → ℝ≥0`, `3 * d + 2` is a shattering dimension upper bound.
-/
theorem hasShatteringDimBound_three_mul_add_two {d : ℕ} (v : MissingPoint d → ℝ≥0) :
    HasShatteringDimBound v (3 * d + 2) := by
  rw [hasShatteringDimBound_iff]
  intro H hH
  let V : Submodule ℝ (MissingPoint d → ℝ) := LinearMap.range (featureLinearMap v)
  have hfinV : FiniteDimensional ℝ V := LinearMap.finiteDimensional_range (featureLinearMap v)
  have hrank : Module.finrank ℝ V ≤ 3 * d + 1 := by
    calc Module.finrank ℝ V
        ≤ Module.finrank ℝ (LinearIdx d → ℝ) := LinearMap.finrank_range_le (featureLinearMap v)
      _ = Fintype.card (LinearIdx d) := Module.finrank_fintype_fun_eq_card ℝ
      _ = 3 * d + 1 := card_linearIdx d
  have hvc : Statistics.VapnikChervonenkis.vcDim
      (Statistics.VapnikChervonenkis.linearSignClass V) ≤ ((3 * d + 1 : ℕ) : ℕ∞) :=
    (Statistics.VapnikChervonenkis.vcDim_linearSignClass_le V).trans (Nat.cast_le.2 hrank)
  have hsub : weightedBallFamily v H ⊆
      Statistics.VapnikChervonenkis.finsetTrace
        (Statistics.VapnikChervonenkis.linearSignClass V) H := by
    intro B hB
    obtain ⟨c, r, hr, rfl⟩ := mem_weightedBallFamily.1 hB
    rw [Statistics.VapnikChervonenkis.mem_finsetTrace_iff]
    refine ⟨fun x hx ↦ (mem_weightedBall.1 hx).1,
      {x : MissingPoint d | 0 ≤ featureLinearMap v (ballQuery c r) x}, ?_, ?_⟩
    · rw [Statistics.VapnikChervonenkis.mem_linearSignClass_iff]
      exact ⟨featureLinearMap v (ballQuery c r), ⟨ballQuery c r, rfl⟩, rfl⟩
    · ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_weightedBall,
        featureLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [and_comm, weightedBall_iff_nonneg_inner v x c hr]
  calc (weightedBallFamily v H).card
      ≤ (Statistics.VapnikChervonenkis.finsetTrace
          (Statistics.VapnikChervonenkis.linearSignClass V) H).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ Finset.range (3 * d + 1 + 1), H.card.choose i :=
        Statistics.VapnikChervonenkis.sauer_shelah_perles_le hvc H
    _ ≤ H.card ^ (3 * d + 2) := sum_choose_le_pow_succ hH

/-- **Lemma 3.3**: The uniform weighted shattering dimension of
`ℝ_?^d` satisfies `sdim_max(ℝ_?^d) ≤ 3d + 2`. -/
theorem maxShatteringDim_le (d : ℕ) : maxShatteringDim d ≤ ((3 * d + 2 : ℕ) : ℕ∞) :=
  maxShatteringDim_le_of_bound fun v ↦ hasShatteringDimBound_three_mul_add_two v

/-- Linear `O(d)` form of Lemma 3.3: for all `d ≥ 1`,
`sdim_max(ℝ_?^d) ≤ 5d`. -/
theorem maxShatteringDim_le_five_mul {d : ℕ} (hd : 1 ≤ d) :
    maxShatteringDim d ≤ ((5 * d : ℕ) : ℕ∞) :=
  (maxShatteringDim_le d).trans (Nat.cast_le.2 (by omega))

end Papers.arxiv_2106_16112
