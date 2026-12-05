module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar Ortega-Moreno, "The complex plank
   problem, revisited", arXiv:2111.03961 (v2), https://arxiv.org/abs/2111.03961. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Plank.BanachPlank
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries

/-!
# Keith Ball's Real Banach Plank Theorem and Sharpness

Formalization of Keith Ball's real Banach plank theorem and its parallel-plank sharpness remark
from Ortega-Moreno (*The complex plank problem, revisited*,
`main.tex`, lines 48–55), built on Layer 3
`PaperLib.Geometry.Convex.Plank.BanachPlank`.

## Main declarations

- `NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall`: unnormalized finite real Banach
  plank theorem in any real normed space.
- `NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall`: general countable real
  Banach plank theorem in `ENNReal`, handling finite and countably infinite (including
  non-summable) plank covers.
- `NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall`: summable real-valued countable
  Banach plank theorem.
- `NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum`: sharpness construction
  covering any closed ball `Metric.closedBall c r` (`r > 0`) in a nontrivial real normed space by
  parallel planks with disjoint open interiors and half-widths summing to `r`.
- `NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks`: equal-width unit-ball
  specialization of `NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum`.
- Joint non-vacuity witnesses on the infinite-dimensional real Banach space `ℓ²(ℕ, ℝ)`:
  `NormedSpace.exists_unnormalized_fin_closedCovers_closedBall_l2`,
  `NormedSpace.exists_nonSummable_closedCovers_closedBall_l2`,
  `NormedSpace.exists_summable_sharp_closedCovers_closedBall_l2`,
  `NormedSpace.exists_closedCovers_closedBall_parallel_l2`, and
  `NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks_l2`.

## Source correspondence

`main.tex` (lines 48–55):
- Theorem (lines 50–52, Keith Ball's plank theorem):
  `NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall`,
  `NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall`,
  `NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall`.
- Sharpness remark (line 55, non-overlapping parallel planks covering any ball with half-widths
  summing to `1`):
  `NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum`,
  `NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks`.
-/

@[expose] public section

open Metric Set
open scoped Topology

namespace Papers.arxiv_2111_03961

/-! ### 1. Unnormalized real Banach plank theorems -/

section RealBanachPlank

private lemma norm_inv_smul_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : StrongDual ℝ E} (hψ : ψ ≠ 0) : ‖(‖ψ‖)⁻¹ • ψ‖ = 1 := by
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']

private lemma abs_inv_smul_sub_div_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : StrongDual ℝ E} (hψ : ψ ≠ 0) {x : E} {m w : ℝ} (h : |ψ x - m| ≤ w) :
    |((‖ψ‖)⁻¹ • ψ) x - m / ‖ψ‖| ≤ w / ‖ψ‖ := by
  have hpos : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  rw [show ((‖ψ‖)⁻¹ • ψ) x - m / ‖ψ‖ = (ψ x - m) / ‖ψ‖ by
    simp only [smul_apply, smul_eq_mul, div_eq_inv_mul]; ring,
    abs_div, abs_of_pos hpos, div_le_div_iff_of_pos_right hpos]
  exact h

/-- **Finite Real Banach Plank Theorem** (unnormalized form): if finitely many closed planks
`{x | |φ i x - m i| ≤ w i}` (`φ i ≠ 0`, `0 ≤ w i`) cover `closedBall 0 1` in a real normed space
`E`, then `1 ≤ ∑ i, w i / ‖φ i‖`. -/
theorem NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, φ i ≠ 0)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : Metric.closedBall (0 : E) 1 ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    1 ≤ ∑ i, w i / ‖φ i‖ := by
  refine _root_.NormedSpace.one_le_sum_width_of_closedCovers_closedBall
    (fun i ↦ (‖φ i‖)⁻¹ • φ i) (fun i ↦ norm_inv_smul_eq_one (hφ i))
    (fun i ↦ m i / ‖φ i‖) (fun i ↦ w i / ‖φ i‖)
    (fun i ↦ div_nonneg (hw i) (norm_nonneg _)) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
  exact Set.mem_iUnion.mpr ⟨i, abs_inv_smul_sub_div_le (hφ i) hi⟩

/-- **Countable Real Banach Plank Theorem** (`ENNReal` form): in a real Banach space `E`, if a
countable (finite or countably infinite, not necessarily summable) family of closed planks
`{x | |φ i x - m i| ≤ w i}` (`φ i ≠ 0`, `0 ≤ w i`) covers `closedBall 0 1`, then
`(1 : ENNReal) ≤ ∑' i, ENNReal.ofReal (w i / ‖φ i‖)`. -/
theorem NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Countable ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, φ i ≠ 0)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hcov : Metric.closedBall (0 : E) 1 ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    (1 : ENNReal) ≤ ∑' i, ENNReal.ofReal (w i / ‖φ i‖) := by
  by_contra hlt; push Not at hlt
  have hne_top : (∑' i, ENNReal.ofReal (w i / ‖φ i‖)) ≠ ⊤ := (hlt.trans ENNReal.one_lt_top).ne
  let g : ι → NNReal := fun i ↦ ⟨w i / ‖φ i‖, div_nonneg (hw i) (norm_nonneg _)⟩
  have hg_coe : (fun i ↦ (g i : ENNReal)) = fun i ↦ ENNReal.ofReal (w i / ‖φ i‖) :=
    funext fun i ↦ (ENNReal.ofReal_eq_coe_nnreal (div_nonneg (hw i) (norm_nonneg _))).symm
  have hg_sum : Summable g :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp (by rw [hg_coe]; exact hne_top)
  have hf_sum : Summable (fun i ↦ w i / ‖φ i‖) := NNReal.summable_coe.mpr hg_sum
  have hf_lt : ∑' i, w i / ‖φ i‖ < 1 := by
    rw [← ENNReal.ofReal_lt_one,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (hw i) (norm_nonneg _)) hf_sum]
    exact hlt
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hcov (Metric.mem_closedBall_self zero_le_one))
    exact isEmptyElim i
  · classical
    let : Encodable ι := Encodable.ofCountable ι
    let φN : ℕ → StrongDual ℝ E := fun n ↦
      match Encodable.decode₂ ι n with
      | some i => (‖φ i‖)⁻¹ • φ i
      | none => (‖φ i₀‖)⁻¹ • φ i₀
    let mN : ℕ → ℝ := fun n ↦
      match Encodable.decode₂ ι n with
      | some i => m i / ‖φ i‖
      | none => 0
    let wN : ℕ → ℝ := fun n ↦
      match Encodable.decode₂ ι n with
      | some i => w i / ‖φ i‖
      | none => 0
    have hφN : ∀ n, ‖φN n‖ = 1 := fun n ↦ by
      dsimp only [φN]
      cases Encodable.decode₂ ι n with
      | some i => exact norm_inv_smul_eq_one (hφ i)
      | none => exact norm_inv_smul_eq_one (hφ i₀)
    have hwN : ∀ n, 0 ≤ wN n := fun n ↦ by
      dsimp only [wN]
      cases Encodable.decode₂ ι n with
      | some i => exact div_nonneg (hw i) (norm_nonneg _)
      | none => exact le_rfl
    have hwN_comp : (fun i ↦ wN (Encodable.encode i)) = fun i ↦ w i / ‖φ i‖ :=
      funext fun i ↦ by simp [wN, Encodable.decode₂_encode]
    have hwN_off : ∀ n ∉ Set.range (Encodable.encode : ι → ℕ), wN n = 0 := fun n hn ↦ by
      have hnone : Encodable.decode₂ ι n = none := by
        by_contra hne
        exact hn (Encodable.decode₂_ne_none_iff.mp hne)
      simp [wN, hnone]
    have hwN_sum : Summable wN :=
      (Encodable.encode_injective.summable_iff hwN_off).mp
        (by change Summable fun i ↦ wN (Encodable.encode i); rw [hwN_comp]; exact hf_sum)
    have hwN_tsum : ∑' n, wN n = ∑' i, w i / ‖φ i‖ := by
      rw [← hwN_comp]
      exact (Encodable.encode_injective.tsum_eq fun n hn ↦ by
        by_contra hnr
        exact hn (hwN_off n hnr)).symm
    have hcovN : Metric.closedBall (0 : E) 1 ⊆ ⋃ n, {x : E | |φN n x - mN n| ≤ wN n} :=
      fun x hx ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx)
        refine Set.mem_iUnion.mpr ⟨Encodable.encode i, ?_⟩
        simpa [φN, mN, wN, Encodable.decode₂_encode] using abs_inv_smul_sub_div_le (hφ i) hi
    have h1 := _root_.NormedSpace.one_le_tsum_width_of_closedCovers_closedBall
      φN hφN mN wN hwN hwN_sum hcovN
    linarith [hwN_tsum]

/-- **Countable Real Banach Plank Theorem** (summable real-valued form): in a real Banach space
`E`, if a countable family of closed planks `{x | |φ i x - m i| ≤ w i}` (`φ i ≠ 0`, `0 ≤ w i`,
`Summable fun i ↦ w i / ‖φ i‖`) covers `closedBall 0 1`, then `1 ≤ ∑' i, w i / ‖φ i‖`. -/
theorem NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} [Countable ι] (φ : ι → StrongDual ℝ E) (hφ : ∀ i, φ i ≠ 0)
    (m w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : Summable fun i ↦ w i / ‖φ i‖)
    (hcov : Metric.closedBall (0 : E) 1 ⊆ ⋃ i, {x : E | |φ i x - m i| ≤ w i}) :
    1 ≤ ∑' i, w i / ‖φ i‖ := by
  have h1 := NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall φ hφ m w hw hcov
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ div_nonneg (hw i) (norm_nonneg _)) hw_sum] at h1
  exact ENNReal.one_le_ofReal.mp h1

end RealBanachPlank

/-! ### 2. Sharpness via non-overlapping parallel planks -/

section Sharpness

/-- **Parallel-plank sharpness of Keith Ball's Banach plank theorem**: in any nontrivial real normed
space `E`, any closed ball `Metric.closedBall c r` (`r > 0`) can be covered by parallel closed
planks `{x | |φ x - m k| ≤ w k}` (`‖φ‖ = 1`) with prescribed positive half-widths `w k` summing to
`r`, pairwise disjoint open interiors `{x | |φ x - m k| < w k}`, and normalized half-width sum
`∑ k, w k / ‖φ‖ = r`. -/
theorem NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (c : E) {r : ℝ} (hr : 0 < r) {n : ℕ} {w : Fin n → ℝ} (hw : ∀ k, 0 < w k)
    (hw_sum : ∑ k, w k = r) :
    ∃ (φ : StrongDual ℝ E) (m : Fin n → ℝ), ‖φ‖ = 1 ∧
      Metric.closedBall c r ⊆ ⋃ k : Fin n, {x : E | |φ x - m k| ≤ w k} ∧
      Pairwise (fun i j ↦
        Disjoint {x : E | |φ x - m i| < w i} {x : E | |φ x - m j| < w j}) ∧
      ∑ k : Fin n, w k / ‖φ‖ = r := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨φ, hφ_norm, _⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  let m : Fin n → ℝ := fun k ↦ φ c - r + 2 * ∑ j ∈ Finset.Iio k, w j + w k
  have hm_sub : ∀ k, m k - w k = φ c - r + 2 * ∑ j ∈ Finset.Iio k, w j := fun k ↦ by
    dsimp only [m]; ring
  have hm_add : ∀ k, m k + w k = φ c - r + 2 * ∑ j ∈ Finset.Iic k, w j := fun k ↦ by
    have hIic : Finset.Iic k = insert k (Finset.Iio k) := by
      ext j; simp [Finset.mem_Iic, le_iff_lt_or_eq, or_comm]
    rw [hIic, Finset.sum_insert (by simp)]
    dsimp only [m]; ring
  have hle_of_lt : ∀ {i j : Fin n}, i < j → m i + w i ≤ m j - w j := fun {i j} hij ↦ by
    rw [hm_add, hm_sub]
    have hsub : Finset.Iic i ⊆ Finset.Iio j := fun l hl ↦
      Finset.mem_Iio.mpr ((Finset.mem_Iic.mp hl).trans_lt hij)
    have hsum_le : ∑ l ∈ Finset.Iic i, w l ≤ ∑ l ∈ Finset.Iio j, w l :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ ↦ (hw l).le
    linarith
  have hn_pos : 0 < n := by
    by_contra hn0
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
    subst h0
    simp at hw_sum
    linarith
  refine ⟨φ, m, hφ_norm, fun x hx ↦ ?_, fun i j hij ↦ ?_, by simp [hφ_norm, hw_sum]⟩
  · have hbound : |φ x - φ c| ≤ r := by
      rw [← map_sub, ← Real.norm_eq_abs]
      calc ‖φ (x - c)‖ ≤ ‖φ‖ * ‖x - c‖ := φ.le_opNorm (x - c)
        _ = dist x c := by rw [hφ_norm, one_mul, dist_eq_norm]
        _ ≤ r := mem_closedBall.mp hx
    have hx_bounds : φ c - r ≤ φ x ∧ φ x ≤ φ c + r := by
      have h := abs_sub_le_iff.mp hbound
      exact ⟨by linarith, by linarith⟩
    let k_last : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
    have hlast_Iic : Finset.Iic k_last = Finset.univ := by
      ext j
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true]
      exact Nat.le_pred_of_lt j.2
    have hlast_mem : φ x ≤ m k_last + w k_last := by
      rw [hm_add, hlast_Iic, hw_sum]; linarith
    let s : Finset (Fin n) := Finset.univ.filter fun k ↦ φ x ≤ m k + w k
    have hs : s.Nonempty := ⟨k_last, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_mem⟩⟩
    let k : Fin n := s.min' hs
    have hk_le : φ x ≤ m k + w k := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
    have hk_ge : m k - w k ≤ φ x := by
      by_cases hk0 : k.1 = 0
      · have hIio : Finset.Iio k = ∅ := Finset.eq_empty_of_forall_notMem fun j hj ↦ by
          have hj_lt := Finset.mem_Iio.mp hj
          rw [Fin.lt_def, hk0] at hj_lt
          exact Nat.not_lt_zero _ hj_lt
        rw [hm_sub, hIio, Finset.sum_empty, mul_zero, add_zero]
        exact hx_bounds.1
      · have hk_pos : 0 < k.1 := Nat.pos_of_ne_zero hk0
        let k' : Fin n := ⟨k.1 - 1, by omega⟩
        have hk'_lt : k' < k := Fin.lt_def.mpr (by dsimp only [k']; omega)
        have hk'_not : k' ∉ s := fun hmem ↦ not_lt_of_ge (Finset.min'_le s k' hmem) hk'_lt
        have hk'_val : m k' + w k' < φ x := by
          by_contra hle; exact hk'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
        have hIic_eq : Finset.Iic k' = Finset.Iio k := by
          ext j
          simp only [Finset.mem_Iic, Finset.mem_Iio, Fin.le_def, Fin.lt_def, k']
          omega
        rw [hm_sub, ← hIic_eq, ← hm_add]
        exact hk'_val.le
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Set.mem_ofPred_eq, abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  · dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    rw [Set.mem_ofPred_eq, abs_sub_lt_iff] at hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hle_of_lt hlt]
    · linarith [hle_of_lt hgt]

/-- **Equal-width unit-ball sharpness of Keith Ball's Banach plank theorem**: in any nontrivial
real normed space `E` and for any `n > 0`, `closedBall 0 1` is covered by `n` parallel planks of
equal half-width `1 / n` with pairwise disjoint open interiors and half-width sum `1`. -/
theorem NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {n : ℕ} (hn : 0 < n) :
    ∃ (φ : StrongDual ℝ E) (m : Fin n → ℝ), ‖φ‖ = 1 ∧
      Metric.closedBall (0 : E) 1 ⊆ ⋃ k : Fin n, {x : E | |φ x - m k| ≤ 1 / (n : ℝ)} ∧
      Pairwise (fun i j ↦
        Disjoint {x : E | |φ x - m i| < 1 / (n : ℝ)} {x : E | |φ x - m j| < 1 / (n : ℝ)}) ∧
      ∑ _k : Fin n, (1 / (n : ℝ)) / ‖φ‖ = 1 := by
  have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum (0 : E) zero_lt_one
    (w := fun _ : Fin n ↦ 1 / (n : ℝ)) (fun _ ↦ div_pos zero_lt_one hn_real)
    (by simp [Finset.sum_const, nsmul_eq_mul, hn_real.ne'])

end Sharpness

/-! ### 3. Joint non-vacuity and divergence witnesses on `ℓ²(ℕ, ℝ)` -/

section Witnesses

private lemma evalCLM_l2_apply (i : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i x = x i := rfl

private lemma norm_evalCLM_l2 (i : ℕ) :
    ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i‖ = 1 := by
  have hle : ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simpa [evalCLM_l2_apply] using lp.norm_apply_le_norm (p := 2) (by norm_num) x i
  have hge : 1 ≤ ‖lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i‖ := by
    have h := (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 i).le_opNorm (lp.single 2 i (1 : ℝ))
    simpa [evalCLM_l2_apply, lp.norm_single] using h
  exact le_antisymm hle hge

private lemma abs_coord_le_one_of_mem_closedBall_l2
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1)
    (i : ℕ) : |x i| ≤ 1 := by
  have hx1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
  have hxi : ‖x i‖ ≤ ‖x‖ := lp.norm_apply_le_norm (p := 2) (by norm_num) x i
  simpa [Real.norm_eq_abs] using hxi.trans hx1

/-- Joint non-vacuity witness for `NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall` on
`ℓ²(ℕ, ℝ)` with non-unit functional norms (`2` and `3`). -/
theorem NormedSpace.exists_unnormalized_fin_closedCovers_closedBall_l2 :
    ∃ (φ : Fin 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (m w : Fin 2 → ℝ),
      (∀ i, φ i ≠ 0) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, ‖φ i‖ ≠ 1) ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆ ⋃ i, {x | |φ i x - m i| ≤ w i} ∧
      (1 : ℝ) ≤ ∑ i, w i / ‖φ i‖ ∧ ∑ i, w i / ‖φ i‖ = 1 := by
  let e0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let φ : Fin 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun i ↦ if i = 0 then (2 : ℝ) • e0 else (3 : ℝ) • e0
  let m : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 3 / 2
  let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3 / 2
  have hnorm0 : ‖φ 0‖ = 2 := by
    simp [φ, e0, norm_smul, norm_evalCLM_l2]
  have hnorm1 : ‖φ 1‖ = 3 := by
    simp [φ, e0, norm_smul, norm_evalCLM_l2]
  have hφ_ne : ∀ i : Fin 2, φ i ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨fun h ↦ by simp [h] at hnorm0, fun h ↦ by simp [h] at hnorm1⟩
  have hw_nn : ∀ i : Fin 2, 0 ≤ w i :=
    Fin.forall_fin_two.mpr ⟨by norm_num [w], by norm_num [w]⟩
  have hφ_ne1 : ∀ i : Fin 2, ‖φ i‖ ≠ 1 :=
    Fin.forall_fin_two.mpr ⟨by rw [hnorm0]; norm_num, by rw [hnorm1]; norm_num⟩
  have hcov : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
      ⋃ i, {x | |φ i x - m i| ≤ w i} := fun x hx ↦ by
    have hx0 : |x 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall_l2 hx 0
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx0
    rcases le_total (x 0) 0 with hneg | hpos
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [Set.mem_ofPred_eq, φ, m, w, e0, ite_true, smul_apply, smul_eq_mul,
        evalCLM_l2_apply]
      rw [abs_sub_le_iff]; constructor <;> linarith
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      simp only [Set.mem_ofPred_eq, φ, m, w, e0, Fin.isValue, one_ne_zero, ite_false, smul_apply,
        smul_eq_mul, evalCLM_l2_apply]
      rw [abs_sub_le_iff]; constructor <;> linarith
  have hsum_ge : 1 ≤ ∑ i, w i / ‖φ i‖ :=
    NormedSpace.one_le_sum_div_norm_of_closedCovers_closedBall φ hφ_ne m w hw_nn hcov
  have hsum_eq : ∑ i, w i / ‖φ i‖ = 1 := by
    rw [Fin.sum_univ_two, hnorm0, hnorm1]
    norm_num [w]
  exact ⟨φ, m, w, hφ_ne, hw_nn, hφ_ne1, hcov, hsum_ge, hsum_eq⟩

/-- Joint non-vacuity and divergence witness on `ℓ²(ℕ, ℝ)` for
`NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall`: a countably infinite,
non-summable plank cover using unbounded dual norms `(i + 1)` and normalized half-widths `< 1`. -/
theorem NormedSpace.exists_nonSummable_closedCovers_closedBall_l2 :
    ∃ (φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (m w : ℕ → ℝ),
      (∀ i, φ i ≠ 0) ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, w i / ‖φ i‖ < 1) ∧
      (¬ Summable fun i ↦ w i / ‖φ i‖) ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆ ⋃ i, {x | |φ i x - m i| ≤ w i} ∧
      (1 : ENNReal) ≤ ∑' i, ENNReal.ofReal (w i / ‖φ i‖) := by
  let φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun i ↦
    ((i : ℝ) + 1) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 (if i < 2 then 0 else i)
  let m : ℕ → ℝ := fun i ↦ if i = 0 then -1 / 2 else if i = 1 then 1 else 0
  let w : ℕ → ℝ := fun i ↦ if i = 0 then 1 / 2 else 1
  have hnorm : ∀ i, ‖φ i‖ = (i : ℝ) + 1 := fun i ↦ by
    have hpos : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    simp [φ, norm_smul, Real.norm_of_nonneg hpos, norm_evalCLM_l2]
  have hφ_ne : ∀ i, φ i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hlt1 : ∀ i, w i / ‖φ i‖ < 1 := fun i ↦ by
    rw [hnorm i]
    rcases eq_or_ne i 0 with rfl | hi0
    · norm_num [w]
    · rcases eq_or_ne i 1 with rfl | hi1
      · norm_num [w]
      · have hi2 : 2 ≤ i := by omega
        have hi_real : (2 : ℝ) ≤ i := Nat.ofNat_le_cast.mpr hi2
        simp only [w, ite_eq_right hi0]
        rw [div_lt_one (by linarith)]
        linarith
  have hnot_sum : ¬ Summable fun i ↦ w i / ‖φ i‖ := by
    intro hsum
    have h1 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
      refine ((_root_.summable_nat_add_iff 1).mpr hsum).congr fun k ↦ ?_
      rw [hnorm (k + 1)]
      simp only [w, Nat.succ_ne_zero, ite_false]
      push_cast
      ring
    exact Real.not_summable_one_div_natCast ((_root_.summable_nat_add_iff 2).mp h1)
  have hcov : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
      ⋃ i, {x | |φ i x - m i| ≤ w i} := fun x hx ↦ by
    have hx0 : |x 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall_l2 hx 0
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx0
    rcases le_total (x 0) 0 with hneg | hpos
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [Set.mem_ofPred_eq, φ, m, w, Nat.cast_zero, zero_add, one_smul,
        show (0 : ℕ) < 2 by decide, ite_true, evalCLM_l2_apply]
      rw [abs_sub_le_iff]; constructor <;> linarith
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      simp only [Set.mem_ofPred_eq, φ, m, w, Nat.cast_one, one_ne_zero, ite_false,
        show (1 : ℕ) < 2 by decide, ite_true, smul_apply, smul_eq_mul, evalCLM_l2_apply]
      rw [abs_sub_le_iff]; constructor <;> linarith
  exact ⟨φ, m, w, hφ_ne, hw_nn, hlt1, hnot_sum, hcov,
    NormedSpace.one_le_tsum_ofReal_div_norm_of_closedCovers_closedBall φ hφ_ne m w hw_nn hcov⟩

private noncomputable def dyadicHalfWidth (i : ℕ) : ℝ :=
  if i = 0 then 1 / 2 else 1 / (2 : ℝ) ^ (i + 1)

private noncomputable def dyadicCenter (i : ℕ) : ℝ :=
  if i = 0 then -1 / 2 else 3 / (2 : ℝ) ^ (i + 1)

private lemma dyadicHalfWidth_pos (i : ℕ) : 0 < dyadicHalfWidth i := by
  dsimp only [dyadicHalfWidth]; split_ifs <;> positivity

private lemma summable_dyadicHalfWidth : Summable dyadicHalfWidth := by
  have htail : Summable fun k : ℕ ↦ dyadicHalfWidth (k + 1) := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 4 : ℝ) / (2 : ℝ) ^ k := by
      simpa [one_div, inv_pow, div_eq_mul_inv] using
        summable_geometric_two.mul_left (1 / 4 : ℝ)
    refine hgeom.congr fun k ↦ ?_
    simp only [dyadicHalfWidth, Nat.succ_ne_zero, ite_false, pow_add]
    ring
  exact (_root_.summable_nat_add_iff 1).mp htail

private lemma tsum_dyadicHalfWidth : ∑' i, dyadicHalfWidth i = 1 := by
  have htail : (fun k : ℕ ↦ dyadicHalfWidth (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) / 2 / (2 : ℝ) ^ k := funext fun k ↦ by
    simp only [dyadicHalfWidth, Nat.succ_ne_zero, ite_false, pow_add]
    ring
  rw [summable_dyadicHalfWidth.tsum_eq_zero_add, htail, tsum_geometric_two' (1 / 2 : ℝ)]
  norm_num [dyadicHalfWidth]

private lemma dyadic_sub_eq (k : ℕ) :
    dyadicCenter (k + 1) - dyadicHalfWidth (k + 1) = 1 / (2 : ℝ) ^ (k + 1) := by
  simp only [dyadicCenter, dyadicHalfWidth, Nat.succ_ne_zero, ite_false, pow_add]
  ring

private lemma dyadic_add_eq (k : ℕ) :
    dyadicCenter (k + 1) + dyadicHalfWidth (k + 1) = 1 / (2 : ℝ) ^ k := by
  simp only [dyadicCenter, dyadicHalfWidth, Nat.succ_ne_zero, ite_false, pow_add]
  ring

/-- Joint non-vacuity and sharpness witness on `ℓ²(ℕ, ℝ)` for
`NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall`: a summable countably infinite cover
with strictly positive widths, unbounded dual norms, no finite subcover, and total half-width sum
equal to `1`. -/
theorem NormedSpace.exists_summable_sharp_closedCovers_closedBall_l2 :
    ∃ (φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (m w : ℕ → ℝ),
      (∀ i, φ i ≠ 0) ∧ (∀ i, 0 < w i) ∧ (Summable fun i ↦ w i / ‖φ i‖) ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆ ⋃ i, {x | |φ i x - m i| ≤ w i} ∧
      (∀ N : ℕ, ¬ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
        ⋃ i ∈ Finset.range N, {x | |φ i x - m i| ≤ w i}) ∧
      1 ≤ ∑' i, w i / ‖φ i‖ ∧ ∑' i, w i / ‖φ i‖ = 1 := by
  let e0 : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0
  let φ : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun i ↦ ((i : ℝ) + 1) • e0
  let m : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * dyadicCenter i
  let w : ℕ → ℝ := fun i ↦ ((i : ℝ) + 1) * dyadicHalfWidth i
  have hnorm : ∀ i, ‖φ i‖ = (i : ℝ) + 1 := fun i ↦ by
    have hpos : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
    simp [φ, e0, norm_smul, Real.norm_of_nonneg hpos, norm_evalCLM_l2]
  have hφ_ne : ∀ i, φ i ≠ 0 := fun i h0 ↦ by
    have h := hnorm i; rw [h0, norm_zero] at h; linarith [show (0 : ℝ) ≤ i from Nat.cast_nonneg i]
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (by positivity) (dyadicHalfWidth_pos i)
  have hdiv_eq : (fun i ↦ w i / ‖φ i‖) = dyadicHalfWidth := funext fun i ↦ by
    rw [hnorm i]
    exact mul_div_cancel_left₀ (dyadicHalfWidth i) (by positivity)
  have hw_sum : Summable fun i ↦ w i / ‖φ i‖ := hdiv_eq ▸ summable_dyadicHalfWidth
  have hmem : ∀ i x, |x 0 - dyadicCenter i| ≤ dyadicHalfWidth i →
      x ∈ {x : lp (fun _ : ℕ ↦ ℝ) 2 | |φ i x - m i| ≤ w i} := fun i x hi ↦ by
    rw [Set.mem_ofPred_eq, show φ i x - m i = ((i : ℝ) + 1) * (x 0 - dyadicCenter i) by
      simp only [φ, m, e0, smul_apply, smul_eq_mul, evalCLM_l2_apply]; ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have hcov : Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
      ⋃ i, {x | |φ i x - m i| ≤ w i} := fun x hx ↦ by
    have hx0 : |x 0| ≤ 1 := abs_coord_le_one_of_mem_closedBall_l2 hx 0
    obtain ⟨hlo, hhi⟩ := abs_le.mp hx0
    rcases le_or_gt (x 0) 0 with hle0 | hgt0
    · refine Set.mem_iUnion.mpr ⟨0, hmem 0 x ?_⟩
      simp only [dyadicCenter, dyadicHalfWidth, ite_true, abs_sub_le_iff]
      constructor <;> linarith
    · classical
      have hex : ∃ k : ℕ, 1 / (2 : ℝ) ^ (k + 1) ≤ x 0 := by
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hgt0 (by norm_num : (1 / 2 : ℝ) < 1)
        refine ⟨k, le_of_lt (lt_of_le_of_lt ?_ hk)⟩
        simp only [one_div, inv_pow]
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
      let k : ℕ := Nat.find hex
      have hk_lo : 1 / (2 : ℝ) ^ (k + 1) ≤ x 0 := Nat.find_spec hex
      have hk_hi : x 0 ≤ 1 / (2 : ℝ) ^ k := by
        rcases eq_or_ne k 0 with hk0 | hk_ne
        · simpa [hk0] using hhi
        · have hk_lt : ¬ 1 / (2 : ℝ) ^ (k - 1 + 1) ≤ x 0 :=
            Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one)
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)] at hk_lt
          exact (not_le.mp hk_lt).le
      refine Set.mem_iUnion.mpr ⟨k + 1, hmem (k + 1) x ?_⟩
      rw [abs_sub_le_iff]
      exact ⟨by linarith [dyadic_add_eq k], by linarith [dyadic_sub_eq k]⟩
  have hno_fin : ∀ N : ℕ, ¬ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
      ⋃ i ∈ Finset.range N, {x | |φ i x - m i| ≤ w i} := fun N hsub ↦ by
    let δ : ℝ := 1 / (2 : ℝ) ^ (N + 1)
    let x : lp (fun _ : ℕ ↦ ℝ) 2 := δ • lp.single 2 0 (1 : ℝ)
    have hx_ball : x ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        lp.norm_single (by norm_num), norm_one, mul_one]
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    obtain ⟨i, hi_mem, hi_plank⟩ := Set.mem_iUnion₂.mp (hsub hx_ball)
    have hi_lt : i < N := Finset.mem_range.mp hi_mem
    have hi_le : |x 0 - dyadicCenter i| ≤ dyadicHalfWidth i := by
      have h1 : |φ i x - m i| = ((i : ℝ) + 1) * |x 0 - dyadicCenter i| := by
        rw [show φ i x - m i = ((i : ℝ) + 1) * (x 0 - dyadicCenter i) by
          simp only [φ, m, e0, smul_apply, smul_eq_mul, evalCLM_l2_apply]; ring,
          abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (i : ℝ) + 1)]
      rw [Set.mem_ofPred_eq] at hi_plank
      rw [h1] at hi_plank
      exact le_of_mul_le_mul_left hi_plank (by positivity)
    have hx0 : x 0 = δ := by simp [x, δ]
    rw [hx0, abs_sub_le_iff] at hi_le
    rcases i with _ | j
    · simp only [dyadicCenter, dyadicHalfWidth, ite_true] at hi_le
      have hδ_pos : 0 < δ := by positivity
      linarith
    · have hpow_lt : (2 : ℝ) ^ (j + 1) < (2 : ℝ) ^ (N + 1) :=
        pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_of_lt hi_lt)
      have hsub_eq := dyadic_sub_eq j
      have h1 : 1 / (2 : ℝ) ^ (j + 1) ≤ δ := by linarith [hi_le.2]
      have h2 : (2 : ℝ) ^ (N + 1) ≤ (2 : ℝ) ^ (j + 1) := by
        have := one_div_le_one_div_of_le (by positivity) h1
        simpa [δ] using this
      linarith
  have hge1 : 1 ≤ ∑' i, w i / ‖φ i‖ :=
    NormedSpace.one_le_tsum_div_norm_of_closedCovers_closedBall φ hφ_ne m w
      (fun i ↦ (hw_pos i).le) hw_sum hcov
  exact ⟨φ, m, w, hφ_ne, hw_pos, hw_sum, hcov, hno_fin, hge1, by rw [hdiv_eq, tsum_dyadicHalfWidth]⟩

private lemma nontrivial_l2 : Nontrivial (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ by
    have h0 := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f 0) h
    simp at h0⟩⟩

/-- Joint non-vacuity witness for
`NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum` on the infinite-dimensional
real Banach space `ℓ²(ℕ, ℝ)` with nonzero center and unequal positive half-widths `(1/2, 1/3, 1/6)`
summing to `1`. -/
theorem NormedSpace.exists_closedCovers_closedBall_parallel_l2 :
    ∃ (φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (m w : Fin 3 → ℝ),
      w 0 = 1 / 2 ∧ w 1 = 1 / 3 ∧ w 2 = 1 / 6 ∧ ‖φ‖ = 1 ∧
      Metric.closedBall (lp.single 2 0 (2 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
        ⋃ k : Fin 3, {x | |φ x - m k| ≤ w k} ∧
      Pairwise (fun i j ↦
        Disjoint {x | |φ x - m i| < w i} {x | |φ x - m j| < w j}) ∧
      ∑ k : Fin 3, w k / ‖φ‖ = 1 := by
  have := nontrivial_l2
  let w : Fin 3 → ℝ := fun k ↦ if k = 0 then 1 / 2 else if k = 1 then 1 / 3 else 1 / 6
  have hw : ∀ k : Fin 3, 0 < w k := fun k ↦ by
    dsimp only [w]; split_ifs <;> norm_num
  have hw_sum : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]
    norm_num [w]
  obtain ⟨φ, m, hφ, hcov, hdisj, hsum⟩ :=
    NormedSpace.exists_closedCovers_closedBall_parallel_halfWidth_sum
      (lp.single 2 0 (2 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) zero_lt_one hw hw_sum
  exact ⟨φ, m, w, by norm_num [w], by norm_num [w], by norm_num [w], hφ, hcov, hdisj, hsum⟩

/-- Joint non-vacuity witness for `NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks`
on the infinite-dimensional real Banach space `ℓ²(ℕ, ℝ)` (`n = 3`). -/
theorem NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks_l2 :
    ∃ (φ : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (m : Fin 3 → ℝ), ‖φ‖ = 1 ∧
      Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1 ⊆
        ⋃ k : Fin 3, {x | |φ x - m k| ≤ (1 / 3 : ℝ)} ∧
      Pairwise (fun i j ↦
        Disjoint {x | |φ x - m i| < (1 / 3 : ℝ)} {x | |φ x - m j| < (1 / 3 : ℝ)}) ∧
      ∑ _k : Fin 3, (1 / 3 : ℝ) / ‖φ‖ = 1 := by
  have := nontrivial_l2
  simpa using NormedSpace.exists_closedCovers_closedBall_zero_one_equal_planks
    (E := lp (fun _ : ℕ ↦ ℝ) 2) (n := 3) (by norm_num)

end Witnesses

end Papers.arxiv_2111_03961
