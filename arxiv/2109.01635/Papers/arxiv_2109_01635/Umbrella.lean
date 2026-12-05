module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.HeavyHitters
public import Papers.arxiv_2109_01635.HeavyHittersSpace
public import Papers.arxiv_2109_01635.OrliczAlgorithm
public import Papers.arxiv_2109_01635.OrliczCoreset
public import Papers.arxiv_2109_01635.OrliczDefs
public import Papers.arxiv_2109_01635.OrliczNet
public import Papers.arxiv_2109_01635.OrliczSensitivities
public import Papers.arxiv_2109_01635.OrliczSlidingWindow
public import Papers.arxiv_2109_01635.OrliczSubspace
public import Papers.arxiv_2109_01635.Prelims
public import Papers.arxiv_2109_01635.SlidingWindowAMS
public import Papers.arxiv_2109_01635.SmoothHistograms
public import Papers.arxiv_2109_01635.SphereConcentration
public import Papers.arxiv_2109_01635.SymmetricApplications
public import Papers.arxiv_2109_01635.SymmetricEstimate
public import Papers.arxiv_2109_01635.SymmetricLevelSets
public import Papers.arxiv_2109_01635.SymmetricNisan
public import Papers.arxiv_2109_01635.SymmetricNormParams
public import Papers.arxiv_2109_01635.SymmetricNorms
public import Papers.arxiv_2109_01635.SymmetricNormsSpace
public import Papers.arxiv_2109_01635.SymmetricReconstruction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Symmetric Norm Estimation and Regression on Sliding Windows (`arXiv:2109.01635`)

Root umbrella module for the Lean 4 formalization of:
Vladimir Braverman, Viska Wei, and Samson Zhou,
*"Symmetric Norm Estimation and Regression on Sliding Windows"* (`arXiv:2109.01635`, 2021).

All 43 compiled definitions, lemmas, theorems, corollaries, and algorithms in
`main.tex` are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) across the 22 submodules re-exported above.

## Submodules

- **Core definitions & preliminaries**: `Defs`, `OrliczDefs`, `SphereConcentration`, `Prelims`,
  `SmoothHistograms`, `SlidingWindowAMS`.
- **Sliding-window approximate heavy-hitters (Section 3)**: `HeavyHitters`, `HeavyHittersSpace`.
- **Symmetric norms & applications (Section 4 & Appendix)**: `SymmetricLevelSets`,
  `SymmetricReconstruction`, `SymmetricNisan`, `SymmetricEstimate`, `SymmetricNormParams`,
  `SymmetricNorms`, `SymmetricNormsSpace`, `SymmetricApplications`.
- **Orlicz subspace embeddings (Section 2)**: `OrliczSensitivities`, `OrliczNet`,
  `OrliczAlgorithm`, `OrliczSubspace`, `OrliczCoreset`, `OrliczSlidingWindow`.

## Joint Non-Vacuity Witnesses

- `Papers.arxiv_2109_01635.slidingWindowHH_witness`: inhabits `solves_slidingWindowHH` and
  `spaceLE_slidingWindowHH` on `n = 4, W = 2, m = 4, η = 1/4, ν = 1/8, δ = 1/3`.
- `Papers.arxiv_2109_01635.symNorm_witness`: inhabits `solves_symNorm`, `spaceLE_symNorm`,
  `solves_universalSymNorm`, `cor_qnorm`, `cor_lp`, and `cor_topk` on `ℝ⁴` (`n = 4, W = 2, m = 4`)
  with non-degenerate `L_{3/2}`, `L_3`, and top-`2` symmetric norms.
- `Papers.arxiv_2109_01635.orlicz_witness`: inhabits `thm_orlicz_se`, `thm_orlicz_se_sw`, and
  `thm_orlicz_intro` on the nonlinear quadratic Orlicz function `OrliczFunction.sq` and full-rank
  non-diagonal integer matrix `A = ![![2, 1], ![0, 3]]` (`n = 2, d = 2, ε = 1/4, δ_fail = 1/3`).
- `Papers.arxiv_2109_01635.coreset_framework_witness`: inhabits `thm_coreset_framework` on
  `n = 4, d = 2` with nontrivial row weights and `ε = 1/4`.
-/

public section

namespace Papers.arxiv_2109_01635

open Cslib.Streaming Finset
open scoped BigOperators Matrix

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem `thm:hh`**
(`solves_slidingWindowHH` and `spaceLE_slidingWindowHH`) at `n = 4, W = 2, m = 4, η = 1/4,
ν = 1/8, δ = 1/3`. -/
theorem slidingWindowHH_witness :
    ∃ (r K_ams K_T K_H b : ℕ),
      (slidingWindowHH 4 2 (1 / 4) (1 / 8) r K_ams K_T K_H).Solves (1 / 3)
        (fun s out ↦ 0 < ‖windowFreqVec 2 s‖ →
          IsApproxHeavyHitters (1 / 8) (1 / 4) (1 / 4) (windowFreqVec 2 s) out.1 out.2 ∧
          (∀ i ∈ out.1, out.2 i ≤ ((activeWindow 2 s).count i : ℝ) ∧
            ((activeWindow 2 s).count i : ℝ) ≤ (1 + 1 / 8) * out.2 i)) 4 ∧
      (slidingWindowHH 4 2 (1 / 4) (1 / 8) r K_ams K_T K_H).SpaceLE 4 b := by
  have hams_gt1 : (1 : ℝ) < amsDecayGamma := by rw [amsDecayGamma_eq]; norm_num
  have hhh_gt1 : (1 : ℝ) < hhDecayGamma := by rw [hhDecayGamma_eq]; norm_num
  let K_a : ℕ := Nat.ceil (Real.log ((4 : ℝ) ^ 2) / Real.log amsDecayGamma) + 1
  have hKa : (4 : ℝ) ^ 2 < amsDecayGamma ^ K_a :=
    nat_pow_gt_of_ceil_log hams_gt1 (by norm_num)
  let K_t : ℕ := Nat.ceil (Real.log (4 : ℝ) / Real.log hhDecayGamma) + 1
  have hKt : (4 : ℝ) < hhDecayGamma ^ K_t :=
    nat_pow_gt_of_ceil_log hhh_gt1 (by norm_num)
  let K_cnt : ℕ := Nat.ceil (Real.log (4 : ℝ) / Real.log ((1 : ℝ) + (1 / 8 : ℝ) / 4)) + 1
  have hKcnt : (4 : ℝ) < ((1 : ℝ) + (1 / 8 : ℝ) / 4) ^ K_cnt :=
    nat_pow_gt_of_ceil_log (by norm_num) (by norm_num)
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (1 / 3 : ℝ) / ((4 : ℝ) ^ 2 * (4 + 2))
      by norm_num) (show (8 / 9 : ℝ) < 1 by norm_num)
  let K_ams := 2 * K_a
  let K_T := 2 * K_t
  let K_H := Nat.ceil ((K_T : ℝ) * (4096 / ((1 / 8 : ℝ) * (1 / 4)) ^ 2))
  let b := hhStateCap 4 4 (1 / 4) (1 / 8) r K_ams K_T K_H K_cnt
  refine ⟨r, K_ams, K_T, K_H, b, ?_, ?_⟩
  · refine solves_slidingWindowHH (K_a := K_a) (K_t := K_t)
      (by norm_num) (by norm_num) (by norm_num) hKa le_rfl hKt le_rfl (Nat.le_ceil _) ?_
    have hpos : (0 : ℝ) < (4 : ℝ) ^ 2 * (4 + 2) := by norm_num
    have hmul := mul_le_mul_of_nonneg_left hr.le hpos.le
    have hsimp : (4 : ℝ) ^ 2 * (4 + 2) * ((1 / 3 : ℝ) / ((4 : ℝ) ^ 2 * (4 + 2))) = 1 / 3 := by
      norm_num
    linarith
  · exact spaceLE_slidingWindowHH (K_cnt := K_cnt) (by norm_num) hKcnt Nat.lt_two_pow_self.le

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorems `thm:sym:norm` &
`thm:sym:universal`** and **Corollaries `cor:qnorm`, `cor:lp`, `cor:topk`** on `ℝ⁴`
(`n = 4, W = 2, m = 4, ε = 1/4`) using `L_{3/2}` (a `Q'`-norm), `L_3` (`p > 2`), and top-`2`. -/
theorem symNorm_witness :
    let ℓ₁ : SymmetricNorm 4 := lpSymmetricNorm 4 (p := 3 / 2) (by norm_num)
    let ℓ₂ : SymmetricNorm 4 := lpSymmetricNorm 4 (p := 3) (by norm_num)
    let ℓ₃ : SymmetricNorm 4 := topKSymmetricNorm 4 2 (by omega)
    let S : ℝ := max ((mmc ℓ₁) ^ 2) ((mmc ℓ₂) ^ 2)
    IsQPrimeNorm ℓ₁ ∧
    (symNorm 2 4 (1 / 4) ℓ₁).Solves (1 / 3)
      (fun s y ↦ ℓ₁ (windowFreqVec 2 s) ≤ y ∧ y ≤ (1 + 1 / 4) * ℓ₁ (windowFreqVec 2 s)) 4 ∧
    (symNorm 2 4 (1 / 4) ℓ₂).Solves (1 / 3)
      (fun s y ↦ ℓ₂ (windowFreqVec 2 s) ≤ y ∧ y ≤ (1 + 1 / 4) * ℓ₂ (windowFreqVec 2 s)) 4 ∧
    (symNorm 2 4 (1 / 4) ℓ₃).Solves (1 / 3)
      (fun s y ↦ ℓ₃ (windowFreqVec 2 s) ≤ y ∧ y ≤ (1 + 1 / 4) * ℓ₃ (windowFreqVec 2 s)) 4 ∧
    (universalSymNorm 4 2 4 (1 / 4) S).Solves (1 / 3)
      (fun s f ↦ ℓ₁ (windowFreqVec 2 s) ≤ f ℓ₁ ∧ f ℓ₁ ≤ (1 + 1 / 4) * ℓ₁ (windowFreqVec 2 s)) 4 ∧
    (∃ b₁ b₂ b₃ : ℕ,
      (symNorm 2 4 (1 / 4) ℓ₁).SpaceLE 4 b₁ ∧
      (symNorm 2 4 (1 / 4) ℓ₂).SpaceLE 4 b₂ ∧
      (symNorm 2 4 (1 / 4) ℓ₃).SpaceLE 4 b₃) := by
  dsimp only
  let ℓ₁ : SymmetricNorm 4 := lpSymmetricNorm 4 (p := 3 / 2) (by norm_num)
  let ℓ₂ : SymmetricNorm 4 := lpSymmetricNorm 4 (p := 3) (by norm_num)
  let ℓ₃ : SymmetricNorm 4 := topKSymmetricNorm 4 2 (by omega)
  let S : ℝ := max ((mmc ℓ₁) ^ 2) ((mmc ℓ₂) ^ 2)
  have hQ₁ : IsQPrimeNorm ℓ₁ := lpSymmetricNorm_isQPrimeNorm 4 (by norm_num) (by norm_num)
  have hS1 : 1 ≤ S := le_trans (by nlinarith [one_le_mmc ℓ₁]) (le_max_left _ _)
  have hℓ₁_le : mmc ℓ₁ ≤ Real.sqrt S := by
    rw [← Real.sqrt_sq (zero_le_one.trans (one_le_mmc ℓ₁))]
    exact Real.sqrt_le_sqrt (le_max_left _ _)
  obtain ⟨_, _, hq⟩ := cor_qnorm
  obtain ⟨_, _, hlp⟩ := cor_lp
  obtain ⟨_, _, htk⟩ := cor_topk
  obtain ⟨_, b₁, hb₁, _⟩ := hq (W := 2) (m := 4) (ε := 1 / 4) (by omega) (by omega)
    (by norm_num) hQ₁
  obtain ⟨_, b₂, hb₂, _⟩ := hlp (n := 4) (W := 2) (m := 4) (ε := 1 / 4) (p := 3) (by omega)
    (by omega) (by norm_num) (by norm_num)
  obtain ⟨_, b₃, hb₃, _⟩ := htk (n := 4) (k := 2) (W := 2) (m := 4) (ε := 1 / 4) (by omega)
    (by omega) (by omega) (by omega) (by norm_num)
  exact ⟨hQ₁,
    solves_symNorm (by omega) (by omega) (by norm_num) ℓ₁,
    solves_symNorm (by omega) (by omega) (by norm_num) ℓ₂,
    solves_symNorm (by omega) (by omega) (by norm_num) ℓ₃,
    solves_universalSymNorm (by omega) (by omega) (by norm_num) hS1 ℓ₁ hℓ₁_le,
    ⟨b₁, b₂, b₃, hb₁, hb₂, hb₃⟩⟩

private theorem exists_net_aspect_ratio_of_finset {n d : ℕ} (G : OrliczFunction)
    (A : Matrix (Fin n) (Fin d) ℝ) (m : ℕ) (𝒩 : Finset (Fin d → ℝ)) :
    ∃ Δ : ℝ, 1 ≤ Δ ∧ HasNetAspectRatio G A m Δ 𝒩 := by
  classical
  let vals : Finset ℝ :=
    ((𝒩 ×ˢ (Finset.univ : Finset (Fin n))).image
      fun p ↦ |∑ c : Fin d, A p.2 c * p.1 c|).filter (0 < ·)
  by_cases hne : vals.Nonempty
  · let Δ₁ : ℝ := vals.min' hne
    let Δ₂ : ℝ := vals.max' hne
    have hΔ₁ : 0 < Δ₁ := (Finset.mem_filter.mp (Finset.min'_mem vals hne)).2
    have hΔ₁₂ : Δ₁ ≤ Δ₂ := Finset.min'_le vals Δ₂ (Finset.max'_mem vals hne)
    refine ⟨max 1 ((G Δ₂ * Δ₁) / (G Δ₁ * Δ₂)), le_max_left _ _,
      Δ₁, Δ₂, hΔ₁, hΔ₁₂, le_max_right _ _, ?_⟩
    intro y hy j _ hnz
    have hmem : |∑ c : Fin d, A j c * y c| ∈ vals :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(y, j), Finset.mem_product.mpr ⟨hy, Finset.mem_univ j⟩, rfl⟩, abs_pos.mpr hnz⟩
    exact ⟨Finset.min'_le vals _ hmem, Finset.le_max' vals _ hmem⟩
  · refine ⟨1, le_rfl, 1, 1, zero_lt_one, le_rfl, ?_, ?_⟩
    · have hG1 : 0 < G 1 := G.apply_pos zero_lt_one
      rw [div_self (by positivity)]
    · intro y hy j _ hnz
      exfalso
      apply hne
      exact ⟨|∑ c : Fin d, A j c * y c|,
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(y, j), Finset.mem_product.mpr ⟨hy, Finset.mem_univ j⟩, rfl⟩, abs_pos.mpr hnz⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorems `thm:orlicz:se`,
`thm:orlicz:se:sw`, and the Introduction Orlicz Theorem** (`thm_orlicz_intro`) on the nonlinear
quadratic Orlicz function `OrliczFunction.sq` and full-rank non-diagonal integer matrix
`A = ![![2, 1], ![0, 3]]` (`n = 2, d = 2, M = 3, ε = 1/4, δ_fail = 1/3`). -/
theorem orlicz_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    ∃ (κ Δ α_s α_sw : ℝ),
      HasStreamConditionNumberLE A κ ∧ 1 ≤ Δ ∧ 1 ≤ α_s ∧ 1 ≤ α_sw ∧
      ((orliczStreamingProcess A Δ α_s).toOuterMeasure
        {h : Fin 2 → Bool | ¬(
          (∀ (m : Fin 2) (x : Fin 2 → ℝ),
            |weightedOrliczNorm OrliczFunction.sq (prefixWeights (m.val + 1)
                (weightedOrliczWeights A (fun _ ↦ 1) Δ α_s h)) (A *ᵥ x) -
              weightedOrliczNorm OrliczFunction.sq
                (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)| ≤
              (1 / 4 : ℝ) * weightedOrliczNorm OrliczFunction.sq
                (prefixWeights (m.val + 1) (fun _ ↦ 1)) (A *ᵥ x)) ∧
          ((Finset.univ.filter fun i : Fin 2 ↦
              weightedOrliczWeights A (fun _ ↦ 1) Δ α_s h i ≠ 0).card : ℝ) ≤
            32 * α_s * Δ * (2 : ℝ) * Real.log (1 + κ * (2 : ℝ) * (Real.sqrt (2 : ℝ) * 3)) +
              3 * Real.log (1 / (1 / 3 : ℝ)))}).toReal ≤ 3 * (1 / 3 : ℝ) ∧
      ((swOrliczPMF A Δ α_sw 2 le_rfl).toOuterMeasure
        {blocks : List (SWBlock 2) | ¬(
          (∀ (W : Fin 2) (x : Fin 2 → ℝ),
            |weightedOrliczNorm OrliczFunction.sq
                (swStateWindowWeights (W.val + 1) blocks) (A *ᵥ x) -
              weightedOrliczNorm OrliczFunction.sq (windowWeights 2 (W.val + 1)) (A *ᵥ x)| ≤
              (1 / 4 : ℝ) * weightedOrliczNorm OrliczFunction.sq
                (windowWeights 2 (W.val + 1)) (A *ᵥ x)) ∧
          (swStateRowCount blocks : ℝ) ≤
            ((Nat.log 2 2 + 1 : ℕ) : ℝ) *
              (32 * α_sw * Δ * (2 : ℝ) *
                  Real.log (1 + 3 * κ * (2 : ℝ) * (Real.sqrt (2 : ℝ) * 3)) +
                3 * Real.log (3 * (2 : ℝ) / (1 / 3 : ℝ)) + 1))}).toReal ≤ 1 / 3 := by
  classical
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
  let κ : ℝ := max 1 (∑ p : Fin 3 × Fin 3,
    if h : p.1.val ≤ p.2.val then
      |matrixConditionNumber (rowSlice A h (Nat.le_of_lt_succ p.2.isLt))|
    else 0)
  have hκ : HasStreamConditionNumberLE A κ := by
    refine ⟨le_max_left _ _, fun i j hij hj ↦ ?_⟩
    let p : Fin 3 × Fin 3 := (⟨i, by omega⟩, ⟨j, by omega⟩)
    have hterm : (if h : p.1.val ≤ p.2.val then
        |matrixConditionNumber (rowSlice A h (Nat.le_of_lt_succ p.2.isLt))| else 0) =
        |matrixConditionNumber (rowSlice A hij hj)| := by
      simp [p, hij]
    have hsum := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 3 × Fin 3)))
      (f := fun q : Fin 3 × Fin 3 ↦
        if h : q.1.val ≤ q.2.val then
          |matrixConditionNumber (rowSlice A h (Nat.le_of_lt_succ q.2.isLt))| else 0)
      (fun q _ ↦ by split_ifs <;> positivity) (Finset.mem_univ p)
    rw [hterm] at hsum
    exact (le_abs_self _).trans (hsum.trans (le_max_right _ _))
  have hint : ∀ (i c : Fin 2), ∃ z : ℤ, A i c = (z : ℝ) ∧ |A i c| ≤ (3 : ℝ) := by
    intro i c
    fin_cases i <;> fin_cases c
    · exact ⟨2, by simp [A], by norm_num [A]⟩
    · exact ⟨1, by simp [A], by norm_num [A]⟩
    · exact ⟨0, by simp [A], by norm_num [A]⟩
    · exact ⟨3, by simp [A], by norm_num [A]⟩
  have hnet_pref : ∀ m : Fin 2, ∃ 𝒩 : Finset (Fin 2 → ℝ),
      (𝒩.card : ℝ) ≤ (18 / (1 / 4 : ℝ)) ^ 2 ∧
      IsOrliczEpsNet OrliczFunction.sq (prefixWeights (m.val + 1) (fun _ ↦ 1)) A
        ((1 / 4 : ℝ) / 6) 𝒩 := by
    intro m
    have hnn : ∀ i : Fin 2, 0 ≤ prefixWeights (m.val + 1) (fun _ ↦ 1) i :=
      prefixWeights_nonneg (m.val + 1) (fun _ ↦ zero_le_one)
    obtain ⟨𝒩, hcard, hnet⟩ := exists_orlicz_epsNet OrliczFunction.sq hnn A
      (by norm_num : 0 < (1 / 4 : ℝ) / 6) (by norm_num : (1 / 4 : ℝ) / 6 ≤ 1)
    exact ⟨𝒩, hcard.trans_eq (by norm_num), hnet⟩
  have hnet_win : ∀ W : Fin 2, ∃ 𝒩 : Finset (Fin 2 → ℝ),
      (𝒩.card : ℝ) ≤ (18 / (1 / 4 : ℝ)) ^ 2 ∧
      IsOrliczEpsNet OrliczFunction.sq (windowWeights 2 (W.val + 1)) A
        ((1 / 4 : ℝ) / 6) 𝒩 := by
    intro W
    obtain ⟨𝒩, hcard, hnet⟩ := exists_orlicz_epsNet OrliczFunction.sq
      (windowWeights_nonneg 2 (W.val + 1)) A
      (by norm_num : 0 < (1 / 4 : ℝ) / 6) (by norm_num : (1 / 4 : ℝ) / 6 ≤ 1)
    exact ⟨𝒩, hcard.trans_eq (by norm_num), hnet⟩
  let 𝒩p (m : Fin 2) := Classical.choose (hnet_pref m)
  let 𝒩w (W : Fin 2) := Classical.choose (hnet_win W)
  have hΔp : ∀ m : Fin 2, ∃ Δ : ℝ, 1 ≤ Δ ∧ HasNetAspectRatio OrliczFunction.sq A (m.val + 1) Δ
      (𝒩p m) := fun m ↦ exists_net_aspect_ratio_of_finset OrliczFunction.sq A (m.val + 1) (𝒩p m)
  have hΔw : ∀ W : Fin 2, ∃ Δ : ℝ, 1 ≤ Δ ∧ HasNetAspectRatio OrliczFunction.sq A 2 Δ (𝒩w W) :=
    fun W ↦ exists_net_aspect_ratio_of_finset OrliczFunction.sq A 2 (𝒩w W)
  let Δ : ℝ := max 1 (max
    (max (Classical.choose (hΔp 0)) (Classical.choose (hΔp 1)))
    (max (Classical.choose (hΔw 0)) (Classical.choose (hΔw 1))))
  have hΔ1 : 1 ≤ Δ := le_max_left _ _
  have hasp_pref : ∀ m : Fin 2, ∃ 𝒩 : Finset (Fin 2 → ℝ),
      (𝒩.card : ℝ) ≤ (18 / (1 / 4 : ℝ)) ^ 2 ∧
      IsOrliczEpsNet OrliczFunction.sq (prefixWeights (m.val + 1) (fun _ ↦ 1)) A
        ((1 / 4 : ℝ) / 6) 𝒩 ∧
      HasNetAspectRatio OrliczFunction.sq A (m.val + 1) Δ 𝒩 := by
    intro m
    obtain ⟨hcard, hnet⟩ := Classical.choose_spec (hnet_pref m)
    obtain ⟨_, Δ₁, Δ₂, h1, h2, h3, h4⟩ := Classical.choose_spec (hΔp m)
    have hle : Classical.choose (hΔp m) ≤ Δ := by
      fin_cases m
      · exact (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    exact ⟨𝒩p m, hcard, hnet, Δ₁, Δ₂, h1, h2, h3.trans hle, h4⟩
  have hasp_win : ∀ W : Fin 2, ∃ 𝒩 : Finset (Fin 2 → ℝ),
      (𝒩.card : ℝ) ≤ (18 / (1 / 4 : ℝ)) ^ 2 ∧
      IsOrliczEpsNet OrliczFunction.sq (windowWeights 2 (W.val + 1)) A ((1 / 4 : ℝ) / 6) 𝒩 ∧
      HasNetAspectRatio OrliczFunction.sq A 2 Δ 𝒩 := by
    intro W
    obtain ⟨hcard, hnet⟩ := Classical.choose_spec (hnet_win W)
    obtain ⟨_, Δ₁, Δ₂, h1, h2, h3, h4⟩ := Classical.choose_spec (hΔw W)
    have hle : Classical.choose (hΔw W) ≤ Δ := by
      fin_cases W
      · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact ⟨𝒩w W, hcard, hnet, Δ₁, Δ₂, h1, h2, h3.trans hle, h4⟩
  let L : ℕ := Nat.log 2 2 + 1
  let δ' : ℝ := (1 / 4 : ℝ) / (16 * (L : ℝ))
  let ε_l1 : ℝ := 1 / (8 * (L : ℝ))
  let δ_step : ℝ := (1 / 3 : ℝ) / (3 * (2 : ℝ))
  let α_s : ℝ := max 1 (max
    (48 * ((2 : ℝ) * Real.log (18 / (1 / 4 : ℝ)) + Real.log (2 * (2 : ℝ) / (1 / 3 : ℝ))) /
      (1 / 4 : ℝ) ^ 2)
    (192 * ((2 : ℝ) * Real.log 36 + Real.log (2 * (2 : ℝ) / (1 / 3 : ℝ)))))
  let α_sw : ℝ := max 1 (max
    (3 * ((2 : ℝ) * Real.log (18 / (1 / 4 : ℝ)) + Real.log (2 * (2 : ℝ) ^ 2 / δ_step)) / δ' ^ 2)
    (48 * ((2 : ℝ) * Real.log (18 / ε_l1) + Real.log (2 * (2 : ℝ) / δ_step)) / ε_l1 ^ 2))
  have hmain := thm_orlicz_intro (by omega : 1 ≤ 2) OrliczFunction.sq A (M := 3) (α_s := α_s)
    (α_sw := α_sw) (ε := 1 / 4) (δ_fail := 1 / 3) hκ (by norm_num) hint hΔ1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
    (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
    hasp_pref hasp_win
  exact ⟨κ, Δ, α_s, α_sw, hκ, hΔ1, le_max_left _ _, le_max_left _ _, hmain.1, hmain.2⟩

/-- Unconditional non-degenerate joint-hypothesis witness for **Theorem `thm:coreset:framework`**
(`thm_coreset_framework`) on `n = 4, d = 2, ε = 1/4` with nontrivial row costs `φ(i) = i + 1`. -/
theorem coreset_framework_witness :
    let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1], ![2, 1]]
    let φ : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) + 1
    let reduce : ∀ (s len : ℕ), s + len ≤ 4 →
        (Fin len → ℝ) → Matrix (Fin len) (Fin 2) ℝ → (Fin len → ℝ) := fun _ _ _ w _ ↦ w
    let blocks := swMergeReduce A reduce 4 le_rfl
    swStateRowCount blocks ≤ (Nat.log 2 4 + 1) * max 1 4 ∧
    ∀ W : ℕ,
      |∑ i : Fin 4, swStateWindowWeights W blocks i * φ i -
        ∑ i : Fin 4, windowWeights 4 W i * φ i| ≤
      (1 / 4 : ℝ) * ∑ i : Fin 4, windowWeights 4 W i * φ i := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![1, 1], ![2, 1]]
  let φ : Fin 4 → ℝ := fun i ↦ (i.val : ℝ) + 1
  let reduce : ∀ (s len : ℕ), s + len ≤ 4 →
      (Fin len → ℝ) → Matrix (Fin len) (Fin 2) ℝ → (Fin len → ℝ) := fun _ _ _ w _ ↦ w
  exact thm_coreset_framework (S := 4) (by omega) A φ (fun i ↦ by positivity)
    (by norm_num) (by norm_num) reduce (fun _ _ _ _ hw ↦ hw)
    (fun s len h w₀ hw₀ m ↦ by
      simp only [reduce, sub_self, abs_zero]
      have hsum_nn : 0 ≤ ∑ k : Fin len, prefixWeights (m.val + 1) w₀ k *
          φ ⟨s + len - 1 - k.val, by omega⟩ := by
        refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (by positivity)
        exact prefixWeights_nonneg (m.val + 1) hw₀ k
      have hδ_nn : 0 ≤ (1 / 4 : ℝ) / (4 * ((Nat.log 2 4 + 1 : ℕ) : ℝ)) := by positivity
      exact mul_nonneg hδ_nn hsum_nn)
    (fun _ len h _ _ ↦ (Finset.card_filter_le _ _).trans (by simp; omega))

end Papers.arxiv_2109_01635
